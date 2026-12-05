module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2609_08783.ModelAndDesign
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dyadic Equal-Volume Partition, Normalized Cell Coordinates, and Design Jacobians

Formalizes the equal-volume axis-aligned cell partition `𝒬_n` of `[0, 1]^d` from Section 3.2
(`eq:lr-partition-scales`, `m.tex:455--470`), normalized within-cell coordinates `U_i`, aspect-ratio
and volume asymptotics (`J_n ≍ n`, `H_n ≍ n^{-1/d}`, `side ∈ [H_n/2, 2 H_n]`), cellwise Lebesgue
and design-measure Jacobian identities (`m.tex:1227, 1366--1381`), and ordered sample occupancies.

## Main declarations

* `Papers.«arxiv-2609.08783».dyadicScaleExp`, `cellCount`, `cellScale`: `r_n`, `J_n = 2^{r_n}`,
  and `H_n = J_n^{-1/d}` (`eq:lr-partition-scales`).
* `Papers.«arxiv-2609.08783».splitExp`, `CellIndex`, `cellBase`, `cellSide`: balanced dyadic
  splitting exponents `s_{n,1}, …, s_{n,d}` differing by at most `1` with sum `r_n`.
* `Papers.«arxiv-2609.08783».cellMap`, `normCoord`, `cellIndexOfPoint`, `cellSet`, `closedCell`:
  half-open boundary assignment, affine cell map, normalized coordinates, and partition properties.
* `Papers.«arxiv-2609.08783».lintegral_cellSet_eq`, `designMeasure_cellSet_preimage_normCoord`:
  exact Jacobian identity `(J_n)⁻¹` for Lebesgue and `designMeasure` integrals on `cellSet`.
* `Papers.«arxiv-2609.08783».cellIndices`, `cellOccupancy`, `cellOrderIso`: within-cell sample
  index sets, counts `N_Q`, and strictly increasing index enumerations `i_1 < ⋯ < i_{N_Q}`.

## Source correspondence

* `m.tex`, Section 3.2 (`sec:estimators`, lines 455--470, `eq:lr-partition-scales`).
* `m.tex`, Appendix A.2 (line 1227) and Appendix A.3 (`eq:fixed-cell-measure-bounds`, lines
  1364--1381).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_08783

/-! ### 1. Partition scales `r_n`, `J_n`, `H_n` (`eq:lr-partition-scales`) -/

/-- Dyadic scale exponent `r_n = max {0, round(log₂(n / λ₀))}` (`eq:lr-partition-scales`). -/
noncomputable def dyadicScaleExp (lam0 : ℝ) (n : ℕ) : ℕ :=
  (round (Real.log ((n : ℝ) / lam0) / Real.log 2)).toNat

/-- Number of cells `J_n = 2^{r_n}` (`eq:lr-partition-scales`). -/
noncomputable def cellCount (lam0 : ℝ) (n : ℕ) : ℕ :=
  2 ^ dyadicScaleExp lam0 n

/-- Characteristic cell diameter scale `H_n = J_n^{-1/d}` (`eq:lr-partition-scales`). -/
noncomputable def cellScale (d : ℕ) (lam0 : ℝ) (n : ℕ) : ℝ :=
  (cellCount lam0 n : ℝ) ^ (-(1 : ℝ) / d)

lemma dyadicScaleExp_def (lam0 : ℝ) (n : ℕ) :
    dyadicScaleExp lam0 n = (round (Real.log ((n : ℝ) / lam0) / Real.log 2)).toNat := by rfl

lemma cellCount_def (lam0 : ℝ) (n : ℕ) :
    cellCount lam0 n = 2 ^ dyadicScaleExp lam0 n := by rfl

lemma cellScale_def (d : ℕ) (lam0 : ℝ) (n : ℕ) :
    cellScale d lam0 n = (cellCount lam0 n : ℝ) ^ (-(1 : ℝ) / d) := by rfl

lemma cellCount_pos (lam0 : ℝ) (n : ℕ) : 0 < cellCount lam0 n := by
  rw [cellCount_def]
  positivity

lemma one_le_cellCount (lam0 : ℝ) (n : ℕ) : 1 ≤ cellCount lam0 n :=
  cellCount_pos lam0 n

lemma cellScale_pos (d : ℕ) (lam0 : ℝ) (n : ℕ) : 0 < cellScale d lam0 n := by
  rw [cellScale_def]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (cellCount_pos lam0 n)) _

lemma cellScale_le_one (d : ℕ) (lam0 : ℝ) (n : ℕ) : cellScale d lam0 n ≤ 1 := by
  rw [cellScale_def]
  have h1 : (1 : ℝ) ≤ (cellCount lam0 n : ℝ) := by exact_mod_cast one_le_cellCount lam0 n
  have hexp : -(1 : ℝ) / d ≤ 0 := by
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg zero_le_one (Nat.cast_nonneg d))
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 hexp

/-- For `λ₀ > 0` and `n ≥ λ₀`, `n / (2 λ₀) ≤ J_n ≤ 2 n / λ₀`. -/
theorem cellCount_asymp {lam0 : ℝ} (hlam : 0 < lam0) {n : ℕ} (hn : lam0 ≤ n) :
    (n : ℝ) / (2 * lam0) ≤ (cellCount lam0 n : ℝ) ∧
      (cellCount lam0 n : ℝ) ≤ 2 * (n : ℝ) / lam0 := by
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hlam hn
  have hratio : 1 ≤ (n : ℝ) / lam0 := (one_le_div hlam).mpr hn
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / lam0) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hratio) (Real.log_pos one_lt_two).le
  have hround_nn : (0 : ℤ) ≤ round (Real.log ((n : ℝ) / lam0) / Real.log 2) := by
    rw [round_eq]
    exact Int.floor_nonneg.mpr (by linarith)
  have hr_eq : ((dyadicScaleExp lam0 n : ℕ) : ℝ) =
      ((round (Real.log ((n : ℝ) / lam0) / Real.log 2) : ℤ) : ℝ) := by
    rw [dyadicScaleExp_def]
    exact_mod_cast Int.toNat_of_nonneg hround_nn
  have hlow : Real.log ((n : ℝ) / lam0) / Real.log 2 - 1 / 2 ≤
      (dyadicScaleExp lam0 n : ℝ) := by
    rw [hr_eq]
    exact (sub_half_lt_round _).le
  have hupp : (dyadicScaleExp lam0 n : ℝ) ≤
      Real.log ((n : ℝ) / lam0) / Real.log 2 + 1 / 2 := by
    rw [hr_eq]
    exact round_le_add_half _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcast : (cellCount lam0 n : ℝ) = Real.exp ((dyadicScaleExp lam0 n : ℝ) * Real.log 2) := by
    rw [cellCount_def]
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos zero_lt_two, mul_comm]
  have hexp_ratio : Real.exp (Real.log ((n : ℝ) / lam0)) = (n : ℝ) / lam0 :=
    Real.exp_log (div_pos hn_pos hlam)
  have hsqrt2_ge : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) * Real.log 2) := by
    have he : Real.exp (-(1 / 2 : ℝ) * Real.log 2) = (Real.sqrt 2)⁻¹ := by
      rw [neg_mul, Real.exp_neg, mul_comm (1 / 2 : ℝ) (Real.log 2),
        ← Real.rpow_def_of_pos zero_lt_two, Real.sqrt_eq_rpow]
    rw [he]
    have hsq : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      norm_num
    rw [one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr zero_lt_two) hsq
  have hsqrt2_le : Real.exp ((1 / 2 : ℝ) * Real.log 2) ≤ 2 := by
    have he : Real.exp ((1 / 2 : ℝ) * Real.log 2) = Real.sqrt 2 := by
      rw [mul_comm, ← Real.rpow_def_of_pos zero_lt_two, Real.sqrt_eq_rpow]
    rw [he, Real.sqrt_le_left (by positivity)]
    norm_num
  rw [hcast]
  constructor
  · have hmul : Real.log ((n : ℝ) / lam0) - (1 / 2 : ℝ) * Real.log 2 ≤
        (dyadicScaleExp lam0 n : ℝ) * Real.log 2 := by
      calc
        Real.log ((n : ℝ) / lam0) - (1 / 2 : ℝ) * Real.log 2
            = (Real.log ((n : ℝ) / lam0) / Real.log 2 - 1 / 2) * Real.log 2 := by
              rw [sub_mul, div_mul_cancel₀ _ hlog2.ne']
        _ ≤ (dyadicScaleExp lam0 n : ℝ) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hlow hlog2.le
    calc
      (n : ℝ) / (2 * lam0) = ((n : ℝ) / lam0) * (1 / 2) := by ring
      _ ≤ ((n : ℝ) / lam0) * Real.exp (-(1 / 2 : ℝ) * Real.log 2) := by gcongr
      _ = Real.exp (Real.log ((n : ℝ) / lam0) - (1 / 2 : ℝ) * Real.log 2) := by
          rw [show Real.log ((n : ℝ) / lam0) - (1 / 2 : ℝ) * Real.log 2 =
            Real.log ((n : ℝ) / lam0) + -(1 / 2 : ℝ) * Real.log 2 by ring,
            Real.exp_add, hexp_ratio]
      _ ≤ Real.exp ((dyadicScaleExp lam0 n : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul
  · have hmul : (dyadicScaleExp lam0 n : ℝ) * Real.log 2 ≤
        Real.log ((n : ℝ) / lam0) + (1 / 2 : ℝ) * Real.log 2 := by
      calc
        (dyadicScaleExp lam0 n : ℝ) * Real.log 2
            ≤ (Real.log ((n : ℝ) / lam0) / Real.log 2 + 1 / 2) * Real.log 2 :=
              mul_le_mul_of_nonneg_right hupp hlog2.le
        _ = Real.log ((n : ℝ) / lam0) + (1 / 2 : ℝ) * Real.log 2 := by
              rw [add_mul, div_mul_cancel₀ _ hlog2.ne']
    calc
      Real.exp ((dyadicScaleExp lam0 n : ℝ) * Real.log 2)
          ≤ Real.exp (Real.log ((n : ℝ) / lam0) + (1 / 2 : ℝ) * Real.log 2) :=
            Real.exp_le_exp.mpr hmul
      _ = ((n : ℝ) / lam0) * Real.exp ((1 / 2 : ℝ) * Real.log 2) := by
            rw [Real.exp_add, hexp_ratio]
      _ ≤ ((n : ℝ) / lam0) * 2 := by gcongr
      _ = 2 * (n : ℝ) / lam0 := by ring

/-- Asymptotic cell scale bounds `H_n ≍ n^{-1/d}` for `d ≥ 1`, `λ₀ > 0`, `n ≥ λ₀`. -/
theorem cellScale_asymp {d : ℕ} (hd : 0 < d) {lam0 : ℝ} (hlam : 0 < lam0) {n : ℕ}
    (hn : lam0 ≤ n) :
    (lam0 / 2) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d) ≤ cellScale d lam0 n ∧
      cellScale d lam0 n ≤ (2 * lam0) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d) := by
  obtain ⟨hJ_low, hJ_upp⟩ := cellCount_asymp hlam hn
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hlam hn
  have hJ_pos : (0 : ℝ) < cellCount lam0 n := Nat.cast_pos.mpr (cellCount_pos lam0 n)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hexp_pos : (0 : ℝ) < 1 / d := div_pos zero_lt_one hd_pos
  have inv_pow : ∀ x : ℝ, 0 < x → x ^ (-(1 : ℝ) / d) = (x⁻¹) ^ ((1 : ℝ) / d) := fun x hx => by
    rw [neg_div, Real.rpow_neg hx.le, Real.inv_rpow hx.le]
  rw [cellScale_def, inv_pow _ hJ_pos, inv_pow _ hn_pos]
  constructor
  · have hinv : ((2 * (n : ℝ) / lam0)⁻¹) ≤ ((cellCount lam0 n : ℝ)⁻¹) :=
      inv_anti₀ hJ_pos hJ_upp
    calc
      (lam0 / 2) ^ ((1 : ℝ) / d) * ((n : ℝ)⁻¹) ^ ((1 : ℝ) / d)
          = ((lam0 / 2) * (n : ℝ)⁻¹) ^ ((1 : ℝ) / d) := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
      _ = ((2 * (n : ℝ) / lam0)⁻¹) ^ ((1 : ℝ) / d) := by
            congr 1; field_simp
      _ ≤ ((cellCount lam0 n : ℝ)⁻¹) ^ ((1 : ℝ) / d) :=
            Real.rpow_le_rpow (by positivity) hinv hexp_pos.le
  · have hinv : ((cellCount lam0 n : ℝ)⁻¹) ≤ ((n : ℝ) / (2 * lam0))⁻¹ :=
      inv_anti₀ (by positivity) hJ_low
    calc
      ((cellCount lam0 n : ℝ)⁻¹) ^ ((1 : ℝ) / d)
          ≤ (((n : ℝ) / (2 * lam0))⁻¹) ^ ((1 : ℝ) / d) :=
            Real.rpow_le_rpow (by positivity) hinv hexp_pos.le
      _ = ((2 * lam0) * (n : ℝ)⁻¹) ^ ((1 : ℝ) / d) := by
            congr 1; field_simp
      _ = (2 * lam0) ^ ((1 : ℝ) / d) * ((n : ℝ)⁻¹) ^ ((1 : ℝ) / d) :=
            Real.mul_rpow (by positivity) (by positivity)

/-! ### 2. Balanced splitting exponents and cell geometry (`m.tex:463--466`) -/

/-- Balanced dyadic coordinate exponents `s_{n, j}` differing by at most `1` with sum `r`. -/
def splitExp (r d : ℕ) (j : Fin d) : ℕ :=
  r / d + if j.1 < r % d then 1 else 0

lemma splitExp_def (r d : ℕ) (j : Fin d) :
    splitExp r d j = r / d + if j.1 < r % d then 1 else 0 := by rfl

lemma splitExp_diff_le_one (r d : ℕ) (j₁ j₂ : Fin d) :
    (splitExp r d j₁ : ℤ) - splitExp r d j₂ ≤ 1 := by
  simp only [splitExp_def]
  split_ifs <;> omega

lemma sum_splitExp_eq {r d : ℕ} (hd : 0 < d) : ∑ j : Fin d, splitExp r d j = r := by
  simp only [splitExp_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have hmod : r % d < d := Nat.mod_lt r hd
  have hcard : (∑ j : Fin d, if j.1 < r % d then 1 else 0) = r % d := by
    rw [← Finset.card_filter]
    have hbij : (Finset.univ.filter fun j : Fin d => j.1 < r % d).card =
        (Finset.range (r % d)).card := by
      refine Finset.card_bij (fun j _ => j.1) (fun j hj => ?_)
        (fun a _ b _ hab => Fin.ext hab) (fun k hk => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
        exact hj
      · rw [Finset.mem_range] at hk
        exact ⟨⟨k, hk.trans hmod⟩, by simpa using hk, rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard, Nat.div_add_mod]

/-- Index type for cells `Q ∈ 𝒬_n` at scale `r` in dimension `d`. -/
abbrev CellIndex (d r : ℕ) : Type :=
  (j : Fin d) → Fin (2 ^ splitExp r d j)

theorem card_cellIndex {d : ℕ} (hd : 0 < d) (r : ℕ) :
    Fintype.card (CellIndex d r) = 2 ^ r := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.prod_pow_eq_pow_sum, sum_splitExp_eq hd]

/-- Side length `1 / 2^{s_{n,j}}` along coordinate `j` for any cell at scale `r`. -/
noncomputable def cellSide (d r : ℕ) (j : Fin d) : ℝ :=
  1 / (2 ^ splitExp r d j : ℝ)

/-- Lower-left corner `b_Q` of cell `Q` in `[0, 1]^d`. -/
noncomputable def cellBase {d r : ℕ} (Q : CellIndex d r) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d => (Q j : ℝ) / (2 ^ splitExp r d j : ℝ))

lemma cellSide_def (d r : ℕ) (j : Fin d) :
    cellSide d r j = 1 / (2 ^ splitExp r d j : ℝ) := by rfl

lemma cellBase_apply {d r : ℕ} (Q : CellIndex d r) (j : Fin d) :
    cellBase Q j = (Q j : ℝ) / (2 ^ splitExp r d j : ℝ) := by simp [cellBase]

lemma cellSide_pos (d r : ℕ) (j : Fin d) : 0 < cellSide d r j := by
  rw [cellSide_def]
  positivity

lemma cellSide_le_one (d r : ℕ) (j : Fin d) : cellSide d r j ≤ 1 := by
  rw [cellSide_def, one_div]
  have h1 : (1 : ℝ) ≤ (2 ^ splitExp r d j : ℝ) := by
    exact_mod_cast Nat.one_le_pow (splitExp r d j) 2 zero_lt_two
  exact inv_le_one_of_one_le₀ h1

lemma prod_cellSide_eq {d : ℕ} (hd : 0 < d) (r : ℕ) :
    ∏ j : Fin d, cellSide d r j = (2 ^ r : ℝ)⁻¹ := by
  simp only [cellSide_def, one_div, Finset.prod_inv_distrib]
  congr 1
  norm_cast
  rw [Finset.prod_pow_eq_pow_sum, sum_splitExp_eq hd]

/-- Aspect-ratio bounds `(1/2) (2^r)^{-1/d} ≤ cellSide d r j ≤ 2 (2^r)^{-1/d}` (`m.tex:464`). -/
theorem cellSide_aspect_bounds {d : ℕ} (hd : 0 < d) (r : ℕ) (j : Fin d) :
    (1 / 2 : ℝ) * (2 ^ r : ℝ) ^ (-(1 : ℝ) / d) ≤ cellSide d r j ∧
      cellSide d r j ≤ 2 * (2 ^ r : ℝ) ^ (-(1 : ℝ) / d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs_low : (r : ℝ) / d - 1 ≤ (splitExp r d j : ℝ) := by
    have hnat : r < d * (r / d) + d := by
      have hlt := Nat.mod_lt r hd
      have hdm := Nat.div_add_mod r d
      omega
    have hcast : (r : ℝ) < (d : ℝ) * ((r / d : ℕ) : ℝ) + (d : ℝ) := by exact_mod_cast hnat
    have hq : (r : ℝ) / d - 1 < ((r / d : ℕ) : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]
      linarith
    have hs : ((r / d : ℕ) : ℝ) ≤ (splitExp r d j : ℝ) := by
      rw [splitExp_def]; exact_mod_cast Nat.le_add_right _ _
    linarith
  have hs_upp : (splitExp r d j : ℝ) ≤ (r : ℝ) / d + 1 := by
    have hq : ((r / d : ℕ) : ℝ) ≤ (r : ℝ) / d := by
      rw [le_div_iff₀ hd_pos]
      have hnat : (r / d) * d ≤ r := Nat.div_mul_le_self r d
      exact_mod_cast hnat
    have hs : (splitExp r d j : ℝ) ≤ ((r / d : ℕ) : ℝ) + 1 := by
      rw [splitExp_def]; push_cast; split_ifs <;> linarith
    linarith
  have hscale : (2 ^ r : ℝ) ^ (-(1 : ℝ) / d) = (2 : ℝ) ^ (-((r : ℝ) / d)) := by
    rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have hside : cellSide d r j = (2 : ℝ) ^ (-(splitExp r d j : ℝ)) := by
    rw [cellSide_def, one_div, ← Real.rpow_natCast (2 : ℝ), Real.rpow_neg zero_le_two]
  rw [hscale, hside]
  have hneg1 : (-1 : ℝ) + -((r : ℝ) / d) ≤ -(splitExp r d j : ℝ) := by linarith
  have hneg2 : -(splitExp r d j : ℝ) ≤ 1 + -((r : ℝ) / d) := by linarith
  constructor
  · calc
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-((r : ℝ) / d))
          = (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (-((r : ℝ) / d)) := by norm_num
      _ = (2 : ℝ) ^ ((-1 : ℝ) + -((r : ℝ) / d)) := (Real.rpow_add zero_lt_two _ _).symm
      _ ≤ (2 : ℝ) ^ (-(splitExp r d j : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hneg1
  · calc
      (2 : ℝ) ^ (-(splitExp r d j : ℝ))
          ≤ (2 : ℝ) ^ (1 + -((r : ℝ) / d)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hneg2
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((r : ℝ) / d)) := Real.rpow_add zero_lt_two _ _
      _ = 2 * (2 : ℝ) ^ (-((r : ℝ) / d)) := by rw [Real.rpow_one]

/-- Affine embedding `u ↦ b_Q + A_Q u` mapping `[0, 1]^d` onto the closed cell `Q̄`. -/
noncomputable def cellMap {d r : ℕ} (Q : CellIndex d r)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  cellBase Q + WithLp.toLp 2 (fun j : Fin d => cellSide d r j * u j)

/-- Normalized cell coordinate `U = A_Q^{-1}(x - b_Q)` (`m.tex:466`). -/
noncomputable def normCoord {d r : ℕ} (Q : CellIndex d r)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d => (x j - cellBase Q j) / cellSide d r j)

/-- Closed cell `Q̄ = b_Q + A_Q[0, 1]^d`. -/
noncomputable def closedCell {d r : ℕ} (Q : CellIndex d r) : Set (EuclideanSpace ℝ (Fin d)) :=
  cellMap Q '' unitCube d

/-- Deterministic half-open assignment of any point `x ∈ [0, 1]^d` to its cell `Q ∈ 𝒬_n`. -/
noncomputable def cellIndexOfPoint {d : ℕ} (_hd : 0 < d) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : CellIndex d r :=
  fun j : Fin d =>
    ⟨min (2 ^ splitExp r d j - 1) (Nat.floor (x j * (2 ^ splitExp r d j : ℝ))),
      Nat.lt_of_le_pred (Nat.pow_pos zero_lt_two) (min_le_left _ _)⟩

/-- Half-open cell `Q ⊆ [0, 1]^d` (`m.tex:464`). -/
def cellSet {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ unitCube d | cellIndexOfPoint hd r x = Q}

lemma cellMap_apply {d r : ℕ} (Q : CellIndex d r) (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    cellMap Q u j = cellBase Q j + cellSide d r j * u j := by
  simp [cellMap]

lemma normCoord_apply {d r : ℕ} (Q : CellIndex d r) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    normCoord Q x j = (x j - cellBase Q j) / cellSide d r j := by
  simp [normCoord]

lemma normCoord_cellMap {d r : ℕ} (Q : CellIndex d r) (u : EuclideanSpace ℝ (Fin d)) :
    normCoord Q (cellMap Q u) = u := by
  ext j
  rw [normCoord_apply, cellMap_apply]
  have hs : cellSide d r j ≠ 0 := (cellSide_pos d r j).ne'
  field_simp
  ring

lemma cellMap_normCoord {d r : ℕ} (Q : CellIndex d r) (x : EuclideanSpace ℝ (Fin d)) :
    cellMap Q (normCoord Q x) = x := by
  ext j
  rw [cellMap_apply, normCoord_apply]
  have hs : cellSide d r j ≠ 0 := (cellSide_pos d r j).ne'
  field_simp
  ring

lemma cellMap_injective {d r : ℕ} (Q : CellIndex d r) : Function.Injective (cellMap Q) := by
  intro u v h
  have := congrArg (normCoord Q) h
  simpa [normCoord_cellMap] using this

lemma continuous_cellMap {d r : ℕ} (Q : CellIndex d r) : Continuous (cellMap Q) := by
  refine Continuous.add continuous_const ?_
  rw [continuous_iff_continuousAt]
  intro u
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).continuousAt.comp
    (continuous_pi fun j => continuous_const.mul (PiLp.continuous_apply 2 _ j)).continuousAt

lemma continuous_normCoord {d r : ℕ} (Q : CellIndex d r) : Continuous (normCoord Q) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).continuousAt.comp
    (continuous_pi fun j =>
      ((PiLp.continuous_apply 2 _ j).sub continuous_const).div_const _).continuousAt

lemma measurable_cellMap {d r : ℕ} (Q : CellIndex d r) : Measurable (cellMap Q) :=
  (continuous_cellMap Q).measurable

lemma measurable_normCoord {d r : ℕ} (Q : CellIndex d r) : Measurable (normCoord Q) :=
  (continuous_normCoord Q).measurable

lemma measurable_cellIndexOfPoint {d : ℕ} (hd : 0 < d) (r : ℕ) :
    Measurable (cellIndexOfPoint hd r) := by
  refine measurable_pi_iff.mpr fun j => ?_
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) =>
      min (2 ^ splitExp r d j - 1) (Nat.floor (x j * (2 ^ splitExp r d j : ℝ))) :=
    measurable_const.min
      (Nat.measurable_floor.comp ((PiLp.continuous_apply 2 _ j).measurable.mul measurable_const))
  refine measurable_to_countable' fun k => ?_
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) => cellIndexOfPoint hd r x j) ⁻¹' {k} =
      (fun x : EuclideanSpace ℝ (Fin d) =>
        min (2 ^ splitExp r d j - 1) (Nat.floor (x j * (2 ^ splitExp r d j : ℝ)))) ⁻¹'
        {k.1} := by
    ext x
    simp [cellIndexOfPoint, Fin.ext_iff]
  rw [hpre]
  exact hm (measurableSet_singleton k.1)

lemma measurableSet_cellSet {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) :
    MeasurableSet (cellSet hd r Q) :=
  (measurableSet_unitCube d).inter (measurableSet_eq_fun (measurable_cellIndexOfPoint hd r)
    measurable_const)

lemma cellMap_mem_unitCube {d r : ℕ} (Q : CellIndex d r) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ unitCube d) : cellMap Q u ∈ unitCube d := by
  rw [mem_unitCube_iff] at hu ⊢
  intro j
  rw [cellMap_apply, cellBase, cellSide_def]
  have hQ_lt : (Q j : ℕ) + 1 ≤ 2 ^ splitExp r d j := (Q j).isLt
  have hQ_cast : (Q j : ℝ) + 1 ≤ (2 ^ splitExp r d j : ℝ) := by exact_mod_cast hQ_lt
  have hden_pos : (0 : ℝ) < (2 ^ splitExp r d j : ℝ) := by positivity
  have huj := hu j
  simp only [Set.mem_Icc] at huj ⊢
  constructor
  · exact add_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le)
      (mul_nonneg (one_div_nonneg.mpr hden_pos.le) huj.1)
  · calc
      (Q j : ℝ) / (2 ^ splitExp r d j : ℝ) + 1 / (2 ^ splitExp r d j : ℝ) * u j
          ≤ (Q j : ℝ) / (2 ^ splitExp r d j : ℝ) + 1 / (2 ^ splitExp r d j : ℝ) * 1 := by
            gcongr; exact huj.2
      _ = ((Q j : ℝ) + 1) / (2 ^ splitExp r d j : ℝ) := by ring
      _ ≤ 1 := (div_le_one hden_pos).mpr hQ_cast

lemma closedCell_subset_unitCube {d r : ℕ} (Q : CellIndex d r) :
    closedCell Q ⊆ unitCube d := by
  rintro _ ⟨u, hu, rfl⟩
  exact cellMap_mem_unitCube Q hu

lemma mem_closedCell_iff {d r : ℕ} (Q : CellIndex d r) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedCell Q ↔
      ∀ j : Fin d, x j ∈ Set.Icc (cellBase Q j) (cellBase Q j + cellSide d r j) := by
  constructor
  · rintro ⟨u, hu, rfl⟩ j
    have huj := mem_unitCube_iff.mp hu j
    rw [cellMap_apply]
    have hs := (cellSide_pos d r j).le
    exact ⟨by nlinarith [huj.1], by nlinarith [huj.2]⟩
  · intro hx
    refine ⟨normCoord Q x, mem_unitCube_iff.mpr fun j => ?_, cellMap_normCoord Q x⟩
    have hxj := hx j
    rw [normCoord_apply]
    have hs := cellSide_pos d r j
    exact ⟨div_nonneg (sub_nonneg.mpr hxj.1) hs.le,
      (div_le_one hs).mpr (by linarith [hxj.2])⟩

lemma cellSet_subset_closedCell {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) :
    cellSet hd r Q ⊆ closedCell Q := by
  intro x ⟨hx_cube, hxQ⟩
  rw [mem_closedCell_iff]
  intro j
  have hj := congrArg (fun q : CellIndex d r => (q j : ℕ)) hxQ
  simp only [cellIndexOfPoint] at hj
  have hxj := mem_unitCube_iff.mp hx_cube j
  have hden_pos : (0 : ℝ) < (2 ^ splitExp r d j : ℝ) := by positivity
  have hmul_nn : 0 ≤ x j * (2 ^ splitExp r d j : ℝ) := mul_nonneg hxj.1 hden_pos.le
  have hpow_pos : 0 < 2 ^ splitExp r d j := Nat.pow_pos zero_lt_two
  by_cases hfl : Nat.floor (x j * (2 ^ splitExp r d j : ℝ)) ≤ 2 ^ splitExp r d j - 1
  · have hQj : (Q j : ℕ) = Nat.floor (x j * (2 ^ splitExp r d j : ℝ)) := by
      rw [← hj, min_eq_right hfl]
    have hfloor_le : ((Q j : ℕ) : ℝ) ≤ x j * (2 ^ splitExp r d j : ℝ) := by
      rw [hQj]; exact Nat.floor_le hmul_nn
    have hlt_succ : x j * (2 ^ splitExp r d j : ℝ) < ((Q j : ℕ) : ℝ) + 1 := by
      rw [hQj]; exact Nat.lt_floor_add_one _
    rw [cellBase, cellSide_def, PiLp.toLp_apply, Set.mem_Icc]
    constructor
    · exact (div_le_iff₀ hden_pos).mpr hfloor_le
    · calc
        x j ≤ ((Q j : ℝ) + 1) / (2 ^ splitExp r d j : ℝ) :=
            (le_div_iff₀ hden_pos).mpr hlt_succ.le
        _ = (Q j : ℝ) / (2 ^ splitExp r d j : ℝ) + 1 / (2 ^ splitExp r d j : ℝ) := by ring
  · have hlt : 2 ^ splitExp r d j - 1 < Nat.floor (x j * (2 ^ splitExp r d j : ℝ)) := by omega
    have hQj : (Q j : ℕ) = 2 ^ splitExp r d j - 1 := by rw [← hj, min_eq_left hlt.le]
    have hfloor_ge : ((2 ^ splitExp r d j - 1 : ℕ) : ℝ) ≤ x j * (2 ^ splitExp r d j : ℝ) :=
      le_trans (by exact_mod_cast hlt.le) (Nat.floor_le hmul_nn)
    have hcast_succ : ((2 ^ splitExp r d j - 1 : ℕ) : ℝ) + 1 = (2 ^ splitExp r d j : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hpow_pos
    rw [cellBase, cellSide_def, PiLp.toLp_apply, hQj, Set.mem_Icc]
    constructor
    · exact (div_le_iff₀ hden_pos).mpr hfloor_ge
    · calc
        x j ≤ 1 := hxj.2
        _ = (((2 ^ splitExp r d j - 1 : ℕ) : ℝ) + 1) / (2 ^ splitExp r d j : ℝ) := by
            rw [hcast_succ, div_self hden_pos.ne']
        _ = ((2 ^ splitExp r d j - 1 : ℕ) : ℝ) / (2 ^ splitExp r d j : ℝ) +
              1 / (2 ^ splitExp r d j : ℝ) := by ring

lemma normCoord_mem_unitCube_of_mem_cellSet {d : ℕ} {hd : 0 < d} {r : ℕ} {Q : CellIndex d r}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cellSet hd r Q) : normCoord Q x ∈ unitCube d := by
  obtain ⟨u, hu, rfl⟩ := cellSet_subset_closedCell hd r Q hx
  simpa [normCoord_cellMap] using hu

lemma cellMap_openUnitCube_subset_cellSet {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) :
    cellMap Q '' openUnitCube d ⊆ cellSet hd r Q := by
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨cellMap_mem_unitCube Q (openUnitCube_subset_unitCube d hu), ?_⟩
  ext j
  have huj := mem_openUnitCube_iff.mp hu j
  have hQ_lt : (Q j : ℕ) + 1 ≤ 2 ^ splitExp r d j := (Q j).isLt
  have hden_pos : (0 : ℝ) < (2 ^ splitExp r d j : ℝ) := by positivity
  have hprod : cellMap Q u j * (2 ^ splitExp r d j : ℝ) = (Q j : ℝ) + u j := by
    rw [cellMap_apply, cellBase, cellSide_def, PiLp.toLp_apply]
    field_simp [hden_pos.ne']
  have hfloor : Nat.floor (cellMap Q u j * (2 ^ splitExp r d j : ℝ)) = (Q j : ℕ) := by
    have hnn : (0 : ℝ) ≤ (Q j : ℝ) + u j :=
      add_nonneg (Nat.cast_nonneg (Q j : ℕ)) huj.1.le
    rw [hprod, Nat.floor_eq_iff hnn]
    exact ⟨by linarith [huj.1], by linarith [huj.2]⟩
  simp only [cellIndexOfPoint, hfloor]
  exact min_eq_right (by omega)

lemma cellSet_subset_unitCube {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) :
    cellSet hd r Q ⊆ unitCube d := fun _ hx => hx.1

lemma pairwise_disjoint_cellSet {d : ℕ} (hd : 0 < d) (r : ℕ) :
    Set.Pairwise Set.univ (fun Q₁ Q₂ : CellIndex d r => Disjoint (cellSet hd r Q₁)
      (cellSet hd r Q₂)) := by
  intro Q₁ _ Q₂ _ hne
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hne (hx1.2.symm.trans hx2.2)

lemma iUnion_cellSet_eq_unitCube {d : ℕ} (hd : 0 < d) (r : ℕ) :
    (⋃ Q : CellIndex d r, cellSet hd r Q) = unitCube d := by
  ext x
  simp only [Set.mem_iUnion, cellSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨cellIndexOfPoint hd r x, hx, rfl⟩⟩

/-! ### 3. Lebesgue and `designMeasure` Jacobian identities on cells (`m.tex:1227, 1370`) -/

private lemma volume_preimage_pi_diag_affine {d : ℕ} (b a : Fin d → ℝ) (ha : ∀ j, a j ≠ 0)
    (s : Set (Fin d → ℝ)) :
    (volume : Measure (Fin d → ℝ)) ((fun u : Fin d → ℝ => fun j => b j + a j * u j) ⁻¹' s) =
      ENNReal.ofReal (∏ j : Fin d, |a j|⁻¹) * (volume : Measure (Fin d → ℝ)) s := by
  let L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun u j => a j * u j
      map_add' := fun u v => by ext j; simp [mul_add]
      map_smul' := fun r u => by ext j; simp [smul_eq_mul]; ring
      invFun := fun x j => x j / a j
      left_inv := fun u => by ext j; dsimp; exact mul_div_cancel_left₀ _ (ha j)
      right_inv := fun x => by ext j; dsimp; exact mul_div_cancel₀ _ (ha j) }
  have hLs_lin : (L.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      Matrix.toLin' (Matrix.diagonal fun j => (a j)⁻¹) := by
    refine LinearMap.ext fun x => funext fun j => ?_
    simp [L, Matrix.toLin'_apply, Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]
  have hdet_symm :
      LinearMap.det (L.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = ∏ j : Fin d, (a j)⁻¹ := by
    rw [hLs_lin, LinearMap.det_toLin', Matrix.det_diagonal]
  have hpre : (fun u : Fin d → ℝ => fun j => b j + a j * u j) ⁻¹' s =
      (L : (Fin d → ℝ) → (Fin d → ℝ)) ⁻¹' ((fun y : Fin d → ℝ => b + y) ⁻¹' s) := by
    ext u
    change (fun j => b j + a j * u j) ∈ s ↔ b + L u ∈ s
    have hEq : (b + L u) = fun j => b j + a j * u j := rfl
    rw [hEq]
  rw [hpre, Measure.addHaar_preimage_linearEquiv (μ := (volume : Measure (Fin d → ℝ))) L,
    hdet_symm, measure_preimage_add, Finset.abs_prod]
  congr 2
  exact Finset.prod_congr rfl fun j _ => abs_inv (a j)

/-- Lebesgue measure pushforward under `cellMap Q`: `volume (cellMap Q '' A) = 2^{-r} volume A`
for every subset `A` (`m.tex:464, 1227`). -/
theorem volume_cellMap_image {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    volume (cellMap Q '' A) = (2 ^ r : ℝ≥0∞)⁻¹ * volume A := by
  let e_to : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp_to : MeasurePreserving e_to volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)).symm
  let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun u j => cellBase Q j + cellSide d r j * u j
  have hφ_inj : Function.Injective φ := fun u v h => by
    ext j
    exact mul_left_cancel₀ (cellSide_pos d r j).ne' (add_left_cancel (congrFun h j))
  have hpre_φ : φ ⁻¹' (φ '' (e_to ⁻¹' A)) = e_to ⁻¹' A := Set.preimage_image_eq _ hφ_inj
  have hpre_img : e_to ⁻¹' (cellMap Q '' A) = φ '' (e_to ⁻¹' A) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_image, e_to, MeasurableEquiv.toLp_apply]
    constructor
    · rintro ⟨y, hy, hyu⟩
      refine ⟨y.ofLp, ?_, ?_⟩
      · simpa using hy
      · ext j
        have h := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z j) hyu
        simpa [φ, cellMap_apply] using h
    · rintro ⟨w, hw, hwu⟩
      refine ⟨WithLp.toLp 2 w, hw, ?_⟩
      ext j
      rw [cellMap_apply]
      have h := congrFun hwu j
      simpa [φ] using h
  have hvol_A : (volume : Measure (Fin d → ℝ)) (e_to ⁻¹' A) = volume A :=
    hmp_to.measure_preimage_equiv A
  have hvol_img : (volume : Measure (Fin d → ℝ)) (φ '' (e_to ⁻¹' A)) =
      volume (cellMap Q '' A) := by
    rw [← hpre_img]
    exact hmp_to.measure_preimage_equiv (cellMap Q '' A)
  have hscale := volume_preimage_pi_diag_affine (cellBase Q) (cellSide d r)
    (fun j => (cellSide_pos d r j).ne') (φ '' (e_to ⁻¹' A))
  rw [hpre_φ] at hscale
  have hprod : ∏ j : Fin d, |cellSide d r j|⁻¹ = (2 ^ r : ℝ) := by
    have heq : ∏ j : Fin d, |cellSide d r j|⁻¹ = (∏ j : Fin d, cellSide d r j)⁻¹ := by
      rw [Finset.prod_inv_distrib]
      refine congrArg Inv.inv (Finset.prod_congr rfl fun j _ => ?_)
      rw [abs_of_pos (cellSide_pos d r j)]
    rw [heq, prod_cellSide_eq hd r, inv_inv]
  rw [hprod, show (2 ^ r : ℝ) = ((2 ^ r : ℕ) : ℝ) by norm_cast, ENNReal.ofReal_natCast] at hscale
  push_cast at hscale
  have hmul := congrArg (fun x : ℝ≥0∞ => (2 ^ r : ℝ≥0∞)⁻¹ * x) hscale
  have h2r_ne : (2 ^ r : ℝ≥0∞) ≠ 0 := by positivity
  have h2r_top : (2 ^ r : ℝ≥0∞) ≠ ⊤ := by simp
  rw [← mul_assoc, ENNReal.inv_mul_cancel h2r_ne h2r_top, one_mul] at hmul
  rw [← hvol_img, ← hmul, hvol_A]

theorem volume_closedCell {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) :
    volume (closedCell Q) = (2 ^ r : ℝ≥0∞)⁻¹ := by
  rw [closedCell, volume_cellMap_image hd r Q (unitCube d), volume_unitCube d, mul_one]

theorem volume_openUnitCube (d : ℕ) : (volume (openUnitCube d) : ℝ≥0∞) = 1 := by
  have hsym := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (ι := Fin d)).map_eq
  have hpre : ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) ⁻¹'
      Set.univ.pi (fun _ => Ioo (0 : ℝ) 1) = openUnitCube d := by
    ext x
    simp [openUnitCube_def]
  have hmap := congrArg (fun m : Measure (Fin d → ℝ) =>
    m (Set.univ.pi fun _ : Fin d => Ioo (0 : ℝ) 1)) hsym
  rw [Measure.map_apply
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)).measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo), hpre] at hmap
  rw [hmap, volume_pi, Measure.pi_pi]
  simp

theorem volume_cellSet {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) :
    volume (cellSet hd r Q) = (2 ^ r : ℝ≥0∞)⁻¹ := by
  have h1 : (2 ^ r : ℝ≥0∞)⁻¹ ≤ volume (cellSet hd r Q) := by
    calc
      (2 ^ r : ℝ≥0∞)⁻¹ = (2 ^ r : ℝ≥0∞)⁻¹ * volume (openUnitCube d) := by
          rw [volume_openUnitCube d, mul_one]
      _ = volume (cellMap Q '' openUnitCube d) := (volume_cellMap_image hd r Q _).symm
      _ ≤ volume (cellSet hd r Q) := measure_mono (cellMap_openUnitCube_subset_cellSet hd r Q)
  have h2 : volume (cellSet hd r Q) ≤ (2 ^ r : ℝ≥0∞)⁻¹ :=
    (measure_mono (cellSet_subset_closedCell hd r Q)).trans_eq (volume_closedCell hd r Q)
  exact le_antisymm h2 h1

/-- Exact Jacobian identity on `cellSet`: `∫⁻_{cellSet Q} f = 2^{-r} ∫⁻_{[0, 1]^d} f(cellMap Q u)`
for every measurable `f : E^d → ℝ≥0∞` (`m.tex:1227, 1370`). -/
theorem lintegral_cellSet_eq {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in cellSet hd r Q, f x =
      (2 ^ r : ℝ≥0∞)⁻¹ * ∫⁻ u in unitCube d, f (cellMap Q u) := by
  let S₀ : Set (EuclideanSpace ℝ (Fin d)) := cellMap Q '' openUnitCube d
  have hS₀_meas : MeasurableSet S₀ := by
    have hinv : S₀ = normCoord Q ⁻¹' openUnitCube d := by
      ext x
      simp only [S₀, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩; simpa [normCoord_cellMap] using hu
      · intro hx; exact ⟨normCoord Q x, hx, cellMap_normCoord Q x⟩
    rw [hinv]
    exact (measurableSet_openUnitCube d).preimage (measurable_normCoord Q)
  have hS₀_sub : S₀ ⊆ cellSet hd r Q := cellMap_openUnitCube_subset_cellSet hd r Q
  have hvol_S₀ : volume S₀ = (2 ^ r : ℝ≥0∞)⁻¹ := by
    rw [show S₀ = cellMap Q '' openUnitCube d from rfl, volume_cellMap_image hd r Q,
      volume_openUnitCube d, mul_one]
  have hdiff_cell : volume (cellSet hd r Q \ S₀) = 0 := by
    rw [measure_sdiff hS₀_sub hS₀_meas.nullMeasurableSet
      (by rw [hvol_S₀]; exact ENNReal.inv_ne_top.mpr (by positivity)),
      volume_cellSet hd r Q, hvol_S₀, tsub_self]
  have hdiff_cube : volume (unitCube d \ openUnitCube d) = 0 := by
    rw [measure_sdiff (openUnitCube_subset_unitCube d)
      (measurableSet_openUnitCube d).nullMeasurableSet
      (by rw [volume_openUnitCube d]; simp),
      volume_unitCube d, volume_openUnitCube d, tsub_self]
  have hres_cell : volume.restrict (cellSet hd r Q) = volume.restrict S₀ :=
    Measure.restrict_congr_set (ae_eq_set.mpr
      ⟨hdiff_cell, by rw [Set.sdiff_eq_empty.mpr hS₀_sub, measure_empty]⟩)
  have hres_cube : volume.restrict (unitCube d) = volume.restrict (openUnitCube d) :=
    Measure.restrict_congr_set (ae_eq_set.mpr
      ⟨hdiff_cube, by rw [Set.sdiff_eq_empty.mpr (openUnitCube_subset_unitCube d), measure_empty]⟩)
  have hmap_eq : Measure.map (cellMap Q) (volume.restrict (openUnitCube d)) =
      (2 ^ r : ℝ≥0∞) • volume.restrict S₀ := by
    refine Measure.ext fun T hT => ?_
    rw [Measure.map_apply (measurable_cellMap Q) hT, smul_apply, smul_eq_mul,
      Measure.restrict_apply hT,
      Measure.restrict_apply (hT.preimage (measurable_cellMap Q))]
    have himg : cellMap Q '' (cellMap Q ⁻¹' T ∩ openUnitCube d) = T ∩ S₀ := by
      ext x
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, S₀]
      constructor
      · rintro ⟨u, ⟨huT, huO⟩, rfl⟩
        exact ⟨huT, u, huO, rfl⟩
      · rintro ⟨hxT, u, huO, rfl⟩
        exact ⟨u, ⟨hxT, huO⟩, rfl⟩
    have hvol := volume_cellMap_image hd r Q (cellMap Q ⁻¹' T ∩ openUnitCube d)
    rw [himg] at hvol
    have hmul := congrArg (fun x : ℝ≥0∞ => (2 ^ r : ℝ≥0∞) * x) hvol
    have h2r_ne : (2 ^ r : ℝ≥0∞) ≠ 0 := by positivity
    have h2r_top : (2 ^ r : ℝ≥0∞) ≠ ⊤ := by simp
    rw [← mul_assoc, ENNReal.mul_inv_cancel h2r_ne h2r_top, one_mul] at hmul
    exact hmul.symm
  have hlint_map :
      ∫⁻ x in S₀, f x =
        (2 ^ r : ℝ≥0∞)⁻¹ * ∫⁻ u in openUnitCube d, f (cellMap Q u) := by
    have h1 := lintegral_map (μ := volume.restrict (openUnitCube d)) hf (measurable_cellMap Q)
    rw [hmap_eq, lintegral_smul_measure] at h1
    have hmul := congrArg (fun x : ℝ≥0∞ => (2 ^ r : ℝ≥0∞)⁻¹ * x) h1
    have h2r_ne : (2 ^ r : ℝ≥0∞) ≠ 0 := by positivity
    have h2r_top : (2 ^ r : ℝ≥0∞) ≠ ⊤ := by simp
    rw [smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel h2r_ne h2r_top, one_mul] at hmul
    exact hmul
  rw [hres_cell, hlint_map, hres_cube]

/-- Exact normalized `designMeasure` pushforward formula (`m.tex:1366--1371`):
for any measurable `A ⊆ [0, 1]^d`,
`P_X({x ∈ Q | normCoord Q x ∈ A}) = 2^{-r} ∫_A p(cellMap Q u) du`. -/
theorem designMeasure_cellSet_preimage_normCoord {d : ℕ} (hd : 0 < d) (r : ℕ)
    (Q : CellIndex d r) (p : EuclideanSpace ℝ (Fin d) → ℝ) (hp : Measurable p)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hA_sub : A ⊆ unitCube d) :
    designMeasure p {x ∈ cellSet hd r Q | normCoord Q x ∈ A} =
      (2 ^ r : ℝ≥0∞)⁻¹ * ∫⁻ u in A, ENNReal.ofReal (p (cellMap Q u)) := by
  let E : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ cellSet hd r Q | normCoord Q x ∈ A}
  have hE_meas : MeasurableSet E :=
    (measurableSet_cellSet hd r Q).inter (hA.preimage (measurable_normCoord Q))
  have hE_sub : E ⊆ unitCube d := fun _ hx => hx.1.1
  rw [designMeasure_def, withDensity_apply _ hE_meas, Measure.restrict_restrict hE_meas,
    Set.inter_eq_left.mpr hE_sub]
  have hset : E = cellSet hd r Q ∩ (normCoord Q ⁻¹' A) := rfl
  rw [← lintegral_indicator hE_meas, hset, ← Set.indicator_indicator,
    lintegral_indicator (measurableSet_cellSet hd r Q)]
  have hind_meas : Measurable (Set.indicator (normCoord Q ⁻¹' A) fun x => ENNReal.ofReal (p x)) :=
    (ENNReal.measurable_ofReal.comp hp).indicator (hA.preimage (measurable_normCoord Q))
  rw [lintegral_cellSet_eq hd r Q hind_meas]
  congr 1
  have hind_eq : (fun u => (normCoord Q ⁻¹' A).indicator
      (fun x => ENNReal.ofReal (p x)) (cellMap Q u)) =
      A.indicator (fun u => ENNReal.ofReal (p (cellMap Q u))) := by
    ext u
    by_cases hu : u ∈ A <;> simp [normCoord_cellMap, hu]
  rw [hind_eq, lintegral_indicator hA, Measure.restrict_restrict hA, Set.inter_eq_left.mpr hA_sub]

/-- Uniform cell and normalized-subset probability bounds (`eq:fixed-cell-measure-bounds`,
`m.tex:1374--1380`). -/
theorem designMeasure_cellSet_bounds {c : ModelConstants} {θ : RegressionParam c.d}
    (hθ : InTheta c θ) (hd : 0 < c.d) (r : ℕ) (Q : CellIndex c.d r)
    {A : Set (EuclideanSpace ℝ (Fin c.d))} (hA : MeasurableSet A) (hA_sub : A ⊆ unitCube c.d) :
    ENNReal.ofReal (c.pMin / (2 ^ r : ℝ)) * volume A ≤
      designMeasure θ.p {x ∈ cellSet hd r Q | normCoord Q x ∈ A} ∧
    designMeasure θ.p {x ∈ cellSet hd r Q | normCoord Q x ∈ A} ≤
      ENNReal.ofReal (c.pMax / (2 ^ r : ℝ)) * volume A := by
  rw [designMeasure_cellSet_preimage_normCoord hd r Q θ.p θ.measurable_p hA hA_sub]
  have hlow_pt : ∀ u ∈ A, ENNReal.ofReal c.pMin ≤ ENNReal.ofReal (θ.p (cellMap Q u)) := by
    intro u hu
    exact ENNReal.ofReal_le_ofReal
      (p_bounds_on_unitCube_of_inTheta hθ (cellMap_mem_unitCube Q (hA_sub hu))).1
  have hupp_pt : ∀ u ∈ A, ENNReal.ofReal (θ.p (cellMap Q u)) ≤ ENNReal.ofReal c.pMax := by
    intro u hu
    exact ENNReal.ofReal_le_ofReal
      (p_bounds_on_unitCube_of_inTheta hθ (cellMap_mem_unitCube Q (hA_sub hu))).2
  have h2r_inv : (2 ^ r : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 ^ r : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity),
      show (2 ^ r : ℝ) = ((2 ^ r : ℕ) : ℝ) by norm_cast, ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hlow_int : ENNReal.ofReal c.pMin * volume A ≤
      ∫⁻ u in A, ENNReal.ofReal (θ.p (cellMap Q u)) := by
    calc
      ENNReal.ofReal c.pMin * volume A
          = ∫⁻ _ in A, ENNReal.ofReal c.pMin := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ u in A, ENNReal.ofReal (θ.p (cellMap Q u)) :=
            setLIntegral_mono' hA hlow_pt
  have hupp_int : (∫⁻ u in A, ENNReal.ofReal (θ.p (cellMap Q u))) ≤
      ENNReal.ofReal c.pMax * volume A := by
    calc
      (∫⁻ u in A, ENNReal.ofReal (θ.p (cellMap Q u)))
          ≤ ∫⁻ _ in A, ENNReal.ofReal c.pMax := setLIntegral_mono' hA hupp_pt
      _ = ENNReal.ofReal c.pMax * volume A := by rw [setLIntegral_const]
  constructor
  · calc
      ENNReal.ofReal (c.pMin / (2 ^ r : ℝ)) * volume A
          = ((2 ^ r : ℝ≥0∞)⁻¹ * ENNReal.ofReal c.pMin) * volume A := by
            rw [div_eq_mul_inv, mul_comm c.pMin,
              ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)), h2r_inv]
      _ = (2 ^ r : ℝ≥0∞)⁻¹ * (ENNReal.ofReal c.pMin * volume A) := by ring
      _ ≤ (2 ^ r : ℝ≥0∞)⁻¹ * ∫⁻ u in A, ENNReal.ofReal (θ.p (cellMap Q u)) := by gcongr
  · calc
      (2 ^ r : ℝ≥0∞)⁻¹ * ∫⁻ u in A, ENNReal.ofReal (θ.p (cellMap Q u))
          ≤ (2 ^ r : ℝ≥0∞)⁻¹ * (ENNReal.ofReal c.pMax * volume A) := by gcongr
      _ = ((2 ^ r : ℝ≥0∞)⁻¹ * ENNReal.ofReal c.pMax) * volume A := by ring
      _ = ENNReal.ofReal (c.pMax / (2 ^ r : ℝ)) * volume A := by
            rw [div_eq_mul_inv, mul_comm c.pMax,
              ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)), h2r_inv]

/-- Total cell probability bounds `pMin / 2^r ≤ P_X(Q) ≤ pMax / 2^r`
(`eq:fixed-cell-measure-bounds`). -/
theorem designMeasure_cellSet_total_bounds {c : ModelConstants} {θ : RegressionParam c.d}
    (hθ : InTheta c θ) (hd : 0 < c.d) (r : ℕ) (Q : CellIndex c.d r) :
    ENNReal.ofReal (c.pMin / (2 ^ r : ℝ)) ≤ designMeasure θ.p (cellSet hd r Q) ∧
    designMeasure θ.p (cellSet hd r Q) ≤ ENNReal.ofReal (c.pMax / (2 ^ r : ℝ)) := by
  have heq : {x ∈ cellSet hd r Q | normCoord Q x ∈ unitCube c.d} = cellSet hd r Q := by
    ext x
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    exact normCoord_mem_unitCube_of_mem_cellSet
  have h := designMeasure_cellSet_bounds hθ hd r Q (measurableSet_unitCube c.d) Subset.rfl
  simp only [heq, volume_unitCube c.d, mul_one] at h
  exact h

/-- Real-valued cell probability bounds `pMin / 2^r ≤ P_X.real(Q) ≤ pMax / 2^r`. -/
theorem designMeasure_real_cellSet_bounds {c : ModelConstants} {θ : RegressionParam c.d}
    (hθ : InTheta c θ) (hd : 0 < c.d) (r : ℕ) (Q : CellIndex c.d r) :
    c.pMin / (2 ^ r : ℝ) ≤ (designMeasure θ.p).real (cellSet hd r Q) ∧
      (designMeasure θ.p).real (cellSet hd r Q) ≤ c.pMax / (2 ^ r : ℝ) := by
  have hb := designMeasure_cellSet_total_bounds hθ hd r Q
  have hfin : designMeasure θ.p (cellSet hd r Q) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb.2
  rw [measureReal_def]
  constructor
  · have h1 := ENNReal.toReal_mono hfin hb.1
    rw [ENNReal.toReal_ofReal (div_nonneg c.zero_lt_pMin.le (by positivity))] at h1
    exact h1
  · have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb.2
    rw [ENNReal.toReal_ofReal (div_nonneg (lt_trans c.zero_lt_pMin c.pMin_lt_pMax).le
      (by positivity))] at h2
    exact h2

/-! ### 4. Sample cell index sets, counts `N_Q`, and strictly increasing enumerations -/

/-- Set of sample indices `I_Q = {i : Fin n | X i ∈ Q}` falling in cell `Q`. -/
noncomputable def cellIndices {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => X i ∈ cellSet hd r Q

/-- Cell occupancy count `N_Q = |I_Q|`. -/
noncomputable def cellOccupancy {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℕ :=
  (cellIndices hd r Q X).card

/-- Strictly increasing enumeration `i_1 < ⋯ < i_{N_Q}` of the sample indices in cell `Q`. -/
noncomputable def cellOrderIso {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Fin (cellOccupancy hd r Q X) ≃o cellIndices hd r Q X :=
  (cellIndices hd r Q X).orderIsoOfFin rfl

/-- Normalized coordinates `(U_{i_1}, …, U_{i_{N_Q}})` of observations inside cell `Q`. -/
noncomputable def cellNormCoords {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Fin (cellOccupancy hd r Q X) → EuclideanSpace ℝ (Fin d) :=
  fun k => normCoord Q (X (cellOrderIso hd r Q X k).1)

lemma cellOccupancy_def {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    cellOccupancy hd r Q X = (cellIndices hd r Q X).card := by rfl

lemma cellOrderIso_val_eq {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin (cellOccupancy hd r Q X)) :
    (cellOrderIso hd r Q X k).1 =
      ((cellIndices hd r Q X).orderIsoOfFin rfl (Fin.cast (cellOccupancy_def hd r Q X) k)).1 := by
  rfl

lemma cellNormCoords_apply {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin (cellOccupancy hd r Q X)) :
    cellNormCoords hd r Q X k = normCoord Q (X (cellOrderIso hd r Q X k).1) := by rfl

lemma mem_cellIndices_iff {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    i ∈ cellIndices hd r Q X ↔ X i ∈ cellSet hd r Q := by
  classical
  simp [cellIndices]

lemma cellOrderIso_strictMono {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    StrictMono (fun k => (cellOrderIso hd r Q X k).1) :=
  fun _ _ hlt => (cellOrderIso hd r Q X).strictMono hlt

lemma cellOrderIso_mem_cellSet {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin (cellOccupancy hd r Q X)) :
    X (cellOrderIso hd r Q X k).1 ∈ cellSet hd r Q :=
  (mem_cellIndices_iff hd r Q X _).mp (cellOrderIso hd r Q X k).2

lemma cellNormCoords_mem_unitCube {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin (cellOccupancy hd r Q X)) :
    cellNormCoords hd r Q X k ∈ unitCube d :=
  normCoord_mem_unitCube_of_mem_cellSet (cellOrderIso_mem_cellSet hd r Q X k)

lemma pairwise_disjoint_cellIndices {d : ℕ} (hd : 0 < d) (r : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set.Pairwise Set.univ (fun Q₁ Q₂ : CellIndex d r =>
      Disjoint (cellIndices hd r Q₁ X) (cellIndices hd r Q₂ X)) := by
  intro Q₁ _ Q₂ _ hne
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [mem_cellIndices_iff] at hi1 hi2
  exact (pairwise_disjoint_cellSet hd r (Set.mem_univ Q₁) (Set.mem_univ Q₂) hne).notMem_of_mem_left
    hi1 hi2

lemma sum_cellOccupancy_eq_card {d : ℕ} (hd : 0 < d) (r : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hX : ∀ i : Fin n, X i ∈ unitCube d) :
    ∑ Q : CellIndex d r, cellOccupancy hd r Q X = n := by
  simp only [cellOccupancy_def]
  rw [← Finset.card_biUnion (fun Q₁ _ Q₂ _ hne =>
    pairwise_disjoint_cellIndices hd r X (Set.mem_univ Q₁) (Set.mem_univ Q₂) hne)]
  have huniv : Finset.univ.biUnion (fun Q : CellIndex d r => cellIndices hd r Q X) =
      Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_cellIndices_iff, iff_true]
    exact ⟨cellIndexOfPoint hd r (X i), hX i, rfl⟩
  rw [huniv, Finset.card_fin]

lemma measurable_cellIndices {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) (n : ℕ) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) => cellIndices hd r Q X) := by
  refine measurable_to_countable' fun s => ?_
  have hpre : (fun X : Fin n → EuclideanSpace ℝ (Fin d) => cellIndices hd r Q X) ⁻¹' {s} =
      (⋂ i ∈ s, {X | X i ∈ cellSet hd r Q}) ∩
        (⋂ i ∈ sᶜ, {X | X i ∉ cellSet hd r Q}) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Finset.mem_compl, Finset.ext_iff, mem_cellIndices_iff]
    constructor
    · intro h
      exact ⟨fun i hi => (h i).mpr hi, fun i hi hm => hi ((h i).mp hm)⟩
    · rintro ⟨h1, h2⟩ i
      exact ⟨fun hm => by_contra fun hi => h2 i hi hm, fun hi => h1 i hi⟩
  rw [hpre]
  have hQ := measurableSet_cellSet hd r Q
  refine (MeasurableSet.biInter s.countable_toSet fun i _ =>
    hQ.preimage (measurable_pi_apply i)).inter ?_
  exact MeasurableSet.biInter sᶜ.countable_toSet fun i _ =>
    hQ.compl.preimage (measurable_pi_apply i)

lemma measurable_cellOccupancy {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) (n : ℕ) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) => cellOccupancy hd r Q X) := by
  have heq : (fun X : Fin n → EuclideanSpace ℝ (Fin d) => cellOccupancy hd r Q X) =
      fun X => ∑ i : Fin n, @ite ℕ (X i ∈ cellSet hd r Q) (Classical.propDecidable _) 1 0 := by
    ext X
    classical
    rw [cellOccupancy_def, cellIndices, Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ =>
    Measurable.ite ((measurableSet_cellSet hd r Q).preimage (measurable_pi_apply i))
      measurable_const measurable_const

end Papers.arxiv_2609_08783

