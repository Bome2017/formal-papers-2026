module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zemer Kosloff, Dalibor Volny, "Strong
   invariance principles in deterministic systems", arXiv:2610.22073v1,
   https://arxiv.org/abs/2610.22073v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22073.LogScales

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Variance Convergence and Scale-Separated $\ell^2$ Coefficient Bounds

Establishes the quantitative finite-sum estimates used in Section 2.1 of `arXiv:2610.22073`:

- `sum_aSeq_sq_sub_half_sigmaSq_abs_le`: rate `O(1 / (log₂ j * log₂ (log₂ j)))` for
  `|∑_{k : p_k ≤ j ≤ d_k} a_k² - σ² / 2|`, proving Lemma 2.11 (`\label{lem: estimate of Z vs V}`).
- `high_scale_coeff_sum_le`, `low_scale_coeff_sum_le`: $\ell^2$ coefficient bounds for `I(n)` and
  `III(n)` in Proposition 2.7 (`\label{prop: small and large}`).
- `middle_boundary_coeff_sum_le`, `middle_overlap_coeff_sum_le`: $\ell^2$ coefficient bounds for
  `𝒳(n)` and `-Y(n)` in Proposition 2.8 (`\label{prop: middle}`).

## Main declarations

- `Papers.«arxiv-2610.22073».sum_aSeq_sq_sub_half_sigmaSq_abs_le`
- `Papers.«arxiv-2610.22073».high_scale_coeff_sum_le`
- `Papers.«arxiv-2610.22073».low_scale_coeff_sum_le`
- `Papers.«arxiv-2610.22073».middle_boundary_coeff_sum_le`
- `Papers.«arxiv-2610.22073».middle_overlap_coeff_sum_le`.

## Source correspondence

`Strong_invariance_principle-2.tex` (`arXiv:2610.22073`):
- Section 2.1 (`\label{prop: small and large}`): `high_scale_coeff_sum_le`,
  `low_scale_coeff_sum_le`.
- Section 2.1 (`\label{prop: middle}`): `middle_boundary_coeff_sum_le`,
  `middle_overlap_coeff_sum_le`.
- Section 2.1 (`\label{lem: estimate of Z vs V}`): `sum_aSeq_sq_sub_half_sigmaSq_abs_le`.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2610_22073

/-! ### 0. Elementary Growth Helpers -/

section GrowthHelpers

private lemma six_add_succ_sq_le_two_pow (d : ℕ) :
    (((6 + d : ℕ) : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (6 + d) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    push_cast at ih ⊢
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hpoly : (6 + ((d : ℝ) + 1) + 1) ^ 2 ≤ 2 * (6 + (d : ℝ) + 1) ^ 2 := by nlinarith
    calc (6 + ((d : ℝ) + 1) + 1) ^ 2 ≤ 2 * (6 + (d : ℝ) + 1) ^ 2 := hpoly
      _ ≤ 2 * (2 : ℝ) ^ (6 + d) := by gcongr
      _ = (2 : ℝ) ^ (6 + (d + 1)) := by rw [← add_assoc, pow_add]; norm_num; ring

private lemma seventeen_add_succ_pow_four_le_two_pow (d : ℕ) :
    (((17 + d : ℕ) : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ (17 + d) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    push_cast at ih ⊢
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hpoly : (17 + ((d : ℝ) + 1) + 1) ^ 4 ≤ 2 * (17 + (d : ℝ) + 1) ^ 4 := by
      nlinarith [sq_nonneg (d : ℝ), sq_nonneg ((d : ℝ) ^ 2)]
    calc (17 + ((d : ℝ) + 1) + 1) ^ 4 ≤ 2 * (17 + (d : ℝ) + 1) ^ 4 := hpoly
      _ ≤ 2 * (2 : ℝ) ^ (17 + d) := by gcongr
      _ = (2 : ℝ) ^ (17 + (d + 1)) := by rw [← add_assoc, pow_add]; norm_num; ring

private lemma self_le_two_rpow {x : ℝ} (hx : 0 ≤ x) : x ≤ (2 : ℝ) ^ x := by
  set y : ℝ := x * Real.log 2
  have hy : 0 ≤ y := mul_nonneg hx log_two_pos.le
  have hsum := Real.sum_le_exp_of_nonneg hy 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
    div_one, zero_add] at hsum
  have hcomm : Real.log 2 * x = y := mul_comm _ _
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hcomm]
  have hmul : 2 * x ≤ 3 * y := by dsimp [y]; nlinarith [two_thirds_lt_log_two]
  have hsq : 4 * x ^ 2 ≤ 9 * y ^ 2 := by nlinarith
  nlinarith [sq_nonneg (2 * x - 3)]

private lemma log2_le_self {x : ℝ} (hx : 0 < x) : log2 x ≤ x := by
  have h1 : log2 x ≤ (2 : ℝ) ^ log2 x := by
    by_cases h0 : 0 ≤ log2 x
    · exact self_le_two_rpow h0
    · linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (log2 x)]
  rwa [two_rpow_log2 hx] at h1

private lemma log2_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) :
    log2 x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have h4 : log2 (x ^ ((1 : ℝ) / 4)) = log2 x / 4 := by
    rw [log2_rpow_base hx]; ring
  have hpos : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx _
  have hlog := log2_le_log2 hpos (self_le_two_rpow hpos.le)
  rw [log2_rpow, h4] at hlog
  linarith

private lemma log2_le_sixteen_rpow_sixteenth {x : ℝ} (hx : 0 < x) :
    log2 x ≤ 16 * x ^ ((1 : ℝ) / 16) := by
  have h16 : log2 (x ^ ((1 : ℝ) / 16)) = log2 x / 16 := by
    rw [log2_rpow_base hx]; ring
  have hpos : 0 < x ^ ((1 : ℝ) / 16) := Real.rpow_pos_of_pos hx _
  have hlog := log2_le_log2 hpos (self_le_two_rpow hpos.le)
  rw [log2_rpow, h16] at hlog
  linarith

end GrowthHelpers

/-! ### 1. Variance Convergence Rate (Lemma 2.11 Core) -/

section VarianceConvergence

private lemma log2_log2_B_sub_A_ge {j : ℕ} (hj : 16 ≤ j) :
    1 - 3 / ((Real.log 2) ^ 2 * log2 j * log2 (log2 j)) ≤
      log2 (log2 (Nat.floor ((log2 ((j : ℝ) + 1)) ^ 2))) -
        log2 (log2 (Nat.ceil (log2 j))) := by
  have hj_real : (16 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlogj : 4 ≤ log2 j := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hj_real
  have hloglogj : 2 ≤ log2 (log2 j) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogj
  set A : ℕ := Nat.ceil (log2 j)
  set B : ℕ := Nat.floor ((log2 ((j : ℝ) + 1)) ^ 2)
  have hA_hi : (A : ℝ) ≤ log2 j + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hA4 : 4 ≤ A := by
    have : (4 : ℝ) ≤ (A : ℝ) := by linarith [Nat.le_ceil (log2 j)]
    exact_mod_cast this
  have hB_lo : (log2 ((j : ℝ) + 1)) ^ 2 - 1 < (B : ℝ) := Nat.sub_one_lt_floor _
  have hB_ge_sq : (log2 j) ^ 2 - 1 ≤ (B : ℝ) := by
    have : (log2 j) ^ 2 ≤ (log2 ((j : ℝ) + 1)) ^ 2 := by
      gcongr; exact log2_le_log2 (by linarith) (by linarith)
    linarith
  have hB16 : 15 ≤ B := by
    have : (15 : ℝ) ≤ (B : ℝ) := by nlinarith
    exact_mod_cast this
  have hlogB_precise' : 2 * log2 (log2 j) - 2 / (Real.log 2 * (log2 j) ^ 2) ≤ log2 B := by
    have hpos_sub : 0 < (log2 j) ^ 2 - 1 := by nlinarith
    have h1 : log2 ((log2 j) ^ 2 - 1) ≤ log2 B := log2_le_log2 hpos_sub hB_ge_sq
    have hfac : (log2 j) ^ 2 - 1 = (log2 j) ^ 2 * (1 - 1 / (log2 j) ^ 2) := by
      field_simp [(by linarith : log2 j ≠ 0)]
    have hpos1 : 0 < 1 - 1 / (log2 j) ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    rw [hfac, log2_mul (by positivity) hpos1, log2_pow_base (by linarith)] at h1
    push_cast at h1
    have hneg' : -log2 (1 - 1 / (log2 j) ^ 2) ≤ 2 / (Real.log 2 * (log2 j) ^ 2) := by
      calc -log2 (1 - 1 / (log2 j) ^ 2)
          = (-Real.log (1 - 1 / (log2 j) ^ 2)) / Real.log 2 := by rw [log2_def, neg_div]
        _ ≤ ((1 - 1 / (log2 j) ^ 2)⁻¹ - 1) / Real.log 2 := by
              refine div_le_div_of_nonneg_right ?_ log_two_pos.le
              have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos1)
              rwa [Real.log_inv] at hinv
        _ = 1 / (Real.log 2 * ((log2 j) ^ 2 - 1)) := by
              field_simp [hpos1.ne', hpos_sub.ne', log_two_ne_zero]; ring
        _ ≤ 2 / (Real.log 2 * (log2 j) ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hquad : (log2 j) ^ 2 ≤ 2 * ((log2 j) ^ 2 - 1) := by nlinarith
              nlinarith [log_two_pos]
    linarith
  have hlog2B_precise :
      1 + log2 (log2 (log2 j)) - 2 / ((Real.log 2) ^ 2 * (log2 j) ^ 2 * log2 (log2 j)) ≤
        log2 (log2 B) := by
    have hpos_rhs : 0 < 2 * log2 (log2 j) - 2 / (Real.log 2 * (log2 j) ^ 2) := by
      have : 2 / (Real.log 2 * (log2 j) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have := two_thirds_lt_log_two; nlinarith
      linarith
    have h1 : log2 (2 * log2 (log2 j) - 2 / (Real.log 2 * (log2 j) ^ 2)) ≤ log2 (log2 B) :=
      log2_le_log2 hpos_rhs hlogB_precise'
    set ε : ℝ := 1 / (Real.log 2 * (log2 j) ^ 2 * log2 (log2 j))
    have hε_pos : 0 < ε := by positivity
    have hε_half : ε ≤ 1 / 2 := by
      dsimp [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h23 := two_thirds_lt_log_two
      have hsq : 16 ≤ (log2 j) ^ 2 := by nlinarith
      have hprod1 : (2 / 3) * 16 ≤ Real.log 2 * (log2 j) ^ 2 := by nlinarith
      nlinarith
    have hfac2 : 2 * log2 (log2 j) - 2 / (Real.log 2 * (log2 j) ^ 2) =
        2 * log2 (log2 j) * (1 - ε) := by
      dsimp [ε]; field_simp [log_two_ne_zero, (by linarith : log2 j ≠ 0),
        (by linarith : log2 (log2 j) ≠ 0)]
    rw [hfac2, log2_mul (by positivity) (by linarith), log2_mul (by norm_num) (by linarith),
      log2_two] at h1
    have hneg2 : -log2 (1 - ε) ≤ 2 / ((Real.log 2) ^ 2 * (log2 j) ^ 2 * log2 (log2 j)) := by
      calc -log2 (1 - ε) = (-Real.log (1 - ε)) / Real.log 2 := by rw [log2_def, neg_div]
        _ ≤ ((1 - ε)⁻¹ - 1) / Real.log 2 := by
              refine div_le_div_of_nonneg_right ?_ log_two_pos.le
              have h1e : 0 < 1 - ε := by linarith
              have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1e)
              rwa [Real.log_inv] at hinv
        _ = ε / ((1 - ε) * Real.log 2) := by
              field_simp [(by linarith : 1 - ε ≠ 0), log_two_ne_zero]; ring
        _ ≤ (2 * ε) / Real.log 2 := by
              have h1e : 0 < 1 - ε := by linarith
              rw [div_le_div_iff₀ (mul_pos h1e log_two_pos) log_two_pos]
              have h12 : ε ≤ 2 * ε * (1 - ε) := by nlinarith
              nlinarith [mul_le_mul_of_nonneg_right h12 log_two_pos.le]
        _ = 2 / ((Real.log 2) ^ 2 * (log2 j) ^ 2 * log2 (log2 j)) := by
              dsimp [ε]; ring
    linarith
  have hlog2A_precise :
      log2 (log2 A) ≤ log2 (log2 (log2 j)) + 1 / ((Real.log 2) ^ 2 * log2 j * log2 (log2 j)) := by
    have h1 : log2 A ≤ log2 (log2 j + 1) :=
      log2_le_log2 (by exact_mod_cast (by omega : 0 < A)) hA_hi
    have h2 : log2 (log2 A) ≤ log2 (log2 (log2 j + 1)) :=
      log2_le_log2 (log2_pos (by exact_mod_cast (by omega : 1 < A))) h1
    have hpos1 : 0 < log2 (log2 j + 1) := log2_pos (by linarith)
    have hstep1' : log2 (log2 j + 1) - log2 (log2 j) ≤ 1 / (Real.log 2 * log2 j) := by
      calc log2 (log2 j + 1) - log2 (log2 j)
          = Real.log ((log2 j + 1) / log2 j) / Real.log 2 := by
              rw [← log2_div (by linarith) (by linarith)]; rfl
        _ ≤ ((log2 j + 1) / log2 j - 1) / Real.log 2 :=
              div_le_div_of_nonneg_right
                (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))) log_two_pos.le
        _ = 1 / (Real.log 2 * log2 j) := by
              field_simp [(by linarith : log2 j ≠ 0), log_two_ne_zero]; ring
    have hstep2' : log2 (log2 (log2 j + 1)) - log2 (log2 (log2 j)) ≤
        1 / ((Real.log 2) ^ 2 * log2 j * log2 (log2 j)) := by
      calc log2 (log2 (log2 j + 1)) - log2 (log2 (log2 j))
          = Real.log (log2 (log2 j + 1) / log2 (log2 j)) / Real.log 2 := by
              rw [← log2_div hpos1 (by linarith)]; rfl
        _ ≤ (log2 (log2 j + 1) / log2 (log2 j) - 1) / Real.log 2 :=
              div_le_div_of_nonneg_right
                (Real.log_le_sub_one_of_pos (div_pos hpos1 (by linarith))) log_two_pos.le
        _ = (log2 (log2 j + 1) - log2 (log2 j)) / (Real.log 2 * log2 (log2 j)) := by
              have hne : log2 (log2 j) ≠ 0 := by linarith
              rw [div_sub_one hne, div_div, mul_comm (log2 (log2 j)) (Real.log 2)]
        _ ≤ (1 / (Real.log 2 * log2 j)) / (Real.log 2 * log2 (log2 j)) := by gcongr
        _ = 1 / ((Real.log 2) ^ 2 * log2 j * log2 (log2 j)) := by ring
    linarith
  have h2_le_1 : 2 / ((Real.log 2) ^ 2 * (log2 j) ^ 2 * log2 (log2 j)) ≤
      2 / ((Real.log 2) ^ 2 * log2 j * log2 (log2 j)) := by
    gcongr; nlinarith
  have hsum3 : 2 / ((Real.log 2) ^ 2 * log2 j * log2 (log2 j)) +
      1 / ((Real.log 2) ^ 2 * log2 j * log2 (log2 j)) =
      3 / ((Real.log 2) ^ 2 * log2 j * log2 (log2 j)) := by ring
  linarith

/-- **Lemma 2.11 core estimate**: For `j ≥ 16`,
`|∑_{k : p_k ≤ j ≤ d_k} a_k² - σ² / 2| ≤ C / (log₂ j * log₂ (log₂ j))`. -/
theorem sum_aSeq_sq_sub_half_sigmaSq_abs_le :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 16 ≤ j →
      |∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k), aSeq k ^ 2 -
        sigmaSq / 2| ≤ C / (log2 j * log2 (log2 j)) := by
  refine ⟨16, by norm_num, fun j hj ↦ ?_⟩
  have hj_real : (16 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlogj : 4 ≤ log2 j := by
    rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hj_real
  have hloglogj : 2 ≤ log2 (log2 j) := by
    rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogj
  set A : ℕ := Nat.ceil (log2 j)
  set B : ℕ := Nat.floor ((log2 ((j : ℝ) + 1)) ^ 2)
  have hA4 : 4 ≤ A := by
    have : (4 : ℝ) ≤ (A : ℝ) := by linarith [Nat.le_ceil (log2 j)]
    exact_mod_cast this
  have hA_lo : log2 j ≤ A := Nat.le_ceil (log2 j)
  have hA_hi : (A : ℝ) ≤ log2 j + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hlogj1_le : log2 ((j : ℝ) + 1) ≤ log2 j + 1 := by
    have : (j : ℝ) + 1 ≤ 2 * (j : ℝ) := by linarith
    calc log2 ((j : ℝ) + 1) ≤ log2 (2 * (j : ℝ)) := log2_le_log2 (by positivity) this
      _ = 1 + log2 j := by rw [log2_mul (by norm_num) (by linarith), log2_two]
      _ = log2 j + 1 := add_comm _ _
  have hB_hi : (B : ℝ) ≤ (log2 ((j : ℝ) + 1)) ^ 2 := Nat.floor_le (sq_nonneg _)
  have hB_lo : (log2 ((j : ℝ) + 1)) ^ 2 - 1 < (B : ℝ) := Nat.sub_one_lt_floor _
  have hAB : A ≤ B := by
    have h1 : (A : ℝ) ≤ log2 j + 1 := hA_hi
    have h2 : (log2 j) ^ 2 ≤ (log2 ((j : ℝ) + 1)) ^ 2 := by
      gcongr; exact log2_le_log2 (by linarith) (by linarith)
    have h3 : log2 j + 1 ≤ (log2 j) ^ 2 - 1 := by nlinarith
    have hB_ge' : (log2 j) ^ 2 - 1 ≤ (B : ℝ) := by linarith
    exact Nat.cast_le.mp (h1.trans (h3.trans hB_ge'))
  have hB_le_2j : B ≤ 2 * j := by
    by_cases hj32 : 32 ≤ j
    · have hj32_r : (32 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj32
      have hlogj5 : 5 ≤ log2 j := by
        have h32 : log2 32 = 5 := by
          have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
          rw [this, log2_pow]; norm_num
        rw [← h32]; exact log2_le_log2 (by norm_num) hj32_r
      set m : ℕ := Nat.floor (log2 j)
      have hm5 : 5 ≤ m := Nat.le_floor hlogj5
      obtain ⟨d, hmd⟩ := Nat.exists_eq_add_of_le hm5
      have hmle : (m : ℝ) ≤ log2 j := Nat.floor_le (by linarith)
      have hlt : log2 j < m + 1 := Nat.lt_floor_add_one (log2 j)
      have hsq_le : (log2 ((j : ℝ) + 1)) ^ 2 ≤ (m + 2 : ℝ) ^ 2 := by
        have : log2 ((j : ℝ) + 1) ≤ m + 2 := by linarith
        nlinarith [log2_nonneg (by linarith : (1 : ℝ) ≤ (j : ℝ) + 1)]
      have hpow_le : (2 : ℝ) ^ (m + 1 : ℕ) ≤ 2 * (j : ℝ) := by
        rw [pow_succ']
        have : (2 : ℝ) ^ m ≤ (j : ℝ) := by
          calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := by norm_cast
            _ ≤ (2 : ℝ) ^ log2 j := Real.rpow_le_rpow_of_exponent_le (by norm_num) hmle
            _ = (j : ℝ) := two_rpow_log2 (by linarith)
        linarith
      have hstep := six_add_succ_sq_le_two_pow d
      have hidx : 6 + d = m + 1 := by omega
      rw [hidx] at hstep
      push_cast at hstep
      have hsq_eq : ((m : ℝ) + 2) ^ 2 = ((m : ℝ) + 1 + 1) ^ 2 := by ring
      have hB_real : (B : ℝ) ≤ 2 * (j : ℝ) := by linarith
      exact_mod_cast hB_real
    · have hle32 : (j : ℝ) + 1 ≤ 32 := by
        have : j + 1 ≤ 32 := by omega
        exact_mod_cast this
      have hlog5 : log2 ((j : ℝ) + 1) ≤ 5 := by
        have h32 : log2 32 = 5 := by
          have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
          rw [this, log2_pow]; norm_num
        rw [← h32]; exact log2_le_log2 (by positivity) hle32
      have hB_real : (B : ℝ) ≤ 2 * (j : ℝ) := by
        have hpos0 : 0 ≤ log2 ((j : ℝ) + 1) := log2_nonneg (by linarith)
        nlinarith
      exact_mod_cast hB_real
  have hfilter_sub :
      (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k) ⊆ Finset.Icc A B := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_Icc]
    exact ⟨Nat.ceil_le.mpr ((j_le_dSeq_iff (by omega)).mp hk.2.2),
      Nat.le_floor (pSeq_le_iff.mp hk.2.1).le⟩
  have hIcc_sub :
      Finset.Icc A (B - 1) ⊆
        (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hk2 : 2 ≤ k := by omega
    have hkB1 : (k : ℝ) < (log2 ((j : ℝ) + 1)) ^ 2 := by
      have : (k : ℝ) ≤ (B : ℝ) - 1 := by
        have : k + 1 ≤ B := by omega
        have : (k : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast this
        linarith
      linarith
    exact ⟨⟨hk2, by omega⟩, pSeq_le_iff.mpr hkB1,
      (j_le_dSeq_iff (by omega)).mpr (hA_lo.trans (by exact_mod_cast hk.1))⟩
  have hsum_hi :
      ∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k), aSeq k ^ 2 ≤
        ∑ k ∈ Finset.Icc A B, 1 / ((k : ℝ) * log2 k) := by
    calc ∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k), aSeq k ^ 2
        ≤ ∑ k ∈ Finset.Icc A B, aSeq k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hfilter_sub (fun _ _ _ ↦ sq_nonneg _)
      _ = ∑ k ∈ Finset.Icc A B, 1 / ((k : ℝ) * log2 k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk; exact aSeq_sq (by omega)
  have hsum_lo :
      ∑ k ∈ Finset.Icc A (B - 1), 1 / ((k : ℝ) * log2 k) ≤
        ∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k), aSeq k ^ 2 := by
    calc ∑ k ∈ Finset.Icc A (B - 1), 1 / ((k : ℝ) * log2 k)
        = ∑ k ∈ Finset.Icc A (B - 1), aSeq k ^ 2 := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk; exact (aSeq_sq (by omega)).symm
      _ ≤ ∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k), aSeq k ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub (fun _ _ _ ↦ sq_nonneg _)
  have hhalf : sigmaSq / 2 = (Real.log 2) ^ 2 := by rw [sigmaSq_def]; ring
  rw [hhalf, abs_le]
  have hAB1 : A ≤ B - 1 := by
    have h1 : (A : ℝ) + 1 ≤ (B : ℝ) := by
      have : (log2 j) ^ 2 ≤ (log2 ((j : ℝ) + 1)) ^ 2 := by
        gcongr; exact log2_le_log2 (by linarith) (by linarith)
      nlinarith
    have h2 : A + 1 ≤ B := by exact_mod_cast h1
    omega
  have hquad_pos : 0 < log2 j * log2 (log2 j) := mul_pos (by linarith) (by linarith)
  constructor
  · have hlow1 := le_sum_Icc_inv_mul_log2 (by omega : 2 ≤ A) hAB1
    have hB1_eq : (((B - 1 + 1 : ℕ) : ℝ)) = (B : ℝ) := by
      have : B - 1 + 1 = B := by omega
      exact_mod_cast this
    rw [hB1_eq, log_two_mul_log_log_sub_eq_lg3 (by exact_mod_cast (by omega : 2 < A))
      (by exact_mod_cast (by omega : 2 < B))] at hlow1
    have hdiff_ge := log2_log2_B_sub_A_ge hj
    calc -(16 / (log2 j * log2 (log2 j)))
        ≤ -(3 / (log2 j * log2 (log2 j))) := by gcongr; norm_num
      _ = (Real.log 2) ^ 2 * (1 - 3 / ((Real.log 2) ^ 2 * log2 j * log2 (log2 j))) -
            (Real.log 2) ^ 2 := by
            field_simp [log_two_ne_zero, hquad_pos.ne']; ring
      _ ≤ (Real.log 2) ^ 2 * (log2 (log2 B) - log2 (log2 A)) - (Real.log 2) ^ 2 := by
            gcongr
      _ ≤ ∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k), aSeq k ^ 2 -
            (Real.log 2) ^ 2 := by
            linarith [hlow1, hsum_lo]
  · have hup1 := sum_Icc_inv_mul_log2_le (by omega : 2 ≤ A) hAB
    rw [log_two_mul_log_log_sub_eq_lg3 (by exact_mod_cast (by omega : 2 < A))
      (by exact_mod_cast (by omega : 2 < B))] at hup1
    have hA_term : 1 / ((A : ℝ) * log2 A) ≤ 1 / (log2 j * log2 (log2 j)) := by
      refine one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith)) ?_
      exact mul_le_mul hA_lo (log2_le_log2 (by linarith) hA_lo) (by linarith) (by linarith)
    have hB_le_sq : (B : ℝ) ≤ (log2 j + 1) ^ 2 := by
      have hsq1 : (log2 ((j : ℝ) + 1)) ^ 2 ≤ (log2 j + 1) ^ 2 := by
        nlinarith [log2_nonneg (by linarith : (1 : ℝ) ≤ (j : ℝ) + 1)]
      linarith
    have hlogB_le : log2 B ≤ 2 * log2 (log2 j + 1) := by
      calc log2 B ≤ log2 ((log2 j + 1) ^ 2) :=
            log2_le_log2 (by exact_mod_cast (by omega : 0 < B)) hB_le_sq
        _ = 2 * log2 (log2 j + 1) := by rw [log2_pow_base (by linarith)]; norm_num
    have hlog2B_le : log2 (log2 B) ≤ 1 + log2 (log2 (log2 j + 1)) := by
      calc log2 (log2 B) ≤ log2 (2 * log2 (log2 j + 1)) :=
            log2_le_log2 (log2_pos (by exact_mod_cast (by omega : 1 < B))) hlogB_le
        _ = 1 + log2 (log2 (log2 j + 1)) := by
            rw [log2_mul (by norm_num) (log2_pos (by linarith)), log2_two]
    have hlog2A_ge : log2 (log2 (log2 j)) ≤ log2 (log2 A) := by
      have h1 : log2 (log2 j) ≤ log2 A := log2_le_log2 (by linarith) hA_lo
      exact log2_le_log2 (by linarith) h1
    have hstep1 : log2 (log2 j + 1) - log2 (log2 j) ≤ 1 / (Real.log 2 * log2 j) := by
      calc log2 (log2 j + 1) - log2 (log2 j)
          = Real.log ((log2 j + 1) / log2 j) / Real.log 2 := by
              rw [← log2_div (by linarith) (by linarith)]; rfl
        _ ≤ ((log2 j + 1) / log2 j - 1) / Real.log 2 :=
              div_le_div_of_nonneg_right
                (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))) log_two_pos.le
        _ = 1 / (Real.log 2 * log2 j) := by
              field_simp [(by linarith : log2 j ≠ 0), log_two_ne_zero]; ring
    have hstep2 : log2 (log2 (log2 j + 1)) - log2 (log2 (log2 j)) ≤
        1 / ((Real.log 2) ^ 2 * log2 j * log2 (log2 j)) := by
      have hpos1 : 0 < log2 (log2 j + 1) := log2_pos (by linarith)
      calc log2 (log2 (log2 j + 1)) - log2 (log2 (log2 j))
          = Real.log (log2 (log2 j + 1) / log2 (log2 j)) / Real.log 2 := by
              rw [← log2_div hpos1 (by linarith)]; rfl
        _ ≤ (log2 (log2 j + 1) / log2 (log2 j) - 1) / Real.log 2 :=
              div_le_div_of_nonneg_right
                (Real.log_le_sub_one_of_pos (div_pos hpos1 (by linarith))) log_two_pos.le
        _ = (log2 (log2 j + 1) - log2 (log2 j)) / (Real.log 2 * log2 (log2 j)) := by
              have hne : log2 (log2 j) ≠ 0 := by linarith
              rw [div_sub_one hne, div_div, mul_comm (log2 (log2 j)) (Real.log 2)]
        _ ≤ (1 / (Real.log 2 * log2 j)) / (Real.log 2 * log2 (log2 j)) :=
              div_le_div_of_nonneg_right hstep1 (by positivity)
        _ = 1 / ((Real.log 2) ^ 2 * log2 j * log2 (log2 j)) := by ring
    have hdiff_le : log2 (log2 B) - log2 (log2 A) ≤
        1 + 1 / ((Real.log 2) ^ 2 * log2 j * log2 (log2 j)) := by linarith
    calc ∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k), aSeq k ^ 2 -
          (Real.log 2) ^ 2
        ≤ (1 / ((A : ℝ) * log2 A) +
            (Real.log 2) ^ 2 * (log2 (log2 B) - log2 (log2 A))) - (Real.log 2) ^ 2 := by
            linarith [hsum_hi, hup1]
      _ = 1 / ((A : ℝ) * log2 A) +
            (Real.log 2) ^ 2 * ((log2 (log2 B) - log2 (log2 A)) - 1) := by ring
      _ ≤ 1 / (log2 j * log2 (log2 j)) +
            (Real.log 2) ^ 2 * (1 / ((Real.log 2) ^ 2 * log2 j * log2 (log2 j))) := by
            gcongr
            linarith
      _ = 2 / (log2 j * log2 (log2 j)) := by
            field_simp [log_two_ne_zero, hquad_pos.ne']; ring
      _ ≤ 16 / (log2 j * log2 (log2 j)) := by gcongr; norm_num

end VarianceConvergence

/-! ### 2. High-Scale and Low-Scale $\ell^2$ Coefficient Bounds (Proposition 2.7) -/

section TailScaleBounds

/-- High-scale (`p_k > n`) $\ell^2$ sum bound for `I(n)` in Proposition 2.7:
`∑_{k : n < p_k ≤ K} p_k * α_k^2 ≤ C / (n * log₂ n * log₂ (log₂ n))` for large `n`. -/
theorem high_scale_coeff_sum_le :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n : ℕ, N₀ ≤ n → ∀ K : ℕ,
      ∑ k ∈ (Finset.Icc 2 K).filter (fun k ↦ n < pSeq k), (pSeq k : ℝ) * alphaSeq k ^ 2 ≤
        C / ((n : ℝ) * log2 n * log2 (log2 n)) := by
  refine ⟨32 / Real.log 2, 16, by positivity, fun n hn K ↦ ?_⟩
  have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
  have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
  set s := (Finset.Icc 2 K).filter (fun k ↦ n < pSeq k)
  have hterm : ∀ k ∈ s,
      (pSeq k : ℝ) * alphaSeq k ^ 2 ≤
        (1 / (log2 n * log2 (log2 n))) *
          ((16 / Real.log 2) * ((2 : ℝ) ^ (-Real.sqrt k) - (2 : ℝ) ^ (-Real.sqrt (k + 1)))) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hk2 : 2 ≤ k := hk.1.1
    have hp_pos : (0 : ℝ) < pSeq k := Nat.cast_pos.mpr (pSeq_pos hk2)
    have hlogk : 0 < log2 k := log2_pos (by exact_mod_cast hk2)
    have hk_ge_sq : (log2 n) ^ 2 ≤ (k : ℝ) := by
      have h1 := lt_pSeq_iff.mp hk.2
      have h2 : (log2 n) ^ 2 ≤ (log2 ((n : ℝ) + 1)) ^ 2 := by
        gcongr; exact log2_le_log2 (by linarith) (by linarith)
      exact h2.trans h1
    have hsqrt_ge : log2 n ≤ Real.sqrt k := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ log2 n)]
      exact Real.sqrt_le_sqrt hk_ge_sq
    have hlogk_ge : 2 * log2 (log2 n) ≤ log2 k := by
      have h1 : log2 ((log2 n) ^ 2) ≤ log2 k := log2_le_log2 (by positivity) hk_ge_sq
      rwa [log2_pow_base (by linarith)] at h1
    have hklogk_ge : log2 n * log2 (log2 n) * Real.sqrt k ≤ (k : ℝ) * log2 k := by
      have h1 : log2 n * Real.sqrt k ≤ (k : ℝ) := by
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ))]
      calc log2 n * log2 (log2 n) * Real.sqrt k
          = (log2 n * Real.sqrt k) * log2 (log2 n) := by ring
        _ ≤ (k : ℝ) * (2 * log2 (log2 n)) := by nlinarith
        _ ≤ (k : ℝ) * log2 k := by gcongr
    have hp_ge_half : (2 : ℝ) ^ Real.sqrt k / 2 ≤ (pSeq k : ℝ) := by
      have hlt : (2 : ℝ) ^ Real.sqrt k - 1 < (pSeq k : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt k := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ Real.sqrt k := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      linarith
    have hdiff_ge : (Real.log 2 / 8) * ((2 : ℝ) ^ (-Real.sqrt k) / Real.sqrt k) ≤
        (2 : ℝ) ^ (-Real.sqrt k) - (2 : ℝ) ^ (-Real.sqrt (k + 1)) := by
      have hsqrt_diff : 1 / (2 * Real.sqrt (k + 1)) ≤ Real.sqrt (k + 1) - Real.sqrt k := by
        have hpos1 : 0 < Real.sqrt (k + 1) := Real.sqrt_pos.mpr (by positivity)
        have hpos0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by positivity)
        have hmul : (Real.sqrt (k + 1) - Real.sqrt k) * (Real.sqrt (k + 1) + Real.sqrt k) = 1 := by
          nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ))]
        rw [div_le_iff₀ (by linarith)]
        have hle2 : Real.sqrt (k + 1) + Real.sqrt k ≤ 2 * Real.sqrt (k + 1) := by
          linarith [Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)]
        nlinarith
      have hsqrt_ratio : Real.sqrt k ≤ Real.sqrt (k + 1) ∧ Real.sqrt (k + 1) ≤ 2 * Real.sqrt k := by
        refine ⟨Real.sqrt_le_sqrt (by linarith), ?_⟩
        rw [Real.sqrt_le_left (by positivity)]
        have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ))]
      set δ : ℝ := Real.sqrt (k + 1) - Real.sqrt k
      have hδ0 : 0 ≤ δ := sub_nonneg.mpr hsqrt_ratio.1
      have h1_sub_exp : δ * Real.log 2 / (1 + δ * Real.log 2) ≤ 1 - Real.exp (-δ * Real.log 2) := by
        have hpos : 0 < 1 + δ * Real.log 2 := by positivity
        have h := Real.add_one_le_exp (δ * Real.log 2)
        have hinv : Real.exp (-δ * Real.log 2) ≤ (1 + δ * Real.log 2)⁻¹ := by
          rw [show -δ * Real.log 2 = -(δ * Real.log 2) by ring, Real.exp_neg]
          exact inv_anti₀ (by positivity) (by linarith)
        have heq : 1 - (1 + δ * Real.log 2)⁻¹ = δ * Real.log 2 / (1 + δ * Real.log 2) := by
          field_simp [hpos.ne']; ring
        linarith
      have hδ_le1 : δ * Real.log 2 ≤ 1 := by
        have hδ1 : δ ≤ 1 := by
          have : Real.sqrt (k + 1) ≤ Real.sqrt k + 1 := by
            rw [Real.sqrt_le_left (by positivity)]
            have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
            nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ)), Real.sqrt_nonneg k]
          linarith
        have hlog2_lt1 : Real.log 2 ≤ 1 := log_two_lt_one.le
        calc δ * Real.log 2 ≤ 1 * 1 := mul_le_mul hδ1 hlog2_lt1 log_two_pos.le zero_le_one
          _ = 1 := one_mul 1
      have hpow_fac : (2 : ℝ) ^ (-Real.sqrt k) - (2 : ℝ) ^ (-Real.sqrt (k + 1)) =
          (2 : ℝ) ^ (-Real.sqrt k) * (1 - Real.exp (-δ * Real.log 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          mul_one_sub, ← Real.exp_add]
        dsimp [δ]; ring_nf
      rw [hpow_fac]
      have hpow_pos : 0 < (2 : ℝ) ^ (-Real.sqrt k) := Real.rpow_pos_of_pos (by norm_num) _
      have h1 : 1 + δ * Real.log 2 ≤ 2 := by linarith
      have h2 : 1 / (4 * Real.sqrt k) ≤ δ := by
        calc 1 / (4 * Real.sqrt k) ≤ 1 / (2 * Real.sqrt (k + 1)) :=
              one_div_le_one_div_of_le (by positivity) (by linarith [hsqrt_ratio.2])
          _ ≤ δ := hsqrt_diff
      have h3 : 1 ≤ δ * (4 * Real.sqrt k) := (div_le_iff₀ (by positivity)).mp h2
      have h4 : Real.log 2 * (1 + δ * Real.log 2) ≤ (δ * Real.log 2) * (8 * Real.sqrt k) := by
        have hstep : Real.log 2 * (1 + δ * Real.log 2) ≤
            Real.log 2 * (2 * (δ * (4 * Real.sqrt k))) :=
          mul_le_mul_of_nonneg_left (by linarith) log_two_pos.le
        linarith
      calc (Real.log 2 / 8) * ((2 : ℝ) ^ (-Real.sqrt k) / Real.sqrt k)
          = (2 : ℝ) ^ (-Real.sqrt k) * (Real.log 2 / (8 * Real.sqrt k)) := by ring
        _ ≤ (2 : ℝ) ^ (-Real.sqrt k) * (δ * Real.log 2 / (1 + δ * Real.log 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hpow_pos.le
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            exact h4
        _ ≤ (2 : ℝ) ^ (-Real.sqrt k) * (1 - Real.exp (-δ * Real.log 2)) := by gcongr
    have hprod_eq : (pSeq k : ℝ) * alphaSeq k ^ 2 = 1 / ((pSeq k : ℝ) * ((k : ℝ) * log2 k)) := by
      rw [alphaSeq_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk2 h), one_div, inv_pow, mul_pow,
        Real.sq_sqrt (by positivity), one_div]
      field_simp [hp_pos.ne']
    rw [hprod_eq]
    have h_inv_pow : ((2 : ℝ) ^ Real.sqrt k)⁻¹ = (2 : ℝ) ^ (-Real.sqrt k) :=
      (Real.rpow_neg (by norm_num) _).symm
    have hstep_ratio : 2 * ((2 : ℝ) ^ (-Real.sqrt k) / Real.sqrt k) ≤
        (16 / Real.log 2) * ((2 : ℝ) ^ (-Real.sqrt k) - (2 : ℝ) ^ (-Real.sqrt (k + 1))) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ log_two_pos]
      linarith
    calc 1 / ((pSeq k : ℝ) * ((k : ℝ) * log2 k))
        ≤ 1 / (((2 : ℝ) ^ Real.sqrt k / 2) * (log2 n * log2 (log2 n) * Real.sqrt k)) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            exact mul_le_mul hp_ge_half hklogk_ge (by positivity) (by positivity)
      _ = (1 / (log2 n * log2 (log2 n))) * (2 * ((2 : ℝ) ^ (-Real.sqrt k) / Real.sqrt k)) := by
            rw [← h_inv_pow]; field_simp [log_two_ne_zero]
      _ ≤ (1 / (log2 n * log2 (log2 n))) *
            ((16 / Real.log 2) * ((2 : ℝ) ^ (-Real.sqrt k) - (2 : ℝ) ^ (-Real.sqrt (k + 1)))) := by
            gcongr
  set M : ℕ := Nat.ceil ((log2 ((n : ℝ) + 1)) ^ 2)
  have hsub : s ⊆ Finset.Icc M (max M K) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_Icc]
    exact ⟨Nat.ceil_le.mpr (lt_pSeq_iff.mp hk.2), hk.1.2.trans (le_max_right _ _)⟩
  have htel : ∑ k ∈ Finset.Icc M (max M K),
      ((2 : ℝ) ^ (-Real.sqrt k) - (2 : ℝ) ^ (-Real.sqrt (k + 1))) ≤
      (2 : ℝ) ^ (-Real.sqrt M) := by
    have hsum := congrArg Neg.neg (Finset.sum_Ico_sub (fun m ↦ (2 : ℝ) ^ (-Real.sqrt m))
      (Nat.le_succ_of_le (le_max_left M K)))
    simp only [neg_sub] at hsum
    rw [← Finset.Ico_add_one_right_eq_Icc]
    have h_eq : ∑ k ∈ Finset.Ico M (max M K + 1),
        ((2 : ℝ) ^ (-Real.sqrt k) - (2 : ℝ) ^ (-Real.sqrt (k + 1))) =
        (2 : ℝ) ^ (-Real.sqrt M) - (2 : ℝ) ^ (-Real.sqrt ((max M K + 1 : ℕ) : ℝ)) := by
      simpa using hsum
    rw [h_eq]
    have : 0 ≤ (2 : ℝ) ^ (-Real.sqrt ((max M K + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (by norm_num) _
    linarith
  have hM_bound : (2 : ℝ) ^ (-Real.sqrt M) ≤ 1 / (n : ℝ) := by
    have hM_ge : log2 n ≤ Real.sqrt M := by
      have h1 : (log2 n) ^ 2 ≤ (M : ℝ) := by
        have h2 : (log2 n) ^ 2 ≤ (log2 ((n : ℝ) + 1)) ^ 2 := by
          gcongr; exact log2_le_log2 (by linarith) (by linarith)
        exact h2.trans (Nat.le_ceil _)
      rw [← Real.sqrt_sq (by linarith : 0 ≤ log2 n)]
      exact Real.sqrt_le_sqrt h1
    calc (2 : ℝ) ^ (-Real.sqrt M) ≤ (2 : ℝ) ^ (-log2 n) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = ((2 : ℝ) ^ log2 n)⁻¹ := Real.rpow_neg (by norm_num) _
      _ = 1 / (n : ℝ) := by rw [two_rpow_log2 (by linarith), one_div]
  calc ∑ k ∈ s, (pSeq k : ℝ) * alphaSeq k ^ 2
      ≤ ∑ k ∈ s, (1 / (log2 n * log2 (log2 n))) *
          ((16 / Real.log 2) * ((2 : ℝ) ^ (-Real.sqrt k) - (2 : ℝ) ^ (-Real.sqrt (k + 1)))) :=
          Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.Icc M (max M K), (1 / (log2 n * log2 (log2 n))) *
          ((16 / Real.log 2) * ((2 : ℝ) ^ (-Real.sqrt k) - (2 : ℝ) ^ (-Real.sqrt (k + 1)))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ by
            have : (2 : ℝ) ^ (-Real.sqrt (k + 1)) ≤ (2 : ℝ) ^ (-Real.sqrt k) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (neg_le_neg (Real.sqrt_le_sqrt (by linarith)))
            positivity)
    _ = (1 / (log2 n * log2 (log2 n))) * ((16 / Real.log 2) *
          ∑ k ∈ Finset.Icc M (max M K),
            ((2 : ℝ) ^ (-Real.sqrt k) - (2 : ℝ) ^ (-Real.sqrt (k + 1)))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 / (log2 n * log2 (log2 n))) * ((16 / Real.log 2) * (1 / (n : ℝ))) := by
          gcongr; exact htel.trans hM_bound
    _ ≤ (32 / Real.log 2) / ((n : ℝ) * log2 n * log2 (log2 n)) := by
          have : (16 / Real.log 2) / ((n : ℝ) * log2 n * log2 (log2 n)) ≤
              (32 / Real.log 2) / ((n : ℝ) * log2 n * log2 (log2 n)) := by gcongr; norm_num
          convert this using 1; ring

/-- Low-scale (`d_k < n`) $\ell^2$ sum bound for `III(n)` in Proposition 2.7:
`∑_{k : 2 ≤ k ∧ d_k < n} d_k * a_k^2 ≤ C * n / (log₂ n * log₂ (log₂ n))` for large `n`. -/
theorem low_scale_coeff_sum_le :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∑ k ∈ (Finset.Icc 2 n).filter (fun k ↦ dSeq k < n), (dSeq k : ℝ) * aSeq k ^ 2 ≤
        C * (n : ℝ) / (log2 n * log2 (log2 n)) := by
  refine ⟨44, 16, by norm_num, fun n hn ↦ ?_⟩
  have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
  have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
  set s := (Finset.Icc 2 n).filter (fun k ↦ dSeq k < n)
  set K : ℕ := Nat.floor (log2 n)
  have hK4 : 4 ≤ K := Nat.le_floor hlogn
  have hK_le : (K : ℝ) ≤ log2 n := Nat.floor_le (by linarith)
  have hsub : s ⊆ Finset.Icc 2 K := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_Icc]
    exact ⟨hk.1.1, Nat.le_floor ((dSeq_lt_iff (by omega)).mp hk.2).le⟩
  set M : ℕ := K / 2
  have hsplit : ∑ k ∈ Finset.Icc 2 K, (2 : ℝ) ^ k / ((k : ℝ) * log2 k) =
      ∑ k ∈ Finset.Icc 2 M, (2 : ℝ) ^ k / ((k : ℝ) * log2 k) +
      ∑ k ∈ Finset.Icc (M + 1) K, (2 : ℝ) ^ k / ((k : ℝ) * log2 k) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [Finset.mem_Icc] at hx1 hx2; omega)]
    congr 1; ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hsum1 : ∑ k ∈ Finset.Icc 2 M, (2 : ℝ) ^ k / ((k : ℝ) * log2 k) ≤
      32 * (n : ℝ) / (log2 n * log2 (log2 n)) := by
    have hle : ∑ k ∈ Finset.Icc 2 M, (2 : ℝ) ^ k / ((k : ℝ) * log2 k) ≤
        ∑ k ∈ Finset.range (M + 1), (2 : ℝ) ^ k := by
      calc ∑ k ∈ Finset.Icc 2 M, (2 : ℝ) ^ k / ((k : ℝ) * log2 k)
          ≤ ∑ k ∈ Finset.Icc 2 M, (2 : ℝ) ^ k := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [Finset.mem_Icc] at hk
              have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
              have hlk : 1 ≤ log2 k := by rw [← log2_two]; exact log2_le_log2 (by norm_num) hk2
              exact div_le_self (by positivity) (by nlinarith)
        _ ≤ ∑ k ∈ Finset.range (M + 1), (2 : ℝ) ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
                (fun _ _ _ ↦ by positivity)
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)] at hle
    have hpowM : (2 : ℝ) ^ (M + 1) ≤ 2 * Real.sqrt n := by
      have hM_le : (M : ℝ) ≤ log2 n / 2 := by
        have : (2 * M : ℕ) ≤ K := Nat.mul_div_le K 2
        have : 2 * (M : ℝ) ≤ (K : ℝ) := by exact_mod_cast this
        linarith
      calc (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ (M : ℝ) := by rw [pow_succ', Real.rpow_natCast]
        _ ≤ 2 * (2 : ℝ) ^ (log2 n / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hM_le) (by norm_num)
        _ = 2 * Real.sqrt n := by
            conv_rhs =>
              rw [Real.sqrt_eq_rpow, ← two_rpow_log2 (by linarith : (0 : ℝ) < n)]
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 2; ring
    have hsqrt_le : Real.sqrt n ≤ 16 * (n : ℝ) / (log2 n * log2 (log2 n)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : log2 n ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := log2_le_four_rpow_quarter (by linarith)
      have h2 : log2 (log2 n) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) :=
        (log2_le_log2 (by linarith) (log2_le_self (by linarith))).trans h1
      have h14_rt : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt n := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith),
          show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num]
      have hsq_rt :
          Real.sqrt n * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) = (n : ℝ) := by
        rw [h14_rt, Real.mul_self_sqrt (by linarith)]
      have hprod :
          log2 n * log2 (log2 n) ≤ 16 * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
        have hpos14 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by linarith) _
        calc log2 n * log2 (log2 n)
            ≤ (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) * (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) :=
              mul_le_mul h1 h2 (by linarith) (by positivity)
          _ = 16 * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      calc Real.sqrt n * (log2 n * log2 (log2 n))
          ≤ Real.sqrt n * (16 * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4))) :=
            mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg n)
        _ = 16 * (Real.sqrt n * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4))) := by ring
        _ = 16 * (n : ℝ) := by rw [hsq_rt]
    have h_geom : (2 ^ (M + 1) - 1) / ((2 : ℝ) - 1) ≤ (2 : ℝ) ^ (M + 1) := by linarith
    calc ∑ k ∈ Finset.Icc 2 M, (2 : ℝ) ^ k / ((k : ℝ) * log2 k)
        ≤ (2 ^ (M + 1) - 1) / ((2 : ℝ) - 1) := hle
      _ ≤ (2 : ℝ) ^ (M + 1) := h_geom
      _ ≤ 2 * Real.sqrt n := hpowM
      _ ≤ 2 * (16 * (n : ℝ) / (log2 n * log2 (log2 n))) := by gcongr
      _ = 32 * (n : ℝ) / (log2 n * log2 (log2 n)) := by ring
  have hsum2 : ∑ k ∈ Finset.Icc (M + 1) K, (2 : ℝ) ^ k / ((k : ℝ) * log2 k) ≤
      12 * (n : ℝ) / (log2 n * log2 (log2 n)) := by
    have hdenom : ∀ k ∈ Finset.Icc (M + 1) K,
        (log2 n * log2 (log2 n)) / 4 ≤ (k : ℝ) * log2 k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_ge : log2 n / 2 ≤ (k : ℝ) := by
        have hlt1 : K ≤ 2 * M + 1 := by omega
        have hlt2 : (K : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast hlt1
        have hk1 : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk.1
        have hfl : log2 n < (K : ℝ) + 1 := Nat.lt_floor_add_one (log2 n)
        linarith
      have hlogk_ge : log2 (log2 n) / 2 ≤ log2 k := by
        calc log2 (log2 n) / 2 ≤ log2 (log2 n) - 1 := by linarith
          _ = log2 (log2 n / 2) := by rw [log2_div (by linarith) (by norm_num), log2_two]
          _ ≤ log2 k := log2_le_log2 (by linarith) hk_ge
      nlinarith
    calc ∑ k ∈ Finset.Icc (M + 1) K, (2 : ℝ) ^ k / ((k : ℝ) * log2 k)
        ≤ ∑ k ∈ Finset.Icc (M + 1) K, (2 : ℝ) ^ k / ((log2 n * log2 (log2 n)) / 4) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (hdenom k hk)
      _ ≤ (∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k) / ((log2 n * log2 (log2 n)) / 4) := by
            have hdiv_sum :
                (∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k) / ((log2 n * log2 (log2 n)) / 4) =
                  ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k / ((log2 n * log2 (log2 n)) / 4) := by
              rw [div_eq_mul_inv, Finset.sum_mul]
              refine Finset.sum_congr rfl fun _ _ ↦ (div_eq_mul_inv _ _).symm
            rw [hdiv_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
              (fun _ _ _ ↦ by positivity)
      _ ≤ (2 * (n : ℝ)) / ((log2 n * log2 (log2 n)) / 4) := by
            rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
            gcongr
            have hpowK : (2 : ℝ) ^ K ≤ (n : ℝ) := by
              calc (2 : ℝ) ^ K = (2 : ℝ) ^ (K : ℝ) := by norm_cast
                _ ≤ (2 : ℝ) ^ log2 n := Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_le
                _ = (n : ℝ) := two_rpow_log2 (by linarith)
            rw [pow_succ']; linarith
      _ = 8 * (n : ℝ) / (log2 n * log2 (log2 n)) := by ring
      _ ≤ 12 * (n : ℝ) / (log2 n * log2 (log2 n)) := by gcongr; norm_num
  calc ∑ k ∈ s, (dSeq k : ℝ) * aSeq k ^ 2
      ≤ ∑ k ∈ Finset.Icc 2 K, (dSeq k : ℝ) * aSeq k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ = ∑ k ∈ Finset.Icc 2 K, (2 : ℝ) ^ k / ((k : ℝ) * log2 k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          rw [dSeq, aSeq_sq hk.1]; push_cast; ring
    _ ≤ 44 * (n : ℝ) / (log2 n * log2 (log2 n)) := by
          have h44_eq : 32 * (n : ℝ) / (log2 n * log2 (log2 n)) +
              12 * (n : ℝ) / (log2 n * log2 (log2 n)) =
              44 * (n : ℝ) / (log2 n * log2 (log2 n)) := by ring
          linarith [hsplit, hsum1, hsum2, h44_eq]

end TailScaleBounds

/-! ### 3. Middle-Scale Boundary and Overlap Bounds (Proposition 2.8) -/

section MiddleScaleBounds

/-- Middle-boundary $\ell^2$ sum bound for `𝒳(n)` in Proposition 2.8:
`∑_{k : p_k ≤ n ≤ d_k} p_k * a_k^2 ≤ C * n / (log₂ n * log₂ (log₂ n))` for large `n`. -/
theorem middle_boundary_coeff_sum_le :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k),
        (pSeq k : ℝ) * aSeq k ^ 2 ≤ C * (n : ℝ) / (log2 n * log2 (log2 n)) := by
  refine ⟨1048640, 256, by norm_num, fun n hn ↦ ?_⟩
  have hn_real : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 4 ≤ log2 n := by
    rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) (by linarith)
  have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
  set s := (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k)
  set K : ℕ := Nat.floor (log2 n)
  have hK_le : (K : ℝ) ≤ log2 n := Nat.floor_le (by linarith)
  have hk_bound : ∀ k ∈ s, log2 n ≤ (k : ℝ) ∧ k < (K + 2) ^ 2 := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    refine ⟨(j_le_dSeq_iff (by omega)).mp hk.2.2, ?_⟩
    have h1 := pSeq_le_iff.mp hk.2.1
    have hlog1 : log2 ((n : ℝ) + 1) ≤ (K : ℝ) + 2 := by
      have : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      have h2 : log2 ((n : ℝ) + 1) ≤ log2 (2 * (n : ℝ)) := log2_le_log2 (by positivity) this
      rw [log2_mul (by norm_num) (by linarith), log2_two] at h2
      have h3 : log2 n < (K : ℝ) + 1 := Nat.lt_floor_add_one (log2 n)
      linarith
    have hsq : (k : ℝ) < ((K + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast
      have hpos0 : 0 ≤ log2 ((n : ℝ) + 1) := log2_nonneg (by linarith)
      calc (k : ℝ) < (log2 ((n : ℝ) + 1)) ^ 2 := h1
        _ ≤ ((K : ℝ) + 2) ^ 2 := by nlinarith
    exact_mod_cast hsq
  have hshell_bound : ∑ k ∈ s, (pSeq k : ℝ) ≤
      ∑ m ∈ Finset.range (K + 2), ((2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) := by
    have hsub : s ⊆ (Finset.range (K + 2)).biUnion (fun m ↦ Finset.Ico (m ^ 2) ((m + 1) ^ 2)) := by
      intro k hk
      rw [Finset.mem_biUnion]
      refine ⟨Nat.sqrt k, Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr
        ⟨by simpa [sq] using Nat.sqrt_le k,
          by simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt k⟩⟩
      rw [Nat.sqrt_lt']
      exact (hk_bound k hk).2
    calc ∑ k ∈ s, (pSeq k : ℝ)
        ≤ ∑ k ∈ (Finset.range (K + 2)).biUnion (fun m ↦ Finset.Ico (m ^ 2) ((m + 1) ^ 2)),
            (pSeq k : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ = ∑ m ∈ Finset.range (K + 2),
            ∑ k ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2), (pSeq k : ℝ) := by
          refine Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
          rw [Finset.mem_Ico] at hxi hxj
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have : (i + 1) ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left (by omega) 2
            omega
          · have : (j + 1) ^ 2 ≤ i ^ 2 := Nat.pow_le_pow_left (by omega) 2
            omega
      _ ≤ ∑ m ∈ Finset.range (K + 2), ((2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hcard : (Finset.Ico (m ^ 2) ((m + 1) ^ 2)).card = 2 * m + 1 := by
            rw [Nat.card_Ico]; ring_nf; omega
          have hitem :
              ∀ k ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2), (pSeq k : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
            intro k hk
            rw [Finset.mem_Ico] at hk
            have hsqrt : Real.sqrt k ≤ (m + 1 : ℕ) := by
              rw [Real.sqrt_le_left (by positivity)]
              exact_mod_cast hk.2.le
            calc (pSeq k : ℝ) ≤ (2 : ℝ) ^ Real.sqrt k := Nat.floor_le (by positivity)
              _ ≤ (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt
              _ = (2 : ℝ) ^ (m + 1) := by norm_cast
          calc ∑ k ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2), (pSeq k : ℝ)
              ≤ ∑ _ ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2), (2 : ℝ) ^ (m + 1) :=
                Finset.sum_le_sum hitem
            _ = ((2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) := by
                rw [Finset.sum_const, hcard, nsmul_eq_mul]
  set M_half : ℕ := (K + 2) ^ 2 / 2
  have hsplit : ∑ k ∈ s, (pSeq k : ℝ) * aSeq k ^ 2 =
      ∑ k ∈ s.filter (fun k ↦ k ≤ M_half), (pSeq k : ℝ) * aSeq k ^ 2 +
      ∑ k ∈ s.filter (fun k ↦ M_half < k), (pSeq k : ℝ) * aSeq k ^ 2 := by
    have h0 := (Finset.sum_filter_add_sum_filter_not s (fun k ↦ k ≤ M_half)
      (fun k ↦ (pSeq k : ℝ) * aSeq k ^ 2)).symm
    simpa only [not_le] using h0
  have hbot : ∑ k ∈ s.filter (fun k ↦ k ≤ M_half), (pSeq k : ℝ) * aSeq k ^ 2 ≤
      1048576 * (n : ℝ) / (log2 n * log2 (log2 n)) := by
    have hitem : ∀ k ∈ s.filter (fun k ↦ k ≤ M_half),
        (pSeq k : ℝ) * aSeq k ^ 2 ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hk
      have hk2 : 2 ≤ k := hk.1.1.1
      have hlogk : 1 ≤ log2 k := by
        rw [← log2_two]; exact log2_le_log2 (by norm_num) (by exact_mod_cast hk2)
      have ha_le : aSeq k ^ 2 ≤ 1 := by
        rw [aSeq_sq hk2]
        have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hklk : (1 : ℝ) ≤ (k : ℝ) * log2 k := by nlinarith
        exact div_le_one_of_le₀ hklk (by positivity)
      have hsqrt_le : Real.sqrt k ≤ (3 : ℝ) / 4 * ((K : ℝ) + 2) := by
        rw [Real.sqrt_le_left (by positivity)]
        have hk_le : (k : ℝ) ≤ ((K + 2 : ℕ) : ℝ) ^ 2 / 2 := by
          have : 2 * k ≤ (K + 2) ^ 2 := by omega
          have : 2 * (k : ℝ) ≤ ((K + 2 : ℕ) : ℝ) ^ 2 := by exact_mod_cast this
          linarith
        push_cast at hk_le
        nlinarith [sq_nonneg ((K : ℝ) + 2)]
      have hp_le : (pSeq k : ℝ) ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
        calc (pSeq k : ℝ) ≤ (2 : ℝ) ^ Real.sqrt k := Nat.floor_le (by positivity)
          _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 4 * ((K : ℝ) + 2)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt_le
          _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ (K : ℝ)) ^ ((3 : ℝ) / 4) := by
              rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
          _ ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
              have h2_32 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
                calc (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 4 := by norm_num
              have hpowK : (2 : ℝ) ^ (K : ℝ) ≤ (n : ℝ) := by
                calc (2 : ℝ) ^ (K : ℝ) ≤ (2 : ℝ) ^ log2 n :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_le
                  _ = (n : ℝ) := two_rpow_log2 (by linarith)
              gcongr
      calc (pSeq k : ℝ) * aSeq k ^ 2 ≤ (pSeq k : ℝ) * 1 := by gcongr
        _ = (pSeq k : ℝ) := mul_one _
        _ ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 4) := hp_le
    have hcard_le : ((s.filter (fun k ↦ k ≤ M_half)).card : ℝ) ≤ 4 * (log2 n) ^ 2 := by
      have hsub2 : s.filter (fun k ↦ k ≤ M_half) ⊆ Finset.range ((K + 2) ^ 2) := fun k hk ↦ by
        rw [Finset.mem_filter] at hk; exact Finset.mem_range.mpr (hk_bound k hk.1).2
      calc ((s.filter (fun k ↦ k ≤ M_half)).card : ℝ)
          ≤ ((Finset.range ((K + 2) ^ 2)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub2
        _ = ((K : ℝ) + 2) ^ 2 := by simp
        _ ≤ (2 * log2 n) ^ 2 := by gcongr; linarith
        _ = 4 * (log2 n) ^ 2 := by ring
    calc ∑ k ∈ s.filter (fun k ↦ k ≤ M_half), (pSeq k : ℝ) * aSeq k ^ 2
        ≤ ∑ _ ∈ s.filter (fun k ↦ k ≤ M_half), 4 * (n : ℝ) ^ ((3 : ℝ) / 4) :=
          Finset.sum_le_sum hitem
      _ = ((s.filter (fun k ↦ k ≤ M_half)).card : ℝ) * (4 * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (log2 n) ^ 2) * (4 * (n : ℝ) ^ ((3 : ℝ) / 4)) := by gcongr
      _ ≤ 1048576 * (n : ℝ) / (log2 n * log2 (log2 n)) := by
          rw [le_div_iff₀ (by positivity)]
          have hll_le : log2 (log2 n) ≤ log2 n := log2_le_self (by linarith)
          have h16_bound : log2 n ≤ 16 * (n : ℝ) ^ ((1 : ℝ) / 16) :=
            log2_le_sixteen_rpow_sixteenth (by linarith)
          have hpow4_16 : ((n : ℝ) ^ ((1 : ℝ) / 16)) ^ 4 = (n : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; norm_num
          have h4_16 : (log2 n) ^ 4 ≤ 65536 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
            calc (log2 n) ^ 4 ≤ (16 * (n : ℝ) ^ ((1 : ℝ) / 16)) ^ 4 := by gcongr
              _ = 65536 * ((n : ℝ) ^ ((1 : ℝ) / 16)) ^ 4 := by ring
              _ = 65536 * (n : ℝ) ^ ((1 : ℝ) / 4) := by rw [hpow4_16]
          have hprod_n' : (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) := by
            rw [← Real.rpow_add (by linarith), show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num,
              Real.rpow_one]
          have h4' : (log2 n) ^ 3 * log2 (log2 n) ≤ 65536 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
            calc (log2 n) ^ 3 * log2 (log2 n) ≤ (log2 n) ^ 3 * log2 n := by gcongr
              _ = (log2 n) ^ 4 := by ring
              _ ≤ 65536 * (n : ℝ) ^ ((1 : ℝ) / 4) := h4_16
          have hnonneg34 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (by linarith) _
          calc ((4 * (log2 n) ^ 2) * (4 * (n : ℝ) ^ ((3 : ℝ) / 4))) *
                (log2 n * log2 (log2 n))
              = 16 * (n : ℝ) ^ ((3 : ℝ) / 4) * ((log2 n) ^ 3 * log2 (log2 n)) := by ring
            _ ≤ 16 * (n : ℝ) ^ ((3 : ℝ) / 4) * (65536 * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
                gcongr
            _ = 1048576 * ((n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by ring
            _ = 1048576 * (n : ℝ) := by rw [hprod_n']
  have htop : ∑ k ∈ s.filter (fun k ↦ M_half < k), (pSeq k : ℝ) * aSeq k ^ 2 ≤
      64 * (n : ℝ) / (log2 n * log2 (log2 n)) := by
    have hdenom_top : ∀ k ∈ s.filter (fun k ↦ M_half < k),
        ((log2 n) ^ 2 / 2) * log2 (log2 n) ≤ (k : ℝ) * log2 k := by
      intro k hk
      rw [Finset.mem_filter] at hk
      have hk_ge_M : (log2 n) ^ 2 / 2 ≤ (k : ℝ) := by
        have hlt_nat : (K + 2) ^ 2 < 2 * (k + 1) := by omega
        have hlt : log2 n < (K : ℝ) + 1 := Nat.lt_floor_add_one (log2 n)
        have h1 : (log2 n) ^ 2 ≤ ((K : ℝ) + 1) ^ 2 := by gcongr
        have h2 : ((K + 2 : ℕ) : ℝ) ^ 2 ≤ 2 * (((k + 1 : ℕ) : ℝ)) := by
          exact_mod_cast (Nat.le_of_lt hlt_nat)
        push_cast at h2
        nlinarith
      have hlogk_ge : log2 (log2 n) ≤ log2 k :=
        log2_le_log2 (by linarith) (hk_bound k hk.1).1
      exact mul_le_mul hk_ge_M hlogk_ge (by linarith) (by positivity)
    have hshell_top : ∑ k ∈ s.filter (fun k ↦ M_half < k), (pSeq k : ℝ) ≤
        24 * (n : ℝ) * log2 n := by
      have hpowK : (2 : ℝ) ^ K ≤ (n : ℝ) := by
        calc (2 : ℝ) ^ K = (2 : ℝ) ^ (K : ℝ) := by norm_cast
          _ ≤ (2 : ℝ) ^ log2 n := Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_le
          _ = (n : ℝ) := two_rpow_log2 (by linarith)
      calc ∑ k ∈ s.filter (fun k ↦ M_half < k), (pSeq k : ℝ)
          ≤ ∑ k ∈ s, (pSeq k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ by positivity)
        _ ≤ ∑ m ∈ Finset.range (K + 2), ((2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) := hshell_bound
        _ ≤ ∑ m ∈ Finset.range (K + 2), ((2 * (K + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm_le : m ≤ K + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            gcongr
        _ = ((2 * (K + 1) + 1 : ℕ) : ℝ) * (2 * ∑ m ∈ Finset.range (K + 2), (2 : ℝ) ^ m) := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [pow_add, pow_one]; ring
        _ ≤ ((2 * (K + 1) + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (K + 2)) := by
            rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
            gcongr; linarith
        _ ≤ 24 * (n : ℝ) * log2 n := by
            have h2K : ((2 * (K + 1) + 1 : ℕ) : ℝ) ≤ 3 * log2 n := by
              push_cast; linarith
            have hpow : (2 : ℝ) * (2 : ℝ) ^ (K + 2) = 8 * (2 : ℝ) ^ K := by
              rw [pow_succ', pow_succ']; ring
            rw [hpow]
            nlinarith
    calc ∑ k ∈ s.filter (fun k ↦ M_half < k), (pSeq k : ℝ) * aSeq k ^ 2
        ≤ ∑ k ∈ s.filter (fun k ↦ M_half < k),
            (pSeq k : ℝ) / (((log2 n) ^ 2 / 2) * log2 (log2 n)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk' := Finset.mem_filter.mp hk
            rw [Finset.mem_filter, Finset.mem_Icc] at hk'
            rw [aSeq_sq hk'.1.1.1, mul_one_div]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (hdenom_top k hk)
      _ = (∑ k ∈ s.filter (fun k ↦ M_half < k), (pSeq k : ℝ)) /
            (((log2 n) ^ 2 / 2) * log2 (log2 n)) := by
            symm
            rw [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ ↦ (div_eq_mul_inv _ _).symm
      _ ≤ (24 * (n : ℝ) * log2 n) / (((log2 n) ^ 2 / 2) * log2 (log2 n)) :=
            div_le_div_of_nonneg_right hshell_top (by positivity)
      _ = 48 * (n : ℝ) / (log2 n * log2 (log2 n)) := by
            field_simp [(by linarith : log2 n ≠ 0), (by linarith : log2 (log2 n) ≠ 0)]; norm_num
      _ ≤ 64 * (n : ℝ) / (log2 n * log2 (log2 n)) := by gcongr; norm_num
  have htot_eq : 1048576 * (n : ℝ) / (log2 n * log2 (log2 n)) +
      64 * (n : ℝ) / (log2 n * log2 (log2 n)) =
      1048640 * (n : ℝ) / (log2 n * log2 (log2 n)) := by ring
  linarith [hsplit, hbot, htop, htot_eq]

private lemma middle_overlap_inner_unif {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hC₀ : ∀ j : ℕ, 16 ≤ j →
      |∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k), aSeq k ^ 2 -
        sigmaSq / 2| ≤ C₀ / (log2 j * log2 (log2 j)))
    {n j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
      aSeq k ^ 2 ≤ C₀ + 17 := by
  rw [Finset.mem_Icc] at hj
  by_cases hj16 : 16 ≤ j
  · have hsub : (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n) ⊆
        (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hk_le_j : k ≤ 2 * j := by
        have h1 := (pSeq_le_iff.mp hk.2.1).le
        have hj_real : (16 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj16
        have hpos0 : 0 ≤ log2 ((j : ℝ) + 1) := log2_nonneg (by linarith)
        have hsq_2j : (log2 ((j : ℝ) + 1)) ^ 2 ≤ 2 * (j : ℝ) := by
          by_cases hj169 : (169 : ℝ) ≤ (j : ℝ)
          · have h13 : (13 : ℝ) ≤ Real.sqrt j := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13)]
              exact Real.sqrt_le_sqrt (by linarith)
            have hlj1 : log2 ((j : ℝ) + 1) ≤ log2 (2 * (j : ℝ)) :=
              log2_le_log2 (by positivity) (by linarith)
            rw [log2_mul (by norm_num) (by linarith), log2_two] at hlj1
            have hlj : log2 j ≤ 4 * (j : ℝ) ^ ((1 : ℝ) / 4) :=
              log2_le_four_rpow_quarter (by linarith)
            have hpow2 : ((j : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt j := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
              congr 1; norm_num
            have hsq_j : Real.sqrt j * Real.sqrt j = (j : ℝ) := Real.mul_self_sqrt (by linarith)
            have hq_le : (j : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt j := by
              have h14 : (1 : ℝ) ≤ (j : ℝ) ^ ((1 : ℝ) / 4) :=
                Real.one_le_rpow (by linarith) (by norm_num)
              have : (j : ℝ) ^ ((1 : ℝ) / 4) ≤ ((j : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith
              linarith
            calc (log2 ((j : ℝ) + 1)) ^ 2 ≤ (1 + 4 * (j : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith
              _ = 1 + 8 * (j : ℝ) ^ ((1 : ℝ) / 4) + 16 * ((j : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
              _ = 1 + 8 * (j : ℝ) ^ ((1 : ℝ) / 4) + 16 * Real.sqrt j := by rw [hpow2]
              _ ≤ 1 + 8 * Real.sqrt j + 16 * Real.sqrt j := by linarith
              _ ≤ 2 * (j : ℝ) := by nlinarith
          · by_cases hj32 : 32 ≤ j
            · have hj32_r : (32 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj32
              have hle256 : (j : ℝ) + 1 ≤ 256 := by linarith
              have hlog8 : log2 ((j : ℝ) + 1) ≤ 8 := by
                have h256 : log2 256 = 8 := by
                  have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
                  rw [this, log2_pow]; norm_num
                rw [← h256]; exact log2_le_log2 (by positivity) hle256
              nlinarith
            · have hle32 : (j : ℝ) + 1 ≤ 32 := by
                have : j + 1 ≤ 32 := by omega
                exact_mod_cast this
              have hlog5 : log2 ((j : ℝ) + 1) ≤ 5 := by
                have h32 : log2 32 = 5 := by
                  have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
                  rw [this, log2_pow]; norm_num
                rw [← h32]; exact log2_le_log2 (by positivity) hle32
              nlinarith
        have : (k : ℝ) ≤ 2 * (j : ℝ) := by linarith
        exact_mod_cast this
      exact ⟨⟨hk.1.1, by omega⟩, hk.2.1, hk.2.2.1⟩
    have hb := (abs_le.mp (hC₀ j hj16)).2
    have hj_real : (16 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj16
    have hlj : 4 ≤ log2 j := by
      rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hj_real
    have hllj : 2 ≤ log2 (log2 j) := by
      rw [← log2_four]; exact log2_le_log2 (by norm_num) hlj
    have hdiv : C₀ / (log2 j * log2 (log2 j)) ≤ C₀ :=
      div_le_self hC₀_pos.le (by nlinarith)
    have hsig : sigmaSq / 2 ≤ 1 := by
      have := log_two_lt_one
      rw [sigmaSq_def]; nlinarith [log_two_pos]
    calc ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
            aSeq k ^ 2
        ≤ ∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k), aSeq k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ C₀ + 17 := by linarith
  · push Not at hj16
    have hsub16 :
        (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n) ⊆
          Finset.Icc 2 16 := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      refine ⟨hk.1.1, ?_⟩
      have hp15 : pSeq k ≤ 15 := by omega
      have hk_lt := pSeq_le_iff.mp hp15
      have h15_1 : ((15 : ℕ) : ℝ) + 1 = 16 := by norm_num
      rw [h15_1, log2_sixteen] at hk_lt
      have : (k : ℝ) < 16 := by nlinarith
      exact_mod_cast this.le
    calc ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
            aSeq k ^ 2
        ≤ ∑ k ∈ Finset.Icc 2 16, aSeq k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub16 (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ ∑ _ ∈ Finset.Icc 2 16, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
          have hlk : 1 ≤ log2 k := by
            rw [← log2_two]; exact log2_le_log2 (by norm_num) hk2
          rw [aSeq_sq hk.1]
          exact div_le_one_of_le₀ (by nlinarith) (by positivity)
      _ = ((Finset.Icc 2 16).card : ℝ) := by simp
      _ ≤ C₀ + 17 := by
          simp only [Nat.card_Icc]
          norm_num; linarith

private lemma middle_overlap_inner_lg3 {n j : ℕ} (hlogn : 20 ≤ log2 n)
    (hloglogn : 4 ≤ log2 (log2 n)) (hj : j ∈ Finset.Icc 1 n)
    (hj_lo : (n : ℝ) / (log2 n) ^ 2 ≤ (j : ℝ)) :
    ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
      aSeq k ^ 2 ≤
      4 / (log2 n * log2 (log2 n)) + (Real.log 2) ^ 2 * (lg3 n - lg3 j) := by
  rw [Finset.mem_Icc] at hj
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set A : ℕ := Nat.ceil (log2 j)
  set B : ℕ := Nat.floor (log2 n)
  have h17 : ((17 : ℕ) : ℝ) ≤ log2 n := by push_cast; linarith
  have hB17 : 17 ≤ B := Nat.le_floor h17
  have hlogj_ge : log2 n / 2 ≤ log2 j := by
    have h1 : log2 ((n : ℝ) / (log2 n) ^ 2) ≤ log2 j := log2_le_log2 (by positivity) hj_lo
    rw [log2_div hn_pos (by positivity), log2_pow_base (by linarith)] at h1
    push_cast at h1
    have h2 : 4 * log2 (log2 n) ≤ log2 n := by
      have hpow : (log2 n) ^ 4 ≤ (2 : ℝ) ^ (log2 n) := by
        set m : ℕ := Nat.floor (log2 n)
        have hm17 : 17 ≤ m := Nat.le_floor h17
        obtain ⟨d, hmd⟩ := Nat.exists_eq_add_of_le hm17
        have hlt : log2 n < m + 1 := Nat.lt_floor_add_one (log2 n)
        have hmle : (m : ℝ) ≤ log2 n := Nat.floor_le (by linarith)
        have hstep := seventeen_add_succ_pow_four_le_two_pow d
        rw [← hmd] at hstep
        calc (log2 n) ^ 4 ≤ (m + 1 : ℝ) ^ 4 := by gcongr
          _ ≤ (2 : ℝ) ^ m := hstep
          _ = (2 : ℝ) ^ (m : ℝ) := by norm_cast
          _ ≤ (2 : ℝ) ^ (log2 n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hmle
      rw [two_rpow_log2 hn_pos] at hpow
      have hlog4 := log2_le_log2 (by positivity) hpow
      rw [log2_pow_base (by linarith)] at hlog4
      push_cast at hlog4
      linarith
    linarith
  have hloglogj_ge : log2 (log2 n) / 2 ≤ log2 (log2 j) := by
    calc log2 (log2 n) / 2 ≤ log2 (log2 n) - 1 := by linarith
      _ = log2 (log2 n / 2) := by rw [log2_div (by linarith) (by norm_num), log2_two]
      _ ≤ log2 (log2 j) := log2_le_log2 (by linarith) hlogj_ge
  have hj_ge4 : (4 : ℝ) ≤ (j : ℝ) := by
    have hlj2 : (2 : ℝ) ≤ log2 j := by linarith
    calc (4 : ℝ) = (2 : ℝ) ^ log2 4 := (two_rpow_log2 (by norm_num)).symm
      _ ≤ (2 : ℝ) ^ log2 j :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [log2_four]; linarith)
      _ = (j : ℝ) := two_rpow_log2 (by exact_mod_cast (by omega : 0 < j))
  have hlg_nn : 0 ≤ (Real.log 2) ^ 2 * (lg3 n - lg3 j) := by
    have hj_le_n : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj.2
    have hmono := lg3_monotoneOn (mem_Ici.mpr hj_ge4) (mem_Ici.mpr (by linarith)) hj_le_n
    nlinarith [sq_nonneg (Real.log 2)]
  by_cases hAB : A ≤ B
  · have hsub_AB :
        (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n) ⊆
          Finset.Icc A B := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      exact ⟨Nat.ceil_le.mpr ((j_le_dSeq_iff hj.1).mp hk.2.2.1),
        Nat.le_floor ((dSeq_lt_iff (by omega)).mp hk.2.2.2).le⟩
    have hA_lo : log2 j ≤ (A : ℝ) := Nat.le_ceil _
    have hB_le : (B : ℝ) ≤ log2 n := Nat.floor_le (by linarith)
    have hA2 : 2 ≤ A := by
      have : (2 : ℝ) ≤ (A : ℝ) := by linarith
      exact_mod_cast this
    have hB2 : 2 < B := lt_of_lt_of_le (by norm_num) hB17
    calc ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
            aSeq k ^ 2
        ≤ ∑ k ∈ Finset.Icc A B, aSeq k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_AB (fun _ _ _ ↦ sq_nonneg _)
      _ = ∑ k ∈ Finset.Icc A B, 1 / ((k : ℝ) * log2 k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk; exact aSeq_sq (by omega)
      _ ≤ 1 / ((A : ℝ) * log2 A) +
            Real.log 2 * (Real.log (Real.log B) - Real.log (Real.log A)) :=
          sum_Icc_inv_mul_log2_le hA2 hAB
      _ = 1 / ((A : ℝ) * log2 A) +
            (Real.log 2) ^ 2 * (log2 (log2 B) - log2 (log2 A)) := by
          rw [log_two_mul_log_log_sub_eq_lg3 (by linarith : (2 : ℝ) < (A : ℝ))
            (by exact_mod_cast hB2)]
      _ ≤ 4 / (log2 n * log2 (log2 n)) + (Real.log 2) ^ 2 * (lg3 n - lg3 j) := by
          have hA_term : 1 / ((A : ℝ) * log2 A) ≤ 4 / (log2 n * log2 (log2 n)) := by
            have hlogA_pos : 0 < log2 A := log2_pos (by linarith : (1 : ℝ) < (A : ℝ))
            rw [div_le_div_iff₀ (mul_pos (by linarith) hlogA_pos) (by positivity)]
            have hlogj_A : log2 (log2 j) ≤ log2 A := log2_le_log2 (by linarith) hA_lo
            have h1 : (log2 n / 2) * (log2 (log2 n) / 2) ≤ (A : ℝ) * log2 A :=
              mul_le_mul (hlogj_ge.trans hA_lo) (hloglogj_ge.trans hlogj_A)
                (by linarith) (by linarith)
            linarith
          have hlg_term : log2 (log2 B) - log2 (log2 A) ≤ lg3 n - lg3 j := by
            have hB1 : log2 B ≤ log2 (log2 n) :=
              log2_le_log2 (by exact_mod_cast (by omega : 0 < B)) hB_le
            have h1 : log2 (log2 B) ≤ lg3 n :=
              log2_le_log2 (log2_pos (by exact_mod_cast (by omega : 1 < B))) hB1
            have hA1 : log2 (log2 j) ≤ log2 A := log2_le_log2 (by linarith) hA_lo
            have h2 : lg3 j ≤ log2 (log2 A) := log2_le_log2 (by linarith) hA1
            linarith
          gcongr
  · push Not at hAB
    have hempty : (Finset.Icc 2 (n + 1)).filter
        (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, hjk, hkn⟩
      have h1 : A ≤ k := Nat.ceil_le.mpr ((j_le_dSeq_iff hj.1).mp hjk)
      have h2 : k ≤ B := Nat.le_floor ((dSeq_lt_iff (by omega)).mp hkn).le
      omega
    rw [hempty, Finset.sum_empty]
    positivity

/-- Middle-overlap $\ell^2$ sum bound for `-Y(n)` in Proposition 2.8:
`∑_{j=1}^n ∑_{k : p_k ≤ j ≤ d_k ∧ d_k < n} a_k^2 ≤ C * n * lg₃ n / (log₂ n * log₂ (log₂ n))`. -/
theorem middle_overlap_coeff_sum_le :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∑ j ∈ Finset.Icc 1 n,
        ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
          aSeq k ^ 2 ≤ C * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := sum_aSeq_sq_sub_half_sigmaSq_abs_le
  refine ⟨C₀ + 64 + 32 / (Real.log 2) ^ 2, 1048576, by positivity, fun n hn ↦ ?_⟩
  have hn_real : (1048576 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_base : log2 1048576 = 20 := by
    have : (1048576 : ℝ) = (2 : ℝ) ^ (20 : ℕ) := by norm_num
    rw [this, log2_pow]; norm_num
  have hlogn : 20 ≤ log2 n := by rw [← hlog2_base]; exact log2_le_log2 (by norm_num) hn_real
  have hloglogn : 4 ≤ log2 (log2 n) := by
    have hlog2_16 : log2 16 = 4 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, log2_pow]; norm_num
    rw [← hlog2_16]; exact log2_le_log2 (by norm_num) (by linarith)
  have hlg3n : 1 ≤ lg3 n := by
    rw [← lg3_sixteen]
    exact lg3_monotoneOn (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by linarith)) (by linarith)
  have hlogn_le_n : log2 n ≤ (n : ℝ) := log2_le_self (by linarith)
  have hll_le_l : log2 (log2 n) ≤ log2 n := log2_le_self (by linarith)
  set sJ := Finset.Icc 1 n
  set p1 : ℕ → Prop := fun j ↦ (j : ℝ) < (n : ℝ) / (log2 n) ^ 2
  set p2 : ℕ → Prop :=
    fun j ↦ (n : ℝ) / (log2 n) ^ 2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ (n : ℝ) / log2 (log2 n)
  set p3 : ℕ → Prop := fun j ↦ (n : ℝ) / log2 (log2 n) < (j : ℝ)
  have hpart : ∑ j ∈ sJ,
      ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
        aSeq k ^ 2 =
      ∑ j ∈ sJ.filter p1,
        ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
          aSeq k ^ 2 +
      ∑ j ∈ sJ.filter p2,
        ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
          aSeq k ^ 2 +
      ∑ j ∈ sJ.filter p3,
        ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
          aSeq k ^ 2 := by
    have h1 := (Finset.sum_filter_add_sum_filter_not sJ p1
      (fun j ↦ ∑ k ∈ (Finset.Icc 2 (n + 1)).filter
        (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n), aSeq k ^ 2)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (sJ.filter (fun j ↦ ¬ p1 j))
      (fun j : ℕ ↦ (j : ℝ) ≤ (n : ℝ) / log2 (log2 n))
      (fun j ↦ ∑ k ∈ (Finset.Icc 2 (n + 1)).filter
        (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n), aSeq k ^ 2)).symm
    have hf2 :
        (sJ.filter (fun j ↦ ¬ p1 j)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (n : ℝ) / log2 (log2 n)) =
          sJ.filter p2 := by
      ext j; simp only [Finset.mem_filter, p1, p2, not_lt]; tauto
    have hf3 :
        (sJ.filter (fun j ↦ ¬ p1 j)).filter (fun j : ℕ ↦ ¬ (j : ℝ) ≤ (n : ℝ) / log2 (log2 n)) =
          sJ.filter p3 := by
      ext j; simp only [Finset.mem_filter, p1, p3, not_lt, not_le]; constructor
      · rintro ⟨⟨hj, _⟩, h⟩; exact ⟨hj, h⟩
      · rintro ⟨hj, h⟩
        refine ⟨⟨hj, ?_⟩, h⟩
        have hsq : log2 (log2 n) ≤ (log2 n) ^ 2 := by nlinarith
        have : (n : ℝ) / (log2 n) ^ 2 ≤ (n : ℝ) / log2 (log2 n) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
        linarith
    rw [h1, h2, hf2, hf3]; ring
  have hS1 : ∑ j ∈ sJ.filter p1,
      ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
        aSeq k ^ 2 ≤ (C₀ + 17) * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n)) := by
    have hcard1 : ((sJ.filter p1).card : ℝ) ≤ (n : ℝ) / (log2 n) ^ 2 := by
      have hsub1 : sJ.filter p1 ⊆ Finset.Icc 1 (Nat.floor ((n : ℝ) / (log2 n) ^ 2)) := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        rw [Finset.mem_Icc]
        exact ⟨hj.1.1, Nat.le_floor hj.2.le⟩
      calc ((sJ.filter p1).card : ℝ)
          ≤ ((Finset.Icc 1 (Nat.floor ((n : ℝ) / (log2 n) ^ 2))).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub1
        _ = (Nat.floor ((n : ℝ) / (log2 n) ^ 2) : ℝ) := by simp
        _ ≤ (n : ℝ) / (log2 n) ^ 2 := Nat.floor_le (by positivity)
    calc ∑ j ∈ sJ.filter p1,
          ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
            aSeq k ^ 2
        ≤ ∑ _ ∈ sJ.filter p1, (C₀ + 17) :=
          Finset.sum_le_sum fun j hj ↦
            middle_overlap_inner_unif hC₀_pos hC₀ (Finset.mem_filter.mp hj).1
      _ = ((sJ.filter p1).card : ℝ) * (C₀ + 17) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) / (log2 n) ^ 2) * (C₀ + 17) := by gcongr
      _ ≤ (C₀ + 17) * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n)) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hpos_nc : (0 : ℝ) < (n : ℝ) * (C₀ + 17) := by positivity
          have h1 : (n : ℝ) * (C₀ + 17) * (log2 n * log2 (log2 n)) ≤
              (n : ℝ) * (C₀ + 17) * (log2 n) ^ 2 := by
            have : log2 n * log2 (log2 n) ≤ (log2 n) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_left this hpos_nc.le
          have h2 : (n : ℝ) * (C₀ + 17) * (log2 n) ^ 2 ≤
              (C₀ + 17) * (n : ℝ) * lg3 n * (log2 n) ^ 2 := by
            have : (n : ℝ) * (C₀ + 17) ≤ (C₀ + 17) * (n : ℝ) * lg3 n := by nlinarith
            exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
          linarith
  have hS2 : ∑ j ∈ sJ.filter p2,
      ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
        aSeq k ^ 2 ≤ (4 + 16) * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n)) := by
    have hcard2 : ((sJ.filter p2).card : ℝ) ≤ (n : ℝ) / log2 (log2 n) := by
      have hsub2 : sJ.filter p2 ⊆ Finset.Icc 1 (Nat.floor ((n : ℝ) / log2 (log2 n))) := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        rw [Finset.mem_Icc]
        exact ⟨hj.1.1, Nat.le_floor hj.2.2⟩
      calc ((sJ.filter p2).card : ℝ)
          ≤ ((Finset.Icc 1 (Nat.floor ((n : ℝ) / log2 (log2 n)))).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub2
        _ = (Nat.floor ((n : ℝ) / log2 (log2 n)) : ℝ) := by simp
        _ ≤ (n : ℝ) / log2 (log2 n) := Nat.floor_le (by positivity)
    have hitem2 : ∀ j ∈ sJ.filter p2,
        ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
          aSeq k ^ 2 ≤ (4 + 16) / log2 n := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hb := (triple_log_bound_Icc_sq hn hj.2.1 hj.1.2).2
      have hconst : (Real.log 2) ^ 2 * (16 / (Real.log 2) ^ 2) = 16 := by
        field_simp [log_two_ne_zero]
      have h1 : 4 / (log2 n * log2 (log2 n)) ≤ 4 / log2 n :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      calc ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
              aSeq k ^ 2
          ≤ 4 / (log2 n * log2 (log2 n)) + (Real.log 2) ^ 2 * (lg3 n - lg3 j) :=
            middle_overlap_inner_lg3 hlogn hloglogn (Finset.mem_Icc.mpr hj.1) hj.2.1
        _ ≤ 4 / log2 n + (Real.log 2) ^ 2 * ((16 / (Real.log 2) ^ 2) / log2 n) := by gcongr
        _ = (4 + 16) / log2 n := by
            rw [mul_div_assoc', hconst]; ring
    calc ∑ j ∈ sJ.filter p2,
          ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
            aSeq k ^ 2
        ≤ ∑ _ ∈ sJ.filter p2, (4 + 16) / log2 n := Finset.sum_le_sum hitem2
      _ = ((sJ.filter p2).card : ℝ) * ((4 + 16) / log2 n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) / log2 (log2 n)) * ((4 + 16) / log2 n) := by gcongr
      _ ≤ (4 + 16) * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n)) := by
          rw [div_mul_div_comm, mul_comm (log2 (log2 n)) (log2 n)]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith
  have hS3 : ∑ j ∈ sJ.filter p3,
      ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
        aSeq k ^ 2 ≤ (4 + 8) * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n)) := by
    have hcard3 : ((sJ.filter p3).card : ℝ) ≤ (n : ℝ) := by
      have h1 : (sJ.filter p3).card ≤ sJ.card := Finset.card_filter_le _ _
      have h2 : sJ.card = n := by simp [sJ]
      exact_mod_cast (h1.trans_eq h2)
    have hitem3 : ∀ j ∈ sJ.filter p3,
        ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
          aSeq k ^ 2 ≤ (4 + 8) * lg3 n / (log2 n * log2 (log2 n)) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hj_lo2 : (n : ℝ) / (log2 n) ^ 2 ≤ (j : ℝ) := by
        have hsq : log2 (log2 n) ≤ (log2 n) ^ 2 := by nlinarith
        have h1 : (n : ℝ) / (log2 n) ^ 2 ≤ (n : ℝ) / log2 (log2 n) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
        linarith
      have hb := (triple_log_bound_Icc_loglog hn hj.2.le hj.1.2).2
      have hconst : (Real.log 2) ^ 2 * (8 / (Real.log 2) ^ 2) = 8 := by
        field_simp [log_two_ne_zero]
      have h1 : 4 / (log2 n * log2 (log2 n)) ≤ 4 * lg3 n / (log2 n * log2 (log2 n)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
              aSeq k ^ 2
          ≤ 4 / (log2 n * log2 (log2 n)) + (Real.log 2) ^ 2 * (lg3 n - lg3 j) :=
            middle_overlap_inner_lg3 hlogn hloglogn (Finset.mem_Icc.mpr hj.1) hj_lo2
        _ ≤ 4 * lg3 n / (log2 n * log2 (log2 n)) +
              (Real.log 2) ^ 2 * ((8 / (Real.log 2) ^ 2) * (lg3 n / (log2 n * log2 (log2 n)))) := by
            gcongr
        _ = (4 + 8) * lg3 n / (log2 n * log2 (log2 n)) := by
            have : (Real.log 2) ^ 2 *
                ((8 / (Real.log 2) ^ 2) * (lg3 n / (log2 n * log2 (log2 n)))) =
                8 * lg3 n / (log2 n * log2 (log2 n)) := by
              rw [← mul_assoc, hconst]; ring
            rw [this]; ring
    calc ∑ j ∈ sJ.filter p3,
          ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
            aSeq k ^ 2
        ≤ ∑ _ ∈ sJ.filter p3, (4 + 8) * lg3 n / (log2 n * log2 (log2 n)) :=
          Finset.sum_le_sum hitem3
      _ = ((sJ.filter p3).card : ℝ) * ((4 + 8) * lg3 n / (log2 n * log2 (log2 n))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((4 + 8) * lg3 n / (log2 n * log2 (log2 n))) := by gcongr
      _ = (4 + 8) * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n)) := by ring
  have hsum_consts :
      (C₀ + 17) * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n)) +
      (4 + 16) * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n)) +
      (4 + 8) * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n)) ≤
      (C₀ + 64 + 32 / (Real.log 2) ^ 2) * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n)) := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ (n : ℝ) * lg3 n := by positivity
    have : 0 < 32 / (Real.log 2) ^ 2 := by positivity
    nlinarith
  linarith [hpart, hS1, hS2, hS3, hsum_consts]

end MiddleScaleBounds

end Papers.arxiv_2610_22073
