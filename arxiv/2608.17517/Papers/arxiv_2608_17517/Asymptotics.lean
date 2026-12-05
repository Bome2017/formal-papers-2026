module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shisheng Li, "Asymptotics of the Tchoukaillon array and a conjecture of Beluhov",
arXiv:2608.17517v1, https://arxiv.org/abs/2608.17517. Original paper copyright (c) 2026
Shisheng Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2608_17517.Tracking

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Proof of the Square-Root Law, Main Asymptotic Theorem, and Beluhov's Conjecture

Formalization of Theorem 1 (including Beluhov's conjecture), the square-root law, §6, and Remark
on edge consistency in Shisheng Li, *Asymptotics of the Tchoukaillon array and a conjecture of
Beluhov* (`tchoukaillon.tex`, lines 195–221 and 1003–1141):

1. **Effective reading at `m = ⌊(1 / 4) N^{2/3}⌋₊` (§6)**: for `300 ≤ N = i + j + 1`, validation
   of `10 ≤ m`, no-skipping `2 * m + 1 ≤ R_m`, single-level square-root reading bound
   `|√M - √m R_m| < 3 * N / m + √m`, combined bound `|√M - L_{i, j}| < 5 * N / m + 2 * √m`,
   and explicit square-root error `< 41 * N^{1/3}` (extended uniformly to `< 45 * N^{1/3}` for all
   `i, j : ℕ`).
2. **Main theorem, Beluhov's conjecture, and equivalence (§1.4 & §6)**: uniform effective bound
   `|Ч_{i, j} - (π i + 2 j + 2)^2 / (4 π)| < 90 * N^{4/3}` (`< 82 * N^{4/3}` for `300 ≤ N`),
   `Filter.cofinite` big-`O` and density forms, Beluhov's conjecture
   `Ч_{i, j} - (π i + 2 j)^2 / (4 π) =o(N^2)`, general exponent equivalence
   `√Ч - L = O(N^α) ↔ Ч - L^2 = O(N^{α + 1})`, and edge consistency along column `0` and row `0`.

## Main declarations

- `abs_sqrt_tchoukaillon_sub_linear_lt_of_ge`, `abs_sqrt_tchoukaillon_sub_linear_lt`: explicit
  effective and global square-root error bounds (`41 N^{1/3}` for `N ≥ 300`, `45 N^{1/3}` overall).
- `abs_tchoukaillon_sub_main_lt_of_ge`, `abs_tchoukaillon_sub_main_lt`: explicit effective and
  global main-term error bounds (`82 N^{4/3}` for `N ≥ 300`, `90 N^{4/3}` overall).
- `sqrt_tchoukaillon_sub_linear_isBigO`, `tchoukaillon_sub_main_isBigO`,
  `tchoukaillon_sub_density_isBigO`: square-root law, main theorem, and density asymptotic forms.
- `tchoukaillon_sub_beluhov_isBigO`, `tchoukaillon_beluhov_isLittleO`: Beluhov's conjecture in
  both `O(N^{4/3})` and `o(N^2)` forms.
- `isBigO_tchoukaillon_sub_main_iff_sqrt`: general equivalence between `√Ч - L = O(N^α)` and
  `Ч - (π i + 2 j + 2)^2 / (4 π) = O(N^{α + 1})`.
- `tchoukaillon_col_zero_sub_main_isBigO`, `tchoukaillon_row_zero_sub_main_isBigO`,
  `tchoukaillonNumber_sub_main_isBigO`: consistency along column `0` and row `0`.

## Source correspondence

- §1.4 & §6 (, `\eqref{eq:main}`, `\eqref{eq:sqrtintro}`, ,
  `\eqref{eq:sqrtmain}`, `\eqref{eq:readexp}`, `\eqref{eq:allexp}`, lines 195–221 and 1003–1118):
  `abs_sqrt_tchoukaillon_sub_linear_lt_of_ge`, `abs_sqrt_tchoukaillon_sub_linear_lt`,
  `abs_tchoukaillon_sub_main_lt_of_ge`, `abs_tchoukaillon_sub_main_lt`,
  `sqrt_tchoukaillon_sub_linear_isBigO`, `tchoukaillon_sub_main_isBigO`,
  `tchoukaillon_sub_density_isBigO`, `tchoukaillon_sub_beluhov_isBigO`,
  `tchoukaillon_beluhov_isLittleO`, `isBigO_tchoukaillon_sub_main_iff_sqrt`.
- §6 (, lines 1123–1141): `tchoukaillon_col_zero_sub_main_isBigO`,
  `tchoukaillon_row_zero_sub_main_isBigO`, `tchoukaillonNumber_sub_main_isBigO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17517

open scoped Asymptotics

/-! ### §6 Square-root law and main theorem -/

private lemma rpow_two_third_eq_sq_one_third {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((2 : ℝ) / 3) = (x ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_two_third_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = x ^ (2 : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((2 : ℝ) / 3) * (3 : ℕ) = 2 by norm_num,
    Real.rpow_two]

private lemma rpow_four_third_eq_mul {x : ℝ} (hx : 0 < x) :
    x ^ ((4 : ℝ) / 3) = x * x ^ ((1 : ℝ) / 3) := by
  rw [show ((4 : ℝ) / 3) = 1 + (1 : ℝ) / 3 by norm_num, Real.rpow_add hx, Real.rpow_one]

private lemma mul_rpow_one_third_two_third {x : ℝ} (hx : 0 < x) :
    x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) = x := by
  rw [← Real.rpow_add hx]
  norm_num

private lemma sqrt_pi_lt_1773 : Real.sqrt Real.pi < (1773 : ℝ) / 1000 := by
  refine (Real.sqrt_lt' (by norm_num)).mpr ?_
  linarith [Real.pi_lt_d4]

private lemma rpow_two_third_gt_40 {N : ℝ} (hN : 300 ≤ N) : 40 < N ^ ((2 : ℝ) / 3) := by
  have hN_nonneg : 0 ≤ N := by linarith
  have hpow_nonneg : 0 ≤ N ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hN_nonneg _
  have hlt : (40 : ℝ) ^ (3 : ℕ) < (N ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
    rw [rpow_two_third_cube hN_nonneg]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 3 hpow_nonneg hlt

private noncomputable def optLevel (i j : ℕ) : ℕ :=
  ⌊(1 / 4 : ℝ) * ((i + j + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)⌋₊

private lemma optLevel_ge_ten {i j : ℕ} (hN : 300 ≤ i + j + 1) :
    10 ≤ optLevel i j := by
  have hN_r : (300 : ℝ) ≤ ((i + j + 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have h40 := rpow_two_third_gt_40 hN_r
  refine Nat.le_floor ?_
  linarith

private lemma optLevel_sqrt_le (i j : ℕ) :
    Real.sqrt (optLevel i j : ℝ) ≤
      (1 / 2 : ℝ) * ((i + j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
  let N : ℝ := ((i + j + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hm_le : (optLevel i j : ℝ) ≤ (1 / 4 : ℝ) * N ^ ((2 : ℝ) / 3) :=
    Nat.floor_le (by positivity)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, ← rpow_two_third_eq_sq_one_third hN_pos.le]
  linarith

private lemma optLevel_div_lt {i j : ℕ} (hN : 300 ≤ i + j + 1) :
    ((i + j + 1 : ℕ) : ℝ) / (optLevel i j : ℝ) <
      8 * ((i + j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
  let N : ℝ := ((i + j + 1 : ℕ) : ℝ)
  have hN_r : (300 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hN
  have hN_pos : 0 < N := by linarith
  have h40 := rpow_two_third_gt_40 hN_r
  have hm_gt : (1 / 8 : ℝ) * N ^ ((2 : ℝ) / 3) < (optLevel i j : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 / 4 : ℝ) * N ^ ((2 : ℝ) / 3))
    change (1 / 4 : ℝ) * N ^ ((2 : ℝ) / 3) < (optLevel i j : ℝ) + 1 at hlt
    linarith
  have hm_pos : (0 : ℝ) < (optLevel i j : ℝ) := by
    have h10 : (10 : ℝ) ≤ (optLevel i j : ℝ) := by exact_mod_cast optLevel_ge_ten hN
    linarith
  rw [div_lt_iff₀ hm_pos]
  calc
    N = N ^ ((1 : ℝ) / 3) * N ^ ((2 : ℝ) / 3) := (mul_rpow_one_third_two_third hN_pos).symm
    _ = 8 * N ^ ((1 : ℝ) / 3) * ((1 / 8 : ℝ) * N ^ ((2 : ℝ) / 3)) := by ring
    _ < 8 * N ^ ((1 : ℝ) / 3) * (optLevel i j : ℝ) := by
        refine mul_lt_mul_of_pos_left hm_gt ?_
        have : 0 < N ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
        positivity

private lemma optLevel_no_skip {i j : ℕ} (hN : 300 ≤ i + j + 1) :
    2 * optLevel i j + 1 ≤ tchoukaillonWidthR i j (optLevel i j) := by
  let N : ℝ := ((i + j + 1 : ℕ) : ℝ)
  let m : ℕ := optLevel i j
  have hm10 : 10 ≤ m := optLevel_ge_ten hN
  have hm2 : 2 ≤ m := by omega
  have hN_r : (300 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hN
  have hN_pos : 0 < N := by linarith
  have h40 := rpow_two_third_gt_40 hN_r
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
    linarith
  have hm_le : (m : ℝ) ≤ (1 / 4 : ℝ) * N ^ ((2 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hsqrt_m_le : Real.sqrt (m : ℝ) ≤ (1 / 2 : ℝ) * N ^ ((1 : ℝ) / 3) := optLevel_sqrt_le i j
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_pi_lt := sqrt_pi_lt_1773
  have htrack := (abs_lt.mp (abs_tchoukaillonWidthR_sub_profile_lt (i := i) (j := j) (m := m)
    (by omega))).1
  have hprof := div_sqrt_pi_lt_tchoukaillonProfileR (i := i) (j := j) hm2
  have hden_le : Real.sqrt (Real.pi * (m : ℝ)) ≤
      (1773 / 1000 : ℝ) * ((1 / 2 : ℝ) * N ^ ((1 : ℝ) / 3)) := by
    rw [Real.sqrt_mul Real.pi_pos.le]
    exact mul_le_mul hsqrt_pi_lt.le hsqrt_m_le hsqrt_m_pos.le (by positivity)
  have hden_pos : 0 < Real.sqrt (Real.pi * (m : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos hm_pos)
  have hfrac_ge : N / ((1773 / 1000 : ℝ) * ((1 / 2 : ℝ) * N ^ ((1 : ℝ) / 3))) ≤
      N / Real.sqrt (Real.pi * (m : ℝ)) :=
    div_le_div_of_nonneg_left hN_pos.le hden_pos hden_le
  have hN_div_eq : N / ((1773 / 1000 : ℝ) * ((1 / 2 : ℝ) * N ^ ((1 : ℝ) / 3))) =
      (2000 / 1773 : ℝ) * N ^ ((2 : ℝ) / 3) := by
    have h13_pos : 0 < N ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
    have hprod : N ^ ((1 : ℝ) / 3) * N ^ ((2 : ℝ) / 3) = N := mul_rpow_one_third_two_third hN_pos
    rw [div_eq_iff (by positivity)]
    calc
      N = N ^ ((1 : ℝ) / 3) * N ^ ((2 : ℝ) / 3) := hprod.symm
      _ = (2000 / 1773 : ℝ) * N ^ ((2 : ℝ) / 3) *
            ((1773 / 1000 : ℝ) * ((1 / 2 : ℝ) * N ^ ((1 : ℝ) / 3))) := by ring
  rw [hN_div_eq] at hfrac_ge
  have hR_gt : (2 * (m : ℝ) + 1 : ℝ) < (tchoukaillonWidthR i j m : ℝ) := by
    change N / Real.sqrt (Real.pi * (m : ℝ)) < tchoukaillonProfileR i j m at hprof
    linarith
  have hR_nat : 2 * m + 1 < tchoukaillonWidthR i j m := by exact_mod_cast hR_gt
  dsimp only [m] at hR_nat
  omega

private lemma reading_error_scalar {N m R M : ℝ} (hm : 10 ≤ m) (hN : 0 < N) (_hM : 0 ≤ M)
    (hR : 21 ≤ R) (hR_lt : R < (6 / 5 : ℝ) * (N / Real.sqrt m))
    (hlow : (m - 2) * R ^ 2 ≤ M) (hhigh : M < m * R * (R + 1) + 1 / 2) :
    |Real.sqrt M - Real.sqrt m * R| < 3 * N / m + Real.sqrt m := by
  have hm_pos : 0 < m := by linarith
  have hsqrt_m : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have h1m : (1 - 2 / m) ^ 2 ≤ 1 - 2 / m := by
    have hsq : (1 - 2 / m) ^ 2 = 1 - 4 / m + 4 / m ^ 2 := by ring
    have hcmp : 4 / m ^ 2 ≤ 2 / m := by
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      nlinarith
    have h42 : 1 - 4 / m + 2 / m = 1 - 2 / m := by ring
    linarith
  have hlow_sq : (Real.sqrt m * R * (1 - 2 / m)) ^ 2 ≤ M := by
    have hmul : (Real.sqrt m * R * (1 - 2 / m)) ^ 2 = m * R ^ 2 * (1 - 2 / m) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]
    have hfactor : (m - 2) * R ^ 2 = m * R ^ 2 * (1 - 2 / m) := by
      field_simp [hm_pos.ne']
    rw [hmul]
    refine le_trans ?_ hlow
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left h1m (by positivity)
  have hlow_sqrt : Real.sqrt m * R * (1 - 2 / m) ≤ Real.sqrt M :=
    Real.le_sqrt_of_sq_le hlow_sq
  have h2R_lt : 2 * R / Real.sqrt m < 3 * N / m := by
    have hdiv1 : 2 * R / Real.sqrt m < 2 * ((6 / 5 : ℝ) * (N / Real.sqrt m)) / Real.sqrt m := by
      gcongr
    have hdiv2 : 2 * ((6 / 5 : ℝ) * (N / Real.sqrt m)) / Real.sqrt m = (12 / 5 : ℝ) * N / m := by
      field_simp [hsqrt_m.ne', hm_pos.ne']
      rw [Real.sq_sqrt hm_pos.le]
      ring
    have h3 : (12 / 5 : ℝ) * N / m < 3 * N / m := by
      gcongr
      norm_num
    linarith
  have hlow_final : Real.sqrt m * R - (3 * N / m + Real.sqrt m) < Real.sqrt M := by
    have hrew : Real.sqrt m * R * (1 - 2 / m) = Real.sqrt m * R - 2 * R / Real.sqrt m := by
      have hm_sq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm_pos.le
      have hsq' : Real.sqrt m * m = Real.sqrt m * (Real.sqrt m * Real.sqrt m) := by rw [hm_sq]
      field_simp [hsqrt_m.ne', hm_pos.ne']
      nlinarith [hm_sq]
    linarith
  have hhigh_sq : M < (Real.sqrt m * R + Real.sqrt m) ^ 2 := by
    have hexp : (Real.sqrt m * R + Real.sqrt m) ^ 2 = m * R * (R + 1) + m * R + m := by
      have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
      nlinarith [hsq]
    have hmR : (1 / 2 : ℝ) < m * R + m := by nlinarith
    linarith
  have hhigh_sqrt : Real.sqrt M < Real.sqrt m * R + Real.sqrt m :=
    (Real.sqrt_lt' (by positivity)).mpr hhigh_sq
  have hdiv_pos : 0 < 3 * N / m := by positivity
  rw [abs_lt]
  constructor <;> linarith

private lemma optLevel_reading_lt {i j : ℕ} (hN : 300 ≤ i + j + 1) :
    |Real.sqrt (tchoukaillon i j : ℝ) -
        Real.sqrt (optLevel i j : ℝ) * (tchoukaillonWidthR i j (optLevel i j) : ℝ)| <
      3 * ((i + j + 1 : ℕ) : ℝ) / (optLevel i j : ℝ) + Real.sqrt (optLevel i j : ℝ) := by
  let N : ℝ := ((i + j + 1 : ℕ) : ℝ)
  let m : ℕ := optLevel i j
  let R : ℕ := tchoukaillonWidthR i j m
  have hm10 : 10 ≤ m := optLevel_ge_ten hN
  have hm2 : 2 ≤ m := by omega
  have hN_r : (300 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hN
  have hN_pos : 0 < N := by linarith
  have hm_real : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hno_skip : 2 * m + 1 ≤ R := optLevel_no_skip hN
  have hR_ge : (21 : ℝ) ≤ (R : ℝ) := by
    have : 21 ≤ R := by omega
    exact_mod_cast this
  have hL_bound := tchoukaillonLinear_le_mul_N i j
  have hprof_upper := sqrt_mul_tchoukaillonProfileR_sub_lt (i := i) (j := j) hm2
  have hsqrt_pi_lt := sqrt_pi_lt_1773
  have hsqrt_m_Rbar_lt_N : Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m < N := by
    have hm1_ge9 : (9 : ℝ) ≤ (m : ℝ) - 1 := by linarith
    have hdiv9 : N / ((m : ℝ) - 1) ≤ N / 9 :=
      div_le_div_of_nonneg_left hN_pos.le (by positivity) hm1_ge9
    have hpi_part : Real.sqrt Real.pi / 2 * N < (1773 / 2000 : ℝ) * N := by
      have : Real.sqrt Real.pi / 2 < (1773 / 2000 : ℝ) := by linarith
      exact mul_lt_mul_of_pos_right this hN_pos
    change tchoukaillonLinear i j ≤ Real.sqrt Real.pi / 2 * N at hL_bound
    change Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m - tchoukaillonLinear i j <
      N / ((m : ℝ) - 1) at hprof_upper
    linarith
  have hRbar_lt : tchoukaillonProfileR i j m < N / Real.sqrt (m : ℝ) := by
    rwa [lt_div_iff₀ hsqrt_m, mul_comm]
  have htrack_up := (abs_lt.mp (abs_tchoukaillonWidthR_sub_profile_lt (i := i) (j := j) (m := m)
    (by omega))).2
  have hN_div_sqrtm_ge : 80 ≤ N / Real.sqrt (m : ℝ) := by
    have hsqrt_m_le : Real.sqrt (m : ℝ) ≤ (1 / 2 : ℝ) * N ^ ((1 : ℝ) / 3) := optLevel_sqrt_le i j
    have h40 := rpow_two_third_gt_40 hN_r
    rw [le_div_iff₀ hsqrt_m]
    calc
      80 * Real.sqrt (m : ℝ) ≤ 80 * ((1 / 2 : ℝ) * N ^ ((1 : ℝ) / 3)) := by linarith
      _ = 40 * N ^ ((1 : ℝ) / 3) := by ring
      _ ≤ N ^ ((2 : ℝ) / 3) * N ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right h40.le (Real.rpow_nonneg hN_pos.le _)
      _ = N := by rw [mul_comm]; exact mul_rpow_one_third_two_third hN_pos
  have hR_lt : (R : ℝ) < (6 / 5 : ℝ) * (N / Real.sqrt (m : ℝ)) := by
    linarith
  obtain ⟨hlow, hhigh⟩ := tchoukaillon_singleLevel_bounds (i := i) (j := j) (m := m) (by omega)
    hno_skip
  exact reading_error_scalar hm_real hN_pos (Nat.cast_nonneg _) hR_ge hR_lt hlow hhigh

/-- Effective square-root law for `300 ≤ i + j + 1`:
`|√(tchoukaillon i j) - tchoukaillonLinear i j| < 41 * (i + j + 1)^{1/3}`. -/
theorem abs_sqrt_tchoukaillon_sub_linear_lt_of_ge {i j : ℕ} (hN : 300 ≤ i + j + 1) :
    |Real.sqrt (tchoukaillon i j : ℝ) - tchoukaillonLinear i j| <
      41 * ((i + j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
  let N : ℝ := ((i + j + 1 : ℕ) : ℝ)
  let m : ℕ := optLevel i j
  let R : ℕ := tchoukaillonWidthR i j m
  have hm10 : 10 ≤ m := optLevel_ge_ten hN
  have hm2 : 2 ≤ m := by omega
  have hm_real : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hread := optLevel_reading_lt hN
  have htrack : Real.sqrt (m : ℝ) * |(R : ℝ) - tchoukaillonProfileR i j m| <
      Real.sqrt (m : ℝ) := by
    have := abs_tchoukaillonWidthR_sub_profile_lt (i := i) (j := j) (m := m) (by omega)
    exact mul_lt_of_lt_one_right (Real.sqrt_pos.mpr hm_pos) this
  have htrack' : |Real.sqrt (m : ℝ) * (R : ℝ) - Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m| <
      Real.sqrt (m : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hm_pos)]
    exact htrack
  have hprof_lt : |Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m - tchoukaillonLinear i j| <
      2 * N / (m : ℝ) := by
    have hpos_diff : 0 < Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m - tchoukaillonLinear i j :=
      sub_pos.mpr (tchoukaillonLinear_lt_sqrt_mul_tchoukaillonProfileR hm2)
    rw [abs_of_pos hpos_diff]
    have h1 := sqrt_mul_tchoukaillonProfileR_sub_lt (i := i) (j := j) hm2
    have h2 : N / ((m : ℝ) - 1) ≤ 2 * N / (m : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hm_pos]
      calc
        N * (m : ℝ) ≤ N * (2 * ((m : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) hN_pos.le
        _ = 2 * N * ((m : ℝ) - 1) := by ring
    change Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m - tchoukaillonLinear i j <
      N / ((m : ℝ) - 1) at h1
    linarith
  have htri1 :
      |Real.sqrt (tchoukaillon i j : ℝ) - tchoukaillonLinear i j| ≤
        |Real.sqrt (tchoukaillon i j : ℝ) - Real.sqrt (m : ℝ) * (R : ℝ)| +
          |Real.sqrt (m : ℝ) * (R : ℝ) - Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m| +
          |Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m - tchoukaillonLinear i j| := by
    have ha := abs_sub_le (Real.sqrt (tchoukaillon i j : ℝ)) (Real.sqrt (m : ℝ) * (R : ℝ))
      (Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m)
    have hb := abs_sub_le (Real.sqrt (tchoukaillon i j : ℝ))
      (Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m) (tchoukaillonLinear i j)
    linarith
  have hsum_err : |Real.sqrt (tchoukaillon i j : ℝ) - tchoukaillonLinear i j| <
      5 * N / (m : ℝ) + 2 * Real.sqrt (m : ℝ) := by
    have hread' :
        |Real.sqrt (tchoukaillon i j : ℝ) - Real.sqrt (m : ℝ) * (R : ℝ)| <
          3 * N / (m : ℝ) + Real.sqrt (m : ℝ) := hread
    have hdiv_add : 3 * N / (m : ℝ) + 2 * N / (m : ℝ) = 5 * N / (m : ℝ) := by ring
    linarith
  have hdiv8 : N / (m : ℝ) < 8 * N ^ ((1 : ℝ) / 3) := optLevel_div_lt hN
  have hsqrtm : Real.sqrt (m : ℝ) ≤ (1 / 2 : ℝ) * N ^ ((1 : ℝ) / 3) := optLevel_sqrt_le i j
  have h5 : 5 * N / (m : ℝ) = 5 * (N / (m : ℝ)) := by ring
  linarith

/-- Global explicit square-root error bound holding uniformly for all `i, j : ℕ`:
`|√(tchoukaillon i j) - tchoukaillonLinear i j| < 45 * (i + j + 1)^{1/3}`. -/
theorem abs_sqrt_tchoukaillon_sub_linear_lt (i j : ℕ) :
    |Real.sqrt (tchoukaillon i j : ℝ) - tchoukaillonLinear i j| <
      45 * ((i + j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
  let N : ℝ := ((i + j + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; positivity
  by_cases hN : 300 ≤ i + j + 1
  · have h41 := abs_sqrt_tchoukaillon_sub_linear_lt_of_ge hN
    have hpow : 0 < N ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
    linarith
  · have hN_lt300 : N < 300 := by dsimp [N]; exact_mod_cast (by omega : i + j + 1 < 300)
    have hsqrt_le : Real.sqrt (tchoukaillon i j : ℝ) ≤ N := sqrt_tchoukaillon_le_add_one i j
    have hlin_pos : 0 < tchoukaillonLinear i j := tchoukaillonLinear_pos i j
    have hlin_lt : tchoukaillonLinear i j < N := tchoukaillonLinear_lt_N i j
    have hdiff_lt_N : |Real.sqrt (tchoukaillon i j : ℝ) - tchoukaillonLinear i j| < N := by
      have hsqrt_nn : 0 ≤ Real.sqrt (tchoukaillon i j : ℝ) := Real.sqrt_nonneg _
      rw [abs_lt]
      constructor <;> linarith
    have hpow23_lt : N ^ ((2 : ℝ) / 3) < 45 := by
      have hcube : (N ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) < (45 : ℝ) ^ (3 : ℕ) := by
        rw [rpow_two_third_cube hN_pos.le]
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hcube
    have h13_pos : 0 < N ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
    have hN_lt_45 : N < 45 * N ^ ((1 : ℝ) / 3) := by
      calc
        N = N ^ ((2 : ℝ) / 3) * N ^ ((1 : ℝ) / 3) := by
            rw [mul_comm]; exact (mul_rpow_one_third_two_third hN_pos).symm
        _ < 45 * N ^ ((1 : ℝ) / 3) := mul_lt_mul_of_pos_right hpow23_lt h13_pos
    exact hdiff_lt_N.trans hN_lt_45

private lemma tchoukaillon_sub_main_eq_mul (i j : ℕ) :
    (tchoukaillon i j : ℝ) - (Real.pi * (i : ℝ) + 2 * (j : ℝ) + 2) ^ 2 / (4 * Real.pi) =
      (Real.sqrt (tchoukaillon i j : ℝ) - tchoukaillonLinear i j) *
        (Real.sqrt (tchoukaillon i j : ℝ) + tchoukaillonLinear i j) := by
  have hM_nn : 0 ≤ (tchoukaillon i j : ℝ) := Nat.cast_nonneg _
  rw [← tchoukaillonLinear_sq]
  conv_lhs => rw [← Real.sq_sqrt hM_nn]
  ring

/-- Effective main asymptotic bound for `300 ≤ i + j + 1`:
`|tchoukaillon i j - (π i + 2 j + 2)^2 / (4 π)| < 82 * (i + j + 1)^{4/3}`. -/
theorem abs_tchoukaillon_sub_main_lt_of_ge {i j : ℕ} (hN : 300 ≤ i + j + 1) :
    |(tchoukaillon i j : ℝ) - (Real.pi * (i : ℝ) + 2 * (j : ℝ) + 2) ^ 2 / (4 * Real.pi)| <
      82 * ((i + j + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) := by
  let N : ℝ := ((i + j + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hdiff_sq := tchoukaillon_sub_main_eq_mul i j
  have hsum_pos : 0 < Real.sqrt (tchoukaillon i j : ℝ) + tchoukaillonLinear i j := by
    linarith [Real.sqrt_nonneg (tchoukaillon i j : ℝ), tchoukaillonLinear_pos i j]
  have hsum_lt : Real.sqrt (tchoukaillon i j : ℝ) + tchoukaillonLinear i j < 2 * N := by
    linarith [sqrt_tchoukaillon_le_add_one i j, tchoukaillonLinear_lt_N i j]
  have h41 := abs_sqrt_tchoukaillon_sub_linear_lt_of_ge hN
  rw [hdiff_sq, abs_mul, abs_of_pos hsum_pos]
  calc
    |Real.sqrt (tchoukaillon i j : ℝ) - tchoukaillonLinear i j| *
        (Real.sqrt (tchoukaillon i j : ℝ) + tchoukaillonLinear i j)
      < (41 * N ^ ((1 : ℝ) / 3)) * (2 * N) :=
        mul_lt_mul'' h41 hsum_lt (abs_nonneg _) hsum_pos.le
    _ = 82 * (N * N ^ ((1 : ℝ) / 3)) := by ring
    _ = 82 * N ^ ((4 : ℝ) / 3) := by rw [rpow_four_third_eq_mul hN_pos]

/-- Global uniform main asymptotic bound holding for all `i, j : ℕ`:
`|tchoukaillon i j - (π i + 2 j + 2)^2 / (4 π)| < 90 * (i + j + 1)^{4/3}`. -/
theorem abs_tchoukaillon_sub_main_lt (i j : ℕ) :
    |(tchoukaillon i j : ℝ) - (Real.pi * (i : ℝ) + 2 * (j : ℝ) + 2) ^ 2 / (4 * Real.pi)| <
      90 * ((i + j + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) := by
  let N : ℝ := ((i + j + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hdiff_sq := tchoukaillon_sub_main_eq_mul i j
  have hsum_pos : 0 < Real.sqrt (tchoukaillon i j : ℝ) + tchoukaillonLinear i j := by
    linarith [Real.sqrt_nonneg (tchoukaillon i j : ℝ), tchoukaillonLinear_pos i j]
  have hsum_lt : Real.sqrt (tchoukaillon i j : ℝ) + tchoukaillonLinear i j < 2 * N := by
    linarith [sqrt_tchoukaillon_le_add_one i j, tchoukaillonLinear_lt_N i j]
  have h45 := abs_sqrt_tchoukaillon_sub_linear_lt i j
  rw [hdiff_sq, abs_mul, abs_of_pos hsum_pos]
  calc
    |Real.sqrt (tchoukaillon i j : ℝ) - tchoukaillonLinear i j| *
        (Real.sqrt (tchoukaillon i j : ℝ) + tchoukaillonLinear i j)
      < (45 * N ^ ((1 : ℝ) / 3)) * (2 * N) :=
        mul_lt_mul'' h45 hsum_lt (abs_nonneg _) hsum_pos.le
    _ = 90 * (N * N ^ ((1 : ℝ) / 3)) := by ring
    _ = 90 * N ^ ((4 : ℝ) / 3) := by rw [rpow_four_third_eq_mul hN_pos]

/-- Uniform square-root law in `Asymptotics.IsBigO` form along `Filter.cofinite`:
`√(tchoukaillon i j) - tchoukaillonLinear i j = O((i + j + 1)^{1/3})`. -/
theorem sqrt_tchoukaillon_sub_linear_isBigO :
    (fun p : ℕ × ℕ ↦ Real.sqrt (tchoukaillon p.1 p.2 : ℝ) - tchoukaillonLinear p.1 p.2)
      =O[Filter.cofinite] (fun p : ℕ × ℕ ↦ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) := by
  refine Asymptotics.IsBigO.of_bound 45 (Filter.Eventually.of_forall fun p ↦ ?_)
  have hN_nn : 0 ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hN_nn _)]
  exact (abs_sqrt_tchoukaillon_sub_linear_lt p.1 p.2).le

/-- Main theorem (uniform asymptotic formula) along `Filter.cofinite`:
`tchoukaillon i j - (π i + 2 j + 2)^2 / (4 π) = O((i + j + 1)^{4/3})`. -/
theorem tchoukaillon_sub_main_isBigO :
    (fun p : ℕ × ℕ ↦ (tchoukaillon p.1 p.2 : ℝ) -
        (Real.pi * (p.1 : ℝ) + 2 * (p.2 : ℝ) + 2) ^ 2 / (4 * Real.pi))
      =O[Filter.cofinite] (fun p : ℕ × ℕ ↦ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3)) := by
  refine Asymptotics.IsBigO.of_bound 90 (Filter.Eventually.of_forall fun p ↦ ?_)
  have hN_nn : 0 ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hN_nn _)]
  exact (abs_tchoukaillon_sub_main_lt p.1 p.2).le

/-- Density asymptotic form of the main theorem:
`tchoukaillon i j - (i + j + 1)^2 C(i / (i + j + 1)) = O((i + j + 1)^{4/3})`. -/
theorem tchoukaillon_sub_density_isBigO :
    (fun p : ℕ × ℕ ↦ (tchoukaillon p.1 p.2 : ℝ) -
        ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 2 *
          tchoukaillonDensity ((p.1 : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)))
      =O[Filter.cofinite] (fun p : ℕ × ℕ ↦ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3)) := by
  simpa only [mul_tchoukaillonDensity_div] using tchoukaillon_sub_main_isBigO

/-- Uniform asymptotic bound relative to Beluhov's unshifted main term `(π i + 2 j)^2 / (4 π)`:
`tchoukaillon i j - (π i + 2 j)^2 / (4 π) = O((i + j + 1)^{4/3})`. -/
theorem tchoukaillon_sub_beluhov_isBigO :
    (fun p : ℕ × ℕ ↦ (tchoukaillon p.1 p.2 : ℝ) -
        (Real.pi * (p.1 : ℝ) + 2 * (p.2 : ℝ)) ^ 2 / (4 * Real.pi))
      =O[Filter.cofinite] (fun p : ℕ × ℕ ↦ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3)) := by
  have hshift_bigO :
      (fun p : ℕ × ℕ ↦
          (Real.pi * (p.1 : ℝ) + 2 * (p.2 : ℝ) + 2) ^ 2 / (4 * Real.pi) -
            (Real.pi * (p.1 : ℝ) + 2 * (p.2 : ℝ)) ^ 2 / (4 * Real.pi))
        =O[Filter.cofinite] (fun p : ℕ × ℕ ↦ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3)) := by
    refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun p ↦ ?_)
    let N : ℝ := ((p.1 + p.2 + 1 : ℕ) : ℝ)
    have hN_pos : 0 < N := by dsimp [N]; positivity
    have hN1 : (1 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (by omega : 1 ≤ p.1 + p.2 + 1)
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hshift :
        (Real.pi * (p.1 : ℝ) + 2 * (p.2 : ℝ) + 2) ^ 2 / (4 * Real.pi) -
            (Real.pi * (p.1 : ℝ) + 2 * (p.2 : ℝ)) ^ 2 / (4 * Real.pi) =
          ((Real.pi * (p.1 : ℝ) + 2 * (p.2 : ℝ) + 1) / Real.pi) := by
      field_simp [hpi]
      ring
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hnum_le : Real.pi * (p.1 : ℝ) + 2 * (p.2 : ℝ) + 1 ≤ 4 * N := by
      have hi : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have hj : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
      have hN_def : N = (p.1 : ℝ) + (p.2 : ℝ) + 1 := by dsimp [N]; push_cast; ring
      nlinarith
    have hnum_pos : 0 < (Real.pi * (p.1 : ℝ) + 2 * (p.2 : ℝ) + 1) / Real.pi := by positivity
    have hN_le_43 : N ≤ N ^ ((4 : ℝ) / 3) := by
      calc
        N = N * 1 := (mul_one N).symm
        _ ≤ N * N ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hN1 (by norm_num)) hN_pos.le
        _ = N ^ ((4 : ℝ) / 3) := (rpow_four_third_eq_mul hN_pos).symm
    rw [hshift, Real.norm_of_nonneg hnum_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
    calc
      (Real.pi * (p.1 : ℝ) + 2 * (p.2 : ℝ) + 1) / Real.pi ≤ 4 * N / 3 := by gcongr
      _ ≤ 2 * N := by linarith
      _ ≤ 2 * N ^ ((4 : ℝ) / 3) := by linarith
  exact (tchoukaillon_sub_main_isBigO.add hshift_bigO).congr_left fun p ↦ by ring

/-- Helper: `{(i, j) : ℕ × ℕ | i + j + 1 < K}` is finite for any `K : ℕ`. -/
private lemma finite_add_one_lt (K : ℕ) :
    {p : ℕ × ℕ | p.1 + p.2 + 1 < K}.Finite := by
  refine ((Finset.range K ×ˢ Finset.range K).finite_toSet).subset fun p hp ↦ ?_
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio,
    Set.mem_ofPred_eq] at hp ⊢
  omega

/-- Beluhov's conjecture: `tchoukaillon i j - (π i + 2 j)^2 / (4 π) = o((i + j + 1)^2)` along
`Filter.cofinite`. -/
theorem tchoukaillon_beluhov_isLittleO :
    (fun p : ℕ × ℕ ↦ (tchoukaillon p.1 p.2 : ℝ) -
        (Real.pi * (p.1 : ℝ) + 2 * (p.2 : ℝ)) ^ 2 / (4 * Real.pi))
      =o[Filter.cofinite] (fun p : ℕ × ℕ ↦ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 2) := by
  refine tchoukaillon_sub_beluhov_isBigO.trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Filter.Eventually, Filter.mem_cofinite]
  let K : ℕ := ⌈(1 / c) ^ 3⌉₊ + 1
  refine (finite_add_one_lt K).subset fun p hp ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hp ⊢
  by_contra hlt
  have hKp : K ≤ p.1 + p.2 + 1 := Nat.not_lt.mp hlt
  let N : ℝ := ((p.1 + p.2 + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hN_ge_K : (K : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hKp
  have hc3_lt : (1 / c) ^ 3 < (K : ℝ) := by
    have hceil : (1 / c) ^ 3 ≤ (⌈(1 / c) ^ 3⌉₊ : ℝ) := Nat.le_ceil _
    dsimp [K]
    push_cast
    linarith
  have hN1 : (1 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (by omega : 1 ≤ p.1 + p.2 + 1)
  have hN_le_sq : N ≤ N ^ 2 := by nlinarith
  have hpow_gt : (1 / c) ^ 3 < (N ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
    rw [rpow_two_third_cube hN_pos.le]
    linarith
  have h23_gt : 1 / c < N ^ ((2 : ℝ) / 3) :=
    lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg hN_pos.le _) hpow_gt
  have h23_pos : 0 < N ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
  have hinv_le : 1 / N ^ ((2 : ℝ) / 3) ≤ c := by
    rw [div_le_iff₀ h23_pos]
    have hmul : 1 = c * (1 / c) := by field_simp [hc.ne']
    nlinarith [mul_lt_mul_of_pos_left h23_gt hc]
  have hN_split : N ^ 2 = N ^ ((4 : ℝ) / 3) * N ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hN_pos, show (4 : ℝ) / 3 + (2 : ℝ) / 3 = 2 by norm_num, Real.rpow_two]
  have h43_le : N ^ ((4 : ℝ) / 3) ≤ c * N ^ 2 := by
    have hmul : N ^ ((4 : ℝ) / 3) = (1 / N ^ ((2 : ℝ) / 3)) * N ^ 2 := by
      rw [hN_split]; field_simp [h23_pos.ne']
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg N)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _), Real.norm_of_nonneg (sq_nonneg N)] at hp
  linarith

/-- General equivalence of error orders between the square-root form and the entry form: for any
exponent `α : ℝ`,
`√(Ч_{i, j}) - L_{i, j} = O(N^α) ↔ Ч_{i, j} - (π i + 2 j + 2)^2 / (4 π) = O(N^{α + 1})`. -/
theorem isBigO_tchoukaillon_sub_main_iff_sqrt (α : ℝ) :
    (fun p : ℕ × ℕ ↦ Real.sqrt (tchoukaillon p.1 p.2 : ℝ) - tchoukaillonLinear p.1 p.2)
        =O[Filter.cofinite] (fun p : ℕ × ℕ ↦ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ α) ↔
      (fun p : ℕ × ℕ ↦ (tchoukaillon p.1 p.2 : ℝ) -
          (Real.pi * (p.1 : ℝ) + 2 * (p.2 : ℝ) + 2) ^ 2 / (4 * Real.pi))
        =O[Filter.cofinite] (fun p : ℕ × ℕ ↦ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (α + 1)) := by
  have hdiff : ∀ p : ℕ × ℕ,
      (tchoukaillon p.1 p.2 : ℝ) -
          (Real.pi * (p.1 : ℝ) + 2 * (p.2 : ℝ) + 2) ^ 2 / (4 * Real.pi) =
        (Real.sqrt (tchoukaillon p.1 p.2 : ℝ) - tchoukaillonLinear p.1 p.2) *
          (Real.sqrt (tchoukaillon p.1 p.2 : ℝ) + tchoukaillonLinear p.1 p.2) :=
    fun p ↦ tchoukaillon_sub_main_eq_mul p.1 p.2
  have hL_low : ∀ p : ℕ × ℕ,
      ((p.1 + p.2 + 1 : ℕ) : ℝ) / Real.sqrt Real.pi ≤
        Real.sqrt (tchoukaillon p.1 p.2 : ℝ) + tchoukaillonLinear p.1 p.2 := by
    intro p
    have hsqrt_nn : 0 ≤ Real.sqrt (tchoukaillon p.1 p.2 : ℝ) := Real.sqrt_nonneg _
    have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have h2i : 2 * (p.1 : ℝ) ≤ Real.pi * (p.1 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (Nat.cast_nonneg _)
    have hN_le : ((p.1 + p.2 + 1 : ℕ) : ℝ) / Real.sqrt Real.pi ≤ tchoukaillonLinear p.1 p.2 := by
      rw [tchoukaillonLinear_def,
        show ((p.1 + p.2 + 1 : ℕ) : ℝ) / Real.sqrt Real.pi =
          (2 * ((p.1 + p.2 + 1 : ℕ) : ℝ)) / (2 * Real.sqrt Real.pi) by field_simp]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      push_cast
      linarith
    linarith
  have hL_up : ∀ p : ℕ × ℕ,
      Real.sqrt (tchoukaillon p.1 p.2 : ℝ) + tchoukaillonLinear p.1 p.2 ≤
        2 * ((p.1 + p.2 + 1 : ℕ) : ℝ) := by
    intro p
    linarith [sqrt_tchoukaillon_le_add_one p.1 p.2, tchoukaillonLinear_lt_N p.1 p.2]
  constructor
  · intro hsqrt
    rw [Asymptotics.isBigO_iff] at hsqrt ⊢
    obtain ⟨C, hC⟩ := hsqrt
    refine ⟨2 * max C 0, ?_⟩
    filter_upwards [hC] with p hp
    let N : ℝ := ((p.1 + p.2 + 1 : ℕ) : ℝ)
    have hN_pos : 0 < N := by dsimp [N]; positivity
    have hsum_pos : 0 < Real.sqrt (tchoukaillon p.1 p.2 : ℝ) + tchoukaillonLinear p.1 p.2 := by
      linarith [Real.sqrt_nonneg (tchoukaillon p.1 p.2 : ℝ), tchoukaillonLinear_pos p.1 p.2]
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos hsum_pos,
      Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hp
    have hp' : |Real.sqrt (tchoukaillon p.1 p.2 : ℝ) - tchoukaillonLinear p.1 p.2| ≤
        max C 0 * N ^ α :=
      hp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _))
    rw [Real.rpow_add hN_pos, Real.rpow_one]
    calc
      |Real.sqrt (tchoukaillon p.1 p.2 : ℝ) - tchoukaillonLinear p.1 p.2| *
          (Real.sqrt (tchoukaillon p.1 p.2 : ℝ) + tchoukaillonLinear p.1 p.2)
        ≤ (max C 0 * N ^ α) * (2 * N) :=
          mul_le_mul hp' (hL_up p) hsum_pos.le (mul_nonneg (le_max_right _ _)
            (Real.rpow_nonneg hN_pos.le _))
      _ = 2 * max C 0 * (N ^ α * N) := by ring
  · intro hentry
    rw [Asymptotics.isBigO_iff] at hentry ⊢
    obtain ⟨C, hC⟩ := hentry
    have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    refine ⟨Real.sqrt Real.pi * max C 0, ?_⟩
    filter_upwards [hC] with p hp
    let N : ℝ := ((p.1 + p.2 + 1 : ℕ) : ℝ)
    have hN_pos : 0 < N := by dsimp [N]; positivity
    have hsum_pos : 0 < Real.sqrt (tchoukaillon p.1 p.2 : ℝ) + tchoukaillonLinear p.1 p.2 := by
      linarith [Real.sqrt_nonneg (tchoukaillon p.1 p.2 : ℝ), tchoukaillonLinear_pos p.1 p.2]
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos hsum_pos,
      Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _), Real.rpow_add hN_pos,
      Real.rpow_one] at hp
    have hp' :
        |Real.sqrt (tchoukaillon p.1 p.2 : ℝ) - tchoukaillonLinear p.1 p.2| *
            (Real.sqrt (tchoukaillon p.1 p.2 : ℝ) + tchoukaillonLinear p.1 p.2) ≤
          max C 0 * (N ^ α * N) :=
      hp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hmul_low :
        |Real.sqrt (tchoukaillon p.1 p.2 : ℝ) - tchoukaillonLinear p.1 p.2| *
            (N / Real.sqrt Real.pi) ≤
          |Real.sqrt (tchoukaillon p.1 p.2 : ℝ) - tchoukaillonLinear p.1 p.2| *
            (Real.sqrt (tchoukaillon p.1 p.2 : ℝ) + tchoukaillonLinear p.1 p.2) :=
      mul_le_mul_of_nonneg_left (hL_low p) (abs_nonneg _)
    have hdiv_le : |Real.sqrt (tchoukaillon p.1 p.2 : ℝ) - tchoukaillonLinear p.1 p.2| * N ≤
        Real.sqrt Real.pi * max C 0 * N ^ α * N := by
      have h1 : |Real.sqrt (tchoukaillon p.1 p.2 : ℝ) - tchoukaillonLinear p.1 p.2| *
          (N / Real.sqrt Real.pi) * Real.sqrt Real.pi ≤
          max C 0 * (N ^ α * N) * Real.sqrt Real.pi :=
        mul_le_mul_of_nonneg_right (hmul_low.trans hp') hsqrt_pi_pos.le
      rw [mul_assoc, div_mul_cancel₀ _ hsqrt_pi_pos.ne'] at h1
      linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
    exact le_of_mul_le_mul_right (by linarith) hN_pos

/-! ### Edge consistency (Remark) -/

/-- Column-`0` (Flavius Josephus sieve) specialization of the main theorem:
`tchoukaillon i 0 - (π / 4) i^2 = O(i^{4/3})` as `i → ∞`. -/
theorem tchoukaillon_col_zero_sub_main_isBigO :
    (fun i : ℕ ↦ (tchoukaillon i 0 : ℝ) - Real.pi / 4 * (i : ℝ) ^ 2) =O[Filter.atTop]
      (fun i : ℕ ↦ (i : ℝ) ^ ((4 : ℝ) / 3)) := by
  have hmain := tchoukaillon_sub_main_isBigO
  rw [Asymptotics.isBigO_iff] at hmain ⊢
  obtain ⟨C, hC⟩ := hmain
  refine ⟨max C 0 * 2 ^ ((4 : ℝ) / 3) + 2, ?_⟩
  rw [Filter.Eventually, Filter.mem_cofinite] at hC
  have hfin_i : {i : ℕ |
      ¬‖(tchoukaillon i 0 : ℝ) - (Real.pi * (i : ℝ) + 2 * (0 : ℕ) + 2) ^ 2 / (4 * Real.pi)‖ ≤
        C * ‖((i + 0 + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3)‖}.Finite := by
    have hinj : Function.Injective (fun i : ℕ ↦ (i, 0)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    exact hC.preimage (hinj.injOn)
  obtain ⟨B, hB⟩ := hfin_i.bddAbove
  rw [Filter.eventually_atTop]
  refine ⟨max (B + 1) 1, fun i hi ↦ ?_⟩
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hi)
  have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
  have hnot : i ∉ {i : ℕ |
      ¬‖(tchoukaillon i 0 : ℝ) - (Real.pi * (i : ℝ) + 2 * (0 : ℕ) + 2) ^ 2 / (4 * Real.pi)‖ ≤
        C * ‖((i + 0 + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3)‖} := by
    intro hm
    have := hB hm
    have := le_trans (le_max_left _ _) hi
    omega
  simp only [Set.mem_ofPred_eq, not_not] at hnot
  have hN_le : ((i + 0 + 1 : ℕ) : ℝ) ≤ 2 * (i : ℝ) := by
    push_cast
    linarith
  have hN_pow : ((i + 0 + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) ≤
      (2 : ℝ) ^ ((4 : ℝ) / 3) * (i : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.mul_rpow (by norm_num) hi_pos.le]
    exact Real.rpow_le_rpow (by positivity) hN_le (by norm_num)
  have hlin_err : |(Real.pi * (i : ℝ) + 2 * (0 : ℕ) + 2) ^ 2 / (4 * Real.pi) -
      Real.pi / 4 * (i : ℝ) ^ 2| ≤ 2 * (i : ℝ) ^ ((4 : ℝ) / 3) := by
    have hrew : (Real.pi * (i : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2) ^ 2 / (4 * Real.pi) -
        Real.pi / 4 * (i : ℝ) ^ 2 = (i : ℝ) + 1 / Real.pi := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
      ring
    rw [hrew, abs_of_pos (by positivity)]
    have hpi_gt : 1 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    have hi_le_43 : (i : ℝ) ≤ (i : ℝ) ^ ((4 : ℝ) / 3) := by
      calc
        (i : ℝ) = (i : ℝ) * 1 := (mul_one _).symm
        _ ≤ (i : ℝ) * (i : ℝ) ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hi1 (by norm_num)) hi_pos.le
        _ = (i : ℝ) ^ ((4 : ℝ) / 3) := (rpow_four_third_eq_mul hi_pos).symm
    have h1_le_43 : (1 : ℝ) ≤ (i : ℝ) ^ ((4 : ℝ) / 3) := Real.one_le_rpow hi1 (by norm_num)
    linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hi_pos.le _)]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hnot
  have hnot' : |(tchoukaillon i 0 : ℝ) -
      (Real.pi * (i : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2) ^ 2 / (4 * Real.pi)| ≤
      max C 0 * (2 : ℝ) ^ ((4 : ℝ) / 3) * (i : ℝ) ^ ((4 : ℝ) / 3) := by
    have h1 : C * ((i + 0 + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) ≤
        max C 0 * ((i + 0 + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h2 : max C 0 * ((i + 0 + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) ≤
        max C 0 * ((2 : ℝ) ^ ((4 : ℝ) / 3) * (i : ℝ) ^ ((4 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hN_pow (le_max_right _ _)
    linarith
  have htri : |(tchoukaillon i 0 : ℝ) - Real.pi / 4 * (i : ℝ) ^ 2| ≤
      |(tchoukaillon i 0 : ℝ) - (Real.pi * (i : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2) ^ 2 /
          (4 * Real.pi)| +
        |(Real.pi * (i : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2) ^ 2 / (4 * Real.pi) -
          Real.pi / 4 * (i : ℝ) ^ 2| :=
    abs_sub_le _ _ _
  linarith

/-- Row-`0` (Tchoukaillon numbers) specialization of the main theorem:
`tchoukaillon 0 j - (j + 1)^2 / π = O(j^{4/3})` as `j → ∞`. -/
theorem tchoukaillon_row_zero_sub_main_isBigO :
    (fun j : ℕ ↦ (tchoukaillon 0 j : ℝ) - ((j : ℝ) + 1) ^ 2 / Real.pi) =O[Filter.atTop]
      (fun j : ℕ ↦ (j : ℝ) ^ ((4 : ℝ) / 3)) := by
  have hmain := tchoukaillon_sub_main_isBigO
  rw [Asymptotics.isBigO_iff] at hmain ⊢
  obtain ⟨C, hC⟩ := hmain
  refine ⟨max C 0 * 2 ^ ((4 : ℝ) / 3), ?_⟩
  rw [Filter.Eventually, Filter.mem_cofinite] at hC
  have hfin_j : {j : ℕ |
      ¬‖(tchoukaillon 0 j : ℝ) - (Real.pi * (0 : ℕ) + 2 * (j : ℝ) + 2) ^ 2 / (4 * Real.pi)‖ ≤
        C * ‖((0 + j + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3)‖}.Finite := by
    have hinj : Function.Injective (fun j : ℕ ↦ (0, j)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
    exact hC.preimage (hinj.injOn)
  obtain ⟨B, hB⟩ := hfin_j.bddAbove
  rw [Filter.eventually_atTop]
  refine ⟨max (B + 1) 1, fun j hj ↦ ?_⟩
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hj)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hnot : j ∉ {j : ℕ |
      ¬‖(tchoukaillon 0 j : ℝ) - (Real.pi * (0 : ℕ) + 2 * (j : ℝ) + 2) ^ 2 / (4 * Real.pi)‖ ≤
        C * ‖((0 + j + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3)‖} := by
    intro hm
    have := hB hm
    have := le_trans (le_max_left _ _) hj
    omega
  simp only [Set.mem_ofPred_eq, not_not] at hnot
  have hN_le : ((0 + j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
    push_cast
    linarith
  have hN_pow : ((0 + j + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) ≤
      (2 : ℝ) ^ ((4 : ℝ) / 3) * (j : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.mul_rpow (by norm_num) hj_pos.le]
    exact Real.rpow_le_rpow (by positivity) hN_le (by norm_num)
  have hrew : (Real.pi * ((0 : ℕ) : ℝ) + 2 * (j : ℝ) + 2) ^ 2 / (4 * Real.pi) =
      ((j : ℝ) + 1) ^ 2 / Real.pi := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hj_pos.le _)]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hnot
  have hnot_rew : |(tchoukaillon 0 j : ℝ) - ((j : ℝ) + 1) ^ 2 / Real.pi| ≤
      C * ((0 + j + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) := by
    simpa only [hrew] using hnot
  have h1 : C * ((0 + j + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) ≤
      max C 0 * ((0 + j + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h2 : max C 0 * ((0 + j + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) ≤
      max C 0 * ((2 : ℝ) ^ ((4 : ℝ) / 3) * (j : ℝ) ^ ((4 : ℝ) / 3)) :=
    mul_le_mul_of_nonneg_left hN_pow (le_max_right _ _)
  linarith

/-- Tchoukaillon number asymptotic from the row-`0` specialization:
`tchoukaillonNumber n - n^2 / π = O(n^{4/3})` as `n → ∞`. -/
theorem tchoukaillonNumber_sub_main_isBigO :
    (fun n : ℕ ↦ (tchoukaillonNumber n : ℝ) - (n : ℝ) ^ 2 / Real.pi) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((4 : ℝ) / 3)) := by
  have hrow := tchoukaillon_row_zero_sub_main_isBigO
  rw [Asymptotics.isBigO_iff] at hrow ⊢
  obtain ⟨C, hC⟩ := hrow
  refine ⟨max C 0 * 2 ^ ((4 : ℝ) / 3), ?_⟩
  rw [Filter.eventually_atTop] at hC ⊢
  obtain ⟨B, hB⟩ := hC
  refine ⟨max (B + 1) 2, fun n hn ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hjB : B ≤ j := by omega
  have hj1 : 1 ≤ j := by omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hspec := hB j hjB
  have hle : (j : ℝ) + 1 ≤ 2 * (j : ℝ) := by
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    linarith
  have hpow2 : (j : ℝ) ^ ((4 : ℝ) / 3) ≤ ((j : ℝ) + 1) ^ ((4 : ℝ) / 3) :=
    Real.rpow_le_rpow hj_pos.le (by linarith) (by norm_num)
  rw [tchoukaillonNumber_succ]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hspec
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  push_cast at hspec ⊢
  have h1 : C * (j : ℝ) ^ ((4 : ℝ) / 3) ≤ max C 0 * (j : ℝ) ^ ((4 : ℝ) / 3) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hj_pos.le _)
  have h2 : max C 0 * (j : ℝ) ^ ((4 : ℝ) / 3) ≤
      max C 0 * ((j : ℝ) + 1) ^ ((4 : ℝ) / 3) :=
    mul_le_mul_of_nonneg_left hpow2 (le_max_right _ _)
  have h3 : (1 : ℝ) ≤ 2 ^ ((4 : ℝ) / 3) := Real.one_le_rpow (by norm_num) (by norm_num)
  have h4 : max C 0 ≤ max C 0 * 2 ^ ((4 : ℝ) / 3) :=
    le_mul_of_one_le_right (le_max_right C 0) h3
  have h5 : max C 0 * ((j : ℝ) + 1) ^ ((4 : ℝ) / 3) ≤
      max C 0 * 2 ^ ((4 : ℝ) / 3) * ((j : ℝ) + 1) ^ ((4 : ℝ) / 3) :=
    mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (by positivity) _)
  linarith

end Papers.arxiv_2608_17517

end
