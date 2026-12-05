module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Huixi Li, Junfeng Li, Wei Niu,
   Xiamiao Zhao, "Adjacent comparison bounds and extremal sets for Ruzsa numbers",
   arXiv:2606.11069, https://arxiv.org/abs/2606.11069. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2606_11069.Comparison
public import Papers.arxiv_2606_11069.LevSarkozy

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Asymptotic Cardinality Bounds for Extremal Ruzsa Bases

This module formalizes, under standard Lean axioms, the asymptotic lower and upper cardinality
bounds for extremal modular Ruzsa bases $\mathcal{A} \in \mathscr{A}_m$ together with their
unconditional and $R_m = 6$ consequences and the extremal density factors $R_m^*$ used in the
parity-balance analysis for even moduli.

1. **Half-Ruzsa floor bridges and extremal density factors**:
   - Exact bridge `floor_ruzsaNumber_div_two_eq` identifying the real floor
     `⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋` with natural-number division `ZMod.ruzsaNumber m / 2`, along
     with the unconditional upper bound `≤ 96` and the Sándor–Yang lower bound `3 ≤ ⌊R_m / 2⌋` for
     `m > 45`.
   - Definitions and algebraic identities for the discriminant radicand `ruzsaRadicand m`, the
     lower density factor `ruzsaLowerFactor m`, and the upper density factor `ruzsaStar m`
     ($R_m^*$), including strict positivity `0 < ruzsaRadicand m` (`1 / 4 ≤ ruzsaRadicand m`) for
     `m > 45`, exact evaluations `ruzsaLowerFactor m = 3` and `ruzsaStar m = 4` when `R_m = 6`,
     the lower bound `4 ≤ ruzsaStar m` for `m > 45`, and the strict global bound
     `ruzsaStar m + 1 / 200 < 191`.
2. **Mean-shifted Lev–Sárközy parity inequality and asymptotic extremal size bounds**:
   - Combining the mean-shifted Lev–Sárközy inequality at shift `c = ⌊R_m / 2⌋ + 1` with the
     parity-centered second-moment upper bound yields the normalized density inequality and the
     explicit uniform error estimate
     `((#A)^2 / m - (⌊R_m / 2⌋ + 1 / 2))^2 - ruzsaRadicand m ≤ 13426 / √m` for all `m > 45` and
     `A ∈ extremalBases m`.
   - Deduces both the `ruzsaLowerFactor` / `ruzsaStar` formulation `card_sq_bounds_ruzsaStar` and
     the expanded inline formulation `card_sq_bounds_of_mem_extremalBases`.
3. **Global square-root upper bound and $R_m = 6$ specialization**:
   - Specializing the upper bound at `ε = 1 / 200` with `ruzsaStar m + 1 / 200 < 191` establishes
     `(#A : ℝ) ≤ √(191 * m)` for all sufficiently large `m` (`card_le_sqrt_191_mul`).
   - Specializing to moduli with `ZMod.ruzsaNumber m = 6` (and conditionally under
     `RuzsaSixFromFortyConjecture`) yields `(√3 - ε) * √m ≤ #A ≤ (2 + ε) * √m`
     (`card_bounds_of_ruzsaNumber_eq_six`).

## Main declarations

* `Papers.arxiv_2606_11069.floor_natCast_div_two_eq`,
  `Papers.arxiv_2606_11069.floor_ruzsaNumber_div_two_eq`
* `Papers.arxiv_2606_11069.ruzsaRadicand`,
  `Papers.arxiv_2606_11069.ruzsaRadicand_pos_of_gt_45`
* `Papers.arxiv_2606_11069.ruzsaLowerFactor`,
  `Papers.arxiv_2606_11069.ruzsaStar`
* `Papers.arxiv_2606_11069.ruzsaLowerFactor_eq_three_of_ruzsaNumber_eq_six`,
  `Papers.arxiv_2606_11069.ruzsaStar_eq_four_of_ruzsaNumber_eq_six`,
  `Papers.arxiv_2606_11069.four_le_ruzsaStar_of_gt_45`,
  `Papers.arxiv_2606_11069.ruzsaStar_lt_191_of_gt_45`
* `Papers.arxiv_2606_11069.density_lev_sarkozy_parity_ineq`,
  `Papers.arxiv_2606_11069.sq_density_sub_le_of_mem_extremalBases`
* `Papers.arxiv_2606_11069.card_sq_bounds_ruzsaStar`,
  `Papers.arxiv_2606_11069.card_sq_bounds_of_mem_extremalBases`
* `Papers.arxiv_2606_11069.card_le_sqrt_191_mul`
* `Papers.arxiv_2606_11069.card_bounds_of_ruzsaNumber_eq_six`,
  `Papers.arxiv_2606_11069.card_bounds_of_ruzsaSixFromFortyConjecture`

## Source correspondence

From `Version-2-revisited.tex` (`arXiv:2606.11069`):
* Section 1, Theorem 1.2 (`\label{thm:2}`, lines 228–235) and Section 4 proof (lines 890–942):
  `card_sq_bounds_of_mem_extremalBases`, `card_sq_bounds_ruzsaStar`,
  `card_sq_bounds_ruzsaStar_of_ge`.
* Section 1, lines 238–241 (positivity of $\lfloor R_m / 2 \rfloor^2 - 3 \lfloor R_m / 2 \rfloor
  + 1 / 4$ for large $m$): `ruzsaRadicand`, `quarter_le_ruzsaRadicand_of_gt_45`,
  `ruzsaRadicand_pos_of_gt_45`.
* Section 1, Corollary 1.1 (`\label{corollary-new}`, lines 243–251):
  `card_sq_le_191_mul`, `card_le_sqrt_191_mul`.
* Section 1, Corollary 1.2 (`\label{corollary-1}`, lines 254–261):
  `card_bounds_of_ruzsaNumber_eq_six`, `card_bounds_of_ruzsaSixFromFortyConjecture`.
* Section 4, eqs. `\label{eq-new-1}` and `\label{eq-3-4}` (lines 916–941):
  `card_sq_le_192_mul_of_mem_extremalBases`, `card_le_sqrt_192_mul_of_mem_extremalBases`,
  `density_lev_sarkozy_parity_ineq`, `sq_density_sub_le_of_mem_extremalBases`,
  `abs_density_sub_le_of_mem_extremalBases`.
* Section 5, Proposition 5.2 (`\label{pro-prob-3}`, line 1040) and Corollary 5.1
  (`\label{cor-prob-3}`, line 1092):
  `ruzsaStar`, `ruzsaLowerFactor`, `ruzsaStar_eq_four_of_ruzsaNumber_eq_six`,
  `ruzsaLowerFactor_eq_three_of_ruzsaNumber_eq_six`, `four_le_ruzsaStar_of_gt_45`,
  `ruzsaStar_add_inv_200_lt_191_of_gt_45`, `ruzsaStar_lt_191_of_gt_45`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2606_11069

/-! ### 1. Floor Bridge for Half-Ruzsa Numbers -/

/-- For any natural number `r`, the integer floor of `(r : ℝ) / 2` equals `(r / 2 : ℕ)` cast to
`ℤ`. -/
theorem floor_natCast_div_two (r : ℕ) :
    ⌊(r : ℝ) / 2⌋ = ((r / 2 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have hdiv := Nat.div_add_mod r 2
  have hmod : r % 2 < 2 := Nat.mod_lt r (by decide)
  have hle_nat : 2 * (r / 2) ≤ r := by omega
  have hlt_nat : r < 2 * (r / 2 + 1) := by omega
  have hle_real : (2 : ℝ) * ((r / 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hle_nat
  have hlt_real : (r : ℝ) < (2 : ℝ) * (((r / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast hlt_nat
  exact ⟨by linarith, by linarith⟩

/-- For any natural number `r`, casting `⌊(r : ℝ) / 2⌋` to `ℝ` agrees with `((r / 2 : ℕ) : ℝ)`. -/
theorem floor_natCast_div_two_eq (r : ℕ) :
    (⌊(r : ℝ) / 2⌋ : ℝ) = ((r / 2 : ℕ) : ℝ) := by
  rw [floor_natCast_div_two, Int.cast_natCast]

/-- Integer floor characterization of `⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋` via natural division by
`2`. -/
theorem floor_ruzsaNumber_div_two (m : ℕ) [NeZero m] :
    ⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ = ((ZMod.ruzsaNumber m / 2 : ℕ) : ℤ) :=
  floor_natCast_div_two (ZMod.ruzsaNumber m)

/-- Real cast characterization of `⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋` as
`((ZMod.ruzsaNumber m / 2 : ℕ) : ℝ)`. -/
theorem floor_ruzsaNumber_div_two_eq (m : ℕ) [NeZero m] :
    (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) = ((ZMod.ruzsaNumber m / 2 : ℕ) : ℝ) :=
  floor_natCast_div_two_eq (ZMod.ruzsaNumber m)

/-- For every positive modulus `m`, `ZMod.ruzsaNumber m / 2 ≤ 96`. -/
theorem ruzsaNumber_div_two_le_96 (m : ℕ) [NeZero m] :
    ZMod.ruzsaNumber m / 2 ≤ 96 := by
  have h := ruzsaNumber_le_192 m
  omega

/-- For every modulus `m > 45`, `3 ≤ ZMod.ruzsaNumber m / 2`. -/
theorem three_le_ruzsaNumber_div_two_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    3 ≤ ZMod.ruzsaNumber m / 2 := by
  have h := six_le_ruzsaNumber_of_gt_45 hm
  omega

/-- For every positive modulus `m`, `(⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) ≤ 96`. -/
theorem floor_ruzsaNumber_div_two_le_96 (m : ℕ) [NeZero m] :
    (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) ≤ 96 := by
  rw [floor_ruzsaNumber_div_two_eq]
  exact_mod_cast ruzsaNumber_div_two_le_96 m

/-- For every modulus `m > 45`, `3 ≤ (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ)`. -/
theorem three_le_floor_ruzsaNumber_div_two_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    3 ≤ (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) := by
  rw [floor_ruzsaNumber_div_two_eq]
  exact_mod_cast three_le_ruzsaNumber_div_two_of_gt_45 hm

/-! ### 2. Radicand and Extremal Density Factors -/

/-- Discriminant radicand `⌊R_m / 2⌋^2 - 3 ⌊R_m / 2⌋ + 1 / 4` governing the asymptotic extremal
density bounds for `extremalBases m`. -/
@[expose] noncomputable def ruzsaRadicand (m : ℕ) [NeZero m] : ℝ :=
  (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) ^ 2 -
    3 * (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 4

/-- Definitional unfolding of `ruzsaRadicand`. -/
theorem ruzsaRadicand_def (m : ℕ) [NeZero m] :
    ruzsaRadicand m =
      (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) ^ 2 -
        3 * (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 4 :=
  rfl

/-- Expression for `ruzsaRadicand m` in terms of `((ZMod.ruzsaNumber m / 2 : ℕ) : ℝ)`. -/
theorem ruzsaRadicand_eq_div_two (m : ℕ) [NeZero m] :
    ruzsaRadicand m =
      ((ZMod.ruzsaNumber m / 2 : ℕ) : ℝ) ^ 2 -
        3 * ((ZMod.ruzsaNumber m / 2 : ℕ) : ℝ) + 1 / 4 := by
  rw [ruzsaRadicand_def, floor_ruzsaNumber_div_two_eq]

/-- Completed-square expression `(⌊R_m / 2⌋ + 1 / 2)^2 - 4 ⌊R_m / 2⌋` for `ruzsaRadicand m`. -/
theorem ruzsaRadicand_eq_sq_sub (m : ℕ) [NeZero m] :
    ruzsaRadicand m =
      ((⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 2) ^ 2 -
        4 * (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) := by
  rw [ruzsaRadicand_def]
  ring

/-- Whenever `6 ≤ ZMod.ruzsaNumber m`, the radicand satisfies `1 / 4 ≤ ruzsaRadicand m`. -/
theorem quarter_le_ruzsaRadicand_of_six_le {m : ℕ} [NeZero m]
    (h6 : 6 ≤ ZMod.ruzsaNumber m) :
    1 / 4 ≤ ruzsaRadicand m := by
  rw [ruzsaRadicand_eq_div_two]
  have hs3 : (3 : ℝ) ≤ ((ZMod.ruzsaNumber m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 3 ≤ ZMod.ruzsaNumber m / 2)
  nlinarith

/-- For every modulus `m > 45`, `1 / 4 ≤ ruzsaRadicand m`. -/
theorem quarter_le_ruzsaRadicand_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    1 / 4 ≤ ruzsaRadicand m :=
  quarter_le_ruzsaRadicand_of_six_le (six_le_ruzsaNumber_of_gt_45 hm)

/-- For every modulus `m > 45`, `ruzsaRadicand m` is strictly positive. -/
theorem ruzsaRadicand_pos_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    0 < ruzsaRadicand m :=
  lt_of_lt_of_le (by norm_num) (quarter_le_ruzsaRadicand_of_gt_45 hm)

/-- For every modulus `m > 45`, `ruzsaRadicand m ≤ 96 ^ 2 - 3 * 96 + 1 / 4`. -/
theorem ruzsaRadicand_le_96_bound_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    ruzsaRadicand m ≤ 96 ^ 2 - 3 * 96 + 1 / 4 := by
  rw [ruzsaRadicand_eq_div_two]
  have hs3 : (3 : ℝ) ≤ ((ZMod.ruzsaNumber m / 2 : ℕ) : ℝ) := by
    exact_mod_cast three_le_ruzsaNumber_div_two_of_gt_45 hm
  have hs96 : ((ZMod.ruzsaNumber m / 2 : ℕ) : ℝ) ≤ 96 := by
    exact_mod_cast ruzsaNumber_div_two_le_96 m
  nlinarith

/-- Whenever `6 ≤ ZMod.ruzsaNumber m`, `1 / 2 ≤ Real.sqrt (ruzsaRadicand m)`. -/
theorem half_le_sqrt_ruzsaRadicand_of_six_le {m : ℕ} [NeZero m]
    (h6 : 6 ≤ ZMod.ruzsaNumber m) :
    1 / 2 ≤ Real.sqrt (ruzsaRadicand m) := by
  calc
    (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ = Real.sqrt (1 / 4) := by norm_num
    _ ≤ Real.sqrt (ruzsaRadicand m) :=
      Real.sqrt_le_sqrt (quarter_le_ruzsaRadicand_of_six_le h6)

/-- For every modulus `m > 45`, `1 / 2 ≤ Real.sqrt (ruzsaRadicand m)`. -/
theorem half_le_sqrt_ruzsaRadicand_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    1 / 2 ≤ Real.sqrt (ruzsaRadicand m) :=
  half_le_sqrt_ruzsaRadicand_of_six_le (six_le_ruzsaNumber_of_gt_45 hm)

/-- Lower asymptotic extremal density factor
`⌊R_m / 2⌋ + 1 / 2 - √(⌊R_m / 2⌋^2 - 3 ⌊R_m / 2⌋ + 1 / 4)`. -/
@[expose] noncomputable def ruzsaLowerFactor (m : ℕ) [NeZero m] : ℝ :=
  (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 2 - Real.sqrt (ruzsaRadicand m)

/-- Definitional unfolding of `ruzsaLowerFactor`. -/
theorem ruzsaLowerFactor_def (m : ℕ) [NeZero m] :
    ruzsaLowerFactor m =
      (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 2 - Real.sqrt (ruzsaRadicand m) :=
  rfl

/-- Upper asymptotic extremal density factor
`R_m^* = ⌊R_m / 2⌋ + 1 / 2 + √(⌊R_m / 2⌋^2 - 3 ⌊R_m / 2⌋ + 1 / 4)`. -/
@[expose] noncomputable def ruzsaStar (m : ℕ) [NeZero m] : ℝ :=
  (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 2 + Real.sqrt (ruzsaRadicand m)

/-- Definitional unfolding of `ruzsaStar`. -/
theorem ruzsaStar_def (m : ℕ) [NeZero m] :
    ruzsaStar m =
      (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 2 + Real.sqrt (ruzsaRadicand m) :=
  rfl

/-- For every modulus `m > 45`, `ruzsaLowerFactor m + 1 ≤ ruzsaStar m`. -/
theorem ruzsaLowerFactor_add_one_le_ruzsaStar_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    ruzsaLowerFactor m + 1 ≤ ruzsaStar m := by
  rw [ruzsaLowerFactor_def, ruzsaStar_def]
  have hhalf := half_le_sqrt_ruzsaRadicand_of_gt_45 hm
  linarith

/-- For every modulus `m > 45`, `ruzsaLowerFactor m < ruzsaStar m`. -/
theorem ruzsaLowerFactor_lt_ruzsaStar_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    ruzsaLowerFactor m < ruzsaStar m := by
  linarith [ruzsaLowerFactor_add_one_le_ruzsaStar_of_gt_45 hm]

/-- Sum identity `ruzsaLowerFactor m + ruzsaStar m = 2 * ⌊R_m / 2⌋ + 1`. -/
theorem ruzsaLowerFactor_add_ruzsaStar (m : ℕ) [NeZero m] :
    ruzsaLowerFactor m + ruzsaStar m = 2 * (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 := by
  rw [ruzsaLowerFactor_def, ruzsaStar_def]
  ring

/-- Product identity `ruzsaLowerFactor m * ruzsaStar m = 4 * ⌊R_m / 2⌋` for `m > 45`. -/
theorem ruzsaLowerFactor_mul_ruzsaStar_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    ruzsaLowerFactor m * ruzsaStar m = 4 * (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) := by
  rw [ruzsaLowerFactor_def, ruzsaStar_def]
  have hsq : Real.sqrt (ruzsaRadicand m) ^ 2 = ruzsaRadicand m :=
    Real.sq_sqrt (ruzsaRadicand_pos_of_gt_45 hm).le
  have hrad := ruzsaRadicand_eq_sq_sub m
  nlinarith

/-- For every modulus `m > 45`, the lower extremal density factor satisfies
`2 < ruzsaLowerFactor m` and `ruzsaLowerFactor m ≤ 3`. -/
theorem ruzsaLowerFactor_bounds_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    2 < ruzsaLowerFactor m ∧ ruzsaLowerFactor m ≤ 3 := by
  rw [ruzsaLowerFactor_def]
  let s : ℝ := (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ)
  have hs3 : 3 ≤ s := three_le_floor_ruzsaNumber_div_two_of_gt_45 hm
  have hrad : ruzsaRadicand m = s ^ 2 - 3 * s + 1 / 4 := rfl
  have hlt : Real.sqrt (ruzsaRadicand m) < s - 3 / 2 := by
    have hsq : ruzsaRadicand m < (s - 3 / 2) ^ 2 := by rw [hrad]; linarith
    calc
      Real.sqrt (ruzsaRadicand m) < Real.sqrt ((s - 3 / 2) ^ 2) :=
        Real.sqrt_lt_sqrt (ruzsaRadicand_pos_of_gt_45 hm).le hsq
      _ = s - 3 / 2 := Real.sqrt_sq (by linarith)
  have hge : s - 5 / 2 ≤ Real.sqrt (ruzsaRadicand m) := by
    have hsq : (s - 5 / 2) ^ 2 ≤ ruzsaRadicand m := by rw [hrad]; linarith
    calc
      s - 5 / 2 = Real.sqrt ((s - 5 / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (ruzsaRadicand m) := Real.sqrt_le_sqrt hsq
  exact ⟨by dsimp [s] at hlt; linarith, by dsimp [s] at hge; linarith⟩

/-- When `ZMod.ruzsaNumber m = 6`, the discriminant radicand evaluates to `1 / 4`. -/
theorem ruzsaRadicand_eq_quarter_of_ruzsaNumber_eq_six {m : ℕ} [NeZero m]
    (hR : ZMod.ruzsaNumber m = 6) :
    ruzsaRadicand m = 1 / 4 := by
  rw [ruzsaRadicand_eq_div_two, hR]
  norm_num

/-- When `ZMod.ruzsaNumber m = 6`, the lower extremal density factor equals `3`. -/
theorem ruzsaLowerFactor_eq_three_of_ruzsaNumber_eq_six {m : ℕ} [NeZero m]
    (hR : ZMod.ruzsaNumber m = 6) :
    ruzsaLowerFactor m = 3 := by
  rw [ruzsaLowerFactor_def, floor_ruzsaNumber_div_two_eq,
    ruzsaRadicand_eq_quarter_of_ruzsaNumber_eq_six hR, hR]
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    calc
      Real.sqrt (1 / 4 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := by norm_num
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  rw [hsqrt]
  norm_num

/-- When `ZMod.ruzsaNumber m = 6`, the upper extremal density factor `ruzsaStar m` equals `4`. -/
theorem ruzsaStar_eq_four_of_ruzsaNumber_eq_six {m : ℕ} [NeZero m]
    (hR : ZMod.ruzsaNumber m = 6) :
    ruzsaStar m = 4 := by
  rw [ruzsaStar_def, floor_ruzsaNumber_div_two_eq,
    ruzsaRadicand_eq_quarter_of_ruzsaNumber_eq_six hR, hR]
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    calc
      Real.sqrt (1 / 4 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := by norm_num
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  rw [hsqrt]
  norm_num

/-- Whenever `6 ≤ ZMod.ruzsaNumber m`, `4 ≤ ruzsaStar m`. -/
theorem four_le_ruzsaStar_of_six_le {m : ℕ} [NeZero m]
    (h6 : 6 ≤ ZMod.ruzsaNumber m) :
    4 ≤ ruzsaStar m := by
  rw [ruzsaStar_def, floor_ruzsaNumber_div_two_eq]
  have hs3 : (3 : ℝ) ≤ ((ZMod.ruzsaNumber m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 3 ≤ ZMod.ruzsaNumber m / 2)
  have hsqrt := half_le_sqrt_ruzsaRadicand_of_six_le h6
  linarith

/-- For every modulus `m > 45`, `4 ≤ ruzsaStar m`. -/
theorem four_le_ruzsaStar_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    4 ≤ ruzsaStar m :=
  four_le_ruzsaStar_of_six_le (six_le_ruzsaNumber_of_gt_45 hm)

/-- Upper bound `ruzsaStar m ≤ 96 + 1 / 2 + √(96^2 - 3 * 96 + 1 / 4)` for every modulus
`m > 45`. -/
theorem ruzsaStar_le_96_bound_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    ruzsaStar m ≤ 96 + 1 / 2 + Real.sqrt (96 ^ 2 - 3 * 96 + 1 / 4) := by
  rw [ruzsaStar_def]
  have hs : (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) ≤ 96 := floor_ruzsaNumber_div_two_le_96 m
  have hsqrt : Real.sqrt (ruzsaRadicand m) ≤ Real.sqrt (96 ^ 2 - 3 * 96 + 1 / 4) :=
    Real.sqrt_le_sqrt (ruzsaRadicand_le_96_bound_of_gt_45 hm)
  linarith

/-- Strict margin bound `ruzsaStar m + 1 / 200 < 191` for every modulus `m > 45`, derived from
`6 ≤ ZMod.ruzsaNumber m ≤ 192`. -/
theorem ruzsaStar_add_inv_200_lt_191_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    ruzsaStar m + 1 / 200 < 191 := by
  have hub := ruzsaStar_le_96_bound_of_gt_45 hm
  have hsqrt : Real.sqrt (96 ^ 2 - 3 * 96 + 1 / 4) < 18899 / 200 := by
    calc
      Real.sqrt (96 ^ 2 - 3 * 96 + 1 / 4) < Real.sqrt ((18899 / 200 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 18899 / 200 := Real.sqrt_sq (by norm_num)
  linarith

/-- For every modulus `m > 45`, `ruzsaStar m < 191`. -/
theorem ruzsaStar_lt_191_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) :
    ruzsaStar m < 191 := by
  linarith [ruzsaStar_add_inv_200_lt_191_of_gt_45 hm]

/-! ### 3. Quantitative Variance–Parity Bounds and Asymptotic Extremal Cardinality Bounds -/

/-- Unconditional upper bound `#A ^ 2 ≤ 192 * m` for any extremal Ruzsa basis
`A ∈ extremalBases m`. -/
theorem card_sq_le_192_mul_of_mem_extremalBases {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) :
    #A ^ 2 ≤ 192 * m := by
  calc
    #A ^ 2 ≤ m * ZMod.ruzsaNumber m := card_sq_le_mul_ruzsaNumber hA
    _ ≤ m * 192 := Nat.mul_le_mul_left m (ruzsaNumber_le_192 m)
    _ = 192 * m := mul_comm m 192

/-- Unconditional square-root upper bound `(#A : ℝ) ≤ √(192 * m)` for any extremal Ruzsa basis
`A ∈ extremalBases m`. -/
theorem card_le_sqrt_192_mul_of_mem_extremalBases {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) :
    (#A : ℝ) ≤ Real.sqrt (192 * (m : ℝ)) := by
  have hsq : (#A : ℝ) ^ 2 ≤ 192 * (m : ℝ) := by
    exact_mod_cast card_sq_le_192_mul_of_mem_extremalBases hA
  calc
    (#A : ℝ) = Real.sqrt ((#A : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg #A)).symm
    _ ≤ Real.sqrt (192 * (m : ℝ)) := Real.sqrt_le_sqrt hsq

/-- Unconditional density upper bound `(#A : ℝ) ^ 2 / m ≤ 192` for any `A ∈ extremalBases m`. -/
theorem density_le_192_of_mem_extremalBases {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) :
    (#A : ℝ) ^ 2 / (m : ℝ) ≤ 192 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [div_le_iff₀ hm_pos]
  exact_mod_cast card_sq_le_192_mul_of_mem_extremalBases hA

/-- **Normalized Lev–Sárközy parity inequality**: for every modulus `m ≥ 4` and every extremal
Ruzsa basis `A ∈ extremalBases m`, writing `α = (#A)^2 / m` and `s = ⌊R_m / 2⌋`,
`α * ((m - #A)^2 / (m * (m - 1))) + (α - (s + 1))^2 ≤ (s - 1)^2 + (#A / m) * (2 * s - 1)`. -/
theorem density_lev_sarkozy_parity_ineq {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    {A : Finset (ZMod m)} (hA : A ∈ extremalBases m) :
    ((#A : ℝ) ^ 2 / (m : ℝ)) *
        (((m : ℝ) - (#A : ℝ)) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) +
      ((#A : ℝ) ^ 2 / (m : ℝ) -
        ((⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1)) ^ 2 ≤
    ((⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) - 1) ^ 2 +
      ((#A : ℝ) / (m : ℝ)) * (2 * (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) - 1) := by
  have h1lt : Fact (1 < m) := ⟨by omega⟩
  have hr2 : 2 ≤ ZMod.ruzsaNumber m := le_trans (by decide) (three_le_ruzsaNumber hm)
  let s : ℝ := ((ZMod.ruzsaNumber m / 2 : ℕ) : ℝ)
  rw [floor_ruzsaNumber_div_two_eq]
  change ((#A : ℝ) ^ 2 / (m : ℝ)) * (((m : ℝ) - (#A : ℝ)) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) +
      ((#A : ℝ) ^ 2 / (m : ℝ) - (s + 1)) ^ 2 ≤
    (s - 1) ^ 2 + ((#A : ℝ) / (m : ℝ)) * (2 * s - 1)
  have hms := lev_sarkozy_mean_shift A (s + 1)
  have hub := sum_addConvolution_sub_succ_half_sq_le hr2 (mem_extremalBases.mp hA)
  rw [ZMod.card] at hms hub
  have hcomb :
      (#A : ℝ) ^ 2 * ((m : ℝ) - (#A : ℝ)) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1)) +
        (m : ℝ) * ((#A : ℝ) ^ 2 / (m : ℝ) - (s + 1)) ^ 2 ≤
      (m : ℝ) * (s - 1) ^ 2 + (#A : ℝ) * (2 * s - 1) :=
    hms.trans hub
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hdiv := div_le_div_of_nonneg_right hcomb hm_pos.le
  have hL :
      ((#A : ℝ) ^ 2 * ((m : ℝ) - (#A : ℝ)) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1)) +
          (m : ℝ) * ((#A : ℝ) ^ 2 / (m : ℝ) - (s + 1)) ^ 2) / (m : ℝ) =
        ((#A : ℝ) ^ 2 / (m : ℝ)) *
            (((m : ℝ) - (#A : ℝ)) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) +
          ((#A : ℝ) ^ 2 / (m : ℝ) - (s + 1)) ^ 2 := by
    field_simp
  have hR :
      ((m : ℝ) * (s - 1) ^ 2 + (#A : ℝ) * (2 * s - 1)) / (m : ℝ) =
        (s - 1) ^ 2 + ((#A : ℝ) / (m : ℝ)) * (2 * s - 1) := by
    field_simp
  rwa [hL, hR] at hdiv

/-- **Quantitative quadratic density estimate**: for every modulus `m > 45` and every extremal
Ruzsa basis `A ∈ extremalBases m`,
`((#A)^2 / m - (⌊R_m / 2⌋ + 1 / 2))^2 - ruzsaRadicand m ≤ 13426 / √m`. -/
theorem sq_density_sub_le_of_mem_extremalBases {m : ℕ} [NeZero m] (hm : 45 < m)
    {A : Finset (ZMod m)} (hA : A ∈ extremalBases m) :
    ((#A : ℝ) ^ 2 / (m : ℝ) - ((⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 2)) ^ 2 -
        ruzsaRadicand m ≤
      13426 / Real.sqrt m := by
  let k : ℝ := (#A : ℝ)
  let α : ℝ := k ^ 2 / (m : ℝ)
  let s : ℝ := (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ)
  have hm4 : 4 ≤ m := by omega
  have hm46 : (46 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hk0 : 0 ≤ k := Nat.cast_nonneg #A
  have hα0 : 0 ≤ α := div_nonneg (sq_nonneg k) hm_pos.le
  have hα192 : α ≤ 192 := density_le_192_of_mem_extremalBases hA
  have hs3 : 3 ≤ s := three_le_floor_ruzsaNumber_div_two_of_gt_45 hm
  have hs96 : s ≤ 96 := floor_ruzsaNumber_div_two_le_96 m
  have hk_le_14 : k ≤ 14 * Real.sqrt m := by
    have hk_sq : k ^ 2 ≤ (14 * Real.sqrt m) ^ 2 := by
      have hk192 : k ^ 2 ≤ 192 * (m : ℝ) := by
        dsimp [k]
        exact_mod_cast card_sq_le_192_mul_of_mem_extremalBases hA
      have hsq_m : (14 * Real.sqrt m) ^ 2 = 196 * (m : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hm_pos.le]
        ring
      linarith
    calc
      k = Real.sqrt (k ^ 2) := (Real.sqrt_sq hk0).symm
      _ ≤ Real.sqrt ((14 * Real.sqrt m) ^ 2) := Real.sqrt_le_sqrt hk_sq
      _ = 14 * Real.sqrt m := Real.sqrt_sq (by positivity)
  have hineq :
      α * (((m : ℝ) - k) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) + (α - (s + 1)) ^ 2 ≤
        (s - 1) ^ 2 + (k / (m : ℝ)) * (2 * s - 1) :=
    density_lev_sarkozy_parity_ineq hm4 hA
  have hpoly :
      (α - (s + 1 / 2)) ^ 2 - ruzsaRadicand m =
        α + (α - (s + 1)) ^ 2 - (s - 1) ^ 2 := by
    rw [ruzsaRadicand_def]
    change (α - (s + 1 / 2)) ^ 2 - (s ^ 2 - 3 * s + 1 / 4) =
      α + (α - (s + 1)) ^ 2 - (s - 1) ^ 2
    ring
  have hstep1 :
      (α - (s + 1 / 2)) ^ 2 - ruzsaRadicand m ≤
        α * (1 - ((m : ℝ) - k) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) +
          (k / (m : ℝ)) * (2 * s - 1) := by
    linarith
  have hfrac_le :
      1 - ((m : ℝ) - k) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 2 * k / ((m : ℝ) - 1) := by
    have hprod_pos : 0 < (m : ℝ) * ((m : ℝ) - 1) := mul_pos hm_pos hm1_pos
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
    have hident1 :
        1 - ((m : ℝ) - k) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1)) =
          (2 * (m : ℝ) * k - (m : ℝ) - k ^ 2) / ((m : ℝ) * ((m : ℝ) - 1)) := by
      field_simp
      ring
    have hident2 :
        2 * k / ((m : ℝ) - 1) = (2 * (m : ℝ) * k) / ((m : ℝ) * ((m : ℝ) - 1)) := by
      field_simp
    rw [hident1, hident2]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg k]) hprod_pos.le
  have herr1 :
      α * (1 - ((m : ℝ) - k) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) ≤ 768 * k / (m : ℝ) := by
    have h1 : α * (1 - ((m : ℝ) - k) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) ≤
        α * (2 * k / ((m : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hfrac_le hα0
    have h2 : α * (2 * k / ((m : ℝ) - 1)) ≤ 192 * (2 * k / ((m : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_right hα192 (div_nonneg (by positivity) hm1_pos.le)
    have h3 : 192 * (2 * k / ((m : ℝ) - 1)) ≤ 768 * k / (m : ℝ) := by
      rw [show 192 * (2 * k / ((m : ℝ) - 1)) = 384 * k / ((m : ℝ) - 1) by ring,
        div_le_div_iff₀ hm1_pos hm_pos]
      nlinarith
    exact h1.trans (h2.trans h3)
  have herr2 : (k / (m : ℝ)) * (2 * s - 1) ≤ 191 * k / (m : ℝ) := by
    have hk_div : 0 ≤ k / (m : ℝ) := div_nonneg hk0 hm_pos.le
    rw [show 191 * k / (m : ℝ) = (k / (m : ℝ)) * 191 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hk_div
  have herr_sum : 768 * k / (m : ℝ) + 191 * k / (m : ℝ) ≤ 13426 / Real.sqrt m := by
    calc
      768 * k / (m : ℝ) + 191 * k / (m : ℝ) = 959 * k / (m : ℝ) := by ring
      _ ≤ 959 * (14 * Real.sqrt m) / (m : ℝ) := by gcongr
      _ = 13426 * Real.sqrt m / (Real.sqrt m * Real.sqrt m) := by
          rw [Real.mul_self_sqrt hm_pos.le]
          ring
      _ = 13426 / Real.sqrt m := by
          have hne : Real.sqrt m ≠ 0 := hsqrt_pos.ne'
          field_simp
  linarith

/-- **Quantitative density deviation bound**: if `m > 45`, `0 < ε`, `(13426 / ε)^2 ≤ m`, and
`A ∈ extremalBases m`, then
`|(#A)^2 / m - (⌊R_m / 2⌋ + 1 / 2)| ≤ √(ruzsaRadicand m) + ε`. -/
theorem abs_density_sub_le_of_mem_extremalBases {m : ℕ} [NeZero m] (hm : 45 < m)
    {ε : ℝ} (hε : 0 < ε) (hmε : (13426 / ε) ^ 2 ≤ (m : ℝ))
    {A : Finset (ZMod m)} (hA : A ∈ extremalBases m) :
    |(#A : ℝ) ^ 2 / (m : ℝ) - ((⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 2)| ≤
      Real.sqrt (ruzsaRadicand m) + ε := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsqrt_ge : 13426 / ε ≤ Real.sqrt m := by
    calc
      13426 / ε = Real.sqrt ((13426 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt m := Real.sqrt_le_sqrt hmε
  have herr_le : 13426 / Real.sqrt m ≤ ε := by
    rw [div_le_iff₀ hsqrt_m_pos]
    have hmul := (div_le_iff₀ hε).mp hsqrt_ge
    linarith
  have hq := sq_density_sub_le_of_mem_extremalBases hm hA
  have hrad_pos := ruzsaRadicand_pos_of_gt_45 hm
  have hhalf := half_le_sqrt_ruzsaRadicand_of_gt_45 hm
  have hsq_rad : Real.sqrt (ruzsaRadicand m) ^ 2 = ruzsaRadicand m := Real.sq_sqrt hrad_pos.le
  have hsq_le :
      ((#A : ℝ) ^ 2 / (m : ℝ) - ((⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 2)) ^ 2 ≤
        (Real.sqrt (ruzsaRadicand m) + ε) ^ 2 := by
    have hmargin : ruzsaRadicand m + ε ≤ (Real.sqrt (ruzsaRadicand m) + ε) ^ 2 := by
      nlinarith [sq_nonneg ε]
    linarith
  have hrhs_nonneg : 0 ≤ Real.sqrt (ruzsaRadicand m) + ε := by positivity
  calc
    |(#A : ℝ) ^ 2 / (m : ℝ) - ((⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 2)|
      = Real.sqrt (((#A : ℝ) ^ 2 / (m : ℝ) -
          ((⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 2)) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((Real.sqrt (ruzsaRadicand m) + ε) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (ruzsaRadicand m) + ε := Real.sqrt_sq hrhs_nonneg

/-- **Explicit-threshold extremal cardinality bounds** in terms of `ruzsaLowerFactor` and
`ruzsaStar`: for every `ε > 0`, there exists an explicit threshold `M₀` such that every `m ≥ M₀`
and `A ∈ extremalBases m` satisfy
`(ruzsaLowerFactor m - ε) * m ≤ (#A)^2 ≤ (ruzsaStar m + ε) * m`. -/
theorem card_sq_bounds_ruzsaStar_of_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ [NeZero m] {A : Finset (ZMod m)},
      A ∈ extremalBases m →
        (ruzsaLowerFactor m - ε) * (m : ℝ) ≤ (#A : ℝ) ^ 2 ∧
          (#A : ℝ) ^ 2 ≤ (ruzsaStar m + ε) * (m : ℝ) := by
  refine ⟨max 46 ⌈(13426 / ε) ^ 2⌉₊, ?_⟩
  intro m hm _ A hA
  have hm45 : 45 < m := lt_of_lt_of_le (by decide : 45 < 46) ((le_max_left _ _).trans hm)
  have hmε : (13426 / ε) ^ 2 ≤ (m : ℝ) := by
    have hnat : ⌈(13426 / ε) ^ 2⌉₊ ≤ m := (le_max_right _ _).trans hm
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have ⟨hlo, hhi⟩ := abs_le.mp (abs_density_sub_le_of_mem_extremalBases hm45 hε hmε hA)
  have hlow_div : ruzsaLowerFactor m - ε ≤ (#A : ℝ) ^ 2 / (m : ℝ) := by
    rw [ruzsaLowerFactor_def]
    linarith
  have hhigh_div : (#A : ℝ) ^ 2 / (m : ℝ) ≤ ruzsaStar m + ε := by
    rw [ruzsaStar_def]
    linarith
  exact ⟨(le_div_iff₀ hm_pos).mp hlow_div, (div_le_iff₀ hm_pos).mp hhigh_div⟩

/-- **Asymptotic extremal cardinality bounds** phrased via `ruzsaLowerFactor` and `ruzsaStar`:
for every `ε > 0` and all sufficiently large `m`, every `A ∈ extremalBases m` satisfies
`(ruzsaLowerFactor m - ε) * m ≤ (#A)^2 ≤ (ruzsaStar m + ε) * m`. -/
theorem card_sq_bounds_ruzsaStar {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m] {A : Finset (ZMod m)},
      A ∈ extremalBases m →
        (ruzsaLowerFactor m - ε) * (m : ℝ) ≤ (#A : ℝ) ^ 2 ∧
          (#A : ℝ) ^ 2 ≤ (ruzsaStar m + ε) * (m : ℝ) :=
  Filter.eventually_atTop.mpr (card_sq_bounds_ruzsaStar_of_ge hε)

/-- **Asymptotic squared-cardinality bounds for extremal Ruzsa bases**: for any fixed `ε > 0` and
all sufficiently large moduli `m`, every `A ∈ extremalBases m` satisfies
`(⌊R_m / 2⌋ + 1 / 2 - √(⌊R_m / 2⌋^2 - 3 ⌊R_m / 2⌋ + 1 / 4) - ε) * m ≤ (#A)^2` and
`(#A)^2 ≤ (⌊R_m / 2⌋ + 1 / 2 + √(⌊R_m / 2⌋^2 - 3 ⌊R_m / 2⌋ + 1 / 4) + ε) * m`. -/
theorem card_sq_bounds_of_mem_extremalBases {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m] {A : Finset (ZMod m)},
      A ∈ extremalBases m →
        ((⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 2 -
          Real.sqrt ((⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) ^ 2 -
            3 * (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 4) - ε) * (m : ℝ) ≤
          (#A : ℝ) ^ 2 ∧
        (#A : ℝ) ^ 2 ≤
          ((⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 2 +
            Real.sqrt ((⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) ^ 2 -
              3 * (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) + 1 / 4) + ε) * (m : ℝ) := by
  filter_upwards [card_sq_bounds_ruzsaStar hε] with m hm _ A hA
  simpa only [ruzsaLowerFactor_def, ruzsaStar_def, ruzsaRadicand_def] using hm hA

/-! ### 4. Global `√(191 m)` Upper Bound and `R_m = 6` Specialization -/

/-- For all sufficiently large moduli `m`, every extremal Ruzsa basis `A ∈ extremalBases m`
satisfies `(#A : ℝ) ^ 2 ≤ 191 * m`. -/
theorem card_sq_le_191_mul :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m] {A : Finset (ZMod m)},
      A ∈ extremalBases m → (#A : ℝ) ^ 2 ≤ 191 * (m : ℝ) := by
  filter_upwards [card_sq_bounds_ruzsaStar (by norm_num : (0 : ℝ) < 1 / 200),
    Filter.eventually_gt_atTop 45] with m hm hm45 _ A hA
  have hub := (hm hA).2
  have hlt := ruzsaStar_add_inv_200_lt_191_of_gt_45 hm45
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- For all sufficiently large moduli `m`, every extremal Ruzsa basis `A ∈ extremalBases m`
satisfies `(#A : ℝ) ≤ √(191 * m)`. -/
theorem card_le_sqrt_191_mul :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m] {A : Finset (ZMod m)},
      A ∈ extremalBases m → (#A : ℝ) ≤ Real.sqrt (191 * (m : ℝ)) := by
  filter_upwards [card_sq_le_191_mul] with m hm _ A hA
  calc
    (#A : ℝ) = Real.sqrt ((#A : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg #A)).symm
    _ ≤ Real.sqrt (191 * (m : ℝ)) := Real.sqrt_le_sqrt (hm hA)

/-- For any fixed `ε > 0` and all sufficiently large moduli `m`, every extremal Ruzsa basis
`A ∈ extremalBases m` with `ZMod.ruzsaNumber m = 6` satisfies
`(√3 - ε) * √m ≤ #A ≤ (2 + ε) * √m`. -/
theorem card_bounds_of_ruzsaNumber_eq_six {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m] {A : Finset (ZMod m)},
      A ∈ extremalBases m → ZMod.ruzsaNumber m = 6 →
        (Real.sqrt 3 - ε) * Real.sqrt m ≤ (#A : ℝ) ∧
          (#A : ℝ) ≤ (2 + ε) * Real.sqrt m := by
  filter_upwards [card_sq_bounds_ruzsaStar hε] with m hm _ A hA hR
  obtain ⟨hlo, hhi⟩ := hm hA
  rw [ruzsaLowerFactor_eq_three_of_ruzsaNumber_eq_six hR] at hlo
  rw [ruzsaStar_eq_four_of_ruzsaNumber_eq_six hR] at hhi
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsqrt_m_nonneg : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  have hsq_m : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt hm_nonneg
  refine ⟨?_, ?_⟩
  · rcases le_or_gt (Real.sqrt 3) ε with hge | hlt
    · have hnonpos : (Real.sqrt 3 - ε) * Real.sqrt m ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hsqrt_m_nonneg
      exact hnonpos.trans (Nat.cast_nonneg #A)
    · have h1lt : (1 : ℝ) < Real.sqrt 3 := by
        calc
          (1 : ℝ) = Real.sqrt ((1 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hsq_3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hfactor : (Real.sqrt 3 - ε) ^ 2 ≤ 3 - ε := by
        have hgt1 : 1 < 2 * Real.sqrt 3 - ε := by linarith
        have hmul : ε < ε * (2 * Real.sqrt 3 - ε) := by nlinarith
        nlinarith
      have hlhs_sq : ((Real.sqrt 3 - ε) * Real.sqrt m) ^ 2 ≤ (#A : ℝ) ^ 2 := by
        calc
          ((Real.sqrt 3 - ε) * Real.sqrt m) ^ 2
            = (Real.sqrt 3 - ε) ^ 2 * (m : ℝ) := by rw [mul_pow, hsq_m]
          _ ≤ (3 - ε) * (m : ℝ) := mul_le_mul_of_nonneg_right hfactor hm_nonneg
          _ ≤ (#A : ℝ) ^ 2 := hlo
      have hlhs_nonneg : 0 ≤ (Real.sqrt 3 - ε) * Real.sqrt m :=
        mul_nonneg (by linarith) hsqrt_m_nonneg
      calc
        (Real.sqrt 3 - ε) * Real.sqrt m
          = Real.sqrt (((Real.sqrt 3 - ε) * Real.sqrt m) ^ 2) :=
            (Real.sqrt_sq hlhs_nonneg).symm
        _ ≤ Real.sqrt ((#A : ℝ) ^ 2) := Real.sqrt_le_sqrt hlhs_sq
        _ = (#A : ℝ) := Real.sqrt_sq (Nat.cast_nonneg #A)
  · have hfactor : 4 + ε ≤ (2 + ε) ^ 2 := by nlinarith [sq_nonneg ε]
    have hrhs_sq : (#A : ℝ) ^ 2 ≤ ((2 + ε) * Real.sqrt m) ^ 2 := by
      calc
        (#A : ℝ) ^ 2 ≤ (4 + ε) * (m : ℝ) := hhi
        _ ≤ (2 + ε) ^ 2 * (m : ℝ) := mul_le_mul_of_nonneg_right hfactor hm_nonneg
        _ = ((2 + ε) * Real.sqrt m) ^ 2 := by rw [mul_pow, hsq_m]
    have hrhs_nonneg : 0 ≤ (2 + ε) * Real.sqrt m := by positivity
    calc
      (#A : ℝ) = Real.sqrt ((#A : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg #A)).symm
      _ ≤ Real.sqrt (((2 + ε) * Real.sqrt m) ^ 2) := Real.sqrt_le_sqrt hrhs_sq
      _ = (2 + ε) * Real.sqrt m := Real.sqrt_sq hrhs_nonneg

/-- Conditional on `RuzsaSixFromFortyConjecture`, for any fixed `ε > 0` and all sufficiently large
moduli `m`, every extremal Ruzsa basis `A ∈ extremalBases m` satisfies
`(√3 - ε) * √m ≤ #A ≤ (2 + ε) * √m`. -/
theorem card_bounds_of_ruzsaSixFromFortyConjecture
    (hconj : RuzsaSixFromFortyConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m] {A : Finset (ZMod m)},
      A ∈ extremalBases m →
        (Real.sqrt 3 - ε) * Real.sqrt m ≤ (#A : ℝ) ∧
          (#A : ℝ) ≤ (2 + ε) * Real.sqrt m := by
  filter_upwards [card_bounds_of_ruzsaNumber_eq_six hε, Filter.eventually_ge_atTop 40]
    with m hm hm40 _ A hA
  exact hm hA (hconj m hm40)

end Papers.arxiv_2606_11069
