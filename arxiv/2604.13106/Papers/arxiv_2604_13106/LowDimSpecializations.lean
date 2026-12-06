module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine L. Mahu, Benoît F. Sehba,
   Cecilia D. Williams, "Weighted Product Inequalities for the Sine Function: A Gamma-Function
   Approach and Sharp Comparisons", arXiv:2604.13106 (v1), https://arxiv.org/abs/2604.13106.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13106.GeneralComparisons

/-!
# Two-Dimensional, Three-Dimensional, and One-Dimensional Specializations

This module formalizes Subsections 4.3 and 4.4 of Augustine L. Mahu, Benoît F. Sehba, and
Cecilia D. Williams, *"Weighted Product Inequalities for the Sine Function: A Gamma-Function
Approach and Sharp Comparisons"*, `arXiv:2604.13106v1`.

## Main declarations

* `Papers.arxiv_2604_13106.twoDimBoundA`, `Papers.arxiv_2604_13106.twoDimBoundB`, and
  `Papers.arxiv_2604_13106.prod_twoDim_sin_le_min`: competing upper bounds `A(x, y)` and
  `B(x, y)` in two variables (Corollary 4.1, eq. (22), `BLWilliams.tex:519-531`).
* `Papers.arxiv_2604_13106.sin_mul_sin_pow_le_piecewise` and
  `Papers.arxiv_2604_13106.sin_two_pi_mul_sin_sq_le`: one-parameter specialization
  `x = 1 - k y` (Corollary 4.2, eqs. (23)–(24), `BLWilliams.tex:535-550`).
* `Papers.arxiv_2604_13106.twoDimBoundA_ge_twoDimBoundB_iff`,
  `Papers.arxiv_2604_13106.twoDimBoundA_compare_twoDimBoundB`, and
  `Papers.arxiv_2604_13106.compare2D_source_counterexample`: comparison of `A(x, y)` and
  `B(x, y)` (Corollary 4.3, `BLWilliams.tex:559-568`, with sign correction and counterexample).
* `Papers.arxiv_2604_13106.sin_pi_le_sin_two_pi_mul_one_sub` and
  `Papers.arxiv_2604_13106.sin_pi_eq_sin_two_pi_mul_one_sub_iff`: diagonal inequality
  `sin(π x) ≤ sin(2 π x (1 - x))` (Corollary 4.4, eq. (25), `BLWilliams.tex:610-616`).
* `Papers.arxiv_2604_13106.threeDimBoundS`, `Papers.arxiv_2604_13106.threeDimBoundT`,
  `Papers.arxiv_2604_13106.threeDimDiscriminant`,
  `Papers.arxiv_2604_13106.prod_threeDim_sin_le_min`, and
  `Papers.arxiv_2604_13106.threeDimBoundS_compare_threeDimBoundT`: three-variable cyclic
  bounds and their comparison (Corollaries 4.5–4.6, `BLWilliams.tex:646-690`).
* `Papers.arxiv_2604_13106.prod_diagonal_xxz_le_sharp`,
  `Papers.arxiv_2604_13106.prod_diagonal_xyy_le_sharp`,
  `Papers.arxiv_2604_13106.prod_diagonal_xyx_le_sharp`, their unswapped counterparts,
  the slice equality characterizations `threeDimBoundS_{xxz,xyy,xyx}_eq_T_iff` and
  `diagonal_{xxz,xyy,xyx}_rhs_eq_iff`, and branch-selection counterexamples: two-variable
  diagonal reductions of the three-variable inequality (Corollaries 4.7–4.9,
  `BLWilliams.tex:794-946`).
* `Papers.arxiv_2604_13106.sin_pi_le_piecewise_repaired` and
  `Papers.arxiv_2604_13106.cor_3Dto1D_source_counterexample`: one-variable reduction from the
  three-variable diagonal bounds (Corollary 4.10, `BLWilliams.tex:1003-1012`, with repaired
  second branch and counterexample).

## Source correspondence

* `arXiv:2604.13106v1` Section 4.3, Corollary 4.1 (`BLWilliams.tex:519-531`) ->
  `Papers.arxiv_2604_13106.prod_twoDim_sin_le_min`.
* `arXiv:2604.13106v1` Section 4.3, Corollary 4.2 (`BLWilliams.tex:535-550`) ->
  `Papers.arxiv_2604_13106.sin_mul_sin_pow_le_piecewise`,
  `Papers.arxiv_2604_13106.sin_two_pi_mul_sin_sq_le`.
* `arXiv:2604.13106v1` Section 4.3, Corollary 4.3 (`BLWilliams.tex:559-568`) ->
  `Papers.arxiv_2604_13106.twoDimBoundA_compare_twoDimBoundB`,
  `Papers.arxiv_2604_13106.compare2D_source_counterexample`.
* `arXiv:2604.13106v1` Section 4.3, Corollary 4.4 (`BLWilliams.tex:610-616`) ->
  `Papers.arxiv_2604_13106.sin_pi_le_sin_two_pi_mul_one_sub`,
  `Papers.arxiv_2604_13106.sin_pi_eq_sin_two_pi_mul_one_sub_iff`.
* `arXiv:2604.13106v1` Section 4.4, Corollaries 4.5–4.6 (`BLWilliams.tex:646-690`) ->
  `Papers.arxiv_2604_13106.prod_threeDim_sin_le_min`,
  `Papers.arxiv_2604_13106.threeDimBoundS_compare_threeDimBoundT`.
* `arXiv:2604.13106v1` Section 4.4, Corollaries 4.7–4.9 (`BLWilliams.tex:794-946`) ->
  `Papers.arxiv_2604_13106.prod_diagonal_xxz_le_sharp`,
  `Papers.arxiv_2604_13106.threeDimBoundS_xxz_eq_T_iff`,
  `Papers.arxiv_2604_13106.diagonal_xxz_rhs_eq_iff`,
  `Papers.arxiv_2604_13106.prod_diagonal_xyy_le_sharp`,
  `Papers.arxiv_2604_13106.threeDimBoundS_xyy_eq_T_iff`,
  `Papers.arxiv_2604_13106.diagonal_xyy_rhs_eq_iff`,
  `Papers.arxiv_2604_13106.prod_diagonal_xyx_le_sharp`,
  `Papers.arxiv_2604_13106.threeDimBoundS_xyx_eq_T_iff`,
  `Papers.arxiv_2604_13106.diagonal_xyx_rhs_eq_iff`.
* `arXiv:2604.13106v1` Section 4.4, Corollary 4.10 (`BLWilliams.tex:1003-1012`) ->
  `Papers.arxiv_2604_13106.sin_pi_le_piecewise_repaired`,
  `Papers.arxiv_2604_13106.cor_3Dto1D_source_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for full details on:
1. Corollary 4.3 (`BLWilliams.tex:559-568`): the strict comparison signs between `A(x, y)` and
   `B(x, y)` are reversed (`A(x, y) < B(x, y)` holds when `(x - 1/2)(y - 1/2) > 0`, as witnessed
   at `(3/4, 3/4)`).
2. Corollaries 4.7–4.9 (`BLWilliams.tex:794-946`): the piecewise upper bounds hold as stated
   (since `LHS ≤ min{S, T} ≤ max{S, T}`), but the two branches `S` and `T` are swapped relative to
   `min{S, T}` (verified at `(3/4, 3/4)`).
3. Corollary 4.10 (`BLWilliams.tex:1003-1012`): the claimed bound `sin(π x) ≤ sin(π (1 + 2 x) / 3)`
   on `[1/3, 1)` fails at `x = 3/4`; the valid bound from `S(x, x, x)` uses `sin(π (1 + x) / 3)` on
   `[1/3, 2/3]` and `sin(2 π x (1 - x))` on `(0, 1/3] ∪ [2/3, 1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_13106

open Finset Set

/-! ### Two-dimensional specialization -/

/-- First two-variable upper bound `A(x, y) = (sin(π y / (1 - x + y))) ^ (1 - x + y)` in
Corollary 4.1. -/
@[expose] def twoDimBoundA (x y : ℝ) : ℝ :=
  Real.sin (Real.pi * y / (1 - x + y)) ^ (1 - x + y)

/-- Second two-variable upper bound `B(x, y) = (sin(2 π y (1 - x) / (1 - x + y))) ^ (1 - x + y)`
in Corollary 4.1. -/
@[expose] def twoDimBoundB (x y : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * y * (1 - x) / (1 - x + y)) ^ (1 - x + y)

@[simp]
lemma twoDimBoundA_def (x y : ℝ) :
    twoDimBoundA x y = Real.sin (Real.pi * y / (1 - x + y)) ^ (1 - x + y) :=
  rfl

@[simp]
lemma twoDimBoundB_def (x y : ℝ) :
    twoDimBoundB x y = Real.sin (2 * Real.pi * y * (1 - x) / (1 - x + y)) ^ (1 - x + y) :=
  rfl

private def twoDimWeights (x y : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1 - x else y

private lemma twoDimWeights_mem_Ioo {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1)
    (i : Fin 2) : twoDimWeights x y i ∈ Set.Ioo 0 1 := by
  fin_cases i
  · exact ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
  · exact hy

private lemma twoDim_cyclicWeightSum {x y : ℝ} :
    cyclicWeightSum (twoDimWeights x y) = 1 - x + y := by
  simp [cyclicWeightSum_def, Fin.sum_univ_two, twoDimWeights]

private lemma twoDim_cyclicBoundS {x y : ℝ} :
    cyclicBoundS (twoDimWeights x y) = twoDimBoundA x y := by
  rw [cyclicBoundS_def, twoDim_cyclicWeightSum]
  simp only [cyclicArgS_def, Fin.sum_univ_one, twoDimBoundA_def, twoDimWeights]
  norm_num
  congr 2
  ring

private lemma twoDim_cyclicBoundT {x y : ℝ} :
    cyclicBoundT (twoDimWeights x y) = twoDimBoundB x y := by
  rw [cyclicBoundT_def, twoDim_cyclicWeightSum]
  simp only [cyclicArgT_def, Fin.sum_univ_one, twoDimBoundB_def, twoDimWeights]
  norm_num
  congr 2
  ring

/-- Two-variable weighted sine product inequality (Corollary 4.1, eq. (22),
`BLWilliams.tex:519-531`): for `x, y ∈ (0, 1)`,
`sin(π x) ^ y * sin(π y) ^ (1 - x) ≤ min (twoDimBoundA x y) (twoDimBoundB x y)`. -/
theorem prod_twoDim_sin_le_min {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * x) ^ y * Real.sin (Real.pi * y) ^ (1 - x) ≤
      min (twoDimBoundA x y) (twoDimBoundB x y) := by
  have hlam := twoDimWeights_mem_Ioo hx hy
  have hS := prod_cyclic_sin_le_cyclicBoundS hlam
  have hT := prod_cyclic_sin_le_cyclicBoundT hlam
  have hlhs :
      (∏ i : Fin 1, Real.sin (Real.pi * twoDimWeights x y i.castSucc) ^
          twoDimWeights x y i.succ) *
        Real.sin (Real.pi * twoDimWeights x y (Fin.last 1)) ^ twoDimWeights x y 0 =
        Real.sin (Real.pi * x) ^ y * Real.sin (Real.pi * y) ^ (1 - x) := by
    simp only [Fin.prod_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one, twoDimWeights]
    norm_num
    have hsin : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    simp [hsin]
  rw [hlhs, twoDim_cyclicBoundS] at hS
  rw [hlhs, twoDim_cyclicBoundT] at hT
  exact le_min hS hT

/-- Exact comparison equivalence between `twoDimBoundA x y` and `twoDimBoundB x y` on `(0, 1)^2`:
`B(x, y) ≤ A(x, y) ↔ (x - 1/2)(y - 1/2) ≤ 0`. -/
theorem twoDimBoundA_ge_twoDimBoundB_iff {x y : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (hy : y ∈ Set.Ioo 0 1) :
    twoDimBoundB x y ≤ twoDimBoundA x y ↔ (x - 1 / 2) * (y - 1 / 2) ≤ 0 := by
  have hcmp := cyclicBoundS_ge_cyclicBoundT_iff (twoDimWeights_mem_Ioo hx hy)
  rw [twoDim_cyclicBoundS, twoDim_cyclicBoundT] at hcmp
  rw [hcmp]
  have hdisc :
      cyclicDiscriminant (twoDimWeights x y) * (2 * twoDimWeights x y (Fin.last 1) - 1) =
        4 * y * ((x - 1 / 2) * (y - 1 / 2)) := by
    simp only [cyclicDiscriminant_def, Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      twoDimWeights]
    norm_num
    ring
  rw [hdisc]
  have hy4 : 0 < 4 * y := by linarith [hy.1]
  constructor <;> intro h <;> nlinarith

/-- Equality case between `twoDimBoundA x y` and `twoDimBoundB x y` on `(0, 1)^2`: `A(x, y) =
B(x, y) ↔ x = 1/2 ∨ y = 1/2`. -/
theorem twoDimBoundA_eq_twoDimBoundB_iff {x y : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (hy : y ∈ Set.Ioo 0 1) :
    twoDimBoundA x y = twoDimBoundB x y ↔ x = 1 / 2 ∨ y = 1 / 2 := by
  have heq := cyclicBoundS_eq_cyclicBoundT_iff (twoDimWeights_mem_Ioo hx hy)
  rw [twoDim_cyclicBoundS, twoDim_cyclicBoundT] at heq
  rw [heq]
  simp only [cyclicDiscriminant_def, Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero,
    twoDimWeights]
  norm_num
  have hy0 : y ≠ 0 := hy.1.ne'
  rw [or_iff_right hy0]
  constructor
  · rintro (h1 | h2)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h1 | h2)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- Repaired three-case comparison between `twoDimBoundA x y` and `twoDimBoundB x y` on `(0,
1)^2`: `B(x, y) < A(x, y)` when `(x - 1/2)(y - 1/2) < 0`, `A(x, y) = B(x, y)`
when `x = 1/2 ∨ y = 1/2`, and `A(x, y) < B(x, y)` when `0 < (x - 1/2)(y - 1/2)`. -/
theorem twoDimBoundA_compare_twoDimBoundB {x y : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (hy : y ∈ Set.Ioo 0 1) :
    ((x - 1 / 2) * (y - 1 / 2) < 0 → twoDimBoundB x y < twoDimBoundA x y) ∧
    ((x = 1 / 2 ∨ y = 1 / 2) → twoDimBoundA x y = twoDimBoundB x y) ∧
    (0 < (x - 1 / 2) * (y - 1 / 2) → twoDimBoundA x y < twoDimBoundB x y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hle := (twoDimBoundA_ge_twoDimBoundB_iff hx hy).mpr hlt.le
    have hne : twoDimBoundB x y ≠ twoDimBoundA x y := by
      intro heq
      rcases (twoDimBoundA_eq_twoDimBoundB_iff hx hy).mp heq.symm with h | h <;>
        simp [h] at hlt
    exact lt_of_le_of_ne hle hne
  · exact (twoDimBoundA_eq_twoDimBoundB_iff hx hy).mpr
  · intro hgt
    have hnle : ¬ twoDimBoundB x y ≤ twoDimBoundA x y := by
      rw [twoDimBoundA_ge_twoDimBoundB_iff hx hy]
      linarith
    exact lt_of_not_ge hnle

/-- Counterexample to the strict inequality direction in Corollary 4.3:
at `(x, y) = (3/4, 3/4) ∈ (0, 1)^2`, `(x - 1/2)(y - 1/2) = 1/16 > 0` while
`twoDimBoundA (3/4) (3/4) < twoDimBoundB (3/4) (3/4)`. -/
theorem compare2D_source_counterexample :
    let x : ℝ := 3 / 4
    let y : ℝ := 3 / 4
    x ∈ Set.Ioo 0 1 ∧ y ∈ Set.Ioo 0 1 ∧
      0 < (x - 1 / 2) * (y - 1 / 2) ∧ twoDimBoundA x y < twoDimBoundB x y := by
  intro x y
  have hx : x ∈ Set.Ioo 0 1 := ⟨by norm_num [x], by norm_num [x]⟩
  have hy : y ∈ Set.Ioo 0 1 := ⟨by norm_num [y], by norm_num [y]⟩
  have hpos : 0 < (x - 1 / 2) * (y - 1 / 2) := by norm_num [x, y]
  exact ⟨hx, hy, hpos, (twoDimBoundA_compare_twoDimBoundB hx hy).2.2 hpos⟩

/-- One-parameter specialization `x = 1 - k y` (Corollary 4.2, eq. (23), `BLWilliams.tex:535-544`):
for `k ≥ 1` and `0 < y < 1 / k`,
`sin(k π y) * sin(π y) ^ k ≤ sin(π / (k + 1)) ^ (k + 1)` if `y ≤ 1 / (2 k)`, and
`sin(k π y) * sin(π y) ^ k ≤ sin(2 π k y / (k + 1)) ^ (k + 1)` otherwise. -/
theorem sin_mul_sin_pow_le_piecewise {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy0 : 0 < y)
    (hyk : y < 1 / (k : ℝ)) :
    Real.sin ((k : ℝ) * Real.pi * y) * Real.sin (Real.pi * y) ^ k ≤
      if y ≤ 1 / (2 * (k : ℝ)) then
        Real.sin (Real.pi / ((k : ℝ) + 1)) ^ (k + 1)
      else
        Real.sin (2 * Real.pi * (k : ℝ) * y / ((k : ℝ) + 1)) ^ (k + 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hky_lt : (k : ℝ) * y < 1 := (lt_div_iff₀' hk_pos).mp hyk
  let x : ℝ := 1 - (k : ℝ) * y
  have hx : x ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hky_lt, sub_lt_self 1 (mul_pos hk_pos hy0)⟩
  have hk1 : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hk) hk_pos.le
  have hy : y ∈ Set.Ioo 0 1 := ⟨hy0, hyk.trans_le hk1⟩
  have hnum : 2 * (k : ℝ) * y < (k : ℝ) + 1 := by
    have hk_ge : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  have h2d := prod_twoDim_sin_le_min hx hy
  have h1xy : 1 - x + y = ((k : ℝ) + 1) * y := by
    simp only [x]
    ring
  have hsin_x : Real.sin (Real.pi * x) = Real.sin ((k : ℝ) * Real.pi * y) := by
    have hx_sub : Real.pi * x = Real.pi - (k : ℝ) * Real.pi * y := by
      simp only [x]
      ring
    rw [hx_sub, Real.sin_pi_sub]
  have hlhs :
      Real.sin (Real.pi * x) ^ y * Real.sin (Real.pi * y) ^ (1 - x) =
        (Real.sin ((k : ℝ) * Real.pi * y) * Real.sin (Real.pi * y) ^ k) ^ y := by
    have hsin1_nonneg : 0 ≤ Real.sin ((k : ℝ) * Real.pi * y) :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos (mul_pos hk_pos Real.pi_pos) hy0)
        (by nlinarith [Real.pi_pos])).le
    have hsin2_nonneg : 0 ≤ Real.sin (Real.pi * y) :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy.1)
        (by nlinarith [Real.pi_pos, hy.2])).le
    have h1x : 1 - x = (k : ℝ) * y := by simp only [x]; ring
    rw [hsin_x, h1x, Real.mul_rpow hsin1_nonneg (pow_nonneg hsin2_nonneg k),
      ← Real.rpow_natCast (Real.sin (Real.pi * y)) k, ← Real.rpow_mul hsin2_nonneg, mul_comm]
  have hA :
      twoDimBoundA x y = (Real.sin (Real.pi / ((k : ℝ) + 1)) ^ (k + 1)) ^ y := by
    simp only [twoDimBoundA_def, h1xy]
    have harg : Real.pi * y / (((k : ℝ) + 1) * y) = Real.pi / ((k : ℝ) + 1) := by
      field_simp [hy0.ne', (add_pos hk_pos zero_lt_one).ne']
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi / ((k : ℝ) + 1)) := by
      refine (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith)) ?_).le
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
    rw [harg, ← Real.rpow_natCast (Real.sin (Real.pi / ((k : ℝ) + 1))) (k + 1),
      ← Real.rpow_mul hsin_nonneg, Nat.cast_add, Nat.cast_one]
  have hB :
      twoDimBoundB x y =
        (Real.sin (2 * Real.pi * (k : ℝ) * y / ((k : ℝ) + 1)) ^ (k + 1)) ^ y := by
    simp only [twoDimBoundB_def, h1xy]
    have h1x : 1 - x = (k : ℝ) * y := by simp only [x]; ring
    rw [h1x]
    have harg :
        2 * Real.pi * y * ((k : ℝ) * y) / (((k : ℝ) + 1) * y) =
          2 * Real.pi * (k : ℝ) * y / ((k : ℝ) + 1) := by
      field_simp [hy0.ne', (add_pos hk_pos zero_lt_one).ne']
    have hsin_nonneg : 0 ≤ Real.sin (2 * Real.pi * (k : ℝ) * y / ((k : ℝ) + 1)) := by
      refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).le
      · exact div_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hk_pos) hy0) (by linarith)
      · rw [div_lt_iff₀ (by linarith)]
        nlinarith [Real.pi_pos, hnum]
    rw [harg, ← Real.rpow_natCast (Real.sin (2 * Real.pi * (k : ℝ) * y / ((k : ℝ) + 1))) (k + 1),
      ← Real.rpow_mul hsin_nonneg, Nat.cast_add, Nat.cast_one]
  rw [hlhs, hA, hB] at h2d
  have hlhs_nonneg :
      0 ≤ Real.sin ((k : ℝ) * Real.pi * y) * Real.sin (Real.pi * y) ^ k := by
    refine mul_nonneg ?_ (pow_nonneg ?_ k)
    · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos (mul_pos hk_pos Real.pi_pos) hy0)
        (by nlinarith [Real.pi_pos])).le
    · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy.1)
        (by nlinarith [Real.pi_pos, hy.2])).le
  have hA_base_nonneg : 0 ≤ Real.sin (Real.pi / ((k : ℝ) + 1)) ^ (k + 1) :=
    pow_nonneg (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
      ((div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]))).le _
  have hB_base_nonneg :
      0 ≤ Real.sin (2 * Real.pi * (k : ℝ) * y / ((k : ℝ) + 1)) ^ (k + 1) :=
    pow_nonneg (Real.sin_pos_of_pos_of_lt_pi
      (div_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hk_pos) hy0) (by linarith))
      ((div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos, hnum]))).le _
  split_ifs with hcase
  · have hleA := le_trans h2d (min_le_left _ _)
    exact (Real.rpow_le_rpow_iff hlhs_nonneg hA_base_nonneg hy0).mp hleA
  · have hleB := le_trans h2d (min_le_right _ _)
    exact (Real.rpow_le_rpow_iff hlhs_nonneg hB_base_nonneg hy0).mp hleB

/-- Particular case `k = 2` (eq. (24), `BLWilliams.tex:546-550`): for `0 < y < 1/4`,
`sin(2 π y) * sin(π y) ^ 2 ≤ 3 * √3 / 8`. -/
theorem sin_two_pi_mul_sin_sq_le {y : ℝ} (hy0 : 0 < y) (hy4 : y < 1 / 4) :
    Real.sin (2 * Real.pi * y) * Real.sin (Real.pi * y) ^ 2 ≤ 3 * Real.sqrt 3 / 8 := by
  have hy2 : y < 1 / (2 : ℕ) := by norm_num at *; linarith
  have hinst := sin_mul_sin_pow_le_piecewise (by omega : 1 ≤ 2) hy0 hy2
  have hle : y ≤ 1 / (2 * (2 : ℕ)) := by norm_num; linarith
  simp only [hle, ↓reduceIte] at hinst
  norm_num at hinst
  have hsin : (Real.sqrt 3 / 2) ^ 3 = 3 * Real.sqrt 3 / 8 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc
      (Real.sqrt 3 / 2) ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 / 8 := by ring
      _ = 3 * Real.sqrt 3 / 8 := by rw [hsq]
  rwa [hsin] at hinst

/-- Diagonal inequality (Corollary 4.4, eq. (25), `BLWilliams.tex:610-616`): for `x ∈ (0, 1)`,
`sin(π x) ≤ sin(2 π x (1 - x))`. -/
theorem sin_pi_le_sin_two_pi_mul_one_sub {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * x) ≤ Real.sin (2 * Real.pi * x * (1 - x)) := by
  have h2d := prod_twoDim_sin_le_min hx hx
  have hlhs : Real.sin (Real.pi * x) ^ x * Real.sin (Real.pi * x) ^ (1 - x) =
      Real.sin (Real.pi * x) := by
    have hsin_pos : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
    rw [← Real.rpow_add hsin_pos, add_sub_cancel, Real.rpow_one]
  have hB : twoDimBoundB x x = Real.sin (2 * Real.pi * x * (1 - x)) := by
    simp only [twoDimBoundB_def, sub_add_cancel, div_one, Real.rpow_one]
  rw [hlhs, hB] at h2d
  exact le_trans h2d (min_le_right _ _)

/-- Equality case of `sin_pi_le_sin_two_pi_mul_one_sub`: for `x ∈ (0, 1)`,
`sin(π x) = sin(2 π x (1 - x)) ↔ x = 1/2`. -/
theorem sin_pi_eq_sin_two_pi_mul_one_sub_iff {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * x) = Real.sin (2 * Real.pi * x * (1 - x)) ↔ x = 1 / 2 := by
  have heq := twoDimBoundA_eq_twoDimBoundB_iff hx hx
  have hA : twoDimBoundA x x = Real.sin (Real.pi * x) := by
    simp only [twoDimBoundA_def, sub_add_cancel, div_one, Real.rpow_one]
  have hB : twoDimBoundB x x = Real.sin (2 * Real.pi * x * (1 - x)) := by
    simp only [twoDimBoundB_def, sub_add_cancel, div_one, Real.rpow_one]
  rw [hA, hB] at heq
  rw [heq, or_self]

/-! ### Three-dimensional specialization -/

/-- First three-variable upper bound `S(x, y, z)` in Corollary 4.5. -/
@[expose] def threeDimBoundS (x y z : ℝ) : ℝ :=
  Real.sin (Real.pi / (x + y + z) * (y * (1 - x) + z * (1 - y) + x * z)) ^ (x + y + z)

/-- Second three-variable upper bound `T(x, y, z)` in Corollary 4.5. -/
@[expose] def threeDimBoundT (x y z : ℝ) : ℝ :=
  Real.sin (Real.pi / (x + y + z) * (x * y + y * z + x * z)) ^ (x + y + z)

/-- Three-variable comparison discriminant `δ = y(1 - 2x) + z(1 - 2y)` in Corollary 4.6. -/
@[expose] def threeDimDiscriminant (x y z : ℝ) : ℝ :=
  y * (1 - 2 * x) + z * (1 - 2 * y)

@[simp]
lemma threeDimBoundS_def (x y z : ℝ) :
    threeDimBoundS x y z =
      Real.sin (Real.pi / (x + y + z) * (y * (1 - x) + z * (1 - y) + x * z)) ^ (x + y + z) :=
  rfl

@[simp]
lemma threeDimBoundT_def (x y z : ℝ) :
    threeDimBoundT x y z =
      Real.sin (Real.pi / (x + y + z) * (x * y + y * z + x * z)) ^ (x + y + z) :=
  rfl

@[simp]
lemma threeDimDiscriminant_def (x y z : ℝ) :
    threeDimDiscriminant x y z = y * (1 - 2 * x) + z * (1 - 2 * y) :=
  rfl

private def threeDimWeights (x y z : ℝ) : Fin 3 → ℝ :=
  ![x, y, z]

private lemma threeDimWeights_mem_Ioo {x y z : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) (i : Fin 3) : threeDimWeights x y z i ∈ Set.Ioo 0 1 := by
  fin_cases i <;> assumption

private lemma threeDim_cyclicWeightSum {x y z : ℝ} :
    cyclicWeightSum (threeDimWeights x y z) = x + y + z := by
  simp [cyclicWeightSum_def, Fin.sum_univ_three, threeDimWeights, add_assoc]

private lemma threeDim_cyclicBoundS {x y z : ℝ} :
    cyclicBoundS (threeDimWeights x y z) = threeDimBoundS x y z := by
  rw [cyclicBoundS_def, threeDim_cyclicWeightSum]
  simp only [cyclicArgS_def, Fin.sum_univ_two, threeDimBoundS_def, threeDimWeights]
  norm_num

private lemma threeDim_cyclicBoundT {x y z : ℝ} :
    cyclicBoundT (threeDimWeights x y z) = threeDimBoundT x y z := by
  rw [cyclicBoundT_def, threeDim_cyclicWeightSum]
  simp only [cyclicArgT_def, Fin.sum_univ_two, threeDimBoundT_def, threeDimWeights]
  norm_num
  congr 2
  ring

/-- Three-variable cyclic sine product inequality (Corollary 4.5, eq. (26),
`BLWilliams.tex:646-663`): for `x, y, z ∈ (0, 1)`,
`sin(π x) ^ y * sin(π y) ^ z * sin(π z) ^ x ≤ min (threeDimBoundS x y z) (threeDimBoundT x y z)`. -/
theorem prod_threeDim_sin_le_min {x y z : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * x) ^ y * Real.sin (Real.pi * y) ^ z * Real.sin (Real.pi * z) ^ x ≤
      min (threeDimBoundS x y z) (threeDimBoundT x y z) := by
  have hlam := threeDimWeights_mem_Ioo hx hy hz
  have hS := prod_cyclic_sin_le_cyclicBoundS hlam
  have hT := prod_cyclic_sin_le_cyclicBoundT hlam
  have hlhs :
      (∏ i : Fin 2, Real.sin (Real.pi * threeDimWeights x y z i.castSucc) ^
          threeDimWeights x y z i.succ) *
        Real.sin (Real.pi * threeDimWeights x y z (Fin.last 2)) ^ threeDimWeights x y z 0 =
        Real.sin (Real.pi * x) ^ y * Real.sin (Real.pi * y) ^ z * Real.sin (Real.pi * z) ^ x := by
    simp only [Fin.prod_univ_two, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
      Fin.succ_one_eq_two, threeDimWeights]
    norm_num
  rw [hlhs, threeDim_cyclicBoundS] at hS
  rw [hlhs, threeDim_cyclicBoundT] at hT
  exact le_min hS hT

/-- Comparison equivalence in three variables (Corollary 4.6, eq. (27),
`BLWilliams.tex:668-690`): for `x, y, z ∈ (0, 1)`, `T(x, y, z) ≤ S(x, y, z) ↔ δ * (2 z - 1) ≤ 0`. -/
theorem threeDimBoundS_ge_threeDimBoundT_iff {x y z : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (hy : y ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    threeDimBoundT x y z ≤ threeDimBoundS x y z ↔
      threeDimDiscriminant x y z * (2 * z - 1) ≤ 0 := by
  have hcmp := cyclicBoundS_ge_cyclicBoundT_iff (threeDimWeights_mem_Ioo hx hy hz)
  rw [threeDim_cyclicBoundS, threeDim_cyclicBoundT] at hcmp
  rw [hcmp]
  simp only [cyclicDiscriminant_def, Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.castSucc_zero,
    Fin.succ_one_eq_two, Fin.castSucc_one, threeDimDiscriminant_def, threeDimWeights]
  norm_num

/-- Equality case in three variables: for `x, y, z ∈ (0, 1)`,
`S(x, y, z) = T(x, y, z) ↔ δ = 0 ∨ z = 1/2`. -/
theorem threeDimBoundS_eq_threeDimBoundT_iff {x y z : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (hy : y ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    threeDimBoundS x y z = threeDimBoundT x y z ↔
      threeDimDiscriminant x y z = 0 ∨ z = 1 / 2 := by
  have heq := cyclicBoundS_eq_cyclicBoundT_iff (threeDimWeights_mem_Ioo hx hy hz)
  rw [threeDim_cyclicBoundS, threeDim_cyclicBoundT] at heq
  rw [heq]
  simp only [cyclicDiscriminant_def, Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.castSucc_zero,
    Fin.succ_one_eq_two, Fin.castSucc_one, threeDimDiscriminant_def, threeDimWeights]
  norm_num

/-- Five-region comparison between `S(x, y, z)` and `T(x, y, z)` (Corollary 4.6, eq. (28),
`BLWilliams.tex:668-690`). -/
theorem threeDimBoundS_compare_threeDimBoundT {x y z : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (hy : y ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    (z < 1 / 2 ∧ 0 < threeDimDiscriminant x y z → threeDimBoundT x y z < threeDimBoundS x y z) ∧
    (z < 1 / 2 ∧ threeDimDiscriminant x y z < 0 → threeDimBoundS x y z < threeDimBoundT x y z) ∧
    ((z = 1 / 2 ∨ threeDimDiscriminant x y z = 0) →
      threeDimBoundS x y z = threeDimBoundT x y z) ∧
    (1 / 2 < z ∧ 0 < threeDimDiscriminant x y z → threeDimBoundS x y z < threeDimBoundT x y z) ∧
    (1 / 2 < z ∧ threeDimDiscriminant x y z < 0 →
      threeDimBoundT x y z < threeDimBoundS x y z) := by
  have hge := threeDimBoundS_ge_threeDimBoundT_iff hx hy hz
  have heq := threeDimBoundS_eq_threeDimBoundT_iff hx hy hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hzlt, hδ⟩
    have hle : threeDimBoundT x y z ≤ threeDimBoundS x y z :=
      hge.mpr (mul_nonpos_of_nonneg_of_nonpos hδ.le (by linarith))
    have hne : threeDimBoundS x y z ≠ threeDimBoundT x y z := fun h ↦ by
      rcases heq.mp h with h0 | hz2 <;> linarith
    exact lt_of_le_of_ne hle hne.symm
  · rintro ⟨hzlt, hδ⟩
    have hnle : ¬ threeDimBoundT x y z ≤ threeDimBoundS x y z := by
      rw [hge]
      nlinarith
    exact lt_of_not_ge hnle
  · rintro (hz2 | hδ)
    · exact heq.mpr (Or.inr hz2)
    · exact heq.mpr (Or.inl hδ)
  · rintro ⟨hzgt, hδ⟩
    have hnle : ¬ threeDimBoundT x y z ≤ threeDimBoundS x y z := by
      rw [hge]
      nlinarith
    exact lt_of_not_ge hnle
  · rintro ⟨hzgt, hδ⟩
    have hle : threeDimBoundT x y z ≤ threeDimBoundS x y z :=
      hge.mpr (mul_nonpos_of_nonpos_of_nonneg hδ.le (by linarith))
    have hne : threeDimBoundS x y z ≠ threeDimBoundT x y z := fun h ↦ by
      rcases heq.mp h with h0 | hz2 <;> linarith
    exact lt_of_le_of_ne hle hne.symm

/-! ### Two-angle reductions of the three-dimensional inequality -/

private lemma threeDimBoundS_xxz_eq (x z : ℝ) :
    threeDimBoundS x x z =
      Real.sin (Real.pi * (x * (1 - x) + z) / (2 * x + z)) ^ (2 * x + z) := by
  simp only [threeDimBoundS_def]
  congr 1
  · congr 1
    ring
  · ring

private lemma threeDimBoundT_xxz_eq (x z : ℝ) :
    threeDimBoundT x x z =
      Real.sin (Real.pi * x * (x + 2 * z) / (2 * x + z)) ^ (2 * x + z) := by
  simp only [threeDimBoundT_def]
  congr 1
  · congr 1
    ring
  · ring

/-- Comparison of `S(x, x, z)` and `T(x, x, z)` on `(0, 1)^2`:
`T(x, x, z) ≤ S(x, x, z) ↔ 0 ≤ (x - 1/2)(z - 1/2)`. -/
theorem threeDimBoundS_xxz_ge_T_iff {x z : ℝ} (hx : x ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    threeDimBoundT x x z ≤ threeDimBoundS x x z ↔ 0 ≤ (x - 1 / 2) * (z - 1 / 2) := by
  rw [threeDimBoundS_ge_threeDimBoundT_iff hx hx hz]
  have hfac :
      threeDimDiscriminant x x z * (2 * z - 1) =
        -4 * (x + z) * ((x - 1 / 2) * (z - 1 / 2)) := by
    simp only [threeDimDiscriminant_def]
    ring
  rw [hfac]
  have hxz : 0 < 4 * (x + z) := by linarith [hx.1, hz.1]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Equality case of `threeDimBoundS_xxz_ge_T_iff` (Corollary 4.7, `BLWilliams.tex:806, 829`):
for `x, z ∈ (0, 1)`, `S(x, x, z) = T(x, x, z) ↔ x = 1/2 ∨ z = 1/2`. -/
theorem threeDimBoundS_xxz_eq_T_iff {x z : ℝ} (hx : x ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    threeDimBoundS x x z = threeDimBoundT x x z ↔ x = 1 / 2 ∨ z = 1 / 2 := by
  rw [threeDimBoundS_eq_threeDimBoundT_iff hx hx hz]
  have hdisc : threeDimDiscriminant x x z = (x + z) * (1 - 2 * x) := by
    simp only [threeDimDiscriminant_def]
    ring
  have hxz : x + z ≠ 0 := by linarith [hx.1, hz.1]
  rw [hdisc, mul_eq_zero, or_iff_right hxz]
  constructor
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr h

/-- Explicit RHS equality characterization for Corollary 4.7 (eq. (29),
`BLWilliams.tex:796-806`): for `x, z ∈ (0, 1)`, the two piecewise bounds coincide iff
`x = 1/2 ∨ z = 1/2`. -/
theorem diagonal_xxz_rhs_eq_iff {x z : ℝ} (hx : x ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * (x * (1 - x) + z) / (2 * x + z)) ^ (2 * x + z) =
      Real.sin (Real.pi * x * (x + 2 * z) / (2 * x + z)) ^ (2 * x + z) ↔
      x = 1 / 2 ∨ z = 1 / 2 := by
  rw [← threeDimBoundS_xxz_eq, ← threeDimBoundT_xxz_eq]
  exact threeDimBoundS_xxz_eq_T_iff hx hz

/-- Sharp two-variable specialization `y = x` (Corollary 4.7, eq. (29), `BLWilliams.tex:794-807`):
for `x, z ∈ (0, 1)`, `sin(π x) ^ (x + z) * sin(π z) ^ x` is bounded by `T(x, x, z)` when
`0 ≤ (x - 1/2)(z - 1/2)` and by `S(x, x, z)` when `(x - 1/2)(z - 1/2) ≤ 0`. -/
theorem prod_diagonal_xxz_le_sharp {x z : ℝ} (hx : x ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * x) ^ (x + z) * Real.sin (Real.pi * z) ^ x ≤
      if 0 ≤ (x - 1 / 2) * (z - 1 / 2) then
        Real.sin (Real.pi * x * (x + 2 * z) / (2 * x + z)) ^ (2 * x + z)
      else
        Real.sin (Real.pi * (x * (1 - x) + z) / (2 * x + z)) ^ (2 * x + z) := by
  have h3d := prod_threeDim_sin_le_min hx hx hz
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  have hlhs :
      Real.sin (Real.pi * x) ^ x * Real.sin (Real.pi * x) ^ z * Real.sin (Real.pi * z) ^ x =
        Real.sin (Real.pi * x) ^ (x + z) * Real.sin (Real.pi * z) ^ x := by
    rw [← Real.rpow_add hsin_pos]
  rw [hlhs, threeDimBoundS_xxz_eq, threeDimBoundT_xxz_eq] at h3d
  split_ifs
  · exact le_trans h3d (min_le_right _ _)
  · exact le_trans h3d (min_le_left _ _)

/-- Source upper-bound inequality in Corollary 4.7 (eq. (29), `BLWilliams.tex:794-807`):
holds on `(0, 1)^2` since the product is bounded by `min{S, T}`. -/
theorem prod_diagonal_xxz_le_source {x z : ℝ} (hx : x ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * x) ^ (x + z) * Real.sin (Real.pi * z) ^ x ≤
      if 0 ≤ (x - 1 / 2) * (z - 1 / 2) then
        Real.sin (Real.pi * (x * (1 - x) + z) / (2 * x + z)) ^ (2 * x + z)
      else
        Real.sin (Real.pi * x * (x + 2 * z) / (2 * x + z)) ^ (2 * x + z) := by
  have h3d := prod_threeDim_sin_le_min hx hx hz
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  have hlhs :
      Real.sin (Real.pi * x) ^ x * Real.sin (Real.pi * x) ^ z * Real.sin (Real.pi * z) ^ x =
        Real.sin (Real.pi * x) ^ (x + z) * Real.sin (Real.pi * z) ^ x := by
    rw [← Real.rpow_add hsin_pos]
  rw [hlhs, threeDimBoundS_xxz_eq, threeDimBoundT_xxz_eq] at h3d
  split_ifs
  · exact le_trans h3d (min_le_left _ _)
  · exact le_trans h3d (min_le_right _ _)

/-- Witness for the branch-selection swap in Corollary 4.7:
at `(x, z) = (3/4, 3/4)`, `(x - 1/2)(z - 1/2) > 0` and `T(x, x, z) < S(x, x, z)`. -/
theorem diagonal3D_branch_counterexample :
    let x : ℝ := 3 / 4
    let z : ℝ := 3 / 4
    x ∈ Set.Ioo 0 1 ∧ z ∈ Set.Ioo 0 1 ∧
      0 < (x - 1 / 2) * (z - 1 / 2) ∧ threeDimBoundT x x z < threeDimBoundS x x z := by
  intro x z
  have hx : x ∈ Set.Ioo 0 1 := ⟨by norm_num [x], by norm_num [x]⟩
  have hz : z ∈ Set.Ioo 0 1 := ⟨by norm_num [z], by norm_num [z]⟩
  have hpos : 0 < (x - 1 / 2) * (z - 1 / 2) := by norm_num [x, z]
  have hle := (threeDimBoundS_xxz_ge_T_iff hx hz).mpr hpos.le
  have hne : threeDimBoundS x x z ≠ threeDimBoundT x x z := by
    rw [ne_eq, threeDimBoundS_eq_threeDimBoundT_iff hx hx hz]
    simp only [threeDimDiscriminant_def]
    norm_num [x, z]
  exact ⟨hx, hz, hpos, lt_of_le_of_ne hle hne.symm⟩

private lemma threeDimBoundS_xyy_eq (x y : ℝ) :
    threeDimBoundS x y y =
      Real.sin (Real.pi * y * (2 - y) / (x + 2 * y)) ^ (x + 2 * y) := by
  simp only [threeDimBoundS_def]
  congr 1
  · congr 1
    ring
  · ring

private lemma threeDimBoundT_xyy_eq (x y : ℝ) :
    threeDimBoundT x y y =
      Real.sin (Real.pi * y * (2 * x + y) / (x + 2 * y)) ^ (x + 2 * y) := by
  simp only [threeDimBoundT_def]
  congr 1
  · congr 1
    ring
  · ring

/-- Comparison of `S(x, y, y)` and `T(x, y, y)` on `(0, 1)^2`:
`T(x, y, y) ≤ S(x, y, y) ↔ 0 ≤ (x + y - 1)(2 y - 1)`. -/
theorem threeDimBoundS_xyy_ge_T_iff {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    threeDimBoundT x y y ≤ threeDimBoundS x y y ↔ 0 ≤ (x + y - 1) * (2 * y - 1) := by
  rw [threeDimBoundS_ge_threeDimBoundT_iff hx hy hy]
  have hfac :
      threeDimDiscriminant x y y * (2 * y - 1) =
        -2 * y * ((x + y - 1) * (2 * y - 1)) := by
    simp only [threeDimDiscriminant_def]
    ring
  rw [hfac]
  have hy2 : 0 < 2 * y := by linarith [hy.1]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Equality case of `threeDimBoundS_xyy_ge_T_iff` (Corollary 4.8, `BLWilliams.tex:875, 899`):
for `x, y ∈ (0, 1)`, `S(x, y, y) = T(x, y, y) ↔ y = 1/2 ∨ x + y = 1`. -/
theorem threeDimBoundS_xyy_eq_T_iff {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    threeDimBoundS x y y = threeDimBoundT x y y ↔ y = 1 / 2 ∨ x + y = 1 := by
  rw [threeDimBoundS_eq_threeDimBoundT_iff hx hy hy]
  have hdisc : threeDimDiscriminant x y y = 2 * y * (1 - x - y) := by
    simp only [threeDimDiscriminant_def]
    ring
  have hy2 : 2 * y ≠ 0 := by linarith [hy.1]
  rw [hdisc, mul_eq_zero, or_iff_right hy2]
  constructor
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by linarith)

/-- Explicit RHS equality characterization for Corollary 4.8 (eq. (30),
`BLWilliams.tex:865-875`): for `x, y ∈ (0, 1)`, the two piecewise bounds coincide iff
`y = 1/2 ∨ x + y = 1`. -/
theorem diagonal_xyy_rhs_eq_iff {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * y * (2 - y) / (x + 2 * y)) ^ (x + 2 * y) =
      Real.sin (Real.pi * y * (2 * x + y) / (x + 2 * y)) ^ (x + 2 * y) ↔
      y = 1 / 2 ∨ x + y = 1 := by
  rw [← threeDimBoundS_xyy_eq, ← threeDimBoundT_xyy_eq]
  exact threeDimBoundS_xyy_eq_T_iff hx hy

/-- Sharp two-variable specialization `z = y` (Corollary 4.8, eq. (30), `BLWilliams.tex:863-876`):
for `x, y ∈ (0, 1)`, `sin(π x) ^ y * sin(π y) ^ (x + y)` is bounded by `T(x, y, y)` when
`0 ≤ (x + y - 1)(2 y - 1)` and by `S(x, y, y)` when `(x + y - 1)(2 y - 1) ≤ 0`. -/
theorem prod_diagonal_xyy_le_sharp {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * x) ^ y * Real.sin (Real.pi * y) ^ (x + y) ≤
      if 0 ≤ (x + y - 1) * (2 * y - 1) then
        Real.sin (Real.pi * y * (2 * x + y) / (x + 2 * y)) ^ (x + 2 * y)
      else
        Real.sin (Real.pi * y * (2 - y) / (x + 2 * y)) ^ (x + 2 * y) := by
  have h3d := prod_threeDim_sin_le_min hx hy hy
  have hsin_pos : 0 < Real.sin (Real.pi * y) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy.1) (by nlinarith [Real.pi_pos, hy.2])
  have hlhs :
      Real.sin (Real.pi * x) ^ y * Real.sin (Real.pi * y) ^ y * Real.sin (Real.pi * y) ^ x =
        Real.sin (Real.pi * x) ^ y * Real.sin (Real.pi * y) ^ (x + y) := by
    rw [mul_assoc, ← Real.rpow_add hsin_pos, add_comm y x]
  rw [hlhs, threeDimBoundS_xyy_eq, threeDimBoundT_xyy_eq] at h3d
  split_ifs
  · exact le_trans h3d (min_le_right _ _)
  · exact le_trans h3d (min_le_left _ _)

/-- Source upper-bound inequality in Corollary 4.8 (eq. (30), `BLWilliams.tex:863-876`):
holds on `(0, 1)^2` since the product is bounded by `min{S, T}`. -/
theorem prod_diagonal_xyy_le_source {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * x) ^ y * Real.sin (Real.pi * y) ^ (x + y) ≤
      if 0 ≤ (x + y - 1) * (2 * y - 1) then
        Real.sin (Real.pi * y * (2 - y) / (x + 2 * y)) ^ (x + 2 * y)
      else
        Real.sin (Real.pi * y * (2 * x + y) / (x + 2 * y)) ^ (x + 2 * y) := by
  have h3d := prod_threeDim_sin_le_min hx hy hy
  have hsin_pos : 0 < Real.sin (Real.pi * y) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy.1) (by nlinarith [Real.pi_pos, hy.2])
  have hlhs :
      Real.sin (Real.pi * x) ^ y * Real.sin (Real.pi * y) ^ y * Real.sin (Real.pi * y) ^ x =
        Real.sin (Real.pi * x) ^ y * Real.sin (Real.pi * y) ^ (x + y) := by
    rw [mul_assoc, ← Real.rpow_add hsin_pos, add_comm y x]
  rw [hlhs, threeDimBoundS_xyy_eq, threeDimBoundT_xyy_eq] at h3d
  split_ifs
  · exact le_trans h3d (min_le_left _ _)
  · exact le_trans h3d (min_le_right _ _)

/-- Witness for the branch-selection swap in Corollary 4.8:
at `(x, y) = (3/4, 3/4)`, `(x + y - 1)(2 y - 1) > 0` and `T(x, y, y) < S(x, y, y)`. -/
theorem diagonal3D2_branch_counterexample :
    let x : ℝ := 3 / 4
    let y : ℝ := 3 / 4
    x ∈ Set.Ioo 0 1 ∧ y ∈ Set.Ioo 0 1 ∧
      0 < (x + y - 1) * (2 * y - 1) ∧ threeDimBoundT x y y < threeDimBoundS x y y := by
  intro x y
  have hx : x ∈ Set.Ioo 0 1 := ⟨by norm_num [x], by norm_num [x]⟩
  have hy : y ∈ Set.Ioo 0 1 := ⟨by norm_num [y], by norm_num [y]⟩
  have hpos : 0 < (x + y - 1) * (2 * y - 1) := by norm_num [x, y]
  have hle := (threeDimBoundS_xyy_ge_T_iff hx hy).mpr hpos.le
  have hne : threeDimBoundS x y y ≠ threeDimBoundT x y y := by
    rw [ne_eq, threeDimBoundS_eq_threeDimBoundT_iff hx hy hy]
    simp only [threeDimDiscriminant_def]
    norm_num [x, y]
  exact ⟨hx, hy, hpos, lt_of_le_of_ne hle hne.symm⟩

private lemma threeDimBoundS_xyx_eq (x y : ℝ) :
    threeDimBoundS x y x =
      Real.sin (Real.pi * (x * (1 + x) + y * (1 - 2 * x)) / (2 * x + y)) ^ (2 * x + y) := by
  simp only [threeDimBoundS_def]
  congr 1
  · congr 1
    ring
  · ring

private lemma threeDimBoundT_xyx_eq (x y : ℝ) :
    threeDimBoundT x y x =
      Real.sin (Real.pi * x * (x + 2 * y) / (2 * x + y)) ^ (2 * x + y) := by
  simp only [threeDimBoundT_def]
  congr 1
  · congr 1
    ring
  · ring

/-- Comparison of `S(x, y, x)` and `T(x, y, x)` on `(0, 1)^2`:
`T(x, y, x) ≤ S(x, y, x) ↔ 0 ≤ (4 x y - x - y)(2 x - 1)`. -/
theorem threeDimBoundS_xyx_ge_T_iff {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    threeDimBoundT x y x ≤ threeDimBoundS x y x ↔
      0 ≤ (4 * x * y - x - y) * (2 * x - 1) := by
  rw [threeDimBoundS_ge_threeDimBoundT_iff hx hy hx]
  have hfac :
      threeDimDiscriminant x y x * (2 * x - 1) =
        -((4 * x * y - x - y) * (2 * x - 1)) := by
    simp only [threeDimDiscriminant_def]
    ring
  rw [hfac, neg_nonpos]

/-- Equality case of `threeDimBoundS_xyx_ge_T_iff` (Corollary 4.9, `BLWilliams.tex:945, 968`):
for `x, y ∈ (0, 1)`, `S(x, y, x) = T(x, y, x) ↔ x = 1/2 ∨ 4 * x * y = x + y`. -/
theorem threeDimBoundS_xyx_eq_T_iff {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    threeDimBoundS x y x = threeDimBoundT x y x ↔ x = 1 / 2 ∨ 4 * x * y = x + y := by
  rw [threeDimBoundS_eq_threeDimBoundT_iff hx hy hx]
  have hdisc : threeDimDiscriminant x y x = -(4 * x * y - x - y) := by
    simp only [threeDimDiscriminant_def]
    ring
  rw [hdisc, neg_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by linarith)

/-- Explicit RHS equality characterization for Corollary 4.9 (eq. (31),
`BLWilliams.tex:935-945`): for `x, y ∈ (0, 1)`, the two piecewise bounds coincide iff
`x = 1/2 ∨ 4 * x * y = x + y`. -/
theorem diagonal_xyx_rhs_eq_iff {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * (x * (1 + x) + y * (1 - 2 * x)) / (2 * x + y)) ^ (2 * x + y) =
      Real.sin (Real.pi * x * (x + 2 * y) / (2 * x + y)) ^ (2 * x + y) ↔
      x = 1 / 2 ∨ 4 * x * y = x + y := by
  rw [← threeDimBoundS_xyx_eq, ← threeDimBoundT_xyx_eq]
  exact threeDimBoundS_xyx_eq_T_iff hx hy

/-- Sharp two-variable specialization `z = x` (Corollary 4.9, eq. (31), `BLWilliams.tex:933-946`):
for `x, y ∈ (0, 1)`, `sin(π x) ^ (x + y) * sin(π y) ^ x` is bounded by `T(x, y, x)` when
`0 ≤ (4 x y - x - y)(2 x - 1)` and by `S(x, y, x)` when `(4 x y - x - y)(2 x - 1) ≤ 0`. -/
theorem prod_diagonal_xyx_le_sharp {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * x) ^ (x + y) * Real.sin (Real.pi * y) ^ x ≤
      if 0 ≤ (4 * x * y - x - y) * (2 * x - 1) then
        Real.sin (Real.pi * x * (x + 2 * y) / (2 * x + y)) ^ (2 * x + y)
      else
        Real.sin (Real.pi * (x * (1 + x) + y * (1 - 2 * x)) / (2 * x + y)) ^ (2 * x + y) := by
  have h3d := prod_threeDim_sin_le_min hx hy hx
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  have hlhs :
      Real.sin (Real.pi * x) ^ y * Real.sin (Real.pi * y) ^ x * Real.sin (Real.pi * x) ^ x =
        Real.sin (Real.pi * x) ^ (x + y) * Real.sin (Real.pi * y) ^ x := by
    calc
      Real.sin (Real.pi * x) ^ y * Real.sin (Real.pi * y) ^ x * Real.sin (Real.pi * x) ^ x
          = (Real.sin (Real.pi * x) ^ x * Real.sin (Real.pi * x) ^ y) *
              Real.sin (Real.pi * y) ^ x := by ring
      _ = Real.sin (Real.pi * x) ^ (x + y) * Real.sin (Real.pi * y) ^ x := by
          rw [← Real.rpow_add hsin_pos]
  rw [hlhs, threeDimBoundS_xyx_eq, threeDimBoundT_xyx_eq] at h3d
  split_ifs
  · exact le_trans h3d (min_le_right _ _)
  · exact le_trans h3d (min_le_left _ _)

/-- Source upper-bound inequality in Corollary 4.9 (eq. (31), `BLWilliams.tex:933-946`):
holds on `(0, 1)^2` since the product is bounded by `min{S, T}`. -/
theorem prod_diagonal_xyx_le_source {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * x) ^ (x + y) * Real.sin (Real.pi * y) ^ x ≤
      if 0 ≤ (4 * x * y - x - y) * (2 * x - 1) then
        Real.sin (Real.pi * (x * (1 + x) + y * (1 - 2 * x)) / (2 * x + y)) ^ (2 * x + y)
      else
        Real.sin (Real.pi * x * (x + 2 * y) / (2 * x + y)) ^ (2 * x + y) := by
  have h3d := prod_threeDim_sin_le_min hx hy hx
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  have hlhs :
      Real.sin (Real.pi * x) ^ y * Real.sin (Real.pi * y) ^ x * Real.sin (Real.pi * x) ^ x =
        Real.sin (Real.pi * x) ^ (x + y) * Real.sin (Real.pi * y) ^ x := by
    calc
      Real.sin (Real.pi * x) ^ y * Real.sin (Real.pi * y) ^ x * Real.sin (Real.pi * x) ^ x
          = (Real.sin (Real.pi * x) ^ x * Real.sin (Real.pi * x) ^ y) *
              Real.sin (Real.pi * y) ^ x := by ring
      _ = Real.sin (Real.pi * x) ^ (x + y) * Real.sin (Real.pi * y) ^ x := by
          rw [← Real.rpow_add hsin_pos]
  rw [hlhs, threeDimBoundS_xyx_eq, threeDimBoundT_xyx_eq] at h3d
  split_ifs
  · exact le_trans h3d (min_le_left _ _)
  · exact le_trans h3d (min_le_right _ _)

/-- Witness for the branch-selection swap in Corollary 4.9:
at `(x, y) = (3/4, 3/4)`, `(4 x y - x - y)(2 x - 1) > 0` and `T(x, y, x) < S(x, y, x)`. -/
theorem diagonal3D3_branch_counterexample :
    let x : ℝ := 3 / 4
    let y : ℝ := 3 / 4
    x ∈ Set.Ioo 0 1 ∧ y ∈ Set.Ioo 0 1 ∧
      0 < (4 * x * y - x - y) * (2 * x - 1) ∧ threeDimBoundT x y x < threeDimBoundS x y x := by
  intro x y
  have hx : x ∈ Set.Ioo 0 1 := ⟨by norm_num [x], by norm_num [x]⟩
  have hy : y ∈ Set.Ioo 0 1 := ⟨by norm_num [y], by norm_num [y]⟩
  have hpos : 0 < (4 * x * y - x - y) * (2 * x - 1) := by norm_num [x, y]
  have hle := (threeDimBoundS_xyx_ge_T_iff hx hy).mpr hpos.le
  have hne : threeDimBoundS x y x ≠ threeDimBoundT x y x := by
    rw [ne_eq, threeDimBoundS_eq_threeDimBoundT_iff hx hy hx]
    simp only [threeDimDiscriminant_def]
    norm_num [x, y]
  exact ⟨hx, hy, hpos, lt_of_le_of_ne hle hne.symm⟩

/-! ### One-dimensional reduction from the three-variable diagonal -/

/-- Equal-variable three-dimensional bound `sin(π x) ≤ sin(π (1 + x) / 3)` on `(0, 1)`. -/
theorem sin_pi_le_sin_pi_div_three_mul_one_add {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * x) ≤ Real.sin (Real.pi / 3 * (1 + x)) := by
  have h3d := prod_threeDim_sin_le_min hx hx hx
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  have hlhs :
      Real.sin (Real.pi * x) ^ x * Real.sin (Real.pi * x) ^ x * Real.sin (Real.pi * x) ^ x =
        Real.sin (Real.pi * x) ^ (3 * x) := by
    rw [← Real.rpow_add hsin_pos, ← Real.rpow_add hsin_pos]
    congr 1
    ring
  have hS : threeDimBoundS x x x = Real.sin (Real.pi / 3 * (1 + x)) ^ (3 * x) := by
    simp only [threeDimBoundS_def]
    have harg :
        Real.pi / (x + x + x) * (x * (1 - x) + x * (1 - x) + x * x) =
          Real.pi - Real.pi / 3 * (1 + x) := by
      field_simp [hx.1.ne']
      ring
    rw [harg, Real.sin_pi_sub]
    congr 1
    ring
  rw [hlhs, hS] at h3d
  have hleS := le_trans h3d (min_le_left _ _)
  have hsin_rhs_nonneg : 0 ≤ Real.sin (Real.pi / 3 * (1 + x)) := by
    refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).le
    · nlinarith [Real.pi_pos, hx.1]
    · nlinarith [Real.pi_pos, hx.2]
  exact (Real.rpow_le_rpow_iff hsin_pos.le hsin_rhs_nonneg (by linarith [hx.1])).mp hleS

/-- Combined two-candidate bound on `(0, 1)`:
`sin(π x) ≤ min (sin(2 π x (1 - x))) (sin(π (1 + x) / 3))`. -/
theorem sin_pi_le_min_two_pi_one_sub_and_third_one_add {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * x) ≤
      min (Real.sin (2 * Real.pi * x * (1 - x))) (Real.sin (Real.pi / 3 * (1 + x))) :=
  le_min (sin_pi_le_sin_two_pi_mul_one_sub hx) (sin_pi_le_sin_pi_div_three_mul_one_add hx)

/-- Repaired one-variable piecewise bound in Corollary 4.10:
for `x ∈ (0, 1)`, `sin(π x) ≤ sin(π (1 + x) / 3)` on `[1/3, 2/3]` and
`sin(π x) ≤ sin(2 π x (1 - x))` on `(0, 1/3] ∪ [2/3, 1)`. -/
theorem sin_pi_le_piecewise_repaired {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi * x) ≤
      if 1 / 3 ≤ x ∧ x ≤ 2 / 3 then
        Real.sin (Real.pi / 3 * (1 + x))
      else
        Real.sin (2 * Real.pi * x * (1 - x)) := by
  split_ifs
  · exact sin_pi_le_sin_pi_div_three_mul_one_add hx
  · exact sin_pi_le_sin_two_pi_mul_one_sub hx

/-- Exact comparison between `sin(2 π x (1 - x))` and `sin(π (1 + x) / 3)` on `(0, 1)`
(as used in the proof of Corollary 4.10):
`sin(π (1 + x) / 3) ≤ sin(2 π x (1 - x)) ↔ 1/3 ≤ x ∧ x ≤ 2/3`. -/
theorem sin_third_one_add_le_sin_two_pi_one_sub_iff {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    Real.sin (Real.pi / 3 * (1 + x)) ≤ Real.sin (2 * Real.pi * x * (1 - x)) ↔
      1 / 3 ≤ x ∧ x ≤ 2 / 3 := by
  let sigma : ℝ := 6 * x * (1 - x)
  let tau : ℝ := 1 + x
  have hsigma : sigma ∈ Set.Ioo 0 3 := ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
  have htau : tau ∈ Set.Ioo 0 3 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have harg1 : Real.pi * sigma / 3 = 2 * Real.pi * x * (1 - x) := by
    simp only [sigma]
    ring
  have harg2 : Real.pi * tau / 3 = Real.pi / 3 * (1 + x) := by
    simp only [tau]
    ring
  rw [← harg1, ← harg2, sin_pi_div_ge_iff (by norm_num : (0 : ℝ) < 3) hsigma htau]
  have hfac :
      (sigma - tau) * (sigma + tau - 3) =
        9 * (2 * x - 1) ^ 2 * ((x - 1 / 3) * (x - 2 / 3)) := by
    simp only [sigma, tau]
    ring
  rw [hfac]
  by_cases hx2 : x = 1 / 2
  · subst hx2
    norm_num
  · have hsq : 0 < 9 * (2 * x - 1) ^ 2 := by
      have hne : 2 * x - 1 ≠ 0 := by intro h; exact hx2 (by linarith)
      positivity
    have hprod :
        9 * (2 * x - 1) ^ 2 * ((x - 1 / 3) * (x - 2 / 3)) ≤ 0 ↔
          (x - 1 / 3) * (x - 2 / 3) ≤ 0 :=
      ⟨fun h ↦ nonpos_of_mul_nonpos_right h hsq, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hsq.le h⟩
    rw [hprod]
    constructor
    · intro h
      refine ⟨?_, ?_⟩ <;> nlinarith
    · intro ⟨h1, h2⟩
      nlinarith

/-- Counterexample to the stated second branch of Corollary 4.10:
at `x = 3/4 ∈ [1/3, 1)`, `sin(π (1 + 2 x) / 3) = 1/2 < √2 / 2 = sin(π x)`. -/
theorem cor_3Dto1D_source_counterexample :
    let x : ℝ := 3 / 4
    x ∈ Set.Ico (1 / 3) 1 ∧ Real.sin (Real.pi / 3 * (1 + 2 * x)) < Real.sin (Real.pi * x) := by
  intro x
  refine ⟨⟨by norm_num [x], by norm_num [x]⟩, ?_⟩
  have harg1 : Real.pi / 3 * (1 + 2 * x) = Real.pi - Real.pi / 6 := by
    norm_num [x]
    ring
  have harg2 : Real.pi * x = Real.pi - Real.pi / 4 := by
    norm_num [x]
    ring
  rw [harg1, harg2, Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_pi_div_six, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

end Papers.arxiv_2604_13106
