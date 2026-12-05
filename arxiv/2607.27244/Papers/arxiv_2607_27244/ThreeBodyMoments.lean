module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Naplekov, Yury Bezruk, Vladimir
   Yanovsky, "Coordinate and Momentum Distributions of a Small Composite System",
   arXiv:2607.27244 (v1), https://arxiv.org/abs/2607.27244v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27244.CoordinateThreeBody
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Three-Body Coordinate Normalization, Mean-Square Displacement, and Regimes

This module proves the probability normalization (`Eq. eq4`), the exact three-body mean-square
shell displacement (`Eq. eq5`), and the benchmark regime inequalities from Section 4 of
Naplekov, Bezruk, and Yanovsky (`arXiv:2607.27244v1`).

## Main declarations

- `Papers.arxiv_2607_27244.integral_threeBodyDensity`: exact normalization
  $\int \rho^{\{N=3\}}(X)\,dX = 1$ (`Eq. eq4`).
- `Papers.arxiv_2607_27244.meanSquareShellCoord_threeBody`: exact variance
  $\langle X^2_{N=3} \rangle = \frac{m_1^2 + m_2^2 + m_3^2}{(M + m_1 + m_2 + m_3)^2}\frac{R^2}{3}$
  (`Eq. eq5`) across both mass regimes $m_3 < m_1 + m_2$ and $m_1 + m_2 \le m_3$.
- `Papers.arxiv_2607_27244.benchmarkThreeBodyLight_mass_order`,
  `Papers.arxiv_2607_27244.benchmarkThreeBodyHeavy_mass_order`,
  `Papers.arxiv_2607_27244.benchmarkThreeBody_regimes`: mass ordering and regime separation
  for the paper's benchmark systems (`NBYar.tex:125,131`).

## Source correspondence

- `NBYar.tex:125,131` (Fig. `ODO-fig2`): `benchmarkThreeBodyLight_mass_order`,
  `benchmarkThreeBodyHeavy_mass_order`, and `benchmarkThreeBody_regimes`.
- `NBYar.tex:162-166` (Eq. `eq4`): `integral_threeBodyDensity`.
- `NBYar.tex:196-200` (Eq. `eq5`): `meanSquareShellCoord_threeBody`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27244

open MeasureTheory Real Set

section MomentHelpers

private lemma eq_of_mem_frontier_lt {a X : ℝ} (hX : X ∈ frontier {x : ℝ | x < a}) : X = a := by
  have hset : {x : ℝ | x < a} = Set.Iio a := rfl
  rw [hset, frontier_Iio, mem_singleton_iff] at hX
  exact hX

private lemma eq_of_mem_frontier_le {a X : ℝ} (hX : X ∈ frontier {x : ℝ | x ≤ a}) : X = a := by
  have hset : {x : ℝ | x ≤ a} = Set.Iic a := rfl
  rw [hset, frontier_Iic, mem_singleton_iff] at hX
  exact hX

private lemma ite_true_of_mem {P : Prop} [Decidable P] {a b : ℝ} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hp ↦ (hp h).elim

private lemma ite_false_of_mem {P : Prop} [Decidable P] {a b : ℝ} (h : ¬ P) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private lemma threeBody_knots_ordered {M R m₁ m₂ m₃ : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃) :
    let S := M + m₁ + m₂ + m₃
    let x₀ := (-m₁ - m₂ - m₃) / S * R
    let x₁ := (m₁ - m₂ - m₃) / S * R
    let x₂ := (-m₁ + m₂ - m₃) / S * R
    let x₃ := if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / S * R else (m₁ + m₂ - m₃) / S * R
    let x₄ := if m₃ < m₁ + m₂ then (m₁ + m₂ - m₃) / S * R else (-m₁ - m₂ + m₃) / S * R
    let x₅ := (m₁ - m₂ + m₃) / S * R
    let x₆ := (-m₁ + m₂ + m₃) / S * R
    let x₇ := (m₁ + m₂ + m₃) / S * R
    x₀ ≤ x₁ ∧ x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ x₃ ≤ 0 ∧ 0 ≤ x₄ ∧ x₄ ≤ x₅ ∧ x₅ ≤ x₆ ∧ x₆ ≤ x₇ := by
  have hS : 0 < M + m₁ + m₂ + m₃ := by linarith
  have h01 : (-m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R ≤
      (m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]; nlinarith
  have h12 : (m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R ≤
      (-m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]; nlinarith
  have h56 : (m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R ≤
      (-m₁ + m₂ + m₃) / (M + m₁ + m₂ + m₃) * R := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]; nlinarith
  have h67 : (-m₁ + m₂ + m₃) / (M + m₁ + m₂ + m₃) * R ≤
      (m₁ + m₂ + m₃) / (M + m₁ + m₂ + m₃) * R := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]; nlinarith
  dsimp only
  split_ifs with hlt
  · refine ⟨h01, h12, ?_, ?_, ?_, ?_, h56, h67⟩
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]
      nlinarith
    · exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hS.le) hR.le
    · exact mul_nonneg (div_nonneg (by linarith) hS.le) hR.le
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]
      nlinarith
  · refine ⟨h01, h12, ?_, ?_, ?_, ?_, h56, h67⟩
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]
      nlinarith
    · exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hS.le) hR.le
    · exact mul_nonneg (div_nonneg (by linarith) hS.le) hR.le
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]
      nlinarith

private lemma threeBodyUnnormPiecewise_continuous {M R m₁ m₂ m₃ : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃) :
    Continuous (threeBodyUnnormPiecewise M R m₁ m₂ m₃) := by
  have hk := threeBody_knots_ordered hM hR hm₁ hm₁₂ hm₂₃
  dsimp only at hk
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  have hS : M + m₁ + m₂ + m₃ ≠ 0 := by linarith
  have hfun : threeBodyUnnormPiecewise M R m₁ m₂ m₃ = fun X ↦
      let S := M + m₁ + m₂ + m₃
      let x₀ := (-m₁ - m₂ - m₃) / S * R
      let x₁ := (m₁ - m₂ - m₃) / S * R
      let x₂ := (-m₁ + m₂ - m₃) / S * R
      let x₃ := if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / S * R else (m₁ + m₂ - m₃) / S * R
      let x₄ := if m₃ < m₁ + m₂ then (m₁ + m₂ - m₃) / S * R else (-m₁ - m₂ + m₃) / S * R
      let x₅ := (m₁ - m₂ + m₃) / S * R
      let x₆ := (-m₁ + m₂ + m₃) / S * R
      let x₇ := (m₁ + m₂ + m₃) / S * R
      if X < x₀ then 0
      else if X ≤ x₁ then (M * X + (m₁ + m₂ + m₃) * (X + R)) ^ 2 / (2 * m₁ * m₂)
      else if X ≤ x₂ then 2 * R * ((M + m₁) * X + (m₂ + m₃) * (X + R)) / m₂
      else if X ≤ x₃ then 4 * R ^ 2 - ((m₁ + m₂ - m₃) * R - S * X) ^ 2 / (2 * m₁ * m₂)
      else if X ≤ x₄ then
        if m₃ < m₁ + m₂ then
          4 * R ^ 2 - ((m₁ + m₂ - m₃) ^ 2 * R ^ 2 + S ^ 2 * X ^ 2) / (m₁ * m₂)
        else 4 * R ^ 2
      else if X ≤ x₅ then 4 * R ^ 2 - ((m₁ + m₂ - m₃) * R + S * X) ^ 2 / (2 * m₁ * m₂)
      else if X ≤ x₆ then -2 * R * ((M + m₁) * X + (m₂ + m₃) * (X - R)) / m₂
      else if X ≤ x₇ then (M * X + (m₁ + m₂ + m₃) * (X - R)) ^ 2 / (2 * m₁ * m₂)
      else 0 := by
    ext X
    exact threeBodyUnnormPiecewise_def M R m₁ m₂ m₃ X
  rw [hfun]
  dsimp only
  refine Continuous.if ?_ continuous_const (Continuous.if ?_ (by fun_prop)
    (Continuous.if ?_ (by fun_prop) (Continuous.if ?_ (by fun_prop)
      (Continuous.if ?_ (by split_ifs <;> fun_prop) (Continuous.if ?_ (by fun_prop)
        (Continuous.if ?_ (by fun_prop) (Continuous.if ?_ (by fun_prop) continuous_const)))))))
  · intro X hX
    obtain rfl := eq_of_mem_frontier_lt hX
    rw [ite_true_of_mem hk.1]
    field_simp [hS, hm₁.ne', hm₂.ne']
    ring
  · intro X hX
    obtain rfl := eq_of_mem_frontier_le hX
    rw [ite_true_of_mem hk.2.1]
    field_simp [hS, hm₁.ne', hm₂.ne']
    ring
  · intro X hX
    obtain rfl := eq_of_mem_frontier_le hX
    rw [ite_true_of_mem hk.2.2.1]
    field_simp [hS, hm₁.ne', hm₂.ne']
    ring
  · intro X hX
    obtain rfl := eq_of_mem_frontier_le hX
    rw [ite_true_of_mem (hk.2.2.2.1.trans hk.2.2.2.2.1)]
    split_ifs <;>
    · field_simp [hS, hm₁.ne', hm₂.ne']
      ring
  · intro X hX
    obtain rfl := eq_of_mem_frontier_le hX
    rw [ite_true_of_mem hk.2.2.2.2.2.1]
    split_ifs <;>
    · field_simp [hS, hm₁.ne', hm₂.ne']
      ring
  · intro X hX
    obtain rfl := eq_of_mem_frontier_le hX
    rw [ite_true_of_mem hk.2.2.2.2.2.2.1]
    field_simp [hS, hm₁.ne', hm₂.ne']
    ring
  · intro X hX
    obtain rfl := eq_of_mem_frontier_le hX
    rw [ite_true_of_mem hk.2.2.2.2.2.2.2]
    field_simp [hS, hm₁.ne', hm₂.ne']
    ring
  · intro X hX
    obtain rfl := eq_of_mem_frontier_le hX
    field_simp [hS, hm₁.ne', hm₂.ne']
    ring

private lemma integral_quadratic (a b c₀ c₁ c₂ : ℝ) :
    ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2) =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 := by
  have hint0 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume a b :=
    continuous_const.intervalIntegrable a b
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ c₁ * x) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ c₂ * x ^ 2) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_add (hint0.add hint1) hint2,
    intervalIntegral.integral_add hint0 hint1, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, smul_eq_mul]
  simp only [Nat.reduceAdd, Nat.cast_ofNat]
  ring

private lemma integral_sq_mul_quadratic (a b c₀ c₁ c₂ : ℝ) :
    ∫ x in a..b, x ^ 2 * (c₀ + c₁ * x + c₂ * x ^ 2) =
      c₀ * (b ^ 3 - a ^ 3) / 3 + c₁ * (b ^ 4 - a ^ 4) / 4 + c₂ * (b ^ 5 - a ^ 5) / 5 := by
  have hfun : (fun x : ℝ ↦ x ^ 2 * (c₀ + c₁ * x + c₂ * x ^ 2)) =
      fun x : ℝ ↦ (c₀ * x ^ 2 + c₁ * x ^ 3) + c₂ * x ^ 4 := by
    ext x
    ring
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ c₀ * x ^ 2) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ c₁ * x ^ 3) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have hint3 : IntervalIntegrable (fun x : ℝ ↦ c₂ * x ^ 4) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [hfun, intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  simp only [Nat.reduceAdd, Nat.cast_ofNat]
  ring

private lemma integral_split_four {f : ℝ → ℝ} (hf : Continuous f) (x₀ x₁ x₂ x₃ : ℝ) :
    ∫ X in x₀..0, f X =
      (∫ X in x₀..x₁, f X) + (∫ X in x₁..x₂, f X) +
        (∫ X in x₂..x₃, f X) + (∫ X in x₃..0, f X) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable x₀ x₃) (hf.intervalIntegrable x₃ 0),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable x₀ x₂) (hf.intervalIntegrable x₂ x₃),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable x₀ x₁) (hf.intervalIntegrable x₁ x₂)]

private lemma integral_threeBodyUnnormPiecewise_half {M R m₁ m₂ m₃ : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃) :
    ∫ X in ((-m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R)..0,
        threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
      4 * m₃ * R ^ 3 / (M + m₁ + m₂ + m₃) := by
  have hk := threeBody_knots_ordered hM hR hm₁ hm₁₂ hm₂₃
  dsimp only at hk
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  have hm₃ : 0 < m₃ := hm₂.trans_le hm₂₃
  have hS : M + m₁ + m₂ + m₃ ≠ 0 := by linarith
  have hcont := threeBodyUnnormPiecewise_continuous hM hR hm₁ hm₁₂ hm₂₃
  let x₀ := (-m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R
  let x₁ := (m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R
  let x₂ := (-m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R
  let x₃ := if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
    else (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R
  change ∫ X in x₀..0, threeBodyUnnormPiecewise M R m₁ m₂ m₃ X = _
  rw [integral_split_four hcont x₀ x₁ x₂ x₃]
  have hI1 : ∫ X in x₀..x₁, threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
      ((m₁ + m₂ + m₃) ^ 2 * R ^ 2 / (2 * m₁ * m₂)) * (x₁ - x₀) +
        ((M + m₁ + m₂ + m₃) * (m₁ + m₂ + m₃) * R / (m₁ * m₂)) * (x₁ ^ 2 - x₀ ^ 2) / 2 +
        ((M + m₁ + m₂ + m₃) ^ 2 / (2 * m₁ * m₂)) * (x₁ ^ 3 - x₀ ^ 3) / 3 := by
    rw [← integral_quadratic]
    refine intervalIntegral.integral_congr fun X hX ↦ ?_
    rw [Set.uIcc_of_le hk.1] at hX
    rw [threeBodyUnnormPiecewise_eq_seg1 hX.1 hX.2]
    field_simp [hm₁.ne', hm₂.ne']
    ring
  have hI2 : ∫ X in x₁..x₂, threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
      (2 * R * (m₂ + m₃) * R / m₂) * (x₂ - x₁) +
        (2 * R * (M + m₁ + m₂ + m₃) / m₂) * (x₂ ^ 2 - x₁ ^ 2) / 2 +
        0 * (x₂ ^ 3 - x₁ ^ 3) / 3 := by
    rw [← integral_quadratic]
    refine intervalIntegral.integral_congr fun X hX ↦ ?_
    rw [Set.uIcc_of_le hk.2.1] at hX
    rw [threeBodyUnnormPiecewise_eq_seg2 hM hR hm₁ hm₁₂ hm₂₃ hX.1 hX.2]
    field_simp [hm₂.ne']
    ring
  have hI3 : ∫ X in x₂..x₃, threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
      (4 * R ^ 2 - (m₁ + m₂ - m₃) ^ 2 * R ^ 2 / (2 * m₁ * m₂)) * (x₃ - x₂) +
        ((m₁ + m₂ - m₃) * R * (M + m₁ + m₂ + m₃) / (m₁ * m₂)) * (x₃ ^ 2 - x₂ ^ 2) / 2 +
        (-((M + m₁ + m₂ + m₃) ^ 2 / (2 * m₁ * m₂))) * (x₃ ^ 3 - x₂ ^ 3) / 3 := by
    rw [← integral_quadratic]
    refine intervalIntegral.integral_congr fun X hX ↦ ?_
    rw [Set.uIcc_of_le hk.2.2.1] at hX
    rw [threeBodyUnnormPiecewise_eq_seg3 hM hR hm₁ hm₁₂ hm₂₃ hX.1 hX.2]
    field_simp [hm₁.ne', hm₂.ne']
    ring
  rw [hI1, hI2, hI3]
  by_cases hlt : m₃ < m₁ + m₂
  · have hI4 : ∫ X in x₃..0, threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
        (4 * R ^ 2 - (m₁ + m₂ - m₃) ^ 2 * R ^ 2 / (m₁ * m₂)) * (0 - x₃) +
          0 * (0 ^ 2 - x₃ ^ 2) / 2 +
          (-((M + m₁ + m₂ + m₃) ^ 2 / (m₁ * m₂))) * (0 ^ 3 - x₃ ^ 3) / 3 := by
      rw [← integral_quadratic]
      refine intervalIntegral.integral_congr fun X hX ↦ ?_
      rw [Set.uIcc_of_le hk.2.2.2.1] at hX
      rw [threeBodyUnnormPiecewise_eq_seg4 hM hR hm₁ hm₁₂ hm₂₃ hX.1 (hX.2.trans hk.2.2.2.2.1),
        ite_true_of_mem hlt]
      field_simp [hm₁.ne', hm₂.ne']
      ring
    rw [hI4]
    dsimp only [x₀, x₁, x₂, x₃]
    rw [ite_true_of_mem hlt]
    field_simp [hS, hm₁.ne', hm₂.ne', hm₃.ne', hR.ne']
    ring
  · have hI4 : ∫ X in x₃..0, threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
        (4 * R ^ 2) * (0 - x₃) + 0 * (0 ^ 2 - x₃ ^ 2) / 2 + 0 * (0 ^ 3 - x₃ ^ 3) / 3 := by
      rw [← integral_quadratic]
      refine intervalIntegral.integral_congr fun X hX ↦ ?_
      rw [Set.uIcc_of_le hk.2.2.2.1] at hX
      rw [threeBodyUnnormPiecewise_eq_seg4 hM hR hm₁ hm₁₂ hm₂₃ hX.1 (hX.2.trans hk.2.2.2.2.1),
        ite_false_of_mem hlt]
      ring
    rw [hI4]
    dsimp only [x₀, x₁, x₂, x₃]
    rw [ite_false_of_mem hlt]
    field_simp [hS, hm₁.ne', hm₂.ne', hm₃.ne', hR.ne']
    ring

private lemma integral_sq_threeBodyUnnormPiecewise_half {M R m₁ m₂ m₃ : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃) :
    ∫ X in ((-m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R)..0,
        X ^ 2 * threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
      (4 * m₃ * R ^ 3 / (M + m₁ + m₂ + m₃)) *
        ((m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2) / (M + m₁ + m₂ + m₃) ^ 2 * (R ^ 2 / 3)) := by
  have hk := threeBody_knots_ordered hM hR hm₁ hm₁₂ hm₂₃
  dsimp only at hk
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  have hm₃ : 0 < m₃ := hm₂.trans_le hm₂₃
  have hS : M + m₁ + m₂ + m₃ ≠ 0 := by linarith
  have hcont : Continuous (fun X : ℝ ↦ X ^ 2 * threeBodyUnnormPiecewise M R m₁ m₂ m₃ X) :=
    (continuous_pow 2).mul (threeBodyUnnormPiecewise_continuous hM hR hm₁ hm₁₂ hm₂₃)
  let x₀ := (-m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R
  let x₁ := (m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R
  let x₂ := (-m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R
  let x₃ := if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
    else (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R
  change ∫ X in x₀..0, X ^ 2 * threeBodyUnnormPiecewise M R m₁ m₂ m₃ X = _
  rw [integral_split_four hcont x₀ x₁ x₂ x₃]
  have hI1 : ∫ X in x₀..x₁, X ^ 2 * threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
      ((m₁ + m₂ + m₃) ^ 2 * R ^ 2 / (2 * m₁ * m₂)) * (x₁ ^ 3 - x₀ ^ 3) / 3 +
        ((M + m₁ + m₂ + m₃) * (m₁ + m₂ + m₃) * R / (m₁ * m₂)) * (x₁ ^ 4 - x₀ ^ 4) / 4 +
        ((M + m₁ + m₂ + m₃) ^ 2 / (2 * m₁ * m₂)) * (x₁ ^ 5 - x₀ ^ 5) / 5 := by
    rw [← integral_sq_mul_quadratic]
    refine intervalIntegral.integral_congr fun X hX ↦ ?_
    rw [Set.uIcc_of_le hk.1] at hX
    rw [threeBodyUnnormPiecewise_eq_seg1 hX.1 hX.2]
    field_simp [hm₁.ne', hm₂.ne']
    ring
  have hI2 : ∫ X in x₁..x₂, X ^ 2 * threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
      (2 * R * (m₂ + m₃) * R / m₂) * (x₂ ^ 3 - x₁ ^ 3) / 3 +
        (2 * R * (M + m₁ + m₂ + m₃) / m₂) * (x₂ ^ 4 - x₁ ^ 4) / 4 +
        0 * (x₂ ^ 5 - x₁ ^ 5) / 5 := by
    rw [← integral_sq_mul_quadratic]
    refine intervalIntegral.integral_congr fun X hX ↦ ?_
    rw [Set.uIcc_of_le hk.2.1] at hX
    rw [threeBodyUnnormPiecewise_eq_seg2 hM hR hm₁ hm₁₂ hm₂₃ hX.1 hX.2]
    field_simp [hm₂.ne']
    ring
  have hI3 : ∫ X in x₂..x₃, X ^ 2 * threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
      (4 * R ^ 2 - (m₁ + m₂ - m₃) ^ 2 * R ^ 2 / (2 * m₁ * m₂)) * (x₃ ^ 3 - x₂ ^ 3) / 3 +
        ((m₁ + m₂ - m₃) * R * (M + m₁ + m₂ + m₃) / (m₁ * m₂)) * (x₃ ^ 4 - x₂ ^ 4) / 4 +
        (-((M + m₁ + m₂ + m₃) ^ 2 / (2 * m₁ * m₂))) * (x₃ ^ 5 - x₂ ^ 5) / 5 := by
    rw [← integral_sq_mul_quadratic]
    refine intervalIntegral.integral_congr fun X hX ↦ ?_
    rw [Set.uIcc_of_le hk.2.2.1] at hX
    rw [threeBodyUnnormPiecewise_eq_seg3 hM hR hm₁ hm₁₂ hm₂₃ hX.1 hX.2]
    field_simp [hm₁.ne', hm₂.ne']
    ring
  rw [hI1, hI2, hI3]
  by_cases hlt : m₃ < m₁ + m₂
  · have hI4 : ∫ X in x₃..0, X ^ 2 * threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
        (4 * R ^ 2 - (m₁ + m₂ - m₃) ^ 2 * R ^ 2 / (m₁ * m₂)) * (0 ^ 3 - x₃ ^ 3) / 3 +
          0 * (0 ^ 4 - x₃ ^ 4) / 4 +
          (-((M + m₁ + m₂ + m₃) ^ 2 / (m₁ * m₂))) * (0 ^ 5 - x₃ ^ 5) / 5 := by
      rw [← integral_sq_mul_quadratic]
      refine intervalIntegral.integral_congr fun X hX ↦ ?_
      rw [Set.uIcc_of_le hk.2.2.2.1] at hX
      rw [threeBodyUnnormPiecewise_eq_seg4 hM hR hm₁ hm₁₂ hm₂₃ hX.1 (hX.2.trans hk.2.2.2.2.1),
        ite_true_of_mem hlt]
      field_simp [hm₁.ne', hm₂.ne']
      ring
    rw [hI4]
    dsimp only [x₀, x₁, x₂, x₃]
    rw [ite_true_of_mem hlt]
    field_simp [hS, hm₁.ne', hm₂.ne', hm₃.ne', hR.ne']
    ring
  · have hI4 : ∫ X in x₃..0, X ^ 2 * threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
        (4 * R ^ 2) * (0 ^ 3 - x₃ ^ 3) / 3 +
          0 * (0 ^ 4 - x₃ ^ 4) / 4 + 0 * (0 ^ 5 - x₃ ^ 5) / 5 := by
      rw [← integral_sq_mul_quadratic]
      refine intervalIntegral.integral_congr fun X hX ↦ ?_
      rw [Set.uIcc_of_le hk.2.2.2.1] at hX
      rw [threeBodyUnnormPiecewise_eq_seg4 hM hR hm₁ hm₁₂ hm₂₃ hX.1 (hX.2.trans hk.2.2.2.2.1),
        ite_false_of_mem hlt]
      ring
    rw [hI4]
    dsimp only [x₀, x₁, x₂, x₃]
    rw [ite_false_of_mem hlt]
    field_simp [hS, hm₁.ne', hm₂.ne', hm₃.ne', hR.ne']
    ring

private lemma integral_even_compact_eq_two_mul_half {f : ℝ → ℝ} {a : ℝ}
    (ha : a ≤ 0) (hcont : Continuous f) (heven : ∀ X, f (-X) = f X)
    (hsupp : ∀ X, X < a → f X = 0) :
    ∫ X : ℝ, f X = 2 * ∫ X in a..0, f X := by
  have hcompl : ∀ X, X ∉ Set.Icc a (-a) → f X = 0 := by
    intro X hX
    rw [Set.mem_Icc, not_and_or] at hX
    rcases hX with hlt | hgt
    · exact hsupp X (not_le.mp hlt)
    · rw [← heven X]
      exact hsupp (-X) (by linarith)
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a 0) (hcont.intervalIntegrable 0 (-a))]
  have hcomp := intervalIntegral.integral_comp_neg f (a := a) (b := 0)
  simp only [neg_zero] at hcomp
  have heq : (∫ X in 0..(-a), f X) = ∫ X in a..0, f X := by
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun X _ ↦ heven X
  rw [heq]
  ring

end MomentHelpers

/-- Normalization of the three-body shell coordinate distribution (`NBYar.tex:165`, Eq. `eq4`):
`∫ X : ℝ, threeBodyDensity M R m₁ m₂ m₃ X = 1`. -/
theorem integral_threeBodyDensity {M R m₁ m₂ m₃ : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃) :
    ∫ X : ℝ, threeBodyDensity M R m₁ m₂ m₃ X = 1 := by
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  have hm₃ : 0 < m₃ := hm₂.trans_le hm₂₃
  have hS : 0 < M + m₁ + m₂ + m₃ := by linarith
  have ha : (-m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hS.le) hR.le
  simp_rw [threeBodyDensity_def]
  rw [integral_const_mul,
    integral_even_compact_eq_two_mul_half ha
      (threeBodyUnnormPiecewise_continuous hM hR hm₁ hm₁₂ hm₂₃)
      (threeBodyUnnormPiecewise_neg hM hR hm₁ hm₁₂ hm₂₃)
      (fun _ hlt ↦ threeBodyUnnormPiecewise_eq_zero_of_lt hlt),
    integral_threeBodyUnnormPiecewise_half hM hR hm₁ hm₁₂ hm₂₃, threeBodyNormConst_def]
  field_simp [hS.ne', hm₃.ne', hR.ne']
  ring

/-- Mean-square shell displacement `<X²_{N=3}>` for three internal particles (`NBYar.tex:199`,
Eq. `eq5`), holding identically across both mass regimes `m₃ < m₁ + m₂` and `m₁ + m₂ ≤ m₃`. -/
theorem meanSquareShellCoord_threeBody {M R m₁ m₂ m₃ : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃) :
    ∫ X : ℝ, X ^ 2 * threeBodyDensity M R m₁ m₂ m₃ X =
      (m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2) / (M + m₁ + m₂ + m₃) ^ 2 * (R ^ 2 / 3) := by
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  have hm₃ : 0 < m₃ := hm₂.trans_le hm₂₃
  have hS : 0 < M + m₁ + m₂ + m₃ := by linarith
  have ha : (-m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hS.le) hR.le
  have hfun : (fun X : ℝ ↦ X ^ 2 * threeBodyDensity M R m₁ m₂ m₃ X) =
      fun X : ℝ ↦ threeBodyNormConst M R m₁ m₂ m₃ *
        (X ^ 2 * threeBodyUnnormPiecewise M R m₁ m₂ m₃ X) := by
    ext X
    rw [threeBodyDensity_def]
    ring
  have hcont_sq : Continuous (fun X : ℝ ↦ X ^ 2 * threeBodyUnnormPiecewise M R m₁ m₂ m₃ X) :=
    (continuous_pow 2).mul (threeBodyUnnormPiecewise_continuous hM hR hm₁ hm₁₂ hm₂₃)
  rw [hfun, integral_const_mul,
    integral_even_compact_eq_two_mul_half ha hcont_sq
      (fun X ↦ by rw [threeBodyUnnormPiecewise_neg hM hR hm₁ hm₁₂ hm₂₃]; ring)
      (fun X hlt ↦ by rw [threeBodyUnnormPiecewise_eq_zero_of_lt hlt, mul_zero]),
    integral_sq_threeBodyUnnormPiecewise_half hM hR hm₁ hm₁₂ hm₂₃, threeBodyNormConst_def]
  field_simp [hS.ne', hm₃.ne', hR.ne']
  ring

/-! ### Benchmark Three-Body Mass Regimes (`NBYar.tex:125`, Fig. `ODO-fig2`) -/

/-- Mass ordering `m₁ ≤ m₂ ≤ m₃` for `benchmarkThreeBodyLight` (`1 ≤ √2 ≤ √3`). -/
theorem benchmarkThreeBodyLight_mass_order :
    benchmarkThreeBodyLight.m (0 : Fin 3) ≤ benchmarkThreeBodyLight.m (1 : Fin 3) ∧
      benchmarkThreeBodyLight.m (1 : Fin 3) ≤ benchmarkThreeBodyLight.m (2 : Fin 3) := by
  simp only [benchmarkThreeBodyLight_m_zero, benchmarkThreeBodyLight_m_one,
    benchmarkThreeBodyLight_m_two]
  refine ⟨?_, Real.sqrt_le_sqrt (by norm_num)⟩
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- Mass ordering `m₁ ≤ m₂ ≤ m₃` for `benchmarkThreeBodyHeavy` (`1 ≤ √2 ≤ 3√3`). -/
theorem benchmarkThreeBodyHeavy_mass_order :
    benchmarkThreeBodyHeavy.m (0 : Fin 3) ≤ benchmarkThreeBodyHeavy.m (1 : Fin 3) ∧
      benchmarkThreeBodyHeavy.m (1 : Fin 3) ≤ benchmarkThreeBodyHeavy.m (2 : Fin 3) := by
  simp only [benchmarkThreeBodyHeavy_m_zero, benchmarkThreeBodyHeavy_m_one,
    benchmarkThreeBodyHeavy_m_two]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  · have h23 : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
    have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    linarith

/-- Verification that `benchmarkThreeBodyLight` (`m = (1, √2, √3)`) satisfies the non-plateau
regime `m₃ < m₁ + m₂` while `benchmarkThreeBodyHeavy` (`m = (1, √2, 3√3)`) satisfies the
plateau regime `m₁ + m₂ < m₃` (`NBYar.tex:125,131`). -/
theorem benchmarkThreeBody_regimes :
    benchmarkThreeBodyLight.m (2 : Fin 3) <
        benchmarkThreeBodyLight.m (0 : Fin 3) + benchmarkThreeBodyLight.m (1 : Fin 3) ∧
      benchmarkThreeBodyHeavy.m (0 : Fin 3) + benchmarkThreeBodyHeavy.m (1 : Fin 3) <
        benchmarkThreeBodyHeavy.m (2 : Fin 3) := by
  simp only [benchmarkThreeBodyLight_m_zero, benchmarkThreeBodyLight_m_one,
    benchmarkThreeBodyLight_m_two, benchmarkThreeBodyHeavy_m_zero,
    benchmarkThreeBodyHeavy_m_one, benchmarkThreeBodyHeavy_m_two]
  constructor
  · have hpos : 0 < 1 + Real.sqrt 2 := by positivity
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
  · have h2 : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have h3 : 1 < Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    linarith

end Papers.arxiv_2607_27244
