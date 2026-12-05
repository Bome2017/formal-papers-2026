module

/- Source paper attribution (adapted work):
   Adapted from: Yunjiang Jiang, "A 0.41275 lower bound for the
   three-dimensional Blaschke--Lebesgue problem", arXiv:2610.13964v1,
   https://arxiv.org/abs/2610.13964v1. Copyright (c) 2026 Yunjiang Jiang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Face Geometry Algebra and Barycentric Moments (`arXiv:2610.13964`)

Formalization of the face geometry algebra, Schur's degree-three inequality, area bounds, uniform
barycentric expectation on the standard 2-simplex, permutation symmetry, anisotropy variance, and
exact polynomial moments for Sections 4.2 and 4.3 of Yunjiang Jiang, *A $0.41275$ lower bound for
the three-dimensional Blaschke--Lebesgue problem*
(`Blaschke_Lebesgue_ANALYTIC_FINAL.tex`, lines 287--383).

## Main declarations

- **Face geometry algebra & Schur inequality**:
  `Papers.«arxiv-2610.13964».faceHeron`, `Papers.«arxiv-2610.13964».faceArea`,
  `Papers.«arxiv-2610.13964».A₀`,
  `Papers.«arxiv-2610.13964».A₀_def`, `Papers.«arxiv-2610.13964».schur_deg3`,
  `Papers.«arxiv-2610.13964».q_ge_s_div_three`,
  `Papers.«arxiv-2610.13964».faceHeron_eq_three_s_sq_sub`,
  `Papers.«arxiv-2610.13964».sum_sq_dev_le`, `Papers.«arxiv-2610.13964».sqrt_faceHeron_gt`,
  `Papers.«arxiv-2610.13964».area_bounds_of_sq_eq`, `Papers.«arxiv-2610.13964».faceArea_bounds`.
- **Uniform barycentric expectation on the standard 2-simplex**:
  `Papers.«arxiv-2610.13964».stdSimplex2`, `Papers.«arxiv-2610.13964».baryExpect`,
  `Papers.«arxiv-2610.13964».integral_pow_mul_one_sub_pow`,
  `Papers.«arxiv-2610.13964».integral_stdSimplex2_eq_iterated`,
  `Papers.«arxiv-2610.13964».baryExpect_monomial`, `Papers.«arxiv-2610.13964».baryExpect_swap₁₂`,
  `Papers.«arxiv-2610.13964».baryExpect_swap₂₃`, `Papers.«arxiv-2610.13964».baryExpect_cycle`,
  `Papers.«arxiv-2610.13964».baryExpect_cycle₂`.
- **`W₀`, `wFace`, anisotropy moments, and 5-moment polynomials**:
  `Papers.«arxiv-2610.13964».W₀`, `Papers.«arxiv-2610.13964».W₀_def`,
  `Papers.«arxiv-2610.13964».wFace`,
  `Papers.«arxiv-2610.13964».baryExpect_W₀`, `Papers.«arxiv-2610.13964».baryExpect_W_face`,
  `Papers.«arxiv-2610.13964».baryExpect_W_face_sub_sq`,
  `Papers.«arxiv-2610.13964».baryExpect_W_face_sub_sq_le`,
  `Papers.«arxiv-2610.13964».baryExpect_symm_mul_W_face_sub`,
  `Papers.«arxiv-2610.13964».baryExpect_Q_pow_one`,
  `Papers.«arxiv-2610.13964».baryExpect_Q_pow_two`,
  `Papers.«arxiv-2610.13964».baryExpect_Q_pow_three`,
  `Papers.«arxiv-2610.13964».baryExpect_Q_pow_four`,
  `Papers.«arxiv-2610.13964».baryExpect_Q_pow_five`.

## Source correspondence

Source file: `Blaschke_Lebesgue_ANALYTIC_FINAL.tex` (lines 287--383):
- Section 4.2 (face Heron/Schur/area bounds, barycentric moments, permutation symmetry).
- Section 4.3 (moments of `Q = 1 / 3 - W₀`).

-/

@[expose] public section

namespace Papers.arxiv_2610_13964

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Face geometry algebra and Schur's degree-three inequality -/

/-- The Heron quadratic form `16 A² = 2 (a₁ a₂ + a₂ a₃ + a₃ a₁) - (a₁² + a₂² + a₃²)` of a
triangle with squared side lengths `a₁, a₂, a₃`. -/
noncomputable def faceHeron (a₁ a₂ a₃ : ℝ) : ℝ :=
  2 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) - (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)

theorem faceHeron_def (a₁ a₂ a₃ : ℝ) :
    faceHeron a₁ a₂ a₃ = 2 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) - (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) :=
  rfl

/-- Area `A = √H / 4` of a triangle with squared side lengths `a₁, a₂, a₃`. -/
noncomputable def faceArea (a₁ a₂ a₃ : ℝ) : ℝ :=
  √(faceHeron a₁ a₂ a₃) / 4

theorem faceArea_def (a₁ a₂ a₃ : ℝ) :
    faceArea a₁ a₂ a₃ = √(faceHeron a₁ a₂ a₃) / 4 :=
  rfl

/-- Area `A₀ = √3 / 4` of the unit equilateral triangle. -/
noncomputable def A₀ : ℝ :=
  √3 / 4

theorem A₀_def : A₀ = √3 / 4 :=
  rfl

lemma A₀_pos : 0 < A₀ := by
  rw [A₀_def]
  positivity

lemma faceArea_nonneg (a₁ a₂ a₃ : ℝ) : 0 ≤ faceArea a₁ a₂ a₃ := by
  rw [faceArea_def]
  positivity

lemma faceArea_sq {a₁ a₂ a₃ : ℝ} (hH : 0 ≤ faceHeron a₁ a₂ a₃) :
    16 * faceArea a₁ a₂ a₃ ^ 2 = faceHeron a₁ a₂ a₃ := by
  rw [faceArea_def]
  calc
    16 * (√(faceHeron a₁ a₂ a₃) / 4) ^ 2 = √(faceHeron a₁ a₂ a₃) ^ 2 := by ring
    _ = faceHeron a₁ a₂ a₃ := Real.sq_sqrt hH

private lemma schur_deg3_ordered {a b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    (a + b + c) * (2 * (a * b + b * c + c * a) - (a ^ 2 + b ^ 2 + c ^ 2)) ≤
      9 * a * b * c := by
  have hdiff :
      9 * a * b * c -
        (a + b + c) * (2 * (a * b + b * c + c * a) - (a ^ 2 + b ^ 2 + c ^ 2)) =
        (a - b) ^ 2 * (a + b - c) + c * (a - c) * (b - c) := by
    ring
  have h1 : 0 ≤ (a - b) ^ 2 * (a + b - c) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ c * (a - c) * (b - c) :=
    mul_nonneg (mul_nonneg hc (by linarith)) (by linarith)
  linarith

/-- Schur's degree-three inequality `P H ≤ 9 a₁ a₂ a₃` for nonnegative `a₁, a₂, a₃`, where
`P = a₁ + a₂ + a₃` and `H = 2 (a₁ a₂ + a₂ a₃ + a₃ a₁) - (a₁² + a₂² + a₃²)`. -/
theorem schur_deg3 {a₁ a₂ a₃ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) :
    (a₁ + a₂ + a₃) * (2 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) - (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)) ≤
      9 * a₁ * a₂ * a₃ := by
  rcases le_total a₁ a₂ with h12 | h21
  · rcases le_total a₂ a₃ with h23 | h32
    · have h := schur_deg3_ordered ha₁ h12 h23; linarith
    · rcases le_total a₁ a₃ with h13 | h31
      · have h := schur_deg3_ordered ha₁ h13 h32; linarith
      · have h := schur_deg3_ordered ha₃ h31 h12; linarith
  · rcases le_total a₁ a₃ with h13 | h31
    · have h := schur_deg3_ordered ha₂ h21 h13; linarith
    · rcases le_total a₂ a₃ with h23 | h32
      · have h := schur_deg3_ordered ha₂ h23 h31; linarith
      · have h := schur_deg3_ordered ha₃ h32 h21; linarith

/-- Planar squared circumradius lower bound `q = a₁ a₂ a₃ / H ≥ s / 3`, where
`τ = 3 - (a₁ + a₂ + a₃)` and `s = 1 - τ / 3 = (a₁ + a₂ + a₃) / 3`. -/
theorem q_ge_s_div_three {a₁ a₂ a₃ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hH : 0 < faceHeron a₁ a₂ a₃) :
    (1 - (3 - (a₁ + a₂ + a₃)) / 3) / 3 ≤ a₁ * a₂ * a₃ / faceHeron a₁ a₂ a₃ := by
  rw [le_div_iff₀ hH]
  have hs : (1 - (3 - (a₁ + a₂ + a₃)) / 3) / 3 = (a₁ + a₂ + a₃) / 9 := by ring
  rw [hs, faceHeron_def]
  have hschur := schur_deg3 ha₁ ha₂ ha₃
  linarith

/-- Centered Heron identity `16 A² = 3 s² - 2 ∑ v_i²`, where `s = 1 - τ / 3` and `v_i = a_i - s`. -/
theorem faceHeron_eq_three_s_sq_sub (a₁ a₂ a₃ : ℝ) :
    let τ := 3 - (a₁ + a₂ + a₃)
    let s := 1 - τ / 3
    faceHeron a₁ a₂ a₃ = 3 * s ^ 2 - 2 * ((a₁ - s) ^ 2 + (a₂ - s) ^ 2 + (a₃ - s) ^ 2) := by
  rw [faceHeron_def]
  ring

/-- Deviation sum bound `∑ v_i² ≤ 2 τ² / 3` when `a_i ≤ 1`, where `τ = 3 - ∑ a_i` and
`v_i = a_i - (1 - τ / 3)`. -/
theorem sum_sq_dev_le {a₁ a₂ a₃ : ℝ} (ha₁ : a₁ ≤ 1) (ha₂ : a₂ ≤ 1) (ha₃ : a₃ ≤ 1) :
    let τ := 3 - (a₁ + a₂ + a₃)
    let s := 1 - τ / 3
    (a₁ - s) ^ 2 + (a₂ - s) ^ 2 + (a₃ - s) ^ 2 ≤ 2 * τ ^ 2 / 3 := by
  dsimp only
  have hident :
      (a₁ - (1 - (3 - (a₁ + a₂ + a₃)) / 3)) ^ 2 +
        (a₂ - (1 - (3 - (a₁ + a₂ + a₃)) / 3)) ^ 2 +
        (a₃ - (1 - (3 - (a₁ + a₂ + a₃)) / 3)) ^ 2 =
        2 * (3 - (a₁ + a₂ + a₃)) ^ 2 / 3 -
          2 * ((1 - a₁) * (1 - a₂) + (1 - a₂) * (1 - a₃) + (1 - a₃) * (1 - a₁)) := by
    ring
  have hnonneg :
      0 ≤ (1 - a₁) * (1 - a₂) + (1 - a₂) * (1 - a₃) + (1 - a₃) * (1 - a₁) := by
    nlinarith
  linarith

/-- Lower bound `25 / 9 < faceHeron a₁ a₂ a₃` when `a_i ≤ 1` and `τ = 3 - (a₁ + a₂ + a₃) ≤ 0.06`. -/
theorem faceHeron_gt_twenty_five_ninths {a₁ a₂ a₃ : ℝ} (ha₁ : a₁ ≤ 1) (ha₂ : a₂ ≤ 1)
    (ha₃ : a₃ ≤ 1) (hτ : 3 - (a₁ + a₂ + a₃) ≤ 0.06) :
    25 / 9 < faceHeron a₁ a₂ a₃ := by
  have hdev := sum_sq_dev_le ha₁ ha₂ ha₃
  have hτ_nn : 0 ≤ 3 - (a₁ + a₂ + a₃) := by linarith
  have hτ_sq : (3 - (a₁ + a₂ + a₃)) ^ 2 ≤ 0.06 ^ 2 := by nlinarith
  have hs_ge : 0.98 ≤ 1 - (3 - (a₁ + a₂ + a₃)) / 3 := by linarith
  have hs_sq : 0.98 ^ 2 ≤ (1 - (3 - (a₁ + a₂ + a₃)) / 3) ^ 2 := by nlinarith
  rw [faceHeron_eq_three_s_sq_sub]
  dsimp only at hdev ⊢
  linarith

/-- Lower bound `5 / 3 < √(faceHeron a₁ a₂ a₃)` when `a_i ≤ 1` and `τ ≤ 0.06`. -/
theorem sqrt_faceHeron_gt {a₁ a₂ a₃ : ℝ} (ha₁ : a₁ ≤ 1) (ha₂ : a₂ ≤ 1) (ha₃ : a₃ ≤ 1)
    (hτ : 3 - (a₁ + a₂ + a₃) ≤ 0.06) :
    5 / 3 < √(faceHeron a₁ a₂ a₃) := by
  have hH := faceHeron_gt_twenty_five_ninths ha₁ ha₂ ha₃ hτ
  refine Real.lt_sqrt_of_sq_lt ?_
  linarith

/-- Face area bounds `A₀ s - 0.1 τ² ≤ A ≤ A₀ s` for any `A ≥ 0` satisfying
`16 A² = faceHeron a₁ a₂ a₃` when `a_i ≤ 1` and `τ ≤ 0.06`. -/
theorem area_bounds_of_sq_eq {a₁ a₂ a₃ A : ℝ} (ha₁ : a₁ ≤ 1) (ha₂ : a₂ ≤ 1) (ha₃ : a₃ ≤ 1)
    (hτ : 3 - (a₁ + a₂ + a₃) ≤ 0.06) (hA₀ : 0 ≤ A) (hAsq : 16 * A ^ 2 = faceHeron a₁ a₂ a₃) :
    let τ := 3 - (a₁ + a₂ + a₃)
    let s := 1 - τ / 3
    A₀ * s - (1 / 10) * τ ^ 2 ≤ A ∧ A ≤ A₀ * s := by
  dsimp only
  set τ := 3 - (a₁ + a₂ + a₃)
  set s := 1 - τ / 3
  have hs_ge : (0.98 : ℝ) ≤ s := by dsimp [s, τ]; linarith
  have hs_pos : 0 < s := by linarith
  have hH := faceHeron_eq_three_s_sq_sub a₁ a₂ a₃
  dsimp only at hH
  change faceHeron a₁ a₂ a₃ = 3 * s ^ 2 - 2 * ((a₁ - s) ^ 2 + (a₂ - s) ^ 2 + (a₃ - s) ^ 2) at hH
  have hdev := sum_sq_dev_le ha₁ ha₂ ha₃
  dsimp only at hdev
  change (a₁ - s) ^ 2 + (a₂ - s) ^ 2 + (a₃ - s) ^ 2 ≤ 2 * τ ^ 2 / 3 at hdev
  have hA_eq : A = √(faceHeron a₁ a₂ a₃) / 4 := by
    have hsq : (4 * A) ^ 2 = faceHeron a₁ a₂ a₃ := by linarith
    have h4A : 4 * A = √(faceHeron a₁ a₂ a₃) := by
      rw [← hsq, Real.sqrt_sq (by linarith)]
    linarith
  have hA_upper : A ≤ A₀ * s := by
    rw [hA_eq, A₀_def]
    have hle : faceHeron a₁ a₂ a₃ ≤ 3 * s ^ 2 := by
      have : 0 ≤ (a₁ - s) ^ 2 + (a₂ - s) ^ 2 + (a₃ - s) ^ 2 := by positivity
      linarith
    have hsqrt : √(faceHeron a₁ a₂ a₃) ≤ √(3 * s ^ 2) := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hs_pos.le] at hsqrt
    linarith
  refine ⟨?_, hA_upper⟩
  have hsqrtH : 5 / 3 < √(faceHeron a₁ a₂ a₃) := sqrt_faceHeron_gt ha₁ ha₂ ha₃ hτ
  have hsqrt3s : 5 / 3 < √3 * s := by
    have h3s : (5 / 3 : ℝ) ^ 2 < 3 * s ^ 2 := by nlinarith
    have hlt := Real.lt_sqrt_of_sq_lt h3s
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hs_pos.le] at hlt
  have hsum_gt : 10 / 3 < √3 * s + √(faceHeron a₁ a₂ a₃) := by linarith
  have hdiff :
      (A₀ * s - A) * (2 * (√3 * s + √(faceHeron a₁ a₂ a₃))) =
        (a₁ - s) ^ 2 + (a₂ - s) ^ 2 + (a₃ - s) ^ 2 := by
    rw [hA_eq, A₀_def]
    have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hH_nn : 0 ≤ faceHeron a₁ a₂ a₃ := by rw [← hAsq]; positivity
    have hsqH : √(faceHeron a₁ a₂ a₃) ^ 2 = faceHeron a₁ a₂ a₃ := Real.sq_sqrt hH_nn
    calc
      (√3 / 4 * s - √(faceHeron a₁ a₂ a₃) / 4) *
          (2 * (√3 * s + √(faceHeron a₁ a₂ a₃))) =
          ((√3) ^ 2 * s ^ 2 - √(faceHeron a₁ a₂ a₃) ^ 2) / 2 := by ring
      _ = (3 * s ^ 2 - faceHeron a₁ a₂ a₃) / 2 := by rw [hsq3, hsqH]
      _ = (a₁ - s) ^ 2 + (a₂ - s) ^ 2 + (a₃ - s) ^ 2 := by linarith
  have hmul_le :
      (A₀ * s - A) * (20 / 3) ≤ (A₀ * s - A) * (2 * (√3 * s + √(faceHeron a₁ a₂ a₃))) := by
    apply mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hA_upper)
  linarith

/-- Face area bounds `A₀ s - 0.1 τ² ≤ faceArea a₁ a₂ a₃ ≤ A₀ s` when `a_i ≤ 1` and `τ ≤ 0.06`. -/
theorem faceArea_bounds {a₁ a₂ a₃ : ℝ} (ha₁ : a₁ ≤ 1) (ha₂ : a₂ ≤ 1) (ha₃ : a₃ ≤ 1)
    (hτ : 3 - (a₁ + a₂ + a₃) ≤ 0.06) :
    let τ := 3 - (a₁ + a₂ + a₃)
    let s := 1 - τ / 3
    A₀ * s - (1 / 10) * τ ^ 2 ≤ faceArea a₁ a₂ a₃ ∧ faceArea a₁ a₂ a₃ ≤ A₀ * s := by
  have hH_pos : 0 < faceHeron a₁ a₂ a₃ := by
    have := faceHeron_gt_twenty_five_ninths ha₁ ha₂ ha₃ hτ
    linarith
  exact area_bounds_of_sq_eq ha₁ ha₂ ha₃ hτ (faceArea_nonneg a₁ a₂ a₃) (faceArea_sq hH_pos.le)

/-! ### Uniform barycentric expectation on the standard 2-simplex -/

/-- The standard 2-simplex `{(μ₁, μ₂) ∈ ℝ² | 0 ≤ μ₁, 0 ≤ μ₂, μ₁ + μ₂ ≤ 1}`. -/
def stdSimplex2 : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem stdSimplex2_def :
    stdSimplex2 = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} :=
  rfl

@[simp, grind =]
theorem mem_stdSimplex2_iff {p : ℝ × ℝ} :
    p ∈ stdSimplex2 ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 :=
  Iff.rfl

theorem stdSimplex2_subset_Icc : stdSimplex2 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩

theorem stdSimplex2_eq_inter :
    stdSimplex2 = (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 1} := by
  ext ⟨x, y⟩
  simp only [mem_stdSimplex2_iff, mem_inter_iff, mem_prod, mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩, hxy⟩
  · rintro ⟨⟨⟨hx, _⟩, ⟨hy, _⟩⟩, hxy⟩
    exact ⟨hx, hy, hxy⟩

theorem isCompact_stdSimplex2 : IsCompact stdSimplex2 := by
  rw [stdSimplex2_eq_inter]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

theorem measurableSet_stdSimplex2 : MeasurableSet stdSimplex2 :=
  isCompact_stdSimplex2.measurableSet

theorem volume_stdSimplex2_ne_top : volume stdSimplex2 ≠ ⊤ :=
  isCompact_stdSimplex2.measure_lt_top.ne

/-- Uniform barycentric expectation `𝔼[F] = 2 ∫_{(μ₁, μ₂) ∈ Δ₂} F(μ₁, μ₂, 1 - μ₁ - μ₂)` over
the standard 2-simplex. -/
noncomputable def baryExpect (F : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  2 * ∫ p in stdSimplex2, F p.1 p.2 (1 - p.1 - p.2)

theorem baryExpect_def (F : ℝ → ℝ → ℝ → ℝ) :
    baryExpect F = 2 * ∫ p in stdSimplex2, F p.1 p.2 (1 - p.1 - p.2) :=
  rfl

lemma baryExpect_congr {F G : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ p ∈ stdSimplex2, F p.1 p.2 (1 - p.1 - p.2) = G p.1 p.2 (1 - p.1 - p.2)) :
    baryExpect F = baryExpect G := by
  rw [baryExpect_def, baryExpect_def]
  congr 1
  exact setIntegral_congr_fun measurableSet_stdSimplex2 h

lemma baryExpect_const_mul (c : ℝ) (F : ℝ → ℝ → ℝ → ℝ) :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ c * F μ₁ μ₂ μ₃) = c * baryExpect F := by
  simp only [baryExpect_def, integral_const_mul]
  ring

lemma baryExpect_add {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2 (1 - p.1 - p.2)) stdSimplex2)
    (hG : IntegrableOn (fun p : ℝ × ℝ ↦ G p.1 p.2 (1 - p.1 - p.2)) stdSimplex2) :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ F μ₁ μ₂ μ₃ + G μ₁ μ₂ μ₃) = baryExpect F + baryExpect G := by
  simp only [baryExpect_def, integral_add hF hG, mul_add]

lemma baryExpect_sub {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2 (1 - p.1 - p.2)) stdSimplex2)
    (hG : IntegrableOn (fun p : ℝ × ℝ ↦ G p.1 p.2 (1 - p.1 - p.2)) stdSimplex2) :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ F μ₁ μ₂ μ₃ - G μ₁ μ₂ μ₃) = baryExpect F - baryExpect G := by
  simp only [baryExpect_def, integral_sub hF hG, mul_sub]

lemma baryExpect_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ i ∈ s, IntegrableOn (fun p : ℝ × ℝ ↦ F i p.1 p.2 (1 - p.1 - p.2)) stdSimplex2) :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ ∑ i ∈ s, F i μ₁ μ₂ μ₃) = ∑ i ∈ s, baryExpect (F i) := by
  simp only [baryExpect_def]
  rw [integral_finsetSum s (fun i hi ↦ hF i hi), Finset.mul_sum]

lemma baryExpect_mono {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2 (1 - p.1 - p.2)) stdSimplex2)
    (hG : IntegrableOn (fun p : ℝ × ℝ ↦ G p.1 p.2 (1 - p.1 - p.2)) stdSimplex2)
    (hle : ∀ p ∈ stdSimplex2, F p.1 p.2 (1 - p.1 - p.2) ≤ G p.1 p.2 (1 - p.1 - p.2)) :
    baryExpect F ≤ baryExpect G := by
  rw [baryExpect_def, baryExpect_def]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hF hG measurableSet_stdSimplex2 hle) (by norm_num)

lemma baryExpect_nonneg {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ p ∈ stdSimplex2, 0 ≤ F p.1 p.2 (1 - p.1 - p.2)) :
    0 ≤ baryExpect F := by
  rw [baryExpect_def]
  exact mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_stdSimplex2 hF)

lemma integrableOn_stdSimplex2_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f stdSimplex2 :=
  hf.continuousOn.integrableOn_compact isCompact_stdSimplex2

/-- Beta-type polynomial integral `∫ t in 0..1, t^m (1 - t)^n = m! n! / (m + n + 1)!`. -/
theorem integral_pow_mul_one_sub_pow (m n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ n = (m ! : ℝ) * (n ! : ℝ) / ((m + n + 1)! : ℝ) := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero, integral_pow,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
    field_simp
  | succ n ih =>
    let u : ℝ → ℝ := fun t ↦ (1 - t) ^ (n + 1)
    let u' : ℝ → ℝ := fun t ↦ -((n + 1 : ℝ) * (1 - t) ^ n)
    let v : ℝ → ℝ := fun t ↦ t ^ (m + 1) / (m + 1 : ℝ)
    let v' : ℝ → ℝ := fun t ↦ t ^ m
    have hu : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
      convert h1.pow (n + 1) using 1
      simp only [u', Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    have hv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := by
      intro t _
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      convert (hasDerivAt_pow (m + 1) t).div_const (m + 1 : ℝ) using 1
      simp only [v', Nat.add_sub_cancel]
      push_cast
      field_simp
    have hu' : IntervalIntegrable u' volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    have hv' : IntervalIntegrable v' volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hrew :
        (∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (n + 1)) =
          ∫ t in (0 : ℝ)..1, u t * v' t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [u, v', mul_comm]
    rw [hrew, ibp]
    have h01 : u 1 * v 1 - u 0 * v 0 = 0 := by
      simp [u, v, zero_pow (Nat.succ_ne_zero m)]
    rw [h01, zero_sub]
    have hrew2 :
        (∫ t in (0 : ℝ)..1, u' t * v t) =
          -((n + 1 : ℝ) / (m + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (m + 1) * (1 - t) ^ n := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [u', v]
      ring
    rw [hrew2, ih (m + 1)]
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    have hfac : ((m + 1 + n + 1)! : ℝ) = ((m + (n + 1) + 1)! : ℝ) := by
      congr 1; ring_nf
    rw [hfac, Nat.factorial_succ m, Nat.factorial_succ n]
    push_cast
    field_simp

/-- Iterated interval-integral formula on the standard 2-simplex via Fubini's theorem. -/
theorem integral_stdSimplex2_eq_iterated {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f stdSimplex2) :
    ∫ p in stdSimplex2, f p = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), f (x, y) := by
  let R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hS_sub : stdSimplex2 ⊆ R := stdSimplex2_subset_Icc
  have h_ind_eq : ∫ p in stdSimplex2, f p = ∫ p in R, stdSimplex2.indicator f p := by
    rw [setIntegral_indicator measurableSet_stdSimplex2, inter_eq_self_of_subset_right hS_sub]
  have h_ind_int : IntegrableOn (stdSimplex2.indicator f) R := by
    rw [integrableOn_indicator_iff measurableSet_stdSimplex2.nullMeasurableSet,
      inter_eq_self_of_subset_left hS_sub]
    exact hf
  rw [h_ind_eq, Measure.volume_eq_prod, setIntegral_prod _ h_ind_int]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le (by norm_num)] at hx
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have h_inner :
      ∫ y in (0 : ℝ)..1, stdSimplex2.indicator f (x, y) =
        ∫ y in Icc (0 : ℝ) (1 - x), f (x, y) := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      ← inter_eq_right.mpr (Icc_subset_Icc_right (by linarith : 1 - x ≤ 1)),
      ← setIntegral_indicator measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    by_cases hyx : y ≤ 1 - x
    · have hmemS : (x, y) ∈ stdSimplex2 := ⟨hx0, hy.1, by linarith⟩
      have hmemI : y ∈ Icc (0 : ℝ) (1 - x) := ⟨hy.1, hyx⟩
      simp [indicator_of_mem hmemS, indicator_of_mem hmemI]
    · have hmemS : (x, y) ∉ stdSimplex2 := fun h ↦ hyx (by linarith [h.2.2])
      have hmemI : y ∉ Icc (0 : ℝ) (1 - x) := fun h ↦ hyx h.2
      simp [indicator_of_notMem hmemS, indicator_of_notMem hmemI]
  rw [h_inner, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

/-- Exact monomial expectation formula
`𝔼[μ₁^a μ₂^b μ₃^c] = 2 a! b! c! / (a + b + c + 2)!`. -/
theorem baryExpect_monomial (a b c : ℕ) :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ μ₁ ^ a * μ₂ ^ b * μ₃ ^ c) =
      (2 * (a ! : ℝ) * (b ! : ℝ) * (c ! : ℝ)) / ((a + b + c + 2)! : ℝ) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ a * p.2 ^ b * (1 - p.1 - p.2) ^ c
  have hf_int : IntegrableOn f stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  rw [baryExpect_def]
  change 2 * ∫ p in stdSimplex2, f p = _
  rw [integral_stdSimplex2_eq_iterated hf_int]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..(1 - x), f (x, y)) =
        (∫ t in (0 : ℝ)..1, t ^ b * (1 - t) ^ c) * (x ^ a * (1 - x) ^ (b + c + 1)) := by
    intro x
    have hpull :
        (∫ y in (0 : ℝ)..(1 - x), f (x, y)) =
          x ^ a * ∫ y in (0 : ℝ)..(1 - x), y ^ b * (1 - x - y) ^ c := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp [f]
      ring
    rw [hpull]
    have hsub :=
      intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (f := fun y ↦ y ^ b * (1 - x - y) ^ c) (1 - x)
    simp only [mul_zero, mul_one] at hsub
    rw [← hsub]
    have hscale :
        (∫ t in (0 : ℝ)..1, ((1 - x) * t) ^ b * (1 - x - (1 - x) * t) ^ c) =
          (1 - x) ^ (b + c) * ∫ t in (0 : ℝ)..1, t ^ b * (1 - t) ^ c := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hfactor : 1 - x - (1 - x) * t = (1 - x) * (1 - t) := by ring
      rw [hfactor, mul_pow, mul_pow, pow_add]
      ring
    rw [hscale, pow_succ]
    ring
  simp_rw [hinner, intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
  have hfac_bc : ((b + c + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_abc : ((a + (b + c + 1) + 1)! : ℝ) = ((a + b + c + 2)! : ℝ) := by
    congr 1; ring_nf
  rw [hfac_abc]
  field_simp

private lemma measurePreserving_shear23 :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, 1 - p.1 - p.2)) volume volume := by
  let shear : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, 1 - p.1 - p.2)
  have hmeas : Measurable shear := measurable_fst.prodMk
    ((measurable_const.sub measurable_fst).sub measurable_snd)
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.volume_eq_prod, Measure.prod_apply (hmeas hs),
    Measure.prod_apply hs]
  refine lintegral_congr fun x ↦ ?_
  have hpre : Prod.mk x ⁻¹' (shear ⁻¹' s) = (fun y ↦ (1 - x) - y) ⁻¹' (Prod.mk x ⁻¹' s) := by
    ext y
    simp [shear]
  rw [hpre]
  exact (volume.measurePreserving_sub_left (1 - x)).measure_preimage
    (measurable_prodMk_left hs).nullMeasurableSet

/-- Permutation invariance of `baryExpect` under swapping the first two coordinates. -/
theorem baryExpect_swap₁₂ (F : ℝ → ℝ → ℝ → ℝ) :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ F μ₂ μ₁ μ₃) = baryExpect F := by
  rw [baryExpect_def, baryExpect_def]
  congr 1
  have hpre : Prod.swap ⁻¹' stdSimplex2 = stdSimplex2 := by
    ext ⟨x, y⟩
    simp only [mem_preimage, Prod.fst_swap, Prod.snd_swap, mem_stdSimplex2_iff]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by linarith⟩
  have heq := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).setIntegral_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding
    (fun p : ℝ × ℝ ↦ F p.1 p.2 (1 - p.1 - p.2)) stdSimplex2
  rw [hpre] at heq
  rw [Measure.volume_eq_prod]
  convert heq using 1
  refine setIntegral_congr_fun measurableSet_stdSimplex2 fun p _ ↦ ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring_nf

/-- Permutation invariance of `baryExpect` under swapping the last two coordinates. -/
theorem baryExpect_swap₂₃ (F : ℝ → ℝ → ℝ → ℝ) :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ F μ₁ μ₃ μ₂) = baryExpect F := by
  rw [baryExpect_def, baryExpect_def]
  congr 1
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.1, 1 - p.1 - p.2)
      invFun := fun p ↦ (p.1, 1 - p.1 - p.2)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (by dsimp; ring)
      right_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (by dsimp; ring)
      measurable_toFun := measurable_fst.prodMk
        ((measurable_const.sub measurable_fst).sub measurable_snd)
      measurable_invFun := measurable_fst.prodMk
        ((measurable_const.sub measurable_fst).sub measurable_snd) }
  have hmp : MeasurePreserving e volume volume := measurePreserving_shear23
  have hpre : e ⁻¹' stdSimplex2 = stdSimplex2 := by
    ext ⟨x, y⟩
    simp only [mem_preimage, mem_stdSimplex2_iff, e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> linarith
  have heq := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun p : ℝ × ℝ ↦ F p.1 p.2 (1 - p.1 - p.2)) stdSimplex2
  rw [hpre] at heq
  convert heq using 1
  refine setIntegral_congr_fun measurableSet_stdSimplex2 fun p _ ↦ ?_
  simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  ring_nf

/-- Cyclic permutation invariance of `baryExpect`. -/
theorem baryExpect_cycle (F : ℝ → ℝ → ℝ → ℝ) :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ F μ₂ μ₃ μ₁) = baryExpect F :=
  (baryExpect_swap₁₂ (fun μ₁ μ₂ μ₃ ↦ F μ₁ μ₃ μ₂)).trans (baryExpect_swap₂₃ F)

/-- Inverse cyclic permutation invariance of `baryExpect`. -/
theorem baryExpect_cycle₂ (F : ℝ → ℝ → ℝ → ℝ) :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ F μ₃ μ₁ μ₂) = baryExpect F :=
  (baryExpect_swap₂₃ (fun μ₁ μ₂ μ₃ ↦ F μ₂ μ₁ μ₃)).trans (baryExpect_swap₁₂ F)

lemma baryExpect_one : baryExpect (fun _ _ _ ↦ (1 : ℝ)) = 1 := by
  have h := baryExpect_monomial 0 0 0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add] at h
  norm_num at h
  exact h

lemma baryExpect_const (c : ℝ) : baryExpect (fun _ _ _ ↦ c) = c := by
  have h := baryExpect_const_mul c (fun _ _ _ ↦ (1 : ℝ))
  simpa [baryExpect_one] using h

lemma volume_stdSimplex2_real : volume.real stdSimplex2 = 1 / 2 := by
  have h := baryExpect_one
  rw [baryExpect_def, setIntegral_const, smul_eq_mul, mul_one] at h
  linarith

lemma baryExpect_eq_setAverage (F : ℝ → ℝ → ℝ → ℝ) :
    baryExpect F = ⨍ p in stdSimplex2, F p.1 p.2 (1 - p.1 - p.2) := by
  rw [baryExpect_def, setAverage_eq, volume_stdSimplex2_real, smul_eq_mul]
  norm_num

/-! ### Barycentric moments of `W₀`, `wFace`, and `Q = 1 / 3 - W₀` -/

/-- Symmetric quadratic barycentric form `W₀(μ₁, μ₂, μ₃) = μ₁ μ₂ + μ₂ μ₃ + μ₃ μ₁`. -/
def W₀ (μ₁ μ₂ μ₃ : ℝ) : ℝ :=
  μ₁ * μ₂ + μ₂ * μ₃ + μ₃ * μ₁

theorem W₀_def (μ₁ μ₂ μ₃ : ℝ) :
    W₀ μ₁ μ₂ μ₃ = μ₁ * μ₂ + μ₂ * μ₃ + μ₃ * μ₁ :=
  rfl

@[fun_prop]
lemma continuous_W₀_simplex :
    Continuous (fun p : ℝ × ℝ ↦ W₀ p.1 p.2 (1 - p.1 - p.2)) := by
  simp only [W₀_def]
  fun_prop

lemma W₀_nonneg {μ₁ μ₂ μ₃ : ℝ} (h₁ : 0 ≤ μ₁) (h₂ : 0 ≤ μ₂) (h₃ : 0 ≤ μ₃) :
    0 ≤ W₀ μ₁ μ₂ μ₃ := by
  rw [W₀_def]
  positivity

lemma W₀_le_one_third {μ₁ μ₂ μ₃ : ℝ} (hsum : μ₁ + μ₂ + μ₃ = 1) :
    W₀ μ₁ μ₂ μ₃ ≤ 1 / 3 := by
  rw [W₀_def]
  nlinarith [sq_nonneg (μ₁ - μ₂), sq_nonneg (μ₂ - μ₃), sq_nonneg (μ₃ - μ₁)]

/-- Face-weighted quadratic barycentric form `W(μ₁, μ₂, μ₃) = a₁ μ₂ μ₃ + a₂ μ₃ μ₁ + a₃ μ₁ μ₂`. -/
def wFace (a₁ a₂ a₃ μ₁ μ₂ μ₃ : ℝ) : ℝ :=
  a₁ * μ₂ * μ₃ + a₂ * μ₃ * μ₁ + a₃ * μ₁ * μ₂

theorem W_face_def (a₁ a₂ a₃ μ₁ μ₂ μ₃ : ℝ) :
    wFace a₁ a₂ a₃ μ₁ μ₂ μ₃ = a₁ * μ₂ * μ₃ + a₂ * μ₃ * μ₁ + a₃ * μ₁ * μ₂ :=
  rfl

@[fun_prop]
lemma continuous_W_face_simplex (a₁ a₂ a₃ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ wFace a₁ a₂ a₃ p.1 p.2 (1 - p.1 - p.2)) := by
  simp only [W_face_def]
  fun_prop

lemma W_face_nonneg {a₁ a₂ a₃ μ₁ μ₂ μ₃ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (h₁ : 0 ≤ μ₁) (h₂ : 0 ≤ μ₂) (h₃ : 0 ≤ μ₃) :
    0 ≤ wFace a₁ a₂ a₃ μ₁ μ₂ μ₃ := by
  rw [W_face_def]
  positivity

lemma W_face_sub_s_mul_W₀ (a₁ a₂ a₃ s μ₁ μ₂ μ₃ : ℝ) :
    wFace a₁ a₂ a₃ μ₁ μ₂ μ₃ - s * W₀ μ₁ μ₂ μ₃ =
      (a₁ - s) * (μ₂ * μ₃) + (a₂ - s) * (μ₃ * μ₁) + (a₃ - s) * (μ₁ * μ₂) := by
  rw [W_face_def, W₀_def]
  ring

private noncomputable def symm3Pow (a b c : ℕ) (μ₁ μ₂ μ₃ : ℝ) : ℝ :=
  μ₁ ^ a * μ₂ ^ b * μ₃ ^ c + μ₂ ^ a * μ₃ ^ b * μ₁ ^ c + μ₃ ^ a * μ₁ ^ b * μ₂ ^ c

private noncomputable def symm6Pow (a b c : ℕ) (μ₁ μ₂ μ₃ : ℝ) : ℝ :=
  symm3Pow a b c μ₁ μ₂ μ₃ + symm3Pow a c b μ₁ μ₂ μ₃

private lemma integrable_symm3Pow (a b c : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ symm3Pow a b c p.1 p.2 (1 - p.1 - p.2)) stdSimplex2 :=
  integrableOn_stdSimplex2_of_continuous (by simp only [symm3Pow]; fun_prop)

private lemma integrable_symm6Pow (a b c : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ symm6Pow a b c p.1 p.2 (1 - p.1 - p.2)) stdSimplex2 :=
  integrableOn_stdSimplex2_of_continuous (by simp only [symm6Pow, symm3Pow]; fun_prop)

private lemma baryExpect_symm3Pow (a b c : ℕ) :
    baryExpect (symm3Pow a b c) =
      3 * ((2 * (a ! : ℝ) * (b ! : ℝ) * (c ! : ℝ)) / ((a + b + c + 2)! : ℝ)) := by
  have hi1 : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ a * p.2 ^ b * (1 - p.1 - p.2) ^ c) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hi2 : IntegrableOn (fun p : ℝ × ℝ ↦ p.2 ^ a * (1 - p.1 - p.2) ^ b * p.1 ^ c) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hi3 : IntegrableOn (fun p : ℝ × ℝ ↦ (1 - p.1 - p.2) ^ a * p.1 ^ b * p.2 ^ c) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  change baryExpect (fun μ₁ μ₂ μ₃ ↦
    μ₁ ^ a * μ₂ ^ b * μ₃ ^ c + μ₂ ^ a * μ₃ ^ b * μ₁ ^ c + μ₃ ^ a * μ₁ ^ b * μ₂ ^ c) = _
  rw [baryExpect_add (hi1.add hi2) hi3, baryExpect_add hi1 hi2]
  have e2 :
      baryExpect (fun μ₁ μ₂ μ₃ ↦ μ₂ ^ a * μ₃ ^ b * μ₁ ^ c) =
        baryExpect (fun μ₁ μ₂ μ₃ ↦ μ₁ ^ a * μ₂ ^ b * μ₃ ^ c) :=
    baryExpect_cycle (fun μ₁ μ₂ μ₃ ↦ μ₁ ^ a * μ₂ ^ b * μ₃ ^ c)
  have e3 :
      baryExpect (fun μ₁ μ₂ μ₃ ↦ μ₃ ^ a * μ₁ ^ b * μ₂ ^ c) =
        baryExpect (fun μ₁ μ₂ μ₃ ↦ μ₁ ^ a * μ₂ ^ b * μ₃ ^ c) :=
    baryExpect_cycle₂ (fun μ₁ μ₂ μ₃ ↦ μ₁ ^ a * μ₂ ^ b * μ₃ ^ c)
  rw [e2, e3, baryExpect_monomial]
  ring

private lemma baryExpect_symm6Pow (a b c : ℕ) :
    baryExpect (symm6Pow a b c) =
      6 * ((2 * (a ! : ℝ) * (b ! : ℝ) * (c ! : ℝ)) / ((a + b + c + 2)! : ℝ)) := by
  change baryExpect (fun μ₁ μ₂ μ₃ ↦ symm3Pow a b c μ₁ μ₂ μ₃ + symm3Pow a c b μ₁ μ₂ μ₃) = _
  rw [baryExpect_add (integrable_symm3Pow a b c) (integrable_symm3Pow a c b),
    baryExpect_symm3Pow a b c, baryExpect_symm3Pow a c b]
  have hadd : a + c + b + 2 = a + b + c + 2 := by ring
  rw [hadd]
  ring

/-- Expectation `𝔼[W₀] = 1 / 4`. -/
theorem baryExpect_W₀ : baryExpect W₀ = 1 / 4 := by
  have h : baryExpect W₀ = baryExpect (symm3Pow 1 1 0) :=
    baryExpect_congr fun _ _ ↦ by simp only [W₀_def, symm3Pow]; ring
  rw [h, baryExpect_symm3Pow]
  norm_num [Nat.factorial]

/-- Expectation `𝔼[wFace] = (a₁ + a₂ + a₃) / 12 = s / 4`. -/
theorem baryExpect_W_face (a₁ a₂ a₃ : ℝ) :
    baryExpect (wFace a₁ a₂ a₃) = (1 - (3 - (a₁ + a₂ + a₃)) / 3) / 4 := by
  have hi1 : IntegrableOn (fun p : ℝ × ℝ ↦ a₁ * p.2 * (1 - p.1 - p.2)) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hi2 : IntegrableOn (fun p : ℝ × ℝ ↦ a₂ * (1 - p.1 - p.2) * p.1) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hi3 : IntegrableOn (fun p : ℝ × ℝ ↦ a₃ * p.1 * p.2) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have h12 : baryExpect (fun μ₁ μ₂ μ₃ ↦ μ₁ * μ₂) = 1 / 12 := by
    simpa using baryExpect_monomial 1 1 0 |>.trans (by norm_num [Nat.factorial])
  have h23 : baryExpect (fun μ₁ μ₂ μ₃ ↦ μ₂ * μ₃) = 1 / 12 := by
    simpa using baryExpect_monomial 0 1 1 |>.trans (by norm_num [Nat.factorial])
  have h31 : baryExpect (fun μ₁ μ₂ μ₃ ↦ μ₃ * μ₁) = 1 / 12 := by
    simpa [mul_comm] using baryExpect_monomial 1 0 1 |>.trans (by norm_num [Nat.factorial])
  change baryExpect (fun μ₁ μ₂ μ₃ ↦ a₁ * μ₂ * μ₃ + a₂ * μ₃ * μ₁ + a₃ * μ₁ * μ₂) = _
  rw [baryExpect_add (hi1.add hi2) hi3, baryExpect_add hi1 hi2]
  have e1 : baryExpect (fun μ₁ μ₂ μ₃ ↦ a₁ * μ₂ * μ₃) = a₁ / 12 := by
    have h := baryExpect_const_mul a₁ (fun μ₁ μ₂ μ₃ ↦ μ₂ * μ₃)
    simp_rw [mul_assoc] at h ⊢
    rw [h, h23]; ring
  have e2 : baryExpect (fun μ₁ μ₂ μ₃ ↦ a₂ * μ₃ * μ₁) = a₂ / 12 := by
    have h := baryExpect_const_mul a₂ (fun μ₁ μ₂ μ₃ ↦ μ₃ * μ₁)
    simp_rw [mul_assoc] at h ⊢
    rw [h, h31]; ring
  have e3 : baryExpect (fun μ₁ μ₂ μ₃ ↦ a₃ * μ₁ * μ₂) = a₃ / 12 := by
    have h := baryExpect_const_mul a₃ (fun μ₁ μ₂ μ₃ ↦ μ₁ * μ₂)
    simp_rw [mul_assoc] at h ⊢
    rw [h, h12]; ring
  rw [e1, e2, e3]
  ring

/-- Exact variance of `W - s W₀`: `𝔼[(W - s W₀)²] = (v₁² + v₂² + v₃²) / 180`. -/
theorem baryExpect_W_face_sub_sq (a₁ a₂ a₃ : ℝ) :
    let s := (a₁ + a₂ + a₃) / 3
    baryExpect (fun μ₁ μ₂ μ₃ ↦ (wFace a₁ a₂ a₃ μ₁ μ₂ μ₃ - s * W₀ μ₁ μ₂ μ₃) ^ 2) =
      ((a₁ - s) ^ 2 + (a₂ - s) ^ 2 + (a₃ - s) ^ 2) / 180 := by
  dsimp only
  set s := (a₁ + a₂ + a₃) / 3
  set v₁ := a₁ - s
  set v₂ := a₂ - s
  set v₃ := a₃ - s
  have hv_sum : v₁ + v₂ + v₃ = 0 := by dsimp [v₁, v₂, v₃, s]; ring
  have h220 : baryExpect (fun μ₁ μ₂ μ₃ ↦ μ₁ ^ 2 * μ₂ ^ 2) = 1 / 90 := by
    simpa using baryExpect_monomial 2 2 0 |>.trans (by norm_num [Nat.factorial])
  have h022 : baryExpect (fun μ₁ μ₂ μ₃ ↦ μ₂ ^ 2 * μ₃ ^ 2) = 1 / 90 := by
    simpa using baryExpect_monomial 0 2 2 |>.trans (by norm_num [Nat.factorial])
  have h202 : baryExpect (fun μ₁ μ₂ μ₃ ↦ μ₃ ^ 2 * μ₁ ^ 2) = 1 / 90 := by
    simpa [mul_comm] using baryExpect_monomial 2 0 2 |>.trans (by norm_num [Nat.factorial])
  have h112 : baryExpect (fun μ₁ μ₂ μ₃ ↦ μ₁ * μ₂ * μ₃ ^ 2) = 1 / 180 := by
    simpa using baryExpect_monomial 1 1 2 |>.trans (by norm_num [Nat.factorial])
  have h211 : baryExpect (fun μ₁ μ₂ μ₃ ↦ μ₂ * μ₃ * μ₁ ^ 2) = 1 / 180 := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      baryExpect_monomial 2 1 1 |>.trans (by norm_num [Nat.factorial])
  have h121 : baryExpect (fun μ₁ μ₂ μ₃ ↦ μ₃ * μ₁ * μ₂ ^ 2) = 1 / 180 := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      baryExpect_monomial 1 2 1 |>.trans (by norm_num [Nat.factorial])
  have hexp :
      baryExpect (fun μ₁ μ₂ μ₃ ↦ (wFace a₁ a₂ a₃ μ₁ μ₂ μ₃ - s * W₀ μ₁ μ₂ μ₃) ^ 2) =
        baryExpect (fun μ₁ μ₂ μ₃ ↦
          v₁ ^ 2 * (μ₂ ^ 2 * μ₃ ^ 2) + v₂ ^ 2 * (μ₃ ^ 2 * μ₁ ^ 2) +
            v₃ ^ 2 * (μ₁ ^ 2 * μ₂ ^ 2) +
            (2 * v₁ * v₂ * (μ₁ * μ₂ * μ₃ ^ 2) + 2 * v₂ * v₃ * (μ₂ * μ₃ * μ₁ ^ 2) +
              2 * v₃ * v₁ * (μ₃ * μ₁ * μ₂ ^ 2))) := by
    refine baryExpect_congr fun p _ ↦ ?_
    rw [W_face_sub_s_mul_W₀]
    dsimp [v₁, v₂, v₃]
    ring
  rw [hexp]
  have hi1 : IntegrableOn (fun p : ℝ × ℝ ↦ v₁ ^ 2 * (p.2 ^ 2 * (1 - p.1 - p.2) ^ 2)) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hi2 : IntegrableOn (fun p : ℝ × ℝ ↦ v₂ ^ 2 * ((1 - p.1 - p.2) ^ 2 * p.1 ^ 2)) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hi3 : IntegrableOn (fun p : ℝ × ℝ ↦ v₃ ^ 2 * (p.1 ^ 2 * p.2 ^ 2)) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hi4 :
      IntegrableOn (fun p : ℝ × ℝ ↦ 2 * v₁ * v₂ * (p.1 * p.2 * (1 - p.1 - p.2) ^ 2)) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hi5 :
      IntegrableOn (fun p : ℝ × ℝ ↦ 2 * v₂ * v₃ * (p.2 * (1 - p.1 - p.2) * p.1 ^ 2)) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hi6 :
      IntegrableOn (fun p : ℝ × ℝ ↦ 2 * v₃ * v₁ * ((1 - p.1 - p.2) * p.1 * p.2 ^ 2)) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  rw [baryExpect_add ((hi1.add hi2).add hi3) ((hi4.add hi5).add hi6),
    baryExpect_add (hi1.add hi2) hi3, baryExpect_add hi1 hi2,
    baryExpect_add (hi4.add hi5) hi6, baryExpect_add hi4 hi5,
    baryExpect_const_mul, baryExpect_const_mul, baryExpect_const_mul,
    baryExpect_const_mul, baryExpect_const_mul, baryExpect_const_mul,
    h022, h202, h220, h112, h211, h121]
  have hcross : 2 * (v₁ * v₂ + v₂ * v₃ + v₃ * v₁) = -(v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) := by
    nlinarith [sq (v₁ + v₂ + v₃)]
  linarith

/-- Variance bound `𝔼[(W - s W₀)²] ≤ τ² / 270` when `a_i ≤ 1`. -/
theorem baryExpect_W_face_sub_sq_le {a₁ a₂ a₃ : ℝ} (ha₁ : a₁ ≤ 1) (ha₂ : a₂ ≤ 1)
    (ha₃ : a₃ ≤ 1) :
    let τ := 3 - (a₁ + a₂ + a₃)
    let s := 1 - τ / 3
    baryExpect (fun μ₁ μ₂ μ₃ ↦ (wFace a₁ a₂ a₃ μ₁ μ₂ μ₃ - s * W₀ μ₁ μ₂ μ₃) ^ 2) ≤
      τ ^ 2 / 270 := by
  dsimp only
  have hs : 1 - (3 - (a₁ + a₂ + a₃)) / 3 = (a₁ + a₂ + a₃) / 3 := by ring
  rw [hs, baryExpect_W_face_sub_sq]
  have hdev := sum_sq_dev_le ha₁ ha₂ ha₃
  dsimp only at hdev
  rw [hs] at hdev
  linarith

/-- Cancellation of the linear anisotropy term by $S_3$ permutation symmetry and `∑ v_i = 0`. -/
theorem baryExpect_symm_mul_W_face_sub {a₁ a₂ a₃ : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn
      (fun p : ℝ × ℝ ↦ g (((a₁ + a₂ + a₃) / 3) * W₀ p.1 p.2 (1 - p.1 - p.2))) stdSimplex2) :
    let s := (a₁ + a₂ + a₃) / 3
    baryExpect (fun μ₁ μ₂ μ₃ ↦
      g (s * W₀ μ₁ μ₂ μ₃) * (wFace a₁ a₂ a₃ μ₁ μ₂ μ₃ - s * W₀ μ₁ μ₂ μ₃)) = 0 := by
  dsimp only
  set s := (a₁ + a₂ + a₃) / 3
  set v₁ := a₁ - s
  set v₂ := a₂ - s
  set v₃ := a₃ - s
  have hv_sum : v₁ + v₂ + v₃ = 0 := by dsimp [v₁, v₂, v₃, s]; ring
  let T : ℝ → ℝ → ℝ → ℝ := fun μ₁ μ₂ μ₃ ↦ g (s * W₀ μ₁ μ₂ μ₃) * (μ₂ * μ₃)
  have hT_int : IntegrableOn (fun p : ℝ × ℝ ↦ T p.1 p.2 (1 - p.1 - p.2)) stdSimplex2 :=
    hg.mul_continuousOn (by fun_prop) isCompact_stdSimplex2
  have hT_int_cyc1 :
      IntegrableOn (fun p : ℝ × ℝ ↦ g (s * W₀ p.1 p.2 (1 - p.1 - p.2)) * ((1 - p.1 - p.2) * p.1))
        stdSimplex2 :=
    hg.mul_continuousOn (by fun_prop) isCompact_stdSimplex2
  have hT_int_cyc2 :
      IntegrableOn (fun p : ℝ × ℝ ↦ g (s * W₀ p.1 p.2 (1 - p.1 - p.2)) * (p.1 * p.2))
        stdSimplex2 :=
    hg.mul_continuousOn (by fun_prop) isCompact_stdSimplex2
  have hsplit :
      baryExpect (fun μ₁ μ₂ μ₃ ↦
        g (s * W₀ μ₁ μ₂ μ₃) * (wFace a₁ a₂ a₃ μ₁ μ₂ μ₃ - s * W₀ μ₁ μ₂ μ₃)) =
        baryExpect (fun μ₁ μ₂ μ₃ ↦
          v₁ * (g (s * W₀ μ₁ μ₂ μ₃) * (μ₂ * μ₃)) +
            v₂ * (g (s * W₀ μ₁ μ₂ μ₃) * (μ₃ * μ₁)) +
            v₃ * (g (s * W₀ μ₁ μ₂ μ₃) * (μ₁ * μ₂))) := by
    refine baryExpect_congr fun p _ ↦ ?_
    rw [W_face_sub_s_mul_W₀]
    dsimp [v₁, v₂, v₃]
    ring
  rw [hsplit]
  have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ v₁ * T p.1 p.2 (1 - p.1 - p.2)) stdSimplex2 :=
    hT_int.const_mul v₁
  have h2 :
      IntegrableOn
        (fun p : ℝ × ℝ ↦ v₂ * (g (s * W₀ p.1 p.2 (1 - p.1 - p.2)) * ((1 - p.1 - p.2) * p.1)))
        stdSimplex2 :=
    hT_int_cyc1.const_mul v₂
  have h3 :
      IntegrableOn
        (fun p : ℝ × ℝ ↦ v₃ * (g (s * W₀ p.1 p.2 (1 - p.1 - p.2)) * (p.1 * p.2)))
        stdSimplex2 :=
    hT_int_cyc2.const_mul v₃
  rw [baryExpect_add (h1.add h2) h3, baryExpect_add h1 h2,
    baryExpect_const_mul, baryExpect_const_mul, baryExpect_const_mul]
  have e2 :
      baryExpect (fun μ₁ μ₂ μ₃ ↦ g (s * W₀ μ₁ μ₂ μ₃) * (μ₃ * μ₁)) = baryExpect T := by
    have h := baryExpect_cycle T
    rw [← h]
    refine baryExpect_congr fun p _ ↦ ?_
    simp only [T]
    have hs1 : W₀ p.2 (1 - p.1 - p.2) p.1 = W₀ p.1 p.2 (1 - p.1 - p.2) := by
      rw [W₀_def, W₀_def]; ring
    rw [hs1]
  have e3 :
      baryExpect (fun μ₁ μ₂ μ₃ ↦ g (s * W₀ μ₁ μ₂ μ₃) * (μ₁ * μ₂)) = baryExpect T := by
    have h := baryExpect_cycle₂ T
    rw [← h]
    refine baryExpect_congr fun p _ ↦ ?_
    simp only [T]
    have hs2 : W₀ (1 - p.1 - p.2) p.1 p.2 = W₀ p.1 p.2 (1 - p.1 - p.2) := by
      rw [W₀_def, W₀_def]; ring
    rw [hs2]
  rw [e2, e3]
  change v₁ * baryExpect T + v₂ * baryExpect T + v₃ * baryExpect T = 0
  calc
    v₁ * baryExpect T + v₂ * baryExpect T + v₃ * baryExpect T
        = (v₁ + v₂ + v₃) * baryExpect T := by ring
    _ = 0 := by rw [hv_sum, zero_mul]

/-- Exact second moment `𝔼[W₀²] = 1 / 15`. -/
theorem baryExpect_W₀_pow_two : baryExpect (fun μ₁ μ₂ μ₃ ↦ W₀ μ₁ μ₂ μ₃ ^ 2) = 1 / 15 := by
  have h : baryExpect (fun μ₁ μ₂ μ₃ ↦ W₀ μ₁ μ₂ μ₃ ^ 2) =
      baryExpect (fun μ₁ μ₂ μ₃ ↦ symm3Pow 2 2 0 μ₁ μ₂ μ₃ + 2 * symm3Pow 2 1 1 μ₁ μ₂ μ₃) :=
    baryExpect_congr fun _ _ ↦ by simp only [W₀_def, symm3Pow]; ring
  rw [h]
  rw [baryExpect_add (integrable_symm3Pow 2 2 0)
    (integrableOn_stdSimplex2_of_continuous (by simp only [symm3Pow]; fun_prop)),
    baryExpect_const_mul, baryExpect_symm3Pow, baryExpect_symm3Pow]
  norm_num [Nat.factorial]

/-- Exact third moment `𝔼[W₀³] = 31 / 1680`. -/
theorem baryExpect_W₀_pow_three : baryExpect (fun μ₁ μ₂ μ₃ ↦ W₀ μ₁ μ₂ μ₃ ^ 3) = 31 / 1680 := by
  have h : baryExpect (fun μ₁ μ₂ μ₃ ↦ W₀ μ₁ μ₂ μ₃ ^ 3) =
      baryExpect (fun μ₁ μ₂ μ₃ ↦
        symm3Pow 3 3 0 μ₁ μ₂ μ₃ + 3 * symm6Pow 3 2 1 μ₁ μ₂ μ₃ + 6 * (μ₁ ^ 2 * μ₂ ^ 2 * μ₃ ^ 2)) :=
    baryExpect_congr fun _ _ ↦ by simp only [W₀_def, symm6Pow, symm3Pow]; ring
  rw [h]
  rw [baryExpect_add
      (integrableOn_stdSimplex2_of_continuous (by simp only [symm6Pow, symm3Pow]; fun_prop))
      (integrableOn_stdSimplex2_of_continuous (by fun_prop)),
    baryExpect_add (integrable_symm3Pow 3 3 0)
      (integrableOn_stdSimplex2_of_continuous (by simp only [symm6Pow, symm3Pow]; fun_prop)),
    baryExpect_const_mul, baryExpect_const_mul,
    baryExpect_symm3Pow, baryExpect_symm6Pow, baryExpect_monomial]
  norm_num [Nat.factorial]

/-- Exact fourth moment `𝔼[W₀⁴] = 11 / 2100`. -/
theorem baryExpect_W₀_pow_four : baryExpect (fun μ₁ μ₂ μ₃ ↦ W₀ μ₁ μ₂ μ₃ ^ 4) = 11 / 2100 := by
  have h : baryExpect (fun μ₁ μ₂ μ₃ ↦ W₀ μ₁ μ₂ μ₃ ^ 4) =
      baryExpect (fun μ₁ μ₂ μ₃ ↦
        symm3Pow 4 4 0 μ₁ μ₂ μ₃ + 4 * symm6Pow 4 3 1 μ₁ μ₂ μ₃ +
          (6 * symm3Pow 4 2 2 μ₁ μ₂ μ₃ + 12 * symm3Pow 3 3 2 μ₁ μ₂ μ₃)) :=
    baryExpect_congr fun _ _ ↦ by simp only [W₀_def, symm6Pow, symm3Pow]; ring
  rw [h]
  rw [baryExpect_add
      (integrableOn_stdSimplex2_of_continuous (by simp only [symm6Pow, symm3Pow]; fun_prop))
      (integrableOn_stdSimplex2_of_continuous (by simp only [symm3Pow]; fun_prop)),
    baryExpect_add (integrable_symm3Pow 4 4 0)
      (integrableOn_stdSimplex2_of_continuous (by simp only [symm6Pow, symm3Pow]; fun_prop)),
    baryExpect_add
      (integrableOn_stdSimplex2_of_continuous (by simp only [symm3Pow]; fun_prop))
      (integrableOn_stdSimplex2_of_continuous (by simp only [symm3Pow]; fun_prop)),
    baryExpect_const_mul, baryExpect_const_mul, baryExpect_const_mul,
    baryExpect_symm3Pow, baryExpect_symm6Pow, baryExpect_symm3Pow, baryExpect_symm3Pow]
  norm_num [Nat.factorial]

/-- Exact fifth moment `𝔼[W₀⁵] = 1 / 660`. -/
theorem baryExpect_W₀_pow_five : baryExpect (fun μ₁ μ₂ μ₃ ↦ W₀ μ₁ μ₂ μ₃ ^ 5) = 1 / 660 := by
  have h : baryExpect (fun μ₁ μ₂ μ₃ ↦ W₀ μ₁ μ₂ μ₃ ^ 5) =
      baryExpect (fun μ₁ μ₂ μ₃ ↦
        symm3Pow 5 5 0 μ₁ μ₂ μ₃ + 5 * symm6Pow 5 4 1 μ₁ μ₂ μ₃ +
          (10 * symm6Pow 5 3 2 μ₁ μ₂ μ₃ +
            (20 * symm3Pow 4 4 2 μ₁ μ₂ μ₃ + 30 * symm3Pow 4 3 3 μ₁ μ₂ μ₃))) :=
    baryExpect_congr fun _ _ ↦ by simp only [W₀_def, symm6Pow, symm3Pow]; ring
  rw [h]
  rw [baryExpect_add
      (integrableOn_stdSimplex2_of_continuous (by simp only [symm6Pow, symm3Pow]; fun_prop))
      (integrableOn_stdSimplex2_of_continuous (by simp only [symm6Pow, symm3Pow]; fun_prop)),
    baryExpect_add (integrable_symm3Pow 5 5 0)
      (integrableOn_stdSimplex2_of_continuous (by simp only [symm6Pow, symm3Pow]; fun_prop)),
    baryExpect_add
      (integrableOn_stdSimplex2_of_continuous (by simp only [symm6Pow, symm3Pow]; fun_prop))
      (integrableOn_stdSimplex2_of_continuous (by simp only [symm3Pow]; fun_prop)),
    baryExpect_add
      (integrableOn_stdSimplex2_of_continuous (by simp only [symm3Pow]; fun_prop))
      (integrableOn_stdSimplex2_of_continuous (by simp only [symm3Pow]; fun_prop)),
    baryExpect_const_mul, baryExpect_const_mul, baryExpect_const_mul, baryExpect_const_mul,
    baryExpect_symm3Pow, baryExpect_symm6Pow, baryExpect_symm6Pow,
    baryExpect_symm3Pow, baryExpect_symm3Pow]
  norm_num [Nat.factorial]

private lemma baryExpect_poly5 (c0 c1 c2 c3 c4 c5 : ℝ) :
    baryExpect (fun μ₁ μ₂ μ₃ ↦
      c0 + c1 * W₀ μ₁ μ₂ μ₃ + c2 * W₀ μ₁ μ₂ μ₃ ^ 2 + c3 * W₀ μ₁ μ₂ μ₃ ^ 3 +
        c4 * W₀ μ₁ μ₂ μ₃ ^ 4 + c5 * W₀ μ₁ μ₂ μ₃ ^ 5) =
      c0 + c1 * (1 / 4) + c2 * (1 / 15) + c3 * (31 / 1680) +
        c4 * (11 / 2100) + c5 * (1 / 660) := by
  rw [baryExpect_add
      (integrableOn_stdSimplex2_of_continuous (by fun_prop))
      (integrableOn_stdSimplex2_of_continuous (by fun_prop)),
    baryExpect_add
      (integrableOn_stdSimplex2_of_continuous (by fun_prop))
      (integrableOn_stdSimplex2_of_continuous (by fun_prop)),
    baryExpect_add
      (integrableOn_stdSimplex2_of_continuous (by fun_prop))
      (integrableOn_stdSimplex2_of_continuous (by fun_prop)),
    baryExpect_add
      (integrableOn_stdSimplex2_of_continuous (by fun_prop))
      (integrableOn_stdSimplex2_of_continuous (by fun_prop)),
    baryExpect_add
      (integrableOn_stdSimplex2_of_continuous (by fun_prop))
      (integrableOn_stdSimplex2_of_continuous (by fun_prop)),
    baryExpect_const, baryExpect_const_mul, baryExpect_const_mul, baryExpect_const_mul,
    baryExpect_const_mul, baryExpect_const_mul,
    baryExpect_W₀, baryExpect_W₀_pow_two, baryExpect_W₀_pow_three,
    baryExpect_W₀_pow_four, baryExpect_W₀_pow_five]

/-- First moment of `Q = 1 / 3 - W₀`: `𝔼[Q] = 1 / 12`. -/
theorem baryExpect_Q_pow_one :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ 1) = 1 / 12 := by
  have h : baryExpect (fun μ₁ μ₂ μ₃ ↦ (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ 1) =
      baryExpect (fun μ₁ μ₂ μ₃ ↦
        (1 / 3 : ℝ) + (-1) * W₀ μ₁ μ₂ μ₃ + 0 * W₀ μ₁ μ₂ μ₃ ^ 2 + 0 * W₀ μ₁ μ₂ μ₃ ^ 3 +
          0 * W₀ μ₁ μ₂ μ₃ ^ 4 + 0 * W₀ μ₁ μ₂ μ₃ ^ 5) :=
    baryExpect_congr fun _ _ ↦ by ring
  rw [h, baryExpect_poly5]
  norm_num

/-- Second moment of `Q = 1 / 3 - W₀`: `𝔼[Q²] = 1 / 90`. -/
theorem baryExpect_Q_pow_two :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ 2) = 1 / 90 := by
  have h : baryExpect (fun μ₁ μ₂ μ₃ ↦ (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ 2) =
      baryExpect (fun μ₁ μ₂ μ₃ ↦
        (1 / 9 : ℝ) + (-2 / 3) * W₀ μ₁ μ₂ μ₃ + 1 * W₀ μ₁ μ₂ μ₃ ^ 2 + 0 * W₀ μ₁ μ₂ μ₃ ^ 3 +
          0 * W₀ μ₁ μ₂ μ₃ ^ 4 + 0 * W₀ μ₁ μ₂ μ₃ ^ 5) :=
    baryExpect_congr fun _ _ ↦ by ring
  rw [h, baryExpect_poly5]
  norm_num

/-- Third moment of `Q = 1 / 3 - W₀`: `𝔼[Q³] = 29 / 15120`. -/
theorem baryExpect_Q_pow_three :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ 3) = 29 / 15120 := by
  have h : baryExpect (fun μ₁ μ₂ μ₃ ↦ (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ 3) =
      baryExpect (fun μ₁ μ₂ μ₃ ↦
        (1 / 27 : ℝ) + (-1 / 3) * W₀ μ₁ μ₂ μ₃ + 1 * W₀ μ₁ μ₂ μ₃ ^ 2 + (-1) * W₀ μ₁ μ₂ μ₃ ^ 3 +
          0 * W₀ μ₁ μ₂ μ₃ ^ 4 + 0 * W₀ μ₁ μ₂ μ₃ ^ 5) :=
    baryExpect_congr fun _ _ ↦ by ring
  rw [h, baryExpect_poly5]
  norm_num

/-- Fourth moment of `Q = 1 / 3 - W₀`: `𝔼[Q⁴] = 11 / 28350`. -/
theorem baryExpect_Q_pow_four :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ 4) = 11 / 28350 := by
  have h : baryExpect (fun μ₁ μ₂ μ₃ ↦ (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ 4) =
      baryExpect (fun μ₁ μ₂ μ₃ ↦
        (1 / 81 : ℝ) + (-4 / 27) * W₀ μ₁ μ₂ μ₃ + (2 / 3) * W₀ μ₁ μ₂ μ₃ ^ 2 +
          (-4 / 3) * W₀ μ₁ μ₂ μ₃ ^ 3 + 1 * W₀ μ₁ μ₂ μ₃ ^ 4 + 0 * W₀ μ₁ μ₂ μ₃ ^ 5) :=
    baryExpect_congr fun _ _ ↦ by ring
  rw [h, baryExpect_poly5]
  norm_num

/-- Fifth moment of `Q = 1 / 3 - W₀`: `𝔼[Q⁵] = 13 / 149688`. -/
theorem baryExpect_Q_pow_five :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ 5) = 13 / 149688 := by
  have h : baryExpect (fun μ₁ μ₂ μ₃ ↦ (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ 5) =
      baryExpect (fun μ₁ μ₂ μ₃ ↦
        (1 / 243 : ℝ) + (-5 / 81) * W₀ μ₁ μ₂ μ₃ + (10 / 27) * W₀ μ₁ μ₂ μ₃ ^ 2 +
          (-10 / 9) * W₀ μ₁ μ₂ μ₃ ^ 3 + (5 / 3) * W₀ μ₁ μ₂ μ₃ ^ 4 + (-1) * W₀ μ₁ μ₂ μ₃ ^ 5) :=
    baryExpect_congr fun _ _ ↦ by ring
  rw [h, baryExpect_poly5]
  norm_num

end Papers.arxiv_2610_13964

