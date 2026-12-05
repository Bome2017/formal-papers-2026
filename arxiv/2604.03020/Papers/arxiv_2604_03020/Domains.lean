/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Cheng, Lili Ju, Zhonghua Qiao, Xiaoping
   Zhang, "Generalized Transferable Neural Networks for Steady-State Partial Differential
   Equations", arXiv:2604.03020v1, https://arxiv.org/abs/2604.03020v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Experimental Computational Domains and Ball-Coverage Geometry

This module defines the seven 2D and 3D computational domains `Ω₁, ..., Ω₇` used in the
numerical experiments of `arXiv:2604.03020` (Section 4), together with their boundary
parameterizations, topological nonemptiness, and enclosing-ball coverage properties.

## Main declarations

- **2D unit and shifted squares**: `Papers.arxiv_2604_03020.unitSquareDomain`,
  `Papers.arxiv_2604_03020.shiftedSquareDomain`,
  `Papers.arxiv_2604_03020.unitSquareDomain_subset_ball`,
  `Papers.arxiv_2604_03020.shiftedSquareDomain_subset_ball`,
  `Papers.arxiv_2604_03020.not_shiftedSquareDomain_subset_ball_paper`.
- **2D kite-shaped domain**: `Papers.arxiv_2604_03020.kitePhi`,
  `Papers.arxiv_2604_03020.kiteDomain`, `Papers.arxiv_2604_03020.kiteBoundary`,
  `Papers.arxiv_2604_03020.kitePhi_cos_sin`,
  `Papers.arxiv_2604_03020.frontier_kiteDomain_eq`,
  `Papers.arxiv_2604_03020.not_kiteDomain_subset_ball_paper`,
  `Papers.arxiv_2604_03020.kiteDomain_subset_ball`.
- **2D flower-shaped domain**: `Papers.arxiv_2604_03020.flowerRadius`,
  `Papers.arxiv_2604_03020.flowerRadius_mem_Icc`, `Papers.arxiv_2604_03020.flowerDomain`,
  `Papers.arxiv_2604_03020.flowerBoundary`,
  `Papers.arxiv_2604_03020.norm_eq_flowerRadius_of_mem_flowerBoundary`,
  `Papers.arxiv_2604_03020.flowerDomain_subset_ball`.
- **2D L-shaped and 3D ball/box domains**: `Papers.arxiv_2604_03020.lShapedDomain`,
  `Papers.arxiv_2604_03020.lShapedDomain_subset_ball`, `Papers.arxiv_2604_03020.ball3Domain`,
  `Papers.arxiv_2604_03020.ball3Domain_subset_ball`, `Papers.arxiv_2604_03020.box3Domain`,
  `Papers.arxiv_2604_03020.not_box3Domain_subset_ball_paper`,
  `Papers.arxiv_2604_03020.box3Domain_subset_ball`.

## Source correspondence

`GTransNet.tex` (`arXiv:2604.03020v1`, Section 4):
- `Ω₁, ..., Ω₇` definitions: `unitSquareDomain`, `shiftedSquareDomain`, `kiteDomain`,
  `kiteBoundary`, `flowerDomain`, `flowerBoundary`, `lShapedDomain`, `ball3Domain`, `box3Domain`.
- Enclosing ball coverage `Ω_i ⊂ B_R(x_c)`: `unitSquareDomain_subset_ball`,
  `shiftedSquareDomain_subset_ball`, `kiteDomain_subset_ball`, `flowerDomain_subset_ball`,
  `lShapedDomain_subset_ball`, `ball3Domain_subset_ball`, `box3Domain_subset_ball`.

## Formalization notes

In Section 4 of `arXiv:2604.03020`, the enclosing balls `B_{0.8}(x_c)` stated for `Ω₂`
(centered at `(5.5, 6.5)` instead of `(4.5, 7.5)`), `Ω₃` (centered at `(0, 0)` with `R = 0.8`,
whereas `max_{p ∈ Ω₃} ‖p‖ = √0.6523... > 0.8`), and `Ω₇` (centered at `(0.5, 0.5, 0.5)` with
`R = 0.8 < √3 / 2`) do not contain those domains; see
`not_shiftedSquareDomain_subset_ball_paper`, `not_kiteDomain_subset_ball_paper`, and
`not_box3Domain_subset_ball_paper` alongside the sharp inclusions.
-/

@[expose] public section

namespace Papers.arxiv_2604_03020

noncomputable section

/-- `Ω₁ = (0, 1) × (0, 1)` in `ℝ²`. -/
def unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 1}

@[simp, grind =]
lemma mem_unitSquareDomain_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ unitSquareDomain ↔ p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 1 :=
  Iff.rfl

theorem nonempty_unitSquareDomain : unitSquareDomain.Nonempty := by
  refine ⟨WithLp.toLp 2 ![0.5, 0.5], ?_⟩
  simp only [mem_unitSquareDomain_iff, Set.mem_Ioo]
  norm_num

/-- `Ω₁ ⊂ B_{0.8}((0.5, 0.5))`. -/
theorem unitSquareDomain_subset_ball :
    unitSquareDomain ⊆ Metric.ball (WithLp.toLp 2 ![0.5, 0.5]) 0.8 := by
  intro p hp
  rw [mem_unitSquareDomain_iff, Set.mem_Ioo, Set.mem_Ioo] at hp
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖p - WithLp.toLp 2 ![0.5, 0.5]‖ ^ 2 < (0.8 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  nlinarith [norm_nonneg (p - WithLp.toLp 2 ![0.5, 0.5])]

/-- `Ω₂ = (4, 5) × (7, 8)` in `ℝ²`. -/
def shiftedSquareDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Ioo 4 5 ∧ p 1 ∈ Set.Ioo 7 8}

@[simp, grind =]
lemma mem_shiftedSquareDomain_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ shiftedSquareDomain ↔ p 0 ∈ Set.Ioo 4 5 ∧ p 1 ∈ Set.Ioo 7 8 :=
  Iff.rfl

theorem nonempty_shiftedSquareDomain : shiftedSquareDomain.Nonempty := by
  refine ⟨WithLp.toLp 2 ![4.5, 7.5], ?_⟩
  simp only [mem_shiftedSquareDomain_iff, Set.mem_Ioo]
  norm_num

/-- Sharp coverage `Ω₂ ⊂ B_{0.8}((4.5, 7.5))` around the geometric center `(4.5, 7.5)` of `Ω₂`. -/
theorem shiftedSquareDomain_subset_ball :
    shiftedSquareDomain ⊆ Metric.ball (WithLp.toLp 2 ![4.5, 7.5]) 0.8 := by
  intro p hp
  rw [mem_shiftedSquareDomain_iff, Set.mem_Ioo, Set.mem_Ioo] at hp
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖p - WithLp.toLp 2 ![4.5, 7.5]‖ ^ 2 < (0.8 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  nlinarith [norm_nonneg (p - WithLp.toLp 2 ![4.5, 7.5])]

/-- Counterexample to the stated Section 4 center `(5.5, 6.5)` with `R = 0.8` for `Ω₂`: the
midpoint `(4.5, 7.5) ∈ Ω₂` lies at distance `√2 > 0.8` from `(5.5, 6.5)`. -/
theorem not_shiftedSquareDomain_subset_ball_paper :
    ¬ shiftedSquareDomain ⊆ Metric.ball (WithLp.toLp 2 ![5.5, 6.5]) 0.8 := by
  intro hsub
  have hmem : WithLp.toLp 2 ![4.5, 7.5] ∈ shiftedSquareDomain := by
    simp only [mem_shiftedSquareDomain_iff, Set.mem_Ioo]
    norm_num
  have hball := hsub hmem
  rw [Metric.mem_ball, dist_eq_norm] at hball
  have hsq : (0.8 : ℝ) ^ 2 < ‖(WithLp.toLp 2 ![4.5, 7.5] : EuclideanSpace ℝ (Fin 2)) -
      WithLp.toLp 2 ![5.5, 6.5]‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    norm_num
  nlinarith [norm_nonneg ((WithLp.toLp 2 ![4.5, 7.5] : EuclideanSpace ℝ (Fin 2)) -
    WithLp.toLp 2 ![5.5, 6.5])]

/-- Explicit global polynomial homeomorphism `Φ(u, v) = (0.5 u - 0.6 v² + 0.1, 0.6 v)` mapping
the open unit disk onto the kite-shaped domain `Ω₃` and the unit circle onto `∂Ω₃`. -/
def kitePhi : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun q := WithLp.toLp 2 ![0.5 * q 0 - 0.6 * (q 1) ^ 2 + 0.1, 0.6 * q 1]
  invFun p := WithLp.toLp 2 ![2 * (p 0 + (5 / 3) * (p 1) ^ 2 - 0.1), (5 / 3) * p 1]
  left_inv q := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv p := by
    ext i
    fin_cases i <;> simp <;> ring
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).sub
        (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).pow 2))).add continuous_const
    · exact continuous_const.mul (PiLp.continuous_apply 2 _ 1)
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const.mul (((PiLp.continuous_apply 2 _ 0).add
        (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).pow 2))).sub continuous_const)
    · exact continuous_const.mul (PiLp.continuous_apply 2 _ 1)

@[simp]
lemma kitePhi_apply_zero (q : EuclideanSpace ℝ (Fin 2)) :
    kitePhi q 0 = 0.5 * q 0 - 0.6 * (q 1) ^ 2 + 0.1 :=
  rfl

@[simp]
lemma kitePhi_apply_one (q : EuclideanSpace ℝ (Fin 2)) :
    kitePhi q 1 = 0.6 * q 1 :=
  rfl

@[simp]
lemma kitePhi_symm_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    kitePhi.symm p 0 = 2 * (p 0 + (5 / 3) * (p 1) ^ 2 - 0.1) :=
  rfl

@[simp]
lemma kitePhi_symm_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    kitePhi.symm p 1 = (5 / 3) * p 1 :=
  rfl

/-- Kite-shaped domain `Ω₃` enclosed by the smooth curve
`(0.5 cos θ + 0.3 cos(2θ) - 0.2, 0.6 sin θ)`. -/
def kiteDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  kitePhi '' Metric.ball 0 1

/-- Parameterized boundary `∂Ω₃` of the kite-shaped domain. -/
def kiteBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ θ : ℝ, p 0 = 0.5 * Real.cos θ + 0.3 * Real.cos (2 * θ) - 0.2 ∧
    p 1 = 0.6 * Real.sin θ}

@[simp, grind =]
lemma mem_kiteDomain_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ kiteDomain ↔
      (2 * (p 0 + (5 / 3) * (p 1) ^ 2 - 0.1)) ^ 2 + ((5 / 3) * p 1) ^ 2 < 1 := by
  have hmem : p ∈ kiteDomain ↔ kitePhi.symm p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [kiteDomain, Set.mem_image]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ by subst hqp; simpa using hq,
      fun h ↦ ⟨kitePhi.symm p, h, by simp⟩⟩
  rw [hmem, Metric.mem_ball, dist_zero_right, ← sq_lt_one_iff₀ (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, kitePhi_symm_apply_zero, kitePhi_symm_apply_one]

theorem nonempty_kiteDomain : kiteDomain.Nonempty := by
  refine ⟨kitePhi 0, Set.mem_image_of_mem _ (Metric.mem_ball_self zero_lt_one)⟩

/-- `kitePhi` carries `(cos θ, sin θ)` directly to the kite boundary parameterization. -/
theorem kitePhi_cos_sin (θ : ℝ) :
    kitePhi (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) =
      WithLp.toLp 2 ![0.5 * Real.cos θ + 0.3 * Real.cos (2 * θ) - 0.2, 0.6 * Real.sin θ] := by
  ext i
  fin_cases i
  · change 0.5 * Real.cos θ - 0.6 * Real.sin θ ^ 2 + 0.1 =
      0.5 * Real.cos θ + 0.3 * Real.cos (2 * θ) - 0.2
    rw [Real.cos_two_mul]
    linear_combination -0.6 * Real.sin_sq_add_cos_sq θ
  · rfl

/-- `frontier kiteDomain = kiteBoundary`. -/
theorem frontier_kiteDomain_eq : frontier kiteDomain = kiteBoundary := by
  have hfront :
      frontier kiteDomain = kitePhi '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [kiteDomain, ← kitePhi.image_frontier,
      frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
  rw [hfront]
  ext p
  simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, kiteBoundary, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq2 : q 0 ^ 2 + q 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) hq
      simpa only [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
        sq_abs] using this
    set z : ℂ := (q 0 : ℂ) + (q 1 : ℂ) * Complex.I
    have hznorm : ‖z‖ = 1 := by
      have hz2 : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simpa [z, ← sq] using hq2
      nlinarith [norm_nonneg z]
    have hzne : z ≠ 0 := norm_pos_iff.mp (by rw [hznorm]; exact one_pos)
    refine ⟨Complex.arg z, ?_, ?_⟩
    · have hcos : Real.cos (Complex.arg z) = q 0 := by
        simpa [z, hznorm] using Complex.cos_arg hzne
      have hsin : Real.sin (Complex.arg z) = q 1 := by
        simpa [z, hznorm] using Complex.sin_arg z
      change 0.5 * q 0 - 0.6 * q 1 ^ 2 + 0.1 =
        0.5 * Real.cos (Complex.arg z) + 0.3 * Real.cos (2 * Complex.arg z) - 0.2
      rw [Real.cos_two_mul, hcos]
      have hcs := Real.cos_sq_add_sin_sq (Complex.arg z)
      rw [hcos, hsin] at hcs
      nlinarith
    · have hsin : Real.sin (Complex.arg z) = q 1 := by
        simpa [z, hznorm] using Complex.sin_arg z
      change 0.6 * q 1 = 0.6 * Real.sin (Complex.arg z)
      rw [hsin]
  · rintro ⟨θ, h0, h1⟩
    refine ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], ?_, ?_⟩
    · have hsq : ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])]
    · ext i
      fin_cases i
      · rw [kitePhi_cos_sin]; simpa using h0.symm
      · rw [kitePhi_cos_sin]; simpa using h1.symm

/-- Counterexample showing `Ω₃` is not contained in `B_{0.8}(0)`: `kitePhi (-0.45, 0.89) ∈ Ω₃`
has squared Euclidean norm `0.6454680676 > 0.64 = 0.8²`. -/
theorem not_kiteDomain_subset_ball_paper :
    ¬ kiteDomain ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 0.8 := by
  intro hsub
  set q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-0.45, 0.89]
  have hq : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖q‖ ^ 2 < 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg q]
  have hball := hsub (Set.mem_image_of_mem kitePhi hq)
  rw [Metric.mem_ball, dist_zero_right] at hball
  have hsq : (0.8 : ℝ) ^ 2 < ‖kitePhi q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [kitePhi_apply_zero, kitePhi_apply_one, q, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    norm_num
  nlinarith [norm_nonneg (kitePhi q)]

/-- Enclosing ball coverage `Ω₃ ⊂ B_1(0)` (repairing `R = 0.8 < √0.6454...`). -/
theorem kiteDomain_subset_ball :
    kiteDomain ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rintro _ ⟨q, hq, rfl⟩
  rw [Metric.mem_ball, dist_zero_right] at hq ⊢
  have hq2 : q 0 ^ 2 + q 1 ^ 2 < 1 := by
    have : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at this
  have hsq : ‖kitePhi q‖ ^ 2 < (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [kitePhi_apply_zero, kitePhi_apply_one, Real.norm_eq_abs, sq_abs]
    have hy4 : (q 1) ^ 4 ≤ (q 1) ^ 2 := by
      have hy2 : (q 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q 0)]
      nlinarith [sq_nonneg (q 1)]
    have hcross : -0.6 * q 0 * (q 1) ^ 2 ≤ 0.3 * (q 0) ^ 2 + 0.3 * (q 1) ^ 4 := by
      nlinarith [sq_nonneg (q 0 + (q 1) ^ 2)]
    nlinarith [sq_nonneg (q 0 - 1 / 7)]
  nlinarith [norm_nonneg (kitePhi q)]

/-- Radial boundary profile `0.5 - 0.1 cos(6θ)` of the flower-shape domain `Ω₄`, expressed
algebraically using the sixth power of the unit direction in `ℂ`. -/
def flowerRadius (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if p = 0 then 0.5
  else 0.5 - 0.1 * (((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) ^ 6).re / ‖p‖ ^ 6

lemma flowerRadius_zero : flowerRadius 0 = 0.5 := by
  simp [flowerRadius]

lemma flowerRadius_of_ne_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    flowerRadius p =
      0.5 - 0.1 * (((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) ^ 6).re / ‖p‖ ^ 6 := by
  simp [flowerRadius, hp]

/-- Polar boundary profile of `flowerRadius` satisfies `0.4 ≤ flowerRadius p ≤ 0.6` everywhere. -/
theorem flowerRadius_mem_Icc (p : EuclideanSpace ℝ (Fin 2)) :
    flowerRadius p ∈ Set.Icc (0.4 : ℝ) 0.6 := by
  by_cases hp : p = 0
  · subst hp; rw [flowerRadius_zero]; norm_num
  · rw [flowerRadius_of_ne_zero hp]
    set z : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
    have hz_norm : ‖z‖ = ‖p‖ := by
      have hz2 : ‖z‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm]
        simp [z, Complex.normSq_apply, ← sq]
      nlinarith [norm_nonneg z, norm_nonneg p]
    have hp6 : 0 < ‖p‖ ^ 6 := pow_pos (norm_pos_iff.mpr hp) 6
    have hre : |((z ^ 6).re)| ≤ ‖p‖ ^ 6 := by
      calc |((z ^ 6).re)| ≤ ‖z ^ 6‖ := Complex.abs_re_le_norm (z ^ 6)
        _ = ‖z‖ ^ 6 := norm_pow z 6
        _ = ‖p‖ ^ 6 := by rw [hz_norm]
    have hquot : |(z ^ 6).re / ‖p‖ ^ 6| ≤ 1 := by
      rw [abs_div, abs_of_pos hp6, div_le_one hp6]
      exact hre
    have hbd := abs_le.mp hquot
    have hmul : 0.1 * (z ^ 6).re / ‖p‖ ^ 6 = 0.1 * ((z ^ 6).re / ‖p‖ ^ 6) := by ring
    rw [Set.mem_Icc, hmul]
    constructor <;> linarith

/-- Flower-shaped domain `Ω₄ = {p | ‖p‖ < flowerRadius p}` in `ℝ²`. -/
def flowerDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ‖p‖ < flowerRadius p}

/-- Parameterized boundary `∂Ω₄` of the flower-shaped domain. -/
def flowerBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ θ : ℝ, p 0 = (0.5 - 0.1 * Real.cos (6 * θ)) * Real.cos θ ∧
    p 1 = (0.5 - 0.1 * Real.cos (6 * θ)) * Real.sin θ}

@[simp, grind =]
lemma mem_flowerDomain_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ flowerDomain ↔ ‖p‖ < flowerRadius p :=
  Iff.rfl

theorem nonempty_flowerDomain : flowerDomain.Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_flowerDomain_iff, norm_zero, flowerRadius_zero]
  norm_num

/-- `Ω₄ ⊂ B_{0.8}((0, 0))`. -/
theorem flowerDomain_subset_ball :
    flowerDomain ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 0.8 := by
  intro p hp
  rw [Metric.mem_ball, dist_zero_right]
  have hrad := (flowerRadius_mem_Icc p).2
  linarith [mem_flowerDomain_iff p |>.mp hp]

/-- Every point on `flowerBoundary` has norm equal to `flowerRadius p`. -/
theorem norm_eq_flowerRadius_of_mem_flowerBoundary {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ flowerBoundary) : ‖p‖ = flowerRadius p := by
  obtain ⟨θ, h0, h1⟩ := hp
  set r : ℝ := 0.5 - 0.1 * Real.cos (6 * θ)
  have hrpos : 0 < r := by
    have := Real.cos_le_one (6 * θ)
    have := Real.neg_one_le_cos (6 * θ)
    dsimp [r]; linarith
  have hnorm : ‖p‖ = r := by
    have hp2 : ‖p‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [h0, h1, Real.norm_eq_abs, sq_abs]
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    nlinarith [norm_nonneg p]
  have hpne : p ≠ 0 := fun h ↦ hrpos.ne' (by simpa [h] using hnorm.symm)
  rw [hnorm, flowerRadius_of_ne_zero hpne, hnorm]
  have hz : ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) ^ 6 =
      (r : ℂ) ^ 6 * Complex.exp (((6 * θ : ℝ) : ℂ) * Complex.I) := by
    have hdir : (p 0 : ℂ) + (p 1 : ℂ) * Complex.I =
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [h0, h1, Complex.exp_mul_I]
      push_cast
      ring
    rw [hdir, mul_pow, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [hz]
  have hce : Complex.exp (((6 * θ : ℝ) : ℂ) * Complex.I) =
      (Real.cos (6 * θ) : ℂ) + (Real.sin (6 * θ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hre : ((r : ℂ) ^ 6 * Complex.exp (((6 * θ : ℝ) : ℂ) * Complex.I)).re =
      r ^ 6 * Real.cos (6 * θ) := by
    rw [hce, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hre]
  have hr6 : r ^ 6 ≠ 0 := pow_ne_zero 6 hrpos.ne'
  calc r = 0.5 - 0.1 * Real.cos (6 * θ) := rfl
    _ = 0.5 - 0.1 * (r ^ 6 * Real.cos (6 * θ)) / r ^ 6 := by field_simp [hr6]

/-- L-shaped domain `Ω₅ = (0, 1)² \ [0.5, 1]²` in `ℝ²`. -/
def lShapedDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p ∈ unitSquareDomain ∧ ¬ (0.5 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0.5 ≤ p 1 ∧ p 1 ≤ 1)}

@[simp, grind =]
lemma mem_lShapedDomain_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ lShapedDomain ↔
      (p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 1) ∧
        ¬ (0.5 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0.5 ≤ p 1 ∧ p 1 ≤ 1) :=
  Iff.rfl

theorem nonempty_lShapedDomain : lShapedDomain.Nonempty := by
  refine ⟨WithLp.toLp 2 ![0.25, 0.25], ?_⟩
  simp only [mem_lShapedDomain_iff, Set.mem_Ioo]
  norm_num

/-- `Ω₅ ⊂ B_{0.8}((0.5, 0.5))`. -/
theorem lShapedDomain_subset_ball :
    lShapedDomain ⊆ Metric.ball (WithLp.toLp 2 ![0.5, 0.5]) 0.8 := fun _ hp ↦
  unitSquareDomain_subset_ball hp.1

/-- 3D ball domain `Ω₆ = {p ∈ ℝ³ | ‖p‖ < 0.5}`. -/
def ball3Domain : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.ball 0 0.5

@[simp, grind =]
lemma mem_ball3Domain_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ ball3Domain ↔ ‖p‖ < 0.5 := by
  rw [ball3Domain, Metric.mem_ball, dist_zero_right]

theorem nonempty_ball3Domain : ball3Domain.Nonempty :=
  ⟨0, by simp [ball3Domain]; norm_num⟩

/-- `Ω₆ ⊂ B_{0.8}((0, 0, 0))`. -/
theorem ball3Domain_subset_ball :
    ball3Domain ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 0.8 := by
  intro p hp
  rw [mem_ball3Domain_iff] at hp
  rw [Metric.mem_ball, dist_zero_right]
  linarith

/-- 3D unit box domain `Ω₇ = (0, 1)³` in `ℝ³`. -/
def box3Domain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ i : Fin 3, p i ∈ Set.Ioo 0 1}

@[simp, grind =]
lemma mem_box3Domain_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ box3Domain ↔ ∀ i : Fin 3, p i ∈ Set.Ioo 0 1 :=
  Iff.rfl

theorem nonempty_box3Domain : box3Domain.Nonempty := by
  refine ⟨WithLp.toLp 2 ![0.5, 0.5, 0.5], ?_⟩
  intro i
  fin_cases i <;> simp <;> norm_num

/-- Counterexample showing `Ω₇` is not contained in `B_{0.8}((0.5, 0.5, 0.5))`: the corner-near
point `(0.99, 0.99, 0.99) ∈ Ω₇` has squared distance `3 * 0.49² = 0.7203 > 0.64 = 0.8²`. -/
theorem not_box3Domain_subset_ball_paper :
    ¬ box3Domain ⊆ Metric.ball (WithLp.toLp 2 ![0.5, 0.5, 0.5]) 0.8 := by
  intro hsub
  set p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0.99, 0.99, 0.99]
  have hp : p ∈ box3Domain := by
    intro i
    fin_cases i <;> simp [p] <;> norm_num
  have hball := hsub hp
  rw [Metric.mem_ball, dist_eq_norm] at hball
  have hsq : (0.8 : ℝ) ^ 2 < ‖p - WithLp.toLp 2 ![0.5, 0.5, 0.5]‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [p, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Real.norm_eq_abs, sq_abs]
    norm_num
  nlinarith [norm_nonneg (p - WithLp.toLp 2 ![0.5, 0.5, 0.5])]

/-- Sharp ball coverage `Ω₇ ⊂ B_{0.9}((0.5, 0.5, 0.5))` (`√3 / 2 < 0.9`). -/
theorem box3Domain_subset_ball :
    box3Domain ⊆ Metric.ball (WithLp.toLp 2 ![0.5, 0.5, 0.5]) 0.9 := by
  intro p hp
  rw [mem_box3Domain_iff] at hp
  rw [Metric.mem_ball, dist_eq_norm]
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  rw [Set.mem_Ioo] at h0 h1 h2
  have hsq : ‖p - WithLp.toLp 2 ![0.5, 0.5, 0.5]‖ ^ 2 < (0.9 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    change (p 0 - 0.5) ^ 2 + (p 1 - 0.5) ^ 2 + (p 2 - 0.5) ^ 2 < (0.9 : ℝ) ^ 2
    nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  nlinarith [norm_nonneg (p - WithLp.toLp 2 ![0.5, 0.5, 0.5])]

end

end Papers.arxiv_2604_03020
