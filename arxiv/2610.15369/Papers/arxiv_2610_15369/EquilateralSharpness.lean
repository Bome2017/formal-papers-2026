module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rintaro Okahara, Kei Kobayashi, "Three
   Homoscedastic Gaussian Components Have at Most Four Modes", arXiv:2610.15369,
   https://arxiv.org/abs/2610.15369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15369.WhiteningGeometry

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Equilateral Four-Mode Sharpness and Separated Three-Mode Lower Bounds

Exact sharp constructions for Rintaro Okahara and Kei Kobayashi, *Three Homoscedastic Gaussian
Components Have at Most Four Modes* (`arXiv:2610.15369`,
`Four_Modes_arXiv_HTMLfix.tex`), proving tightness of the mode-count
upper bounds in all four Euclidean triangle classes:

* **Rational bounds on $\log 2$**: strict bounds $2 / 3 < \log 2 < 3 / 4$ certifying the Hessian
  eigenvalue signs of the sharp equilateral mixture without numerical approximation.
* **Sharp four-mode equilateral mixture**: `equilateralMixture` with circumradius
  $R = \sqrt{\frac{8}{3}\log 2}$, `equilateralRotation` invariance, mode height $2^{-4/3} / (2\pi)$
  at $0$ and $\mu_i / 2$, saddle height $2^{-3/4} / (3\pi)$ at $\mu_i / 4$, quadratic expansions,
  stationarity (`fderiv = 0`), strict local maxima at $0$ and $\mu_i / 2$, saddles at $\mu_i / 4$,
  `equilateralModeFinset`, and whitening transport to arbitrary $S \succ 0$ on $\mathbb{R}^2$.
* **Separated three-mode lower bounds**: unit-ball maximum separation for planar means with
  pairwise distances at least $10$, and witnesses `obtuseSeparatedMeans`, `rightSeparatedMeans`,
  and `collinearSeparatedMeans` realizing three modes in obtuse, right, and collinear classes.

## Main declarations

* `Papers.arxiv_2610_15369.two_div_three_lt_log_two`,
  `Papers.arxiv_2610_15369.log_two_lt_three_div_four`,
  `Papers.arxiv_2610_15369.equilateralRadius`, `Papers.arxiv_2610_15369.equilateralMeans`,
  `Papers.arxiv_2610_15369.uniformThreeWeights`,
  `Papers.arxiv_2610_15369.isAcuteTriangle_equilateralMeans`,
  `Papers.arxiv_2610_15369.equilateralMixture`, `Papers.arxiv_2610_15369.equilateralRotation`,
  `Papers.arxiv_2610_15369.equilateralMixture_zero`,
  `Papers.arxiv_2610_15369.equilateralMixture_half_mean`,
  `Papers.arxiv_2610_15369.equilateralMixture_quarter_mean`.
* `Papers.arxiv_2610_15369.abs_equilateralMixture_sub_quadratic_zero_le`,
  `Papers.arxiv_2610_15369.abs_equilateralMixture_sub_quadratic_half_mean_zero_le`,
  `Papers.arxiv_2610_15369.abs_equilateralMixture_sub_quadratic_quarter_mean_zero_le`,
  `Papers.arxiv_2610_15369.fderiv_equilateralMixture_zero`,
  `Papers.arxiv_2610_15369.fderiv_equilateralMixture_half_mean`,
  `Papers.arxiv_2610_15369.fderiv_equilateralMixture_quarter_mean`,
  `Papers.arxiv_2610_15369.isStrictLocalMax_equilateralMixture_zero`,
  `Papers.arxiv_2610_15369.isStrictLocalMax_equilateralMixture_half_mean`,
  `Papers.arxiv_2610_15369.not_isLocalExtr_equilateralMixture_quarter_mean`,
  `Papers.arxiv_2610_15369.equilateralFourModes`,
  `Papers.arxiv_2610_15369.equilateralModeFinset`,
  `Papers.arxiv_2610_15369.four_le_ncard_modes_equilateralMixture`,
  `Papers.arxiv_2610_15369.exists_finset_card_four_subset_modes_equilateral_whitened`,
  `Papers.arxiv_2610_15369.four_le_ncard_modes_equilateral_whitened`.
* `Papers.arxiv_2610_15369.exp_sphere_bound_lt_one_div_six_pi`,
  `Papers.arxiv_2610_15369.one_div_six_pi_le_homoscedasticThreeMixture_mean`,
  `Papers.arxiv_2610_15369.homoscedasticThreeMixture_le_of_mem_sphere`,
  `Papers.arxiv_2610_15369.pairwise_disjoint_unit_ball_of_separated`,
  `Papers.arxiv_2610_15369.exists_mem_ball_mem_modes_of_separated`,
  `Papers.arxiv_2610_15369.exists_finset_card_three_subset_modes_of_separated`,
  `Papers.arxiv_2610_15369.exists_finset_card_three_subset_modes_whitened_of_separated`,
  `Papers.arxiv_2610_15369.three_le_ncard_modes_of_separated`,
  `Papers.arxiv_2610_15369.obtuseSeparatedMeans`,
  `Papers.arxiv_2610_15369.rightSeparatedMeans`,
  `Papers.arxiv_2610_15369.collinearSeparatedMeans`,
  `Papers.arxiv_2610_15369.isObtuseTriangle_obtuseSeparatedMeans`,
  `Papers.arxiv_2610_15369.isRightTriangle_rightSeparatedMeans`,
  `Papers.arxiv_2610_15369.collinear_collinearSeparatedMeans`,
  `Papers.arxiv_2610_15369.three_le_ncard_modes_obtuse_whitened`,
  `Papers.arxiv_2610_15369.three_le_ncard_modes_right_whitened`,
  `Papers.arxiv_2610_15369.three_le_ncard_modes_collinear_whitened`.

## Source correspondence

* Section 5 `\label{sec:sharpness}` (lines 781–793) and Appendix E `\label{app:example}` (lines
  1820–1884): `Papers.arxiv_2610_15369.two_div_three_lt_log_two`,
  `Papers.arxiv_2610_15369.log_two_lt_three_div_four`,
  `Papers.arxiv_2610_15369.equilateralRadius`,
  `Papers.arxiv_2610_15369.equilateralMeans`, `Papers.arxiv_2610_15369.equilateralMixture`,
  `Papers.arxiv_2610_15369.equilateralMixture_zero`,
  `Papers.arxiv_2610_15369.equilateralMixture_half_mean`,
  `Papers.arxiv_2610_15369.equilateralMixture_quarter_mean`,
  `Papers.arxiv_2610_15369.isStrictLocalMax_equilateralMixture_zero`,
  `Papers.arxiv_2610_15369.isStrictLocalMax_equilateralMixture_half_mean`,
  `Papers.arxiv_2610_15369.not_isLocalExtr_equilateralMixture_quarter_mean`,
  `Papers.arxiv_2610_15369.four_le_ncard_modes_equilateral_whitened`.
* Section 5 `\label{sec:sharpness}` (lines 794–805):
  `Papers.arxiv_2610_15369.exp_sphere_bound_lt_one_div_six_pi`,
  `Papers.arxiv_2610_15369.homoscedasticThreeMixture_le_of_mem_sphere`,
  `Papers.arxiv_2610_15369.pairwise_disjoint_unit_ball_of_separated`,
  `Papers.arxiv_2610_15369.exists_mem_ball_mem_modes_of_separated`,
  `Papers.arxiv_2610_15369.three_le_ncard_modes_of_separated`,
  `Papers.arxiv_2610_15369.obtuseSeparatedMeans`,
  `Papers.arxiv_2610_15369.rightSeparatedMeans`,
  `Papers.arxiv_2610_15369.collinearSeparatedMeans`,
  `Papers.arxiv_2610_15369.three_le_ncard_modes_obtuse_whitened`,
  `Papers.arxiv_2610_15369.three_le_ncard_modes_right_whitened`,
  `Papers.arxiv_2610_15369.three_le_ncard_modes_collinear_whitened`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace

open ProbabilityTheory

namespace Papers.arxiv_2610_15369

/-! ### Rational Bounds on $\log 2$ and Planar Helpers -/

/-- Strict rational lower bound $2 / 3 < \log 2$. -/
theorem two_div_three_lt_log_two : (2 : ℝ) / 3 < Real.log 2 :=
  lt_trans (by norm_num) Real.log_two_gt_d9
/-- Strict rational upper bound $\log 2 < 3 / 4$. -/
theorem log_two_lt_three_div_four : Real.log 2 < 3 / 4 :=
  lt_trans Real.log_two_lt_d9 (by norm_num)

private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma sq_sqrt_three : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma exp_mul_log_two (a : ℝ) : Real.exp (a * Real.log 2) = (2 : ℝ) ^ a := by
  rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]

/-! ### Sharp Four-Mode Equilateral Configuration -/

/-- Circumradius $R = \sqrt{\frac{8}{3} \log 2}$ of the sharp four-mode equilateral mixture. -/
noncomputable def equilateralRadius : ℝ := √((8 : ℝ) / 3 * Real.log 2)
theorem equilateralRadius_def : equilateralRadius = √((8 : ℝ) / 3 * Real.log 2) := rfl
/-- The circumradius `equilateralRadius` is strictly positive. -/
theorem equilateralRadius_pos : 0 < equilateralRadius :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
/-- Exact squared circumradius $R^2 = \frac{8}{3} \log 2$. -/
theorem equilateralRadius_sq : equilateralRadius ^ 2 = 8 / 3 * Real.log 2 :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
private lemma equilateralRadius_lt_two : equilateralRadius < 2 := by
  have hsq : equilateralRadius ^ 2 < 2 ^ 2 := by
    rw [equilateralRadius_sq]; linarith [log_two_lt_three_div_four]
  nlinarith [equilateralRadius_pos]

/-- Equal three-component mixture weights $w_i = 1 / 3$. -/
noncomputable def uniformThreeWeights : Fin 3 → ℝ := fun _ ↦ 1 / 3
theorem uniformThreeWeights_def : uniformThreeWeights = fun _ ↦ (1 / 3 : ℝ) := rfl
@[simp, grind =] theorem uniformThreeWeights_apply (i : Fin 3) :
    uniformThreeWeights i = 1 / 3 := rfl
/-- Every component of `uniformThreeWeights` is strictly positive. -/
theorem uniformThreeWeights_pos : ∀ i, 0 < uniformThreeWeights i := fun _ ↦ by norm_num
/-- The components of `uniformThreeWeights` sum to $1$. -/
theorem sum_uniformThreeWeights : ∑ i, uniformThreeWeights i = 1 := by
  rw [Fin.sum_univ_three]; norm_num

/-- Planar equilateral component means $\mu_0 = (R, 0)$, $\mu_1 = (-R/2, \sqrt{3} R / 2)$, and
$\mu_2 = (-R/2, -\sqrt{3} R / 2)$ at circumradius $R = \sqrt{\frac{8}{3} \log 2}$. -/
noncomputable def equilateralMeans : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[equilateralRadius, 0]
  | 1 => !₂[-equilateralRadius / 2, √3 * equilateralRadius / 2]
  | 2 => !₂[-equilateralRadius / 2, -√3 * equilateralRadius / 2]
@[simp, grind =] theorem equilateralMeans_zero :
    equilateralMeans 0 = !₂[equilateralRadius, 0] := rfl
@[simp, grind =] theorem equilateralMeans_one :
    equilateralMeans 1 = !₂[-equilateralRadius / 2, √3 * equilateralRadius / 2] := rfl
@[simp, grind =] theorem equilateralMeans_two :
    equilateralMeans 2 = !₂[-equilateralRadius / 2, -√3 * equilateralRadius / 2] := rfl

/-- Each equilateral mean has squared Euclidean norm $R^2$. -/
theorem norm_equilateralMeans_sq (i : Fin 3) :
    ‖equilateralMeans i‖ ^ 2 = equilateralRadius ^ 2 := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, norm_sq_fin_two,
    equilateralMeans_zero, equilateralMeans_one, equilateralMeans_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;>
    first | ring1 | linear_combination (equilateralRadius ^ 2 / 4) * sq_sqrt_three
/-- Each equilateral mean has Euclidean norm $R$. -/
theorem norm_equilateralMeans (i : Fin 3) : ‖equilateralMeans i‖ = equilateralRadius :=
  (sq_eq_sq₀ (norm_nonneg _) equilateralRadius_pos.le).mp (norm_equilateralMeans_sq i)
/-- Distinct equilateral means have inner product $-R^2 / 2$. -/
theorem inner_equilateralMeans_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ⟪equilateralMeans i, equilateralMeans j⟫ = -equilateralRadius ^ 2 / 2 := by
  fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
  all_goals (
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, inner_fin_two,
      equilateralMeans_zero, equilateralMeans_one, equilateralMeans_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    first | ring1 | linear_combination -(equilateralRadius ^ 2 / 4) * sq_sqrt_three)
/-- Distinct equilateral means have squared pairwise distance $3 R^2$. -/
theorem norm_equilateralMeans_sub_sq_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ‖equilateralMeans i - equilateralMeans j‖ ^ 2 = 3 * equilateralRadius ^ 2 := by
  rw [norm_sub_pow_two_real, norm_equilateralMeans_sq, norm_equilateralMeans_sq,
    inner_equilateralMeans_of_ne hij]; ring
/-- Separable vertex coefficients of `equilateralMeans` all equal $4 \log 2$. -/
theorem vertexCoeff_equilateralMeans (i : Fin 3) :
    vertexCoeff equilateralMeans i = 4 * Real.log 2 := by
  have hcalc (a b : Fin 3) (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
      vertexCoeff equilateralMeans i = 4 * Real.log 2 := by
    rw [vertexCoeff_eq_inner equilateralMeans hia hib hab, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, norm_equilateralMeans_sq,
      inner_equilateralMeans_of_ne hab, inner_equilateralMeans_of_ne hia.symm,
      inner_equilateralMeans_of_ne hib, equilateralRadius_sq]; ring
  fin_cases i
  · exact hcalc 1 2 (by decide) (by decide) (by decide)
  · exact hcalc 2 0 (by decide) (by decide) (by decide)
  · exact hcalc 0 1 (by decide) (by decide) (by decide)
/-- The vertices `equilateralMeans` form a nondegenerate acute triangle. -/
theorem isAcuteTriangle_equilateralMeans : IsAcuteTriangle equilateralMeans := by
  rw [isAcuteTriangle_iff_vertexCoeff]
  intro i; rw [vertexCoeff_equilateralMeans]; linarith [two_div_three_lt_log_two]

/-- The isotropic sharp four-mode Gaussian mixture density on $\mathbb{R}^2$. -/
noncomputable def equilateralMixture : EuclideanSpace ℝ (Fin 2) → ℝ :=
  homoscedasticThreeMixture 1 equilateralMeans uniformThreeWeights
theorem equilateralMixture_def :
    equilateralMixture = homoscedasticThreeMixture 1 equilateralMeans uniformThreeWeights := rfl
@[simp, grind =] theorem equilateralMixture_apply (x : EuclideanSpace ℝ (Fin 2)) :
    equilateralMixture x =
      homoscedasticThreeMixture 1 equilateralMeans uniformThreeWeights x := rfl
private lemma homoscedasticThreeMixture_one_uniform_apply
    (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    homoscedasticThreeMixture 1 μ uniformThreeWeights x =
      (6 * Real.pi)⁻¹ * ∑ i : Fin 3, Real.exp (-‖x - μ i‖ ^ 2 / 2) := by
  rw [homoscedasticThreeMixture_one_apply, show -(2 : ℕ) / (2 : ℝ) = (-1 : ℝ) by norm_num,
    Real.rpow_neg_one, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [uniformThreeWeights_apply]; ring
private lemma equilateralMixture_eq_sum_exp (x : EuclideanSpace ℝ (Fin 2)) :
    equilateralMixture x =
      (6 * Real.pi)⁻¹ * ∑ i : Fin 3, Real.exp (-‖x - equilateralMeans i‖ ^ 2 / 2) :=
  homoscedasticThreeMixture_one_uniform_apply equilateralMeans x
private lemma equilateralMixture_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < equilateralMixture x :=
  homoscedasticThreeMixture_pos Matrix.PosDef.one equilateralMeans uniformThreeWeights_pos x

/-! ### Rotational Symmetry by $2\pi / 3$ -/

/-- Counterclockwise rotation by $2\pi / 3$ on $\mathbb{R}^2$ as a linear isometry equivalence. -/
noncomputable def equilateralRotation :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[-1 / 2 * x 0 - √3 / 2 * x 1, √3 / 2 * x 0 - 1 / 2 * x 1]
  invFun x := !₂[-1 / 2 * x 0 + √3 / 2 * x 1, -√3 / 2 * x 0 - 1 / 2 * x 1]
  map_add' x y := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c x := by ext k; fin_cases k <;> simp <;> ring
  left_inv x := by
    ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · linear_combination (x 0 / 4) * sq_sqrt_three
    · linear_combination (x 1 / 4) * sq_sqrt_three
  right_inv x := by
    ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · linear_combination (x 0 / 4) * sq_sqrt_three
    · linear_combination (x 1 / 4) * sq_sqrt_three
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_fin_two, norm_sq_fin_two]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination ((x 0 ^ 2 + x 1 ^ 2) / 4) * sq_sqrt_three
@[simp, grind =] theorem equilateralRotation_apply (x : EuclideanSpace ℝ (Fin 2)) :
    equilateralRotation x =
      !₂[-1 / 2 * x 0 - √3 / 2 * x 1, √3 / 2 * x 0 - 1 / 2 * x 1] := rfl
@[simp, grind =] theorem equilateralRotation_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    equilateralRotation.symm x =
      !₂[-1 / 2 * x 0 + √3 / 2 * x 1, -√3 / 2 * x 0 - 1 / 2 * x 1] := rfl
/-- `equilateralRotation` cyclically permutes the three equilateral means. -/
theorem equilateralRotation_equilateralMeans (i : Fin 3) :
    equilateralRotation (equilateralMeans i) = equilateralMeans (i + 1) := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp only [equilateralRotation_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceAdd, equilateralMeans_zero, equilateralMeans_one, equilateralMeans_two,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    first
      | ring1
      | linear_combination -(equilateralRadius / 4) * sq_sqrt_three
      | linear_combination (equilateralRadius / 4) * sq_sqrt_three
/-- `equilateralMixture` is invariant under `equilateralRotation`. -/
theorem equilateralMixture_equilateralRotation (x : EuclideanSpace ℝ (Fin 2)) :
    equilateralMixture (equilateralRotation x) = equilateralMixture x := by
  rw [equilateralMixture_eq_sum_exp, equilateralMixture_eq_sum_exp]
  congr 1; simp only [Fin.sum_univ_three]
  have h0 : ‖equilateralRotation x - equilateralMeans 1‖ = ‖x - equilateralMeans 0‖ := by
    change ‖equilateralRotation x - equilateralMeans (0 + 1)‖ = _
    rw [← equilateralRotation_equilateralMeans 0, ← map_sub, equilateralRotation.norm_map]
  have h1 : ‖equilateralRotation x - equilateralMeans 2‖ = ‖x - equilateralMeans 1‖ := by
    change ‖equilateralRotation x - equilateralMeans (1 + 1)‖ = _
    rw [← equilateralRotation_equilateralMeans 1, ← map_sub, equilateralRotation.norm_map]
  have h2 : ‖equilateralRotation x - equilateralMeans 0‖ = ‖x - equilateralMeans 2‖ := by
    change ‖equilateralRotation x - equilateralMeans (2 + 1)‖ = _
    rw [← equilateralRotation_equilateralMeans 2, ← map_sub, equilateralRotation.norm_map]
  rw [h0, h1, h2]; ring

private noncomputable def equilateralRotationPow :
    Fin 3 → EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)
  | 0 => LinearIsometryEquiv.refl ℝ _
  | 1 => equilateralRotation
  | 2 => equilateralRotation.trans equilateralRotation
private lemma equilateralRotationPow_smul_zero (i : Fin 3) (c : ℝ) :
    equilateralRotationPow i (c • equilateralMeans 0) = c • equilateralMeans i := by
  fin_cases i
  · rfl
  · change equilateralRotation (c • equilateralMeans 0) = c • equilateralMeans 1
    rw [map_smul, equilateralRotation_equilateralMeans]; rfl
  · change equilateralRotation (equilateralRotation (c • equilateralMeans 0)) =
      c • equilateralMeans 2
    rw [map_smul, map_smul, equilateralRotation_equilateralMeans,
      equilateralRotation_equilateralMeans]; rfl
private lemma equilateralMixture_equilateralRotationPow (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    equilateralMixture (equilateralRotationPow i x) = equilateralMixture x := by
  fin_cases i
  · rfl
  · exact equilateralMixture_equilateralRotation x
  · change equilateralMixture (equilateralRotation (equilateralRotation x)) = equilateralMixture x
    rw [equilateralMixture_equilateralRotation, equilateralMixture_equilateralRotation]

/-! ### Exact Heights, Second-Order Expansions, Strict Modes, and Saddles -/

private lemma norm_smul_equilateralMeans_zero_sub_zero_sq (t : ℝ) :
    ‖t • equilateralMeans 0 - equilateralMeans 0‖ ^ 2 = (t - 1) ^ 2 * equilateralRadius ^ 2 := by
  rw [show t • equilateralMeans 0 - equilateralMeans 0 = (t - 1) • equilateralMeans 0 by
    rw [sub_smul, one_smul], norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_equilateralMeans_sq]
private lemma norm_smul_equilateralMeans_zero_sub_of_ne_sq (t : ℝ) {i : Fin 3} (hi : i ≠ 0) :
    ‖t • equilateralMeans 0 - equilateralMeans i‖ ^ 2 =
      (t ^ 2 + t + 1) * equilateralRadius ^ 2 := by
  rw [norm_sub_pow_two_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, norm_equilateralMeans_sq, norm_equilateralMeans_sq,
    inner_equilateralMeans_of_ne hi.symm]; ring
private lemma equilateralMixture_smul_zero_of_ratio {t p : ℝ} (hp1 : p < 1)
    (hratio : (2 : ℝ) ^ (4 * t) = 2 * p / (1 - p)) :
    equilateralMixture (t • equilateralMeans 0) =
      (2 : ℝ) ^ (-(4 : ℝ) / 3 * (t ^ 2 + t + 1)) / (3 * Real.pi * (1 - p)) := by
  have hp1_ne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  rw [equilateralMixture_eq_sum_exp, Fin.sum_univ_three,
    norm_smul_equilateralMeans_zero_sub_zero_sq,
    norm_smul_equilateralMeans_zero_sub_of_ne_sq t (by decide : (1 : Fin 3) ≠ 0),
    norm_smul_equilateralMeans_zero_sub_of_ne_sq t (by decide : (2 : Fin 3) ≠ 0),
    equilateralRadius_sq, show -((t - 1) ^ 2 * (8 / 3 * Real.log 2)) / 2 =
      (4 * t) * Real.log 2 + (-(4 : ℝ) / 3 * (t ^ 2 + t + 1)) * Real.log 2 by ring,
    show -((t ^ 2 + t + 1) * (8 / 3 * Real.log 2)) / 2 =
      (-(4 : ℝ) / 3 * (t ^ 2 + t + 1)) * Real.log 2 by ring,
    Real.exp_add, exp_mul_log_two, exp_mul_log_two, hratio]
  field_simp [Real.pi_ne_zero, hp1_ne]; ring

/-- Exact central mode height $f(0) = 2^{-4/3} / (2\pi)$ of `equilateralMixture`. -/
theorem equilateralMixture_zero :
    equilateralMixture 0 = (2 : ℝ) ^ (-(4 : ℝ) / 3) / (2 * Real.pi) := by
  have h := equilateralMixture_smul_zero_of_ratio (t := 0) (p := 1 / 3) (by norm_num) (by norm_num)
  rw [zero_smul, show -(4 : ℝ) / 3 * ((0 : ℝ) ^ 2 + 0 + 1) = -(4 : ℝ) / 3 by ring] at h
  exact h.trans (by ring)
/-- Exact outer mode height $f(\mu_i / 2) = 2^{-4/3} / (2\pi)$ of `equilateralMixture`. -/
theorem equilateralMixture_half_mean (i : Fin 3) :
    equilateralMixture ((1 / 2 : ℝ) • equilateralMeans i) =
      (2 : ℝ) ^ (-(4 : ℝ) / 3) / (2 * Real.pi) := by
  rw [← equilateralRotationPow_smul_zero i (1 / 2), equilateralMixture_equilateralRotationPow,
    equilateralMixture_smul_zero_of_ratio (p := 2 / 3) (by norm_num) (by norm_num),
    show -(4 : ℝ) / 3 * ((1 / 2) ^ 2 + 1 / 2 + 1) = (-1 : ℝ) + (-(4 : ℝ) / 3) by ring,
    Real.rpow_add zero_lt_two, Real.rpow_neg_one]; ring
/-- Exact saddle height $f(\mu_i / 4) = 2^{-3/4} / (3\pi)$ of `equilateralMixture`. -/
theorem equilateralMixture_quarter_mean (i : Fin 3) :
    equilateralMixture ((1 / 4 : ℝ) • equilateralMeans i) =
      (2 : ℝ) ^ (-(3 : ℝ) / 4) / (3 * Real.pi) := by
  rw [← equilateralRotationPow_smul_zero i (1 / 4), equilateralMixture_equilateralRotationPow,
    equilateralMixture_smul_zero_of_ratio (p := 1 / 2) (by norm_num) (by norm_num),
    show -(4 : ℝ) / 3 * ((1 / 4) ^ 2 + 1 / 4 + 1) = (-1 : ℝ) + (-(3 : ℝ) / 4) by ring,
    Real.rpow_add zero_lt_two, Real.rpow_neg_one]; ring

private lemma abs_exp_inner_sub_quad_le {v h : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ ≤ 4) (hh : ‖h‖ ≤ 1 / 5) :
    |Real.exp (⟪h, v⟫ - ‖h‖ ^ 2 / 2) - (1 + ⟪h, v⟫ + (⟪h, v⟫ ^ 2 - ‖h‖ ^ 2) / 2)| ≤
      128 * ‖h‖ ^ 3 := by
  set u := ⟪h, v⟫ - ‖h‖ ^ 2 / 2
  have hnh : 0 ≤ ‖h‖ := norm_nonneg h
  have hinner : |⟪h, v⟫| ≤ 4 * ‖h‖ :=
    (abs_real_inner_le_norm h v).trans (by linarith [mul_le_mul_of_nonneg_left hv hnh])
  have hu_le : |u| ≤ 5 * ‖h‖ := by
    have h1 := abs_sub (⟪h, v⟫) (‖h‖ ^ 2 / 2)
    have hsq : ‖h‖ ^ 2 ≤ ‖h‖ := by nlinarith
    have habs : |‖h‖ ^ 2 / 2| = ‖h‖ ^ 2 / 2 := abs_of_nonneg (by positivity)
    linarith
  have hexp : |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 := by
    have hb := Real.exp_bound (by linarith : |u| ≤ 1) (n := 3) (by decide)
    have hsum : (∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℝ)) = 1 + u + u ^ 2 / 2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; ring
    rw [hsum] at hb; have hpow : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
    refine hb.trans ?_; norm_num [Nat.factorial]; linarith
  have hu3 : |u| ^ 3 ≤ 125 * ‖h‖ ^ 3 :=
    (pow_le_pow_left₀ (abs_nonneg u) hu_le 3).trans_eq (by ring)
  have hrem : |(1 + u + u ^ 2 / 2) - (1 + ⟪h, v⟫ + (⟪h, v⟫ ^ 2 - ‖h‖ ^ 2) / 2)| ≤
      3 * ‖h‖ ^ 3 := by
    rw [show (1 + u + u ^ 2 / 2) - (1 + ⟪h, v⟫ + (⟪h, v⟫ ^ 2 - ‖h‖ ^ 2) / 2) =
        -(⟪h, v⟫ * (‖h‖ ^ 2 / 2)) + ‖h‖ ^ 4 / 8 by simp only [u]; ring]
    have h1 := abs_add_le (-(⟪h, v⟫ * (‖h‖ ^ 2 / 2))) (‖h‖ ^ 4 / 8)
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖h‖ ^ 2 / 2),
      abs_of_nonneg (by positivity : 0 ≤ ‖h‖ ^ 4 / 8)] at h1
    have ht1 : |⟪h, v⟫| * (‖h‖ ^ 2 / 2) ≤ 2 * ‖h‖ ^ 3 := by
      linarith [mul_le_mul_of_nonneg_right hinner (by positivity : 0 ≤ ‖h‖ ^ 2 / 2)]
    have ht2 : ‖h‖ ^ 4 ≤ ‖h‖ ^ 3 := by
      calc ‖h‖ ^ 4 = ‖h‖ * ‖h‖ ^ 3 := by ring
        _ ≤ 1 * ‖h‖ ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ‖h‖ ^ 3 := one_mul _
    have h4pos : 0 ≤ ‖h‖ ^ 4 := by positivity
    linarith
  linarith [abs_sub_le (Real.exp u) (1 + u + u ^ 2 / 2) (1 + ⟪h, v⟫ + (⟪h, v⟫ ^ 2 - ‖h‖ ^ 2) / 2)]

private lemma abs_equilateralMixture_axis_sub_quadratic_le {t p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (ht_abs : |t| ≤ 1) (ht : t = (3 * p - 1) / 2)
    (hratio : (2 : ℝ) ^ (4 * t) = 2 * p / (1 - p))
    {h : EuclideanSpace ℝ (Fin 2)} (hh : ‖h‖ ≤ 1 / 5) :
    |equilateralMixture (t • equilateralMeans 0 + h) -
        equilateralMixture (t • equilateralMeans 0) -
        equilateralMixture (t • equilateralMeans 0) / 2 *
          ((6 * Real.log 2 * p * (1 - p) - 1) * h 0 ^ 2 +
            (2 * Real.log 2 * (1 - p) - 1) * h 1 ^ 2)| ≤
      128 * equilateralMixture (t • equilateralMeans 0) * ‖h‖ ^ 3 := by
  let x₀ := t • equilateralMeans 0
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ equilateralMeans i - x₀
  let c : Fin 3 → ℝ := fun i ↦ Real.exp (-‖x₀ - equilateralMeans i‖ ^ 2 / 2)
  let w : Fin 3 → ℝ := fun i ↦ if i = 0 then p else (1 - p) / 2
  have hp1_ne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hc1_eq : c 1 = (2 : ℝ) ^ (-(4 : ℝ) / 3 * (t ^ 2 + t + 1)) := by
    dsimp only [c, x₀]; rw [norm_smul_equilateralMeans_zero_sub_of_ne_sq t (by decide),
      equilateralRadius_sq, show -((t ^ 2 + t + 1) * (8 / 3 * Real.log 2)) / 2 =
        (-(4 : ℝ) / 3 * (t ^ 2 + t + 1)) * Real.log 2 by ring, exp_mul_log_two]
  have hc2 : c 2 = c 1 := by
    dsimp only [c, x₀]; rw [norm_smul_equilateralMeans_zero_sub_of_ne_sq t (by decide),
      norm_smul_equilateralMeans_zero_sub_of_ne_sq t (by decide)]
  have hc0 : c 0 = (2 * p / (1 - p)) * c 1 := by
    dsimp only [c, x₀]; rw [norm_smul_equilateralMeans_zero_sub_zero_sq,
      norm_smul_equilateralMeans_zero_sub_of_ne_sq t (by decide : (1 : Fin 3) ≠ 0),
      equilateralRadius_sq, show -((t - 1) ^ 2 * (8 / 3 * Real.log 2)) / 2 =
        (4 * t) * Real.log 2 + -((t ^ 2 + t + 1) * (8 / 3 * Real.log 2)) / 2 by ring,
      Real.exp_add, exp_mul_log_two, hratio]
  have hfx0 : equilateralMixture x₀ = c 1 / (3 * Real.pi * (1 - p)) := by
    rw [hc1_eq]; exact equilateralMixture_smul_zero_of_ratio hp1 hratio
  have hweight (i : Fin 3) : (6 * Real.pi)⁻¹ * c i = equilateralMixture x₀ * w i := by
    rw [hfx0]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      one_ne_zero, Fin.reduceEq, ↓reduceIte, w, hc0, hc2] <;>
      field_simp [Real.pi_ne_zero, hp1_ne] <;> ring
  have hfxh : equilateralMixture (x₀ + h) =
      equilateralMixture x₀ * ∑ i : Fin 3, w i * Real.exp (⟪h, v i⟫ - ‖h‖ ^ 2 / 2) := by
    rw [equilateralMixture_eq_sum_exp, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : Real.exp (-‖(x₀ + h) - equilateralMeans i‖ ^ 2 / 2) =
        c i * Real.exp (⟪h, v i⟫ - ‖h‖ ^ 2 / 2) := by
      have hsub : (x₀ + h) - equilateralMeans i = h - v i := by dsimp only [v]; abel
      dsimp only [c]; rw [hsub, norm_sub_pow_two_real, ← Real.exp_add,
        norm_sub_rev x₀ (equilateralMeans i)]; congr 1; ring
    rw [hexp, ← mul_assoc, hweight i, mul_assoc]
  let q : Fin 3 → ℝ := fun i ↦ 1 + ⟪h, v i⟫ + (⟪h, v i⟫ ^ 2 - ‖h‖ ^ 2) / 2
  have hq_sum : ∑ i : Fin 3, w i * q i =
      1 + ((6 * Real.log 2 * p * (1 - p) - 1) * h 0 ^ 2 +
        (2 * Real.log 2 * (1 - p) - 1) * h 1 ^ 2) / 2 := by
    simp only [Fin.sum_univ_three, Fin.isValue, one_ne_zero, Fin.reduceEq, ↓reduceIte, w, q, v, x₀,
      inner_fin_two, norm_sq_fin_two, equilateralMeans_zero, equilateralMeans_one,
      equilateralMeans_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, ht]
    linear_combination (((1 - p) * equilateralRadius ^ 2 * h 1 ^ 2) / 8) * sq_sqrt_three +
      ((9 * p * (1 - p) * h 0 ^ 2 + 3 * (1 - p) * h 1 ^ 2) / 8) * equilateralRadius_sq
  have hv_norm (i : Fin 3) : ‖v i‖ ≤ 4 := by
    have h1 : ‖v i‖ ≤ ‖equilateralMeans i‖ + ‖x₀‖ := norm_sub_le _ _
    have h2 : ‖x₀‖ ≤ equilateralRadius := by
      dsimp only [x₀]; rw [norm_smul, Real.norm_eq_abs, norm_equilateralMeans]
      nlinarith [equilateralRadius_pos]
    rw [norm_equilateralMeans] at h1; linarith [equilateralRadius_lt_two]
  have hw_nonneg (i : Fin 3) : 0 ≤ w i := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      one_ne_zero, Fin.reduceEq, ↓reduceIte, w] <;> linarith
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    simp only [Fin.sum_univ_three, Fin.isValue, one_ne_zero, Fin.reduceEq, ↓reduceIte, w]; ring
  have hdiff : equilateralMixture (x₀ + h) - equilateralMixture x₀ -
      equilateralMixture x₀ / 2 * ((6 * Real.log 2 * p * (1 - p) - 1) * h 0 ^ 2 +
        (2 * Real.log 2 * (1 - p) - 1) * h 1 ^ 2) =
      equilateralMixture x₀ * ∑ i : Fin 3, w i * (Real.exp (⟪h, v i⟫ - ‖h‖ ^ 2 / 2) - q i) := by
    rw [hfxh, sub_sub, show equilateralMixture x₀ + equilateralMixture x₀ / 2 *
        ((6 * Real.log 2 * p * (1 - p) - 1) * h 0 ^ 2 +
          (2 * Real.log 2 * (1 - p) - 1) * h 1 ^ 2) =
        equilateralMixture x₀ * ∑ i : Fin 3, w i * q i by rw [hq_sum]; ring,
      ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (mul_sub (w i) _ _).symm)
  change |equilateralMixture (x₀ + h) - equilateralMixture x₀ -
      equilateralMixture x₀ / 2 * ((6 * Real.log 2 * p * (1 - p) - 1) * h 0 ^ 2 +
        (2 * Real.log 2 * (1 - p) - 1) * h 1 ^ 2)| ≤
    128 * equilateralMixture x₀ * ‖h‖ ^ 3
  rw [hdiff, abs_mul, abs_of_pos (equilateralMixture_pos x₀)]
  calc equilateralMixture x₀ *
        |∑ i : Fin 3, w i * (Real.exp (⟪h, v i⟫ - ‖h‖ ^ 2 / 2) - q i)|
      ≤ equilateralMixture x₀ * ∑ i : Fin 3, w i * (128 * ‖h‖ ^ 3) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ ?_)) (equilateralMixture_pos x₀).le
        rw [abs_mul, abs_of_nonneg (hw_nonneg i)]
        exact mul_le_mul_of_nonneg_left (abs_exp_inner_sub_quad_le (hv_norm i) hh) (hw_nonneg i)
    _ = 128 * equilateralMixture x₀ * ‖h‖ ^ 3 := by rw [← Finset.sum_mul, hw_sum, one_mul]; ring

/-- Second-order quadratic expansion of `equilateralMixture` at $0$ with isotropic log-density
Hessian eigenvalue $\frac{4}{3} \log 2 - 1$. -/
theorem abs_equilateralMixture_sub_quadratic_zero_le {h : EuclideanSpace ℝ (Fin 2)}
    (hh : ‖h‖ ≤ 1 / 5) :
    |equilateralMixture h - equilateralMixture 0 -
        equilateralMixture 0 / 2 * ((4 / 3 * Real.log 2 - 1) * ‖h‖ ^ 2)| ≤
      128 * equilateralMixture 0 * ‖h‖ ^ 3 := by
  have hmain := abs_equilateralMixture_axis_sub_quadratic_le (t := 0) (p := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh
  simp only [zero_smul, zero_add] at hmain; rw [norm_sq_fin_two]
  rwa [show (6 * Real.log 2 * (1 / 3) * (1 - 1 / 3) - 1) * h 0 ^ 2 +
    (2 * Real.log 2 * (1 - 1 / 3) - 1) * h 1 ^ 2 =
    (4 / 3 * Real.log 2 - 1) * (h 0 ^ 2 + h 1 ^ 2) by ring] at hmain
/-- Second-order quadratic expansion of `equilateralMixture` at $\mu_0 / 2$ with log-density
Hessian eigenvalues $\frac{4}{3} \log 2 - 1$ and $\frac{2}{3} \log 2 - 1$. -/
theorem abs_equilateralMixture_sub_quadratic_half_mean_zero_le {h : EuclideanSpace ℝ (Fin 2)}
    (hh : ‖h‖ ≤ 1 / 5) :
    |equilateralMixture ((1 / 2 : ℝ) • equilateralMeans 0 + h) -
        equilateralMixture ((1 / 2 : ℝ) • equilateralMeans 0) -
        equilateralMixture ((1 / 2 : ℝ) • equilateralMeans 0) / 2 *
          ((4 / 3 * Real.log 2 - 1) * h 0 ^ 2 + (2 / 3 * Real.log 2 - 1) * h 1 ^ 2)| ≤
      128 * equilateralMixture ((1 / 2 : ℝ) • equilateralMeans 0) * ‖h‖ ^ 3 := by
  have hmain := abs_equilateralMixture_axis_sub_quadratic_le (t := 1 / 2) (p := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh
  rwa [show (6 * Real.log 2 * (2 / 3) * (1 - 2 / 3) - 1) = 4 / 3 * Real.log 2 - 1 by ring,
    show (2 * Real.log 2 * (1 - 2 / 3) - 1) = 2 / 3 * Real.log 2 - 1 by ring] at hmain
/-- Second-order quadratic expansion of `equilateralMixture` at $\mu_0 / 4$ with mixed-sign
log-density Hessian eigenvalues $\frac{3}{2} \log 2 - 1 > 0$ and $\log 2 - 1 < 0$. -/
theorem abs_equilateralMixture_sub_quadratic_quarter_mean_zero_le {h : EuclideanSpace ℝ (Fin 2)}
    (hh : ‖h‖ ≤ 1 / 5) :
    |equilateralMixture ((1 / 4 : ℝ) • equilateralMeans 0 + h) -
        equilateralMixture ((1 / 4 : ℝ) • equilateralMeans 0) -
        equilateralMixture ((1 / 4 : ℝ) • equilateralMeans 0) / 2 *
          ((3 / 2 * Real.log 2 - 1) * h 0 ^ 2 + (Real.log 2 - 1) * h 1 ^ 2)| ≤
      128 * equilateralMixture ((1 / 4 : ℝ) • equilateralMeans 0) * ‖h‖ ^ 3 := by
  have hmain := abs_equilateralMixture_axis_sub_quadratic_le (t := 1 / 4) (p := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh
  rwa [show (6 * Real.log 2 * (1 / 2) * (1 - 1 / 2) - 1) = 3 / 2 * Real.log 2 - 1 by ring,
    show (2 * Real.log 2 * (1 - 1 / 2) - 1) = Real.log 2 - 1 by ring] at hmain

private lemma hasFDerivAt_zero_of_quadratic_bound {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {a b C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ h : EuclideanSpace ℝ (Fin 2), ‖h‖ ≤ 1 / 5 →
      |f (x₀ + h) - f x₀ - (a * h 0 ^ 2 + b * h 1 ^ 2)| ≤ C * ‖h‖ ^ 3) :
    HasFDerivAt f (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  set M := |a| + |b| + C + 1
  have hM : 0 < M := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨min (1 / 5) (ε / M), lt_min (by norm_num)
    (div_pos hε hM), fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hh5 : ‖h‖ ≤ 1 / 5 := (lt_of_lt_of_le hh (min_le_left _ _)).le
  have hhM : M * ‖h‖ ≤ ε := (le_div_iff₀' hM).mp (lt_of_lt_of_le hh (min_le_right _ _)).le
  simp only [zero_apply, sub_zero, Real.norm_eq_abs]
  have hq : |a * h 0 ^ 2 + b * h 1 ^ 2| ≤ (|a| + |b|) * ‖h‖ ^ 2 := by
    have h0 : h 0 ^ 2 ≤ ‖h‖ ^ 2 := by rw [norm_sq_fin_two]; linarith [sq_nonneg (h 1)]
    have h1 : h 1 ^ 2 ≤ ‖h‖ ^ 2 := by rw [norm_sq_fin_two]; linarith [sq_nonneg (h 0)]
    have hab := abs_add_le (a * h 0 ^ 2) (b * h 1 ^ 2)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (h 0)), abs_of_nonneg (sq_nonneg (h 1))] at hab
    nlinarith [abs_nonneg a, abs_nonneg b]
  have htri := abs_sub_le (f (x₀ + h) - f x₀) (a * h 0 ^ 2 + b * h 1 ^ 2) 0
  simp only [sub_zero] at htri
  have h3 : C * ‖h‖ ^ 3 ≤ C * ‖h‖ ^ 2 := by
    have : ‖h‖ ^ 3 ≤ ‖h‖ ^ 2 := by nlinarith [norm_nonneg h, sq_nonneg ‖h‖]
    nlinarith
  have htot : |f (x₀ + h) - f x₀| ≤ M * ‖h‖ ^ 2 := by
    simp only [M]; nlinarith [hb h hh5, sq_nonneg ‖h‖]
  nlinarith [norm_nonneg h]

private lemma fderiv_eq_zero_of_isometry_inv
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hfL : ∀ x, f (L x) = f x) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hf0 : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x₀) :
    fderiv ℝ f (L x₀) = 0 := by
  have hcomp : f = f ∘ L.symm := funext fun z ↦ by
    change f z = f (L.symm z); have hz := hfL (L.symm z); rwa [L.apply_symm_apply] at hz
  have hf0' : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (L.symm (L x₀)) := by
    rwa [L.symm_apply_apply]
  have hfd := HasFDerivAt.comp (L x₀) hf0' L.symm.toContinuousLinearMap.hasFDerivAt
  rw [← hcomp, ContinuousLinearMap.zero_comp] at hfd; exact hfd.fderiv

private lemma hasFDerivAt_equilateralMixture_axis {t p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (ht_abs : |t| ≤ 1) (ht : t = (3 * p - 1) / 2)
    (hratio : (2 : ℝ) ^ (4 * t) = 2 * p / (1 - p)) :
    HasFDerivAt equilateralMixture (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (t • equilateralMeans 0) := by
  let x₀ := t • equilateralMeans 0
  have hpos : 0 < equilateralMixture x₀ := equilateralMixture_pos x₀
  refine hasFDerivAt_zero_of_quadratic_bound
    (a := equilateralMixture x₀ / 2 * (6 * Real.log 2 * p * (1 - p) - 1))
    (b := equilateralMixture x₀ / 2 * (2 * Real.log 2 * (1 - p) - 1))
    (C := 128 * equilateralMixture x₀) (by positivity) (fun h hh ↦ ?_)
  have hmain := abs_equilateralMixture_axis_sub_quadratic_le hp0 hp1 ht_abs ht hratio hh
  rwa [show equilateralMixture x₀ / 2 * ((6 * Real.log 2 * p * (1 - p) - 1) * h 0 ^ 2 +
      (2 * Real.log 2 * (1 - p) - 1) * h 1 ^ 2) =
    equilateralMixture x₀ / 2 * (6 * Real.log 2 * p * (1 - p) - 1) * h 0 ^ 2 +
      equilateralMixture x₀ / 2 * (2 * Real.log 2 * (1 - p) - 1) * h 1 ^ 2 by ring] at hmain

/-- The origin $0$ is a stationary point of `equilateralMixture`. -/
theorem fderiv_equilateralMixture_zero : fderiv ℝ equilateralMixture 0 = 0 := by
  have h := hasFDerivAt_equilateralMixture_axis (t := 0) (p := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [zero_smul] at h; exact h.fderiv
/-- Each outer midpoint $\mu_i / 2$ is a stationary point of `equilateralMixture`. -/
theorem fderiv_equilateralMixture_half_mean (i : Fin 3) :
    fderiv ℝ equilateralMixture ((1 / 2 : ℝ) • equilateralMeans i) = 0 := by
  rw [← equilateralRotationPow_smul_zero i (1 / 2)]
  exact fderiv_eq_zero_of_isometry_inv (equilateralRotationPow i)
    (equilateralMixture_equilateralRotationPow i) (hasFDerivAt_equilateralMixture_axis
      (t := 1 / 2) (p := 2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
/-- Each quarter-radius point $\mu_i / 4$ is a stationary point of `equilateralMixture`. -/
theorem fderiv_equilateralMixture_quarter_mean (i : Fin 3) :
    fderiv ℝ equilateralMixture ((1 / 4 : ℝ) • equilateralMeans i) = 0 := by
  rw [← equilateralRotationPow_smul_zero i (1 / 4)]
  exact fderiv_eq_zero_of_isometry_inv (equilateralRotationPow i)
    (equilateralMixture_equilateralRotationPow i) (hasFDerivAt_equilateralMixture_axis
      (t := 1 / 4) (p := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))

private lemma isStrictLocalMax_of_neg_def_quadratic {x₀ : EuclideanSpace ℝ (Fin 2)}
    {l₁ l₂ : ℝ} (hl₁ : l₁ < 0) (hl₂ : l₂ < 0)
    (hb : ∀ h : EuclideanSpace ℝ (Fin 2), ‖h‖ ≤ 1 / 5 →
      |equilateralMixture (x₀ + h) - equilateralMixture x₀ -
          equilateralMixture x₀ / 2 * (l₁ * h 0 ^ 2 + l₂ * h 1 ^ 2)| ≤
        128 * equilateralMixture x₀ * ‖h‖ ^ 3) :
    IsLocalMax equilateralMixture x₀ ∧
      ∀ᶠ x in 𝓝[≠] x₀, equilateralMixture x < equilateralMixture x₀ := by
  set η := min (-l₁) (-l₂)
  have hη : 0 < η := lt_min (neg_pos.mpr hl₁) (neg_pos.mpr hl₂)
  set δ := min (1 / 5 : ℝ) (η / 512)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hstrict (x : EuclideanSpace ℝ (Fin 2)) (hx : dist x x₀ < δ) (hne : x ≠ x₀) :
      equilateralMixture x < equilateralMixture x₀ := by
    set h := x - x₀
    have hh_pos : 0 < ‖h‖ := norm_sub_pos_iff.mpr hne
    have hh_lt : ‖h‖ < δ := by simpa [dist_eq_norm, h] using hx
    have hh5 : ‖h‖ ≤ 1 / 5 := (lt_of_lt_of_le hh_lt (min_le_left _ _)).le
    have hhη : ‖h‖ < η / 512 := lt_of_lt_of_le hh_lt (min_le_right _ _)
    have hquad : l₁ * h 0 ^ 2 + l₂ * h 1 ^ 2 ≤ -η * ‖h‖ ^ 2 := by
      rw [norm_sq_fin_two]
      nlinarith [min_le_left (-l₁) (-l₂), min_le_right (-l₁) (-l₂),
        sq_nonneg (h 0), sq_nonneg (h 1)]
    have hfx_pos : 0 < equilateralMixture x₀ := equilateralMixture_pos x₀
    have hq2 := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ equilateralMixture x₀ / 2)
    have hneg : equilateralMixture x₀ * ‖h‖ ^ 2 * (-η / 2 + 128 * ‖h‖) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hfx_pos (sq_pos_of_pos hh_pos)) (by linarith)
    rw [show x = x₀ + h by simp only [h]; abel]
    linarith [(abs_sub_le_iff.mp (hb h hh5)).1, show equilateralMixture x₀ / 2 * (-η * ‖h‖ ^ 2) +
      128 * equilateralMixture x₀ * ‖h‖ ^ 3 =
      equilateralMixture x₀ * ‖h‖ ^ 2 * (-η / 2 + 128 * ‖h‖) by ring]
  refine ⟨Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun x hx ↦ ?_⟩,
    eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
      ⟨δ, hδ, fun x hx hne ↦ hstrict x hx hne⟩)⟩
  by_cases hne : x = x₀
  · subst hne; exact le_rfl
  · exact (hstrict x hx hne).le

private lemma isStrictLocalMax_of_isometry_inv
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hfL : ∀ x, f (L x) = f x) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (h : IsLocalMax f x₀ ∧ ∀ᶠ x in 𝓝[≠] x₀, f x < f x₀) :
    IsLocalMax f (L x₀) ∧ ∀ᶠ y in 𝓝[≠] (L x₀), f y < f (L x₀) := by
  obtain ⟨δ, hδ, hstrict⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h.2)
  have hstrictL (y : EuclideanSpace ℝ (Fin 2)) (hy : dist y (L x₀) < δ) (hne : y ≠ L x₀) :
      f y < f (L x₀) := by
    have hdist : dist (L.symm y) x₀ < δ := by
      rwa [dist_eq_norm, ← L.symm_apply_apply x₀, ← map_sub, L.symm.norm_map, ← dist_eq_norm]
    have hlt := hstrict hdist fun heq ↦ hne (by rw [← heq, L.apply_symm_apply])
    have hz := hfL (L.symm y); rw [L.apply_symm_apply] at hz
    rwa [hz.symm, ← hfL x₀] at hlt
  refine ⟨Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy ↦ ?_⟩,
    eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
      ⟨δ, hδ, fun y hy hne ↦ hstrictL y hy hne⟩)⟩
  by_cases hne : y = L x₀
  · subst hne; exact le_rfl
  · exact (hstrictL y hy hne).le

/-- The origin $0$ is a strict local maximum of `equilateralMixture`. -/
theorem isStrictLocalMax_equilateralMixture_zero :
    IsLocalMax equilateralMixture 0 ∧
      ∀ᶠ x in 𝓝[≠] 0, equilateralMixture x < equilateralMixture 0 := by
  have hl : 4 / 3 * Real.log 2 - 1 < 0 := by linarith [log_two_lt_three_div_four]
  refine isStrictLocalMax_of_neg_def_quadratic hl hl fun h hh ↦ ?_
  have hmain := abs_equilateralMixture_sub_quadratic_zero_le hh
  rwa [zero_add, ← mul_add, ← norm_sq_fin_two]
/-- The origin $0$ belongs to `modes equilateralMixture`. -/
theorem zero_mem_modes_equilateralMixture :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ modes equilateralMixture :=
  mem_modes_iff.mpr isStrictLocalMax_equilateralMixture_zero.1
/-- Each outer midpoint $\mu_i / 2$ is a strict local maximum of `equilateralMixture`. -/
theorem isStrictLocalMax_equilateralMixture_half_mean (i : Fin 3) :
    IsLocalMax equilateralMixture ((1 / 2 : ℝ) • equilateralMeans i) ∧
      ∀ᶠ x in 𝓝[≠] ((1 / 2 : ℝ) • equilateralMeans i),
        equilateralMixture x < equilateralMixture ((1 / 2 : ℝ) • equilateralMeans i) := by
  rw [← equilateralRotationPow_smul_zero i (1 / 2)]
  exact isStrictLocalMax_of_isometry_inv (equilateralRotationPow i)
    (equilateralMixture_equilateralRotationPow i) (isStrictLocalMax_of_neg_def_quadratic
      (by linarith [log_two_lt_three_div_four]) (by linarith [log_two_lt_three_div_four])
      fun _ hh ↦ abs_equilateralMixture_sub_quadratic_half_mean_zero_le hh)
/-- Each outer midpoint $\mu_i / 2$ belongs to `modes equilateralMixture`. -/
theorem half_mean_mem_modes_equilateralMixture (i : Fin 3) :
    (1 / 2 : ℝ) • equilateralMeans i ∈ modes equilateralMixture :=
  mem_modes_iff.mpr (isStrictLocalMax_equilateralMixture_half_mean i).1

/-- Each quarter-radius point $\mu_i / 4$ is a strict saddle point (neither a local maximum nor a
local minimum) of `equilateralMixture`. -/
theorem not_isLocalExtr_equilateralMixture_quarter_mean (i : Fin 3) :
    ¬ IsLocalMax equilateralMixture ((1 / 4 : ℝ) • equilateralMeans i) ∧
      ¬ IsLocalMin equilateralMixture ((1 / 4 : ℝ) • equilateralMeans i) := by
  let x₀ := (1 / 4 : ℝ) • equilateralMeans 0
  have hfx_pos : 0 < equilateralMixture x₀ := equilateralMixture_pos x₀
  have hstep {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
      ∃ t > 0, t ≤ 1 / 5 ∧ t < ε ∧ t ≤ c / 512 :=
    ⟨min (1 / 5) (min (ε / 2) (c / 512)), lt_min (by norm_num) (lt_min (half_pos hε)
      (by positivity)), min_le_left _ _, lt_of_le_of_lt (le_trans (min_le_right _ _)
      (min_le_left _ _)) (half_lt_self hε), le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have h0_max : ¬ IsLocalMax equilateralMixture x₀ := fun hmax ↦ by
    obtain ⟨ε, hε, hle⟩ := Metric.eventually_nhds_iff.mp hmax
    obtain ⟨t, ht_pos, ht5, htε, hteig⟩ :=
      hstep hε (by linarith [two_div_three_lt_log_two] : 0 < 3 / 2 * Real.log 2 - 1)
    let h : EuclideanSpace ℝ (Fin 2) := !₂[t, 0]
    have hnorm : ‖h‖ = t := (sq_eq_sq₀ (norm_nonneg _) ht_pos.le).mp
      (by simp only [h, norm_sq_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
    have hub := (abs_sub_le_iff.mp
      (abs_equilateralMixture_sub_quadratic_quarter_mean_zero_le (hnorm.trans_le ht5))).2
    simp only [h, Matrix.cons_val_zero, Matrix.cons_val_one, hnorm] at hub
    have hgt := mul_pos (mul_pos hfx_pos (sq_pos_of_pos ht_pos))
      (by linarith : 0 < (3 / 2 * Real.log 2 - 1) / 2 - 128 * t)
    linarith [hle (by simpa [dist_add_self_left, hnorm] using htε : dist (x₀ + h) x₀ < ε),
      show equilateralMixture x₀ / 2 * ((3 / 2 * Real.log 2 - 1) * t ^ 2 +
        (Real.log 2 - 1) * 0 ^ 2) - 128 * equilateralMixture x₀ * t ^ 3 =
        equilateralMixture x₀ * t ^ 2 * ((3 / 2 * Real.log 2 - 1) / 2 - 128 * t) by ring]
  have h0_min : ¬ IsLocalMin equilateralMixture x₀ := fun hmin ↦ by
    obtain ⟨ε, hε, hge⟩ := Metric.eventually_nhds_iff.mp hmin
    obtain ⟨t, ht_pos, ht5, htε, hteig⟩ :=
      hstep hε (by linarith [log_two_lt_three_div_four] : 0 < 1 - Real.log 2)
    let h : EuclideanSpace ℝ (Fin 2) := !₂[0, t]
    have hnorm : ‖h‖ = t := (sq_eq_sq₀ (norm_nonneg _) ht_pos.le).mp
      (by simp only [h, norm_sq_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
    have hub := (abs_sub_le_iff.mp
      (abs_equilateralMixture_sub_quadratic_quarter_mean_zero_le (hnorm.trans_le ht5))).1
    simp only [h, Matrix.cons_val_zero, Matrix.cons_val_one, hnorm] at hub
    have hlt := mul_neg_of_pos_of_neg (mul_pos hfx_pos (sq_pos_of_pos ht_pos))
      (by linarith : (Real.log 2 - 1) / 2 + 128 * t < 0)
    linarith [hge (by simpa [dist_add_self_left, hnorm] using htε : dist (x₀ + h) x₀ < ε),
      show equilateralMixture x₀ / 2 * ((3 / 2 * Real.log 2 - 1) * 0 ^ 2 +
        (Real.log 2 - 1) * t ^ 2) + 128 * equilateralMixture x₀ * t ^ 3 =
        equilateralMixture x₀ * t ^ 2 * ((Real.log 2 - 1) / 2 + 128 * t) by ring]
  rw [← equilateralRotationPow_smul_zero i (1 / 4)]
  let L := equilateralRotationPow i
  have hdistL (z : EuclideanSpace ℝ (Fin 2)) : dist (L z) (L x₀) = dist z x₀ := by
    rw [dist_eq_norm, ← map_sub, L.norm_map, ← dist_eq_norm]
  refine ⟨fun hmax ↦ h0_max ?_, fun hmin ↦ h0_min ?_⟩
  · obtain ⟨ε, hε, hle⟩ := Metric.eventually_nhds_iff.mp hmax
    refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun z hz ↦ ?_⟩
    have hz' := hle (by rwa [hdistL] : dist (L z) (L x₀) < ε)
    rwa [equilateralMixture_equilateralRotationPow,
      equilateralMixture_equilateralRotationPow] at hz'
  · obtain ⟨ε, hε, hge⟩ := Metric.eventually_nhds_iff.mp hmin
    refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun z hz ↦ ?_⟩
    have hz' := hge (by rwa [hdistL] : dist (L z) (L x₀) < ε)
    rwa [equilateralMixture_equilateralRotationPow,
      equilateralMixture_equilateralRotationPow] at hz'

/-! ### Four-Element Mode Subset and Covariance-Whitening Transport -/

/-- Enumeration of the four strict modes $0, \mu_0 / 2, \mu_1 / 2, \mu_2 / 2$ of
`equilateralMixture`. -/
noncomputable def equilateralFourModes : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => (1 / 2 : ℝ) • equilateralMeans 0
  | 2 => (1 / 2 : ℝ) • equilateralMeans 1
  | 3 => (1 / 2 : ℝ) • equilateralMeans 2
@[simp, grind =] theorem equilateralFourModes_zero : equilateralFourModes 0 = 0 := rfl
@[simp, grind =] theorem equilateralFourModes_one :
    equilateralFourModes 1 = (1 / 2 : ℝ) • equilateralMeans 0 := rfl
@[simp, grind =] theorem equilateralFourModes_two :
    equilateralFourModes 2 = (1 / 2 : ℝ) • equilateralMeans 1 := rfl
@[simp, grind =] theorem equilateralFourModes_three :
    equilateralFourModes 3 = (1 / 2 : ℝ) • equilateralMeans 2 := rfl
/-- The four points $0, \mu_0 / 2, \mu_1 / 2, \mu_2 / 2$ are pairwise distinct. -/
theorem equilateralFourModes_injective : Function.Injective equilateralFourModes := by
  have hzero_ne (i : Fin 3) :
      (0 : EuclideanSpace ℝ (Fin 2)) ≠ (1 / 2 : ℝ) • equilateralMeans i := fun heq ↦ by
    have hn := congrArg norm heq
    rw [norm_zero, norm_smul, Real.norm_eq_abs, norm_equilateralMeans,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hn; linarith [equilateralRadius_pos]
  have hhalf_ne {i j : Fin 3} (hij : i ≠ j) :
      (1 / 2 : ℝ) • equilateralMeans i ≠ (1 / 2 : ℝ) • equilateralMeans j := fun heq ↦ by
    have hd : ‖(1 / 2 : ℝ) • equilateralMeans i - (1 / 2 : ℝ) • equilateralMeans j‖ ^ 2 = 0 := by
      rw [heq, sub_self, norm_zero, sq]; ring
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_equilateralMeans_sub_sq_of_ne hij] at hd
    nlinarith [sq_pos_of_pos equilateralRadius_pos]
  intro a b hab
  fin_cases a <;> fin_cases b <;> first
    | rfl | exact (hzero_ne _ hab).elim | exact (hzero_ne _ hab.symm).elim
    | exact (hhalf_ne (by decide) hab).elim
/-- Every point of `equilateralFourModes` belongs to `modes equilateralMixture`. -/
theorem equilateralFourModes_mem_modes (k : Fin 4) :
    equilateralFourModes k ∈ modes equilateralMixture := by
  fin_cases k <;> [exact zero_mem_modes_equilateralMixture;
    exact half_mean_mem_modes_equilateralMixture 0;
    exact half_mean_mem_modes_equilateralMixture 1;
    exact half_mean_mem_modes_equilateralMixture 2]

/-- Explicit `Finset` of cardinality $4$ consisting of the four strict modes of
`equilateralMixture`. -/
noncomputable def equilateralModeFinset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.map ⟨equilateralFourModes, equilateralFourModes_injective⟩
theorem equilateralModeFinset_def : equilateralModeFinset =
    Finset.univ.map ⟨equilateralFourModes, equilateralFourModes_injective⟩ := rfl
/-- `equilateralModeFinset` has cardinality $4$. -/
@[simp] theorem card_equilateralModeFinset : equilateralModeFinset.card = 4 := by
  simp [equilateralModeFinset]
/-- Set coercion of `equilateralModeFinset` as $\{0, \mu_0/2, \mu_1/2, \mu_2/2\}$. -/
theorem coe_equilateralModeFinset :
    (equilateralModeFinset : Set (EuclideanSpace ℝ (Fin 2))) =
      {0, (1 / 2 : ℝ) • equilateralMeans 0, (1 / 2 : ℝ) • equilateralMeans 1,
        (1 / 2 : ℝ) • equilateralMeans 2} := by
  ext x; simp only [equilateralModeFinset, Finset.coe_map, Function.Embedding.coeFn_mk,
    Finset.coe_univ, Set.image_univ, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ by subst hk; fin_cases k <;> simp, ?_⟩
  rintro (rfl | rfl | rfl | rfl) <;>
    [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
/-- `equilateralModeFinset` is contained in `modes equilateralMixture`. -/
theorem equilateralModeFinset_subset_modes :
    (equilateralModeFinset : Set (EuclideanSpace ℝ (Fin 2))) ⊆ modes equilateralMixture := by
  intro z hz; rw [equilateralModeFinset, Finset.coe_map, Finset.coe_univ, Set.image_univ] at hz
  rcases hz with ⟨k, rfl⟩; exact equilateralFourModes_mem_modes k
/-- Lower bound `4 ≤ (modes equilateralMixture).ncard` whenever `modes equilateralMixture` is
finite. -/
theorem four_le_ncard_modes_equilateralMixture (hfin : (modes equilateralMixture).Finite) :
    4 ≤ (modes equilateralMixture).ncard := by
  calc 4 = (equilateralModeFinset : Set (EuclideanSpace ℝ (Fin 2))).ncard := by
        rw [Set.ncard_coe_finset, card_equilateralModeFinset]
    _ ≤ (modes equilateralMixture).ncard :=
        Set.ncard_le_ncard equilateralModeFinset_subset_modes hfin

/-- Unwhitening any triple $\nu$ via `(whiteningCLE hS).symm` recovers $\nu$ as its whitened
means. -/
theorem whitenedMeans_whiteningCLE_symm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (ν : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    whitenedMeans S (fun i ↦ (whiteningCLE hS).symm (ν i)) = ν := by
  ext i k; rw [← whiteningCLE_mean hS, (whiteningCLE hS).apply_symm_apply]
/-- For any positive-definite $S$ on $\mathbb{R}^2$, unwhitening `equilateralMeans` yields acute
whitened means and an explicit four-element `Finset` inside `modes`. -/
theorem exists_finset_card_four_subset_modes_equilateral_whitened
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    let μ := fun i ↦ (whiteningCLE hS).symm (equilateralMeans i)
    IsAcuteTriangle (whitenedMeans S μ) ∧
      ∃ M : Finset (EuclideanSpace ℝ (Fin 2)), M.card = 4 ∧
        (M : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          modes (homoscedasticThreeMixture S μ uniformThreeWeights) := by
  intro μ
  have hν : whitenedMeans S μ = equilateralMeans := whitenedMeans_whiteningCLE_symm hS _
  refine ⟨hν ▸ isAcuteTriangle_equilateralMeans, ?_⟩
  let e : Fin 4 ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨fun k ↦ (whiteningCLE hS).symm (equilateralFourModes k),
      (whiteningCLE hS).symm.injective.comp equilateralFourModes_injective⟩
  refine ⟨Finset.univ.map e, by simp, fun z hz ↦ ?_⟩
  rw [Finset.coe_map, Finset.coe_univ, Set.image_univ] at hz; rcases hz with ⟨k, rfl⟩
  have hmem : equilateralFourModes k ∈
      modes (homoscedasticThreeMixture 1 (whitenedMeans S μ) uniformThreeWeights) := by
    rw [hν, ← equilateralMixture_def]; exact equilateralFourModes_mem_modes k
  exact ((modesWhiteningEquiv hS μ uniformThreeWeights).symm ⟨equilateralFourModes k, hmem⟩).2
/-- For any positive-definite $S$ on $\mathbb{R}^2$, the unwhitened equilateral mixture attains at
least $4$ modes whenever its mode set is finite. -/
theorem four_le_ncard_modes_equilateral_whitened {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (hfin : (modes (homoscedasticThreeMixture S
      (fun i ↦ (whiteningCLE hS).symm (equilateralMeans i)) uniformThreeWeights)).Finite) :
    4 ≤ (modes (homoscedasticThreeMixture S
      (fun i ↦ (whiteningCLE hS).symm (equilateralMeans i)) uniformThreeWeights)).ncard := by
  let μ := fun i ↦ (whiteningCLE hS).symm (equilateralMeans i)
  have hfin' : (modes equilateralMixture).Finite := by
    have := (modes_homoscedasticThreeMixture_finite_iff hS μ uniformThreeWeights).mp hfin
    rwa [whitenedMeans_whiteningCLE_symm, ← equilateralMixture_def] at this
  rw [ncard_modes_homoscedasticThreeMixture hS μ uniformThreeWeights,
    whitenedMeans_whiteningCLE_symm, ← equilateralMixture_def]
  exact four_le_ncard_modes_equilateralMixture hfin'

/-! ### Separated Three-Mode Lower Bounds and Explicit Planar Witnesses -/

/-- Strict comparison $(e^{-1/2} + 2 e^{-81/2}) / (6\pi) < 1 / (6\pi)$ separating unit-sphere
values from component-center values. -/
theorem exp_sphere_bound_lt_one_div_six_pi :
    (Real.exp (-1 / 2) + 2 * Real.exp (-81 / 2)) / (6 * Real.pi) < 1 / (6 * Real.pi) := by
  have he1 : Real.exp (-1 / 2) ≤ 2 / 3 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
      (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])
  have he81 : Real.exp (-81 / 2) ≤ 2 / 83 := by
    rw [show (-81 / 2 : ℝ) = -(81 / 2 : ℝ) by ring, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
      (by linarith [Real.add_one_le_exp (81 / 2 : ℝ)])
  exact div_lt_div_of_pos_right (by linarith) (by positivity)
/-- Lower bound $f(\mu_i) \ge 1 / (6\pi)$ at each component mean for equal weights and isotropic
unit covariance on $\mathbb{R}^2$. -/
theorem one_div_six_pi_le_homoscedasticThreeMixture_mean
    (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    1 / (6 * Real.pi) ≤ homoscedasticThreeMixture 1 μ uniformThreeWeights (μ i) := by
  rw [homoscedasticThreeMixture_one_uniform_apply]
  have h1 : (1 : ℝ) ≤ ∑ j : Fin 3, Real.exp (-‖μ i - μ j‖ ^ 2 / 2) := by
    have hle := Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (-‖μ i - μ j‖ ^ 2 / 2)).le)
      (Finset.mem_univ i)
    rwa [sub_self, norm_zero, show -(0 : ℝ) ^ 2 / 2 = 0 by norm_num, Real.exp_zero] at hle
  calc 1 / (6 * Real.pi) = (6 * Real.pi)⁻¹ * 1 := by ring
    _ ≤ (6 * Real.pi)⁻¹ * ∑ j : Fin 3, Real.exp (-‖μ i - μ j‖ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
/-- Upper bound $f(x) \le (e^{-1/2} + 2 e^{-81/2}) / (6\pi)$ on the unit sphere around $\mu_i$
whenever pairwise distances between distinct means are at least $10$. -/
theorem homoscedasticThreeMixture_le_of_mem_sphere {μ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hsep : ∀ i j, i ≠ j → 10 ≤ ‖μ i - μ j‖) (i : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.sphere (μ i) 1) :
    homoscedasticThreeMixture 1 μ uniformThreeWeights x ≤
      (Real.exp (-1 / 2) + 2 * Real.exp (-81 / 2)) / (6 * Real.pi) := by
  rw [Metric.mem_sphere, dist_eq_norm] at hx; rw [homoscedasticThreeMixture_one_uniform_apply]
  have hself : Real.exp (-‖x - μ i‖ ^ 2 / 2) = Real.exp (-1 / 2) := by rw [hx]; norm_num
  have hother (j : Fin 3) (hji : j ≠ i) :
      Real.exp (-‖x - μ j‖ ^ 2 / 2) ≤ Real.exp (-81 / 2) := by
    have htri : ‖μ i - μ j‖ ≤ ‖μ i - x‖ + ‖x - μ j‖ := by
      simpa using norm_add_le (μ i - x) (x - μ j)
    rw [norm_sub_rev (μ i) x, hx] at htri
    have h9 : 9 ≤ ‖x - μ j‖ := by linarith [hsep i j hji.symm]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hsum : ∑ j : Fin 3, Real.exp (-‖x - μ j‖ ^ 2 / 2) ≤
      Real.exp (-1 / 2) + 2 * Real.exp (-81 / 2) := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hself hother <;>
      simp only [Fin.sum_univ_three]
    · linarith [hself, hother 1 (by decide), hother 2 (by decide)]
    · linarith [hself, hother 0 (by decide), hother 2 (by decide)]
    · linarith [hself, hother 0 (by decide), hother 1 (by decide)]
  calc (6 * Real.pi)⁻¹ * ∑ j : Fin 3, Real.exp (-‖x - μ j‖ ^ 2 / 2)
      ≤ (6 * Real.pi)⁻¹ * (Real.exp (-1 / 2) + 2 * Real.exp (-81 / 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (Real.exp (-1 / 2) + 2 * Real.exp (-81 / 2)) / (6 * Real.pi) := by ring
/-- Open unit balls around means separated by pairwise distance at least $10$ are pairwise
disjoint. -/
theorem pairwise_disjoint_unit_ball_of_separated {μ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hsep : ∀ i j, i ≠ j → 10 ≤ ‖μ i - μ j‖) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (Metric.ball (μ i) 1) (Metric.ball (μ j) 1) :=
  Metric.ball_disjoint_ball (by rw [dist_eq_norm]; linarith [hsep i j hij])
/-- On each closed unit ball around $\mu_i$, a separated three-component mixture attains its
maximum at an interior point belonging to `modes`. -/
theorem exists_mem_ball_mem_modes_of_separated {μ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hsep : ∀ i j, i ≠ j → 10 ≤ ‖μ i - μ j‖) (i : Fin 3) :
    ∃ x ∈ Metric.ball (μ i) 1,
      IsMaxOn (homoscedasticThreeMixture 1 μ uniformThreeWeights)
        (Metric.closedBall (μ i) 1) x ∧
      x ∈ modes (homoscedasticThreeMixture 1 μ uniformThreeWeights) := by
  let f := homoscedasticThreeMixture 1 μ uniformThreeWeights
  obtain ⟨x, hx_closed, hx_max⟩ := (isCompact_closedBall (μ i) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr (by norm_num))
    (continuous_homoscedasticThreeMixture 1 μ uniformThreeWeights).continuousOn
  have hx_ball : x ∈ Metric.ball (μ i) 1 :=
    Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hx_closed) fun heq ↦ by
      have hub := homoscedasticThreeMixture_le_of_mem_sphere hsep i (Metric.mem_sphere.mpr heq)
      have hlb := one_div_six_pi_le_homoscedasticThreeMixture_mean μ i
      have hcenter : f (μ i) ≤ f x := hx_max (Metric.mem_closedBall_self (by norm_num))
      linarith [exp_sphere_bound_lt_one_div_six_pi])
  exact ⟨x, hx_ball, hx_max, mem_modes_iff.mpr (hx_max.isLocalMax
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx_ball) Metric.ball_subset_closedBall))⟩
/-- Any isotropic equal-weight planar mixture with pairwise mean distances at least $10$ admits an
explicit three-element `Finset` inside `modes`. -/
theorem exists_finset_card_three_subset_modes_of_separated
    {μ : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hsep : ∀ i j, i ≠ j → 10 ≤ ‖μ i - μ j‖) :
    ∃ M : Finset (EuclideanSpace ℝ (Fin 2)), M.card = 3 ∧
      (M : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        modes (homoscedasticThreeMixture 1 μ uniformThreeWeights) := by
  choose x hx_ball _ hx_mode using exists_mem_ball_mem_modes_of_separated hsep
  have hinj : Function.Injective x := fun i j hij ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_unit_ball_of_separated hsep hne)
      (hx_ball i) (hij ▸ hx_ball j)
  refine ⟨Finset.univ.map ⟨x, hinj⟩, by simp, fun z hz ↦ ?_⟩
  rw [Finset.coe_map, Finset.coe_univ, Set.image_univ] at hz; rcases hz with ⟨i, rfl⟩
  exact hx_mode i
/-- Lower bound `3 ≤ (modes f).ncard` for separated planar means whenever `modes f` is finite. -/
theorem three_le_ncard_modes_of_separated {μ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hsep : ∀ i j, i ≠ j → 10 ≤ ‖μ i - μ j‖)
    (hfin : (modes (homoscedasticThreeMixture 1 μ uniformThreeWeights)).Finite) :
    3 ≤ (modes (homoscedasticThreeMixture 1 μ uniformThreeWeights)).ncard := by
  obtain ⟨M, hcard, hsub⟩ := exists_finset_card_three_subset_modes_of_separated hsep
  calc 3 = (M : Set (EuclideanSpace ℝ (Fin 2))).ncard := by rw [Set.ncard_coe_finset, hcard]
    _ ≤ (modes (homoscedasticThreeMixture 1 μ uniformThreeWeights)).ncard :=
        Set.ncard_le_ncard hsub hfin

/-- Unwhitening any separated planar triple $\nu$ produces an explicit three-element `Finset`
inside `modes` for positive-definite covariance $S$. -/
theorem exists_finset_card_three_subset_modes_whitened_of_separated
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {ν : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hsep : ∀ i j, i ≠ j → 10 ≤ ‖ν i - ν j‖) :
    ∃ M : Finset (EuclideanSpace ℝ (Fin 2)), M.card = 3 ∧
      (M : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        modes (homoscedasticThreeMixture S (fun i ↦ (whiteningCLE hS).symm (ν i))
          uniformThreeWeights) := by
  let μ := fun i ↦ (whiteningCLE hS).symm (ν i)
  have hν : whitenedMeans S μ = ν := whitenedMeans_whiteningCLE_symm hS ν
  obtain ⟨M₀, hcard₀, hsub₀⟩ := exists_finset_card_three_subset_modes_of_separated hsep
  refine ⟨M₀.map ⟨(whiteningCLE hS).symm, (whiteningCLE hS).symm.injective⟩,
    by simp [hcard₀], fun z hz ↦ ?_⟩
  rw [Finset.coe_map, Set.mem_image] at hz; rcases hz with ⟨y, hy, rfl⟩
  have hmem : y ∈ modes (homoscedasticThreeMixture 1 (whitenedMeans S μ) uniformThreeWeights) :=
    hν ▸ hsub₀ hy
  exact ((modesWhiteningEquiv hS μ uniformThreeWeights).symm ⟨y, hmem⟩).2

private lemma three_le_ncard_modes_whitened_of_separated {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {ν : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hsep : ∀ i j, i ≠ j → 10 ≤ ‖ν i - ν j‖)
    (hfin : (modes (homoscedasticThreeMixture S
      (fun i ↦ (whiteningCLE hS).symm (ν i)) uniformThreeWeights)).Finite) :
    3 ≤ (modes (homoscedasticThreeMixture S
      (fun i ↦ (whiteningCLE hS).symm (ν i)) uniformThreeWeights)).ncard := by
  let μ := fun i ↦ (whiteningCLE hS).symm (ν i)
  have hfin' : (modes (homoscedasticThreeMixture 1 ν uniformThreeWeights)).Finite := by
    have := (modes_homoscedasticThreeMixture_finite_iff hS μ uniformThreeWeights).mp hfin
    rwa [whitenedMeans_whiteningCLE_symm] at this
  rw [ncard_modes_homoscedasticThreeMixture hS μ uniformThreeWeights,
    whitenedMeans_whiteningCLE_symm]
  exact three_le_ncard_modes_of_separated hsep hfin'

private lemma ten_le_norm_of_sq {u : EuclideanSpace ℝ (Fin 2)}
    (hsq : 100 ≤ u 0 ^ 2 + u 1 ^ 2) : 10 ≤ ‖u‖ := by
  have h1 : (10 : ℝ) ^ 2 ≤ ‖u‖ ^ 2 := by rw [norm_sq_fin_two]; linarith
  nlinarith [norm_nonneg u]

/-- Separated planar obtuse-triangle means $(-10, 0)$, $(0, 1)$, $(10, 0)$. -/
noncomputable def obtuseSeparatedMeans : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[-10, 0]
  | 1 => !₂[0, 1]
  | 2 => !₂[10, 0]
@[simp, grind =] theorem obtuseSeparatedMeans_zero : obtuseSeparatedMeans 0 = !₂[-10, 0] := rfl
@[simp, grind =] theorem obtuseSeparatedMeans_one : obtuseSeparatedMeans 1 = !₂[0, 1] := rfl
@[simp, grind =] theorem obtuseSeparatedMeans_two : obtuseSeparatedMeans 2 = !₂[10, 0] := rfl
/-- `obtuseSeparatedMeans` forms an obtuse triangle in $\mathbb{R}^2$. -/
theorem isObtuseTriangle_obtuseSeparatedMeans : IsObtuseTriangle obtuseSeparatedMeans := by
  rw [isObtuseTriangle_iff_vertexCoeff, ← gramCyclicSum_vertexCoeff_pos_iff,
    gramCyclicSum_vertexCoeff_eq, norm_sq_fin_two, norm_sq_fin_two, inner_fin_two]
  refine ⟨by norm_num, 1, ?_⟩
  rw [vertexCoeff_eq_inner obtuseSeparatedMeans (by decide : (1 : Fin 3) ≠ 0)
    (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2), inner_fin_two]; norm_num
/-- Distinct vertices of `obtuseSeparatedMeans` have Euclidean distance at least $10$. -/
theorem ten_le_norm_obtuseSeparatedMeans_sub {i j : Fin 3} (hij : i ≠ j) :
    10 ≤ ‖obtuseSeparatedMeans i - obtuseSeparatedMeans j‖ := by
  fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false] <;>
    exact ten_le_norm_of_sq (by norm_num)
/-- For any positive-definite $S$ on $\mathbb{R}^2$, unwhitening `obtuseSeparatedMeans` yields an
obtuse whitened-means mixture with at least $3$ modes whenever its mode set is finite. -/
theorem three_le_ncard_modes_obtuse_whitened {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    let μ := fun i ↦ (whiteningCLE hS).symm (obtuseSeparatedMeans i)
    IsObtuseTriangle (whitenedMeans S μ) ∧
      ((modes (homoscedasticThreeMixture S μ uniformThreeWeights)).Finite →
        3 ≤ (modes (homoscedasticThreeMixture S μ uniformThreeWeights)).ncard) :=
  ⟨by rw [whitenedMeans_whiteningCLE_symm]; exact isObtuseTriangle_obtuseSeparatedMeans,
    three_le_ncard_modes_whitened_of_separated hS (fun _ _ ↦ ten_le_norm_obtuseSeparatedMeans_sub)⟩

/-- Separated planar right-triangle means $(0, 0)$, $(10, 0)$, $(0, 10)$. -/
noncomputable def rightSeparatedMeans : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[10, 0]
  | 2 => !₂[0, 10]
@[simp, grind =] theorem rightSeparatedMeans_zero : rightSeparatedMeans 0 = !₂[0, 0] := rfl
@[simp, grind =] theorem rightSeparatedMeans_one : rightSeparatedMeans 1 = !₂[10, 0] := rfl
@[simp, grind =] theorem rightSeparatedMeans_two : rightSeparatedMeans 2 = !₂[0, 10] := rfl
/-- `rightSeparatedMeans` forms a right triangle in $\mathbb{R}^2$. -/
theorem isRightTriangle_rightSeparatedMeans : IsRightTriangle rightSeparatedMeans := by
  rw [isRightTriangle_iff_vertexCoeff, ← gramCyclicSum_vertexCoeff_pos_iff,
    gramCyclicSum_vertexCoeff_eq, norm_sq_fin_two, norm_sq_fin_two, inner_fin_two]
  refine ⟨by norm_num, 0, ?_⟩
  rw [vertexCoeff_eq_inner rightSeparatedMeans (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2), inner_fin_two]; norm_num
/-- Distinct vertices of `rightSeparatedMeans` have Euclidean distance at least $10$. -/
theorem ten_le_norm_rightSeparatedMeans_sub {i j : Fin 3} (hij : i ≠ j) :
    10 ≤ ‖rightSeparatedMeans i - rightSeparatedMeans j‖ := by
  fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false] <;>
    exact ten_le_norm_of_sq (by norm_num)
/-- For any positive-definite $S$ on $\mathbb{R}^2$, unwhitening `rightSeparatedMeans` yields a
right-triangle whitened-means mixture with at least $3$ modes whenever its mode set is finite. -/
theorem three_le_ncard_modes_right_whitened {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    let μ := fun i ↦ (whiteningCLE hS).symm (rightSeparatedMeans i)
    IsRightTriangle (whitenedMeans S μ) ∧
      ((modes (homoscedasticThreeMixture S μ uniformThreeWeights)).Finite →
        3 ≤ (modes (homoscedasticThreeMixture S μ uniformThreeWeights)).ncard) :=
  ⟨by rw [whitenedMeans_whiteningCLE_symm]; exact isRightTriangle_rightSeparatedMeans,
    three_le_ncard_modes_whitened_of_separated hS (fun _ _ ↦ ten_le_norm_rightSeparatedMeans_sub)⟩

/-- Separated collinear planar means $(-10, 0)$, $(0, 0)$, $(10, 0)$. -/
noncomputable def collinearSeparatedMeans : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[-10, 0]
  | 1 => !₂[0, 0]
  | 2 => !₂[10, 0]
@[simp, grind =] theorem collinearSeparatedMeans_zero :
    collinearSeparatedMeans 0 = !₂[-10, 0] := rfl
@[simp, grind =] theorem collinearSeparatedMeans_one :
    collinearSeparatedMeans 1 = !₂[0, 0] := rfl
@[simp, grind =] theorem collinearSeparatedMeans_two :
    collinearSeparatedMeans 2 = !₂[10, 0] := rfl
/-- The points `collinearSeparatedMeans` are collinear in $\mathbb{R}^2$. -/
theorem collinear_collinearSeparatedMeans :
    Collinear ℝ (Set.range collinearSeparatedMeans) := by
  rw [← gramCyclicSum_vertexCoeff_eq_zero_iff, gramCyclicSum_vertexCoeff_eq, norm_sq_fin_two,
    norm_sq_fin_two, inner_fin_two]; norm_num
/-- Distinct vertices of `collinearSeparatedMeans` have Euclidean distance at least $10$. -/
theorem ten_le_norm_collinearSeparatedMeans_sub {i j : Fin 3} (hij : i ≠ j) :
    10 ≤ ‖collinearSeparatedMeans i - collinearSeparatedMeans j‖ := by
  fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false] <;>
    exact ten_le_norm_of_sq (by norm_num)
/-- For any positive-definite $S$ on $\mathbb{R}^2$, unwhitening `collinearSeparatedMeans` yields a
collinear whitened-means mixture with at least $3$ modes whenever its mode set is finite. -/
theorem three_le_ncard_modes_collinear_whitened {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    let μ := fun i ↦ (whiteningCLE hS).symm (collinearSeparatedMeans i)
    Collinear ℝ (Set.range (whitenedMeans S μ)) ∧
      ((modes (homoscedasticThreeMixture S μ uniformThreeWeights)).Finite →
        3 ≤ (modes (homoscedasticThreeMixture S μ uniformThreeWeights)).ncard) :=
  ⟨by rw [whitenedMeans_whiteningCLE_symm]; exact collinear_collinearSeparatedMeans,
    three_le_ncard_modes_whitened_of_separated hS
      (fun _ _ ↦ ten_le_norm_collinearSeparatedMeans_sub)⟩

end Papers.arxiv_2610_15369
