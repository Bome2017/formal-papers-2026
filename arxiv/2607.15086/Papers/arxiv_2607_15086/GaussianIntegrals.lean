module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddy de Leon, Caroline Lasser,
   "Residual-Based Time Discretization on Nonlinear Approximation Manifolds: Analysis and
   Gaussian Applications", arXiv:2607.15086 (v1), https://arxiv.org/abs/2607.15086v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexGaussian
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2607_15086.LpMultiplication

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian Basis Identities, Integral Formulas, and Wirtinger Gradients

Formalization of the multivariate Siegel-half-space Gaussian realization, its spatial Laplacian
and Schrödinger operator action, the univariate holomorphic gradient in `L²(ℝ, ℂ)` with its
parametrize-then basis-sum residual instantiation, closed-form monomial Gaussian moments and
derivatives, general Gaussian-weighted inner products and Wirtinger gradients, and polynomial-
Gaussian pairing coefficients and Wirtinger gradients.

## Main declarations

* **Multivariate Gaussians & Schrödinger action**:
  `Papers.arxiv_2607_15086.IsSiegelWidthMatrix`,
  `Papers.arxiv_2607_15086.isSiegelWidthMatrix_iff_isSymm_posDef_re`,
  `Papers.arxiv_2607_15086.isSiegelWidthMatrix_one_iff`,
  `Papers.arxiv_2607_15086.isSiegelWidthMatrix_one_matrix`,
  `Papers.arxiv_2607_15086.mvParamGaussian`,
  `Papers.arxiv_2607_15086.integrable_mvParamGaussian`,
  `Papers.arxiv_2607_15086.memLp_mvParamGaussian`,
  `Papers.arxiv_2607_15086.mvParamGaussianLp`,
  `Papers.arxiv_2607_15086.mvSchrodingerActionFactor`,
  `Papers.arxiv_2607_15086.hasFDerivAt_mvParamGaussian`,
  `Papers.arxiv_2607_15086.laplacian_mvParamGaussian`,
  `Papers.arxiv_2607_15086.mvParamGaussian_schrodinger_action`.
* **Univariate holomorphic gradient & monomial moments**:
  `Papers.arxiv_2607_15086.hasFDerivAt_paramGaussian`,
  `Papers.arxiv_2607_15086.fderiv_paramGaussian_apply`,
  `Papers.arxiv_2607_15086.paramGaussianBasisLp`,
  `Papers.arxiv_2607_15086.paramGaussianBasisVec`,
  `Papers.arxiv_2607_15086.paramGaussianBasisVec_mem_lpMulDomain`,
  `Papers.arxiv_2607_15086.hasFDerivAt_paramGaussianBasisLp`,
  `Papers.arxiv_2607_15086.fderiv_paramGaussianBasisLp_eq_sum_lpMulOp`,
  `Papers.arxiv_2607_15086.norm_sq_paramGaussianLp`,
  `Papers.arxiv_2607_15086.optDiscrResidual_paramGaussian_basisSum_eq`,
  `Papers.arxiv_2607_15086.iteratedDeriv_gaussianMoment_zero_middle`,
  `Papers.arxiv_2607_15086.gaussianMoment_formula`,
  `Papers.arxiv_2607_15086.deriv_gaussianMoment_left`,
  `Papers.arxiv_2607_15086.deriv_gaussianMoment_middle`,
  `Papers.arxiv_2607_15086.deriv_gaussianMoment_right`.
* **Gaussian inner products & Wirtinger gradients**:
  `Papers.arxiv_2607_15086.gaussianIntegral`,
  `Papers.arxiv_2607_15086.inner_mul_paramGaussian_eq_gaussianIntegral`,
  `Papers.arxiv_2607_15086.wirtingerDeriv_gaussianIntegral`,
  `Papers.arxiv_2607_15086.wirtingerDeriv_inner_mul_paramGaussian_left`,
  `Papers.arxiv_2607_15086.wirtingerDeriv_inner_mul_paramGaussian_right`,
  `Papers.arxiv_2607_15086.polyPairingCoeff`,
  `Papers.arxiv_2607_15086.inner_evalParamGaussianLp_eq_polyPairingCoeff`,
  `Papers.arxiv_2607_15086.wirtingerDeriv_polyPairingCoeff_left`,
  `Papers.arxiv_2607_15086.wirtingerDeriv_polyPairingCoeff_right`,
  `Papers.arxiv_2607_15086.wirtingerDeriv_inner_polyParamGaussian_left`,
  `Papers.arxiv_2607_15086.wirtingerDeriv_inner_polyParamGaussian_right`.

## Source correspondence

Corresponds to Sections 3.3, 5.1, 5.2, and Appendix C.1 of `main.tex`
(`arXiv:2607.15086v1`), under standard Lean axioms:
* `\label{eq:f_condition_L}` and `\label{eq:grad_b}` (Section 3.3, Remark on Schrödinger action
  for Siegel Gaussians): `IsSiegelWidthMatrix`, `mvParamGaussian`, `mvSchrodingerActionFactor`,
  `laplacian_mvParamGaussian`, `mvParamGaussian_schrodinger_action`, `paramGaussianBasisLp`,
  `hasFDerivAt_paramGaussianBasisLp`, `optDiscrResidual_paramGaussian_basisSum_eq`.
* `\label{eq:Gn}`, and `\label{app:Gauss}`
  (Section 5.1 and Appendix C.1): `iteratedDeriv_gaussianMoment_zero_middle`,
  `gaussianMoment_formula`, `deriv_gaussianMoment_left`, `deriv_gaussianMoment_middle`,
  `deriv_gaussianMoment_right`.
* `\label{sec:GH}` and `\label{Prop:inner_prod_xi_eta}` (Section 5.2, general and polynomial
  Gaussian inner-product formulas and Wirtinger gradients): `gaussianIntegral`,
  `inner_mul_paramGaussian_eq_gaussianIntegral`, `wirtingerDeriv_gaussianIntegral`,
  `wirtingerDeriv_inner_mul_paramGaussian_left`, `wirtingerDeriv_inner_mul_paramGaussian_right`,
  `polyPairingCoeff`, `inner_evalParamGaussianLp_eq_polyPairingCoeff`,
  `wirtingerDeriv_polyPairingCoeff_left`, `wirtingerDeriv_polyPairingCoeff_right`,
  `wirtingerDeriv_inner_polyParamGaussian_left`, `wirtingerDeriv_inner_polyParamGaussian_right`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15086

open Complex Filter MeasureTheory Polynomial
open scoped ComplexConjugate InnerProductSpace Laplacian Matrix Topology

/-! ### 1. Multivariate Gaussians, Siegel Half-Space, and Schrödinger Action -/

section MultivariateGaussian

/-- Complex `d × d` matrices in the Siegel half-space (`A.transpose = A` and positive-definite
entrywise real part). -/
def IsSiegelWidthMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  A.transpose = A ∧ ∀ y : Fin d → ℝ, y ≠ 0 → 0 < ∑ i, ∑ j, y i * (A i j).re * y j

lemma isSiegelWidthMatrix_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : IsSiegelWidthMatrix A ↔
    A.transpose = A ∧ ∀ y : Fin d → ℝ, y ≠ 0 → 0 < ∑ i, ∑ j, y i * (A i j).re * y j := Iff.rfl

@[simp, grind =] lemma isSiegelWidthMatrix_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    IsSiegelWidthMatrix A ↔ A.transpose = A ∧
      ∀ y : Fin d → ℝ, y ≠ 0 → 0 < ∑ i, ∑ j, y i * (A i j).re * y j := Iff.rfl

lemma IsSiegelWidthMatrix.transpose_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsSiegelWidthMatrix A) : A.transpose = A := hA.1

lemma IsSiegelWidthMatrix.quadForm_re_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsSiegelWidthMatrix A) {y : Fin d → ℝ} (hy : y ≠ 0) :
    0 < ∑ i, ∑ j, y i * (A i j).re * y j := hA.2 y hy

/-- Equivalence between `IsSiegelWidthMatrix A` and `A.IsSymm ∧ (A.map Complex.re).PosDef`. -/
theorem isSiegelWidthMatrix_iff_isSymm_posDef_re {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    IsSiegelWidthMatrix A ↔ A.IsSymm ∧ (A.map Complex.re).PosDef := by
  rw [isSiegelWidthMatrix_iff, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hT, hp⟩ ↦ ⟨hT, ?_, fun y hy ↦ ?_⟩, fun ⟨hT, _, hp⟩ ↦ ⟨hT, fun y hy ↦ ?_⟩⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
    exact congrArg Complex.re (congrFun (congrFun hT i) j)
  · simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hp y hy
  · simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hp hy

/-- For `d = 1`, `IsSiegelWidthMatrix` on `Matrix.of fun _ _ ↦ a` reduces to `0 < a.re`. -/
theorem isSiegelWidthMatrix_one_iff (a : ℂ) :
    IsSiegelWidthMatrix (Matrix.of fun _ _ : Fin 1 ↦ a) ↔ 0 < a.re := by
  rw [isSiegelWidthMatrix_iff]
  refine ⟨fun ⟨_, hp⟩ ↦ by simpa using hp (fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h 0)),
    fun ha ↦ ⟨by ext i j; rfl, fun y hy ↦ ?_⟩⟩
  have hy0 : y 0 ≠ 0 := fun h ↦ hy (funext fun i ↦ by fin_cases i; exact h)
  simpa using (show 0 < y 0 * a.re * y 0 by nlinarith [sq_pos_of_ne_zero hy0])

/-- The identity matrix belongs to `IsSiegelWidthMatrix` for every dimension `d`. -/
theorem isSiegelWidthMatrix_one_matrix (d : ℕ) :
    IsSiegelWidthMatrix (1 : Matrix (Fin d) (Fin d) ℂ) := by
  refine ⟨Matrix.transpose_one, fun y hy ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, y i ≠ 0 := by by_contra h; push Not at h; exact hy (funext h)
  rw [show (∑ i, ∑ j, y i * ((1 : Matrix (Fin d) (Fin d) ℂ) i j).re * y j) = ∑ i, (y i) ^ 2 from
    Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.one_apply, apply_ite Complex.re, sq]]
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (y i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

/-- Multivariate parametric complex Gaussian on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def mvParamGaussian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (κ : Fin d → ℂ)
    (γ : ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (-∑ i, ∑ j, (x i : ℂ) * A i j * (x j : ℂ) + ∑ i, κ i * (x i : ℂ) + γ)

theorem mvParamGaussian_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (κ : Fin d → ℂ) (γ : ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : mvParamGaussian A κ γ x = Complex.exp
      (-∑ i, ∑ j, (x i : ℂ) * A i j * (x j : ℂ) + ∑ i, κ i * (x i : ℂ) + γ) := by rfl

@[simp, grind =] theorem mvParamGaussian_mul_mvParamGaussian {d : ℕ}
    (A₁ A₂ : Matrix (Fin d) (Fin d) ℂ) (κ₁ κ₂ : Fin d → ℂ) (γ₁ γ₂ : ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mvParamGaussian A₁ κ₁ γ₁ x * mvParamGaussian A₂ κ₂ γ₂ x =
      mvParamGaussian (A₁ + A₂) (κ₁ + κ₂) (γ₁ + γ₂) x := by
  simp only [mvParamGaussian_def, ← Complex.exp_add, Matrix.add_apply, Pi.add_apply]
  congr 1; simp only [mul_add, add_mul, Finset.sum_add_distrib]; ring

@[simp, grind =] theorem star_mvParamGaussian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (κ : Fin d → ℂ) (γ : ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    star (mvParamGaussian A κ γ x) =
      mvParamGaussian (A.map star) (fun i ↦ star (κ i)) (star γ) x := by
  rw [mvParamGaussian_def, mvParamGaussian_def, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_add, map_neg, map_sum, map_mul, Complex.conj_ofReal, Matrix.map_apply]

/-- Continuity of the multivariate parametric complex Gaussian `mvParamGaussian A κ γ`. -/
theorem continuous_mvParamGaussian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (κ : Fin d → ℂ)
    (γ : ℂ) : Continuous (mvParamGaussian A κ γ) := by
  rw [show mvParamGaussian A κ γ = fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp
      (-∑ i, ∑ j, (x i : ℂ) * A i j * (x j : ℂ) + ∑ i, κ i * (x i : ℂ) + γ) from
    funext (mvParamGaussian_def A κ γ)]
  have hc (i : Fin d) :=
    Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
  refine Complex.continuous_exp.comp (((Continuous.neg (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ ((hc i).mul continuous_const).mul (hc j))).add
    (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hc i))).add continuous_const)

/-- Every multivariate parametric complex Gaussian is everywhere nonzero. -/
theorem mvParamGaussian_ne_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (κ : Fin d → ℂ)
    (γ : ℂ) (x : EuclideanSpace ℝ (Fin d)) : mvParamGaussian A κ γ x ≠ 0 := by
  rw [mvParamGaussian_def]; exact Complex.exp_ne_zero _

/-- In dimension `d = 1`, `mvParamGaussian` agrees with `Complex.paramGaussian`. -/
theorem mvParamGaussian_one (a κ₀ γ : ℂ) (x : EuclideanSpace ℝ (Fin 1)) :
    mvParamGaussian (Matrix.of fun _ _ : Fin 1 ↦ a) (fun _ ↦ κ₀) γ x =
      Complex.paramGaussian a κ₀ γ (x 0) := by
  rw [mvParamGaussian_def, Complex.paramGaussian_def]; simp [sq]; ring_nf

private lemma exists_pos_quadForm_coercive {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsSiegelWidthMatrix A) : ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      c * ‖x‖ ^ 2 ≤ ∑ i, ∑ j, x i * (A i j).re * x j := by
  by_cases hd : d = 0
  · subst hd; exact ⟨1, one_pos, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    let Q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i, ∑ j, x i * (A i j).re * x j
    have hQ_cont : Continuous Q := continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).mul continuous_const).mul
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)
    obtain ⟨u, huS, hu_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
      ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1, by simp⟩ hQ_cont.continuousOn
    have hu_ne : (fun i ↦ u i) ≠ 0 := fun h ↦ by
      have hu_norm : ‖u‖ = 1 := by simpa using huS
      rw [show u = 0 from by ext i; exact congrFun h i, norm_zero] at hu_norm
      exact zero_ne_one hu_norm
    refine ⟨Q u, hA.quadForm_re_pos hu_ne, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx, Q]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hQy : Q u ≤ Q ((‖x‖⁻¹) • x) := hu_min (by simp [norm_smul, inv_mul_cancel₀ hxn.ne'])
      rw [show Q ((‖x‖⁻¹) • x) = (‖x‖ ^ 2)⁻¹ * Q x from by
        simp only [Q, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring] at hQy
      rwa [← le_mul_inv_iff₀ (sq_pos_of_pos hxn), mul_comm (Q x)]

/-- For `A` in `IsSiegelWidthMatrix A`, `mvParamGaussian A κ γ` is integrable. -/
theorem integrable_mvParamGaussian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsSiegelWidthMatrix A) (κ : Fin d → ℂ) (γ : ℂ) : Integrable (mvParamGaussian A κ γ) := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_quadForm_coercive hA
  let C : ℝ := Real.exp (γ.re + ∑ i : Fin d, (κ i).re ^ 2 / (2 * c))
  refine ((GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace (ι := Fin d)
      (b := ((c / 2 : ℝ) : ℂ)) (by simpa using half_pos hc_pos) 0 0).norm.const_mul C).mono'
    (continuous_mvParamGaussian A κ γ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnorm : ‖mvParamGaussian A κ γ x‖ = Real.exp (-∑ i, ∑ j,
      x i * (A i j).re * x j + ∑ i, (κ i).re * x i + γ.re) := by
    rw [mvParamGaussian_def, Complex.norm_exp]; congr 1
    simp [Complex.add_re, Complex.neg_re, Complex.re_sum, Complex.mul_re]
  have hre : (-((c / 2 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 +
      (0 : ℂ) * (⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫_ℝ : ℂ)).re = -(c * ‖x‖ ^ 2 / 2) := by
    rw [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      Complex.ofReal_re]; ring
  rw [hnorm, Complex.norm_exp, hre, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hcomp : ∑ i : Fin d, (κ i).re * x i ≤
      c * ‖x‖ ^ 2 / 2 + ∑ i : Fin d, (κ i).re ^ 2 / (2 * c) := by
    rw [hnorm_sq, div_eq_mul_inv, mul_comm (c * _), ← mul_assoc, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq : 0 ≤ (c * x i - (κ i).re) ^ 2 / (2 * c) := by positivity
    linarith [show c * (x i) ^ 2 / 2 + (κ i).re ^ 2 / (2 * c) - (κ i).re * x i =
      (c * x i - (κ i).re) ^ 2 / (2 * c) by field_simp [hc_pos.ne']; ring]
  linarith [hc_le x]

/-- For `A` in `IsSiegelWidthMatrix A`, `mvParamGaussian A κ γ` belongs to `L²(ℝ^d, ℂ)`. -/
theorem memLp_mvParamGaussian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsSiegelWidthMatrix A)
    (κ : Fin d → ℂ) (γ : ℂ) : MemLp (mvParamGaussian A κ γ) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (continuous_mvParamGaussian A κ γ).aestronglyMeasurable).mpr ?_
  have hA2 : IsSiegelWidthMatrix (A + A) := ⟨by simp [Matrix.transpose_add, hA.transpose_eq],
    fun y hy ↦ by
      rw [show (∑ i, ∑ j, y i * ((A + A) i j).re * y j) =
          2 * ∑ i, ∑ j, y i * (A i j).re * y j from by
        simp only [Matrix.add_apply, ← two_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, sub_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
      exact mul_pos two_pos (hA.quadForm_re_pos hy)⟩
  refine (integrable_mvParamGaussian hA2 (κ + κ) (γ + γ)).norm.congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← Complex.norm_pow, sq, mvParamGaussian_mul_mvParamGaussian]

/-- Canonical `L²(ℝ^d, ℂ)` embedding of `mvParamGaussian A κ γ`. -/
noncomputable def mvParamGaussianLp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (κ : Fin d → ℂ)
    (γ : ℂ) (hA : IsSiegelWidthMatrix A) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_mvParamGaussian hA κ γ).toLp (mvParamGaussian A κ γ)

theorem mvParamGaussianLp_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (κ : Fin d → ℂ) (γ : ℂ)
    (hA : IsSiegelWidthMatrix A) :
    mvParamGaussianLp A κ γ hA =
      (memLp_mvParamGaussian hA κ γ).toLp (mvParamGaussian A κ γ) := by rfl

@[simp] theorem coeFn_mvParamGaussianLp_ae {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (κ : Fin d → ℂ)
    (γ : ℂ) (hA : IsSiegelWidthMatrix A) :
    (mvParamGaussianLp A κ γ hA : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] mvParamGaussian A κ γ :=
  (memLp_mvParamGaussian hA κ γ).coeFn_toLp

/-- Multiplier `φ(θ, t, x)` for the multivariate Schrödinger action on a Siegel Gaussian. -/
noncomputable def mvSchrodingerActionFactor {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (κ : Fin d → ℂ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  -Complex.I * (A.trace -
    (1 / 2 : ℂ) * ∑ i : Fin d, (-2 * (A *ᵥ fun j ↦ (x j : ℂ)) i + κ i) ^ 2 + V t x)

theorem mvSchrodingerActionFactor_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (κ : Fin d → ℂ)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mvSchrodingerActionFactor A κ V t x = -Complex.I * (A.trace -
      (1 / 2 : ℂ) * ∑ i : Fin d, (-2 * (A *ᵥ fun j ↦ (x j : ℂ)) i + κ i) ^ 2 + V t x) := by rfl

/-- Spatial Fréchet derivative of `mvParamGaussian A κ γ` on `EuclideanSpace ℝ (Fin d)`. -/
theorem hasFDerivAt_mvParamGaussian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.transpose = A)
    (κ : Fin d → ℂ) (γ : ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (mvParamGaussian A κ γ) (mvParamGaussian A κ γ x • ∑ i : Fin d,
      (-2 * (A *ᵥ fun j ↦ (x j : ℂ)) i + κ i) •
        (Complex.ofRealCLM.comp (EuclideanSpace.proj i))) x := by
  let coord (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have hterm (i j : Fin d) : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i : ℂ) * A i j * (y j : ℂ))
      (((x j : ℂ) * A i j) • coord i + ((x i : ℂ) * A i j) • coord j) x :=
    (((coord i).hasFDerivAt.mul_const (A i j)).mul (coord j).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [coord]; ring)
  have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -∑ i, ∑ j,
      (y i : ℂ) * A i j * (y j : ℂ) + ∑ i, κ i * (y i : ℂ) + γ)
      (∑ i : Fin d, (-2 * (A *ᵥ fun j ↦ (x j : ℂ)) i + κ i) • coord i) x := by
    refine (((HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j).neg.add
      (HasFDerivAt.fun_sum fun i _ ↦ (coord i).hasFDerivAt.const_mul (κ i))).add_const
      γ).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, neg_apply, sum_apply, smul_apply, smul_eq_mul]
    have hsym : ∀ i j : Fin d, A j i = A i j := fun i j ↦ congrFun (congrFun hA i) j
    have hcoord (i : Fin d) : coord i v = (v i : ℂ) := rfl
    simp_rw [hcoord]
    have hquad : ∑ i, ∑ j, ((x j : ℂ) * A i j * (v i : ℂ) + (x i : ℂ) * A i j * (v j : ℂ)) =
        2 * ∑ i, (A *ᵥ fun j ↦ (x j : ℂ)) i * (v i : ℂ) := by
      simp only [Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      have h1 : (∑ i, ∑ j, (x j : ℂ) * A i j * (v i : ℂ)) =
          ∑ i, ∑ j, A i j * (x j : ℂ) * (v i : ℂ) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : (∑ i, ∑ j, (x i : ℂ) * A i j * (v j : ℂ)) =
          ∑ i, ∑ j, A i j * (x j : ℂ) * (v i : ℂ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by rw [hsym i j]; ring
      rw [h1, h2, ← two_mul]; simp_rw [Finset.mul_sum]
    have hid2 : (∑ i, (-2 * (A *ᵥ fun j ↦ (x j : ℂ)) i + κ i) * (v i : ℂ)) =
        -(2 * ∑ i, (A *ᵥ fun j ↦ (x j : ℂ)) i * (v i : ℂ)) + ∑ i, κ i * (v i : ℂ) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hid2, ← hquad]
  refine hexp.cexp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  dsimp only [coord]; simp [mvParamGaussian_def]

/-- Spatial Laplacian `Δ (mvParamGaussian A κ γ) x` on `EuclideanSpace ℝ (Fin d)`. -/
theorem laplacian_mvParamGaussian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.transpose = A)
    (κ : Fin d → ℂ) (γ : ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (mvParamGaussian A κ γ) x =
      (-2 * A.trace + ∑ i : Fin d, (-2 * (A *ᵥ fun j ↦ (x j : ℂ)) i + κ i) ^ 2) *
        mvParamGaussian A κ γ x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin d) ℝ)]; dsimp only
  let coord (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  let M (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
    ∑ i : Fin d, (-2 * (A *ᵥ fun j ↦ (y j : ℂ)) i + κ i) • coord i
  have hf1 : fderiv ℝ (mvParamGaussian A κ γ) = fun y ↦ mvParamGaussian A κ γ y • M y :=
    funext fun y ↦ (hasFDerivAt_mvParamGaussian hA κ γ y).fderiv
  let Dlin : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) :=
    ∑ i : Fin d, ((-2 : ℂ) • ∑ j : Fin d, (A i j) • coord j).smulRight (coord i)
  have hf2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ mvParamGaussian A κ γ y • M y)
      ((fderiv ℝ (mvParamGaussian A κ γ) x).smulRight (M x) +
        (mvParamGaussian A κ γ x) • Dlin) x := by
    have hlin : HasFDerivAt M Dlin x := HasFDerivAt.fun_sum fun i _ ↦
      ((((HasFDerivAt.fun_sum fun j _ ↦ (coord j).hasFDerivAt.const_mul (A i j)).const_mul
        (-2 : ℂ)).add_const (κ i)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp only [Matrix.mulVec, dotProduct]; rfl)).smul_const (coord i)
    refine ((hasFDerivAt_mvParamGaussian hA κ γ x).smul hlin).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    rw [hf1]; simp only [smul_apply, smul_eq_mul]; ring
  have hterm (k : Fin d) : iteratedFDeriv ℝ 2 (mvParamGaussian A κ γ) x
        ![EuclideanSpace.basisFun (Fin d) ℝ k, EuclideanSpace.basisFun (Fin d) ℝ k] =
        (-2 * A k k + (-2 * (A *ᵥ fun j ↦ (x j : ℂ)) k + κ k) ^ 2) *
          mvParamGaussian A κ γ x := by
    rw [iteratedFDeriv_two_apply, hf1, hf2.fderiv]
    let ek := EuclideanSpace.basisFun (Fin d) ℝ k
    have hcoord_ek (j : Fin d) : coord j ek = if k = j then (1 : ℂ) else 0 := by
      change ((ek j : ℝ) : ℂ) = _; dsimp only [ek]; rw [EuclideanSpace.basisFun_apply]
      by_cases hkj : k = j
      · subst hkj; simp [PiLp.single_eq_same]
      · simp [hkj]
    have hmv_ek : M x ek = -2 * (A *ᵥ fun j ↦ (x j : ℂ)) k + κ k := by simp [M, hcoord_ek]
    have h1 : (fderiv ℝ (mvParamGaussian A κ γ) x) ek =
        mvParamGaussian A κ γ x * (-2 * (A *ᵥ fun j ↦ (x j : ℂ)) k + κ k) := by
      rw [hf1]; simp [hmv_ek, smul_eq_mul]
    have h2 : (Dlin ek) ek = -2 * A k k := by
      simp only [Dlin, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      simp_rw [hcoord_ek]; simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [h1, h2, hmv_ek, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]; simp only [Matrix.trace, Matrix.diag]

/-- Exact multivariate Schrödinger operator action identity on a symmetric complex Gaussian. -/
theorem mvParamGaussian_schrodinger_action {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.transpose = A) (κ : Fin d → ℂ) (γ : ℂ)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    -Complex.I * (-(1 / 2 : ℂ) * Δ (mvParamGaussian A κ γ) x + V t x * mvParamGaussian A κ γ x) =
      mvSchrodingerActionFactor A κ V t x * mvParamGaussian A κ γ x := by
  rw [laplacian_mvParamGaussian hA κ γ x, mvSchrodingerActionFactor_def]; ring

end MultivariateGaussian

/-! ### 2. Univariate Holomorphic Gradient and Monomial Gaussian Moments -/

section UnivariateGradientAndMoments

/-- Joint holomorphic Fréchet derivative of `(a, κ, γ) ↦ Complex.paramGaussian a κ γ x`. -/
theorem hasFDerivAt_paramGaussian (θ : ℂ × ℂ × ℂ) (x : ℝ) :
    HasFDerivAt (fun q : ℂ × ℂ × ℂ ↦ Complex.paramGaussian q.1 q.2.1 q.2.2 x)
      ((-(x : ℂ) ^ 2 * Complex.paramGaussian θ.1 θ.2.1 θ.2.2 x) •
          ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ) +
        ((x : ℂ) * Complex.paramGaussian θ.1 θ.2.1 θ.2.2 x) •
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) +
        Complex.paramGaussian θ.1 θ.2.1 θ.2.2 x •
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)))) θ := by
  let L : ℂ × ℂ × ℂ →L[ℂ] ℂ := (-(x : ℂ) ^ 2) • ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ) +
    (x : ℂ) • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) +
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  have hfn : (fun q : ℂ × ℂ × ℂ ↦ Complex.paramGaussian q.1 q.2.1 q.2.2 x) =
      fun q ↦ Complex.exp (L q) := by
    ext q; rw [Complex.paramGaussian_def]; congr 1; simp [L, smul_eq_mul]; ring
  rw [hfn]; refine L.hasFDerivAt.cexp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [L, add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Complex.paramGaussian_def]
  rw [show -θ.1 * (x : ℂ) ^ 2 + θ.2.1 * (x : ℂ) + θ.2.2 =
    -(x : ℂ) ^ 2 * θ.1 + (x : ℂ) * θ.2.1 + θ.2.2 by ring]; ring

/-- Pointwise directional holomorphic gradient of `Complex.paramGaussian`. -/
theorem fderiv_paramGaussian_apply (θ δ : ℂ × ℂ × ℂ) (x : ℝ) :
    fderiv ℂ (fun q : ℂ × ℂ × ℂ ↦ Complex.paramGaussian q.1 q.2.1 q.2.2 x) θ δ =
      (-(x : ℂ) ^ 2 * δ.1 + (x : ℂ) * δ.2.1 + δ.2.2) *
        Complex.paramGaussian θ.1 θ.2.1 θ.2.2 x := by
  rw [(hasFDerivAt_paramGaussian θ x).fderiv]; simp [smul_eq_mul]; ring

/-- Holomorphic `L²(ℝ, ℂ)` embedding of the univariate parametric Gaussian on
`EuclideanSpace ℂ (Fin 3)`, returning `0` outside `0 < (θ 0).re`. -/
noncomputable def paramGaussianBasisLp (θ : EuclideanSpace ℂ (Fin 3)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  if h : 0 < (θ 0).re then Complex.paramGaussianLp (θ 0) (θ 1) (θ 2) h else 0

lemma paramGaussianBasisLp_def (θ : EuclideanSpace ℂ (Fin 3)) : paramGaussianBasisLp θ =
    if h : 0 < (θ 0).re then Complex.paramGaussianLp (θ 0) (θ 1) (θ 2) h else 0 := by rfl

lemma paramGaussianBasisLp_of_pos {θ : EuclideanSpace ℂ (Fin 3)} (hθ : 0 < (θ 0).re) :
    paramGaussianBasisLp θ = Complex.paramGaussianLp (θ 0) (θ 1) (θ 2) hθ := by
  rw [paramGaussianBasisLp_def, dite_eq_left hθ]

lemma paramGaussianBasisLp_of_nonpos {θ : EuclideanSpace ℂ (Fin 3)} (hθ : ¬ 0 < (θ 0).re) :
    paramGaussianBasisLp θ = 0 := by
  rw [paramGaussianBasisLp_def, dite_eq_right hθ]

/-- Vector of logarithmic partial-derivative multipliers `(-x², x, 1)`. -/
def paramGaussianBasisVec : Fin 3 → ℝ → ℂ :=
  ![fun x : ℝ ↦ -(x : ℂ) ^ 2, fun x : ℝ ↦ (x : ℂ), fun _ : ℝ ↦ 1]

lemma paramGaussianBasisVec_def : paramGaussianBasisVec =
    ![fun x : ℝ ↦ -(x : ℂ) ^ 2, fun x : ℝ ↦ (x : ℂ), fun _ : ℝ ↦ 1] := by rfl

@[simp, grind =] lemma paramGaussianBasisVec_zero (x : ℝ) :
    paramGaussianBasisVec 0 x = -(x : ℂ) ^ 2 := by rfl

@[simp, grind =] lemma paramGaussianBasisVec_one (x : ℝ) :
    paramGaussianBasisVec 1 x = (x : ℂ) := by rfl

@[simp, grind =] lemma paramGaussianBasisVec_two (x : ℝ) : paramGaussianBasisVec 2 x = 1 := by rfl

/-- Each component of `paramGaussianBasisVec` keeps `paramGaussianBasisLp θ` in `L²(ℝ, ℂ)`. -/
theorem paramGaussianBasisVec_mem_lpMulDomain {θ : EuclideanSpace ℂ (Fin 3)}
    (hθ : 0 < (θ 0).re) (j : Fin 3) :
    paramGaussianBasisVec j ∈ lpMulDomain (volume : Measure ℝ) (paramGaussianBasisLp θ) := by
  rw [mem_lpMulDomain_iff, paramGaussianBasisLp_of_pos hθ]
  have hae : (fun x : ℝ ↦ paramGaussianBasisVec j x *
      Complex.paramGaussian (θ 0) (θ 1) (θ 2) x) =ᵐ[volume] fun x : ℝ ↦
      paramGaussianBasisVec j x * (Complex.paramGaussianLp (θ 0) (θ 1) (θ 2) hθ : ℝ → ℂ) x :=
    (Complex.coeFn_paramGaussianLp_ae (θ 0) (θ 1) (θ 2) hθ).symm.mono fun x hx ↦ by
      dsimp only; rw [hx]
  have hmem : MemLp (fun x : ℝ ↦ paramGaussianBasisVec j x *
      Complex.paramGaussian (θ 0) (θ 1) (θ 2) x) 2 volume := by
    fin_cases j
    · exact (Complex.memLp_pow_mul_paramGaussian hθ (θ 1) (θ 2) 2).neg.ae_eq
        (Filter.Eventually.of_forall fun x ↦ by simp [paramGaussianBasisVec_zero])
    · simpa [paramGaussianBasisVec_one] using Complex.memLp_pow_mul_paramGaussian hθ (θ 1) (θ 2) 1
    · simpa [paramGaussianBasisVec_two] using Complex.memLp_pow_mul_paramGaussian hθ (θ 1) (θ 2) 0
  exact hmem.ae_eq hae

/-- `L²(ℝ, ℂ)` holomorphic Fréchet derivative of `paramGaussianBasisLp`. -/
theorem hasFDerivAt_paramGaussianBasisLp {θ : EuclideanSpace ℂ (Fin 3)} (hθ : 0 < (θ 0).re) :
    HasFDerivAt paramGaussianBasisLp
      ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 ↦ ℂ) 0).smulRight
          (-Complex.evalParamGaussianLp (X ^ 2) (θ 0) (θ 1) (θ 2) hθ) +
        (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 ↦ ℂ) 1).smulRight
          (Complex.evalParamGaussianLp X (θ 0) (θ 1) (θ 2) hθ) +
        (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 ↦ ℂ) 2).smulRight
          (Complex.paramGaussianLp (θ 0) (θ 1) (θ 2) hθ)) θ := by
  let toTriple : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ × ℂ × ℂ :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 ↦ ℂ) 0).prod
      ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 ↦ ℂ) 1).prod
        (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 ↦ ℂ) 2))
  let uTriple : ℂ × ℂ × ℂ → Lp ℂ 2 (volume : Measure ℝ) := fun q ↦
    if hq : 0 < q.1.re then Complex.paramGaussianLp q.1 q.2.1 q.2.2 hq else 0
  have hu : ∀ᶠ q in 𝓝 (toTriple θ), (uTriple q : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (x : ℂ) ^ 0 * Complex.paramGaussian q.1 q.2.1 q.2.2 x := by
    filter_upwards [(isOpen_lt continuous_const
      (Complex.continuous_re.comp continuous_fst)).mem_nhds hθ] with q hq
    rw [show uTriple q = Complex.paramGaussianLp q.1 q.2.1 q.2.2 hq from dite_eq_left hq]
    exact (Complex.coeFn_paramGaussianLp_ae q.1 q.2.1 q.2.2 hq).mono fun x hx ↦ by
      dsimp only; rw [hx, pow_zero, one_mul]
  refine ((Complex.hasFDerivAt_powParamGaussianLp 0 hθ hu).comp θ toTriple.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun δ ↦ by simp [toTriple, Complex.evalParamGaussianLp_one])

/-- In `L²(ℝ, ℂ)`, `fderiv ℂ paramGaussianBasisLp θ δ` expands as a finite multiplier sum. -/
theorem fderiv_paramGaussianBasisLp_eq_sum_lpMulOp {θ : EuclideanSpace ℂ (Fin 3)}
    (hθ : 0 < (θ 0).re) (δ : EuclideanSpace ℂ (Fin 3)) :
    fderiv ℂ paramGaussianBasisLp θ δ =
      ∑ j : Fin 3, δ j • lpMulOp (volume : Measure ℝ) (paramGaussianBasisVec j)
        (paramGaussianBasisLp θ) := by
  rw [(hasFDerivAt_paramGaussianBasisLp hθ).fderiv, Fin.sum_univ_three]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, Fin.isValue]
  have h01 (j : Fin 3) (P : ℂ[X]) (s : ℂ)
      (hs : ∀ x : ℝ, s * P.eval (x : ℂ) = paramGaussianBasisVec j x) :
      s • Complex.evalParamGaussianLp P (θ 0) (θ 1) (θ 2) hθ =
        lpMulOp volume (paramGaussianBasisVec j) (paramGaussianBasisLp θ) := by
    have hmem : MemLp (fun x ↦ paramGaussianBasisVec j x * (paramGaussianBasisLp θ : ℝ → ℂ) x)
        2 volume := (mem_lpMulDomain_iff volume _ _).mp (paramGaussianBasisVec_mem_lpMulDomain hθ j)
    rw [lpMulOp_of_memLp volume hmem, Lp.ext_iff]
    filter_upwards [Lp.coeFn_smul s (Complex.evalParamGaussianLp P (θ 0) (θ 1) (θ 2) hθ),
      Complex.coeFn_evalParamGaussianLp_ae P (θ 0) (θ 1) (θ 2) hθ, hmem.coeFn_toLp,
      Complex.coeFn_paramGaussianLp_ae (θ 0) (θ 1) (θ 2) hθ] with x hsm hev hto hpg
    rw [hsm, Pi.smul_apply, hev, hto, paramGaussianBasisLp_of_pos hθ, hpg, smul_eq_mul,
      ← mul_assoc, hs x]
  have h0 := h01 0 (X ^ 2) (-1) fun x ↦ by simp
  have h1 := h01 1 X 1 fun x ↦ by simp
  rw [neg_one_smul] at h0; rw [one_smul] at h1
  rw [h0, h1, show Complex.paramGaussianLp (θ 0) (θ 1) (θ 2) hθ =
    lpMulOp volume (paramGaussianBasisVec 2) (paramGaussianBasisLp θ) from by
    rw [show paramGaussianBasisVec 2 = (1 : ℝ → ℂ) from
        funext fun x ↦ paramGaussianBasisVec_two x,
      lpMulOp_one, paramGaussianBasisLp_of_pos hθ]]

private lemma lpMulOp_zero_right (g : ℝ → ℂ) : lpMulOp (volume : Measure ℝ) g 0 = 0 := by
  have hz : MemLp (fun x : ℝ ↦ g x * (0 : Lp ℂ 2 (volume : Measure ℝ)) x) 2 volume :=
    (MemLp.zero (p := 2) (μ := volume)).ae_eq
      (by filter_upwards [Lp.coeFn_zero ℂ 2 volume] with x hx; rw [hx]; simp)
  rw [lpMulOp_of_memLp volume hz, Lp.ext_iff]
  filter_upwards [hz.coeFn_toLp, Lp.coeFn_zero ℂ 2 volume] with x hx1 hx2
  rw [hx1, hx2, Pi.zero_apply, mul_zero]

/-- Squared `L²(ℝ, ℂ)` norm of `Complex.paramGaussianLp a κ γ ha`. -/
theorem norm_sq_paramGaussianLp {a κ γ : ℂ} (ha : 0 < a.re) :
    ‖Complex.paramGaussianLp a κ γ ha‖ ^ 2 =
      Real.exp ((2 * κ.re) ^ 2 / (8 * a.re) + 2 * γ.re) * Real.sqrt (Real.pi / (2 * a.re)) := by
  have hnorm : (‖Complex.paramGaussianLp a κ γ ha‖ ^ 2 : ℂ) =
      ⟪Complex.paramGaussianLp a κ γ ha, Complex.paramGaussianLp a κ γ ha⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; rfl
  rw [Complex.inner_paramGaussianLp, Complex.gaussianMoment_zero (by simpa using add_pos ha ha)]
    at hnorm
  have hre := congrArg Complex.re hnorm
  rw [← Complex.ofReal_pow, Complex.ofReal_re,
    show star a + a = ((2 * a.re : ℝ) : ℂ) from Complex.ext (by simp [two_mul]) (by simp),
    show star κ + κ = ((2 * κ.re : ℝ) : ℂ) from Complex.ext (by simp [two_mul]) (by simp),
    show star γ + γ = ((2 * γ.re : ℝ) : ℂ) from Complex.ext (by simp [two_mul]) (by simp)] at hre
  have ha2 : 0 < 2 * a.re := mul_pos two_pos ha
  have hexp : ((2 * κ.re : ℝ) : ℂ) ^ 2 / (4 * ((2 * a.re : ℝ) : ℂ)) + ((2 * γ.re : ℝ) : ℂ) =
      (((2 * κ.re) ^ 2 / (8 * a.re) + 2 * γ.re : ℝ) : ℂ) := by push_cast; ring
  have hpow : ((Real.pi : ℂ) / ((2 * a.re : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (Real.pi / (2 * a.re)) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le ha2.le)]; push_cast; rfl
  rw [hexp, hpow, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re] at hre; exact hre

private lemma fderiv_paramGaussianBasisLp_of_nonpos {ϑ : EuclideanSpace ℂ (Fin 3)}
    (hϑ : ¬ 0 < (ϑ 0).re) : fderiv ℂ paramGaussianBasisLp ϑ = 0 := by
  rcases eq_or_lt_of_le (le_of_not_gt hϑ) with h0 | hlt
  · refine fderiv_zero_of_not_differentiableAt fun hd ↦ ?_
    let e0 : EuclideanSpace ℂ (Fin 3) := PiLp.single 2 (0 : Fin 3) (1 : ℂ)
    let seq : ℕ → EuclideanSpace ℂ (Fin 3) :=
      fun n ↦ ϑ + (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) • e0
    have he0_0 : e0 0 = 1 := PiLp.single_eq_same (p := 2) (β := fun _ : Fin 3 ↦ ℂ) 0 1
    have he0_2 : e0 2 = 0 :=
      PiLp.single_eq_of_ne (p := 2) (β := fun _ : Fin 3 ↦ ℂ) (by decide : (2 : Fin 3) ≠ 0) 1
    have hseq_tend : Tendsto seq atTop (𝓝 ϑ) := by
      have hdiv0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add
        (((Complex.continuous_ofReal.tendsto 0).comp hdiv0).smul (tendsto_const_nhds (x := e0)))
    have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖paramGaussianBasisLp (seq n)‖ ^ 2) atTop (𝓝 0) := by
      simpa [paramGaussianBasisLp_of_nonpos (by linarith)] using
        ((hd.continuousAt.tendsto.comp hseq_tend).norm.pow 2)
    have hge (n : ℕ) : Real.exp (2 * (ϑ 2).re) * Real.sqrt (((n : ℝ) + 1) * Real.pi / 2) ≤
        ‖paramGaussianBasisLp (seq n)‖ ^ 2 := by
      have ha_val : (seq n 0).re = 1 / ((n : ℝ) + 1) := by
        change (ϑ 0 + (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * e0 0).re = _
        rw [he0_0, mul_one, Complex.add_re, Complex.ofReal_re, h0, zero_add]
      have hγ_val : (seq n 2).re = (ϑ 2).re := by
        change (ϑ 2 + (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * e0 2).re = _
        rw [he0_2, mul_zero, add_zero]
      have hpos : 0 < (seq n 0).re := by rw [ha_val]; positivity
      rw [paramGaussianBasisLp_of_pos hpos, norm_sq_paramGaussianLp hpos, ha_val, hγ_val,
        show Real.pi / (2 * (1 / ((n : ℝ) + 1))) = ((n : ℝ) + 1) * Real.pi / 2 by field_simp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
        linarith [show 0 ≤ (2 * (seq n 1).re) ^ 2 / (8 * (1 / ((n : ℝ) + 1))) by positivity]))
        (Real.sqrt_nonneg _)
    have hdiv : Tendsto (fun n : ℕ ↦
        Real.exp (2 * (ϑ 2).re) * Real.sqrt (((n : ℝ) + 1) * Real.pi / 2)) atTop atTop :=
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
          Real.pi_pos).atTop_div_const two_pos)).congr fun n ↦ by
        change (((n : ℝ) + 1) * Real.pi / 2) ^ (1 / 2 : ℝ) = _; rw [← Real.sqrt_eq_rpow]
        ).const_mul_atTop (Real.exp_pos _)
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono hge hdiv) 0 hnorm_tend
  · have hopen : IsOpen {w : EuclideanSpace ℂ (Fin 3) | (w 0).re < 0} :=
      isOpen_lt (Complex.continuous_re.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) 0))
        continuous_const
    have hev : paramGaussianBasisLp =ᶠ[𝓝 ϑ] (fun _ ↦ 0) :=
      Filter.eventually_of_mem (hopen.mem_nhds hlt) fun _ hw ↦
        paramGaussianBasisLp_of_nonpos (not_lt.mpr hw.le)
    rw [hev.fderiv_eq, fderiv_const_apply]

/-- Direct instantiation of `optDiscrResidual_basisSum_eq` for a mixture of `L` univariate complex
Gaussians `paramGaussianBasisLp`. -/
theorem optDiscrResidual_paramGaussian_basisSum_eq {L : ℕ}
    {f : ℝ → Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)}
    {φ : EuclideanSpace ℂ (Fin 3) → ℝ → ℝ → ℂ} (ζ h t_k : ℝ)
    (θ_k θ : Fin L → EuclideanSpace ℂ (Fin 3))
    (hθ_k : ∀ l, 0 < (θ_k l 0).re) (hθ : ∀ l, 0 < (θ l 0).re)
    (hφ₁ : ∀ l, φ (θ_k l) t_k ∈ lpMulDomain volume (paramGaussianBasisLp (θ_k l)))
    (hφ₂ : ∀ l, φ (θ l) (t_k + h) ∈ lpMulDomain volume (paramGaussianBasisLp (θ l)))
    (hf_k : f t_k (basisSumAnsatz paramGaussianBasisLp θ_k) =
      ∑ l : Fin L, lpMulOp volume (φ (θ_k l) t_k) (paramGaussianBasisLp (θ_k l)))
    (hf_next : f (t_k + h) (basisSumAnsatz paramGaussianBasisLp θ) =
      ∑ l : Fin L, lpMulOp volume (φ (θ l) (t_k + h)) (paramGaussianBasisLp (θ l))) :
    optDiscrResidual (𝕜 := ℂ) (basisSumAnsatz paramGaussianBasisLp) f ζ h t_k θ_k θ =
      ∑ l : Fin L,
        (lpMulOp volume (optDiscrSumFactor₁ paramGaussianBasisVec φ ζ h t_k (θ_k l) (θ l))
          (paramGaussianBasisLp (θ_k l)) +
         lpMulOp volume (optDiscrSumFactor₂ paramGaussianBasisVec φ ζ h t_k (θ_k l) (θ l))
          (paramGaussianBasisLp (θ l))) := by
  refine optDiscrResidual_basisSum_eq (lpMulDomain volume)
    (fun ϑ g₁ g₂ h₁ h₂ ↦ lpMulOp_add volume (paramGaussianBasisLp ϑ) h₁ h₂)
    (fun ϑ c g hg ↦ lpMulOp_smul volume (paramGaussianBasisLp ϑ) c hg) ζ h t_k θ_k θ
    (fun l ↦ (hasFDerivAt_paramGaussianBasisLp (hθ_k l)).differentiableAt)
    (fun l ↦ (hasFDerivAt_paramGaussianBasisLp (hθ l)).differentiableAt) ?_
    (fun l j ↦ paramGaussianBasisVec_mem_lpMulDomain (hθ_k l) j)
    (fun l j ↦ paramGaussianBasisVec_mem_lpMulDomain (hθ l) j) hφ₁ hφ₂ hf_k hf_next
  intro ϑ δ; by_cases hϑ : 0 < (ϑ 0).re
  · exact fderiv_paramGaussianBasisLp_eq_sum_lpMulOp hϑ δ
  · rw [fderiv_paramGaussianBasisLp_of_nonpos hϑ, zero_apply, paramGaussianBasisLp_of_nonpos hϑ]
    simp [lpMulOp_zero_right]

/-- Repeated differentiation of the zeroth Gaussian moment with respect to the linear coefficient
`κ` yields the `n`-th monomial Gaussian moment. -/
theorem iteratedDeriv_gaussianMoment_zero_middle {a : ℂ} (ha : 0 < a.re) (n : ℕ) (κ γ : ℂ) :
    iteratedDeriv n (fun z : ℂ ↦ Complex.gaussianMoment 0 a z γ) κ =
      Complex.gaussianMoment n a κ γ := by
  induction n generalizing κ with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun z : ℂ ↦ Complex.gaussianMoment 0 a z γ) =
      fun z : ℂ ↦ Complex.gaussianMoment n a z γ from funext fun z ↦ ih z]
    exact (Complex.hasDerivAt_gaussianMoment_middle n ha κ γ).deriv

/-- Closed-form zeroth and `n`-th monomial Gaussian moments in terms of complex-scaled Hermite
polynomials, together with the principal-branch argument bound `|arg (a ^ (1/2))| < π / 4`. -/
theorem gaussianMoment_formula {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) (n : ℕ) :
    Complex.gaussianMoment 0 a κ γ = Complex.exp (κ ^ 2 / (4 * a) + γ) *
        (↑Real.pi / a) ^ (1 / 2 : ℂ) ∧
      Complex.gaussianMoment n a κ γ = (2 * a ^ (1 / 2 : ℂ))⁻¹ ^ n *
        aeval (κ / (2 * a ^ (1 / 2 : ℂ))) (complexScaledHermite n) *
        Complex.gaussianMoment 0 a κ γ ∧ |(a ^ (1 / 2 : ℂ)).arg| < Real.pi / 4 :=
  ⟨Complex.gaussianMoment_zero ha κ γ, Complex.gaussianMoment_eq_complexScaledHermite ha κ γ n,
   Complex.abs_arg_cpow_half_lt_pi_div_four ha⟩

/-- Partial derivative of `Complex.gaussianMoment n` with respect to `a`: `∂_a G_n = -G_{n+2}`. -/
theorem deriv_gaussianMoment_left (n : ℕ) {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) :
    deriv (fun z : ℂ ↦ Complex.gaussianMoment n z κ γ) a = -Complex.gaussianMoment (n + 2) a κ γ :=
  (Complex.hasDerivAt_gaussianMoment_left n ha κ γ).deriv

/-- Partial derivative of `Complex.gaussianMoment n` with respect to `κ`: `∂_κ G_n = G_{n+1}`. -/
theorem deriv_gaussianMoment_middle (n : ℕ) {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) :
    deriv (fun z : ℂ ↦ Complex.gaussianMoment n a z γ) κ = Complex.gaussianMoment (n + 1) a κ γ :=
  (Complex.hasDerivAt_gaussianMoment_middle n ha κ γ).deriv

/-- Partial derivative of `Complex.gaussianMoment n` with respect to `γ`: `∂_γ G_n = G_n`. -/
theorem deriv_gaussianMoment_right (n : ℕ) {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) :
    deriv (fun z : ℂ ↦ Complex.gaussianMoment n a κ z) γ = Complex.gaussianMoment n a κ γ :=
  (Complex.hasDerivAt_gaussianMoment_right n ha κ γ).deriv

end UnivariateGradientAndMoments

/-! ### 3. Gaussian Inner Products and Wirtinger Gradients -/

section InnerProductsAndGradients

/-- Gaussian-weighted integral `I(a, κ, γ; φ) := ∫ x : ℝ, φ x * exp (-a x² + κ x + γ)`. -/
noncomputable def gaussianIntegral (a κ γ : ℂ) (φ : ℝ → ℂ) : ℂ :=
  ∫ x : ℝ, φ x * Complex.paramGaussian a κ γ x

lemma gaussianIntegral_def (a κ γ : ℂ) (φ : ℝ → ℂ) :
    gaussianIntegral a κ γ φ = ∫ x : ℝ, φ x * Complex.paramGaussian a κ γ x := by rfl

@[simp, grind =] lemma gaussianIntegral_zero (a κ γ : ℂ) : gaussianIntegral a κ γ 0 = 0 := by
  simp [gaussianIntegral_def]

lemma gaussianIntegral_const_smul (a κ γ c : ℂ) (φ : ℝ → ℂ) :
    gaussianIntegral a κ γ (c • φ) = c * gaussianIntegral a κ γ φ := by
  simp [gaussianIntegral_def, mul_assoc, integral_const_mul]

/-- Inner product of two weighted univariate complex Gaussians expressed as a single
`gaussianIntegral` at parameters `star ξ + η`. -/
theorem inner_mul_paramGaussian_eq_gaussianIntegral
    {Q₁ Q₂ : (ℂ × ℂ × ℂ) → (ℂ × ℂ × ℂ) → ℝ → ℂ} (ξ η : ℂ × ℂ × ℂ)
    (h₁ : MemLp (fun x : ℝ ↦ Q₁ ξ η x * Complex.paramGaussian ξ.1 ξ.2.1 ξ.2.2 x) 2 volume)
    (h₂ : MemLp (fun x : ℝ ↦ Q₂ ξ η x * Complex.paramGaussian η.1 η.2.1 η.2.2 x) 2 volume) :
    ⟪h₁.toLp _, h₂.toLp _⟫_ℂ =
      gaussianIntegral (star ξ.1 + η.1) (star ξ.2.1 + η.2.1) (star ξ.2.2 + η.2.2)
        (fun x ↦ star (Q₁ ξ η x) * Q₂ ξ η x) := by
  rw [MeasureTheory.L2.inner_def, gaussianIntegral_def]; refine integral_congr_ae ?_
  filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2, RCLike.inner_apply, Complex.star_def]
  simp only [← Complex.star_def, star_mul, Complex.star_paramGaussian]
  calc Q₂ ξ η x * Complex.paramGaussian η.1 η.2.1 η.2.2 x *
        (Complex.paramGaussian (star ξ.1) (star ξ.2.1) (star ξ.2.2) x * star (Q₁ ξ η x))
      = star (Q₁ ξ η x) * Q₂ ξ η x *
          (Complex.paramGaussian (star ξ.1) (star ξ.2.1) (star ξ.2.2) x *
            Complex.paramGaussian η.1 η.2.1 η.2.2 x) := by ring
    _ = _ := by rw [Complex.paramGaussian_mul_paramGaussian]

private lemma wirtingerDeriv_mul_real {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f g : V → ℂ} {p : V} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (v : V) :
    TauCeti.wirtingerDeriv (fun y ↦ f y * g y) p v =
      TauCeti.wirtingerDeriv f p v * g p + f p * TauCeti.wirtingerDeriv g p v := by
  have hprod : HasFDerivAt (fun y ↦ f y * g y) (g p • fderiv ℝ f p + f p • fderiv ℝ g p) p :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul, add_comm])
  rw [TauCeti.wirtingerDeriv_apply, hprod.fderiv, TauCeti.wirtingerDeriv_apply,
    TauCeti.wirtingerDeriv_apply]; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma wirtingerDeriv_comp_paramGaussian {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {θ : V → ℂ × ℂ × ℂ} {p : V} (hθ : DifferentiableAt ℝ θ p) (x : ℝ)
    (v : V) :
    TauCeti.wirtingerDeriv (fun y ↦ Complex.paramGaussian (θ y).1 (θ y).2.1 (θ y).2.2 x) p v =
      (-(x : ℂ) ^ 2 * (TauCeti.wirtingerDeriv θ p v).1 + (x : ℂ) *
        (TauCeti.wirtingerDeriv θ p v).2.1 + (TauCeti.wirtingerDeriv θ p v).2.2) *
          Complex.paramGaussian (θ p).1 (θ p).2.1 (θ p).2.2 x := by
  let G : ℂ × ℂ × ℂ → ℂ := fun q ↦ Complex.paramGaussian q.1 q.2.1 q.2.2 x
  have hG := ((hasFDerivAt_paramGaussian (θ p) x).differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have hcomp := (hG.comp p hθ.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ Complex.paramGaussian (θ y).1 (θ y).2.1 (θ y).2.2 x) p = _ at hcomp
  rw [TauCeti.wirtingerDeriv_apply, hcomp, TauCeti.wirtingerDeriv_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', smul_eq_mul]
  have hI : Complex.I * fderiv ℂ G (θ p) (fderiv ℝ θ p (Complex.I • v)) =
      fderiv ℂ G (θ p) (Complex.I • fderiv ℝ θ p (Complex.I • v)) :=
    ((fderiv ℂ G (θ p)).map_smul Complex.I (fderiv ℝ θ p (Complex.I • v))).symm
  change (2 : ℂ)⁻¹ • (fderiv ℂ G (θ p) (fderiv ℝ θ p v) -
      Complex.I * fderiv ℂ G (θ p) (fderiv ℝ θ p (Complex.I • v))) = _
  rw [hI, ← map_sub, ← ContinuousLinearMap.map_smul]
  exact fderiv_paramGaussian_apply (θ p)
    ((2 : ℂ)⁻¹ • (fderiv ℝ θ p v - Complex.I • fderiv ℝ θ p (Complex.I • v))) x

/-- Differentiating `gaussianIntegral (θ y).1 (θ y).2.1 (θ y).2.2 (φ y)` under the integral sign
via Wirtinger derivatives. -/
theorem wirtingerDeriv_gaussianIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {θ : V → ℂ × ℂ × ℂ} {φ : V → ℝ → ℂ} {p : V} {r : ℝ} {bound : ℝ → ℝ} (hr : 0 < r)
    (hθ : DifferentiableAt ℝ θ p) (hθ_nhds : ∀ y ∈ Metric.ball p r, DifferentiableAt ℝ θ y)
    (hφ_meas : ∀ᶠ y in 𝓝 p, AEStronglyMeasurable
      (fun x : ℝ ↦ φ y x * Complex.paramGaussian (θ y).1 (θ y).2.1 (θ y).2.2 x) volume)
    (hF_int : Integrable
      (fun x : ℝ ↦ φ p x * Complex.paramGaussian (θ p).1 (θ p).2.1 (θ p).2.2 x) volume)
    (hφ_diff : ∀ᵐ x ∂volume, ∀ y ∈ Metric.ball p r, DifferentiableAt ℝ (fun z ↦ φ z x) y)
    (hF'_meas : AEStronglyMeasurable (fun x : ℝ ↦ fderiv ℝ (fun y ↦ φ y x *
      Complex.paramGaussian (θ y).1 (θ y).2.1 (θ y).2.2 x) p) volume)
    (h_bound : ∀ᵐ x ∂volume, ∀ y ∈ Metric.ball p r, ‖fderiv ℝ (fun z ↦ φ z x *
      Complex.paramGaussian (θ z).1 (θ z).2.1 (θ z).2.2 x) y‖ ≤ bound x)
    (hbound_int : Integrable bound volume) (v : V)
    (hquad_int : Integrable (fun x : ℝ ↦ φ p x * ((-(x : ℂ) ^ 2 *
      (TauCeti.wirtingerDeriv θ p v).1 + (x : ℂ) * (TauCeti.wirtingerDeriv θ p v).2.1 +
      (TauCeti.wirtingerDeriv θ p v).2.2) *
        Complex.paramGaussian (θ p).1 (θ p).2.1 (θ p).2.2 x)) volume) :
    TauCeti.wirtingerDeriv (fun y ↦ gaussianIntegral (θ y).1 (θ y).2.1 (θ y).2.2 (φ y)) p v =
      gaussianIntegral (θ p).1 (θ p).2.1 (θ p).2.2
        (fun x ↦ TauCeti.wirtingerDeriv (fun y ↦ φ y x) p v) +
      gaussianIntegral (θ p).1 (θ p).2.1 (θ p).2.2 (fun x ↦ φ p x *
        (-(x : ℂ) ^ 2 * (TauCeti.wirtingerDeriv θ p v).1 +
          (x : ℂ) * (TauCeti.wirtingerDeriv θ p v).2.1 + (TauCeti.wirtingerDeriv θ p v).2.2)) := by
  let F : V → ℝ → ℂ := fun y x ↦ φ y x * Complex.paramGaussian (θ y).1 (θ y).2.1 (θ y).2.2 x
  let F' : V → ℝ → V →L[ℝ] ℂ := fun y x ↦ fderiv ℝ (fun z ↦ F z x) y
  have hdiff : ∀ᵐ x ∂volume, ∀ y ∈ Metric.ball p r, HasFDerivAt (fun z ↦ F z x) (F' y x) y := by
    filter_upwards [hφ_diff] with x hx y hy
    exact ((hx y hy).mul (((hasFDerivAt_paramGaussian (θ y) x).differentiableAt.restrictScalars
      ℝ).comp y (hθ_nhds y hy))).hasFDerivAt
  have hint := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds p hr)
    hφ_meas hF_int hF'_meas h_bound hbound_int hdiff
  have hF'p : Integrable (F' p) volume := hbound_int.mono' hF'_meas
    (by filter_upwards [h_bound] with x hx; exact hx p (Metric.mem_ball_self hr))
  have hF'v : Integrable (fun x : ℝ ↦ F' p x v) volume :=
    (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp hF'p
  have hF'Iv : Integrable (fun x : ℝ ↦ F' p x (Complex.I • v)) volume :=
    (ContinuousLinearMap.apply ℝ ℂ (Complex.I • v)).integrable_comp hF'p
  have hW_int : ∫ x : ℝ, TauCeti.wirtingerDeriv (fun y ↦ F y x) p v =
      TauCeti.wirtingerDeriv (fun y ↦ gaussianIntegral (θ y).1 (θ y).2.1 (θ y).2.2 (φ y)) p v := by
    rw [TauCeti.wirtingerDeriv_apply]; simp_rw [gaussianIntegral_def]
    change _ = (2 : ℂ)⁻¹ • (fderiv ℝ (fun y ↦ ∫ x : ℝ, F y x) p v -
      Complex.I • fderiv ℝ (fun y ↦ ∫ x : ℝ, F y x) p (Complex.I • v))
    have hsm1 : Complex.I • ∫ x : ℝ, F' p x (Complex.I • v) =
        ∫ x : ℝ, Complex.I • F' p x (Complex.I • v) := (integral_smul Complex.I _).symm
    have hIv_sm : Integrable (fun x : ℝ ↦ Complex.I • F' p x (Complex.I • v)) volume :=
      hF'Iv.smul Complex.I
    rw [hint.fderiv, ContinuousLinearMap.integral_apply hF'p,
      ContinuousLinearMap.integral_apply hF'p, hsm1, ← integral_sub hF'v hIv_sm, ← integral_smul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [TauCeti.wirtingerDeriv_apply])
  have hae_split : (fun x : ℝ ↦ TauCeti.wirtingerDeriv (fun y ↦ F y x) p v) =ᵐ[volume]
      fun x : ℝ ↦ TauCeti.wirtingerDeriv (fun y ↦ φ y x) p v *
          Complex.paramGaussian (θ p).1 (θ p).2.1 (θ p).2.2 x +
        φ p x * ((-(x : ℂ) ^ 2 * (TauCeti.wirtingerDeriv θ p v).1 +
          (x : ℂ) * (TauCeti.wirtingerDeriv θ p v).2.1 + (TauCeti.wirtingerDeriv θ p v).2.2) *
            Complex.paramGaussian (θ p).1 (θ p).2.1 (θ p).2.2 x) := by
    filter_upwards [hφ_diff] with x hx
    have hgx : DifferentiableAt ℝ (fun y ↦ Complex.paramGaussian (θ y).1 (θ y).2.1 (θ y).2.2 x) p :=
      ((hasFDerivAt_paramGaussian (θ p) x).differentiableAt.restrictScalars ℝ).comp p hθ
    change TauCeti.wirtingerDeriv (fun y ↦ φ y x * Complex.paramGaussian (θ y).1 (θ y).2.1
      (θ y).2.2 x) p v = _
    rw [wirtingerDeriv_mul_real (hx p (Metric.mem_ball_self hr)) hgx v,
      wirtingerDeriv_comp_paramGaussian hθ x v]
  have hF_W : Integrable (fun x : ℝ ↦ TauCeti.wirtingerDeriv (fun y ↦ F y x) p v) volume :=
    ((hF'v.sub (hF'Iv.smul Complex.I)).smul (2 : ℂ)⁻¹).congr (Filter.Eventually.of_forall fun x ↦ by
      change (2 : ℂ)⁻¹ • (F' p x v - Complex.I • F' p x (Complex.I • v)) = _
      dsimp only; rw [TauCeti.wirtingerDeriv_apply])
  have hpart1 : Integrable (fun x : ℝ ↦ TauCeti.wirtingerDeriv (fun y ↦ φ y x) p v *
      Complex.paramGaussian (θ p).1 (θ p).2.1 (θ p).2.2 x) volume :=
    ((hF_W.congr hae_split).sub hquad_int).congr (Filter.Eventually.of_forall fun x ↦ by simp)
  rw [← hW_int, integral_congr_ae hae_split, integral_add hpart1 hquad_int,
    gaussianIntegral_def, gaussianIntegral_def]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

private noncomputable def starTripleCLM : (ℂ × ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ) :=
  let conjR : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
  (conjR.comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))).prod
    ((conjR.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)))).prod
      (conjR.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)))))

private lemma wirtingerDeriv_starTriple_add (η ξ v : ℂ × ℂ × ℂ) :
    TauCeti.wirtingerDeriv (fun z : ℂ × ℂ × ℂ ↦
      (star z.1 + η.1, star z.2.1 + η.2.1, star z.2.2 + η.2.2)) ξ v = 0 := by
  have hf : HasFDerivAt (fun z : ℂ × ℂ × ℂ ↦
      (star z.1 + η.1, star z.2.1 + η.2.1, star z.2.2 + η.2.2)) starTripleCLM ξ :=
    starTripleCLM.hasFDerivAt.add_const η
  rw [TauCeti.wirtingerDeriv_apply, hf.fderiv, show starTripleCLM (Complex.I • v) =
    -Complex.I • starTripleCLM v by ext <;> simp [starTripleCLM]]
  ext <;> simp <;> ring_nf <;> simp [Complex.I_sq]

/-- Left Wirtinger gradient with respect to `ξ` of the Gaussian-weighted inner product
`I(star z + η; star (Q₁(z, η)) * Q₂(z, η))`, where the Gaussian exponent has zero `ξ`-Wirtinger
derivative. -/
theorem wirtingerDeriv_inner_mul_paramGaussian_left
    {Q₁ Q₂ : (ℂ × ℂ × ℂ) → (ℂ × ℂ × ℂ) → ℝ → ℂ} {ξ η : ℂ × ℂ × ℂ} {r : ℝ} {bound : ℝ → ℝ}
    (hr : 0 < r)
    (hφ_meas : ∀ᶠ z in 𝓝 ξ, AEStronglyMeasurable (fun x : ℝ ↦ (star (Q₁ z η x) * Q₂ z η x) *
      Complex.paramGaussian (star z.1 + η.1) (star z.2.1 + η.2.1) (star z.2.2 + η.2.2) x) volume)
    (hF_int : Integrable (fun x : ℝ ↦ (star (Q₁ ξ η x) * Q₂ ξ η x) *
      Complex.paramGaussian (star ξ.1 + η.1) (star ξ.2.1 + η.2.1) (star ξ.2.2 + η.2.2) x) volume)
    (hQ₁_diff : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball ξ r, DifferentiableAt ℂ (fun w ↦ Q₁ w η x) z)
    (hQ₂_diff : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball ξ r, DifferentiableAt ℂ (fun w ↦ Q₂ w η x) z)
    (hF'_meas : AEStronglyMeasurable (fun x : ℝ ↦ fderiv ℝ (fun z ↦ (star (Q₁ z η x) * Q₂ z η x) *
      Complex.paramGaussian (star z.1 + η.1) (star z.2.1 + η.2.1) (star z.2.2 + η.2.2) x) ξ) volume)
    (h_bound : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball ξ r, ‖fderiv ℝ (fun w ↦ (star (Q₁ w η x) *
      Q₂ w η x) * Complex.paramGaussian (star w.1 + η.1) (star w.2.1 + η.2.1)
      (star w.2.2 + η.2.2) x) z‖ ≤ bound x)
    (hbound_int : Integrable bound volume) (v : ℂ × ℂ × ℂ) :
    TauCeti.wirtingerDeriv (fun z : ℂ × ℂ × ℂ ↦ gaussianIntegral (star z.1 + η.1)
      (star z.2.1 + η.2.1) (star z.2.2 + η.2.2) (fun x ↦ star (Q₁ z η x) * Q₂ z η x)) ξ v =
      gaussianIntegral (star ξ.1 + η.1) (star ξ.2.1 + η.2.1) (star ξ.2.2 + η.2.2)
        (fun x ↦ star (Q₁ ξ η x) * fderiv ℂ (fun z ↦ Q₂ z η x) ξ v) := by
  let θ : (ℂ × ℂ × ℂ) → ℂ × ℂ × ℂ :=
    fun z ↦ (star z.1 + η.1, star z.2.1 + η.2.1, star z.2.2 + η.2.2)
  have hθ_d (z) : DifferentiableAt ℝ θ z :=
    (starTripleCLM.hasFDerivAt.add_const η).differentiableAt
  have hφ_d : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball ξ r,
      DifferentiableAt ℝ (fun w ↦ star (Q₁ w η x) * Q₂ w η x) z := by
    filter_upwards [hQ₁_diff, hQ₂_diff] with x h1 h2 z hz
    exact ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).differentiableAt.comp z
      ((h1 z hz).restrictScalars ℝ)).mul ((h2 z hz).restrictScalars ℝ)
  have hW_zero : TauCeti.wirtingerDeriv θ ξ v = 0 := wirtingerDeriv_starTriple_add η ξ v
  have hres := wirtingerDeriv_gaussianIntegral hr (hθ_d ξ) (fun z _ ↦ hθ_d z)
    hφ_meas hF_int hφ_d hF'_meas h_bound hbound_int v (by simp [hW_zero])
  simp only [θ, hW_zero, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, gaussianIntegral_def,
    zero_mul, integral_zero] at hres
  change TauCeti.wirtingerDeriv (fun z : ℂ × ℂ × ℂ ↦ ∫ x : ℝ, (star (Q₁ z η x) * Q₂ z η x) *
      Complex.paramGaussian (star z.1 + η.1) (star z.2.1 + η.2.1) (star z.2.2 + η.2.2) x) ξ v = _
  rw [hres, gaussianIntegral_def]; refine integral_congr_ae ?_
  filter_upwards [hQ₁_diff, hQ₂_diff] with x h1 h2
  rw [Complex.wirtingerDeriv_star_mul (h1 ξ (Metric.mem_ball_self hr))
    (h2 ξ (Metric.mem_ball_self hr)) v]

/-- Right Wirtinger gradient with respect to `η` of the Gaussian-weighted inner product
`I(star ξ + w; star (Q₁(ξ, w)) * Q₂(ξ, w))`. -/
theorem wirtingerDeriv_inner_mul_paramGaussian_right
    {Q₁ Q₂ : (ℂ × ℂ × ℂ) → (ℂ × ℂ × ℂ) → ℝ → ℂ} {ξ η : ℂ × ℂ × ℂ} {r : ℝ} {bound : ℝ → ℝ}
    (hr : 0 < r)
    (hφ_meas : ∀ᶠ w in 𝓝 η, AEStronglyMeasurable (fun x : ℝ ↦ (star (Q₁ ξ w x) * Q₂ ξ w x) *
      Complex.paramGaussian (star ξ.1 + w.1) (star ξ.2.1 + w.2.1) (star ξ.2.2 + w.2.2) x) volume)
    (hF_int : Integrable (fun x : ℝ ↦ (star (Q₁ ξ η x) * Q₂ ξ η x) *
      Complex.paramGaussian (star ξ.1 + η.1) (star ξ.2.1 + η.2.1) (star ξ.2.2 + η.2.2) x) volume)
    (hQ₁_diff : ∀ᵐ x ∂volume, ∀ w ∈ Metric.ball η r, DifferentiableAt ℂ (fun z ↦ Q₁ ξ z x) w)
    (hQ₂_diff : ∀ᵐ x ∂volume, ∀ w ∈ Metric.ball η r, DifferentiableAt ℂ (fun z ↦ Q₂ ξ z x) w)
    (hF'_meas : AEStronglyMeasurable (fun x : ℝ ↦ fderiv ℝ (fun w ↦ (star (Q₁ ξ w x) * Q₂ ξ w x) *
      Complex.paramGaussian (star ξ.1 + w.1) (star ξ.2.1 + w.2.1) (star ξ.2.2 + w.2.2) x) η) volume)
    (h_bound : ∀ᵐ x ∂volume, ∀ w ∈ Metric.ball η r, ‖fderiv ℝ (fun z ↦ (star (Q₁ ξ z x) *
      Q₂ ξ z x) * Complex.paramGaussian (star ξ.1 + z.1) (star ξ.2.1 + z.2.1)
      (star ξ.2.2 + z.2.2) x) w‖ ≤ bound x)
    (hbound_int : Integrable bound volume) (v : ℂ × ℂ × ℂ)
    (hquad_int : Integrable (fun x : ℝ ↦ (star (Q₁ ξ η x) * Q₂ ξ η x) *
      ((-(x : ℂ) ^ 2 * v.1 + (x : ℂ) * v.2.1 + v.2.2) *
        Complex.paramGaussian (star ξ.1 + η.1) (star ξ.2.1 + η.2.1) (star ξ.2.2 + η.2.2) x))
      volume) :
    TauCeti.wirtingerDeriv (fun w : ℂ × ℂ × ℂ ↦ gaussianIntegral (star ξ.1 + w.1)
      (star ξ.2.1 + w.2.1) (star ξ.2.2 + w.2.2) (fun x ↦ star (Q₁ ξ w x) * Q₂ ξ w x)) η v =
      gaussianIntegral (star ξ.1 + η.1) (star ξ.2.1 + η.2.1) (star ξ.2.2 + η.2.2)
        (fun x ↦ star (Q₁ ξ η x) * fderiv ℂ (fun w ↦ Q₂ ξ w x) η v) +
      gaussianIntegral (star ξ.1 + η.1) (star ξ.2.1 + η.2.1) (star ξ.2.2 + η.2.2)
        (fun x ↦ (star (Q₁ ξ η x) * Q₂ ξ η x) *
          (-(x : ℂ) ^ 2 * v.1 + (x : ℂ) * v.2.1 + v.2.2)) := by
  let θ : (ℂ × ℂ × ℂ) → ℂ × ℂ × ℂ :=
    fun w ↦ (star ξ.1 + w.1, star ξ.2.1 + w.2.1, star ξ.2.2 + w.2.2)
  have hθ_hol (w : ℂ × ℂ × ℂ) : HasFDerivAt θ (ContinuousLinearMap.id ℂ (ℂ × ℂ × ℂ)) w :=
    (ContinuousLinearMap.id ℂ (ℂ × ℂ × ℂ)).hasFDerivAt.const_add (star ξ)
  have hW_id : TauCeti.wirtingerDeriv θ η v = v := by
    rw [(hθ_hol η).differentiableAt.wirtingerDeriv_eq_fderiv, (hθ_hol η).fderiv]; rfl
  have hφ_d : ∀ᵐ x ∂volume, ∀ w ∈ Metric.ball η r,
      DifferentiableAt ℝ (fun z ↦ star (Q₁ ξ z x) * Q₂ ξ z x) w := by
    filter_upwards [hQ₁_diff, hQ₂_diff] with x h1 h2 w hw
    exact ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).differentiableAt.comp w
      ((h1 w hw).restrictScalars ℝ)).mul ((h2 w hw).restrictScalars ℝ)
  have hres := wirtingerDeriv_gaussianIntegral hr ((hθ_hol η).differentiableAt.restrictScalars ℝ)
    (fun w _ ↦ (hθ_hol w).differentiableAt.restrictScalars ℝ) hφ_meas hF_int hφ_d hF'_meas
    h_bound hbound_int v (by rw [hW_id]; exact hquad_int)
  rw [hW_id] at hres; rw [hres]; congr 1
  rw [gaussianIntegral_def, gaussianIntegral_def]; refine integral_congr_ae ?_
  filter_upwards [hQ₁_diff, hQ₂_diff] with x h1 h2
  rw [Complex.wirtingerDeriv_star_mul (h1 η (Metric.mem_ball_self hr))
    (h2 η (Metric.mem_ball_self hr)) v]

/-- Convolution coefficient `c_s(ξ, η) = ∑_{i+j=s, i≤m, j≤n} α_i(star ξ, star η) * β_j(ξ, η)`. -/
noncomputable def polyPairingCoeff (m n : ℕ)
    (α β : ℕ → (ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ) → ℂ) (s : ℕ) (ξ η : ℂ × ℂ × ℂ) : ℂ :=
  ∑ ij ∈ (Finset.antidiagonal s).filter (fun ij ↦ ij.1 ≤ m ∧ ij.2 ≤ n),
    α ij.1 (star ξ, star η) * β ij.2 (ξ, η)

lemma polyPairingCoeff_def (m n : ℕ) (α β : ℕ → (ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ) → ℂ) (s : ℕ)
    (ξ η : ℂ × ℂ × ℂ) : polyPairingCoeff m n α β s ξ η =
      ∑ ij ∈ (Finset.antidiagonal s).filter (fun ij ↦ ij.1 ≤ m ∧ ij.2 ≤ n),
        α ij.1 (star ξ, star η) * β ij.2 (ξ, η) := by rfl

private lemma coeff_polySum_range (k : ℕ) (c : ℕ → ℂ) (i : ℕ) :
    (∑ j ∈ Finset.range (k + 1), C (c j) * X ^ j).coeff i = if i ≤ k then c i else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hi : i ≤ k
  · rw [ite_eq_left hi, Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right (fun h ↦ hj h.symm))
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot)]; simp
  · rw [ite_eq_right hi, Finset.sum_eq_zero]
    exact fun j hj ↦ ite_eq_right fun h ↦ hi
      (by subst h; exact Nat.le_of_lt_succ (Finset.mem_range.mp hj))

private lemma natDegree_polySum_range_le (k : ℕ) (c : ℕ → ℂ) :
    (∑ j ∈ Finset.range (k + 1), C (c j) * X ^ j).natDegree ≤ k :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
    rw [coeff_polySum_range, ite_eq_right (by omega)]

/-- Inner product of two polynomial-weighted complex Gaussians expressed via `polyPairingCoeff`
and `Complex.gaussianMoment` under conjugation symmetry of the left coefficients. -/
theorem inner_evalParamGaussianLp_eq_polyPairingCoeff {m n : ℕ}
    {α β : ℕ → (ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ) → ℂ} {ξ η : ℂ × ℂ × ℂ}
    (hξ : 0 < ξ.1.re) (hη : 0 < η.1.re)
    (hconj : ∀ i ∈ Finset.range (m + 1), ∀ ξ' η', star (α i (ξ', η')) = α i (star ξ', star η'))
    {h₁ h₂ : Lp ℂ 2 (volume : Measure ℝ)}
    (hh₁ : (h₁ : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (∑ i ∈ Finset.range (m + 1),
      α i (ξ, η) * (x : ℂ) ^ i) * Complex.paramGaussian ξ.1 ξ.2.1 ξ.2.2 x)
    (hh₂ : (h₂ : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (∑ j ∈ Finset.range (n + 1),
      β j (ξ, η) * (x : ℂ) ^ j) * Complex.paramGaussian η.1 η.2.1 η.2.2 x) :
    ⟪h₁, h₂⟫_ℂ = ∑ s ∈ Finset.range (m + n + 1), polyPairingCoeff m n α β s ξ η *
      Complex.gaussianMoment s (star ξ.1 + η.1) (star ξ.2.1 + η.2.1) (star ξ.2.2 + η.2.2) := by
  let p : ℂ[X] := ∑ i ∈ Finset.range (m + 1), C (α i (ξ, η)) * X ^ i
  let q : ℂ[X] := ∑ j ∈ Finset.range (n + 1), C (β j (ξ, η)) * X ^ j
  have hh₁_eq : h₁ = Complex.evalParamGaussianLp p ξ.1 ξ.2.1 ξ.2.2 hξ := Lp.ext <| by
    filter_upwards [hh₁, Complex.coeFn_evalParamGaussianLp_ae p ξ.1 ξ.2.1 ξ.2.2 hξ] with x h1 h2
    simp [h1, h2, p, eval_finsetSum]
  have hh₂_eq : h₂ = Complex.evalParamGaussianLp q η.1 η.2.1 η.2.2 hη := Lp.ext <| by
    filter_upwards [hh₂, Complex.coeFn_evalParamGaussianLp_ae q η.1 η.2.1 η.2.2 hη] with x h1 h2
    simp [h1, h2, q, eval_finsetSum]
  have hcoeff (s : ℕ) : (p.map (starRingEnd ℂ) * q).coeff s = polyPairingCoeff m n α β s ξ η := by
    rw [Complex.coeff_map_star_mul p q s, polyPairingCoeff_def,
      ← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal s)
        (fun ij ↦ ij.1 ≤ m ∧ ij.2 ≤ n)]
    have hzero : (∑ ij ∈ (Finset.antidiagonal s).filter (fun ij ↦ ¬(ij.1 ≤ m ∧ ij.2 ≤ n)),
        star (p.coeff ij.1) * q.coeff ij.2) = 0 := Finset.sum_eq_zero fun ij hij ↦ by
      rcases not_and_or.mp (Finset.mem_filter.mp hij).2 with h1 | h2
      · simp [p, h1]
      · simp [q, h2]
    rw [hzero, add_zero]; refine Finset.sum_congr rfl fun ij hij ↦ ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hij).2
    rw [coeff_polySum_range m _ ij.1, coeff_polySum_range n _ ij.2, ite_eq_left h1, ite_eq_left h2,
      hconj ij.1 (Finset.mem_range.mpr (Nat.lt_succ_of_le h1)) ξ η]
  rw [hh₁_eq, hh₂_eq, Complex.inner_evalParamGaussianLp p q hξ hη, ← Finset.sum_subset
    (Finset.range_mono (by linarith [natDegree_polySum_range_le m (fun i ↦ α i (ξ, η)),
      natDegree_polySum_range_le n (fun j ↦ β j (ξ, η))] :
      p.natDegree + q.natDegree + 1 ≤ m + n + 1))]
  · exact Finset.sum_congr rfl fun s _ ↦ by rw [hcoeff s]
  · intro s _ hs_not
    rw [← hcoeff s, coeff_eq_zero_of_natDegree_lt (((natDegree_mul_le).trans
      (add_le_add natDegree_map_le le_rfl)).trans_lt (by simpa [Finset.mem_range] using hs_not)),
      zero_mul]

private lemma wirtingerDeriv_polyPairing_aux {m n s : ℕ}
    {α₁ α₀ β₀ : ℕ → (ℂ × ℂ × ℂ) → ℂ} {x : ℂ × ℂ × ℂ}
    (hconj : ∀ i ∈ Finset.range (m + 1), ∀ z, star (α₀ i z) = α₁ i z)
    (hα : ∀ i ∈ Finset.range (m + 1), DifferentiableAt ℂ (α₀ i) x)
    (hβ : ∀ j ∈ Finset.range (n + 1), DifferentiableAt ℂ (β₀ j) x) (v : ℂ × ℂ × ℂ) :
    TauCeti.wirtingerDeriv (fun z ↦ ∑ ij ∈ (Finset.antidiagonal s).filter
        (fun ij ↦ ij.1 ≤ m ∧ ij.2 ≤ n), α₁ ij.1 z * β₀ ij.2 z) x v =
      ∑ ij ∈ (Finset.antidiagonal s).filter (fun ij ↦ ij.1 ≤ m ∧ ij.2 ≤ n),
        α₁ ij.1 x * fderiv ℂ (β₀ ij.2) x v := by
  have hfun : (fun z ↦ ∑ ij ∈ (Finset.antidiagonal s).filter (fun ij ↦ ij.1 ≤ m ∧ ij.2 ≤ n),
        α₁ ij.1 z * β₀ ij.2 z) = fun z ↦ ∑ ij ∈ (Finset.antidiagonal s).filter
        (fun ij ↦ ij.1 ≤ m ∧ ij.2 ≤ n), star (α₀ ij.1 z) * β₀ ij.2 z :=
    funext fun z ↦ Finset.sum_congr rfl fun ij hij ↦ by
      rw [hconj ij.1 (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hij).2.1)) z]
  rw [hfun, Complex.wirtingerDeriv_fun_sum]
  · simp only [sum_apply]; refine Finset.sum_congr rfl fun ij hij ↦ ?_
    obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hij).2
    rw [Complex.wirtingerDeriv_star_mul (hα ij.1 (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
      (hβ ij.2 (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) v,
      hconj ij.1 (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) x]
  · intro ij hij; obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hij).2
    exact ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).differentiableAt.comp x
      ((hα ij.1 (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).restrictScalars ℝ)).mul
      ((hβ ij.2 (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).restrictScalars ℝ)

/-- Wirtinger derivative of `polyPairingCoeff` with respect to `ξ` under conjugation symmetry. -/
theorem wirtingerDeriv_polyPairingCoeff_left {m n : ℕ}
    {α β : ℕ → (ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ) → ℂ} {ξ η : ℂ × ℂ × ℂ}
    (hconj : ∀ i ∈ Finset.range (m + 1), ∀ ξ' η', star (α i (ξ', η')) = α i (star ξ', star η'))
    (hα : ∀ i ∈ Finset.range (m + 1), DifferentiableAt ℂ (fun z ↦ α i (z, η)) ξ)
    (hβ : ∀ j ∈ Finset.range (n + 1), DifferentiableAt ℂ (fun z ↦ β j (z, η)) ξ)
    (s : ℕ) (v : ℂ × ℂ × ℂ) :
    TauCeti.wirtingerDeriv (fun z ↦ polyPairingCoeff m n α β s z η) ξ v =
      ∑ ij ∈ (Finset.antidiagonal s).filter (fun ij ↦ ij.1 ≤ m ∧ ij.2 ≤ n),
        α ij.1 (star ξ, star η) * fderiv ℂ (fun z ↦ β ij.2 (z, η)) ξ v :=
  wirtingerDeriv_polyPairing_aux (fun i hi z ↦ hconj i hi z η) hα hβ v

/-- Wirtinger derivative of `polyPairingCoeff` with respect to `η` under conjugation symmetry. -/
theorem wirtingerDeriv_polyPairingCoeff_right {m n : ℕ}
    {α β : ℕ → (ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ) → ℂ} {ξ η : ℂ × ℂ × ℂ}
    (hconj : ∀ i ∈ Finset.range (m + 1), ∀ ξ' η', star (α i (ξ', η')) = α i (star ξ', star η'))
    (hα : ∀ i ∈ Finset.range (m + 1), DifferentiableAt ℂ (fun w ↦ α i (ξ, w)) η)
    (hβ : ∀ j ∈ Finset.range (n + 1), DifferentiableAt ℂ (fun w ↦ β j (ξ, w)) η)
    (s : ℕ) (v : ℂ × ℂ × ℂ) :
    TauCeti.wirtingerDeriv (fun w ↦ polyPairingCoeff m n α β s ξ w) η v =
      ∑ ij ∈ (Finset.antidiagonal s).filter (fun ij ↦ ij.1 ≤ m ∧ ij.2 ≤ n),
        α ij.1 (star ξ, star η) * fderiv ℂ (fun w ↦ β ij.2 (ξ, w)) η v :=
  wirtingerDeriv_polyPairing_aux (fun i hi w ↦ hconj i hi ξ w) hα hβ v

/-- Left Wirtinger gradient in `ξ` of a polynomial-weighted complex Gaussian inner product. -/
theorem wirtingerDeriv_inner_polyParamGaussian_left {m n : ℕ}
    {α β : ℕ → (ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ) → ℂ} {ξ η : ℂ × ℂ × ℂ}
    (hξ : 0 < ξ.1.re) (hη : 0 < η.1.re)
    (hconj : ∀ i ∈ Finset.range (m + 1), ∀ ξ' η', star (α i (ξ', η')) = α i (star ξ', star η'))
    (hα : ∀ i ∈ Finset.range (m + 1), DifferentiableAt ℂ (fun z ↦ α i (z, η)) ξ)
    (hβ : ∀ j ∈ Finset.range (n + 1), DifferentiableAt ℂ (fun z ↦ β j (z, η)) ξ)
    (v : ℂ × ℂ × ℂ) :
    TauCeti.wirtingerDeriv (fun z : ℂ × ℂ × ℂ ↦
      ∫ x : ℝ, star ((∑ i ∈ Finset.range (m + 1), α i (z, η) * (x : ℂ) ^ i) *
            Complex.paramGaussian z.1 z.2.1 z.2.2 x) *
          ((∑ j ∈ Finset.range (n + 1), β j (z, η) * (x : ℂ) ^ j) *
            Complex.paramGaussian η.1 η.2.1 η.2.2 x)) ξ v =
      ∑ s ∈ Finset.range (m + n + 1),
        TauCeti.wirtingerDeriv (fun z ↦ polyPairingCoeff m n α β s z η) ξ v *
          Complex.gaussianMoment s (star ξ.1 + η.1) (star ξ.2.1 + η.2.1) (star ξ.2.2 + η.2.2) := by
  rw [Complex.wirtingerDeriv_integral_star_paramGaussian_left hξ hη hα hβ v]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [wirtingerDeriv_polyPairingCoeff_left hconj hα hβ s v]
  congr 1; refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [hconj ij.1 (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hij).2.1)) ξ η]

/-- Right Wirtinger gradient in `η` of a polynomial-weighted complex Gaussian inner product. -/
theorem wirtingerDeriv_inner_polyParamGaussian_right {m n : ℕ}
    {α β : ℕ → (ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ) → ℂ} {ξ η : ℂ × ℂ × ℂ}
    (hξ : 0 < ξ.1.re) (hη : 0 < η.1.re)
    (hconj : ∀ i ∈ Finset.range (m + 1), ∀ ξ' η', star (α i (ξ', η')) = α i (star ξ', star η'))
    (hα : ∀ i ∈ Finset.range (m + 1), DifferentiableAt ℂ (fun w ↦ α i (ξ, w)) η)
    (hβ : ∀ j ∈ Finset.range (n + 1), DifferentiableAt ℂ (fun w ↦ β j (ξ, w)) η)
    (v : ℂ × ℂ × ℂ) :
    TauCeti.wirtingerDeriv (fun w : ℂ × ℂ × ℂ ↦
      ∫ x : ℝ, star ((∑ i ∈ Finset.range (m + 1), α i (ξ, w) * (x : ℂ) ^ i) *
            Complex.paramGaussian ξ.1 ξ.2.1 ξ.2.2 x) *
          ((∑ j ∈ Finset.range (n + 1), β j (ξ, w) * (x : ℂ) ^ j) *
            Complex.paramGaussian w.1 w.2.1 w.2.2 x)) η v =
      ∑ s ∈ Finset.range (m + n + 1),
        (TauCeti.wirtingerDeriv (fun w ↦ polyPairingCoeff m n α β s ξ w) η v *
            Complex.gaussianMoment s (star ξ.1 + η.1) (star ξ.2.1 + η.2.1) (star ξ.2.2 + η.2.2) +
          polyPairingCoeff m n α β s ξ η *
            fderiv ℂ (fun w : ℂ × ℂ × ℂ ↦
              Complex.gaussianMoment s (star ξ.1 + w.1) (star ξ.2.1 + w.2.1) (star ξ.2.2 + w.2.2))
              η v) := by
  have ha_pos : 0 < (star ξ.1 + η.1).re := by simpa using add_pos hξ hη
  have hmom_fderiv (s : ℕ) : fderiv ℂ (fun w : ℂ × ℂ × ℂ ↦
      Complex.gaussianMoment s (star ξ.1 + w.1) (star ξ.2.1 + w.2.1) (star ξ.2.2 + w.2.2)) η v =
      -Complex.gaussianMoment (s + 2) (star ξ.1 + η.1) (star ξ.2.1 + η.2.1)
          (star ξ.2.2 + η.2.2) * v.1 +
        Complex.gaussianMoment (s + 1) (star ξ.1 + η.1) (star ξ.2.1 + η.2.1)
          (star ξ.2.2 + η.2.2) * v.2.1 +
        Complex.gaussianMoment s (star ξ.1 + η.1) (star ξ.2.1 + η.2.1)
          (star ξ.2.2 + η.2.2) * v.2.2 := by
    have hcomp := (Complex.hasFDerivAt_gaussianMoment s ha_pos).comp η
      ((ContinuousLinearMap.id ℂ (ℂ × ℂ × ℂ)).hasFDerivAt.const_add (star ξ))
    change fderiv ℂ ((fun q : ℂ × ℂ × ℂ ↦ Complex.gaussianMoment s q.1 q.2.1 q.2.2) ∘
      fun w : ℂ × ℂ × ℂ ↦ star ξ + (ContinuousLinearMap.id ℂ (ℂ × ℂ × ℂ)) w) η v = _
    rw [hcomp.fderiv]; simp [smul_eq_mul]
  rw [Complex.wirtingerDeriv_integral_star_paramGaussian_right hξ hη hα hβ v]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [wirtingerDeriv_polyPairingCoeff_right hconj hα hβ s v, polyPairingCoeff_def, hmom_fderiv s]
  refine congrArg₂ (· + ·) (congrArg (· * _) (Finset.sum_congr rfl fun ij hij ↦ ?_))
    (congrArg (· * _) (Finset.sum_congr rfl fun ij hij ↦ ?_)) <;>
    rw [hconj ij.1 (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hij).2.1)) ξ η]

end InnerProductsAndGradients

end Papers.arxiv_2607_15086
