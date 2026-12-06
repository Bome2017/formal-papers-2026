module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelo Garate, Felipe Osorio, Federico
   Crudu, "An invariant modification of the bilinear form test", arXiv:2602.05592v1,
   https://arxiv.org/abs/2602.05592. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Algebra.Order.Star.Real

/-!
# Definitions for the Bilinear Form Test Statistic

This module formalizes the mathematical objects introduced in Section 2 (`sec:BF`) and
Section 3 (`sec:invariance`, Definition 3.2) of Gárate, Osorio, and Crudu,
*An invariant modification of the bilinear form test* (`arXiv:2602.05592v1`):

- Genuine Fréchet-derivative Jacobian (`jacobian`), gradient (`grad`), and Hessian (`hessian`)
  on `Fin p → ℝ`, together with their chain rules (`jacobian_comp`, `grad_comp`).
- Full-row-rank Moore–Penrose formula `G.pinv = Gᵀ * (G * Gᵀ)⁻¹` (`pinv_eq_transpose_mul_inv`)
  and `G * G.pinv = 1` (`mul_pinv_eq_one_of_fullRowRank`).
- Auxiliary matrices `bfMatrixS` ($\mathbf{S} = \mathbf{G}(-\mathbf{A})^{-1}\mathbf{G}^\top$) and
  `bfMatrixOmega` ($\mathbf{\Omega} = \mathbf{G}\mathbf{A}^{-1}\mathbf{B}\mathbf{A}^{-1}
  \mathbf{G}^\top$).
- The bilinear form test statistic `bfStat` (Equation (2.2)), its function-level form `bfStatFun`,
  the feasible statistic `feasibleBfStat` (Remark in Section 2), the quasi-score form
  `bfStatQuasiScore`, and the corrected statistic `correctedBfStat` (Definition 3.2,
  Equation (3.3)).
- Unrestricted and constrained extremum estimators (`IsUnrestrictedExtremumEstimator`,
  `IsConstrainedExtremumEstimator`) and their equivariance under bijective reparameterizations.
-/

public section

namespace Papers.arxiv_2602_05592

open Matrix

/-! ### Differential calculus: Jacobian, gradient, Hessian, and chain rules -/

section Calculus

/-- The `q × p` Jacobian matrix `∂g(θ)/∂θᵀ` of a map `g : (Fin p → ℝ) → (Fin q → ℝ)` at `θ`,
defined via the Fréchet derivative `fderiv ℝ g θ`. -/
@[nolint defsWithUnderscore]
noncomputable def jacobian {p q : ℕ} (g : (Fin p → ℝ) → (Fin q → ℝ)) (θ : Fin p → ℝ) :
    Matrix (Fin q) (Fin p) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ g θ (Pi.single j 1) i

/-- Definitional unfolding of `jacobian`. -/
theorem jacobian_def {p q : ℕ} (g : (Fin p → ℝ) → (Fin q → ℝ)) (θ : Fin p → ℝ) :
    jacobian g θ = Matrix.of fun i j ↦ fderiv ℝ g θ (Pi.single j 1) i := by rfl

/-- Entrywise evaluation of `jacobian`. -/
@[simp]
theorem jacobian_apply {p q : ℕ} (g : (Fin p → ℝ) → (Fin q → ℝ)) (θ : Fin p → ℝ)
    (i : Fin q) (j : Fin p) :
    jacobian g θ i j = fderiv ℝ g θ (Pi.single j 1) i := by rfl

/-- The gradient vector `∂Q(θ)/∂θ` of a scalar objective `Q : (Fin p → ℝ) → ℝ` at `θ`, defined via
the Fréchet derivative `fderiv ℝ Q θ`. -/
@[nolint defsWithUnderscore]
noncomputable def grad {p : ℕ} (Q : (Fin p → ℝ) → ℝ) (θ : Fin p → ℝ) : Fin p → ℝ :=
  fun j ↦ fderiv ℝ Q θ (Pi.single j 1)

/-- Definitional unfolding of `grad`. -/
theorem grad_def {p : ℕ} (Q : (Fin p → ℝ) → ℝ) (θ : Fin p → ℝ) :
    grad Q θ = fun j ↦ fderiv ℝ Q θ (Pi.single j 1) := by rfl

/-- Coordinatewise evaluation of `grad`. -/
@[simp]
theorem grad_apply {p : ℕ} (Q : (Fin p → ℝ) → ℝ) (θ : Fin p → ℝ) (j : Fin p) :
    grad Q θ j = fderiv ℝ Q θ (Pi.single j 1) := by rfl

/-- The `p × p` Hessian matrix `∂²Q(θ)/∂θ∂θᵀ` of a scalar objective `Q : (Fin p → ℝ) → ℝ` at `θ`,
defined as the Jacobian of `grad Q`. -/
@[nolint defsWithUnderscore]
noncomputable def hessian {p : ℕ} (Q : (Fin p → ℝ) → ℝ) (θ : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  jacobian (grad Q) θ

/-- Definitional unfolding of `hessian`. -/
theorem hessian_def {p : ℕ} (Q : (Fin p → ℝ) → ℝ) (θ : Fin p → ℝ) :
    hessian Q θ = jacobian (grad Q) θ := by rfl

/-- Entrywise evaluation of `hessian`. -/
@[simp]
theorem hessian_apply {p : ℕ} (Q : (Fin p → ℝ) → ℝ) (θ : Fin p → ℝ) (i j : Fin p) :
    hessian Q θ i j = fderiv ℝ (grad Q) θ (Pi.single j 1) i := by rfl

private lemma pi_eq_sum_smul_single {p : ℕ} (v : Fin p → ℝ) :
    v = ∑ j : Fin p, v j • Pi.single j (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- Multiplication by the Jacobian matrix recovers the Fréchet derivative `fderiv ℝ g θ`. -/
theorem jacobian_mulVec_eq_fderiv {p q : ℕ} (g : (Fin p → ℝ) → (Fin q → ℝ))
    (θ v : Fin p → ℝ) :
    jacobian g θ *ᵥ v = fderiv ℝ g θ v := by
  conv_rhs => rw [pi_eq_sum_smul_single v]
  rw [map_sum]
  ext i
  simp only [Matrix.mulVec, dotProduct, jacobian_apply, Finset.sum_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Inner product with the gradient vector recovers the Fréchet derivative `fderiv ℝ Q θ`. -/
theorem dotProduct_grad_eq_fderiv {p : ℕ} (Q : (Fin p → ℝ) → ℝ) (θ v : Fin p → ℝ) :
    grad Q θ ⬝ᵥ v = fderiv ℝ Q θ v := by
  conv_rhs => rw [pi_eq_sum_smul_single v]
  rw [map_sum]
  simp only [dotProduct, grad_apply, map_smul, smul_eq_mul, mul_comm]

/-- **Chain rule for Jacobians (derives Assumption B1):** if `g` is differentiable at `φInv θstar`
and `φInv` is differentiable at `θstar`, then
`jacobian (g ∘ φInv) θstar = jacobian g (φInv θstar) * jacobian φInv θstar`. -/
theorem jacobian_comp {p q r : ℕ} {g : (Fin p → ℝ) → (Fin q → ℝ)}
    {φInv : (Fin r → ℝ) → (Fin p → ℝ)} {θstar : Fin r → ℝ}
    (hg : DifferentiableAt ℝ g (φInv θstar)) (hφ : DifferentiableAt ℝ φInv θstar) :
    jacobian (g ∘ φInv) θstar = jacobian g (φInv θstar) * jacobian φInv θstar := by
  ext i j
  rw [jacobian_apply, fderiv_comp θstar hg hφ, ContinuousLinearMap.comp_apply,
    ← jacobian_mulVec_eq_fderiv g (φInv θstar)]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, jacobian_apply]

/-- **Chain rule for gradients (derives Assumption B3):** if `Q` is differentiable at `φInv θstar`
and `φInv` is differentiable at `θstar`, then
`grad (Q ∘ φInv) θstar = (jacobian φInv θstar)ᵀ *ᵥ grad Q (φInv θstar)`. -/
theorem grad_comp {p r : ℕ} {Q : (Fin p → ℝ) → ℝ} {φInv : (Fin r → ℝ) → (Fin p → ℝ)}
    {θstar : Fin r → ℝ}
    (hQ : DifferentiableAt ℝ Q (φInv θstar)) (hφ : DifferentiableAt ℝ φInv θstar) :
    grad (Q ∘ φInv) θstar = (jacobian φInv θstar)ᵀ *ᵥ grad Q (φInv θstar) := by
  ext j
  rw [grad_apply, fderiv_comp θstar hQ hφ, ContinuousLinearMap.comp_apply,
    ← dotProduct_grad_eq_fderiv Q (φInv θstar)]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, jacobian_apply, mul_comm]

end Calculus

/-! ### Full-row-rank Moore–Penrose formula -/

section FullRowRank

/-- Full-row-rank formula (`BF_invariance.tex:197`): if `G : Matrix (Fin q) (Fin p) ℝ` has full
row rank (injective `vecMul`), then its Moore–Penrose pseudoinverse is `Gᵀ * (G * Gᵀ)⁻¹`. -/
theorem pinv_eq_transpose_mul_inv {p q : ℕ} {G : Matrix (Fin q) (Fin p) ℝ}
    (hG : Function.Injective G.vecMul) :
    G.pinv = Gᵀ * (G * Gᵀ)⁻¹ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_eq_of_vecMul_injective hG

/-- If `G : Matrix (Fin q) (Fin p) ℝ` has full row rank (injective `vecMul`), then
`G * G.pinv = 1`. -/
theorem mul_pinv_eq_one_of_fullRowRank {p q : ℕ} {G : Matrix (Fin q) (Fin p) ℝ}
    (hG : Function.Injective G.vecMul) :
    G * G.pinv = 1 := by
  rw [pinv_eq_transpose_mul_inv hG, ← Matrix.mul_assoc]
  have hU : IsUnit (G * Gᵀ).det := by
    have hunit : IsUnit (G * Gᴴ) :=
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective G).mpr hG
    rw [conjTranspose_eq_transpose_of_trivial] at hunit
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit
  exact (G * Gᵀ).mul_nonsing_inv hU

end FullRowRank

/-! ### Bilinear form test statistic and auxiliary matrices -/

section BFStatistic

/-- Auxiliary matrix `S = G (-A)⁻¹ Gᵀ` in Section 2 (`BF_invariance.tex:196`). -/
@[nolint defsWithUnderscore]
noncomputable def bfMatrixS {p q : ℕ} (G : Matrix (Fin q) (Fin p) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  G * (-A)⁻¹ * Gᵀ

/-- Definitional unfolding of `bfMatrixS`. -/
theorem bfMatrixS_def {p q : ℕ} (G : Matrix (Fin q) (Fin p) ℝ) (A : Matrix (Fin p) (Fin p) ℝ) :
    bfMatrixS G A = G * (-A)⁻¹ * Gᵀ := by rfl

/-- Auxiliary matrix `Ω = G A⁻¹ B A⁻¹ Gᵀ` in Section 2 (`BF_invariance.tex:196-197`). -/
@[nolint defsWithUnderscore]
noncomputable def bfMatrixOmega {p q : ℕ} (G : Matrix (Fin q) (Fin p) ℝ)
    (A B : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  G * A⁻¹ * B * A⁻¹ * Gᵀ

/-- Definitional unfolding of `bfMatrixOmega`. -/
theorem bfMatrixOmega_def {p q : ℕ} (G : Matrix (Fin q) (Fin p) ℝ)
    (A B : Matrix (Fin p) (Fin p) ℝ) :
    bfMatrixOmega G A B = G * A⁻¹ * B * A⁻¹ * Gᵀ := by rfl

/-- For an invertible square matrix `A`, `(-A)⁻¹ = -A⁻¹`. -/
theorem neg_inv_eq_inv_neg {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) :
    (-A)⁻¹ = -A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, A.mul_nonsing_inv hdet]

/-- Quasi-score identity (`BF_invariance.tex:291-293`): whenever `A` is invertible and `B = -A`,
the matrices `Ω` and `S` coincide (`bfMatrixOmega G A (-A) = bfMatrixS G A`). -/
theorem bfMatrixOmega_eq_bfMatrixS_of_eq_neg {p q : ℕ} (G : Matrix (Fin q) (Fin p) ℝ)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) :
    bfMatrixOmega G A (-A) = bfMatrixS G A := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [bfMatrixOmega_def, bfMatrixS_def, neg_inv_eq_inv_neg hA]
  calc G * A⁻¹ * (-A) * A⁻¹ * Gᵀ
      = -(G * (A⁻¹ * A) * A⁻¹ * Gᵀ) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(G * A⁻¹ * Gᵀ) := by rw [A.nonsing_inv_mul hdet, Matrix.mul_one]
    _ = G * (-A⁻¹) * Gᵀ := by simp only [Matrix.mul_neg, Matrix.neg_mul]

/-- The bilinear form test statistic `BF_n(g)` of Equation (2.2) (`BF_invariance.tex:192-195`):
`BF_n(g) = n * gradQᵀ G⁺ S Ω⁻¹ gVal`. -/
@[nolint defsWithUnderscore]
noncomputable def bfStat {p q : ℕ} (n : ℕ) (gradQ : Fin p → ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
    (A B : Matrix (Fin p) (Fin p) ℝ) (gVal : Fin q → ℝ) : ℝ :=
  (n : ℝ) * (gradQ ⬝ᵥ ((G.pinv * bfMatrixS G A * (bfMatrixOmega G A B)⁻¹) *ᵥ gVal))

/-- Definitional unfolding of `bfStat`. -/
theorem bfStat_def {p q : ℕ} (n : ℕ) (gradQ : Fin p → ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
    (A B : Matrix (Fin p) (Fin p) ℝ) (gVal : Fin q → ℝ) :
    bfStat n gradQ G A B gVal =
      (n : ℝ) * (gradQ ⬝ᵥ ((G.pinv * bfMatrixS G A * (bfMatrixOmega G A B)⁻¹) *ᵥ gVal)) := by
  rfl

/-- Simplified quasi-score form of the bilinear form test statistic when `B = -A` and `S` is
nonsingular (`BF_invariance.tex:291-297, 406-409`): `n * gradQᵀ G⁺ gVal`. -/
@[nolint defsWithUnderscore]
noncomputable def bfStatQuasiScore {p q : ℕ} (n : ℕ) (gradQ : Fin p → ℝ)
    (G : Matrix (Fin q) (Fin p) ℝ) (gVal : Fin q → ℝ) : ℝ :=
  (n : ℝ) * (gradQ ⬝ᵥ (G.pinv *ᵥ gVal))

/-- Definitional unfolding of `bfStatQuasiScore`. -/
theorem bfStatQuasiScore_def {p q : ℕ} (n : ℕ) (gradQ : Fin p → ℝ)
    (G : Matrix (Fin q) (Fin p) ℝ) (gVal : Fin q → ℝ) :
    bfStatQuasiScore n gradQ G gVal = (n : ℝ) * (gradQ ⬝ᵥ (G.pinv *ᵥ gVal)) := by rfl

/-- Function-level bilinear form test statistic `BF_n(g)` evaluated on an objective function `Q`,
hypothesis map `g`, evaluation point `θ` for `G = ∂g(θ)/∂θᵀ`, constrained estimator `θTilde`,
unrestricted estimator `θHat`, and asymptotic Hessian/covariance matrices `A`, `B`. -/
@[nolint defsWithUnderscore]
noncomputable def bfStatFun {p q : ℕ} (n : ℕ) (Q : (Fin p → ℝ) → ℝ)
    (g : (Fin p → ℝ) → (Fin q → ℝ)) (θ θTilde θHat : Fin p → ℝ)
    (A B : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  bfStat n (grad Q θTilde) (jacobian g θ) A B (g θHat)

/-- Definitional unfolding of `bfStatFun`. -/
theorem bfStatFun_def {p q : ℕ} (n : ℕ) (Q : (Fin p → ℝ) → ℝ)
    (g : (Fin p → ℝ) → (Fin q → ℝ)) (θ θTilde θHat : Fin p → ℝ)
    (A B : Matrix (Fin p) (Fin p) ℝ) :
    bfStatFun n Q g θ θTilde θHat A B =
      bfStat n (grad Q θTilde) (jacobian g θ) A B (g θHat) := by rfl

/-- Feasible bilinear form test statistic of the Remark in Section 2 (`BF_invariance.tex:211-216`),
evaluating `G⁺`, `S`, and `Ω` at the constrained estimator `θTilde` using consistent matrix
estimators `Ahat` and `Bhat`. -/
@[nolint defsWithUnderscore]
noncomputable def feasibleBfStat {p q : ℕ} (n : ℕ) (Q : (Fin p → ℝ) → ℝ)
    (g : (Fin p → ℝ) → (Fin q → ℝ)) (θTilde θHat : Fin p → ℝ)
    (Ahat Bhat : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  bfStatFun n Q g θTilde θTilde θHat Ahat Bhat

/-- Definitional unfolding of `feasibleBfStat`. -/
theorem feasibleBfStat_def {p q : ℕ} (n : ℕ) (Q : (Fin p → ℝ) → ℝ)
    (g : (Fin p → ℝ) → (Fin q → ℝ)) (θTilde θHat : Fin p → ℝ)
    (Ahat Bhat : Matrix (Fin p) (Fin p) ℝ) :
    feasibleBfStat n Q g θTilde θHat Ahat Bhat =
      bfStatFun n Q g θTilde θTilde θHat Ahat Bhat := by rfl

/-- Corrected bilinear form test statistic `BF_n^c` of Definition 3.2, Equation (3.3)
(`BF_invariance.tex:318-327`), defined on the reparameterized model `(Qstar, gstar)` with
transformed matrices `Astar`, `Bstar`. -/
@[nolint defsWithUnderscore]
noncomputable def correctedBfStat {p q : ℕ} (n : ℕ) (Qstar : (Fin p → ℝ) → ℝ)
    (gstar : (Fin p → ℝ) → (Fin q → ℝ)) (θstar θTildeStar θHatStar : Fin p → ℝ)
    (Astar Bstar : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  bfStatFun n Qstar gstar θstar θTildeStar θHatStar Astar Bstar

/-- Definitional unfolding of `correctedBfStat`. -/
theorem correctedBfStat_def {p q : ℕ} (n : ℕ) (Qstar : (Fin p → ℝ) → ℝ)
    (gstar : (Fin p → ℝ) → (Fin q → ℝ)) (θstar θTildeStar θHatStar : Fin p → ℝ)
    (Astar Bstar : Matrix (Fin p) (Fin p) ℝ) :
    correctedBfStat n Qstar gstar θstar θTildeStar θHatStar Astar Bstar =
      bfStatFun n Qstar gstar θstar θTildeStar θHatStar Astar Bstar := by rfl

end BFStatistic

/-! ### Extremum estimators and reparameterization equivariance -/

section ExtremumEstimators

/-- `θHat` is an unrestricted extremum estimator maximizing `Q` over `Θ`
(`BF_invariance.tex:198`). -/
@[nolint defsWithUnderscore]
def IsUnrestrictedExtremumEstimator {p : ℕ} (Q : (Fin p → ℝ) → ℝ) (Θ : Set (Fin p → ℝ))
    (θHat : Fin p → ℝ) : Prop :=
  θHat ∈ Θ ∧ ∀ θ ∈ Θ, Q θ ≤ Q θHat

/-- Definitional unfolding of `IsUnrestrictedExtremumEstimator`. -/
theorem isUnrestrictedExtremumEstimator_def {p : ℕ} (Q : (Fin p → ℝ) → ℝ) (Θ : Set (Fin p → ℝ))
    (θHat : Fin p → ℝ) :
    IsUnrestrictedExtremumEstimator Q Θ θHat ↔ θHat ∈ Θ ∧ ∀ θ ∈ Θ, Q θ ≤ Q θHat := Iff.rfl

/-- `θTilde` is a constrained extremum estimator maximizing `Q` over `Θ` subject to `g θ = 0`
(`BF_invariance.tex:199-203`). -/
@[nolint defsWithUnderscore]
def IsConstrainedExtremumEstimator {p q : ℕ} (Q : (Fin p → ℝ) → ℝ)
    (g : (Fin p → ℝ) → (Fin q → ℝ)) (Θ : Set (Fin p → ℝ)) (θTilde : Fin p → ℝ) : Prop :=
  θTilde ∈ Θ ∧ g θTilde = 0 ∧ ∀ θ ∈ Θ, g θ = 0 → Q θ ≤ Q θTilde

/-- Definitional unfolding of `IsConstrainedExtremumEstimator`. -/
theorem isConstrainedExtremumEstimator_def {p q : ℕ} (Q : (Fin p → ℝ) → ℝ)
    (g : (Fin p → ℝ) → (Fin q → ℝ)) (Θ : Set (Fin p → ℝ)) (θTilde : Fin p → ℝ) :
    IsConstrainedExtremumEstimator Q g Θ θTilde ↔
      θTilde ∈ Θ ∧ g θTilde = 0 ∧ ∀ θ ∈ Θ, g θ = 0 → Q θ ≤ Q θTilde := Iff.rfl

/-- Equivariance of unrestricted extremum estimators under a bijective reparameterization
`φ : Θ → Θstar` with inverse `φInv : Θstar → Θ` and `Qstar = Q ∘ φInv`. -/
theorem IsUnrestrictedExtremumEstimator.reparam {p : ℕ} {Q : (Fin p → ℝ) → ℝ}
    {Θ Θstar : Set (Fin p → ℝ)} {φ φInv : (Fin p → ℝ) → (Fin p → ℝ)} {θHat : Fin p → ℝ}
    (hEst : IsUnrestrictedExtremumEstimator Q Θ θHat)
    (hMap : ∀ θ ∈ Θ, φ θ ∈ Θstar) (hMapInv : ∀ θs ∈ Θstar, φInv θs ∈ Θ)
    (hLeftInv : ∀ θ ∈ Θ, φInv (φ θ) = θ) :
    IsUnrestrictedExtremumEstimator (Q ∘ φInv) Θstar (φ θHat) := by
  refine ⟨hMap θHat hEst.1, fun θs hθs ↦ ?_⟩
  simp only [Function.comp_apply, hLeftInv θHat hEst.1]
  exact hEst.2 (φInv θs) (hMapInv θs hθs)

/-- Equivariance of constrained extremum estimators under a bijective reparameterization
`φ : Θ → Θstar` with inverse `φInv : Θstar → Θ`, `Qstar = Q ∘ φInv`, and `gstar = g ∘ φInv`. -/
theorem IsConstrainedExtremumEstimator.reparam {p q : ℕ} {Q : (Fin p → ℝ) → ℝ}
    {g : (Fin p → ℝ) → (Fin q → ℝ)} {Θ Θstar : Set (Fin p → ℝ)}
    {φ φInv : (Fin p → ℝ) → (Fin p → ℝ)} {θTilde : Fin p → ℝ}
    (hEst : IsConstrainedExtremumEstimator Q g Θ θTilde)
    (hMap : ∀ θ ∈ Θ, φ θ ∈ Θstar) (hMapInv : ∀ θs ∈ Θstar, φInv θs ∈ Θ)
    (hLeftInv : ∀ θ ∈ Θ, φInv (φ θ) = θ) :
    IsConstrainedExtremumEstimator (Q ∘ φInv) (g ∘ φInv) Θstar (φ θTilde) := by
  refine ⟨hMap θTilde hEst.1, ?_, fun θs hθs hgs ↦ ?_⟩
  · simp only [Function.comp_apply, hLeftInv θTilde hEst.1, hEst.2.1]
  · simp only [Function.comp_apply, hLeftInv θTilde hEst.1]
    exact hEst.2.2 (φInv θs) (hMapInv θs hθs) hgs

end ExtremumEstimators

end Papers.arxiv_2602_05592
