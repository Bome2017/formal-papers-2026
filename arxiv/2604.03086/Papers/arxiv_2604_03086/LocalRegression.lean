module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santosh Mohan Rajkumar, Dibyasri Barman,
   Kumar Vikram Singh, Debdipta Goswami, "On Data-Driven Koopman Representations of Nonlinear
   Delay Differential Equations", arXiv:2604.03086 (v2), https://arxiv.org/abs/2604.03086v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2604_03086.InducedFlow

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Frobenius Norm, Local Affine Regression, and Flow Estimation Error

This module formalizes the Frobenius norm comparison (`main.tex:366, 1484`), local affine
least-squares regression of Section III-B (Eq. (16), `main.tex:974–984`),
and the first-order Taylor factorization and local flow estimation error bounds of Appendix V-B
(Eqs. (30)–(36), `main.tex:1430–1470`) of
`arXiv:2604.03086v2`:

1. **Matrix Frobenius norm and spectral comparison**: `frobeniusNorm`, column-sum identity,
   definiteness `frobeniusNorm_eq_zero_iff`, `l2_opNorm_le_frobeniusNorm`, and
   `norm_toLp_mulVec_le_l2_opNorm`.
2. **Local affine least-squares regression (Eq. (16))**: full-row-rank right-inverse identity
   `localDesignMatrix_mul_pinv`, `localRegressionMatrix`, `estimatedLocalFlow`,
   `estimatedLocalJacobian`, the Pythagorean identity `frobeniusNorm_localSuccessor_sub_mul_sq`,
   global optimality, and uniqueness under Assumption 3.
3. **Taylor factorization and local flow estimation error**: `trueLocalLinearizationMatrix`,
   `localTaylorRemainderVec`, `localTaylorRemainderMatrix`, `maxDesignPinvNorm`, the
   exact-induced specialization `norm_inducedFlow_sub_estimatedLocalFlow_le` ($e_{\ell,j} = 0$),
   and the general-training-history local regression error bounds
   `l2_opNorm_localRegressionError_generalTraining_le` and
   `norm_inducedFlow_sub_estimatedLocalFlow_generalTraining_le` matching Eqs. (30)–(36)
   (`main.tex:1430–1470`).

## Main declarations

* `Papers.arxiv_2604_03086.frobeniusNorm`, `Papers.arxiv_2604_03086.l2_opNorm_le_frobeniusNorm`,
  `Papers.arxiv_2604_03086.norm_toLp_mulVec_le_l2_opNorm`
* `Papers.arxiv_2604_03086.localDesignMatrix_mul_pinv`,
  `Papers.arxiv_2604_03086.localRegressionMatrix`,
  `Papers.arxiv_2604_03086.estimatedLocalFlow`,
  `Papers.arxiv_2604_03086.estimatedLocalJacobian`,
  `Papers.arxiv_2604_03086.frobeniusNorm_localSuccessor_sub_mul_sq`,
  `Papers.arxiv_2604_03086.existsUnique_isMin_frobeniusNorm_localRegression`
* `Papers.arxiv_2604_03086.trueLocalLinearizationMatrix`,
  `Papers.arxiv_2604_03086.localTaylorRemainderVec`,
  `Papers.arxiv_2604_03086.localTaylorRemainderMatrix`,
  `Papers.arxiv_2604_03086.maxDesignPinvNorm`,
  `Papers.arxiv_2604_03086.norm_inducedFlow_sub_estimatedLocalFlow_le`,
  `Papers.arxiv_2604_03086.l2_opNorm_localRegressionError_generalTraining_le`,
  `Papers.arxiv_2604_03086.norm_inducedFlow_sub_estimatedLocalFlow_generalTraining_le`

## Source correspondence

* Section I & Appendix (`main.tex:366, 1484`): `frobeniusNorm`, `l2_opNorm_le_frobeniusNorm`,
  `norm_toLp_mulVec_le_l2_opNorm`.
* Section III-B, Eq. (16) (`\label{eq:edmd_ls}`, `main.tex:974–984`):
  `localDesignMatrix_mul_pinv`, `localRegressionMatrix`, `estimatedLocalFlow`,
  `estimatedLocalJacobian`, `frobeniusNorm_localSuccessor_sub_mul_sq`,
  `frobeniusNorm_localRegressionMatrix_le`, `eq_localRegressionMatrix_of_isMin_frobeniusNorm`,
  `existsUnique_isMin_frobeniusNorm_localRegression`.
* Appendix V-B, Eqs. (30)–(36) (`\label{eq:e_lj}`, `main.tex:1430–1470`):
  `firstAugmentedBasisVec`, `trueLocalLinearizationMatrix`, `localTaylorRemainderVec`,
  `localTaylorRemainderMatrix`, `trueLocalLinearization_mul_design_add_remainder`,
  `localSuccessorMatrix_eq_trueLocalLinearization_mul_add_remainder`,
  `localRegressionMatrix_eq_trueLocalLinearization_add_remainder_mul_pinv`,
  `norm_inducedFlow_sub_estimatedLocalFlow_le_opNorm_mul`,
  `frobeniusNorm_localTaylorRemainderMatrix_le`, `l2_opNorm_localTaylorRemainderMatrix_le`,
  `maxDesignPinvNorm`, `norm_inducedFlow_sub_estimatedLocalFlow_le`,
  `l2_opNorm_localRegressionError_generalTraining_le`,
  `norm_inducedFlow_sub_estimatedLocalFlow_generalTraining_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_03086

open Set Function Filter ContinuousMap ContinuousLinearMap InnerProductSpace
open scoped Topology InnerProductSpace Matrix Matrix.Norms.L2Operator ComplexOrder

/-! ### 1. Matrix Frobenius Norm and Spectral-to-Frobenius Inequality -/

/-- The Frobenius norm $\|\mathbf{M}\|_F := (\sum_{i,j} M_{ij}^2)^{1/2}$ (`main.tex:366`). -/
noncomputable def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2)

/-- Definitional unfolding of `frobeniusNorm`. -/
theorem frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2) := by rfl

/-- The Frobenius norm is nonnegative. -/
theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusNorm A := by rw [frobeniusNorm_def]; exact Real.sqrt_nonneg _

/-- Squared Frobenius norm equals the double sum of squared entries. -/
theorem frobeniusNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [frobeniusNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The squared Frobenius norm equals the sum of squared Euclidean column norms. -/
theorem frobeniusNorm_sq_eq_sum_col_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    frobeniusNorm A ^ 2 =
      ∑ j : n, ‖(WithLp.toLp 2 fun i : m ↦ A i j : EuclideanSpace ℝ m)‖ ^ 2 := by
  rw [frobeniusNorm_sq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [EuclideanSpace.norm_sq_eq]

/-- Definiteness of the Frobenius norm: $\|\mathbf{M}\|_F = 0 \iff \mathbf{M} = 0$. -/
theorem frobeniusNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : m, ∑ j : n, (A i j) ^ 2 = 0 := by rw [← frobeniusNorm_sq, h]; norm_num
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (i : m) _ ↦ Finset.sum_nonneg fun (j : n) _ ↦ sq_nonneg (A i j))).mp hsq
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (j : n) _ ↦ sq_nonneg (A i j))).mp (hrow i (Finset.mem_univ i))
    exact sq_eq_zero_iff.mp (hj j (Finset.mem_univ j))
  · rintro rfl; rw [frobeniusNorm_def]; simp

/-- For every $x \in \mathbb{R}^n$, $\|\mathbf{M} x\|_2 \le \|\mathbf{M}\|_F\,\|x\|_2$. -/
theorem norm_mulVec_le_frobeniusNorm_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ m)‖ ≤ frobeniusNorm A * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg x))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, frobeniusNorm_sq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)

/-- Induced Euclidean $2$-norm bounded by Frobenius norm (`main.tex:1484`). -/
theorem l2_opNorm_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖A‖ ≤ frobeniusNorm A := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg A)
    (norm_mulVec_le_frobeniusNorm_mul A)

/-- Matrix-vector Euclidean norm bound in terms of the induced matrix $2$-norm. -/
theorem norm_toLp_mulVec_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ m)‖ ≤ ‖A‖ * ‖x‖ :=
  Matrix.l2_opNorm_mulVec A x

/-- Uniform column-norm bound implies $\|\mathbf{A}\|_F \le \sqrt{|n|}\,B$. -/
private theorem frobeniusNorm_le_sqrt_card_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hcol : ∀ j : n, ‖(WithLp.toLp 2 fun i : m ↦ A i j : EuclideanSpace ℝ m)‖ ≤ B) :
    frobeniusNorm A ≤ Real.sqrt (Fintype.card n) * B := by
  refine (sq_le_sq₀ (frobeniusNorm_nonneg A) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp ?_
  rw [frobeniusNorm_sq_eq_sum_col_norm_sq]
  calc ∑ j : n, ‖(WithLp.toLp 2 fun i : m ↦ A i j : EuclideanSpace ℝ m)‖ ^ 2
      ≤ ∑ _ : n, B ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcol j) 2
    _ = (Fintype.card n : ℝ) * B ^ 2 := by simp
    _ = (Real.sqrt (Fintype.card n) * B) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Frobenius-norm polarization:
$\|E + D\|_F^2 = \|E\|_F^2 + 2\,\mathrm{tr}(D E^\top) + \|D\|_F^2$. -/
private theorem frobeniusNorm_add_sq {m n : Type*} [Fintype m] [Fintype n] (E D : Matrix m n ℝ) :
    frobeniusNorm (E + D) ^ 2 =
      frobeniusNorm E ^ 2 + 2 * (D * Eᵀ).trace + frobeniusNorm D ^ 2 := by
  rw [frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNorm_sq, Matrix.trace]
  simp only [Matrix.add_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hrow : ∀ i : m, ∑ j : n, (E i j + D i j) ^ 2 =
      (∑ j : n, E i j ^ 2) + 2 * (∑ j : n, D i j * E i j) + (∑ j : n, D i j ^ 2) := fun i ↦ by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ### 2. Local Affine Least-Squares Regression (Eq. (16)) -/

/-- Under full row rank $\mathrm{rank}(\bar{\mathbf{Z}}_\ell) = nM + 1$ (Assumption 3,
`main.tex:600–604, 984`),
$\bar{\mathbf{Z}}_\ell \bar{\mathbf{Z}}_\ell^\dagger = I_{nM+1}$. -/
theorem localDesignMatrix_mul_pinv {M n d : ℕ} (zℓ : DiscretizedSpace M n)
    (zNbr : Fin d → DiscretizedSpace M n) (hrank : (localDesignMatrix zℓ zNbr).rank = M * n + 1) :
    localDesignMatrix zℓ zNbr * (localDesignMatrix zℓ zNbr).pinv = 1 := by
  let Zbar := localDesignMatrix zℓ zNbr
  have hcard : Zbar.rank = Fintype.card (Unit ⊕ (Fin M × Fin n)) := by
    simp [Zbar, hrank, add_comm]
  have hinj : Function.Injective Zbar.vecMul := Zbar.rank_eq_card_iff_vecMul_injective.mp hcard
  have hQ : IsUnit (Zbar * Zbarᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (Zbar.isUnit_self_mul_conjTranspose_iff_rank_eq_card.mpr hcard)
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc]
  exact (Zbar * Zbarᴴ).mul_nonsing_inv hQ

/-- Local least-squares regression solution
$\Phi_\ell := \mathbf{Z}_\ell^+ \bar{\mathbf{Z}}_\ell^\dagger$ to Eq. (16)
(`\label{eq:edmd_ls}`, `main.tex:974–984, 1454`). -/
noncomputable def localRegressionMatrix {M n d : ℕ} (zℓ : DiscretizedSpace M n)
    (zNbr zSucc : Fin d → DiscretizedSpace M n) :
    Matrix (Fin M × Fin n) (Unit ⊕ (Fin M × Fin n)) ℝ :=
  localSuccessorMatrix zSucc * (localDesignMatrix zℓ zNbr).pinv

/-- Definitional unfolding of `localRegressionMatrix`. -/
theorem localRegressionMatrix_def {M n d : ℕ} (zℓ : DiscretizedSpace M n)
    (zNbr zSucc : Fin d → DiscretizedSpace M n) :
    localRegressionMatrix zℓ zNbr zSucc =
      localSuccessorMatrix zSucc * (localDesignMatrix zℓ zNbr).pinv := by rfl

/-- Estimated local flow vector $\hat{F}_\ell := \Phi_\ell e_1 \in \mathbb{R}^{nM}$
(`main.tex:981–984, 1462–1464`). -/
noncomputable def estimatedLocalFlow {M n d : ℕ} (zℓ : DiscretizedSpace M n)
    (zNbr zSucc : Fin d → DiscretizedSpace M n) : DiscretizedSpace M n :=
  WithLp.toLp 2 fun idx : Fin M × Fin n ↦ localRegressionMatrix zℓ zNbr zSucc idx (Sum.inl ())

@[simp, grind =]
theorem estimatedLocalFlow_apply {M n d : ℕ} (zℓ : DiscretizedSpace M n)
    (zNbr zSucc : Fin d → DiscretizedSpace M n) (idx : Fin M × Fin n) :
    estimatedLocalFlow zℓ zNbr zSucc idx =
      localRegressionMatrix zℓ zNbr zSucc idx (Sum.inl ()) := by rfl

/-- Estimated local Jacobian matrix $\hat{B}_\ell \in \mathbb{R}^{nM \times nM}$ in
$\Phi_\ell = [\hat{F}_\ell \ \ \hat{B}_\ell]$ (`main.tex:981–982`). -/
noncomputable def estimatedLocalJacobian {M n d : ℕ} (zℓ : DiscretizedSpace M n)
    (zNbr zSucc : Fin d → DiscretizedSpace M n) : Matrix (Fin M × Fin n) (Fin M × Fin n) ℝ :=
  fun idx₁ idx₂ ↦ localRegressionMatrix zℓ zNbr zSucc idx₁ (Sum.inr idx₂)

@[simp, grind =]
theorem estimatedLocalJacobian_apply {M n d : ℕ} (zℓ : DiscretizedSpace M n)
    (zNbr zSucc : Fin d → DiscretizedSpace M n) (idx₁ idx₂ : Fin M × Fin n) :
    estimatedLocalJacobian zℓ zNbr zSucc idx₁ idx₂ =
      localRegressionMatrix zℓ zNbr zSucc idx₁ (Sum.inr idx₂) := by rfl

/-- **Pythagorean decomposition for Eq. (16) (`\label{eq:edmd_ls}`, `main.tex:974–980`)**:
$\|\mathbf{Z}_\ell^+ - \Phi \bar{\mathbf{Z}}_\ell\|_F^2 =
  \|\mathbf{Z}_\ell^+ - \Phi_\ell \bar{\mathbf{Z}}_\ell\|_F^2 +
  \|(\Phi_\ell - \Phi)\bar{\mathbf{Z}}_\ell\|_F^2$. -/
theorem frobeniusNorm_localSuccessor_sub_mul_sq {M n d : ℕ} (zℓ : DiscretizedSpace M n)
    (zNbr zSucc : Fin d → DiscretizedSpace M n)
    (Φ : Matrix (Fin M × Fin n) (Unit ⊕ (Fin M × Fin n)) ℝ) :
    frobeniusNorm (localSuccessorMatrix zSucc - Φ * localDesignMatrix zℓ zNbr) ^ 2 =
      frobeniusNorm (localSuccessorMatrix zSucc -
          localRegressionMatrix zℓ zNbr zSucc * localDesignMatrix zℓ zNbr) ^ 2 +
        frobeniusNorm
          ((localRegressionMatrix zℓ zNbr zSucc - Φ) * localDesignMatrix zℓ zNbr) ^ 2 := by
  let Zbar := localDesignMatrix zℓ zNbr
  let Zplus := localSuccessorMatrix zSucc
  let Φℓ := localRegressionMatrix zℓ zNbr zSucc
  let E := Zplus - Φℓ * Zbar
  let D := (Φℓ - Φ) * Zbar
  have hsplit : Zplus - Φ * Zbar = E + D := by
    dsimp only [E, D]; rw [Matrix.sub_mul, sub_add_sub_cancel]
  have hE : E = Zplus * (1 - Zbar.pinv * Zbar) := by
    dsimp only [E, Φℓ]
    rw [localRegressionMatrix_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have hP_symm : (Zbar.pinv * Zbar)ᵀ = Zbar.pinv * Zbar := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isHermitian_pinv_mul Zbar).eq
  have hZbar_orth : Zbar * (1 - Zbar.pinv * Zbar) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, sub_self]
  have hDE : D * Eᵀ = 0 := by
    rw [hE, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hP_symm]
    dsimp only [D]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (Φℓ - Φ), hZbar_orth, Matrix.mul_zero,
      Matrix.zero_mul]
  change frobeniusNorm (Zplus - Φ * Zbar) ^ 2 = frobeniusNorm E ^ 2 + frobeniusNorm D ^ 2
  rw [hsplit, frobeniusNorm_add_sq E D, hDE, Matrix.trace_zero, mul_zero, add_zero]

/-- **Global optimality in Eq. (16) (`\label{eq:edmd_ls}`, `main.tex:974–980`)**:
$\Phi_\ell = \mathbf{Z}_\ell^+ \bar{\mathbf{Z}}_\ell^\dagger$ globally minimizes
$\Phi \mapsto \|\mathbf{Z}_\ell^+ - \Phi \bar{\mathbf{Z}}_\ell\|_F$. -/
theorem frobeniusNorm_localRegressionMatrix_le {M n d : ℕ} (zℓ : DiscretizedSpace M n)
    (zNbr zSucc : Fin d → DiscretizedSpace M n)
    (Φ : Matrix (Fin M × Fin n) (Unit ⊕ (Fin M × Fin n)) ℝ) :
    frobeniusNorm (localSuccessorMatrix zSucc -
        localRegressionMatrix zℓ zNbr zSucc * localDesignMatrix zℓ zNbr) ≤
      frobeniusNorm (localSuccessorMatrix zSucc - Φ * localDesignMatrix zℓ zNbr) := by
  refine (sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  rw [frobeniusNorm_localSuccessor_sub_mul_sq zℓ zNbr zSucc Φ]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Uniqueness of the Eq. (16) minimizer under Assumption 3 (`main.tex:974–984`)**:
when $\mathrm{rank}(\bar{\mathbf{Z}}_\ell) = nM + 1$, every Frobenius-norm minimizer equals
$\Phi_\ell = \mathbf{Z}_\ell^+ \bar{\mathbf{Z}}_\ell^\dagger$. -/
theorem eq_localRegressionMatrix_of_isMin_frobeniusNorm {M n d : ℕ} (zℓ : DiscretizedSpace M n)
    (zNbr zSucc : Fin d → DiscretizedSpace M n)
    (hrank : (localDesignMatrix zℓ zNbr).rank = M * n + 1)
    {Φ : Matrix (Fin M × Fin n) (Unit ⊕ (Fin M × Fin n)) ℝ}
    (hmin : frobeniusNorm (localSuccessorMatrix zSucc - Φ * localDesignMatrix zℓ zNbr) ≤
      frobeniusNorm (localSuccessorMatrix zSucc -
        localRegressionMatrix zℓ zNbr zSucc * localDesignMatrix zℓ zNbr)) :
    Φ = localRegressionMatrix zℓ zNbr zSucc := by
  have hsq_le := (sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mpr hmin
  have hpyth := frobeniusNorm_localSuccessor_sub_mul_sq zℓ zNbr zSucc Φ
  have hdiff_mul_zero :
      (localRegressionMatrix zℓ zNbr zSucc - Φ) * localDesignMatrix zℓ zNbr = 0 :=
    (frobeniusNorm_eq_zero_iff _).mp
      (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have hsub_zero : localRegressionMatrix zℓ zNbr zSucc - Φ = 0 := by
    calc localRegressionMatrix zℓ zNbr zSucc - Φ
        = (localRegressionMatrix zℓ zNbr zSucc - Φ) *
            (localDesignMatrix zℓ zNbr * (localDesignMatrix zℓ zNbr).pinv) := by
          rw [localDesignMatrix_mul_pinv zℓ zNbr hrank, Matrix.mul_one]
      _ = ((localRegressionMatrix zℓ zNbr zSucc - Φ) * localDesignMatrix zℓ zNbr) *
            (localDesignMatrix zℓ zNbr).pinv := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hdiff_mul_zero, Matrix.zero_mul]
  exact (sub_eq_zero.mp hsub_zero).symm

/-- **Well-posedness of Eq. (16) (`\label{eq:edmd_ls}`, `main.tex:974–984`)**:
under Assumption 3, Eq. (16) admits a unique global minimizer over
$\mathbb{R}^{nM \times (nM+1)}$. -/
theorem existsUnique_isMin_frobeniusNorm_localRegression {M n d : ℕ} (zℓ : DiscretizedSpace M n)
    (zNbr zSucc : Fin d → DiscretizedSpace M n)
    (hrank : (localDesignMatrix zℓ zNbr).rank = M * n + 1) :
    ∃! Φ : Matrix (Fin M × Fin n) (Unit ⊕ (Fin M × Fin n)) ℝ,
      ∀ Ψ : Matrix (Fin M × Fin n) (Unit ⊕ (Fin M × Fin n)) ℝ,
        frobeniusNorm (localSuccessorMatrix zSucc - Φ * localDesignMatrix zℓ zNbr) ≤
          frobeniusNorm (localSuccessorMatrix zSucc - Ψ * localDesignMatrix zℓ zNbr) :=
  ⟨localRegressionMatrix zℓ zNbr zSucc,
    frobeniusNorm_localRegressionMatrix_le zℓ zNbr zSucc,
    fun _ hΦ ↦ eq_localRegressionMatrix_of_isMin_frobeniusNorm zℓ zNbr zSucc hrank (hΦ _)⟩

/-! ### 3. First-Order Taylor Factorization and Local Flow Estimation Error -/

/-- The first standard basis vector
$e_1 = [1 \ \ \mathbf{0}_{1 \times nM}]^\top \in \mathbb{R}^{nM+1}$ (`main.tex:1464`). -/
def firstAugmentedBasisVec (M n : ℕ) : EuclideanSpace ℝ (Unit ⊕ (Fin M × Fin n)) :=
  WithLp.toLp 2 fun row ↦ match row with | Sum.inl () => 1 | Sum.inr _ => 0

/-- Definitional unfolding of `firstAugmentedBasisVec`. -/
theorem firstAugmentedBasisVec_def (M n : ℕ) :
    firstAugmentedBasisVec M n =
      WithLp.toLp 2 fun row ↦ match row with | Sum.inl () => 1 | Sum.inr _ => 0 := by rfl

/-- The first standard basis vector $e_1 \in \mathbb{R}^{nM+1}$ has Euclidean norm $1$. -/
@[simp, grind =]
theorem norm_firstAugmentedBasisVec (M n : ℕ) : ‖firstAugmentedBasisVec M n‖ = 1 := by
  have hsq : ‖firstAugmentedBasisVec M n‖ ^ 2 = 1 := by
    simp [firstAugmentedBasisVec_def, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  nlinarith [norm_nonneg (firstAugmentedBasisVec M n)]

/-- Multiplying any matrix $\mathbf{M} \in \mathbb{R}^{nM \times (nM+1)}$ by $e_1$ extracts
its `Sum.inl ()` column. -/
theorem mulVec_firstAugmentedBasisVec {M n : ℕ}
    (A : Matrix (Fin M × Fin n) (Unit ⊕ (Fin M × Fin n)) ℝ) :
    (WithLp.toLp 2 (A *ᵥ (firstAugmentedBasisVec M n).ofLp) : DiscretizedSpace M n) =
      WithLp.toLp 2 fun idx ↦ A idx (Sum.inl ()) := by
  ext idx; simp [Matrix.mulVec, dotProduct, firstAugmentedBasisVec_def, Fintype.sum_sum_type]

/-- True local linearization matrix
$\Phi_\ell^\star := [\tilde{F}(z_\ell) \ \ J_{\tilde{F}}(z_\ell)]$ (`main.tex:1454`). -/
noncomputable def trueLocalLinearizationMatrix (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (zℓ : DiscretizedSpace M n) :
    Matrix (Fin M × Fin n) (Unit ⊕ (Fin M × Fin n)) ℝ :=
  fun idx col ↦ match col with
    | Sum.inl () => inducedFlow τd M n hτ hM F zℓ idx
    | Sum.inr idx' => fderiv ℝ (inducedFlow τd M n hτ hM F) zℓ (EuclideanSpace.single idx' 1) idx

@[simp, grind =]
theorem trueLocalLinearizationMatrix_inl (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (zℓ : DiscretizedSpace M n) (idx : Fin M × Fin n) :
    trueLocalLinearizationMatrix τd M n hτ hM F zℓ idx (Sum.inl ()) =
      inducedFlow τd M n hτ hM F zℓ idx := by rfl

@[simp, grind =]
theorem trueLocalLinearizationMatrix_inr (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (zℓ : DiscretizedSpace M n)
    (idx idx' : Fin M × Fin n) :
    trueLocalLinearizationMatrix τd M n hτ hM F zℓ idx (Sum.inr idx') =
      fderiv ℝ (inducedFlow τd M n hτ hM F) zℓ (EuclideanSpace.single idx' 1) idx := by rfl

/-- Applying the Jacobian columns of $\Phi_\ell^\star$ to $\delta$ recovers
$D\tilde{F}(z_\ell)(\delta)$. -/
theorem sum_trueLocalLinearizationMatrix_inr_mul (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (zℓ δ : DiscretizedSpace M n)
    (idx : Fin M × Fin n) :
    (∑ idx' : Fin M × Fin n,
        trueLocalLinearizationMatrix τd M n hτ hM F zℓ idx (Sum.inr idx') * δ idx') =
      fderiv ℝ (inducedFlow τd M n hτ hM F) zℓ δ idx := by
  let L := fderiv ℝ (inducedFlow τd M n hτ hM F) zℓ
  have hL : L δ = ∑ idx' : Fin M × Fin n, δ idx' • L (EuclideanSpace.single idx' (1 : ℝ)) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin M × Fin n) ℝ).sum_repr δ]
    simp
  simp only [trueLocalLinearizationMatrix_inr]
  change (∑ idx' : Fin M × Fin n, (L (EuclideanSpace.single idx' (1 : ℝ))) idx * δ idx') = (L δ) idx
  rw [hL, show (∑ idx' : Fin M × Fin n, δ idx' • L (EuclideanSpace.single idx' (1 : ℝ))) idx =
      ∑ idx' : Fin M × Fin n, (δ idx' • L (EuclideanSpace.single idx' (1 : ℝ))) idx by
    simp [Finset.sum_apply]]
  exact Finset.sum_congr rfl fun idx' _ ↦ by simp [mul_comm]

/-- First-order Taylor remainder vector
$r_{\ell,j} := \tilde{F}(z_{\ell,j}) - \tilde{F}(z_\ell) -
  D\tilde{F}(z_\ell)(z_{\ell,j} - z_\ell)$
(Eqs. (31)–(32), `main.tex:1435–1452`). -/
noncomputable def localTaylorRemainderVec (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (zℓ zNbr_j : DiscretizedSpace M n) :
    DiscretizedSpace M n :=
  inducedFlow τd M n hτ hM F zNbr_j - inducedFlow τd M n hτ hM F zℓ -
    fderiv ℝ (inducedFlow τd M n hτ hM F) zℓ (zNbr_j - zℓ)

/-- Definitional unfolding of `localTaylorRemainderVec`. -/
theorem localTaylorRemainderVec_def (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (zℓ zNbr_j : DiscretizedSpace M n) :
    localTaylorRemainderVec τd M n hτ hM F zℓ zNbr_j =
      inducedFlow τd M n hτ hM F zNbr_j - inducedFlow τd M n hτ hM F zℓ -
        fderiv ℝ (inducedFlow τd M n hτ hM F) zℓ (zNbr_j - zℓ) := by rfl

/-- Local Taylor remainder matrix
$\mathbf{R}_\ell := [r_{\ell,1} \ \cdots \ r_{\ell,d}] \in \mathbb{R}^{nM \times d}$
(`main.tex:1454`). -/
noncomputable def localTaylorRemainderMatrix (τd : ℝ) (M n : ℕ) {d : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (zℓ : DiscretizedSpace M n)
    (zNbr : Fin d → DiscretizedSpace M n) : Matrix (Fin M × Fin n) (Fin d) ℝ :=
  fun idx j ↦ localTaylorRemainderVec τd M n hτ hM F zℓ (zNbr j) idx

@[simp, grind =]
theorem localTaylorRemainderMatrix_apply (τd : ℝ) (M n : ℕ) {d : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (zℓ : DiscretizedSpace M n)
    (zNbr : Fin d → DiscretizedSpace M n) (idx : Fin M × Fin n) (j : Fin d) :
    localTaylorRemainderMatrix τd M n hτ hM F zℓ zNbr idx j =
      localTaylorRemainderVec τd M n hτ hM F zℓ (zNbr j) idx := by rfl

/-- Exact matrix Taylor decomposition
$\tilde{F}(\mathbf{Z}_\ell) = \Phi_\ell^\star \bar{\mathbf{Z}}_\ell + \mathbf{R}_\ell$
(`main.tex:1435–1456`). -/
theorem trueLocalLinearization_mul_design_add_remainder (τd : ℝ) (M n : ℕ) {d : ℕ} (hτ : 0 < τd)
    (hM : 2 ≤ M) (F : HistorySpace τd n → HistorySpace τd n) (zℓ : DiscretizedSpace M n)
    (zNbr : Fin d → DiscretizedSpace M n) :
    trueLocalLinearizationMatrix τd M n hτ hM F zℓ * localDesignMatrix zℓ zNbr +
        localTaylorRemainderMatrix τd M n hτ hM F zℓ zNbr =
      localSuccessorMatrix (fun j ↦ inducedFlow τd M n hτ hM F (zNbr j)) := by
  ext idx j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton, localDesignMatrix_inl, mul_one,
    trueLocalLinearizationMatrix_inl, localDesignMatrix_inr]
  have hlin := sum_trueLocalLinearizationMatrix_inr_mul τd M n hτ hM F zℓ (zNbr j - zℓ) idx
  change (inducedFlow τd M n hτ hM F zℓ idx +
      ∑ x : Fin M × Fin n,
        trueLocalLinearizationMatrix τd M n hτ hM F zℓ idx (Sum.inr x) * (zNbr j - zℓ) x) +
      localTaylorRemainderMatrix τd M n hτ hM F zℓ zNbr idx j =
    localSuccessorMatrix (fun j ↦ inducedFlow τd M n hτ hM F (zNbr j)) idx j
  rw [hlin]
  simp [localTaylorRemainderMatrix_apply, localTaylorRemainderVec_def, localSuccessorMatrix_apply]

/-- **Exact-induced specialization of Eq. (33) (`main.tex:1454–1456`)**: when
$z_{\ell,j}^+ = \tilde{F}(z_{\ell,j})$ for all $j$ (so $\mathbf{E}_\ell = 0$ in
`\label{eq:e_lj}`),
$\mathbf{Z}_\ell^+ = \Phi_\ell^\star \bar{\mathbf{Z}}_\ell + \mathbf{R}_\ell$. -/
theorem localSuccessorMatrix_eq_trueLocalLinearization_mul_add_remainder (τd : ℝ) (M n : ℕ)
    {d : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M) (F : HistorySpace τd n → HistorySpace τd n)
    (zℓ : DiscretizedSpace M n) (zNbr zSucc : Fin d → DiscretizedSpace M n)
    (hSucc : ∀ j : Fin d, zSucc j = inducedFlow τd M n hτ hM F (zNbr j)) :
    localSuccessorMatrix zSucc =
      trueLocalLinearizationMatrix τd M n hτ hM F zℓ * localDesignMatrix zℓ zNbr +
        localTaylorRemainderMatrix τd M n hτ hM F zℓ zNbr := by
  have hcongr : localSuccessorMatrix zSucc =
      localSuccessorMatrix (fun j ↦ inducedFlow τd M n hτ hM F (zNbr j)) := by
    ext idx j; simp [localSuccessorMatrix_apply, hSucc j]
  rw [hcongr, trueLocalLinearization_mul_design_add_remainder]

/-- **Exact-induced specialization of Eq. (34) (`main.tex:1458–1460`)**: under full row rank
and $z_{\ell,j}^+ = \tilde{F}(z_{\ell,j})$ ($\mathbf{E}_\ell = 0$),
$\Phi_\ell = \Phi_\ell^\star + \mathbf{R}_\ell \bar{\mathbf{Z}}_\ell^\dagger$. -/
theorem localRegressionMatrix_eq_trueLocalLinearization_add_remainder_mul_pinv (τd : ℝ) (M n : ℕ)
    {d : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M) (F : HistorySpace τd n → HistorySpace τd n)
    (zℓ : DiscretizedSpace M n) (zNbr zSucc : Fin d → DiscretizedSpace M n)
    (hrank : (localDesignMatrix zℓ zNbr).rank = M * n + 1)
    (hSucc : ∀ j : Fin d, zSucc j = inducedFlow τd M n hτ hM F (zNbr j)) :
    localRegressionMatrix zℓ zNbr zSucc =
      trueLocalLinearizationMatrix τd M n hτ hM F zℓ +
        localTaylorRemainderMatrix τd M n hτ hM F zℓ zNbr * (localDesignMatrix zℓ zNbr).pinv := by
  rw [localRegressionMatrix_def,
    localSuccessorMatrix_eq_trueLocalLinearization_mul_add_remainder τd M n hτ hM F zℓ zNbr zSucc
      hSucc,
    Matrix.add_mul, Matrix.mul_assoc, localDesignMatrix_mul_pinv zℓ zNbr hrank, Matrix.mul_one]

/-- Residual-to-flow error bound under full row rank (cf. Eq. (35), `main.tex:1462–1464`). -/
private theorem norm_inducedFlow_sub_estimatedLocalFlow_le_residual_opNorm_mul (τd : ℝ) (M n : ℕ)
    {d : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M) (F : HistorySpace τd n → HistorySpace τd n)
    (zℓ : DiscretizedSpace M n) (zNbr zSucc : Fin d → DiscretizedSpace M n)
    (hrank : (localDesignMatrix zℓ zNbr).rank = M * n + 1) :
    ‖inducedFlow τd M n hτ hM F zℓ - estimatedLocalFlow zℓ zNbr zSucc‖ ≤
      ‖localSuccessorMatrix zSucc -
          trueLocalLinearizationMatrix τd M n hτ hM F zℓ * localDesignMatrix zℓ zNbr‖ *
        ‖(localDesignMatrix zℓ zNbr).pinv‖ := by
  rw [norm_sub_rev]
  let E := localSuccessorMatrix zSucc -
    trueLocalLinearizationMatrix τd M n hτ hM F zℓ * localDesignMatrix zℓ zNbr
  have hcol : estimatedLocalFlow zℓ zNbr zSucc - inducedFlow τd M n hτ hM F zℓ =
      WithLp.toLp 2 (((localRegressionMatrix zℓ zNbr zSucc -
          trueLocalLinearizationMatrix τd M n hτ hM F zℓ) *ᵥ
        (firstAugmentedBasisVec M n).ofLp)) := by
    rw [mulVec_firstAugmentedBasisVec]
    ext idx; simp [estimatedLocalFlow_apply, trueLocalLinearizationMatrix_inl]
  have hdiff : localRegressionMatrix zℓ zNbr zSucc -
      trueLocalLinearizationMatrix τd M n hτ hM F zℓ =
      E * (localDesignMatrix zℓ zNbr).pinv := by
    dsimp only [E]
    rw [localRegressionMatrix_def, Matrix.sub_mul, Matrix.mul_assoc,
      localDesignMatrix_mul_pinv zℓ zNbr hrank, Matrix.mul_one]
  rw [hcol, hdiff]
  calc ‖(WithLp.toLp 2 (((E * (localDesignMatrix zℓ zNbr).pinv) *ᵥ
          (firstAugmentedBasisVec M n).ofLp)) : DiscretizedSpace M n)‖
      ≤ ‖E * (localDesignMatrix zℓ zNbr).pinv‖ * ‖firstAugmentedBasisVec M n‖ :=
        norm_toLp_mulVec_le_l2_opNorm _ _
    _ = ‖E * (localDesignMatrix zℓ zNbr).pinv‖ := by rw [norm_firstAugmentedBasisVec, mul_one]
    _ ≤ ‖E‖ * ‖(localDesignMatrix zℓ zNbr).pinv‖ := Matrix.l2_opNorm_mul _ _

/-- **Exact-induced specialization of Eq. (35) (`main.tex:1462–1464`)**: under full row rank
and $z_{\ell,j}^+ = \tilde{F}(z_{\ell,j})$ ($\mathbf{E}_\ell = 0$),
$\|\tilde{F}(z_\ell) - \hat{F}_\ell\| \le
  \|\mathbf{R}_\ell\|\,\|\bar{\mathbf{Z}}_\ell^\dagger\|$. -/
theorem norm_inducedFlow_sub_estimatedLocalFlow_le_opNorm_mul (τd : ℝ) (M n : ℕ) {d : ℕ}
    (hτ : 0 < τd) (hM : 2 ≤ M) (F : HistorySpace τd n → HistorySpace τd n)
    (zℓ : DiscretizedSpace M n) (zNbr zSucc : Fin d → DiscretizedSpace M n)
    (hrank : (localDesignMatrix zℓ zNbr).rank = M * n + 1)
    (hSucc : ∀ j : Fin d, zSucc j = inducedFlow τd M n hτ hM F (zNbr j)) :
    ‖inducedFlow τd M n hτ hM F zℓ - estimatedLocalFlow zℓ zNbr zSucc‖ ≤
      ‖localTaylorRemainderMatrix τd M n hτ hM F zℓ zNbr‖ *
        ‖(localDesignMatrix zℓ zNbr).pinv‖ := by
  have hres : localSuccessorMatrix zSucc -
      trueLocalLinearizationMatrix τd M n hτ hM F zℓ * localDesignMatrix zℓ zNbr =
      localTaylorRemainderMatrix τd M n hτ hM F zℓ zNbr := by
    rw [localSuccessorMatrix_eq_trueLocalLinearization_mul_add_remainder τd M n hτ hM F zℓ zNbr
      zSucc hSucc, add_sub_cancel_left]
  simpa only [hres] using
    norm_inducedFlow_sub_estimatedLocalFlow_le_residual_opNorm_mul τd M n hτ hM F zℓ zNbr zSucc
      hrank

/-- **Taylor remainder Frobenius bound from Eq. (32) (`\label{eq:r_lj}`,
`main.tex:1448–1452, 1465–1470`)**: under Assumption 2, if
$z_\ell, z_{\ell,j} \in \mathcal{Z}$ and $\|z_{\ell,j} - z_\ell\| \le \rho$, then
$\|\mathbf{R}_\ell\|_F \le \sqrt{d}\,\frac{D_F}{2}\,\rho^2$. -/
theorem frobeniusNorm_localTaylorRemainderMatrix_le {τd : ℝ} {M n d : ℕ} (hτ : 0 < τd)
    (hM : 2 ≤ M) {γ Lθ LF DbarF ρ : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {zℓ : DiscretizedSpace M n} (hzℓ : zℓ ∈ discretizedDomain τd M n γ Lθ)
    {zNbr : Fin d → DiscretizedSpace M n}
    (hzNbr : ∀ j : Fin d, zNbr j ∈ discretizedDomain τd M n γ Lθ)
    (hdist : ∀ j : Fin d, ‖zNbr j - zℓ‖ ≤ ρ) :
    frobeniusNorm (localTaylorRemainderMatrix τd M n hτ hM F zℓ zNbr) ≤
      Real.sqrt d * (inducedFlowHessianBound M DbarF / 2) * ρ ^ 2 := by
  have hDF0 : 0 ≤ inducedFlowHessianBound M DbarF := by
    rw [inducedFlowHessianBound_def]; exact mul_nonneg (Real.sqrt_nonneg M) hF.DbarF_pos.le
  have hbound : frobeniusNorm (localTaylorRemainderMatrix τd M n hτ hM F zℓ zNbr) ≤
      Real.sqrt (Fintype.card (Fin d)) * ((inducedFlowHessianBound M DbarF / 2) * ρ ^ 2) := by
    refine frobeniusNorm_le_sqrt_card_mul _ (by positivity) fun j ↦ ?_
    have hcol_eq : (WithLp.toLp 2 fun idx : Fin M × Fin n ↦
        localTaylorRemainderMatrix τd M n hτ hM F zℓ zNbr idx j : DiscretizedSpace M n) =
        localTaylorRemainderVec τd M n hτ hM F zℓ (zNbr j) := by
      ext idx; simp [localTaylorRemainderMatrix_apply]
    rw [hcol_eq, localTaylorRemainderVec_def]
    calc ‖inducedFlow τd M n hτ hM F (zNbr j) - inducedFlow τd M n hτ hM F zℓ -
            fderiv ℝ (inducedFlow τd M n hτ hM F) zℓ (zNbr j - zℓ)‖
        ≤ (1 / 2 : ℝ) * inducedFlowHessianBound M DbarF * ‖zNbr j - zℓ‖ ^ 2 :=
          norm_inducedFlow_taylorRemainder_le hτ hM hF hzℓ (hzNbr j)
      _ ≤ (1 / 2 : ℝ) * inducedFlowHessianBound M DbarF * ρ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdist j) 2) (by positivity)
      _ = (inducedFlowHessianBound M DbarF / 2) * ρ ^ 2 := by ring
  simpa only [Fintype.card_fin, mul_assoc] using hbound

/-- Spectral norm bound $\|\mathbf{R}_\ell\| \le \sqrt{d}\,\frac{D_F}{2}\,\rho^2$
from Eq. (32) (`\label{eq:r_lj}`, `main.tex:1448–1452, 1465–1470, 1484`). -/
theorem l2_opNorm_localTaylorRemainderMatrix_le {τd : ℝ} {M n d : ℕ} (hτ : 0 < τd)
    (hM : 2 ≤ M) {γ Lθ LF DbarF ρ : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {zℓ : DiscretizedSpace M n} (hzℓ : zℓ ∈ discretizedDomain τd M n γ Lθ)
    {zNbr : Fin d → DiscretizedSpace M n}
    (hzNbr : ∀ j : Fin d, zNbr j ∈ discretizedDomain τd M n γ Lθ)
    (hdist : ∀ j : Fin d, ‖zNbr j - zℓ‖ ≤ ρ) :
    ‖localTaylorRemainderMatrix τd M n hτ hM F zℓ zNbr‖ ≤
      Real.sqrt d * (inducedFlowHessianBound M DbarF / 2) * ρ ^ 2 :=
  (l2_opNorm_le_frobeniusNorm _).trans
    (frobeniusNorm_localTaylorRemainderMatrix_le hτ hM hF hzℓ hzNbr hdist)

/-- Maximum design pseudoinverse norm
$\bar{Z} := \max_{\ell \in [1:p]} \|\bar{\mathbf{Z}}_\ell^\dagger\|$
(`main.tex:1026, 1469`). -/
noncomputable def maxDesignPinvNorm {M n p d : ℕ}
    (zCenter : Fin p → DiscretizedSpace M n)
    (zNbr : Fin p → Fin d → DiscretizedSpace M n) : ℝ :=
  sSup (Set.range fun ℓ : Fin p ↦ ‖(localDesignMatrix (zCenter ℓ) (zNbr ℓ)).pinv‖)

/-- Definitional unfolding of `maxDesignPinvNorm`. -/
theorem maxDesignPinvNorm_def {M n p d : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (zNbr : Fin p → Fin d → DiscretizedSpace M n) :
    maxDesignPinvNorm zCenter zNbr =
      sSup (Set.range fun ℓ : Fin p ↦ ‖(localDesignMatrix (zCenter ℓ) (zNbr ℓ)).pinv‖) := by rfl

/-- The maximum design pseudoinverse norm $\bar{Z}$ is nonnegative. -/
theorem maxDesignPinvNorm_nonneg {M n p d : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (zNbr : Fin p → Fin d → DiscretizedSpace M n) :
    0 ≤ maxDesignPinvNorm zCenter zNbr := by
  rw [maxDesignPinvNorm_def]; exact Real.sSup_nonneg fun _ ⟨_, h⟩ ↦ h ▸ norm_nonneg _

/-- Every center's design pseudoinverse norm is bounded by $\bar{Z}$. -/
theorem norm_designPinv_le_maxDesignPinvNorm {M n p d : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (zNbr : Fin p → Fin d → DiscretizedSpace M n) (ℓ : Fin p) :
    ‖(localDesignMatrix (zCenter ℓ) (zNbr ℓ)).pinv‖ ≤ maxDesignPinvNorm zCenter zNbr := by
  rw [maxDesignPinvNorm_def]; exact le_csSup (Set.toFinite _).bddAbove ⟨ℓ, rfl⟩

/-- **Exact-induced specialization of Eq. (36) (`main.tex:1468–1470`)**: under Assumptions 2
and 3, if $z_{\ell,j}^+ = \tilde{F}(z_{\ell,j})$ for all $j$ ($\mathbf{E}_\ell = 0$), then with
$\bar{Z} = \max_{\ell \in [1:p]} \|\bar{\mathbf{Z}}_\ell^\dagger\|$,
$\|\tilde{F}(z_\ell) - \hat{F}_\ell\| \le \sqrt{d}\,\bar{Z}\,\frac{D_F}{2}\,\rho^2$. -/
theorem norm_inducedFlow_sub_estimatedLocalFlow_le {τd : ℝ} {M n p d : ℕ} (hτ : 0 < τd)
    (hM : 2 ≤ M) {γ Lθ LF DbarF ρ : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F) {zCenter : Fin p → DiscretizedSpace M n}
    {zNbr zSucc : Fin p → Fin d → DiscretizedSpace M n}
    (hDesign : HasValidLocalDesign τd M n p d γ Lθ ρ zCenter zNbr)
    (hSucc : ∀ ℓ : Fin p, ∀ j : Fin d, zSucc ℓ j = inducedFlow τd M n hτ hM F (zNbr ℓ j))
    (ℓ : Fin p) :
    ‖inducedFlow τd M n hτ hM F (zCenter ℓ) -
        estimatedLocalFlow (zCenter ℓ) (zNbr ℓ) (zSucc ℓ)‖ ≤
      Real.sqrt d * maxDesignPinvNorm zCenter zNbr *
        (inducedFlowHessianBound M DbarF / 2) * ρ ^ 2 := by
  have hDF0 : 0 ≤ inducedFlowHessianBound M DbarF := by
    rw [inducedFlowHessianBound_def]; exact mul_nonneg (Real.sqrt_nonneg M) hF.DbarF_pos.le
  calc ‖inducedFlow τd M n hτ hM F (zCenter ℓ) -
          estimatedLocalFlow (zCenter ℓ) (zNbr ℓ) (zSucc ℓ)‖
      ≤ ‖localTaylorRemainderMatrix τd M n hτ hM F (zCenter ℓ) (zNbr ℓ)‖ *
          ‖(localDesignMatrix (zCenter ℓ) (zNbr ℓ)).pinv‖ :=
        norm_inducedFlow_sub_estimatedLocalFlow_le_opNorm_mul τd M n hτ hM F (zCenter ℓ)
          (zNbr ℓ) (zSucc ℓ) (hDesign.full_row_rank ℓ) (hSucc ℓ)
    _ ≤ (Real.sqrt d * (inducedFlowHessianBound M DbarF / 2) * ρ ^ 2) *
          maxDesignPinvNorm zCenter zNbr :=
        mul_le_mul
          (l2_opNorm_localTaylorRemainderMatrix_le hτ hM hF
            (hDesign.centers_mem ℓ) (hDesign.neighbors_mem ℓ) (hDesign.neighbors_dist_le ℓ))
          (norm_designPinv_le_maxDesignPinvNorm zCenter zNbr ℓ) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg d) (div_nonneg hDF0 zero_le_two))
            (sq_nonneg ρ))
    _ = Real.sqrt d * maxDesignPinvNorm zCenter zNbr *
          (inducedFlowHessianBound M DbarF / 2) * ρ ^ 2 := by ring

/-- **Combined Taylor and discretization error bound (Appendix V-B, Eqs. (30)–(33),
`main.tex:1430–1456, 1465–1470`)**: when local training
pairs $(z_{\ell,j}, z_{\ell,j}^+)$ are sampled from arbitrary histories $\phi_{\ell,j} \in W$,
the regression residual $\mathbf{Z}_\ell^+ - \Phi_\ell^\star \bar{\mathbf{Z}}_\ell =
\mathbf{R}_\ell + \mathbf{E}_\ell$ satisfies
$\|\mathbf{R}_\ell + \mathbf{E}_\ell\| \le
  \sqrt{d}\,(\frac{D_F}{2}\,\rho^2 + \sqrt{M}\,L_F\,L_\theta\,\delta(M))$. -/
theorem l2_opNorm_localRegressionError_generalTraining_le {τd : ℝ} {M n d : ℕ} (hτ : 0 < τd)
    (hM : 2 ≤ M) {γ Lθ LF DbarF ρ : ℝ} (hLθ : 0 ≤ Lθ) {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {zℓ : DiscretizedSpace M n} (hzℓ : zℓ ∈ discretizedDomain τd M n γ Lθ)
    {φNbr : Fin d → HistorySpace τd n}
    (hφNbr : ∀ j : Fin d, φNbr j ∈ operationalDomain τd n γ Lθ)
    (hdist : ∀ j : Fin d, ‖samplingCLM τd M n hτ hM (φNbr j) - zℓ‖ ≤ ρ) :
    let zNbr : Fin d → DiscretizedSpace M n := fun j ↦ samplingCLM τd M n hτ hM (φNbr j)
    let zSucc : Fin d → DiscretizedSpace M n :=
      fun j ↦ exactDiscretizedStep τd M n hτ hM F (φNbr j)
    ‖localSuccessorMatrix zSucc -
        trueLocalLinearizationMatrix τd M n hτ hM F zℓ * localDesignMatrix zℓ zNbr‖ ≤
      Real.sqrt d *
        ((inducedFlowHessianBound M DbarF / 2) * ρ ^ 2 +
          Real.sqrt M * LF * Lθ * gridSpacing τd M) := by
  intro zNbr zSucc
  let E := localSuccessorMatrix zSucc -
    trueLocalLinearizationMatrix τd M n hτ hM F zℓ * localDesignMatrix zℓ zNbr
  refine (l2_opNorm_le_frobeniusNorm E).trans ?_
  have hDF0 : 0 ≤ inducedFlowHessianBound M DbarF := by
    rw [inducedFlowHessianBound_def]; exact mul_nonneg (Real.sqrt_nonneg M) hF.DbarF_pos.le
  have hδ0 : 0 ≤ gridSpacing τd M := (gridSpacing_pos hτ hM).le
  have hLF0 : 0 ≤ LF := hF.LF_pos.le
  have hbound : frobeniusNorm E ≤ Real.sqrt (Fintype.card (Fin d)) *
      ((inducedFlowHessianBound M DbarF / 2) * ρ ^ 2 +
        Real.sqrt M * LF * Lθ * gridSpacing τd M) := by
    refine frobeniusNorm_le_sqrt_card_mul E (by positivity) fun j ↦ ?_
    have hsplit : (WithLp.toLp 2 fun idx : Fin M × Fin n ↦ E idx j : DiscretizedSpace M n) =
        (exactDiscretizedStep τd M n hτ hM F (φNbr j) - inducedFlow τd M n hτ hM F (zNbr j)) +
          localTaylorRemainderVec τd M n hτ hM F zℓ (zNbr j) := by
      ext idx
      have hid := congrArg (fun A ↦ A idx j)
        (trueLocalLinearization_mul_design_add_remainder τd M n hτ hM F zℓ zNbr)
      simp only [Matrix.add_apply, localTaylorRemainderMatrix_apply,
        localSuccessorMatrix_apply] at hid
      simp only [E, Matrix.sub_apply, localSuccessorMatrix_apply, zSucc, PiLp.add_apply,
        PiLp.sub_apply]
      linarith
    rw [hsplit]
    have hdisc := norm_exactDiscretizedStep_sub_inducedFlow_le hτ hM hLθ hLF0
      hF.lipschitzOn (hφNbr j)
    have htay : ‖localTaylorRemainderVec τd M n hτ hM F zℓ (zNbr j)‖ ≤
        (1 / 2 : ℝ) * inducedFlowHessianBound M DbarF * ρ ^ 2 := by
      rw [localTaylorRemainderVec_def]
      exact (norm_inducedFlow_taylorRemainder_le hτ hM hF hzℓ
        (samplingCLM_mem_discretizedDomain hτ hM (hφNbr j))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdist j) 2) (by positivity))
    calc ‖(exactDiscretizedStep τd M n hτ hM F (φNbr j) - inducedFlow τd M n hτ hM F (zNbr j)) +
            localTaylorRemainderVec τd M n hτ hM F zℓ (zNbr j)‖
        ≤ ‖exactDiscretizedStep τd M n hτ hM F (φNbr j) - inducedFlow τd M n hτ hM F (zNbr j)‖ +
            ‖localTaylorRemainderVec τd M n hτ hM F zℓ (zNbr j)‖ := norm_add_le _ _
      _ ≤ Real.sqrt M * LF * Lθ * gridSpacing τd M +
            (1 / 2 : ℝ) * inducedFlowHessianBound M DbarF * ρ ^ 2 := add_le_add hdisc htay
      _ = (inducedFlowHessianBound M DbarF / 2) * ρ ^ 2 +
            Real.sqrt M * LF * Lθ * gridSpacing τd M := by ring
  simpa only [Fintype.card_fin] using hbound

/-- **Eq. (36) (`main.tex:1430–1470`)**: for local
training pairs sampled from arbitrary histories $\phi_{\ell,j} \in W$, with
$\bar{Z} = \max_{\ell \in [1:p]} \|\bar{\mathbf{Z}}_\ell^\dagger\|$,
$\|\tilde{F}(z_\ell) - \hat{F}_\ell\| \le
  \sqrt{d}\,\bar{Z}\,(\frac{D_F}{2}\,\rho^2 + \sqrt{M}\,L_F\,L_\theta\,\delta(M))$. -/
theorem norm_inducedFlow_sub_estimatedLocalFlow_generalTraining_le {τd : ℝ} {M n p d : ℕ}
    (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ LF DbarF ρ : ℝ} (hLθ : 0 ≤ Lθ)
    {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F) {zCenter : Fin p → DiscretizedSpace M n}
    {φNbr : Fin p → Fin d → HistorySpace τd n}
    (hφNbr : ∀ ℓ : Fin p, ∀ j : Fin d, φNbr ℓ j ∈ operationalDomain τd n γ Lθ)
    (hDesign : HasValidLocalDesign τd M n p d γ Lθ ρ zCenter
      (fun ℓ j ↦ samplingCLM τd M n hτ hM (φNbr ℓ j))) (ℓ : Fin p) :
    let zNbr : Fin p → Fin d → DiscretizedSpace M n :=
      fun r j ↦ samplingCLM τd M n hτ hM (φNbr r j)
    let zSucc : Fin p → Fin d → DiscretizedSpace M n :=
      fun r j ↦ exactDiscretizedStep τd M n hτ hM F (φNbr r j)
    ‖inducedFlow τd M n hτ hM F (zCenter ℓ) -
        estimatedLocalFlow (zCenter ℓ) (zNbr ℓ) (zSucc ℓ)‖ ≤
      Real.sqrt d * maxDesignPinvNorm zCenter zNbr *
        ((inducedFlowHessianBound M DbarF / 2) * ρ ^ 2 +
          Real.sqrt M * LF * Lθ * gridSpacing τd M) := by
  intro zNbr zSucc
  have hDF0 : 0 ≤ inducedFlowHessianBound M DbarF := by
    rw [inducedFlowHessianBound_def]; exact mul_nonneg (Real.sqrt_nonneg M) hF.DbarF_pos.le
  have hδ0 : 0 ≤ gridSpacing τd M := (gridSpacing_pos hτ hM).le
  have hLF0 : 0 ≤ LF := hF.LF_pos.le
  have hEℓ := l2_opNorm_localRegressionError_generalTraining_le hτ hM hLθ hF
    (hDesign.centers_mem ℓ) (hφNbr ℓ) (hDesign.neighbors_dist_le ℓ)
  calc ‖inducedFlow τd M n hτ hM F (zCenter ℓ) -
          estimatedLocalFlow (zCenter ℓ) (zNbr ℓ) (zSucc ℓ)‖
      ≤ ‖localSuccessorMatrix (zSucc ℓ) -
            trueLocalLinearizationMatrix τd M n hτ hM F (zCenter ℓ) *
              localDesignMatrix (zCenter ℓ) (zNbr ℓ)‖ *
          ‖(localDesignMatrix (zCenter ℓ) (zNbr ℓ)).pinv‖ :=
        norm_inducedFlow_sub_estimatedLocalFlow_le_residual_opNorm_mul τd M n hτ hM F
          (zCenter ℓ) (zNbr ℓ) (zSucc ℓ) (hDesign.full_row_rank ℓ)
    _ ≤ (Real.sqrt d * ((inducedFlowHessianBound M DbarF / 2) * ρ ^ 2 +
            Real.sqrt M * LF * Lθ * gridSpacing τd M)) *
          maxDesignPinvNorm zCenter zNbr :=
        mul_le_mul hEℓ (norm_designPinv_le_maxDesignPinvNorm zCenter zNbr ℓ) (norm_nonneg _)
          (by positivity)
    _ = Real.sqrt d * maxDesignPinvNorm zCenter zNbr *
          ((inducedFlowHessianBound M DbarF / 2) * ρ ^ 2 +
            Real.sqrt M * LF * Lθ * gridSpacing τd M) := by ring

end Papers.arxiv_2604_03086
