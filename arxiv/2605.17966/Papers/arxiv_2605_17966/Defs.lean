module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Control-Channel Informativity for
   Koopman EDMDc under Behavior-Policy Data", arXiv:2605.17966,
   https://arxiv.org/abs/2605.17966. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.Matrix.MoorePenroseProjection
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Probability.Concentration.MatrixChernoff
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import PaperLib.LinearAlgebra.Matrix.MoorePenrose
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Definitions and Algebraic API for Koopman EDMDc Control-Channel Informativity

Shared definitions, canonical-carrier bridges, and algebraic identities for Yue Wu,
*"Control-Channel Informativity for Koopman EDMDc under Behavior-Policy Data"* (`arXiv:2605.17966`),
formalizing Section 2 (`\label{eq:edmdc}`, Definitions 1–2), Section 3
identifiability and estimator definitions, and Section 4 ridge estimator and
regularized Schur complement definitions.

## Main declarations

- `Papers.arxiv_2605_17966.jointFeatureMatrix`, `empInfoMatrix`, `creg`: joint feature matrix
  $\Phi = [Z^\top, U^\top]^\top$, empirical information matrix $G = \frac{1}{N}\Phi\Phi^\top$, and
  joint regression certificate $C_{\mathrm{reg}}$.
- `Papers.arxiv_2605_17966.stateProj`, `stateProjCompl`, `residualInput`, `cint`: lifted-state
  orthogonal projection $P_Z$, complementary projector $M_Z$, residualized input $U_\perp$, and
  conditional intervention certificate $C_{\mathrm{int}}$.
- `Papers.arxiv_2605_17966.edmdcObjective`, `IsEDMDcMinimizer`,
  `IsControlSampleIdentifiable`, `bHat`: EDMDc Frobenius objective, least-squares minimizer
  predicate, control-channel sample-identifiability, and residualized estimator $\widehat B$.
- `Papers.arxiv_2605_17966.ridgeGramMatrix`, `ridgeEstimator`, `ridgeEstimatorA`,
  `ridgeEstimatorB`, `regSchurComplement`: regularized Gram matrix $V_N$, ridge estimator
  $\widehat K_\lambda = [\widehat A_\lambda, \widehat B_\lambda]$, and regularized Schur
  complement $S_{u|z,\lambda}$.

## Source correspondence

- `main.tex`, Sections 2–4 (`arXiv:2605.17966`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17966

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Eigenvalue and Moore–Penrose Bridges -/

section UpstreamBridges

lemma lambdaMin_eq_minEigenvalue {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    A.lambdaMin = hA.minEigenvalue := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i⟩ := ‹Nonempty d›
    obtain ⟨j, hj⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    exact hj ▸ hA.lambdaMin_le_eigenvalues j
  · obtain ⟨i, hi⟩ := hA.exists_eigenvalues_eq_lambdaMin
    exact hi ▸ hA.minEigenvalue_le_eigenvalues i

lemma lambdaMin_pos_iff_posDef {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    0 < A.lambdaMin ↔ A.PosDef := by
  rw [lambdaMin_eq_minEigenvalue hA, hA.posDef_iff_minEigenvalue_pos]

lemma lambdaMin_smul_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).lambdaMin = c * A.lambdaMin :=
  hA.lambdaMin_smul hc

lemma pinv_smul_of_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • A).pinv = c⁻¹ • A.pinv := by
  refine (Matrix.pinv_eq_iff_isMoorePenroseInverse).mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (c • A) * (c⁻¹ • A.pinv) * (c • A)
          = (c * c⁻¹ * c) • (A * A.pinv * A) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; ring_nf
      _ = c • A := by
            rw [mul_inv_cancel₀ hc, one_mul, Matrix.mul_pinv_mul_self]
  · calc
      (c⁻¹ • A.pinv) * (c • A) * (c⁻¹ • A.pinv)
          = (c⁻¹ * c * c⁻¹) • (A.pinv * A * A.pinv) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; ring_nf
      _ = c⁻¹ • A.pinv := by
            rw [inv_mul_cancel₀ hc, one_mul, Matrix.pinv_mul_self_mul_pinv]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    exact Matrix.isHermitian_mul_pinv A
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact Matrix.isHermitian_pinv_mul A

private lemma eq_zero_of_transpose_mul_self_eq_zero {m n : Type*} [Fintype m]
    {W : Matrix m n ℝ} (hW : Wᵀ * W = 0) : W = 0 := by
  ext i j
  have hdiag : (Wᵀ * W) j j = 0 := by rw [hW]; rfl
  have hsum : ∑ k : m, W k j * W k j = 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hdiag
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_self_nonneg (W k j))).mp hsum
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

lemma pinv_transpose_mul_self_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) :
    (Hᵀ * H).pinv * Hᵀ = H.pinv := by
  classical
  symm
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  set A : Matrix n n ℝ := Hᵀ * H
  set G : Matrix n m ℝ := A.pinv * Hᵀ
  have hA_symm : A.IsHermitian := by
    simpa only [A, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self H).isHermitian
  have hGH : G * H = A.pinv * A := by
    simp only [G, A, Matrix.mul_assoc]
  have hHG_symm : (H * G).IsHermitian := by
    have hG_eq : Gᴴ = H * A.pinv := by
      dsimp only [G]
      rw [conjTranspose_mul, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
      have hAp : A.pinv.IsHermitian := Matrix.IsHermitian.pinv_isHermitian hA_symm
      rw [hAp.eq]
    rw [Matrix.IsHermitian, conjTranspose_mul, hG_eq, Matrix.mul_assoc,
      conjTranspose_eq_transpose_of_trivial]
  have hGH_symm : (G * H).IsHermitian := by
    rw [hGH]
    exact Matrix.isHermitian_pinv_mul A
  have hGHG : G * H * G = G := by
    calc
      G * H * G = (A.pinv * A) * (A.pinv * Hᵀ) := by rw [hGH]
      _ = (A.pinv * A * A.pinv) * Hᵀ := by simp only [Matrix.mul_assoc]
      _ = A.pinv * Hᵀ := by rw [Matrix.pinv_mul_self_mul_pinv]
  have hHGH : H * G * H = H := by
    set W : Matrix m n ℝ := H - H * (G * H)
    have hWTW : Wᵀ * W = 0 := by
      have hGH_t : (G * H)ᵀ = G * H := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using hGH_symm.eq
      have hW_t : Wᵀ = (1 - G * H) * Hᵀ := by
        dsimp only [W]
        rw [Matrix.transpose_sub, Matrix.transpose_mul, hGH_t, Matrix.sub_mul, Matrix.one_mul]
      have hA_zero : (1 - A.pinv * A) * A = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, ← hA_symm.mul_pinv_comm, Matrix.mul_pinv_mul_self,
          sub_self]
      calc
        Wᵀ * W = (1 - G * H) * Hᵀ * (H - H * (G * H)) := by rw [hW_t]
        _ = (1 - G * H) * Hᵀ * H - (1 - G * H) * Hᵀ * (H * (G * H)) := by rw [Matrix.mul_sub]
        _ = (1 - G * H) * (Hᵀ * H) * (1 - G * H) := by
          simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
        _ = (1 - A.pinv * A) * A * (1 - A.pinv * A) := by rw [hGH]
        _ = 0 := by rw [hA_zero, Matrix.zero_mul]
    have hW0 : W = 0 := eq_zero_of_transpose_mul_self_eq_zero hWTW
    dsimp only [W] at hW0
    rw [sub_eq_zero] at hW0
    simpa only [Matrix.mul_assoc] using hW0.symm
  exact ⟨hHGH, hGHG, hHG_symm, hGH_symm⟩

end UpstreamBridges

/-! ### 2. EDMDc Feature Matrices and Certificates (Definitions 1–2) -/

section Certificates

variable {ιZ ιU ιY ιN : Type*}

/-- Joint feature matrix $\Phi = [Z^\top, U^\top]^\top \in \mathbb{R}^{(d+m) \times N}$. -/
def jointFeatureMatrix (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    Matrix (ιZ ⊕ ιU) ιN ℝ :=
  Matrix.fromRows Z U

/-- Definitional formula for `jointFeatureMatrix`. -/
lemma jointFeatureMatrix_def (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    jointFeatureMatrix Z U = Matrix.fromRows Z U := by rfl

@[simp, grind =]
lemma jointFeatureMatrix_apply_inl (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ)
    (i : ιZ) (j : ιN) :
    jointFeatureMatrix Z U (Sum.inl i) j = Z i j := by rfl

@[simp, grind =]
lemma jointFeatureMatrix_apply_inr (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ)
    (i : ιU) (j : ιN) :
    jointFeatureMatrix Z U (Sum.inr i) j = U i j := by rfl

lemma jointFeatureMatrix_mul_transpose [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ =
      Matrix.fromBlocks (Z * Zᵀ) (Z * Uᵀ) (U * Zᵀ) (U * Uᵀ) := by
  rw [jointFeatureMatrix_def, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols]

lemma jointFeatureMatrix_transpose_mulVec [Fintype ιZ] [Fintype ιU]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (a : ιZ → ℝ) (b : ιU → ℝ) :
    (jointFeatureMatrix Z U)ᵀ *ᵥ Sum.elim a b = Zᵀ *ᵥ a + Uᵀ *ᵥ b := by
  rw [jointFeatureMatrix_def, Matrix.transpose_fromRows, Matrix.fromCols_mulVec_sumElim]

/-- Empirical information matrix $G = \frac{1}{N}\Phi\Phi^\top$. -/
def empInfoMatrix [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    Matrix (ιZ ⊕ ιU) (ιZ ⊕ ιU) ℝ :=
  ((Fintype.card ιN : ℝ)⁻¹) • (jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ)

/-- Definitional formula for `empInfoMatrix`. -/
lemma empInfoMatrix_def [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    empInfoMatrix Z U =
      ((Fintype.card ιN : ℝ)⁻¹) • (jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ) := by rfl

@[simp, grind =]
lemma empInfoMatrix_apply [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ)
    (i j : ιZ ⊕ ιU) :
    empInfoMatrix Z U i j =
      (Fintype.card ιN : ℝ)⁻¹ * (jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ) i j := by
  rfl

lemma empInfoMatrix_isSymm [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    (empInfoMatrix Z U).IsSymm := by
  rw [empInfoMatrix_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

lemma empInfoMatrix_isHermitian [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    (empInfoMatrix Z U).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (empInfoMatrix_isSymm Z U)

lemma empInfoMatrix_posSemidef [Finite ιZ] [Finite ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    (empInfoMatrix Z U).PosSemidef := by
  rw [empInfoMatrix_def]
  have hmul : (jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (jointFeatureMatrix Z U)
  exact hmul.smul (by positivity)

/-- Joint EDMDc regression certificate $C_{\mathrm{reg}} = \lambda_{\min}(N^{-1}\Phi\Phi^\top)$. -/
def creg [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) : ℝ :=
  Matrix.lambdaMin (empInfoMatrix Z U)

/-- Definitional formula for `creg`. -/
lemma creg_def [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    creg Z U = Matrix.lambdaMin (empInfoMatrix Z U) := by rfl

lemma creg_nonneg [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    0 ≤ creg Z U :=
  (empInfoMatrix_posSemidef Z U).lambdaMin_nonneg

lemma creg_pos_iff_posDef [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] [Nonempty (ιZ ⊕ ιU)] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    0 < creg Z U ↔ (empInfoMatrix Z U).PosDef :=
  lambdaMin_pos_iff_posDef (empInfoMatrix_isHermitian Z U)

/-- Orthogonal projection onto the row space of $Z$: $P_Z = Z^\top (Z Z^\top)^\dagger Z$. -/
def stateProj [Fintype ιZ] [Fintype ιN] (Z : Matrix ιZ ιN ℝ) : Matrix ιN ιN ℝ :=
  Zᵀ * (Z * Zᵀ).pinv * Z

/-- Definitional formula for `stateProj`. -/
lemma stateProj_def [Fintype ιZ] [Fintype ιN] (Z : Matrix ιZ ιN ℝ) :
    stateProj Z = Zᵀ * (Z * Zᵀ).pinv * Z := by rfl

@[simp, grind =]
lemma stateProj_apply [Fintype ιZ] [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (i j : ιN) :
    stateProj Z i j = (Zᵀ * (Z * Zᵀ).pinv * Z) i j := by rfl

lemma stateProj_eq_transpose_mul_pinv [Fintype ιZ] [Fintype ιN] (Z : Matrix ιZ ιN ℝ) :
    stateProj Z = Zᵀ * Zᵀ.pinv := by
  rw [stateProj_def, Matrix.mul_assoc]
  congr 1
  simpa only [Matrix.transpose_transpose] using pinv_transpose_mul_self_mul_transpose Zᵀ

lemma stateProj_eq_orthColProjMatrix [Fintype ιZ] [Fintype ιN] (Z : Matrix ιZ ιN ℝ) :
    stateProj Z = Matrix.orthColProjMatrix Zᵀ := by
  rw [stateProj_eq_transpose_mul_pinv, Matrix.orthColProjMatrix_def]

lemma stateProj_isSymm [Fintype ιZ] [Fintype ιN] (Z : Matrix ιZ ιN ℝ) :
    (stateProj Z).IsSymm := by
  rw [stateProj_eq_orthColProjMatrix]
  exact Matrix.isSymm_orthColProjMatrix Zᵀ

lemma stateProj_mul_self [Fintype ιZ] [Fintype ιN] (Z : Matrix ιZ ιN ℝ) :
    stateProj Z * stateProj Z = stateProj Z := by
  rw [stateProj_eq_orthColProjMatrix]
  exact Matrix.orthColProjMatrix_mul_self Zᵀ

lemma stateProj_mul_transpose_eq [Fintype ιZ] [Fintype ιN] (Z : Matrix ιZ ιN ℝ) :
    stateProj Z * Zᵀ = Zᵀ := by
  rw [stateProj_eq_orthColProjMatrix]
  exact Matrix.orthColProjMatrix_mul_self_right Zᵀ

lemma mul_stateProj_eq [Fintype ιZ] [Fintype ιN] (Z : Matrix ιZ ιN ℝ) :
    Z * stateProj Z = Z := by
  have ht := congrArg Matrix.transpose (stateProj_mul_transpose_eq Z)
  simpa only [Matrix.transpose_mul, (stateProj_isSymm Z).eq, Matrix.transpose_transpose] using ht

/-- Complementary orthogonal projector $M_Z = I_N - P_Z$. -/
def stateProjCompl [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) : Matrix ιN ιN ℝ :=
  1 - stateProj Z

/-- Definitional formula for `stateProjCompl`. -/
lemma stateProjCompl_def [Fintype ιZ] [Fintype ιN] [DecidableEq ιN] (Z : Matrix ιZ ιN ℝ) :
    stateProjCompl Z = 1 - stateProj Z := by rfl

@[simp, grind =]
lemma stateProjCompl_apply [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (i j : ιN) :
    stateProjCompl Z i j = (1 - stateProj Z) i j := by rfl

lemma stateProjCompl_eq_orthComplementProjMatrix [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) :
    stateProjCompl Z = Matrix.orthComplementProjMatrix Zᵀ := by
  rw [stateProjCompl_def, Matrix.orthComplementProjMatrix_def, stateProj_eq_orthColProjMatrix]

lemma stateProjCompl_isSymm [Fintype ιZ] [Fintype ιN] [DecidableEq ιN] (Z : Matrix ιZ ιN ℝ) :
    (stateProjCompl Z).IsSymm := by
  rw [stateProjCompl_eq_orthComplementProjMatrix]
  exact Matrix.isSymm_orthComplementProjMatrix Zᵀ

lemma stateProjCompl_mul_self [Fintype ιZ] [Fintype ιN] [DecidableEq ιN] (Z : Matrix ιZ ιN ℝ) :
    stateProjCompl Z * stateProjCompl Z = stateProjCompl Z := by
  rw [stateProjCompl_eq_orthComplementProjMatrix]
  exact Matrix.orthComplementProjMatrix_mul_self Zᵀ

lemma stateProjCompl_mul_transpose_eq_zero [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) :
    stateProjCompl Z * Zᵀ = 0 := by
  rw [stateProjCompl_def, Matrix.sub_mul, Matrix.one_mul, stateProj_mul_transpose_eq, sub_self]

lemma mul_stateProjCompl_eq_zero [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) :
    Z * stateProjCompl Z = 0 := by
  rw [stateProjCompl_def, Matrix.mul_sub, Matrix.mul_one, mul_stateProj_eq, sub_self]

lemma stateProj_mul_stateProjCompl [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) :
    stateProj Z * stateProjCompl Z = 0 := by
  rw [stateProjCompl_def, Matrix.mul_sub, Matrix.mul_one, stateProj_mul_self, sub_self]

lemma stateProjCompl_mul_stateProj [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) :
    stateProjCompl Z * stateProj Z = 0 := by
  rw [stateProjCompl_def, Matrix.sub_mul, Matrix.one_mul, stateProj_mul_self, sub_self]

/-- Residualized input matrix $U_\perp = U M_Z \in \mathbb{R}^{m \times N}$. -/
def residualInput [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) : Matrix ιU ιN ℝ :=
  U * stateProjCompl Z

/-- Definitional formula for `residualInput`. -/
lemma residualInput_def [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    residualInput Z U = U * stateProjCompl Z := by rfl

@[simp, grind =]
lemma residualInput_apply [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (i : ιU) (j : ιN) :
    residualInput Z U i j = (U * stateProjCompl Z) i j := by rfl

lemma residualInput_mul_stateProjCompl [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    residualInput Z U * stateProjCompl Z = residualInput Z U := by
  rw [residualInput_def, Matrix.mul_assoc, stateProjCompl_mul_self]

lemma residualInput_mul_transpose_eq [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    residualInput Z U * (residualInput Z U)ᵀ = U * stateProjCompl Z * Uᵀ := by
  rw [residualInput_def, Matrix.transpose_mul, (stateProjCompl_isSymm Z).eq,
    ← Matrix.mul_assoc, Matrix.mul_assoc U, stateProjCompl_mul_self]

lemma residualInput_mul_transpose_eq_sub [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    residualInput Z U * (residualInput Z U)ᵀ =
      U * Uᵀ - U * Zᵀ * (Z * Zᵀ).pinv * Z * Uᵀ := by
  rw [residualInput_mul_transpose_eq, stateProjCompl_def, stateProj_def, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

lemma residualInput_mul_transpose_isSymm [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    (residualInput Z U * (residualInput Z U)ᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma residualInput_mul_transpose_isHermitian [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    (residualInput Z U * (residualInput Z U)ᵀ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (residualInput_mul_transpose_isSymm Z U)

lemma residualInput_mul_transpose_posSemidef [Fintype ιZ] [Finite ιU] [Fintype ιN]
    [DecidableEq ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    (residualInput Z U * (residualInput Z U)ᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (residualInput Z U)

/-- Conditional intervention certificate
$C_{\mathrm{int}} = \lambda_{\min}(N^{-1} U_\perp U_\perp^\top)$. -/
def cint [Fintype ιZ] [Fintype ιU] [DecidableEq ιU] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) : ℝ :=
  Matrix.lambdaMin
    (((Fintype.card ιN : ℝ)⁻¹) • (residualInput Z U * (residualInput Z U)ᵀ))

/-- Definitional formula for `cint`. -/
lemma cint_def [Fintype ιZ] [Fintype ιU] [DecidableEq ιU] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    cint Z U = Matrix.lambdaMin
      (((Fintype.card ιN : ℝ)⁻¹) • (residualInput Z U * (residualInput Z U)ᵀ)) := by rfl

lemma empResidualCov_posSemidef [Fintype ιZ] [Finite ιU] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    (((Fintype.card ιN : ℝ)⁻¹) • (residualInput Z U * (residualInput Z U)ᵀ)).PosSemidef :=
  (residualInput_mul_transpose_posSemidef Z U).smul (by positivity)

lemma cint_nonneg [Fintype ιZ] [Fintype ιU] [DecidableEq ιU] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    0 ≤ cint Z U :=
  (empResidualCov_posSemidef Z U).lambdaMin_nonneg

lemma cint_pos_iff_posDef [Fintype ιZ] [Fintype ιU] [DecidableEq ιU] [Fintype ιN]
    [DecidableEq ιN] [Nonempty ιU] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    0 < cint Z U ↔
      (((Fintype.card ιN : ℝ)⁻¹) • (residualInput Z U * (residualInput Z U)ᵀ)).PosDef :=
  lambdaMin_pos_iff_posDef (empResidualCov_posSemidef Z U).isHermitian

lemma cint_pos_iff_gram_posDef [Fintype ιZ] [Fintype ιU] [DecidableEq ιU] [Fintype ιN]
    [DecidableEq ιN] [Nonempty ιU] [Nonempty ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    0 < cint Z U ↔ (residualInput Z U * (residualInput Z U)ᵀ).PosDef := by
  rw [cint_pos_iff_posDef]
  have hpos : (0 : ℝ) < (Fintype.card ιN : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  constructor
  · intro h
    have h1 := h.smul (by positivity : (0 : ℝ) < Fintype.card ιN)
    rwa [smul_smul, mul_inv_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne', one_smul] at h1
  · intro h
    exact h.smul hpos

lemma cint_eq_zero_iff_not_pos [Fintype ιZ] [Fintype ιU] [DecidableEq ιU] [Fintype ιN]
    [DecidableEq ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    cint Z U = 0 ↔ ¬ 0 < cint Z U :=
  ⟨fun h ↦ by rw [h]; exact lt_irrefl 0, fun h ↦ le_antisymm (not_lt.mp h) (cint_nonneg Z U)⟩

end Certificates

/-! ### 3. EDMDc Objective, Identifiability, and Estimator -/

section ObjectiveAndEstimator

variable {ιZ ιU ιY ιN : Type*}

/-- Squared Frobenius EDMDc regression objective $\|Y - AZ - BU\|_F^2$. -/
def edmdcObjective [Fintype ιZ] [Fintype ιU] [Fintype ιY] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ)
    (A : Matrix ιY ιZ ℝ) (B : Matrix ιY ιU ℝ) : ℝ :=
  ∑ i : ιY, ∑ j : ιN, (Y i j - (A * Z + B * U) i j) ^ 2

/-- Definitional formula for `edmdcObjective`. -/
lemma edmdcObjective_def [Fintype ιZ] [Fintype ιU] [Fintype ιY] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ)
    (A : Matrix ιY ιZ ℝ) (B : Matrix ιY ιU ℝ) :
    edmdcObjective Z U Y A B = ∑ i : ιY, ∑ j : ιN, (Y i j - (A * Z + B * U) i j) ^ 2 := by
  rfl

lemma edmdcObjective_eq_frobenius [Fintype ιZ] [Fintype ιU] [Fintype ιY] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ)
    (A : Matrix ιY ιZ ℝ) (B : Matrix ιY ιU ℝ) :
    edmdcObjective Z U Y A B =
      (open scoped Matrix.Norms.Frobenius in ‖Y - A * Z - B * U‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  rw [edmdcObjective_def, Matrix.frobenius_norm_def]
  have hsq_sum :
      ∑ i : ιY, ∑ j : ιN, ‖(Y - A * Z - B * U) i j‖ ^ (2 : ℝ) =
        ∑ i : ιY, ∑ j : ιN, (Y i j - (A * Z + B * U) i j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [Matrix.sub_apply, Matrix.add_apply, Real.norm_eq_abs, sq_abs, sub_sub]
  rw [hsq_sum, show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
    inv_mul_cancel₀ (by norm_num : ((2 : ℕ) : ℝ) ≠ 0), Real.rpow_one]

/-- Predicate asserting `(A, B)` minimizes `edmdcObjective Z U Y`. -/
def IsEDMDcMinimizer [Fintype ιZ] [Fintype ιU] [Fintype ιY] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ)
    (A : Matrix ιY ιZ ℝ) (B : Matrix ιY ιU ℝ) : Prop :=
  ∀ A' B', edmdcObjective Z U Y A B ≤ edmdcObjective Z U Y A' B'

/-- Definitional formula for `IsEDMDcMinimizer`. -/
lemma isEDMDcMinimizer_def [Fintype ιZ] [Fintype ιU] [Fintype ιY] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ)
    (A : Matrix ιY ιZ ℝ) (B : Matrix ιY ιU ℝ) :
    IsEDMDcMinimizer Z U Y A B ↔
      ∀ A' B', edmdcObjective Z U Y A B ≤ edmdcObjective Z U Y A' B' := by rfl

@[simp, grind =]
lemma isEDMDcMinimizer_iff [Fintype ιZ] [Fintype ιU] [Fintype ιY] [Fintype ιN]
    {Z : Matrix ιZ ιN ℝ} {U : Matrix ιU ιN ℝ} {Y : Matrix ιY ιN ℝ}
    {A : Matrix ιY ιZ ℝ} {B : Matrix ιY ιU ℝ} :
    IsEDMDcMinimizer Z U Y A B ↔
      ∀ A' B', edmdcObjective Z U Y A B ≤ edmdcObjective Z U Y A' B' := by rfl

private lemma fromCols_mul_jointFeature [Fintype ιZ] [Fintype ιU]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (A : Matrix ιY ιZ ℝ) (B : Matrix ιY ιU ℝ) :
    Matrix.fromCols A B * jointFeatureMatrix Z U = A * Z + B * U := by
  rw [jointFeatureMatrix_def, Matrix.fromCols_mul_fromRows]

private lemma row_mul_jointFeature [Fintype ιZ] [Fintype ιU]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (A : Matrix ιY ιZ ℝ) (B : Matrix ιY ιU ℝ)
    (i : ιY) (j : ιN) :
    ((jointFeatureMatrix Z U)ᵀ *ᵥ (Matrix.fromCols A B i)) j = (A * Z + B * U) i j := by
  rw [← fromCols_mul_jointFeature Z U A B]
  simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

lemma isEDMDcMinimizer_iff_isLeastSquaresSol_rows [Fintype ιZ] [Fintype ιU] [Fintype ιY]
    [Fintype ιN] [DecidableEq (ιZ ⊕ ιU)]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ)
    (A : Matrix ιY ιZ ℝ) (B : Matrix ιY ιU ℝ) :
    IsEDMDcMinimizer Z U Y A B ↔
      ∀ i : ιY, (jointFeatureMatrix Z U)ᵀ.IsLeastSquaresSol
        (WithLp.toLp 2 (Y i)) (WithLp.toLp 2 (Matrix.fromCols A B i)) := by
  classical
  have hnorm_row : ∀ (A' : Matrix ιY ιZ ℝ) (B' : Matrix ιY ιU ℝ) (i : ιY),
      ‖(jointFeatureMatrix Z U)ᵀ.toEuclideanLin (WithLp.toLp 2 (Matrix.fromCols A' B' i)) -
        WithLp.toLp 2 (Y i)‖ ^ 2 = ∑ j : ιN, (Y i j - (A' * Z + B' * U) i j) ^ 2 := by
    intro A' B' i
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.toLpLin_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [row_mul_jointFeature Z U A' B' i j, sub_sq]
    ring
  rw [isEDMDcMinimizer_iff]
  constructor
  · intro h i y
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_row A B i]
    let A' : Matrix ιY ιZ ℝ := Matrix.of fun r c ↦ if r = i then y.ofLp (Sum.inl c) else A r c
    let B' : Matrix ιY ιU ℝ := Matrix.of fun r c ↦ if r = i then y.ofLp (Sum.inr c) else B r c
    have hy : WithLp.toLp 2 (Matrix.fromCols A' B' i) = y := by
      ext (c | c) <;> simp [A', B']
    have hAB' := h A' B'
    simp only [edmdcObjective_def] at hAB'
    have hrest : ∀ r ∈ Finset.univ, r ≠ i →
        ∑ j : ιN, (Y r j - (A * Z + B * U) r j) ^ 2 =
          ∑ j : ιN, (Y r j - (A' * Z + B' * U) r j) ^ 2 := by
      intro r _ hr
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : (A * Z + B * U) r j = (A' * Z + B' * U) r j := by
        simp [Matrix.add_apply, Matrix.mul_apply, A', B', hr]
      rw [hmul]
    have hsplit_lhs := (Finset.add_sum_erase Finset.univ
      (fun r : ιY ↦ ∑ j : ιN, (Y r j - (A * Z + B * U) r j) ^ 2) (Finset.mem_univ i)).symm
    have hsplit_rhs := (Finset.add_sum_erase Finset.univ
      (fun r : ιY ↦ ∑ j : ιN, (Y r j - (A' * Z + B' * U) r j) ^ 2) (Finset.mem_univ i)).symm
    have hdiff_eq :
        ∑ r ∈ Finset.univ.erase i, ∑ j : ιN, (Y r j - (A * Z + B * U) r j) ^ 2 =
          ∑ r ∈ Finset.univ.erase i, ∑ j : ιN, (Y r j - (A' * Z + B' * U) r j) ^ 2 :=
      Finset.sum_congr rfl fun r hr ↦
        hrest r (Finset.mem_univ r) (Finset.ne_of_mem_erase hr)
    have hle_i : ∑ j : ιN, (Y i j - (A * Z + B * U) i j) ^ 2 ≤
        ∑ j : ιN, (Y i j - (A' * Z + B' * U) i j) ^ 2 := by
      linarith [hAB', hsplit_lhs, hsplit_rhs, hdiff_eq]
    refine hle_i.trans_eq ?_
    rw [← hnorm_row A' B' i, hy]
  · intro h A' B'
    simp only [edmdcObjective_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← hnorm_row A B i, ← hnorm_row A' B' i]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mpr
      (h i (WithLp.toLp 2 (Matrix.fromCols A' B' i)))

lemma isEDMDcMinimizer_iff_normal_eq [Fintype ιZ] [Fintype ιU] [Fintype ιY] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ)
    (A : Matrix ιY ιZ ℝ) (B : Matrix ιY ιU ℝ) :
    IsEDMDcMinimizer Z U Y A B ↔
      (Y - A * Z - B * U) * Zᵀ = 0 ∧ (Y - A * Z - B * U) * Uᵀ = 0 := by
  classical
  rw [isEDMDcMinimizer_iff_isLeastSquaresSol_rows]
  have hrow : ∀ i : ιY,
      ((jointFeatureMatrix Z U)ᵀ.IsLeastSquaresSol
        (WithLp.toLp 2 (Y i)) (WithLp.toLp 2 (Matrix.fromCols A B i))) ↔
        (jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ) *ᵥ (Matrix.fromCols A B i) =
          jointFeatureMatrix Z U *ᵥ (Y i) := by
    intro i
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  simp_rw [hrow]
  have hmat :
      (∀ i : ιY,
        (jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ) *ᵥ (Matrix.fromCols A B i) =
          jointFeatureMatrix Z U *ᵥ (Y i)) ↔
        (Y - A * Z - B * U) * (jointFeatureMatrix Z U)ᵀ = 0 := by
    have heq : (Y - A * Z - B * U) * (jointFeatureMatrix Z U)ᵀ = 0 ↔
        (jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ) * (Matrix.fromCols A B)ᵀ =
          jointFeatureMatrix Z U * Yᵀ := by
      have h1 : (Y - A * Z - B * U) * (jointFeatureMatrix Z U)ᵀ =
          Y * (jointFeatureMatrix Z U)ᵀ -
            Matrix.fromCols A B * (jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ) := by
        rw [sub_sub, Matrix.sub_mul, ← fromCols_mul_jointFeature Z U A B, Matrix.mul_assoc]
      rw [h1, sub_eq_zero, ← Matrix.transpose_inj]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      exact eq_comm
    rw [heq]
    constructor
    · intro h
      ext k i
      have hk := congrFun (h i) k
      simpa only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using hk
    · intro h i
      ext k
      have hk := congrArg (fun M : Matrix (ιZ ⊕ ιU) ιY ℝ ↦ M k i) h
      simpa only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using hk
  rw [hmat, jointFeatureMatrix_def, Matrix.transpose_fromRows, Matrix.mul_fromCols,
    ← Matrix.fromCols_zero, Matrix.fromCols_ext_iff]

/-- Sample-identifiability of the lifted control channel: every two models
giving equal noiseless predictions $A_1 Z + B_1 U = A_2 Z + B_2 U$ have $B_1 = B_2$. -/
def IsControlSampleIdentifiable [Fintype ιZ] [Fintype ιU]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (ιY : Type*) : Prop :=
  ∀ (A₁ A₂ : Matrix ιY ιZ ℝ) (B₁ B₂ : Matrix ιY ιU ℝ),
    A₁ * Z + B₁ * U = A₂ * Z + B₂ * U → B₁ = B₂

/-- Definitional formula for `IsControlSampleIdentifiable`. -/
lemma isControlSampleIdentifiable_def [Fintype ιZ] [Fintype ιU]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (ιY : Type*) :
    IsControlSampleIdentifiable Z U ιY ↔
      ∀ (A₁ A₂ : Matrix ιY ιZ ℝ) (B₁ B₂ : Matrix ιY ιU ℝ),
        A₁ * Z + B₁ * U = A₂ * Z + B₂ * U → B₁ = B₂ := by rfl

@[simp, grind =]
lemma isControlSampleIdentifiable_iff [Fintype ιZ] [Fintype ιU]
    {Z : Matrix ιZ ιN ℝ} {U : Matrix ιU ιN ℝ} {ιY : Type*} :
    IsControlSampleIdentifiable Z U ιY ↔
      ∀ (A₁ A₂ : Matrix ιY ιZ ℝ) (B₁ B₂ : Matrix ιY ιU ℝ),
        A₁ * Z + B₁ * U = A₂ * Z + B₂ * U → B₁ = B₂ := by rfl

/-- Residualized EDMDc control-block estimator
$\widehat B = Y M_Z U_\perp^\top (U_\perp U_\perp^\top)^{-1}$. -/
def bHat [Fintype ιZ] [Fintype ιU] [DecidableEq ιU] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ) : Matrix ιY ιU ℝ :=
  Y * stateProjCompl Z * (residualInput Z U)ᵀ * (residualInput Z U * (residualInput Z U)ᵀ)⁻¹

/-- Definitional formula for `bHat`. -/
lemma bHat_def [Fintype ιZ] [Fintype ιU] [DecidableEq ιU] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ) :
    bHat Z U Y =
      Y * stateProjCompl Z * (residualInput Z U)ᵀ *
        (residualInput Z U * (residualInput Z U)ᵀ)⁻¹ := by rfl

@[simp, grind =]
lemma bHat_apply [Fintype ιZ] [Fintype ιU] [DecidableEq ιU] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ) (i : ιY) (j : ιU) :
    bHat Z U Y i j =
      (Y * stateProjCompl Z * (residualInput Z U)ᵀ *
        (residualInput Z U * (residualInput Z U)ᵀ)⁻¹) i j := by rfl

end ObjectiveAndEstimator

/-! ### 4. Ridge Estimator and Regularized Schur Complement (Section 4) -/

section RidgeAndRegularizedSchur

variable {ιZ ιU ιY ιN : Type*}

/-- Regularized Gram matrix $V_N = \lambda I_{d+m} + \Phi\Phi^\top$. -/
def ridgeGramMatrix [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (lam : ℝ) :
    Matrix (ιZ ⊕ ιU) (ιZ ⊕ ιU) ℝ :=
  lam • 1 + jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ

/-- Definitional formula for `ridgeGramMatrix`. -/
lemma ridgeGramMatrix_def [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (lam : ℝ) :
    ridgeGramMatrix Z U lam =
      lam • 1 + jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ := by rfl

lemma ridgeGramMatrix_eq_fromBlocks [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (lam : ℝ) :
    ridgeGramMatrix Z U lam =
      Matrix.fromBlocks (Z * Zᵀ + lam • 1) (Z * Uᵀ) (U * Zᵀ) (U * Uᵀ + lam • 1) := by
  rw [ridgeGramMatrix_def, jointFeatureMatrix_mul_transpose, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  congr 1 <;> simp [add_comm]

lemma ridgeGramMatrix_posDef [Finite ιZ] [Finite ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (ridgeGramMatrix Z U lam).PosDef := by
  rw [ridgeGramMatrix_def]
  have h1 : (lam • (1 : Matrix (ιZ ⊕ ιU) (ιZ ⊕ ιU) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hlam
  have h2 : (jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (jointFeatureMatrix Z U)
  exact h1.add_posSemidef h2

lemma ridgeGramMatrix_isUnit [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (ridgeGramMatrix Z U lam) :=
  (ridgeGramMatrix_posDef Z U hlam).isUnit

lemma det_ridgeGramMatrix_ge [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (Fintype.card ιZ + Fintype.card ιU) ≤ (ridgeGramMatrix Z U lam).det := by
  have hpsd_phi : (jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (jointFeatureMatrix Z U)
  have hpsd_lam : (lam • (1 : Matrix (ιZ ⊕ ιU) (ιZ ⊕ ιU) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hlam.le
  have hdet_lam :
      (lam • (1 : Matrix (ιZ ⊕ ιU) (ιZ ⊕ ιU) ℝ)).det =
        lam ^ (Fintype.card ιZ + Fintype.card ιU) := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_sum]
  rw [ridgeGramMatrix_def, ← hdet_lam]
  exact hpsd_lam.det_le_det_add hpsd_phi

/-- Joint ridge estimator $\widehat K_\lambda = Y \Phi^\top (\Phi\Phi^\top + \lambda I)^{-1}$. -/
def ridgeEstimator [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ) (lam : ℝ) :
    Matrix ιY (ιZ ⊕ ιU) ℝ :=
  Y * (jointFeatureMatrix Z U)ᵀ * (ridgeGramMatrix Z U lam)⁻¹

/-- Definitional formula for `ridgeEstimator`. -/
lemma ridgeEstimator_def [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ) (lam : ℝ) :
    ridgeEstimator Z U Y lam =
      Y * (jointFeatureMatrix Z U)ᵀ * (ridgeGramMatrix Z U lam)⁻¹ := by rfl

/-- Lifted-state block $\widehat A_\lambda$ of the ridge estimator
$\widehat K_\lambda = [\widehat A_\lambda, \widehat B_\lambda]$. -/
def ridgeEstimatorA [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ) (lam : ℝ) :
    Matrix ιY ιZ ℝ :=
  Matrix.toCols₁ (ridgeEstimator Z U Y lam)

/-- Control-channel block $\widehat B_\lambda$ of the ridge estimator
$\widehat K_\lambda = [\widehat A_\lambda, \widehat B_\lambda]$. -/
def ridgeEstimatorB [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ) (lam : ℝ) :
    Matrix ιY ιU ℝ :=
  Matrix.toCols₂ (ridgeEstimator Z U Y lam)

lemma ridgeEstimatorA_def [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ) (lam : ℝ) :
    ridgeEstimatorA Z U Y lam = Matrix.toCols₁ (ridgeEstimator Z U Y lam) := by rfl

lemma ridgeEstimatorB_def [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ) (lam : ℝ) :
    ridgeEstimatorB Z U Y lam = Matrix.toCols₂ (ridgeEstimator Z U Y lam) := by rfl

lemma fromCols_ridgeEstimatorA_ridgeEstimatorB
    [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ) (lam : ℝ) :
    Matrix.fromCols (ridgeEstimatorA Z U Y lam) (ridgeEstimatorB Z U Y lam) =
      ridgeEstimator Z U Y lam :=
  Matrix.fromCols_toCols _

lemma ridgeEstimatorB_eq_mul_inj [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιY ιN ℝ) (lam : ℝ) :
    ridgeEstimatorB Z U Y lam =
      ridgeEstimator Z U Y lam * Matrix.fromRows (0 : Matrix ιZ ιU ℝ) 1 := by
  ext i j
  rw [ridgeEstimatorB_def, Matrix.toCols₂_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.zero_apply,
    mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Regularized Schur complement
$S_{u|z,\lambda} = U U^\top + \lambda I_m - U Z^\top (Z Z^\top + \lambda I_d)^{-1} Z U^\top$. -/
def regSchurComplement [Fintype ιZ] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (lam : ℝ) : Matrix ιU ιU ℝ :=
  U * Uᵀ + lam • 1 - U * Zᵀ * (Z * Zᵀ + lam • 1)⁻¹ * Z * Uᵀ

/-- Definitional formula for `regSchurComplement`. -/
lemma regSchurComplement_def [Fintype ιZ] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (lam : ℝ) :
    regSchurComplement Z U lam =
      U * Uᵀ + lam • 1 - U * Zᵀ * (Z * Zᵀ + lam • 1)⁻¹ * Z * Uᵀ := by rfl

lemma regSchurComplement_isSymm [Fintype ιZ] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (lam : ℝ) :
    (regSchurComplement Z U lam).IsSymm := by
  rw [regSchurComplement_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h1 : (Z * Zᵀ + lam • (1 : Matrix ιZ ιZ ℝ))ᵀ = Z * Zᵀ + lam • 1 := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one]
  have hinv : ((Z * Zᵀ + lam • (1 : Matrix ιZ ιZ ℝ))⁻¹)ᵀ =
      (Z * Zᵀ + lam • (1 : Matrix ιZ ιZ ℝ))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, h1]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hinv, Matrix.mul_assoc]

end RidgeAndRegularizedSchur

end Papers.arxiv_2605_17966
