module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, "A Fully Matrix-Free Three-Grid
   Preconditioner for the Time-Harmonic Maxwell Equations at Extreme Scale", arXiv:2608.22903
   (v1), https://arxiv.org/abs/2608.22903v1. Original paper copyright (c) 2026 Shubin Fu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2608_22903.SingleLevelLFA

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Single-Level LFA Factorization and Maxwell Eigenvalue Branches

This module completes Proposition 4.1 of `arXiv:2608.22903v1` under standard Lean axioms: the
cross-product factorization $X = Q_f^{1/2} \widehat{\mathcal{C}}(\bm\theta) Q_e^{-1/2} =
\mathrm{i} [\bm a]_\times$ with real normalized wave vector $\bm a(\bm\theta)$, the similarity
identity $\widehat M_h^{-1/2} \widehat C_h \widehat M_h^{-1/2} = h^{-2} X^* X$, the exact gradient
nullspace (`edgeCurlCurlSymbol_mulVec_gradient`, `edgeMaxwellSymbol_mulVec_gradient`) with
generalized eigenvalue $0$ (resp. $-k_0^2$), the two transverse branches on the
$\widehat M_h$-orthogonal complement with eigenvalue $\lambda_h(\bm\theta)$ (resp.
$\lambda_h(\bm\theta) - k_0^2$), and an unconditional $\widehat M_h$-orthogonal generalized
eigenbasis (`exists_generalized_eigenbasis_edgeCurlCurlSymbol`, `prop_lfa_edge_symbol`) for every
$\bm\theta \in \mathbb{R}^3$.

## Main declarations

* Normalized wave vector and cross-product factor: `crossProdMat`, `crossProdMat_mulVec`,
  `lfaNormalizedWaveVec`, `normSqR_lfaNormalizedWaveVec`, `faceMassSqrt`, `edgeMassDiagSqrt`,
  `edgeMassDiagInvSqrt`, `edgeMassSqrt`, `edgeMassInvSqrt`, `symbolFactorX`,
  `symbolFactorX_eq_I_smul_crossProdMat`, `conjTranspose_symbolFactorX_mul_self`,
  `edgeCurlCurlSymbol_eq_conj_X`,
  `edgeMassInvSqrt_mul_edgeCurlCurlSymbol_mul_edgeMassInvSqrt`.
* Generalized branches and eigenbasis: `edgeCurlCurlSymbol_mulVec_gradient`,
  `edgeMaxwellSymbol_mulVec_gradient`, `edgeCurlCurlSymbol_mulVec_transverse`,
  `edgeMaxwellSymbol_mulVec_transverse`, `exists_generalized_eigenbasis_edgeCurlCurlSymbol`,
  `prop_lfa_edge_symbol`, `exists_singleLevelLFA_witness`.

## Source correspondence

* `maxwell3g.tex` (`arXiv:2608.22903v1`), Section 4.1
  (`\label{sec:lfa-single-level}`, Proposition 4.1 `\label{prop:lfa-edge-symbol}`, lines 510--647,
  `\label{eq:lfa-maxwell-symbol}`--`\label{eq:lfa-maxwell-branches}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22903

open Complex Matrix Electromagnetism
open scoped ComplexOrder Matrix

/-! ### 1. Skew-Symmetric Cross-Product Matrix and Normalized Wave Vector -/

section CrossProductFactor

/-- Skew-symmetric $3 \times 3$ matrix `[v]_×` representing `b ↦ v ⨯₃ b` over `[Ring R]`. -/
def crossProdMat {R : Type*} [Ring R] (v : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  ![![0, -v 2, v 1],
    ![v 2, 0, -v 0],
    ![-v 1, v 0, 0]]

lemma crossProdMat_def {R : Type*} [Ring R] (v : Fin 3 → R) :
    crossProdMat v =
      ![![0, -v 2, v 1],
        ![v 2, 0, -v 0],
        ![-v 1, v 0, 0]] := by rfl

@[simp, grind =] lemma crossProdMat_zero {R : Type*} [Ring R] :
    crossProdMat (0 : Fin 3 → R) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [crossProdMat_def]

@[simp, grind =] theorem crossProdMat_mulVec {R : Type*} [CommRing R] (a b : Fin 3 → R) :
    crossProdMat a *ᵥ b = a ⨯₃ b := by
  ext i; rw [cross_apply]
  fin_cases i <;> simp [crossProdMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem crossProdMat_mulVec_self {R : Type*} [CommRing R] (a : Fin 3 → R) :
    crossProdMat a *ᵥ a = 0 := by
  rw [crossProdMat_mulVec, cross_self]

theorem conjTranspose_crossProdMat_realToComplex (a : Vec3R) :
    (crossProdMat (realToComplexVec a))ᴴ = -crossProdMat (realToComplexVec a) := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp [crossProdMat_def, realToComplexVec_apply]

theorem crossProdMat_mul_self_realToComplex (a : Vec3R) :
    -(crossProdMat (realToComplexVec a) * crossProdMat (realToComplexVec a)) =
      (normSqR a : ℂ) • (1 : Mat3C) -
        Matrix.vecMulVec (realToComplexVec a) (realToComplexVec a) := by
  ext i j
  rw [normSqR_eq_sum_sq, Matrix.neg_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [crossProdMat_def, realToComplexVec_apply] <;> ring

/-- Real normalized wave vector
$\bm a(\bm\theta) = (2 \sin(\theta_0/2)/\sqrt{q_0}, 2 \sin(\theta_1/2)/\sqrt{q_1},
2 \sin(\theta_2/2)/\sqrt{q_2})^T \in \mathbb{R}^3$. -/
noncomputable def lfaNormalizedWaveVec (τ : ℝ) (θ : Fin 3 → ℝ) : Vec3R :=
  fun j ↦ 2 * Real.sin (θ j / 2) / Real.sqrt (oneDimMassSymbol τ (θ j))

lemma lfaNormalizedWaveVec_def (τ : ℝ) (θ : Fin 3 → ℝ) :
    lfaNormalizedWaveVec τ θ =
      fun j ↦ 2 * Real.sin (θ j / 2) / Real.sqrt (oneDimMassSymbol τ (θ j)) := by rfl

@[simp, grind =] lemma lfaNormalizedWaveVec_apply (τ : ℝ) (θ : Fin 3 → ℝ) (j : Fin 3) :
    lfaNormalizedWaveVec τ θ j =
      2 * Real.sin (θ j / 2) / Real.sqrt (oneDimMassSymbol τ (θ j)) := by rfl

@[simp, grind =] lemma lfaNormalizedWaveVec_zero (τ : ℝ) :
    lfaNormalizedWaveVec τ 0 = 0 := by
  ext j; simp [lfaNormalizedWaveVec_apply]

theorem normSqR_lfaNormalizedWaveVec {τ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1)
    (θ : Fin 3 → ℝ) :
    normSqR (lfaNormalizedWaveVec τ θ) =
      ∑ j : Fin 3, 4 * Real.sin (θ j / 2) ^ 2 / oneDimMassSymbol τ (θ j) := by
  rw [normSqR_eq_sum_sq, Fin.sum_univ_three]
  simp only [lfaNormalizedWaveVec_apply]
  have hsq : ∀ j : Fin 3,
      (2 * Real.sin (θ j / 2) / Real.sqrt (oneDimMassSymbol τ (θ j))) ^ 2 =
        4 * Real.sin (θ j / 2) ^ 2 / oneDimMassSymbol τ (θ j) := fun j ↦ by
    have hq := (oneDimMassSymbol_pos hτ hτ1 (θ j)).le
    rw [div_pow, Real.sq_sqrt hq]; ring
  rw [hsq 0, hsq 1, hsq 2]

theorem normSqR_lfaNormalizedWaveVec_eq_mul_branchLambda {τ h : ℝ} (hτ : -1 / 2 < τ)
    (hτ1 : τ ≤ 1) (hh : h ≠ 0) (θ : Fin 3 → ℝ) :
    normSqR (lfaNormalizedWaveVec τ θ) = h ^ 2 * edgeSymbolBranchLambda τ h θ := by
  rw [normSqR_lfaNormalizedWaveVec hτ hτ1 θ, edgeSymbolBranchLambda_def, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hh), one_mul]

/-- Square root of the face-mass symbol $Q_f^{1/2} = \mathrm{diag}(\sqrt{q_0}, \sqrt{q_1},
\sqrt{q_2})$. -/
noncomputable def faceMassSqrt (τ : ℝ) (θ : Fin 3 → ℝ) : Mat3C :=
  Matrix.diagonal fun d : Fin 3 ↦ (Real.sqrt (oneDimMassSymbol τ (θ d)) : ℂ)

lemma faceMassSqrt_def (τ : ℝ) (θ : Fin 3 → ℝ) :
    faceMassSqrt τ θ =
      Matrix.diagonal fun d : Fin 3 ↦ (Real.sqrt (oneDimMassSymbol τ (θ d)) : ℂ) := by rfl

@[simp, grind =] lemma faceMassSqrt_apply_same (τ : ℝ) (θ : Fin 3 → ℝ) (d : Fin 3) :
    faceMassSqrt τ θ d d = (Real.sqrt (oneDimMassSymbol τ (θ d)) : ℂ) := by
  simp [faceMassSqrt_def]

/-- Square root of the dimensionless edge-mass symbol $D_e = Q_e^{1/2}$. -/
noncomputable def edgeMassDiagSqrt (τ : ℝ) (θ : Fin 3 → ℝ) : Mat3C :=
  Matrix.diagonal
    ![(Real.sqrt (oneDimMassSymbol τ (θ 1) * oneDimMassSymbol τ (θ 2)) : ℂ),
      (Real.sqrt (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 2)) : ℂ),
      (Real.sqrt (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 1)) : ℂ)]

lemma edgeMassDiagSqrt_def (τ : ℝ) (θ : Fin 3 → ℝ) :
    edgeMassDiagSqrt τ θ = Matrix.diagonal
      ![(Real.sqrt (oneDimMassSymbol τ (θ 1) * oneDimMassSymbol τ (θ 2)) : ℂ),
        (Real.sqrt (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 2)) : ℂ),
        (Real.sqrt (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 1)) : ℂ)] := by rfl

/-- Inverse square root of the dimensionless edge-mass symbol $D_e^{-1} = Q_e^{-1/2}$. -/
noncomputable def edgeMassDiagInvSqrt (τ : ℝ) (θ : Fin 3 → ℝ) : Mat3C :=
  Matrix.diagonal
    ![((Real.sqrt (oneDimMassSymbol τ (θ 1) * oneDimMassSymbol τ (θ 2)))⁻¹ : ℂ),
      ((Real.sqrt (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 2)))⁻¹ : ℂ),
      ((Real.sqrt (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 1)))⁻¹ : ℂ)]

lemma edgeMassDiagInvSqrt_def (τ : ℝ) (θ : Fin 3 → ℝ) :
    edgeMassDiagInvSqrt τ θ = Matrix.diagonal
      ![((Real.sqrt (oneDimMassSymbol τ (θ 1) * oneDimMassSymbol τ (θ 2)))⁻¹ : ℂ),
        ((Real.sqrt (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 2)))⁻¹ : ℂ),
        ((Real.sqrt (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 1)))⁻¹ : ℂ)] := by rfl

/-- Symmetrizing square root of the mass symbol $\widehat M_h^{1/2} = \sqrt{h^3} D_e$. -/
noncomputable def edgeMassSqrt (τ h : ℝ) (θ : Fin 3 → ℝ) : Mat3C :=
  (Real.sqrt (h ^ 3) : ℂ) • edgeMassDiagSqrt τ θ

lemma edgeMassSqrt_def (τ h : ℝ) (θ : Fin 3 → ℝ) :
    edgeMassSqrt τ h θ = (Real.sqrt (h ^ 3) : ℂ) • edgeMassDiagSqrt τ θ := by rfl

/-- Inverse symmetrizing square root $\widehat M_h^{-1/2} = (\sqrt{h^3})^{-1} D_e^{-1}$. -/
noncomputable def edgeMassInvSqrt (τ h : ℝ) (θ : Fin 3 → ℝ) : Mat3C :=
  ((Real.sqrt (h ^ 3))⁻¹ : ℂ) • edgeMassDiagInvSqrt τ θ

lemma edgeMassInvSqrt_def (τ h : ℝ) (θ : Fin 3 → ℝ) :
    edgeMassInvSqrt τ h θ = ((Real.sqrt (h ^ 3))⁻¹ : ℂ) • edgeMassDiagInvSqrt τ θ := by rfl

theorem faceMassSqrt_mul_self {τ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (θ : Fin 3 → ℝ) :
    faceMassSqrt τ θ * faceMassSqrt τ θ = faceMassSymbol τ θ := by
  rw [faceMassSqrt_def, faceMassSymbol_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hq := (oneDimMassSymbol_pos hτ hτ1 (θ i)).le
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt hq]
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem edgeMassDiagSqrt_mul_self {τ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (θ : Fin 3 → ℝ) :
    edgeMassDiagSqrt τ θ * edgeMassDiagSqrt τ θ = edgeMassSymbolDiag τ θ := by
  rw [edgeMassDiagSqrt_def, edgeMassSymbolDiag_def, Matrix.diagonal_mul_diagonal]
  have h0 := (oneDimMassSymbol_pos hτ hτ1 (θ 0)).le
  have h1 := (oneDimMassSymbol_pos hτ hτ1 (θ 1)).le
  have h2 := (oneDimMassSymbol_pos hτ hτ1 (θ 2)).le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg h1 h2),
      Real.mul_self_sqrt (mul_nonneg h0 h2), Real.mul_self_sqrt (mul_nonneg h0 h1)]

theorem edgeMassDiagSqrt_mul_inv {τ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (θ : Fin 3 → ℝ) :
    edgeMassDiagSqrt τ θ * edgeMassDiagInvSqrt τ θ = 1 := by
  rw [edgeMassDiagSqrt_def, edgeMassDiagInvSqrt_def, Matrix.diagonal_mul_diagonal]
  have h0 := oneDimMassSymbol_pos hτ hτ1 (θ 0)
  have h1 := oneDimMassSymbol_pos hτ hτ1 (θ 1)
  have h2 := oneDimMassSymbol_pos hτ hτ1 (θ 2)
  have hs12 : (Real.sqrt (oneDimMassSymbol τ (θ 1) * oneDimMassSymbol τ (θ 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos h1 h2)).ne'
  have hs02 : (Real.sqrt (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos h0 h2)).ne'
  have hs01 : (Real.sqrt (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 1)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos h0 h1)).ne'
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · simpa using mul_inv_cancel₀ hs12
    · simpa using mul_inv_cancel₀ hs02
    · simpa using mul_inv_cancel₀ hs01
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

theorem edgeMassDiagInvSqrt_mul_self {τ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (θ : Fin 3 → ℝ) :
    edgeMassDiagInvSqrt τ θ * edgeMassDiagSqrt τ θ = 1 := by
  rw [edgeMassDiagInvSqrt_def, edgeMassDiagSqrt_def, Matrix.diagonal_mul_diagonal]
  have h0 := oneDimMassSymbol_pos hτ hτ1 (θ 0)
  have h1 := oneDimMassSymbol_pos hτ hτ1 (θ 1)
  have h2 := oneDimMassSymbol_pos hτ hτ1 (θ 2)
  have hs12 : (Real.sqrt (oneDimMassSymbol τ (θ 1) * oneDimMassSymbol τ (θ 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos h1 h2)).ne'
  have hs02 : (Real.sqrt (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos h0 h2)).ne'
  have hs01 : (Real.sqrt (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 1)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos h0 h1)).ne'
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · simpa using inv_mul_cancel₀ hs12
    · simpa using inv_mul_cancel₀ hs02
    · simpa using inv_mul_cancel₀ hs01
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

theorem edgeMassSqrt_mul_self {τ h : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (hh : 0 ≤ h)
    (θ : Fin 3 → ℝ) :
    edgeMassSqrt τ h θ * edgeMassSqrt τ h θ = edgeMassSymbol τ h θ := by
  rw [edgeMassSqrt_def, edgeMassSymbol_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    edgeMassDiagSqrt_mul_self hτ hτ1 θ, ← Complex.ofReal_mul, Real.mul_self_sqrt (pow_nonneg hh 3),
    Complex.ofReal_pow]

theorem edgeMassSqrt_mul_inv {τ h : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (hh : 0 < h)
    (θ : Fin 3 → ℝ) :
    edgeMassSqrt τ h θ * edgeMassInvSqrt τ h θ = 1 := by
  have hs : Real.sqrt (h ^ 3) ≠ 0 := (Real.sqrt_pos.mpr (pow_pos hh 3)).ne'
  rw [edgeMassSqrt_def, edgeMassInvSqrt_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    edgeMassDiagSqrt_mul_inv hτ hτ1 θ, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs), one_smul]

theorem edgeMassInvSqrt_mul_self {τ h : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (hh : 0 < h)
    (θ : Fin 3 → ℝ) :
    edgeMassInvSqrt τ h θ * edgeMassSqrt τ h θ = 1 := by
  have hs : Real.sqrt (h ^ 3) ≠ 0 := (Real.sqrt_pos.mpr (pow_pos hh 3)).ne'
  rw [edgeMassInvSqrt_def, edgeMassSqrt_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    edgeMassDiagInvSqrt_mul_self hτ hτ1 θ, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs),
    one_smul]

theorem isHermitian_faceMassSqrt (τ : ℝ) (θ : Fin 3 → ℝ) : (faceMassSqrt τ θ).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j; rw [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [faceMassSqrt_def]

theorem isHermitian_edgeMassDiagSqrt (τ : ℝ) (θ : Fin 3 → ℝ) :
    (edgeMassDiagSqrt τ θ).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j; rw [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [edgeMassDiagSqrt_def]

theorem isHermitian_edgeMassDiagInvSqrt (τ : ℝ) (θ : Fin 3 → ℝ) :
    (edgeMassDiagInvSqrt τ θ).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j; rw [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [edgeMassDiagInvSqrt_def]

/-- Symmetrized curl factor $X = Q_f^{1/2} \widehat{\mathcal{C}}(\bm\theta) D_e^{-1}$. -/
noncomputable def symbolFactorX (τ : ℝ) (θ : Fin 3 → ℝ) : Mat3C :=
  faceMassSqrt τ θ * curlSymbolMatrix θ * edgeMassDiagInvSqrt τ θ

lemma symbolFactorX_def (τ : ℝ) (θ : Fin 3 → ℝ) :
    symbolFactorX τ θ = faceMassSqrt τ θ * curlSymbolMatrix θ * edgeMassDiagInvSqrt τ θ := by rfl

private lemma curl_div_diag_sqrt_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    (Real.sqrt a : ℂ) * curlSymbol t * ((Real.sqrt (a * b))⁻¹ : ℂ) =
      Complex.I * ((2 * Real.sin (t / 2) / Real.sqrt b : ℝ) : ℂ) := by
  have hsa : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  have hsb : (Real.sqrt b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb).ne'
  rw [Real.sqrt_mul ha.le, Complex.ofReal_mul, mul_inv, curlSymbol_def]
  push_cast
  field_simp [hsa, hsb]

private lemma diagonal_mul_mul_diagonal_apply {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing α] (d e : ι → α) (M : Matrix ι ι α) (i j : ι) :
    (Matrix.diagonal d * M * Matrix.diagonal e) i j = d i * M i j * e j := by
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]

/-- Entrywise identity $X = \mathrm{i} [\bm a]_\times$. -/
theorem symbolFactorX_eq_I_smul_crossProdMat {τ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1)
    (θ : Fin 3 → ℝ) :
    symbolFactorX τ θ =
      Complex.I • crossProdMat (realToComplexVec (lfaNormalizedWaveVec τ θ)) := by
  have h0 := oneDimMassSymbol_pos hτ hτ1 (θ 0)
  have h1 := oneDimMassSymbol_pos hτ hτ1 (θ 1)
  have h2 := oneDimMassSymbol_pos hτ hτ1 (θ 2)
  have p10 := curl_div_diag_sqrt_pair h0 h1 (θ 1)
  have p20 := curl_div_diag_sqrt_pair h0 h2 (θ 2)
  have p01 : (Real.sqrt (oneDimMassSymbol τ (θ 1)) : ℂ) * curlSymbol (θ 0) *
      ((Real.sqrt (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 1)))⁻¹ : ℂ) =
      Complex.I * ((2 * Real.sin (θ 0 / 2) / Real.sqrt (oneDimMassSymbol τ (θ 0)) : ℝ) : ℂ) := by
    rw [mul_comm (oneDimMassSymbol τ (θ 0))]; exact curl_div_diag_sqrt_pair h1 h0 (θ 0)
  have p21 := curl_div_diag_sqrt_pair h1 h2 (θ 2)
  have p02 : (Real.sqrt (oneDimMassSymbol τ (θ 2)) : ℂ) * curlSymbol (θ 0) *
      ((Real.sqrt (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 2)))⁻¹ : ℂ) =
      Complex.I * ((2 * Real.sin (θ 0 / 2) / Real.sqrt (oneDimMassSymbol τ (θ 0)) : ℝ) : ℂ) := by
    rw [mul_comm (oneDimMassSymbol τ (θ 0))]; exact curl_div_diag_sqrt_pair h2 h0 (θ 0)
  have p12 : (Real.sqrt (oneDimMassSymbol τ (θ 2)) : ℂ) * curlSymbol (θ 1) *
      ((Real.sqrt (oneDimMassSymbol τ (θ 1) * oneDimMassSymbol τ (θ 2)))⁻¹ : ℂ) =
      Complex.I * ((2 * Real.sin (θ 1 / 2) / Real.sqrt (oneDimMassSymbol τ (θ 1)) : ℝ) : ℂ) := by
    rw [mul_comm (oneDimMassSymbol τ (θ 1))]; exact curl_div_diag_sqrt_pair h2 h1 (θ 1)
  ext i j
  rw [symbolFactorX_def, faceMassSqrt_def, edgeMassDiagInvSqrt_def, diagonal_mul_mul_diagonal_apply,
    Matrix.smul_apply, smul_eq_mul, crossProdMat_def]
  fin_cases i <;> fin_cases j <;>
    simp [curlSymbolMatrix_def, realToComplexVec_apply, lfaNormalizedWaveVec_apply]
  · simpa using p20
  · simpa using p10
  · simpa using p21
  · simpa using p01
  · simpa using p12
  · simpa using p02

/-- Rank-one complement identity $X^* X = |\bm a|^2 I_3 - \bm a \bm a^T$. -/
theorem conjTranspose_symbolFactorX_mul_self {τ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1)
    (θ : Fin 3 → ℝ) :
    (symbolFactorX τ θ)ᴴ * symbolFactorX τ θ =
      (normSqR (lfaNormalizedWaveVec τ θ) : ℂ) • (1 : Mat3C) -
        Matrix.vecMulVec (realToComplexVec (lfaNormalizedWaveVec τ θ))
          (realToComplexVec (lfaNormalizedWaveVec τ θ)) := by
  rw [symbolFactorX_eq_I_smul_crossProdMat hτ hτ1 θ, Matrix.conjTranspose_smul,
    conjTranspose_crossProdMat_realToComplex, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.conj_I, neg_mul, show Complex.I * Complex.I = -1 from Complex.I_mul_I,
    neg_neg, one_smul, Matrix.neg_mul]
  exact crossProdMat_mul_self_realToComplex (lfaNormalizedWaveVec τ θ)

/-- Factorization $\widehat C_h(\bm\theta) = h D_e (X^* X) D_e$. -/
theorem edgeCurlCurlSymbol_eq_conj_X {τ h : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (θ : Fin 3 → ℝ) :
    edgeCurlCurlSymbol τ h θ =
      (h : ℂ) • (edgeMassDiagSqrt τ θ * ((symbolFactorX τ θ)ᴴ * symbolFactorX τ θ) *
        edgeMassDiagSqrt τ θ) := by
  have hQ : (faceMassSqrt τ θ)ᴴ * faceMassSqrt τ θ = faceMassSymbol τ θ := by
    rw [(isHermitian_faceMassSqrt τ θ).eq, faceMassSqrt_mul_self hτ hτ1 θ]
  have hD_left : edgeMassDiagSqrt τ θ * (edgeMassDiagInvSqrt τ θ)ᴴ = 1 := by
    rw [(isHermitian_edgeMassDiagInvSqrt τ θ).eq, edgeMassDiagSqrt_mul_inv hτ hτ1 θ]
  have hD_right : edgeMassDiagInvSqrt τ θ * edgeMassDiagSqrt τ θ = 1 :=
    edgeMassDiagInvSqrt_mul_self hτ hτ1 θ
  rw [edgeCurlCurlSymbol_def]
  congr 1
  calc (curlSymbolMatrix θ)ᴴ * faceMassSymbol τ θ * curlSymbolMatrix θ
      = (edgeMassDiagSqrt τ θ * (edgeMassDiagInvSqrt τ θ)ᴴ) * (curlSymbolMatrix θ)ᴴ *
          ((faceMassSqrt τ θ)ᴴ * faceMassSqrt τ θ) * curlSymbolMatrix θ *
          (edgeMassDiagInvSqrt τ θ * edgeMassDiagSqrt τ θ) := by
        rw [hD_left, Matrix.one_mul, hQ, hD_right, Matrix.mul_one]
    _ = edgeMassDiagSqrt τ θ * ((symbolFactorX τ θ)ᴴ * symbolFactorX τ θ) *
          edgeMassDiagSqrt τ θ := by
        rw [symbolFactorX_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]

/-- Similarity identity $\widehat M_h^{-1/2} \widehat C_h \widehat M_h^{-1/2} = h^{-2} X^* X$. -/
theorem edgeMassInvSqrt_mul_edgeCurlCurlSymbol_mul_edgeMassInvSqrt {τ h : ℝ} (hτ : -1 / 2 < τ)
    (hτ1 : τ ≤ 1) (hh : 0 < h) (θ : Fin 3 → ℝ) :
    edgeMassInvSqrt τ h θ * edgeCurlCurlSymbol τ h θ * edgeMassInvSqrt τ h θ =
      ((h ^ 2)⁻¹ : ℂ) • ((symbolFactorX τ θ)ᴴ * symbolFactorX τ θ) := by
  have hinv_sq : ((Real.sqrt (h ^ 3))⁻¹ : ℂ) * ((Real.sqrt (h ^ 3))⁻¹ : ℂ) * (h : ℂ) =
      ((h ^ 2)⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (pow_nonneg hh.le 3)]
    push_cast; field_simp [hh.ne']
  rw [edgeMassInvSqrt_def, edgeCurlCurlSymbol_eq_conj_X hτ hτ1 θ]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [edgeMassDiagSqrt_mul_inv hτ hτ1 θ, Matrix.mul_one, ← Matrix.mul_assoc,
    edgeMassDiagInvSqrt_mul_self hτ hτ1 θ, Matrix.one_mul]
  congr 1
  simpa [mul_assoc, mul_left_comm, mul_comm] using hinv_sq

end CrossProductFactor

/-! ### 2. Gradient and Transverse Maxwell Branches and Generalized Eigenbasis -/

section MaxwellBranches

/-- Product of the three 1D mass symbols along a frequency `θ`. -/
private noncomputable def massTripleProd (τ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 1) * oneDimMassSymbol τ (θ 2)

private lemma massTripleProd_pos {τ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (θ : Fin 3 → ℝ) :
    0 < massTripleProd τ θ :=
  mul_pos (mul_pos (oneDimMassSymbol_pos hτ hτ1 (θ 0)) (oneDimMassSymbol_pos hτ hτ1 (θ 1)))
    (oneDimMassSymbol_pos hτ hτ1 (θ 2))

private lemma edgeMassDiagSqrt_mulVec_curlSymbolVec {τ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1)
    (θ : Fin 3 → ℝ) :
    edgeMassDiagSqrt τ θ *ᵥ curlSymbolVec θ =
      (Complex.I * (Real.sqrt (massTripleProd τ θ) : ℂ)) •
        realToComplexVec (lfaNormalizedWaveVec τ θ) := by
  have h0 := (oneDimMassSymbol_pos hτ hτ1 (θ 0)).le
  have h1 := (oneDimMassSymbol_pos hτ hτ1 (θ 1)).le
  have h2 := (oneDimMassSymbol_pos hτ hτ1 (θ 2)).le
  have hs0 : Real.sqrt (oneDimMassSymbol τ (θ 0)) ≠ 0 :=
    (Real.sqrt_pos.mpr (oneDimMassSymbol_pos hτ hτ1 (θ 0))).ne'
  have hs1 : Real.sqrt (oneDimMassSymbol τ (θ 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (oneDimMassSymbol_pos hτ hτ1 (θ 1))).ne'
  have hs2 : Real.sqrt (oneDimMassSymbol τ (θ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (oneDimMassSymbol_pos hτ hτ1 (θ 2))).ne'
  have hsqrt_prod :
      Real.sqrt (massTripleProd τ θ) =
        Real.sqrt (oneDimMassSymbol τ (θ 0)) *
          Real.sqrt (oneDimMassSymbol τ (θ 1)) * Real.sqrt (oneDimMassSymbol τ (θ 2)) := by
    rw [massTripleProd, Real.sqrt_mul (mul_nonneg h0 h1), Real.sqrt_mul h0]
  ext j; fin_cases j
  · simp only [edgeMassDiagSqrt_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, curlSymbolVec_apply, curlSymbol_def, realToComplexVec_apply,
      lfaNormalizedWaveVec_apply, hsqrt_prod, Real.sqrt_mul h1]
    push_cast; field_simp [hs0]
  · simp only [edgeMassDiagSqrt_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, curlSymbolVec_apply, curlSymbol_def, realToComplexVec_apply,
      lfaNormalizedWaveVec_apply, hsqrt_prod, Real.sqrt_mul h0]
    push_cast; field_simp [hs1]
  · simp only [edgeMassDiagSqrt_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, curlSymbolVec_apply, curlSymbol_def, realToComplexVec_apply,
      lfaNormalizedWaveVec_apply, hsqrt_prod, Real.sqrt_mul h0]
    push_cast; field_simp [hs2]

/-- Discrete gradient nullspace: $\widehat C_h(\bm\theta) \bm\delta(\bm\theta) = 0$. -/
theorem edgeCurlCurlSymbol_mulVec_gradient (τ h : ℝ) (θ : Fin 3 → ℝ) :
    edgeCurlCurlSymbol τ h θ *ᵥ curlSymbolVec θ = 0 := by
  rw [edgeCurlCurlSymbol_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, curlSymbolMatrix_mulVec_curlSymbolVec, Matrix.mulVec_zero,
    Matrix.mulVec_zero, smul_zero]

/-- Discrete gradient generalized eigenvalue of $(\widehat A_h^\sigma, \widehat M_h)$:
$-(1 + \mathrm{i}\sigma) k_0^2$. -/
theorem edgeMaxwellSymbol_mulVec_gradient (τ h k₀ σ : ℝ) (θ : Fin 3 → ℝ) :
    edgeMaxwellSymbol τ h k₀ σ θ *ᵥ curlSymbolVec θ =
      (-((1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ))) •
        (edgeMassSymbol τ h θ *ᵥ curlSymbolVec θ) := by
  rw [edgeMaxwellSymbol_def, Matrix.sub_mulVec, edgeCurlCurlSymbol_mulVec_gradient,
    Matrix.smul_mulVec, zero_sub, neg_smul]

private lemma edgeMassSymbol_eq_hCube_mul_diagSqrt_sq {τ h : ℝ} (hτ : -1 / 2 < τ)
    (hτ1 : τ ≤ 1) (θ : Fin 3 → ℝ) :
    edgeMassSymbol τ h θ = (h ^ 3 : ℂ) • (edgeMassDiagSqrt τ θ * edgeMassDiagSqrt τ θ) := by
  rw [edgeMassSymbol_def, edgeMassDiagSqrt_mul_self hτ hτ1 θ]

private lemma star_dotProduct_edgeMassSymbol_mulVec {τ h : ℝ} (hτ : -1 / 2 < τ)
    (hτ1 : τ ≤ 1) (θ : Fin 3 → ℝ) (u v : Vec3C) :
    star u ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ v) =
      (h ^ 3 : ℂ) * (star (edgeMassDiagSqrt τ θ *ᵥ u) ⬝ᵥ (edgeMassDiagSqrt τ θ *ᵥ v)) := by
  rw [edgeMassSymbol_eq_hCube_mul_diagSqrt_sq hτ hτ1 θ, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
  congr 1
  calc star u ⬝ᵥ (edgeMassDiagSqrt τ θ *ᵥ (edgeMassDiagSqrt τ θ *ᵥ v))
      = (star u ᵥ* edgeMassDiagSqrt τ θ) ⬝ᵥ (edgeMassDiagSqrt τ θ *ᵥ v) := by
        rw [dotProduct_mulVec]
    _ = star ((edgeMassDiagSqrt τ θ)ᴴ *ᵥ u) ⬝ᵥ (edgeMassDiagSqrt τ θ *ᵥ v) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    _ = star (edgeMassDiagSqrt τ θ *ᵥ u) ⬝ᵥ (edgeMassDiagSqrt τ θ *ᵥ v) := by
        rw [(isHermitian_edgeMassDiagSqrt τ θ).eq]

private lemma star_curlSymbolVec_dotProduct_edgeMassSymbol_eq {τ h : ℝ} (hτ : -1 / 2 < τ)
    (hτ1 : τ ≤ 1) (θ : Fin 3 → ℝ) (v : Vec3C) :
    star (curlSymbolVec θ) ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ v) =
      (-Complex.I * (h ^ 3 : ℂ) * (Real.sqrt (massTripleProd τ θ) : ℂ)) *
        (realToComplexVec (lfaNormalizedWaveVec τ θ) ⬝ᵥ (edgeMassDiagSqrt τ θ *ᵥ v)) := by
  rw [star_dotProduct_edgeMassSymbol_mulVec hτ hτ1 θ,
    edgeMassDiagSqrt_mulVec_curlSymbolVec hτ hτ1 θ]
  have hstar_a : star (realToComplexVec (lfaNormalizedWaveVec τ θ)) =
      realToComplexVec (lfaNormalizedWaveVec τ θ) := by
    ext j; rw [Pi.star_apply, realToComplexVec_apply, Complex.star_def, Complex.conj_ofReal]
  rw [star_smul, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal,
    hstar_a, smul_dotProduct, smul_eq_mul]
  ring

/-- Characterization of the $\widehat M_h$-orthogonal complement of $\bm\delta(\bm\theta)$ in terms
of orthogonality to $\bm a(\bm\theta)$ after $D_e$-symmetrization. -/
theorem ortho_curlSymbolVec_edgeMassSymbol_iff {τ h : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1)
    (hh : 0 < h) (θ : Fin 3 → ℝ) (v : Vec3C) :
    star (curlSymbolVec θ) ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ v) = 0 ↔
      realToComplexVec (lfaNormalizedWaveVec τ θ) ⬝ᵥ (edgeMassDiagSqrt τ θ *ᵥ v) = 0 := by
  rw [star_curlSymbolVec_dotProduct_edgeMassSymbol_eq hτ hτ1 θ v]
  have hfac : (-Complex.I * (h ^ 3 : ℂ) * (Real.sqrt (massTripleProd τ θ) : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hh.ne'))) ?_
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (massTripleProd_pos hτ hτ1 θ)).ne'
  exact mul_eq_zero.trans (or_iff_right_of_imp fun h0 ↦ (hfac h0).elim)

private lemma mulVec_vecMulVec_eq {ι : Type*} [Fintype ι] (u v w : ι → ℂ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Generalized eigenvalue $\lambda_h(\bm\theta)$ of $(\widehat C_h, \widehat M_h)$ on every
transverse vector $v$ satisfying $\bm\delta(\bm\theta)^* \widehat M_h v = 0$. -/
theorem edgeCurlCurlSymbol_mulVec_transverse {τ h : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1)
    (hh : 0 < h) (θ : Fin 3 → ℝ) {v : Vec3C}
    (hv : star (curlSymbolVec θ) ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ v) = 0) :
    edgeCurlCurlSymbol τ h θ *ᵥ v =
      (edgeSymbolBranchLambda τ h θ : ℂ) • (edgeMassSymbol τ h θ *ᵥ v) := by
  let a := lfaNormalizedWaveVec τ θ
  let aC := realToComplexVec a
  have horth : aC ⬝ᵥ (edgeMassDiagSqrt τ θ *ᵥ v) = 0 :=
    (ortho_curlSymbolVec_edgeMassSymbol_iff hτ hτ1 hh θ v).mp hv
  have houter : Matrix.vecMulVec aC aC *ᵥ (edgeMassDiagSqrt τ θ *ᵥ v) = 0 := by
    rw [mulVec_vecMulVec_eq, horth, zero_smul]
  have hX : ((symbolFactorX τ θ)ᴴ * symbolFactorX τ θ) *ᵥ (edgeMassDiagSqrt τ θ *ᵥ v) =
      (normSqR a : ℂ) • (edgeMassDiagSqrt τ θ *ᵥ v) := by
    rw [conjTranspose_symbolFactorX_mul_self hτ hτ1 θ, Matrix.sub_mulVec, houter, sub_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [edgeCurlCurlSymbol_eq_conj_X hτ hτ1 θ, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hX, Matrix.mulVec_smul, smul_smul,
    show edgeMassSymbol τ h θ *ᵥ v =
        (h ^ 3 : ℂ) • (edgeMassDiagSqrt τ θ *ᵥ (edgeMassDiagSqrt τ θ *ᵥ v)) by
      rw [edgeMassSymbol_eq_hCube_mul_diagSqrt_sq hτ hτ1 θ, Matrix.smul_mulVec,
        Matrix.mulVec_mulVec],
    smul_smul, normSqR_lfaNormalizedWaveVec_eq_mul_branchLambda hτ hτ1 hh.ne' θ]
  congr 1
  push_cast
  field_simp [hh.ne']

/-- Transverse generalized eigenvalue $\lambda_h(\bm\theta) - (1 + \mathrm{i}\sigma) k_0^2$ of
$(\widehat A_h^\sigma, \widehat M_h)$ for any transverse vector $v$. -/
theorem edgeMaxwellSymbol_mulVec_transverse {τ h : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1)
    (hh : 0 < h) (k₀ σ : ℝ) (θ : Fin 3 → ℝ) {v : Vec3C}
    (hv : star (curlSymbolVec θ) ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ v) = 0) :
    edgeMaxwellSymbol τ h k₀ σ θ *ᵥ v =
      ((edgeSymbolBranchLambda τ h θ : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)) •
        (edgeMassSymbol τ h θ *ᵥ v) := by
  rw [edgeMaxwellSymbol_def, Matrix.sub_mulVec,
    edgeCurlCurlSymbol_mulVec_transverse hτ hτ1 hh θ hv, Matrix.smul_mulVec, ← sub_smul]

private lemma cross_stdBasis_succ_ne_zero {a : Vec3R} {k : Fin 3} (hk : a k ≠ 0) :
    a ⨯₃ stdBasisR (k + 1) ≠ 0 := by
  intro h0
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk_cases with rfl | rfl | rfl
  · have h2 := congr_fun h0 2
    rw [cross_apply] at h2
    exact hk (by simpa [stdBasisR_apply] using h2)
  · have h0' := congr_fun h0 0
    rw [cross_apply] at h0'
    exact hk (by simpa [stdBasisR_apply] using h0')
  · have h1 := congr_fun h0 1
    rw [cross_apply] at h1
    exact hk (by simpa [stdBasisR_apply] using h1)

private lemma cross_normSqR_of_dot_zero {a b : Vec3R} (hab : a ⬝ᵥ b = 0) :
    normSqR (a ⨯₃ b) = normSqR a * normSqR b := by
  rw [normSqR_def, normSqR_def, normSqR_def, cross_dot_cross, hab]
  ring

private lemma edgeMassDiagSqrt_mulVec_invSqrt {τ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1)
    (θ : Fin 3 → ℝ) (w : Vec3C) :
    edgeMassDiagSqrt τ θ *ᵥ (edgeMassDiagInvSqrt τ θ *ᵥ w) = w := by
  rw [Matrix.mulVec_mulVec, edgeMassDiagSqrt_mul_inv hτ hτ1 θ, Matrix.one_mulVec]

/-- Unconditional existence of an $\widehat M_h$-orthogonal generalized eigenbasis of
$(\widehat C_h(\bm\theta), \widehat M_h(\bm\theta))$ with nonnegative eigenvalues
$0, \lambda_h(\bm\theta), \lambda_h(\bm\theta)$ for every frequency $\bm\theta \in \mathbb{R}^3$
(including $\bm\theta = \bm 0$). -/
theorem exists_generalized_eigenbasis_edgeCurlCurlSymbol {τ h : ℝ} (hτ : -1 / 2 < τ)
    (hτ1 : τ ≤ 1) (hh : 0 < h) (θ : Fin 3 → ℝ) :
    ∃ (v : Module.Basis (Fin 3) ℂ Vec3C) (μ : Fin 3 → ℝ),
      μ = ![0, edgeSymbolBranchLambda τ h θ, edgeSymbolBranchLambda τ h θ] ∧
        (∀ i : Fin 3, 0 ≤ μ i) ∧
        (∀ i : Fin 3,
          edgeCurlCurlSymbol τ h θ *ᵥ v i = (μ i : ℂ) • (edgeMassSymbol τ h θ *ᵥ v i)) ∧
        (∀ i j : Fin 3, i ≠ j → star (v i) ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ v j) = 0) := by
  let a := lfaNormalizedWaveVec τ θ
  let μ : Fin 3 → ℝ := ![0, edgeSymbolBranchLambda τ h θ, edgeSymbolBranchLambda τ h θ]
  have hμ_nn : ∀ i : Fin 3, 0 ≤ μ i := fun i ↦ by
    fin_cases i
    · simp [μ]
    · exact edgeSymbolBranchLambda_nonneg hτ hτ1 h θ
    · exact edgeSymbolBranchLambda_nonneg hτ hτ1 h θ
  by_cases ha : a = 0
  · have hlam0 : edgeSymbolBranchLambda τ h θ = 0 := by
      have hsq := normSqR_lfaNormalizedWaveVec_eq_mul_branchLambda hτ hτ1 hh.ne' θ
      rw [show lfaNormalizedWaveVec τ θ = a from rfl, ha, normSqR_zero] at hsq
      exact ((mul_eq_zero.mp hsq.symm).resolve_left (pow_ne_zero 2 hh.ne'))
    have hX0 : symbolFactorX τ θ = 0 := by
      rw [symbolFactorX_eq_I_smul_crossProdMat hτ hτ1 θ,
        show lfaNormalizedWaveVec τ θ = a from rfl, ha, realToComplexVec_zero, crossProdMat_zero,
        smul_zero]
    have hC0 : edgeCurlCurlSymbol τ h θ = 0 := by
      rw [edgeCurlCurlSymbol_eq_conj_X hτ hτ1 θ, hX0]; simp
    refine ⟨Pi.basisFun ℂ (Fin 3), μ, rfl, hμ_nn, ?_, ?_⟩
    · intro i
      have hμi : μ i = 0 := by fin_cases i <;> simp [μ, hlam0]
      change edgeCurlCurlSymbol τ h θ *ᵥ Pi.basisFun ℂ (Fin 3) i =
        (μ i : ℂ) • (edgeMassSymbol τ h θ *ᵥ Pi.basisFun ℂ (Fin 3) i)
      rw [hC0, hμi, Matrix.zero_mulVec, Complex.ofReal_zero, zero_smul]
    · intro i j hij
      change star (Pi.basisFun ℂ (Fin 3) i) ⬝ᵥ
          (edgeMassSymbol τ h θ *ᵥ Pi.basisFun ℂ (Fin 3) j) = 0
      simp only [Pi.basisFun_apply, edgeMassSymbol_def, edgeMassSymbolDiag_def,
        Matrix.smul_mulVec, dotProduct, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | simp
  · have hex_k : ∃ k : Fin 3, a k ≠ 0 := by
      by_contra hnone; push Not at hnone
      exact ha (funext hnone)
    rcases hex_k with ⟨k, hk⟩
    let w₁ : Vec3R := a ⨯₃ stdBasisR (k + 1)
    let w₂ : Vec3R := a ⨯₃ w₁
    have hw₁_ne : w₁ ≠ 0 := cross_stdBasis_succ_ne_zero hk
    have ha_dot_w₁ : a ⬝ᵥ w₁ = 0 := dot_self_cross a (stdBasisR (k + 1))
    have hw₂_ne : w₂ ≠ 0 := by
      intro h0
      have hsq := congrArg normSqR h0
      rw [normSqR_zero, cross_normSqR_of_dot_zero ha_dot_w₁] at hsq
      exact (mul_pos (normSqR_pos ha) (normSqR_pos hw₁_ne)).ne' hsq
    have ha_dot_w₂ : a ⬝ᵥ w₂ = 0 := dot_self_cross a w₁
    have hw₁_dot_w₂ : w₁ ⬝ᵥ w₂ = 0 := dot_cross_self a w₁
    let bVec : Fin 3 → Vec3C :=
      ![curlSymbolVec θ,
        edgeMassDiagInvSqrt τ θ *ᵥ realToComplexVec w₁,
        edgeMassDiagInvSqrt τ θ *ᵥ realToComplexVec w₂]
    have hM_pd : (edgeMassSymbol τ h θ).PosDef := isPosDef_edgeMassSymbol hτ hτ1 hh θ
    have hc_ne : Complex.I * (Real.sqrt (massTripleProd τ θ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (massTripleProd_pos hτ hτ1 θ)).ne')
    have hb0_ne : bVec 0 ≠ 0 := by
      intro h0
      have hD : edgeMassDiagSqrt τ θ *ᵥ bVec 0 = 0 := by rw [h0, Matrix.mulVec_zero]
      change edgeMassDiagSqrt τ θ *ᵥ curlSymbolVec θ = 0 at hD
      rw [edgeMassDiagSqrt_mulVec_curlSymbolVec hτ hτ1 θ] at hD
      have haC : realToComplexVec a = 0 := (smul_eq_zero.mp hD).resolve_left hc_ne
      exact ha (by ext j; exact Complex.ofReal_injective (congr_fun haC j))
    have hb1_ne : bVec 1 ≠ 0 := by
      intro h0
      have hD : edgeMassDiagSqrt τ θ *ᵥ bVec 1 = 0 := by rw [h0, Matrix.mulVec_zero]
      change edgeMassDiagSqrt τ θ *ᵥ (edgeMassDiagInvSqrt τ θ *ᵥ realToComplexVec w₁) = 0 at hD
      rw [edgeMassDiagSqrt_mulVec_invSqrt hτ hτ1 θ] at hD
      exact hw₁_ne (by ext j; exact Complex.ofReal_injective (congr_fun hD j))
    have hb2_ne : bVec 2 ≠ 0 := by
      intro h0
      have hD : edgeMassDiagSqrt τ θ *ᵥ bVec 2 = 0 := by rw [h0, Matrix.mulVec_zero]
      change edgeMassDiagSqrt τ θ *ᵥ (edgeMassDiagInvSqrt τ θ *ᵥ realToComplexVec w₂) = 0 at hD
      rw [edgeMassDiagSqrt_mulVec_invSqrt hτ hτ1 θ] at hD
      exact hw₂_ne (by ext j; exact Complex.ofReal_injective (congr_fun hD j))
    have hb_ne : ∀ i : Fin 3, bVec i ≠ 0 := fun i ↦ by
      fin_cases i
      · exact hb0_ne
      · exact hb1_ne
      · exact hb2_ne
    have horth01 : star (bVec 0) ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ bVec 1) = 0 := by
      change star (curlSymbolVec θ) ⬝ᵥ
        (edgeMassSymbol τ h θ *ᵥ (edgeMassDiagInvSqrt τ θ *ᵥ realToComplexVec w₁)) = 0
      rw [ortho_curlSymbolVec_edgeMassSymbol_iff hτ hτ1 hh θ,
        edgeMassDiagSqrt_mulVec_invSqrt hτ hτ1 θ, realToComplexVec_dotProduct,
        show lfaNormalizedWaveVec τ θ = a from rfl, ha_dot_w₁, Complex.ofReal_zero]
    have horth02 : star (bVec 0) ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ bVec 2) = 0 := by
      change star (curlSymbolVec θ) ⬝ᵥ
        (edgeMassSymbol τ h θ *ᵥ (edgeMassDiagInvSqrt τ θ *ᵥ realToComplexVec w₂)) = 0
      rw [ortho_curlSymbolVec_edgeMassSymbol_iff hτ hτ1 hh θ,
        edgeMassDiagSqrt_mulVec_invSqrt hτ hτ1 θ, realToComplexVec_dotProduct,
        show lfaNormalizedWaveVec τ θ = a from rfl, ha_dot_w₂, Complex.ofReal_zero]
    have horth12 : star (bVec 1) ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ bVec 2) = 0 := by
      rw [star_dotProduct_edgeMassSymbol_mulVec hτ hτ1 θ]
      have hD1 : edgeMassDiagSqrt τ θ *ᵥ bVec 1 = realToComplexVec w₁ :=
        edgeMassDiagSqrt_mulVec_invSqrt hτ hτ1 θ _
      have hD2 : edgeMassDiagSqrt τ θ *ᵥ bVec 2 = realToComplexVec w₂ :=
        edgeMassDiagSqrt_mulVec_invSqrt hτ hτ1 θ _
      have hstar_w₁ : star (realToComplexVec w₁) = realToComplexVec w₁ := by
        ext j; rw [Pi.star_apply, realToComplexVec_apply, Complex.star_def, Complex.conj_ofReal]
      rw [hD1, hD2, hstar_w₁, realToComplexVec_dotProduct, hw₁_dot_w₂, Complex.ofReal_zero,
        mul_zero]
    have horth_symm : ∀ {x y : Vec3C},
        star x ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ y) = 0 →
        star y ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ x) = 0 := fun {x y} hxy ↦ by
      have hH := (isHermitian_edgeMassSymbol τ h θ).eq
      have hconj := congrArg star hxy
      rw [star_zero, star_dotProduct, star_star, star_mulVec, hH, ← dotProduct_mulVec] at hconj
      exact hconj
    have horth : ∀ i j : Fin 3, i ≠ j → star (bVec i) ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ bVec j) = 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp
      · exact (hij rfl).elim
      · exact horth01
      · exact horth02
      · exact horth_symm horth01
      · exact (hij rfl).elim
      · exact horth12
      · exact horth_symm horth02
      · exact horth_symm horth12
      · exact (hij rfl).elim
    have hli : LinearIndependent ℂ bVec := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hdot : star (bVec i) ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ (∑ j : Fin 3, g j • bVec j)) = 0 := by
        rw [hg, Matrix.mulVec_zero, dotProduct_zero]
      rw [Matrix.mulVec_sum, dotProduct_sum] at hdot
      simp_rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at hdot
      rw [Finset.sum_eq_single i] at hdot
      · have hpos := hM_pd.dotProduct_mulVec_pos (hb_ne i)
        have hnz : star (bVec i) ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ bVec i) ≠ 0 := by
          intro hzero; rw [hzero] at hpos; exact lt_irrefl (0 : ℂ) hpos
        exact (mul_eq_zero.mp hdot).resolve_right hnz
      · intro j _ hji; rw [horth i j hji.symm, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    classical
    let v : Module.Basis (Fin 3) ℂ Vec3C := basisOfPiSpaceOfLinearIndependent hli
    have hv_coe : ∀ i : Fin 3, v i = bVec i := fun i ↦ by
      dsimp only [v]; rw [coe_basisOfPiSpaceOfLinearIndependent]
    refine ⟨v, μ, rfl, hμ_nn, ?_, ?_⟩
    · intro i
      rw [hv_coe]
      fin_cases i
      · simp [μ, bVec, edgeCurlCurlSymbol_mulVec_gradient]
      · simpa [μ] using edgeCurlCurlSymbol_mulVec_transverse hτ hτ1 hh θ horth01
      · simpa [μ] using edgeCurlCurlSymbol_mulVec_transverse hτ hτ1 hh θ horth02
    · intro i j hij; rw [hv_coe i, hv_coe j]; exact horth i j hij

/-- **Single-level blended Maxwell symbol and generalized eigenbranches**: for every
$\tau \in (-1/2, 1]$, $h > 0$, $k_0, \sigma \in \mathbb{R}$, and $\bm\theta \in \mathbb{R}^3$,
$\widehat M_h(\bm\theta)$ is Hermitian positive definite, $\widehat C_h(\bm\theta)$ is Hermitian
positive semidefinite, the discrete gradient vector $\bm\delta(\bm\theta)$ has curl--curl
eigenvalue $0$ and shifted Maxwell eigenvalue $-(1 + \mathrm{i}\sigma)k_0^2$, every
$\widehat M_h$-orthogonal vector has curl--curl eigenvalue $\lambda_h(\bm\theta) \ge 0$ and
shifted Maxwell eigenvalue $\lambda_h(\bm\theta) - (1 + \mathrm{i}\sigma)k_0^2$, and
$(\widehat C_h(\bm\theta), \widehat M_h(\bm\theta))$ admits a complete $\widehat M_h$-orthogonal
generalized eigenbasis with eigenvalues $0, \lambda_h(\bm\theta), \lambda_h(\bm\theta)$. -/
theorem prop_lfa_edge_symbol {τ h : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (hh : 0 < h)
    (k₀ σ : ℝ) (θ : Fin 3 → ℝ) :
    (edgeMassSymbol τ h θ).PosDef ∧
      (edgeCurlCurlSymbol τ h θ).PosSemidef ∧
      0 ≤ edgeSymbolBranchLambda τ h θ ∧
      edgeCurlCurlSymbol τ h θ *ᵥ curlSymbolVec θ = 0 ∧
      edgeMaxwellSymbol τ h k₀ σ θ *ᵥ curlSymbolVec θ =
        (-((1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ))) •
          (edgeMassSymbol τ h θ *ᵥ curlSymbolVec θ) ∧
      (∀ v : Vec3C, star (curlSymbolVec θ) ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ v) = 0 →
        edgeCurlCurlSymbol τ h θ *ᵥ v =
          (edgeSymbolBranchLambda τ h θ : ℂ) • (edgeMassSymbol τ h θ *ᵥ v) ∧
        edgeMaxwellSymbol τ h k₀ σ θ *ᵥ v =
          ((edgeSymbolBranchLambda τ h θ : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)) •
            (edgeMassSymbol τ h θ *ᵥ v)) ∧
      ∃ (v : Module.Basis (Fin 3) ℂ Vec3C) (μ : Fin 3 → ℝ),
        μ = ![0, edgeSymbolBranchLambda τ h θ, edgeSymbolBranchLambda τ h θ] ∧
          (∀ i : Fin 3, 0 ≤ μ i) ∧
          (∀ i : Fin 3,
            edgeCurlCurlSymbol τ h θ *ᵥ v i = (μ i : ℂ) • (edgeMassSymbol τ h θ *ᵥ v i)) ∧
          (∀ i j : Fin 3, i ≠ j → star (v i) ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ v j) = 0) :=
  ⟨isPosDef_edgeMassSymbol hτ hτ1 hh θ,
    isPosSemidef_edgeCurlCurlSymbol hτ hτ1 hh.le θ,
    edgeSymbolBranchLambda_nonneg hτ hτ1 h θ,
    edgeCurlCurlSymbol_mulVec_gradient τ h θ,
    edgeMaxwellSymbol_mulVec_gradient τ h k₀ σ θ,
    fun _ hv ↦ ⟨edgeCurlCurlSymbol_mulVec_transverse hτ hτ1 hh θ hv,
      edgeMaxwellSymbol_mulVec_transverse hτ hτ1 hh k₀ σ θ hv⟩,
    exists_generalized_eigenbasis_edgeCurlCurlSymbol hτ hτ1 hh θ⟩

/-- Intended-domain witness for the single-level blended edge symbol (`τ = 1/2`, `h = 1`,
`N = 8`, `θ = (π/4, 0, 0)`): positive transverse branch `λ_h(θ) > 0`, nonzero curl-curl symbol,
exact gradient and transverse generalized eigenvectors, and matching periodic Fourier action on
`A_h`. -/
theorem exists_singleLevelLFA_witness :
    let θ : Fin 3 → ℝ := ![Real.pi / 4, 0, 0]
    let k₀ : ℝ := 2 * Real.pi / 8
    0 < edgeSymbolBranchLambda (1 / 2) 1 θ ∧
      edgeCurlCurlSymbol (1 / 2) 1 θ ≠ 0 ∧
      edgeCurlCurlSymbol (1 / 2) 1 θ *ᵥ curlSymbolVec θ = 0 ∧
      edgeMaxwellSymbol (1 / 2) 1 k₀ 0 θ *ᵥ realToComplexVec (stdBasisR 1) =
        ((edgeSymbolBranchLambda (1 / 2) 1 θ - k₀ ^ 2 : ℝ) : ℂ) •
          (edgeMassSymbol (1 / 2) 1 θ *ᵥ realToComplexVec (stdBasisR 1)) ∧
      periodicPhysicalMatrix 8 8 8 (1 / 2) 1 k₀ *ᵥ
          edgeFourierMode θ (realToComplexVec (stdBasisR 1)) =
        ((edgeSymbolBranchLambda (1 / 2) 1 θ - k₀ ^ 2 : ℝ) : ℂ) •
          (edgeFourierMode θ (edgeMassSymbol (1 / 2) 1 θ *ᵥ realToComplexVec (stdBasisR 1))) := by
  let θ : Fin 3 → ℝ := ![Real.pi / 4, 0, 0]
  let k₀ : ℝ := 2 * Real.pi / 8
  have hτ1 : (-1 / 2 : ℝ) < 1 / 2 := by norm_num
  have hτ2 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hτ_icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, hτ2⟩
  have hθ_fn : θ = fun k ↦ match k with
      | 0 => 2 * Real.pi * ((1 : ℤ) : ℝ) / ((8 : ℕ) : ℝ)
      | 1 => 2 * Real.pi * ((0 : ℤ) : ℝ) / ((8 : ℕ) : ℝ)
      | 2 => 2 * Real.pi * ((0 : ℤ) : ℝ) / ((8 : ℕ) : ℝ) := by
    ext k; fin_cases k <;> simp [θ]; ring
  have hθ_grid : IsPeriodicGridFreq 8 8 8 θ := by
    rw [hθ_fn]; exact isPeriodicGridFreq_of_int_mul 1 0 0
  have hsin_pos : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hlam_pos : 0 < edgeSymbolBranchLambda (1 / 2) 1 θ := by
    rw [edgeSymbolBranchLambda_def, one_pow, inv_one, one_mul, Fin.sum_univ_three]
    have hq0 := oneDimMassSymbol_pos hτ1 hτ2 (θ 0)
    have hterm0 : 0 < 4 * Real.sin (θ 0 / 2) ^ 2 / oneDimMassSymbol (1 / 2) (θ 0) := by
      have harg : θ 0 / 2 = Real.pi / 8 := by simp [θ]; ring
      rw [harg]
      exact div_pos (by positivity) hq0
    have hterm1 : 0 ≤ 4 * Real.sin (θ 1 / 2) ^ 2 / oneDimMassSymbol (1 / 2) (θ 1) :=
      div_nonneg (by positivity) (oneDimMassSymbol_pos hτ1 hτ2 (θ 1)).le
    have hterm2 : 0 ≤ 4 * Real.sin (θ 2 / 2) ^ 2 / oneDimMassSymbol (1 / 2) (θ 2) :=
      div_nonneg (by positivity) (oneDimMassSymbol_pos hτ1 hτ2 (θ 2)).le
    linarith
  have horth : star (curlSymbolVec θ) ⬝ᵥ
      (edgeMassSymbol (1 / 2) 1 θ *ᵥ realToComplexVec (stdBasisR 1)) = 0 := by
    have hθ1 : θ 1 = 0 := by simp [θ]
    have hθ2 : θ 2 = 0 := by simp [θ]
    simp [edgeMassSymbol_def, edgeMassSymbolDiag_def, Matrix.mulVec_diagonal, dotProduct,
      Fin.sum_univ_three, hθ1, hθ2, stdBasisR_apply]
  have htrans := edgeMaxwellSymbol_mulVec_transverse hτ1 hτ2 zero_lt_one k₀ 0 θ horth
  have htrans0 : edgeMaxwellSymbol (1 / 2) 1 k₀ 0 θ *ᵥ realToComplexVec (stdBasisR 1) =
      ((edgeSymbolBranchLambda (1 / 2) 1 θ - k₀ ^ 2 : ℝ) : ℂ) •
        (edgeMassSymbol (1 / 2) 1 θ *ᵥ realToComplexVec (stdBasisR 1)) := by
    rw [htrans, Complex.ofReal_sub, Complex.ofReal_pow]; simp
  have hC_trans := edgeCurlCurlSymbol_mulVec_transverse hτ1 hτ2 zero_lt_one θ horth
  have hC_ne : edgeCurlCurlSymbol (1 / 2) 1 θ ≠ 0 := by
    intro h0
    rw [h0, Matrix.zero_mulVec] at hC_trans
    have he1 : realToComplexVec (stdBasisR 1) ≠ 0 := by
      intro hz; have := congr_fun hz 1; simp [realToComplexVec_apply, stdBasisR_apply] at this
    have hM_pd := (isPosDef_edgeMassSymbol hτ1 hτ2 zero_lt_one θ).dotProduct_mulVec_pos he1
    have hM_ne : edgeMassSymbol (1 / 2) 1 θ *ᵥ realToComplexVec (stdBasisR 1) ≠ 0 := by
      intro hz; rw [hz, dotProduct_zero] at hM_pd; exact lt_irrefl (0 : ℂ) hM_pd
    have hlam0 : (edgeSymbolBranchLambda (1 / 2) 1 θ : ℂ) = 0 :=
      (smul_eq_zero.mp hC_trans.symm).resolve_right hM_ne
    exact hlam_pos.ne' (Complex.ofReal_eq_zero.mp hlam0)
  refine ⟨hlam_pos, hC_ne, edgeCurlCurlSymbol_mulVec_gradient (1 / 2) 1 θ, htrans0, ?_⟩
  rw [periodicPhysicalMatrix_mulVec_edgeFourierMode 8 8 8 hτ_icc zero_lt_one k₀ hθ_grid, htrans0]
  ext ⟨r, m₁, m₂, m₃⟩
  simp [edgeFourierMode_def, θ, k₀, mul_assoc]

end MaxwellBranches

end Papers.arxiv_2608_22903
