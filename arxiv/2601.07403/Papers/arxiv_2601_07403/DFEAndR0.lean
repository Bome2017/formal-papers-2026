module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2601_07403.JacobianAppendix

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Disease-Free Linearization, Characteristic Polynomial, and $\mathcal{R}_0$
(`arXiv:2601.07403`, Sections 3.1–3.2)

This module formalizes the linearized spectral analysis at the disease-free equilibrium $E_0$ and
the next-generation matrix computation of $\mathcal{R}_0$ from Sections 3.1 and 3.2 of
`arXiv:2601.07403`:

1. **DFE Jacobian**: explicit $14 \times 14$ matrix `dfeJacobian p` matching
   the block matrices $\mathcal{M}_{14 \times 7}$ and $\mathcal{N}_{14 \times 7}$ printed in
   Section 3.1, proved equal to `genericJacobian p p.dfe` and hence equal to the Fréchet derivative
   of `vectorField p` at `p.dfe`.
2. **Characteristic polynomial & Hurwitz spectrum (`\eqref{Eq:DFE_Poly}`)**: exact factorization
   $$\chi_{\mathcal{J}|_{E_0}}(\Sigma)
     = (\Sigma + \mu)^4 (\Sigma + \kappa)^2 (\Sigma + \nu + \mu)^2
       (\Sigma + \gamma + \mu + \delta)^2
       \bigl(\Sigma^2 + (\gamma + \kappa + \mu)\Sigma + \gamma\kappa + \kappa\mu
         - \alpha\beta\bigr)^2,$$
   the explicit real quadratic roots $\Sigma_{11:14}$ (`dfeQuadraticFactor_roots`), the complex
   Hurwitz characterization `Matrix.IsHurwitzStable` iff $\mathcal{R}_0 < 1$, and existence of a
   strictly positive real eigenvalue iff $\mathcal{R}_0 > 1$.
3. **Next-generation matrix & $\mathcal{R}_0$**: the $7 \times 7$ matrices
   `ngmF`, `ngmV`, and `ngmFVInv` on the infected subsystem $(I_1, I_2, I_{12}, I_{21}, V_1, V_2,
   V_{12})$, exact identity `ngmF p * (ngmV p)⁻¹ = ngmFVInv p`, characteristic polynomial
   $(X^4 - 2 A_1 A_2 X^2 + A_1^2 A_2^2) X^3$ (`\eqref{Eq:Eigen_R0}`), and spectral-radius identity
   `spectralRadius ℂ ((ngmFVInv p).map Complex.ofReal) = ENNReal.ofReal p.R0`.

Full nonlinear local asymptotic stability and Lyapunov instability of `p.dfe` on
`IsAdmissibleState` are proved in `DFEAsymptoticStability.lean` and `DFEInstability.lean`.

## Main declarations

- `Papers.arxiv_2601_07403.dfeJacobianRow`, `Papers.arxiv_2601_07403.dfeJacobian`,
  `Papers.arxiv_2601_07403.genericJacobian_dfe`,
  `Papers.arxiv_2601_07403.hasFDerivAt_vectorField_dfe`.
- `Papers.arxiv_2601_07403.dfeQuadraticFactor`, `Papers.arxiv_2601_07403.charpoly_dfeJacobian`,
  `Papers.arxiv_2601_07403.dfeQuadraticFactor_roots`,
  `Papers.arxiv_2601_07403.dfe_eigenvalues_neg_re_iff_R0_lt_one`,
  `Papers.arxiv_2601_07403.isHurwitzStable_dfeJacobian_iff`,
  `Papers.arxiv_2601_07403.dfe_exists_pos_real_eigenvalue_iff_one_lt_R0`.
- `Papers.arxiv_2601_07403.ngmF`, `Papers.arxiv_2601_07403.ngmV`,
  `Papers.arxiv_2601_07403.ngmFVInv`, `Papers.arxiv_2601_07403.ngmF_mul_inv_ngmV`,
  `Papers.arxiv_2601_07403.charpoly_ngmFVInv`,
  `Papers.arxiv_2601_07403.spectralRadius_ngmFVInv_eq_R0`.

## Source correspondence

Corresponds to `twostrainbg.tex`:
- Section `\label{Subsec:DFE}` (lines 438–495, `\eqref{Eq:DFE_Poly}`).
- Section `\label{Subsec:R0}` (lines 499–552, `\eqref{Eq:Eigen_R0}`).

## Formalization Notes

None in Sections 3.1–3.2.
-/

public section

namespace Papers.arxiv_2601_07403

open Matrix Polynomial
open scoped NNReal ENNReal

/-! ### Section 3.1: Linearization at the Disease-Free Equilibrium -/

/-- Row constructor for the $14 \times 14$ Jacobian matrix $\mathcal{J}|_{E_0}$ printed in
Section 3.1 (`twostrainbg.tex`, lines 446–480). -/
noncomputable def dfeJacobianRow (p : ModelParams) : Fin 14 → Fin 14 → ℝ
  | 0 => ![-p.μ, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      -(p.α * p.dfeS / p.dfeU), -(p.α * p.dfeS / p.dfeU), -(2 * p.α * p.dfeS / p.dfeU)]
  | 1 => ![0, -p.γbar, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      p.α * p.dfeS / p.dfeU, 0, p.α * p.dfeS / p.dfeU]
  | 2 => ![0, 0, -p.γbar, 0, 0, 0, 0, 0, 0, 0, 0,
      0, p.α * p.dfeS / p.dfeU, p.α * p.dfeS / p.dfeU]
  | 3 => ![0, p.γ, 0, -p.νbar, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4 => ![0, 0, p.γ, 0, -p.νbar, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5 => ![0, 0, 0, p.ν, 0, -p.μ, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => ![0, 0, 0, 0, p.ν, 0, -p.μ, 0, 0, 0, 0, 0, 0, 0]
  | 7 => ![0, 0, 0, 0, 0, 0, 0, -p.δbar, 0, 0, 0, 0, 0, 0]
  | 8 => ![0, 0, 0, 0, 0, 0, 0, 0, -p.δbar, 0, 0, 0, 0, 0]
  | 9 => ![0, 0, 0, 0, 0, 0, 0, p.γ, p.γ, -p.μ, 0, 0, 0, 0]
  | 10 => ![0, -(p.β * p.dfeU / p.dfeS), -(p.β * p.dfeU / p.dfeS), 0, 0, 0, 0,
      -(p.β * p.dfeU / p.dfeS), -(p.β * p.dfeU / p.dfeS), 0, -p.κ, 0, 0, 0]
  | 11 => ![0, p.β * p.dfeU / p.dfeS, 0, 0, 0, 0, 0,
      0, p.β * p.dfeU / p.dfeS, 0, 0, -p.κ, 0, 0]
  | 12 => ![0, 0, p.β * p.dfeU / p.dfeS, 0, 0, 0, 0,
      p.β * p.dfeU / p.dfeS, 0, 0, 0, 0, -p.κ, 0]
  | 13 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -p.κ]

/-- Explicit $14 \times 14$ Jacobian matrix $\mathcal{J}|_{E_0} = [\mathcal{M}\ \mathcal{N}]$ at
the disease-free equilibrium $E_0$ (`twostrainbg.tex`, lines 443–481). -/
noncomputable def dfeJacobian (p : ModelParams) : Matrix (Fin 14) (Fin 14) ℝ :=
  Matrix.of (dfeJacobianRow p)

/-- Definitional unfolding of `dfeJacobian`. -/
lemma dfeJacobian_def (p : ModelParams) :
    dfeJacobian p = Matrix.of (dfeJacobianRow p) := by rfl

@[simp]
lemma dfeJacobian_apply (p : ModelParams) (i j : Fin 14) :
    dfeJacobian p i j = dfeJacobianRow p i j := by rfl

@[simp] lemma dfeJacobianRow_0 (p : ModelParams) :
    dfeJacobianRow p 0 = ![-p.μ, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      -(p.α * p.dfeS / p.dfeU), -(p.α * p.dfeS / p.dfeU), -(2 * p.α * p.dfeS / p.dfeU)] := by
  rfl
@[simp] lemma dfeJacobianRow_1 (p : ModelParams) :
    dfeJacobianRow p 1 = ![0, -p.γbar, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      p.α * p.dfeS / p.dfeU, 0, p.α * p.dfeS / p.dfeU] := by rfl
@[simp] lemma dfeJacobianRow_2 (p : ModelParams) :
    dfeJacobianRow p 2 = ![0, 0, -p.γbar, 0, 0, 0, 0, 0, 0, 0, 0,
      0, p.α * p.dfeS / p.dfeU, p.α * p.dfeS / p.dfeU] := by rfl
@[simp] lemma dfeJacobianRow_3 (p : ModelParams) :
    dfeJacobianRow p 3 = ![0, p.γ, 0, -p.νbar, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by rfl
@[simp] lemma dfeJacobianRow_4 (p : ModelParams) :
    dfeJacobianRow p 4 = ![0, 0, p.γ, 0, -p.νbar, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by rfl
@[simp] lemma dfeJacobianRow_5 (p : ModelParams) :
    dfeJacobianRow p 5 = ![0, 0, 0, p.ν, 0, -p.μ, 0, 0, 0, 0, 0, 0, 0, 0] := by rfl
@[simp] lemma dfeJacobianRow_6 (p : ModelParams) :
    dfeJacobianRow p 6 = ![0, 0, 0, 0, p.ν, 0, -p.μ, 0, 0, 0, 0, 0, 0, 0] := by rfl
@[simp] lemma dfeJacobianRow_7 (p : ModelParams) :
    dfeJacobianRow p 7 = ![0, 0, 0, 0, 0, 0, 0, -p.δbar, 0, 0, 0, 0, 0, 0] := by rfl
@[simp] lemma dfeJacobianRow_8 (p : ModelParams) :
    dfeJacobianRow p 8 = ![0, 0, 0, 0, 0, 0, 0, 0, -p.δbar, 0, 0, 0, 0, 0] := by rfl
@[simp] lemma dfeJacobianRow_9 (p : ModelParams) :
    dfeJacobianRow p 9 = ![0, 0, 0, 0, 0, 0, 0, p.γ, p.γ, -p.μ, 0, 0, 0, 0] := by rfl
@[simp] lemma dfeJacobianRow_10 (p : ModelParams) :
    dfeJacobianRow p 10 = ![0, -(p.β * p.dfeU / p.dfeS), -(p.β * p.dfeU / p.dfeS), 0, 0, 0, 0,
      -(p.β * p.dfeU / p.dfeS), -(p.β * p.dfeU / p.dfeS), 0, -p.κ, 0, 0, 0] := by rfl
@[simp] lemma dfeJacobianRow_11 (p : ModelParams) :
    dfeJacobianRow p 11 = ![0, p.β * p.dfeU / p.dfeS, 0, 0, 0, 0, 0,
      0, p.β * p.dfeU / p.dfeS, 0, 0, -p.κ, 0, 0] := by rfl
@[simp] lemma dfeJacobianRow_12 (p : ModelParams) :
    dfeJacobianRow p 12 = ![0, 0, p.β * p.dfeU / p.dfeS, 0, 0, 0, 0,
      p.β * p.dfeU / p.dfeS, 0, 0, 0, 0, -p.κ, 0] := by rfl
@[simp] lemma dfeJacobianRow_13 (p : ModelParams) :
    dfeJacobianRow p 13 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -p.κ] := by rfl

/-- Evaluating `genericJacobian` at `p.dfe` recovers `dfeJacobian p` identically. -/
theorem genericJacobian_dfe (p : ModelParams) :
    genericJacobian p p.dfe = dfeJacobian p := by
  have hS : p.dfeS ≠ 0 := p.dfeS_pos.ne'
  have hU : p.dfeU ≠ 0 := p.dfeU_pos.ne'
  have hM : vectorPop p.dfe = p.dfeU := p.vectorPop_dfe
  have hN : humanPop p.dfe = p.dfeS := p.humanPop_dfe
  have hAV : jacAV p.dfe = 0 := by simp [jacAV_def]
  have hA1 : jacA1 p.dfe = 0 := by simp [jacA1_def]
  have hA2 : jacA2 p.dfe = 0 := by simp [jacA2_def]
  have hAU : jacAU p.dfe = p.dfeU / p.dfeU ^ 2 := by simp [jacAU_def, hM]
  have hAUV : jacAUV p.dfe = 2 * p.dfeU / p.dfeU ^ 2 := by simp [jacAUV_def, hM]
  have hAU1 : jacAU1 p.dfe = p.dfeU / p.dfeU ^ 2 := by simp [jacAU1_def, hM]
  have hAU2 : jacAU2 p.dfe = p.dfeU / p.dfeU ^ 2 := by simp [jacAU2_def, hM]
  have hAI : jacAI p.dfe = 0 := by simp [jacAI_def]
  have hAN : jacAN p.dfe = p.dfeS / p.dfeS ^ 2 := by simp [jacAN_def, hN]
  have hAI1 : jacAI1 p p.dfe = 0 := by simp [jacAI1_def]
  have hAI2 : jacAI2 p p.dfe = 0 := by simp [jacAI2_def]
  have hAUV1 : jacAUV1 p p.dfe = 0 := by simp [jacAUV1_def, hAI1, hAI2]
  have hAUV2 : jacAUV2 p p.dfe = 0 := by simp [jacAUV2_def, hAI1, hAI2]
  have hAVV : jacAVV p p.dfe = 0 := by simp [jacAVV_def, hAI1, hAI2]
  have hmulU : p.α * p.dfeS * (p.dfeU / p.dfeU ^ 2) = p.α * p.dfeS / p.dfeU := by
    field_simp [hU]
  have hmulU2 : p.α * p.dfeS * (2 * p.dfeU / p.dfeU ^ 2) = 2 * p.α * p.dfeS / p.dfeU := by
    field_simp [hU]
  have hmulS : p.β * p.dfeU * (p.dfeS / p.dfeS ^ 2) = p.β * p.dfeU / p.dfeS := by
    field_simp [hS]
  ext i j
  rw [genericJacobian_apply, dfeJacobian_apply]
  fin_cases i
  · change genericJacobianRow p p.dfe 0 j = dfeJacobianRow p 0 j
    rw [genericJacobianRow_0]; fin_cases j <;> simp [dfeJacobianRow, hAV, hAU, hAUV, hmulU, hmulU2]
  · change genericJacobianRow p p.dfe 1 j = dfeJacobianRow p 1 j
    rw [genericJacobianRow_1]; fin_cases j <;> simp [dfeJacobianRow, hA1, hAU2, hmulU]
  · change genericJacobianRow p p.dfe 2 j = dfeJacobianRow p 2 j
    rw [genericJacobianRow_2]; fin_cases j <;> simp [dfeJacobianRow, hA2, hAU1, hmulU]
  · change genericJacobianRow p p.dfe 3 j = dfeJacobianRow p 3 j
    rw [genericJacobianRow_3]; fin_cases j <;> simp [dfeJacobianRow]
  · change genericJacobianRow p p.dfe 4 j = dfeJacobianRow p 4 j
    rw [genericJacobianRow_4]; fin_cases j <;> simp [dfeJacobianRow]
  · change genericJacobianRow p p.dfe 5 j = dfeJacobianRow p 5 j
    rw [genericJacobianRow_5]; fin_cases j <;> simp [dfeJacobianRow, hA2, hAU1]
  · change genericJacobianRow p p.dfe 6 j = dfeJacobianRow p 6 j
    rw [genericJacobianRow_6]; fin_cases j <;> simp [dfeJacobianRow, hA1, hAU2]
  · change genericJacobianRow p p.dfe 7 j = dfeJacobianRow p 7 j
    rw [genericJacobianRow_7]; fin_cases j <;> simp [dfeJacobianRow, hA2, hAU1]
  · change genericJacobianRow p p.dfe 8 j = dfeJacobianRow p 8 j
    rw [genericJacobianRow_8]; fin_cases j <;> simp [dfeJacobianRow, hA1, hAU2]
  · change genericJacobianRow p p.dfe 9 j = dfeJacobianRow p 9 j
    rw [genericJacobianRow_9]; fin_cases j <;> simp [dfeJacobianRow]
  · change genericJacobianRow p p.dfe 10 j = dfeJacobianRow p 10 j
    rw [genericJacobianRow_10]; fin_cases j <;> simp [dfeJacobianRow, hAI, hAN, hmulS]
  · change genericJacobianRow p p.dfe 11 j = dfeJacobianRow p 11 j
    rw [genericJacobianRow_11]; fin_cases j <;> simp [dfeJacobianRow, hN, hAI1, hAI2, hAUV1]
  · change genericJacobianRow p p.dfe 12 j = dfeJacobianRow p 12 j
    rw [genericJacobianRow_12]; fin_cases j <;> simp [dfeJacobianRow, hN, hAI1, hAI2, hAUV2]
  · change genericJacobianRow p p.dfe 13 j = dfeJacobianRow p 13 j
    rw [genericJacobianRow_13]; fin_cases j <;> simp [dfeJacobianRow, hN, hAI1, hAI2, hAVV]

/-- The Fréchet derivative of `vectorField p` at `p.dfe` is `matrixToCLM (dfeJacobian p)`. -/
theorem hasFDerivAt_vectorField_dfe (p : ModelParams) :
    HasFDerivAt (vectorField p) (matrixToCLM (dfeJacobian p)) p.dfe := by
  have hN : humanPop p.dfe ≠ 0 := by rw [p.humanPop_dfe]; exact p.dfeS_pos.ne'
  have hM : vectorPop p.dfe ≠ 0 := by rw [p.vectorPop_dfe]; exact p.dfeU_pos.ne'
  simpa only [genericJacobianCLM_def, genericJacobian_dfe] using
    hasFDerivAt_vectorField_eq_genericJacobian p hN hM

/-! ### Block-triangular Characteristic Polynomial of `dfeJacobian` -/

/-- Quadratic factor $\Sigma^2 + (\gamma + \kappa + \mu)\Sigma + (\gamma\kappa + \kappa\mu -
\alpha\beta)$ governing primary strain-vector transmission (`\eqref{Eq:DFE_Poly}`). -/
noncomputable def dfeQuadraticFactor (p : ModelParams) : ℝ[X] :=
  X ^ 2 + C (p.γ + p.κ + p.μ) * X + C (p.γ * p.κ + p.κ * p.μ - p.α * p.β)

/-- Definitional unfolding of `dfeQuadraticFactor`. -/
lemma dfeQuadraticFactor_def (p : ModelParams) :
    dfeQuadraticFactor p =
      X ^ 2 + C (p.γ + p.κ + p.μ) * X + C (p.γ * p.κ + p.κ * p.μ - p.α * p.β) := by rfl

private def dfeBlockAssign : Fin 14 → Fin 12
  | 0 => 0 | 10 => 1 | 9 => 2 | 5 => 3 | 6 => 4 | 3 => 5 | 4 => 6
  | 1 => 7 | 11 => 7 | 2 => 8 | 12 => 8 | 7 => 9 | 8 => 10 | 13 => 11

private lemma dfeJacobian_blockTriangular (p : ModelParams) :
    BlockTriangular (dfeJacobian p) dfeBlockAssign := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | contradiction | simp [dfeJacobian, dfeJacobianRow]

private lemma charpoly_fin_one {R : Type*} [CommRing R] (M : Matrix (Fin 1) (Fin 1) R) :
    M.charpoly = X - C (M 0 0) := by
  have h : M = diagonal (fun _ ↦ M 0 0) := by ext i j; fin_cases i; fin_cases j; rfl
  rw [h, charpoly_diagonal]; simp

private def pairSubtypeEquiv {n : ℕ} (i₀ i₁ : Fin n) (hne : i₀ ≠ i₁) {α : Type*}
    (b : Fin n → α) (a : α) (hiff : ∀ i, b i = a ↔ i = i₀ ∨ i = i₁) :
    {i : Fin n // b i = a} ≃ Fin 2 where
  toFun x := if x.1 = i₀ then 0 else 1
  invFun k := if k = 0 then ⟨i₀, (hiff i₀).2 (Or.inl rfl)⟩ else ⟨i₁, (hiff i₁).2 (Or.inr rfl)⟩
  left_inv x := by
    rcases (hiff x.1).1 x.2 with h0 | h1
    · ext; simp [h0]
    · ext; simp [h1, hne.symm]
  right_inv k := by fin_cases k <;> simp [hne.symm]

private lemma charpoly_toSquareBlock_single (p : ModelParams) (k : Fin 12) (i₀ : Fin 14)
    (hiff : ∀ i : Fin 14, dfeBlockAssign i = k ↔ i = i₀) :
    ((dfeJacobian p).toSquareBlock dfeBlockAssign k).charpoly =
      X - C (dfeJacobian p i₀ i₀) := by
  let e : {i : Fin 14 // dfeBlockAssign i = k} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨i₀, (hiff i₀).2 rfl⟩
      left_inv := fun x ↦ Subtype.ext ((hiff x.1).1 x.2).symm
      right_inv := fun y ↦ Subsingleton.elim _ y }
  rw [← charpoly_reindex e, charpoly_fin_one]; rfl

private lemma charpoly_toSquareBlock_pair (p : ModelParams) (k : Fin 12) (i₀ i₁ : Fin 14)
    (hne : i₀ ≠ i₁) (hiff : ∀ i : Fin 14, dfeBlockAssign i = k ↔ i = i₀ ∨ i = i₁) :
    ((dfeJacobian p).toSquareBlock dfeBlockAssign k).charpoly =
      X ^ 2 - C (dfeJacobian p i₀ i₀ + dfeJacobian p i₁ i₁) * X +
        C (dfeJacobian p i₀ i₀ * dfeJacobian p i₁ i₁ -
          dfeJacobian p i₀ i₁ * dfeJacobian p i₁ i₀) := by
  let e := pairSubtypeEquiv i₀ i₁ hne dfeBlockAssign k hiff
  rw [← charpoly_reindex e, charpoly_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, reindex_apply, submatrix_apply,
    e, pairSubtypeEquiv]
  dsimp; simp only [Matrix.toSquareBlock_def, Matrix.of_apply, dfeJacobian_apply,
    map_add, map_sub, map_mul]

/-- **Characteristic polynomial of $\mathcal{J}|_{E_0}$ (`Subsec:DFE`, `\eqref{Eq:DFE_Poly}`)**:
the characteristic polynomial of `dfeJacobian p` factors into ten linear factors corresponding to
$-\mu$ (multiplicity 4), $-\kappa$ (multiplicity 2), $-(\nu + \mu)$ (multiplicity 2), and
$-(\gamma + \mu + \delta)$ (multiplicity 2), together with the square of `dfeQuadraticFactor p`. -/
theorem charpoly_dfeJacobian (p : ModelParams) :
    (dfeJacobian p).charpoly =
      (X + C p.μ) ^ 4 * (X + C p.κ) ^ 2 * (X + C p.νbar) ^ 2 * (X + C p.δbar) ^ 2 *
        (dfeQuadraticFactor p) ^ 2 := by
  rw [(dfeJacobian_blockTriangular p).charpoly]
  have himg : Finset.image dfeBlockAssign Finset.univ = (Finset.univ : Finset (Fin 12)) := by
    decide
  rw [himg, Finset.prod_eq_multiset_prod, show (Finset.univ : Finset (Fin 12)).val =
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} from rfl]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton]
  have hs := fun k i₀ h ↦ charpoly_toSquareBlock_single p k i₀ h
  have hp := fun k i₀ i₁ hn h ↦ charpoly_toSquareBlock_pair p k i₀ i₁ hn h
  rw [hs 0 0 (by intro i; fin_cases i <;> decide),
    hs 1 10 (by intro i; fin_cases i <;> decide),
    hs 2 9 (by intro i; fin_cases i <;> decide),
    hs 3 5 (by intro i; fin_cases i <;> decide),
    hs 4 6 (by intro i; fin_cases i <;> decide),
    hs 5 3 (by intro i; fin_cases i <;> decide),
    hs 6 4 (by intro i; fin_cases i <;> decide),
    hp 7 1 11 (by decide) (by intro i; fin_cases i <;> decide),
    hp 8 2 12 (by decide) (by intro i; fin_cases i <;> decide),
    hs 9 7 (by intro i; fin_cases i <;> decide),
    hs 10 8 (by intro i; fin_cases i <;> decide),
    hs 11 13 (by intro i; fin_cases i <;> decide)]
  have hcancel : (p.α * p.dfeS / p.dfeU) * (p.β * p.dfeU / p.dfeS) = p.α * p.β := by
    field_simp [p.dfeS_pos.ne', p.dfeU_pos.ne']
  simp only [dfeJacobian_apply, dfeJacobianRow, dfeQuadraticFactor]
  dsimp
  rw [hcancel]
  simp only [map_neg, sub_neg_eq_add]
  have hq : X ^ 2 - C (-p.γ - p.μ + -p.κ) * X + C ((-p.γ - p.μ) * -p.κ - p.α * p.β) =
      X ^ 2 + C (p.γ + p.κ + p.μ) * X + C (p.γ * p.κ + p.κ * p.μ - p.α * p.β) := by
    ext n; simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> ring
  have hq' : -((p.γ + p.μ) + p.κ) = -p.γ - p.μ + -p.κ := by ring
  have hq'' : -(p.γ + p.μ) * -p.κ - p.α * p.β = (-p.γ - p.μ) * -p.κ - p.α * p.β := by ring
  simp only [← neg_add, hq', hq'', hq]
  ring

/-- **Explicit roots $\Sigma_{11:14}$ of `dfeQuadraticFactor` (`\eqref{Eq:DFE_Poly}`, line 485)**:
the discriminant $(\gamma + \kappa + \mu)^2 - 4(\gamma\kappa + \kappa\mu - \alpha\beta) =
(\gamma + \mu - \kappa)^2 + 4\alpha\beta$ is strictly positive, and a real number $r$ is a root
of `dfeQuadraticFactor p` if and only if
$r = -\frac{1}{2}\bigl((\gamma + \kappa + \mu) \pm \sqrt{(\gamma + \kappa + \mu)^2 -
4(\gamma\kappa + \kappa\mu - \alpha\beta)}\bigr)$. -/
theorem dfeQuadraticFactor_roots (p : ModelParams) :
    0 < (p.γ + p.κ + p.μ) ^ 2 - 4 * (p.γ * p.κ + p.κ * p.μ - p.α * p.β) ∧
    ∀ r : ℝ, (dfeQuadraticFactor p).IsRoot r ↔
      r = -(1 / 2 : ℝ) * ((p.γ + p.κ + p.μ) -
        Real.sqrt ((p.γ + p.κ + p.μ) ^ 2 - 4 * (p.γ * p.κ + p.κ * p.μ - p.α * p.β))) ∨
      r = -(1 / 2 : ℝ) * ((p.γ + p.κ + p.μ) +
        Real.sqrt ((p.γ + p.κ + p.μ) ^ 2 - 4 * (p.γ * p.κ + p.κ * p.μ - p.α * p.β))) := by
  let b := p.γ + p.κ + p.μ
  let c := p.γ * p.κ + p.κ * p.μ - p.α * p.β
  have hdisc_eq : b ^ 2 - 4 * c = (p.γ + p.μ - p.κ) ^ 2 + 4 * p.α * p.β := by
    dsimp [b, c]; ring
  have hdisc_pos : 0 < b ^ 2 - 4 * c := by
    rw [hdisc_eq]
    have h1 := sq_nonneg (p.γ + p.μ - p.κ)
    have h2 := mul_pos p.α_pos p.β_pos
    linarith
  refine ⟨hdisc_pos, fun r ↦ ?_⟩
  let s := Real.sqrt (b ^ 2 - 4 * c)
  have hs : s ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc_pos.le
  rw [Polynomial.IsRoot.def, dfeQuadraticFactor_def]
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
  have hfac : 4 * (r ^ 2 + b * r + c) = (2 * r + b - s) * (2 * r + b + s) := by
    have h1 : (2 * r + b - s) * (2 * r + b + s) = (2 * r + b) ^ 2 - s ^ 2 := by ring
    rw [h1, hs]
    dsimp [b, c]
    ring
  have hroot_iff : r ^ 2 + b * r + c = 0 ↔ (2 * r + b - s) * (2 * r + b + s) = 0 := by
    constructor <;> intro h <;> linarith
  rw [hroot_iff, mul_eq_zero]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-- **Spectral Hurwitz characterization of `dfeJacobian` (`Subsec:DFE`)**:
Every complex eigenvalue of `dfeJacobian p` has strictly negative real part if and only if
`p.R0 < 1`. -/
theorem dfe_eigenvalues_neg_re_iff_R0_lt_one (p : ModelParams) :
    (∀ z ∈ spectrum ℂ ((dfeJacobian p).map Complex.ofReal), z.re < 0) ↔ p.R0 < 1 := by
  have hb : 0 < p.γ + p.κ + p.μ := add_pos (add_pos p.γ_pos p.κ_pos) p.μ_pos
  have halg : (algebraMap ℝ ℂ : ℝ → ℂ) = Complex.ofReal := by
    ext r; simp
  have hchar : ∀ z : ℂ,
      z ∈ spectrum ℂ ((dfeJacobian p).map Complex.ofReal) ↔
        z = (-p.μ : ℝ) ∨ z = (-p.κ : ℝ) ∨ z = (-p.νbar : ℝ) ∨ z = (-p.δbar : ℝ) ∨
          z ^ 2 + ((p.γ + p.κ + p.μ : ℝ) : ℂ) * z +
            ((p.γ * p.κ + p.κ * p.μ - p.α * p.β : ℝ) : ℂ) = 0 := by
    intro z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def]
    have hmap : ((dfeJacobian p).map Complex.ofReal).charpoly =
        (dfeJacobian p).charpoly.map (algebraMap ℝ ℂ) := by
      rw [← halg, charpoly_map]
    rw [hmap, eval_map, ← aeval_def, charpoly_dfeJacobian]
    simp only [dfeQuadraticFactor, map_mul, map_pow, map_add, aeval_X, aeval_C, halg]
    have hcast : ((p.γ : ℂ) + (p.κ : ℂ) + (p.μ : ℂ)) = ((p.γ + p.κ + p.μ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast]
    let Q : ℂ := z ^ 2 + ((p.γ + p.κ + p.μ : ℝ) : ℂ) * z +
      ((p.γ * p.κ + p.κ * p.μ - p.α * p.β : ℝ) : ℂ)
    change (z + (p.μ : ℂ)) ^ 4 * (z + (p.κ : ℂ)) ^ 2 * (z + (p.νbar : ℂ)) ^ 2 *
        (z + (p.δbar : ℂ)) ^ 2 * Q ^ 2 = 0 ↔
      z = (-p.μ : ℝ) ∨ z = (-p.κ : ℝ) ∨ z = (-p.νbar : ℝ) ∨ z = (-p.δbar : ℝ) ∨ Q = 0
    simp only [mul_eq_zero, pow_eq_zero_iff, Ne, OfNat.ofNat_ne_zero, not_false_eq_true]
    have hlin : ∀ r : ℝ, z + (r : ℂ) = 0 ↔ z = (-r : ℝ) := fun r ↦ by
      rw [Complex.ofReal_neg, add_eq_zero_iff_eq_neg]
    rw [hlin p.μ, hlin p.κ, hlin p.νbar, hlin p.δbar]
    simp only [or_assoc]
  have hquad := ODE.forall_re_neg_of_quadratic_iff
    (p.γ + p.κ + p.μ) (p.γ * p.κ + p.κ * p.μ - p.α * p.β)
  have hc_iff :
      (0 < p.γ + p.κ + p.μ ∧ 0 < p.γ * p.κ + p.κ * p.μ - p.α * p.β) ↔ p.R0 < 1 := by
    rw [p.R0_lt_one_iff, p.γbar_def]
    exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨hb, by linarith⟩⟩
  rw [← hc_iff, ← hquad]
  constructor
  · intro hall z hz
    exact hall z ((hchar z).2 (Or.inr (Or.inr (Or.inr (Or.inr hz)))))
  · intro hq z hz
    rcases (hchar z).1 hz with rfl | rfl | rfl | rfl | hqz
    · simp only [Complex.ofReal_re, neg_lt_zero]; exact p.μ_pos
    · simp only [Complex.ofReal_re, neg_lt_zero]; exact p.κ_pos
    · simp only [Complex.ofReal_re, neg_lt_zero]; exact p.νbar_pos
    · simp only [Complex.ofReal_re, neg_lt_zero]; exact p.δbar_pos
    · exact hq z hqz

/-- **Hurwitz stability of `dfeJacobian` (`Subsec:DFE`)**:
`dfeJacobian p` is `Matrix.IsHurwitzStable` if and only if `p.R0 < 1`. -/
theorem isHurwitzStable_dfeJacobian_iff (p : ModelParams) :
    Matrix.IsHurwitzStable (dfeJacobian p) ↔ p.R0 < 1 := by
  rw [Matrix.isHurwitzStable_iff, ← dfe_eigenvalues_neg_re_iff_R0_lt_one]
  have halg : (algebraMap ℝ ℂ : ℝ → ℂ) = Complex.ofReal := by ext r; simp
  have hspec : ∀ z : ℂ, z ∈ spectrum ℂ ((dfeJacobian p).map Complex.ofReal) ↔
      aeval z (dfeJacobian p).charpoly = 0 := fun z ↦ by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      show ((dfeJacobian p).map Complex.ofReal).charpoly =
        (dfeJacobian p).charpoly.map (algebraMap ℝ ℂ) by rw [← halg, charpoly_map],
      eval_map, ← aeval_def]
  exact ⟨fun h z hz ↦ h z ((hspec z).1 hz), fun h z hz ↦ h z ((hspec z).2 hz)⟩

/-- **Positive real eigenvalue criterion at $E_0$ (`\eqref{Eq:DFE_Poly}`, lines 491–494)**:
`dfeJacobian p` admits a strictly positive real eigenvalue if and only if `1 < p.R0`. -/
theorem dfe_exists_pos_real_eigenvalue_iff_one_lt_R0 (p : ModelParams) :
    (∃ r ∈ spectrum ℝ (dfeJacobian p), 0 < r) ↔ 1 < p.R0 := by
  have hchar : ∀ r : ℝ, r ∈ spectrum ℝ (dfeJacobian p) ↔
      r = -p.μ ∨ r = -p.κ ∨ r = -p.νbar ∨ r = -p.δbar ∨
        r ^ 2 + (p.γ + p.κ + p.μ) * r + (p.γ * p.κ + p.κ * p.μ - p.α * p.β) = 0 := by
    intro r
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, charpoly_dfeJacobian]
    simp only [dfeQuadraticFactor, eval_mul, eval_pow, eval_add, eval_X, eval_C]
    let Q : ℝ := r ^ 2 + (p.γ + p.κ + p.μ) * r + (p.γ * p.κ + p.κ * p.μ - p.α * p.β)
    change (r + p.μ) ^ 4 * (r + p.κ) ^ 2 * (r + p.νbar) ^ 2 * (r + p.δbar) ^ 2 * Q ^ 2 = 0 ↔
      r = -p.μ ∨ r = -p.κ ∨ r = -p.νbar ∨ r = -p.δbar ∨ Q = 0
    simp only [mul_eq_zero, pow_eq_zero_iff, Ne, OfNat.ofNat_ne_zero, not_false_eq_true]
    have hlin : ∀ c : ℝ, r + c = 0 ↔ r = -c := fun c ↦ add_eq_zero_iff_eq_neg
    rw [hlin p.μ, hlin p.κ, hlin p.νbar, hlin p.δbar]
    simp only [or_assoc]
  rw [p.one_lt_R0_iff, p.γbar_def]
  constructor
  · rintro ⟨r, hr_mem, hr_pos⟩
    rcases (hchar r).1 hr_mem with rfl | rfl | rfl | rfl | hq
    · linarith [p.μ_pos]
    · linarith [p.κ_pos]
    · linarith [p.νbar_pos]
    · linarith [p.δbar_pos]
    · have hb : 0 < (p.γ + p.κ + p.μ) * r :=
        mul_pos (add_pos (add_pos p.γ_pos p.κ_pos) p.μ_pos) hr_pos
      nlinarith [sq_pos_of_pos hr_pos]
  · intro hgt
    let b := p.γ + p.κ + p.μ
    let c := p.γ * p.κ + p.κ * p.μ - p.α * p.β
    have hb : 0 < b := add_pos (add_pos p.γ_pos p.κ_pos) p.μ_pos
    have hc : c < 0 := by dsimp [c]; linarith
    let r := (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2
    have hdisc : b ^ 2 < b ^ 2 - 4 * c := by linarith
    have hsqrt : b < Real.sqrt (b ^ 2 - 4 * c) := by
      calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb.le).symm
        _ < Real.sqrt (b ^ 2 - 4 * c) := Real.sqrt_lt_sqrt (sq_nonneg b) hdisc
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_eq : r ^ 2 + b * r + c = 0 := by
      have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c :=
        Real.sq_sqrt (by nlinarith)
      dsimp [r]
      nlinarith [hsq]
    exact ⟨r, (hchar r).2 (Or.inr (Or.inr (Or.inr (Or.inr hr_eq)))), hr_pos⟩

/-! ### Section 3.2: Next-Generation Matrix Method and $\mathcal{R}_0$ -/

/-- Row constructor for the $7 \times 7$ new-infection matrix $F$ on infected compartments
$(I_1, I_2, I_{12}, I_{21}, V_1, V_2, V_{12})$ (`twostrainbg.tex`, lines 503–513). -/
noncomputable def ngmFRow (p : ModelParams) : Fin 7 → Fin 7 → ℝ
  | 0 => ![0, 0, 0, 0, p.α * p.dfeS / p.dfeU, 0, p.α * p.dfeS / p.dfeU]
  | 1 => ![0, 0, 0, 0, 0, p.α * p.dfeS / p.dfeU, p.α * p.dfeS / p.dfeU]
  | 2 => ![0, 0, 0, 0, 0, 0, 0]
  | 3 => ![0, 0, 0, 0, 0, 0, 0]
  | 4 => ![p.β * p.dfeU / p.dfeS, 0, 0, p.β * p.dfeU / p.dfeS, 0, 0, 0]
  | 5 => ![0, p.β * p.dfeU / p.dfeS, p.β * p.dfeU / p.dfeS, 0, 0, 0, 0]
  | 6 => ![0, 0, 0, 0, 0, 0, 0]

@[simp] lemma ngmFRow_0 (p : ModelParams) :
    ngmFRow p 0 = ![0, 0, 0, 0, p.α * p.dfeS / p.dfeU, 0, p.α * p.dfeS / p.dfeU] := by rfl
@[simp] lemma ngmFRow_1 (p : ModelParams) :
    ngmFRow p 1 = ![0, 0, 0, 0, 0, p.α * p.dfeS / p.dfeU, p.α * p.dfeS / p.dfeU] := by rfl
@[simp] lemma ngmFRow_2 (p : ModelParams) : ngmFRow p 2 = ![0, 0, 0, 0, 0, 0, 0] := by rfl
@[simp] lemma ngmFRow_3 (p : ModelParams) : ngmFRow p 3 = ![0, 0, 0, 0, 0, 0, 0] := by rfl
@[simp] lemma ngmFRow_4 (p : ModelParams) :
    ngmFRow p 4 = ![p.β * p.dfeU / p.dfeS, 0, 0, p.β * p.dfeU / p.dfeS, 0, 0, 0] := by rfl
@[simp] lemma ngmFRow_5 (p : ModelParams) :
    ngmFRow p 5 = ![0, p.β * p.dfeU / p.dfeS, p.β * p.dfeU / p.dfeS, 0, 0, 0, 0] := by rfl
@[simp] lemma ngmFRow_6 (p : ModelParams) : ngmFRow p 6 = ![0, 0, 0, 0, 0, 0, 0] := by rfl

/-- $7 \times 7$ new-infection matrix $F$ at $E_0$. -/
noncomputable def ngmF (p : ModelParams) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of (ngmFRow p)

/-- Definitional unfolding of `ngmF`. -/
lemma ngmF_def (p : ModelParams) : ngmF p = Matrix.of (ngmFRow p) := by rfl

@[simp]
lemma ngmF_apply (p : ModelParams) (i j : Fin 7) : ngmF p i j = ngmFRow p i j := by rfl

/-- Diagonal entries of the $7 \times 7$ transition matrix $V$ at $E_0$. -/
def ngmVDiag (p : ModelParams) : Fin 7 → ℝ :=
  ![p.γbar, p.γbar, p.δbar, p.δbar, p.κ, p.κ, p.κ]

/-- Definitional unfolding of `ngmVDiag`. -/
lemma ngmVDiag_def (p : ModelParams) :
    ngmVDiag p = ![p.γbar, p.γbar, p.δbar, p.δbar, p.κ, p.κ, p.κ] := by rfl

/-- $7 \times 7$ transition matrix $V = -\mathcal{V}$ at $E_0$
(`twostrainbg.tex`, lines 514–524). -/
def ngmV (p : ModelParams) : Matrix (Fin 7) (Fin 7) ℝ :=
  diagonal (ngmVDiag p)

/-- Definitional unfolding of `ngmV`. -/
lemma ngmV_def (p : ModelParams) : ngmV p = diagonal (ngmVDiag p) := by rfl

@[simp]
lemma ngmV_apply (p : ModelParams) (i j : Fin 7) :
    ngmV p i j = diagonal (ngmVDiag p) i j := by rfl

/-- Row constructor for the explicit next-generation matrix $F V^{-1}$ (`twostrainbg.tex`,
lines 526–535). -/
noncomputable def ngmFVInvRow (p : ModelParams) : Fin 7 → Fin 7 → ℝ
  | 0 => ![0, 0, 0, 0, p.α * p.dfeS / (p.κ * p.dfeU), 0, p.α * p.dfeS / (p.κ * p.dfeU)]
  | 1 => ![0, 0, 0, 0, 0, p.α * p.dfeS / (p.κ * p.dfeU), p.α * p.dfeS / (p.κ * p.dfeU)]
  | 2 => ![0, 0, 0, 0, 0, 0, 0]
  | 3 => ![0, 0, 0, 0, 0, 0, 0]
  | 4 => ![p.β * p.dfeU / (p.γbar * p.dfeS), 0, 0, p.β * p.dfeU / (p.δbar * p.dfeS), 0, 0, 0]
  | 5 => ![0, p.β * p.dfeU / (p.γbar * p.dfeS), p.β * p.dfeU / (p.δbar * p.dfeS), 0, 0, 0, 0]
  | 6 => ![0, 0, 0, 0, 0, 0, 0]

@[simp] lemma ngmFVInvRow_0 (p : ModelParams) :
    ngmFVInvRow p 0 =
      ![0, 0, 0, 0, p.α * p.dfeS / (p.κ * p.dfeU), 0, p.α * p.dfeS / (p.κ * p.dfeU)] := by rfl
@[simp] lemma ngmFVInvRow_1 (p : ModelParams) :
    ngmFVInvRow p 1 =
      ![0, 0, 0, 0, 0, p.α * p.dfeS / (p.κ * p.dfeU), p.α * p.dfeS / (p.κ * p.dfeU)] := by rfl
@[simp] lemma ngmFVInvRow_2 (p : ModelParams) : ngmFVInvRow p 2 = ![0, 0, 0, 0, 0, 0, 0] := by rfl
@[simp] lemma ngmFVInvRow_3 (p : ModelParams) : ngmFVInvRow p 3 = ![0, 0, 0, 0, 0, 0, 0] := by rfl
@[simp] lemma ngmFVInvRow_4 (p : ModelParams) :
    ngmFVInvRow p 4 =
      ![p.β * p.dfeU / (p.γbar * p.dfeS), 0, 0, p.β * p.dfeU / (p.δbar * p.dfeS), 0, 0, 0] := by
  rfl
@[simp] lemma ngmFVInvRow_5 (p : ModelParams) :
    ngmFVInvRow p 5 =
      ![0, p.β * p.dfeU / (p.γbar * p.dfeS), p.β * p.dfeU / (p.δbar * p.dfeS), 0, 0, 0, 0] := by
  rfl
@[simp] lemma ngmFVInvRow_6 (p : ModelParams) : ngmFVInvRow p 6 = ![0, 0, 0, 0, 0, 0, 0] := by rfl

/-- Explicit next-generation matrix $F V^{-1}$ (`twostrainbg.tex`, lines 526–535). -/
noncomputable def ngmFVInv (p : ModelParams) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of (ngmFVInvRow p)

/-- Definitional unfolding of `ngmFVInv`. -/
lemma ngmFVInv_def (p : ModelParams) : ngmFVInv p = Matrix.of (ngmFVInvRow p) := by rfl

@[simp]
lemma ngmFVInv_apply (p : ModelParams) (i j : Fin 7) :
    ngmFVInv p i j = ngmFVInvRow p i j := by rfl

/-- Auxiliary transmission factor $A_1 = \frac{\alpha S^*}{\kappa M^*}$ (`twostrainbg.tex`,
line 541). -/
noncomputable def ngmA1 (p : ModelParams) : ℝ :=
  p.α * p.dfeS / (p.κ * p.dfeU)

/-- Definitional unfolding of `ngmA1`. -/
lemma ngmA1_def (p : ModelParams) : ngmA1 p = p.α * p.dfeS / (p.κ * p.dfeU) := by rfl

/-- Auxiliary transmission factor $A_2 = \frac{\beta U^*}{(\gamma + \mu) N^*}$ (`twostrainbg.tex`,
line 541). -/
noncomputable def ngmA2 (p : ModelParams) : ℝ :=
  p.β * p.dfeU / (p.γbar * p.dfeS)

/-- Definitional unfolding of `ngmA2`. -/
lemma ngmA2_def (p : ModelParams) : ngmA2 p = p.β * p.dfeU / (p.γbar * p.dfeS) := by rfl

/-- Product identity $A_1 A_2 = \mathcal{R}_0^2$ (`twostrainbg.tex`, line 543). -/
lemma ngmA1_mul_ngmA2 (p : ModelParams) : ngmA1 p * ngmA2 p = p.R0Sq := by
  have hS : p.dfeS ≠ 0 := p.dfeS_pos.ne'
  have hU : p.dfeU ≠ 0 := p.dfeU_pos.ne'
  have hκ : p.κ ≠ 0 := p.κ_pos.ne'
  have hγ : p.γbar ≠ 0 := p.γbar_pos.ne'
  simp only [ngmA1, ngmA2, ModelParams.R0Sq_def]
  field_simp [hS, hU, hκ, hγ]

/-- Exact matrix identity $F V^{-1} = \mathrm{ngmFVInv}$ (`twostrainbg.tex`, lines 525–535). -/
theorem ngmF_mul_inv_ngmV (p : ModelParams) :
    ngmF p * (ngmV p)⁻¹ = ngmFVInv p := by
  have hS : p.dfeS ≠ 0 := p.dfeS_pos.ne'
  have hU : p.dfeU ≠ 0 := p.dfeU_pos.ne'
  have hκ : p.κ ≠ 0 := p.κ_pos.ne'
  have hγ : p.γbar ≠ 0 := p.γbar_pos.ne'
  have hδ : p.δbar ≠ 0 := p.δbar_pos.ne'
  have hinv : (ngmV p)⁻¹ = diagonal (fun i ↦ (ngmVDiag p i)⁻¹) := by
    have hmul : ngmV p * diagonal (fun i ↦ (ngmVDiag p i)⁻¹) = 1 := by
      rw [ngmV, diagonal_mul_diagonal]
      ext i j
      rcases eq_or_ne i j with rfl | hne
      · simp only [diagonal_apply_eq, one_apply_eq]
        fin_cases i
        · exact mul_inv_cancel₀ hγ
        · exact mul_inv_cancel₀ hγ
        · exact mul_inv_cancel₀ hδ
        · exact mul_inv_cancel₀ hδ
        · exact mul_inv_cancel₀ hκ
        · exact mul_inv_cancel₀ hκ
        · exact mul_inv_cancel₀ hκ
      · simp [hne]
    exact inv_eq_right_inv hmul
  rw [hinv]
  ext i j
  rw [mul_diagonal]
  have h1 : (p.α * p.dfeS / p.dfeU) * p.κ⁻¹ = p.α * p.dfeS / (p.κ * p.dfeU) := by
    field_simp [hU, hκ]
  have h2 : (p.β * p.dfeU / p.dfeS) * (p.γ + p.μ)⁻¹ =
      p.β * p.dfeU / ((p.γ + p.μ) * p.dfeS) := by
    rw [← p.γbar_def]; field_simp [hS, hγ]
  have h3 : (p.β * p.dfeU / p.dfeS) * (p.γ + p.μ + p.δ)⁻¹ =
      p.β * p.dfeU / ((p.γ + p.μ + p.δ) * p.dfeS) := by
    rw [← p.δbar_def]; field_simp [hS, hδ]
  fin_cases i
  · fin_cases j <;> simp [ngmF, ngmFRow, ngmFVInv, ngmFVInvRow, ngmVDiag, h1]
  · fin_cases j <;> simp [ngmF, ngmFRow, ngmFVInv, ngmFVInvRow, ngmVDiag, h1]
  · fin_cases j <;> simp [ngmF, ngmFRow, ngmFVInv, ngmFVInvRow, ngmVDiag]
  · fin_cases j <;> simp [ngmF, ngmFRow, ngmFVInv, ngmFVInvRow, ngmVDiag]
  · fin_cases j <;>
      · dsimp [ngmF, ngmFRow, ngmFVInv, ngmFVInvRow, ngmVDiag]
        first | exact zero_mul _ | exact h2 | exact h3
  · fin_cases j <;>
      · dsimp [ngmF, ngmFRow, ngmFVInv, ngmFVInvRow, ngmVDiag]
        first | exact zero_mul _ | exact h2 | exact h3
  · fin_cases j <;> simp [ngmF, ngmFRow, ngmFVInv, ngmFVInvRow, ngmVDiag]

private def ngmBlockAssign : Fin 7 → Fin 5
  | 0 => 0 | 4 => 0 | 1 => 1 | 5 => 1 | 2 => 2 | 3 => 3 | 6 => 4

private lemma ngmFVInv_blockTriangular (p : ModelParams) :
    BlockTriangular (ngmFVInv p) ngmBlockAssign := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | contradiction | simp [ngmFVInv, ngmFVInvRow]

/-- **Characteristic polynomial of $F V^{-1}$ (`\eqref{Eq:Eigen_R0}`)**:
$$\chi_{FV^{-1}}(P) = (P^4 - 2 A_1 A_2 P^2 + A_1^2 A_2^2) P^3.$$ -/
theorem charpoly_ngmFVInv (p : ModelParams) :
    (ngmFVInv p).charpoly =
      (X ^ 4 - C (2 * ngmA1 p * ngmA2 p) * X ^ 2 + C (ngmA1 p ^ 2 * ngmA2 p ^ 2)) * X ^ 3 := by
  rw [(ngmFVInv_blockTriangular p).charpoly]
  have himg : Finset.image ngmBlockAssign Finset.univ = (Finset.univ : Finset (Fin 5)) := by
    decide
  rw [himg, Finset.prod_eq_multiset_prod, show (Finset.univ : Finset (Fin 5)).val =
    {0, 1, 2, 3, 4} from rfl]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton]
  have hsingle : ∀ (k : Fin 5) (i₀ : Fin 7),
      (∀ i : Fin 7, ngmBlockAssign i = k ↔ i = i₀) →
        ((ngmFVInv p).toSquareBlock ngmBlockAssign k).charpoly = X - C (ngmFVInv p i₀ i₀) := by
    intro k i₀ hiff
    let e : {i : Fin 7 // ngmBlockAssign i = k} ≃ Fin 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ⟨i₀, (hiff i₀).2 rfl⟩
        left_inv := fun x ↦ Subtype.ext ((hiff x.1).1 x.2).symm
        right_inv := fun y ↦ Subsingleton.elim _ y }
    rw [← charpoly_reindex e, charpoly_fin_one]; rfl
  have hpair : ∀ (k : Fin 5) (i₀ i₁ : Fin 7) (hne : i₀ ≠ i₁),
      (∀ i : Fin 7, ngmBlockAssign i = k ↔ i = i₀ ∨ i = i₁) →
        ((ngmFVInv p).toSquareBlock ngmBlockAssign k).charpoly =
          X ^ 2 - C (ngmFVInv p i₀ i₀ + ngmFVInv p i₁ i₁) * X +
            C (ngmFVInv p i₀ i₀ * ngmFVInv p i₁ i₁ - ngmFVInv p i₀ i₁ * ngmFVInv p i₁ i₀) := by
    intro k i₀ i₁ hne hiff
    let e := pairSubtypeEquiv i₀ i₁ hne ngmBlockAssign k hiff
    rw [← charpoly_reindex e, charpoly_fin_two]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, reindex_apply, submatrix_apply,
      e, pairSubtypeEquiv]
    dsimp; simp only [Matrix.toSquareBlock_def, Matrix.of_apply, map_add, map_sub, map_mul]
  rw [hpair 0 0 4 (by decide) (by intro i; fin_cases i <;> decide),
    hpair 1 1 5 (by decide) (by intro i; fin_cases i <;> decide),
    hsingle 2 2 (by intro i; fin_cases i <;> decide),
    hsingle 3 3 (by intro i; fin_cases i <;> decide),
    hsingle 4 6 (by intro i; fin_cases i <;> decide)]
  simp only [ngmFVInv, ngmFVInvRow, Matrix.of_apply]
  dsimp
  change (X ^ 2 - C (0 + 0) * X + C (0 * 0 - ngmA1 p * ngmA2 p)) *
      ((X ^ 2 - C (0 + 0) * X + C (0 * 0 - ngmA1 p * ngmA2 p)) *
      ((X - C 0) * ((X - C 0) * (X - C 0)))) =
      (X ^ 4 - C (2 * ngmA1 p * ngmA2 p) * X ^ 2 + C (ngmA1 p ^ 2 * ngmA2 p ^ 2)) * X ^ 3
  have hc1 : C (2 * ngmA1 p * ngmA2 p) = 2 * C (ngmA1 p * ngmA2 p) := by
    rw [mul_assoc, map_mul, map_ofNat]
  have hc2 : C (ngmA1 p ^ 2 * ngmA2 p ^ 2) = C (ngmA1 p * ngmA2 p) ^ 2 := by
    rw [← mul_pow, map_pow]
  simp only [add_zero, mul_zero, zero_sub, map_zero, zero_mul, sub_zero, map_neg, hc1, hc2]
  ring

/-- **Next-generation spectral radius equals $\mathcal{R}_0$ (`\label{Subsec:R0}`, lines 537–550)**:
the spectral radius over $\mathbb{C}$ of the next-generation matrix `ngmFVInv p` equals
`ENNReal.ofReal p.R0`. -/
theorem spectralRadius_ngmFVInv_eq_R0 (p : ModelParams) :
    spectralRadius ℂ ((ngmFVInv p).map Complex.ofReal) = ENNReal.ofReal p.R0 := by
  have halg : (algebraMap ℝ ℂ : ℝ → ℂ) = Complex.ofReal := by
    ext r; simp
  have hspec : ∀ z : ℂ,
      z ∈ spectrum ℂ ((ngmFVInv p).map Complex.ofReal) ↔
        z = (p.R0 : ℂ) ∨ z = -(p.R0 : ℂ) ∨ z = 0 := by
    intro z
    have hmap : ((ngmFVInv p).map Complex.ofReal).charpoly =
        (ngmFVInv p).charpoly.map (algebraMap ℝ ℂ) := by
      rw [← halg, charpoly_map]
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      hmap, eval_map, ← aeval_def, charpoly_ngmFVInv]
    have hprod : ngmA1 p * ngmA2 p = p.R0 ^ 2 := by rw [ngmA1_mul_ngmA2, p.R0_sq]
    have h1 : 2 * ngmA1 p * ngmA2 p = 2 * p.R0 ^ 2 := by linarith
    have h2 : ngmA1 p ^ 2 * ngmA2 p ^ 2 = p.R0 ^ 4 := by
      calc ngmA1 p ^ 2 * ngmA2 p ^ 2 = (ngmA1 p * ngmA2 p) ^ 2 := (mul_pow _ _ 2).symm
        _ = (p.R0 ^ 2) ^ 2 := by rw [hprod]
        _ = p.R0 ^ 4 := by ring
    rw [h1, h2]
    simp only [map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C, halg, Complex.ofReal_ofNat]
    have hfac : (z ^ 4 - 2 * (p.R0 : ℂ) ^ 2 * z ^ 2 + (p.R0 : ℂ) ^ 4) * z ^ 3 =
        (z - (p.R0 : ℂ)) ^ 2 * (z + (p.R0 : ℂ)) ^ 2 * z ^ 3 := by ring
    rw [hfac]
    simp only [mul_eq_zero, pow_eq_zero_iff, Ne, OfNat.ofNat_ne_zero, not_false_eq_true,
      sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]
  have hcoe_norm : ∀ z : ℂ, (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ := fun z ↦
    (ENNReal.ofReal_coe_nnreal).symm
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun z hz ↦ ?_
    have hle : ‖z‖ ≤ p.R0 := by
      rcases (hspec z).1 hz with rfl | rfl | rfl
      · simp [abs_of_pos p.R0_pos]
      · simp [abs_of_pos p.R0_pos]
      · simp [p.R0_pos.le]
    rw [hcoe_norm]
    exact ENNReal.ofReal_le_ofReal hle
  · have hmem : (p.R0 : ℂ) ∈ spectrum ℂ ((ngmFVInv p).map Complex.ofReal) :=
      (hspec (p.R0 : ℂ)).2 (Or.inl rfl)
    have hnorm : (‖(p.R0 : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal p.R0 := by
      rw [hcoe_norm, Complex.norm_real, Real.norm_of_nonneg p.R0_pos.le]
    rw [← hnorm]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ ((ngmFVInv p).map Complex.ofReal)) ↦
      (‖k‖₊ : ℝ≥0∞)) (p.R0 : ℂ) hmem

end Papers.arxiv_2601_07403
