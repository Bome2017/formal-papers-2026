/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05578.DomainAndProblem

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Limit Dirichlet Problem `(D_0)`, Block-Matrix Lift Identity, and Regularity Predicate

Formalizes Section 4.1 (`\label{Limit-prob}`) of `arXiv:2604.05578`: the limit Bellman–Isaacs
coefficients `\eqref{l.2}`, the limit Bellman–Isaacs operator `\eqref{l.1}`, the exact
`(N + 1) × (N + 1)` block-matrix lift identity
`G(X, p, r, x) = F(A + B + C, (p, β₀(x) - ⟨γ₀(x), p⟩), r, (x, 0))`, and the regularity predicate
`\eqref{l.3}` on `closure Ω`.

## Main declarations

* `Papers.«arxiv-2604.05578».limitSigma`,
  `Papers.«arxiv-2604.05578».limitAuxVec`,
  `Papers.«arxiv-2604.05578».limitAuxScalar`,
  `Papers.«arxiv-2604.05578».jacGammaLiftMat`,
  `Papers.«arxiv-2604.05578».limitDriftVec`,
  `Papers.«arxiv-2604.05578».limitCoeffC`,
  `Papers.«arxiv-2604.05578».limitForcing`,
  `Papers.«arxiv-2604.05578».limitSigma_transpose_mul_self`,
  `Papers.«arxiv-2604.05578».isCoeffNonneg_limitCoeffC`: limit coefficients `\eqref{l.2}` and
  factorization `\tilde A_{λμ} = \tilde σ_{λμ}ᵀ \tilde σ_{λμ}`.
* `Papers.«arxiv-2604.05578».limitBellmanIsaacsTerm`,
  `Papers.«arxiv-2604.05578».limitBellmanIsaacs`,
  `Papers.«arxiv-2604.05578».limitBellmanIsaacsOpTerm`,
  `Papers.«arxiv-2604.05578».limitBellmanIsaacsOp`,
  `Papers.«arxiv-2604.05578».limitBellmanIsaacsOp_eq`,
  `Papers.«arxiv-2604.05578».limitBellmanIsaacs_spatialMatrixToCLM`: limit operator `\eqref{l.1}`
  in matrix and operator forms.
* `Papers.«arxiv-2604.05578».limitLiftMatA`,
  `Papers.«arxiv-2604.05578».limitLiftMatB`,
  `Papers.«arxiv-2604.05578».limitLiftMatC`,
  `Papers.«arxiv-2604.05578».limitLiftMat`,
  `Papers.«arxiv-2604.05578».limitLiftVec`,
  `Papers.«arxiv-2604.05578».limitBellmanIsaacsTerm_eq_bellmanIsaacsTerm`,
  `Papers.«arxiv-2604.05578».limitBellmanIsaacs_eq_bellmanIsaacs`,
  `Papers.«arxiv-2604.05578».limitBellmanIsaacsOp_eq_bellmanIsaacsOp`: exact block-matrix lift
  identity from Section 4.1.
* `Papers.«arxiv-2604.05578».IsLimitBellmanIsaacsRegular`,
  `Papers.«arxiv-2604.05578».isLimitBellmanIsaacsRegular_def`,
  `Papers.«arxiv-2604.05578».isLimitBellmanIsaacsRegular_iff`: regularity and boundedness predicate
  `\eqref{l.3}`.

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`
(`arXiv:2604.05578v1`), Section 4.1 (`\label{Limit-prob}`, `\eqref{l.1}`–`\eqref{l.3}`, `(D_0)`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Section 1: Limit Coefficients `\eqref{l.2}` and Block-Matrix Lift Matrices -/

section LimitCoefficients

/-- Limit diffusion factor `\tilde σ_{λμ}(x) = σ_{λμ}(x, 0) [I_N  -γ₀(x)ᵀ]ᵀ` from
Section 4.1 of `arXiv:2604.05578`. -/
def limitSigma {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (lam : L) (mu : M) (x : SpatialVec N) :
    Matrix (Fin k) (Fin N) ℝ :=
  σ lam mu (rowVecToThin x 0) * (obliqueProjMat γ₀ x)ᵀ

/-- Unfolding equality for `limitSigma`. -/
theorem limitSigma_def {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (lam : L) (mu : M) (x : SpatialVec N) :
    limitSigma σ γ₀ lam mu x = σ lam mu (rowVecToThin x 0) * (obliqueProjMat γ₀ x)ᵀ := by
  rw [limitSigma]

@[simp, grind =]
theorem limitSigma_apply {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (lam : L) (mu : M) (x : SpatialVec N) :
    limitSigma σ γ₀ lam mu x = σ lam mu (rowVecToThin x 0) * (obliqueProjMat γ₀ x)ᵀ := by
  rw [limitSigma]

/-- Factorization identity `\tilde σ_{λμ}(x)ᵀ \tilde σ_{λμ}(x) = \tilde A_{λμ}(x)`. -/
theorem limitSigma_transpose_mul_self {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (lam : L) (mu : M) (x : SpatialVec N) :
    (limitSigma σ γ₀ lam mu x)ᵀ * limitSigma σ γ₀ lam mu x = limitDiffMat σ γ₀ lam mu x := by
  rw [limitSigma_def, limitDiffMat_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Auxiliary vector
`b(x) = γ₀(x) Dγ₀ᵀ(x) - (g⁺(x) k⁺(x) + g⁻(x) k⁻(x)) / (g⁺(x) - g⁻(x))`
from Section 4.1 of `arXiv:2604.05578`. -/
def limitAuxVec {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ kPlus kMinus : SpatialVec N → SpatialVec N) (x : SpatialVec N) : SpatialVec N :=
  fderiv ℝ γ₀ x (γ₀ x) - (gPlus x - gMinus x)⁻¹ • (gPlus x • kPlus x + gMinus x • kMinus x)

/-- Unfolding equality for `limitAuxVec`. -/
theorem limitAuxVec_def {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ kPlus kMinus : SpatialVec N → SpatialVec N) (x : SpatialVec N) :
    limitAuxVec gMinus gPlus γ₀ kPlus kMinus x =
      fderiv ℝ γ₀ x (γ₀ x) -
        (gPlus x - gMinus x)⁻¹ • (gPlus x • kPlus x + gMinus x • kMinus x) := by
  rw [limitAuxVec]

@[simp, grind =]
theorem limitAuxVec_apply {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ kPlus kMinus : SpatialVec N → SpatialVec N) (x : SpatialVec N) :
    limitAuxVec gMinus gPlus γ₀ kPlus kMinus x =
      fderiv ℝ γ₀ x (γ₀ x) -
        (gPlus x - gMinus x)⁻¹ • (gPlus x • kPlus x + gMinus x • kMinus x) := by
  rw [limitAuxVec]

/-- Auxiliary scalar `c(x) = -γ₀(x) Dβ₀(x) + (g⁺(x) l⁺(x) + g⁻(x) l⁻(x)) / (g⁺(x) - g⁻(x))`
from Section 4.1 of `arXiv:2604.05578`. -/
def limitAuxScalar {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ lPlus lMinus : SpatialVec N → ℝ)
    (x : SpatialVec N) : ℝ :=
  -⟪γ₀ x, ∇ β₀ x⟫_ℝ + (gPlus x - gMinus x)⁻¹ * (gPlus x * lPlus x + gMinus x * lMinus x)

/-- Unfolding equality for `limitAuxScalar`. -/
theorem limitAuxScalar_def {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ lPlus lMinus : SpatialVec N → ℝ)
    (x : SpatialVec N) :
    limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x =
      -⟪γ₀ x, ∇ β₀ x⟫_ℝ + (gPlus x - gMinus x)⁻¹ * (gPlus x * lPlus x + gMinus x * lMinus x) := by
  rw [limitAuxScalar]

@[simp, grind =]
theorem limitAuxScalar_apply {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ lPlus lMinus : SpatialVec N → ℝ)
    (x : SpatialVec N) :
    limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x =
      -⟪γ₀ x, ∇ β₀ x⟫_ℝ + (gPlus x - gMinus x)⁻¹ * (gPlus x * lPlus x + gMinus x * lMinus x) := by
  rw [limitAuxScalar]

/-- The `N × (N + 1)` augmented Jacobian matrix `[Dγ₀(x)  0]` appearing in `\eqref{l.2}`. -/
def jacGammaLiftMat {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N) (x : SpatialVec N) :
    Matrix (Fin N) (Fin (N + 1)) ℝ :=
  Matrix.of fun (j : Fin N) (a : Fin (N + 1)) ↦
    Fin.lastCases 0 (fun k : Fin N ↦ spatialOpToMatrix (fderiv ℝ γ₀ x) j k) a

/-- Unfolding equality for `jacGammaLiftMat`. -/
theorem jacGammaLiftMat_def {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N) (x : SpatialVec N) :
    jacGammaLiftMat γ₀ x = Matrix.of fun (j : Fin N) (a : Fin (N + 1)) ↦
      Fin.lastCases 0 (fun k : Fin N ↦ spatialOpToMatrix (fderiv ℝ γ₀ x) j k) a := by
  rw [jacGammaLiftMat]

@[simp, grind =]
theorem jacGammaLiftMat_castSucc {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N)
    (x : SpatialVec N) (j k : Fin N) :
    jacGammaLiftMat γ₀ x j k.castSucc = spatialOpToMatrix (fderiv ℝ γ₀ x) j k := by
  rw [jacGammaLiftMat_def, Matrix.of_apply, Fin.lastCases_castSucc]

@[simp, grind =]
theorem jacGammaLiftMat_last {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N)
    (x : SpatialVec N) (j : Fin N) :
    jacGammaLiftMat γ₀ x j (Fin.last N) = 0 := by
  rw [jacGammaLiftMat_def, Matrix.of_apply, Fin.lastCases_last]

/-- Limit drift vector `\tilde b_{λμ}(x)` from `\eqref{l.2}`. -/
def limitDriftVec {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ kPlus kMinus : SpatialVec N → SpatialVec N) (lam : L) (mu : M) (x : SpatialVec N) :
    SpatialVec N :=
  let A := (σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)
  let eLast : EuclideanSpace ℝ (Fin (N + 1)) := EuclideanSpace.single (Fin.last N) 1
  Matrix.toEuclideanLin (obliqueProjMat γ₀ x)
      ((thinSplitEquiv N).symm (b lam mu (rowVecToThin x 0))) -
    (2 : ℝ) • Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x) (Matrix.toEuclideanLin A eLast) +
    (A (Fin.last N) (Fin.last N)) • limitAuxVec gMinus gPlus γ₀ kPlus kMinus x

/-- Unfolding equality for `limitDriftVec`. -/
theorem limitDriftVec_def {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ kPlus kMinus : SpatialVec N → SpatialVec N) (lam : L) (mu : M) (x : SpatialVec N) :
    limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x =
      let A := (σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)
      let eLast : EuclideanSpace ℝ (Fin (N + 1)) := EuclideanSpace.single (Fin.last N) 1
      Matrix.toEuclideanLin (obliqueProjMat γ₀ x)
          ((thinSplitEquiv N).symm (b lam mu (rowVecToThin x 0))) -
        (2 : ℝ) • Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x) (Matrix.toEuclideanLin A eLast) +
        (A (Fin.last N) (Fin.last N)) • limitAuxVec gMinus gPlus γ₀ kPlus kMinus x := by
  rw [limitDriftVec]

@[simp, grind =]
theorem limitDriftVec_apply {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ kPlus kMinus : SpatialVec N → SpatialVec N) (lam : L) (mu : M) (x : SpatialVec N) :
    limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x =
      let A := (σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)
      let eLast : EuclideanSpace ℝ (Fin (N + 1)) := EuclideanSpace.single (Fin.last N) 1
      Matrix.toEuclideanLin (obliqueProjMat γ₀ x)
          ((thinSplitEquiv N).symm (b lam mu (rowVecToThin x 0))) -
        (2 : ℝ) • Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x) (Matrix.toEuclideanLin A eLast) +
        (A (Fin.last N) (Fin.last N)) • limitAuxVec gMinus gPlus γ₀ kPlus kMinus x := by
  rw [limitDriftVec]

/-- Limit zeroth-order coefficient `\tilde c_{λμ}(x) = c_{λμ}(x, 0)` from `\eqref{l.2}`. -/
def limitCoeffC {N : ℕ} {L M : Type*} (c : L → M → ThinVec N → ℝ)
    (lam : L) (mu : M) (x : SpatialVec N) : ℝ :=
  c lam mu (rowVecToThin x 0)

/-- Unfolding equality for `limitCoeffC`. -/
theorem limitCoeffC_def {N : ℕ} {L M : Type*} (c : L → M → ThinVec N → ℝ)
    (lam : L) (mu : M) (x : SpatialVec N) :
    limitCoeffC c lam mu x = c lam mu (rowVecToThin x 0) := by
  rw [limitCoeffC]

@[simp, grind =]
theorem limitCoeffC_apply {N : ℕ} {L M : Type*} (c : L → M → ThinVec N → ℝ)
    (lam : L) (mu : M) (x : SpatialVec N) :
    limitCoeffC c lam mu x = c lam mu (rowVecToThin x 0) := by
  rw [limitCoeffC]

/-- Nonnegativity of `limitCoeffC` on `closure Ω` inherited from `IsCoeffNonneg Ω c`. -/
theorem isCoeffNonneg_limitCoeffC {N : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {c : L → M → ThinVec N → ℝ} (hc : IsCoeffNonneg Ω c) :
    ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M), 0 ≤ limitCoeffC c lam mu x := by
  intro x hx lam mu
  rw [limitCoeffC_apply]
  exact isCoeffNonneg_iff.mp hc _ (mem_thinProd_iff.mpr
    ⟨by simpa [rowVecToThin_apply] using hx, by simp [rowVecToThin_apply]⟩) lam mu

/-- Block matrix `A` in the `(N + 1) × (N + 1)` lift of Section 4.1 of `arXiv:2604.05578`. -/
def limitLiftMatA {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N) (x : SpatialVec N)
    (X : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (obliqueProjMat γ₀ x)ᵀ * X * obliqueProjMat γ₀ x

/-- Unfolding equality for `limitLiftMatA`. -/
theorem limitLiftMatA_def {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N) (x : SpatialVec N)
    (X : Matrix (Fin N) (Fin N) ℝ) :
    limitLiftMatA γ₀ x X = (obliqueProjMat γ₀ x)ᵀ * X * obliqueProjMat γ₀ x := by
  rw [limitLiftMatA]

/-- Block matrix `B` in the `(N + 1) × (N + 1)` lift of Section 4.1 of `arXiv:2604.05578`. -/
def limitLiftMatB {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ kPlus kMinus : SpatialVec N → SpatialVec N) (x p : SpatialVec N) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  let w := spatialMatrixToCLM (spatialOpToMatrix (fderiv ℝ γ₀ x))ᵀ p
  Matrix.of fun i j : Fin (N + 1) ↦
    Fin.lastCases
      (Fin.lastCases ⟪limitAuxVec gMinus gPlus γ₀ kPlus kMinus x, p⟫_ℝ (fun b : Fin N ↦ -w b) j)
      (fun a : Fin N ↦ Fin.lastCases (-w a) (fun _ : Fin N ↦ 0) j)
      i

/-- Unfolding equality for `limitLiftMatB`. -/
theorem limitLiftMatB_def {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ kPlus kMinus : SpatialVec N → SpatialVec N) (x p : SpatialVec N) :
    limitLiftMatB gMinus gPlus γ₀ kPlus kMinus x p =
      let w := spatialMatrixToCLM (spatialOpToMatrix (fderiv ℝ γ₀ x))ᵀ p
      Matrix.of fun i j : Fin (N + 1) ↦
        Fin.lastCases
          (Fin.lastCases ⟪limitAuxVec gMinus gPlus γ₀ kPlus kMinus x, p⟫_ℝ (fun b : Fin N ↦ -w b) j)
          (fun a : Fin N ↦ Fin.lastCases (-w a) (fun _ : Fin N ↦ 0) j)
          i := by
  rw [limitLiftMatB]

/-- Block matrix `C` in the `(N + 1) × (N + 1)` lift of Section 4.1 of `arXiv:2604.05578`. -/
def limitLiftMatC {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ lPlus lMinus : SpatialVec N → ℝ)
    (x : SpatialVec N) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j : Fin (N + 1) ↦
    Fin.lastCases
      (Fin.lastCases (limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x)
        (fun b : Fin N ↦ ∇ β₀ x b) j)
      (fun a : Fin N ↦ Fin.lastCases (∇ β₀ x a) (fun _ : Fin N ↦ 0) j)
      i

/-- Unfolding equality for `limitLiftMatC`. -/
theorem limitLiftMatC_def {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ lPlus lMinus : SpatialVec N → ℝ)
    (x : SpatialVec N) :
    limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x =
      Matrix.of fun i j : Fin (N + 1) ↦
        Fin.lastCases
          (Fin.lastCases (limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x)
            (fun b : Fin N ↦ ∇ β₀ x b) j)
          (fun a : Fin N ↦ Fin.lastCases (∇ β₀ x a) (fun _ : Fin N ↦ 0) j)
          i := by
  rw [limitLiftMatC]

/-- Combined `(N + 1) × (N + 1)` matrix lift `A + B + C` from Section 4.1 of
`arXiv:2604.05578`. -/
def limitLiftMat {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ)
    (x p : SpatialVec N) (X : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  limitLiftMatA γ₀ x X + limitLiftMatB gMinus gPlus γ₀ kPlus kMinus x p +
    limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x

/-- Unfolding equality for `limitLiftMat`. -/
theorem limitLiftMat_def {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ)
    (x p : SpatialVec N) (X : Matrix (Fin N) (Fin N) ℝ) :
    limitLiftMat gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x p X =
      limitLiftMatA γ₀ x X + limitLiftMatB gMinus gPlus γ₀ kPlus kMinus x p +
        limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x := by
  rw [limitLiftMat]

/-- Gradient lift `(p, β₀(x) - ⟨γ₀(x), p⟩) ∈ ThinVec N` from Section 4.1 of
`arXiv:2604.05578`. -/
def limitLiftVec {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (x p : SpatialVec N) : ThinVec N :=
  rowVecToThin p (β₀ x - ⟪γ₀ x, p⟫_ℝ)

/-- Unfolding equality for `limitLiftVec`. -/
theorem limitLiftVec_def {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (x p : SpatialVec N) :
    limitLiftVec γ₀ β₀ x p = rowVecToThin p (β₀ x - ⟪γ₀ x, p⟫_ℝ) := by
  rw [limitLiftVec]

@[simp, grind =]
theorem limitLiftVec_apply {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (x p : SpatialVec N) :
    limitLiftVec γ₀ β₀ x p = rowVecToThin p (β₀ x - ⟪γ₀ x, p⟫_ℝ) := by
  rw [limitLiftVec]

/-- Limit forcing term `\tilde f_{λμ}(x)` from `\eqref{l.2}`. -/
def limitForcing {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ lPlus lMinus : SpatialVec N → ℝ) (lam : L) (mu : M) (x : SpatialVec N) : ℝ :=
  f lam mu (rowVecToThin x 0) + (b lam mu (rowVecToThin x 0)).snd * β₀ x +
    (((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)) *
      limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x).trace

/-- Unfolding equality for `limitForcing`. -/
theorem limitForcing_def {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ lPlus lMinus : SpatialVec N → ℝ) (lam : L) (mu : M) (x : SpatialVec N) :
    limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x =
      f lam mu (rowVecToThin x 0) + (b lam mu (rowVecToThin x 0)).snd * β₀ x +
        (((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)) *
          limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x).trace := by
  rw [limitForcing]

@[simp, grind =]
theorem limitForcing_apply {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ lPlus lMinus : SpatialVec N → ℝ) (lam : L) (mu : M) (x : SpatialVec N) :
    limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x =
      f lam mu (rowVecToThin x 0) + (b lam mu (rowVecToThin x 0)).snd * β₀ x +
        (((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)) *
          limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x).trace := by
  rw [limitForcing]

end LimitCoefficients

/-! ### Section 2: Limit Bellman–Isaacs Operator `\eqref{l.1}` and Block-Matrix Lift Identity -/

section LimitOperatorAndLift

/-- Single limit Bellman–Isaacs affine term `G_{λμ}(X, p, r, x)` on `N × N` matrices from
`\eqref{l.1}`. -/
def limitBellmanIsaacsTerm {N k : ℕ} (σtilde : Matrix (Fin k) (Fin N) ℝ)
    (btilde : SpatialVec N) (ctilde ftilde : ℝ)
    (X : Matrix (Fin N) (Fin N) ℝ) (p : SpatialVec N) (r : ℝ) : ℝ :=
  -((σtildeᵀ * σtilde) * X).trace - ⟪btilde, p⟫_ℝ + ctilde * r - ftilde

/-- Unfolding equality for `limitBellmanIsaacsTerm`. -/
theorem limitBellmanIsaacsTerm_def {N k : ℕ} (σtilde : Matrix (Fin k) (Fin N) ℝ)
    (btilde : SpatialVec N) (ctilde ftilde : ℝ)
    (X : Matrix (Fin N) (Fin N) ℝ) (p : SpatialVec N) (r : ℝ) :
    limitBellmanIsaacsTerm σtilde btilde ctilde ftilde X p r =
      -((σtildeᵀ * σtilde) * X).trace - ⟪btilde, p⟫_ℝ + ctilde * r - ftilde := by
  rw [limitBellmanIsaacsTerm]

@[simp, grind =]
theorem limitBellmanIsaacsTerm_apply {N k : ℕ} (σtilde : Matrix (Fin k) (Fin N) ℝ)
    (btilde : SpatialVec N) (ctilde ftilde : ℝ)
    (X : Matrix (Fin N) (Fin N) ℝ) (p : SpatialVec N) (r : ℝ) :
    limitBellmanIsaacsTerm σtilde btilde ctilde ftilde X p r =
      -((σtildeᵀ * σtilde) * X).trace - ⟪btilde, p⟫_ℝ + ctilde * r - ftilde := by
  rw [limitBellmanIsaacsTerm]

/-- Limit Bellman–Isaacs matrix operator
`G(X, p, r, x) = inf_{λ ∈ L} sup_{μ ∈ M} G_{λμ}(X, p, r, x)` from `\eqref{l.1}`. -/
def limitBellmanIsaacs {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ)
    (X : Matrix (Fin N) (Fin N) ℝ) (p : SpatialVec N) (r : ℝ) (x : SpatialVec N) : ℝ :=
  sInf (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦
    limitBellmanIsaacsTerm (limitSigma σ γ₀ lam mu x)
      (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x)
      (limitCoeffC c lam mu x)
      (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x) X p r))

/-- Unfolding equality for `limitBellmanIsaacs`. -/
theorem limitBellmanIsaacs_def {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ)
    (X : Matrix (Fin N) (Fin N) ℝ) (p : SpatialVec N) (r : ℝ) (x : SpatialVec N) :
    limitBellmanIsaacs σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus X p r x =
      sInf (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦
        limitBellmanIsaacsTerm (limitSigma σ γ₀ lam mu x)
          (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x)
          (limitCoeffC c lam mu x)
          (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x) X p r)) := by
  rw [limitBellmanIsaacs]

/-- Single limit Bellman–Isaacs affine term acting on `X : SpatialVec N →L[ℝ] SpatialVec N` with
`(r, p, X)` slots. -/
def limitBellmanIsaacsOpTerm {N k : ℕ} (σtilde : Matrix (Fin k) (Fin N) ℝ)
    (btilde : SpatialVec N) (ctilde ftilde : ℝ)
    (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) : ℝ :=
  -matrixTraceSpatialOp (σtildeᵀ * σtilde) X - ⟪btilde, p⟫_ℝ + ctilde * r - ftilde

/-- Unfolding equality for `limitBellmanIsaacsOpTerm`. -/
theorem limitBellmanIsaacsOpTerm_def {N k : ℕ} (σtilde : Matrix (Fin k) (Fin N) ℝ)
    (btilde : SpatialVec N) (ctilde ftilde : ℝ)
    (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) :
    limitBellmanIsaacsOpTerm σtilde btilde ctilde ftilde r p X =
      -matrixTraceSpatialOp (σtildeᵀ * σtilde) X - ⟪btilde, p⟫_ℝ + ctilde * r - ftilde := by
  rw [limitBellmanIsaacsOpTerm]

@[simp, grind =]
theorem limitBellmanIsaacsOpTerm_eq_term {N k : ℕ} (σtilde : Matrix (Fin k) (Fin N) ℝ)
    (btilde : SpatialVec N) (ctilde ftilde : ℝ)
    (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) :
    limitBellmanIsaacsOpTerm σtilde btilde ctilde ftilde r p X =
      limitBellmanIsaacsTerm σtilde btilde ctilde ftilde (spatialOpToMatrix X) p r := by
  rw [limitBellmanIsaacsOpTerm_def, limitBellmanIsaacsTerm_def, matrixTraceSpatialOp_def]

/-- Limit Bellman–Isaacs operator on `SpatialVec N →L[ℝ] SpatialVec N` with `(x, r, p, X)` slot
order matching `TauCeti.PDE.IsDegenerateElliptic`. -/
def limitBellmanIsaacsOp {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ)
    (x : SpatialVec N) (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) : ℝ :=
  sInf (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦
    limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x)
      (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x)
      (limitCoeffC c lam mu x)
      (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x) r p X))

/-- Unfolding equality for `limitBellmanIsaacsOp`. -/
theorem limitBellmanIsaacsOp_def {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ)
    (x : SpatialVec N) (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) :
    limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x r p X =
      sInf (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦
        limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x)
          (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x)
          (limitCoeffC c lam mu x)
          (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x) r p X)) := by
  rw [limitBellmanIsaacsOp]

/-- Exact bridge between `limitBellmanIsaacsOp` and `limitBellmanIsaacs`. -/
@[simp, grind =]
theorem limitBellmanIsaacsOp_eq {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ)
    (x : SpatialVec N) (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) :
    limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x r p X =
      limitBellmanIsaacs σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
        (spatialOpToMatrix X) p r x := by
  rw [limitBellmanIsaacsOp_def, limitBellmanIsaacs_def]; simp_rw [limitBellmanIsaacsOpTerm_eq_term]

/-- Evaluating `limitBellmanIsaacsOp` on `spatialMatrixToCLM A` recovers `limitBellmanIsaacs`. -/
theorem limitBellmanIsaacs_spatialMatrixToCLM {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (p : SpatialVec N) (r : ℝ) (x : SpatialVec N) :
    limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x r p
        (spatialMatrixToCLM A) =
      limitBellmanIsaacs σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus A p r x := by
  rw [limitBellmanIsaacsOp_eq, spatialOpToMatrix_spatialMatrixToCLM]

private lemma inner_obliqueProjMat_thinSplit_symm {N : ℕ}
    (γ₀ : SpatialVec N → SpatialVec N) (x p : SpatialVec N) (q : ThinVec N) :
    ⟪Matrix.toEuclideanLin (obliqueProjMat γ₀ x) ((thinSplitEquiv N).symm q), p⟫_ℝ =
      ⟪q.fst, p⟫_ℝ - q.snd * ⟪γ₀ x, p⟫_ℝ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (obliqueProjMat γ₀ x)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [← LinearMap.adjoint_inner_right, ← hadj, toEuclideanLin_obliqueProjMat_transpose,
    thinSplitEquiv_symm_inner]
  simp only [rowVecToThin_apply, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial,
    WithLp.fst, WithLp.snd]
  rw [real_inner_comm p (γ₀ x)]
  ring

private lemma trace_mul_limitLiftMatB {N k : ℕ} (σ₀ : Matrix (Fin k) (Fin (N + 1)) ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ kPlus kMinus : SpatialVec N → SpatialVec N)
    (x p : SpatialVec N) :
    let A := σ₀ᵀ * σ₀
    let eLast : EuclideanSpace ℝ (Fin (N + 1)) := EuclideanSpace.single (Fin.last N) 1
    (A * limitLiftMatB gMinus gPlus γ₀ kPlus kMinus x p).trace =
      -⟪(2 : ℝ) • Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x) (Matrix.toEuclideanLin A eLast),
          p⟫_ℝ +
        A (Fin.last N) (Fin.last N) * ⟪limitAuxVec gMinus gPlus γ₀ kPlus kMinus x, p⟫_ℝ := by
  intro A eLast
  have hAsymm : ∀ (a : Fin N), A a.castSucc (Fin.last N) = A (Fin.last N) a.castSucc := fun a ↦ by
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have htr : (A * limitLiftMatB gMinus gPlus γ₀ kPlus kMinus x p).trace =
      -(2 : ℝ) * ∑ a : Fin N, A a.castSucc (Fin.last N) *
          (spatialMatrixToCLM (spatialOpToMatrix (fderiv ℝ γ₀ x))ᵀ p a) +
        A (Fin.last N) (Fin.last N) * ⟪limitAuxVec gMinus gPlus γ₀ kPlus kMinus x, p⟫_ℝ := by
    rw [Matrix.trace, limitLiftMatB_def]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.of_apply,
      Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, Finset.sum_const_zero, zero_add,
      mul_neg, Finset.sum_neg_distrib]
    simp_rw [hAsymm]
    ring
  have hip : ⟪Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x) (Matrix.toEuclideanLin A eLast), p⟫_ℝ =
      ∑ a : Fin N, A a.castSucc (Fin.last N) *
        (spatialMatrixToCLM (spatialOpToMatrix (fderiv ℝ γ₀ x))ᵀ p a) := by
    rw [spatialMatrixToCLM_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      jacGammaLiftMat_castSucc, jacGammaLiftMat_last, zero_mul, add_zero, eLast,
      EuclideanSpace.single, PiLp.ofLp_single, Matrix.transpose_apply, Finset.mul_sum]
    have hcol : ∀ a : Fin N,
        (∑ j : Fin N, A a.castSucc j.castSucc *
            Pi.single (M := fun _ : Fin (N + 1) ↦ ℝ) (Fin.last N) 1 j.castSucc) +
          A a.castSucc (Fin.last N) *
            Pi.single (M := fun _ : Fin (N + 1) ↦ ℝ) (Fin.last N) 1 (Fin.last N) =
          A a.castSucc (Fin.last N) := fun a ↦ by
      simp
    conv_lhs =>
      arg 2; ext i; arg 2; ext a
      rw [hcol]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [htr, real_inner_smul_left, hip]; ring

/-- Pointwise affine identity `G_{λμ}(X, p, r, x) = F_{λμ}(A + B + C, (p, β₀(x) - ⟨γ₀(x), p⟩), r,
(x, 0))` from Section 4.1 of `arXiv:2604.05578`. -/
theorem limitBellmanIsaacsTerm_eq_bellmanIsaacsTerm {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ)
    (lam : L) (mu : M) (X : Matrix (Fin N) (Fin N) ℝ) (p : SpatialVec N) (r : ℝ)
    (x : SpatialVec N) :
    limitBellmanIsaacsTerm (limitSigma σ γ₀ lam mu x)
        (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x)
        (limitCoeffC c lam mu x)
        (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x) X p r =
      bellmanIsaacsTerm (σ lam mu (rowVecToThin x 0)) (b lam mu (rowVecToThin x 0))
        (c lam mu (rowVecToThin x 0)) (f lam mu (rowVecToThin x 0))
        (limitLiftMat gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x p X)
        (limitLiftVec γ₀ β₀ x p) r := by
  let A₀ := (σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)
  have htrA : (A₀ * limitLiftMatA γ₀ x X).trace =
      (((limitSigma σ γ₀ lam mu x)ᵀ * limitSigma σ γ₀ lam mu x) * X).trace := by
    rw [limitSigma_transpose_mul_self, limitDiffMat_def, limitLiftMatA_def]
    calc (A₀ * ((obliqueProjMat γ₀ x)ᵀ * X * obliqueProjMat γ₀ x)).trace
        = ((A₀ * (obliqueProjMat γ₀ x)ᵀ) * (X * obliqueProjMat γ₀ x)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((X * obliqueProjMat γ₀ x) * (A₀ * (obliqueProjMat γ₀ x)ᵀ)).trace :=
            Matrix.trace_mul_comm _ _
      _ = (X * (obliqueProjMat γ₀ x * A₀ * (obliqueProjMat γ₀ x)ᵀ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((obliqueProjMat γ₀ x * A₀ * (obliqueProjMat γ₀ x)ᵀ) * X).trace :=
            Matrix.trace_mul_comm _ _
  have htrB :=
    trace_mul_limitLiftMatB (σ lam mu (rowVecToThin x 0)) gMinus gPlus γ₀ kPlus kMinus x p
  have htr_tot : (A₀ * limitLiftMat gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x p X).trace =
      (A₀ * limitLiftMatA γ₀ x X).trace +
        (A₀ * limitLiftMatB gMinus gPlus γ₀ kPlus kMinus x p).trace +
        (A₀ * limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x).trace := by
    rw [limitLiftMat_def, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add]
  have hbp : ⟪b lam mu (rowVecToThin x 0), limitLiftVec γ₀ β₀ x p⟫_ℝ =
      ⟪Matrix.toEuclideanLin (obliqueProjMat γ₀ x)
          ((thinSplitEquiv N).symm (b lam mu (rowVecToThin x 0))), p⟫_ℝ +
        (b lam mu (rowVecToThin x 0)).snd * β₀ x := by
    rw [limitLiftVec_apply, inner_obliqueProjMat_thinSplit_symm]
    simp only [rowVecToThin_apply, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial,
      WithLp.fst, WithLp.snd]
    rw [real_inner_comm p (γ₀ x)]
    ring
  rw [limitBellmanIsaacsTerm_def, bellmanIsaacsTerm_def, limitDriftVec_apply, limitCoeffC_apply,
    limitForcing_apply]
  change -(((limitSigma σ γ₀ lam mu x)ᵀ * limitSigma σ γ₀ lam mu x) * X).trace -
      ⟪Matrix.toEuclideanLin (obliqueProjMat γ₀ x)
          ((thinSplitEquiv N).symm (b lam mu (rowVecToThin x 0))) -
        (2 : ℝ) • Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x)
          (Matrix.toEuclideanLin A₀ (EuclideanSpace.single (Fin.last N) 1)) +
        A₀ (Fin.last N) (Fin.last N) • limitAuxVec gMinus gPlus γ₀ kPlus kMinus x, p⟫_ℝ +
      c lam mu (rowVecToThin x 0) * r -
      (f lam mu (rowVecToThin x 0) + (b lam mu (rowVecToThin x 0)).snd * β₀ x +
        (A₀ * limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x).trace) =
    -(A₀ * limitLiftMat gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x p X).trace -
      ⟪b lam mu (rowVecToThin x 0), limitLiftVec γ₀ β₀ x p⟫_ℝ +
      c lam mu (rowVecToThin x 0) * r - f lam mu (rowVecToThin x 0)
  rw [htr_tot, htrA, htrB, hbp, inner_add_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left]
  ring

/-- **Block-matrix lift identity** (Section 4.1 of `arXiv:2604.05578`, matrix form):
`G(X, p, r, x) = F(A + B + C, (p, β₀(x) - ⟨γ₀(x), p⟩), r, (x, 0))`. Under `\eqref{h.4}`,
`\eqref{h.5}`, and `\eqref{h.8}`, `∇ β₀`, `fderiv ℝ γ₀`, and `(gPlus x - gMinus x)⁻¹` match the
classical derivatives and reciprocal in the limit operator. -/
theorem limitBellmanIsaacs_eq_bellmanIsaacs {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ)
    (X : Matrix (Fin N) (Fin N) ℝ) (p : SpatialVec N) (r : ℝ) (x : SpatialVec N) :
    limitBellmanIsaacs σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus X p r x =
      bellmanIsaacs σ b c f
        (limitLiftMat gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x p X)
        (limitLiftVec γ₀ β₀ x p) r (rowVecToThin x 0) := by
  rw [limitBellmanIsaacs_def, bellmanIsaacs_def]
  simp_rw [limitBellmanIsaacsTerm_eq_bellmanIsaacsTerm]

/-- **Block-matrix lift identity** (operator form):
`G(x, r, p, X) = F((x, 0), r, (p, β₀(x) - ⟨γ₀(x), p⟩), thinMatrixToCLM (A + B + C))`. -/
theorem limitBellmanIsaacsOp_eq_bellmanIsaacsOp {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ)
    (x : SpatialVec N) (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) :
    limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x r p X =
      bellmanIsaacsOp σ b c f (rowVecToThin x 0) r (limitLiftVec γ₀ β₀ x p)
        (thinMatrixToCLM (limitLiftMat gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x p
          (spatialOpToMatrix X))) := by
  rw [limitBellmanIsaacsOp_eq, limitBellmanIsaacs_eq_bellmanIsaacs, bellmanIsaacs_thinMatrixToCLM]

end LimitOperatorAndLift

/-! ### Section 3: Regularity and Boundedness Predicate `\eqref{l.3}` -/

section LimitRegularityPredicate

/-- Regularity and boundedness condition `\eqref{l.3}` on `closure Ω` for the limit
Bellman–Isaacs coefficients `(\tilde σ_{λμ}, \tilde b_{λμ}, \tilde c_{λμ}, \tilde f_{λμ})`. -/
def IsLimitBellmanIsaacsRegular {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ) (C_tilde : ℝ) (ω_tilde : ℝ → ℝ) : Prop :=
  0 < C_tilde ∧ IsUniformModulus ω_tilde ∧
    (∀ (lam : L) (mu : M),
      ContinuousOn (limitSigma σ γ₀ lam mu) (closure Ω) ∧
      ContinuousOn (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu) (closure Ω) ∧
      ContinuousOn (limitCoeffC c lam mu) (closure Ω) ∧
      ContinuousOn (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu) (closure Ω)) ∧
    (∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
      ‖limitSigma σ γ₀ lam mu x‖ ≤ C_tilde ∧
      ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x‖ ≤ C_tilde ∧
      |limitCoeffC c lam mu x| ≤ C_tilde ∧
      |limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x| ≤ C_tilde) ∧
    (∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, ∀ (lam : L) (mu : M),
      ‖limitSigma σ γ₀ lam mu x - limitSigma σ γ₀ lam mu x'‖ ≤ C_tilde * ‖x - x'‖ ∧
      ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x -
        limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x'‖ ≤ C_tilde * ‖x - x'‖ ∧
      |limitCoeffC c lam mu x - limitCoeffC c lam mu x'| ≤ ω_tilde ‖x - x'‖ ∧
      |limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x -
        limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x'| ≤ ω_tilde ‖x - x'‖)

/-- Unfolding equality for `IsLimitBellmanIsaacsRegular`. -/
theorem isLimitBellmanIsaacsRegular_def {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ) (C_tilde : ℝ) (ω_tilde : ℝ → ℝ) :
    IsLimitBellmanIsaacsRegular Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
        C_tilde ω_tilde =
      (0 < C_tilde ∧ IsUniformModulus ω_tilde ∧
        (∀ (lam : L) (mu : M),
          ContinuousOn (limitSigma σ γ₀ lam mu) (closure Ω) ∧
          ContinuousOn (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu) (closure Ω) ∧
          ContinuousOn (limitCoeffC c lam mu) (closure Ω) ∧
          ContinuousOn (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu) (closure Ω)) ∧
        (∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
          ‖limitSigma σ γ₀ lam mu x‖ ≤ C_tilde ∧
          ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x‖ ≤ C_tilde ∧
          |limitCoeffC c lam mu x| ≤ C_tilde ∧
          |limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x| ≤ C_tilde) ∧
        (∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, ∀ (lam : L) (mu : M),
          ‖limitSigma σ γ₀ lam mu x - limitSigma σ γ₀ lam mu x'‖ ≤ C_tilde * ‖x - x'‖ ∧
          ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x -
            limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x'‖ ≤ C_tilde * ‖x - x'‖ ∧
          |limitCoeffC c lam mu x - limitCoeffC c lam mu x'| ≤ ω_tilde ‖x - x'‖ ∧
          |limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x -
            limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x'| ≤ ω_tilde ‖x - x'‖)) := by
  rw [IsLimitBellmanIsaacsRegular]

@[simp, grind =]
theorem isLimitBellmanIsaacsRegular_iff {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ} {C_tilde : ℝ} {ω_tilde : ℝ → ℝ} :
    IsLimitBellmanIsaacsRegular Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
        C_tilde ω_tilde ↔
      0 < C_tilde ∧ IsUniformModulus ω_tilde ∧
        (∀ (lam : L) (mu : M),
          ContinuousOn (limitSigma σ γ₀ lam mu) (closure Ω) ∧
          ContinuousOn (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu) (closure Ω) ∧
          ContinuousOn (limitCoeffC c lam mu) (closure Ω) ∧
          ContinuousOn (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu) (closure Ω)) ∧
        (∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
          ‖limitSigma σ γ₀ lam mu x‖ ≤ C_tilde ∧
          ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x‖ ≤ C_tilde ∧
          |limitCoeffC c lam mu x| ≤ C_tilde ∧
          |limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x| ≤ C_tilde) ∧
        (∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, ∀ (lam : L) (mu : M),
          ‖limitSigma σ γ₀ lam mu x - limitSigma σ γ₀ lam mu x'‖ ≤ C_tilde * ‖x - x'‖ ∧
          ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x -
            limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x'‖ ≤ C_tilde * ‖x - x'‖ ∧
          |limitCoeffC c lam mu x - limitCoeffC c lam mu x'| ≤ ω_tilde ‖x - x'‖ ∧
          |limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x -
            limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x'| ≤ ω_tilde ‖x - x'‖) := by
  rw [IsLimitBellmanIsaacsRegular]

end LimitRegularityPredicate

end Papers.arxiv_2604_05578
