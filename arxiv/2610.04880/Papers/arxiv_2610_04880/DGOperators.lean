module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianan Zeng and Wei Su, "A general synthetic
   iterative scheme with high-order spatial discretization for rarefied gas mixture flows",
   arXiv:2610.04880, https://arxiv.org/abs/2610.04880. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, analyses, and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2610_04880/README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# DG Discretization Operators, Block Linear Algebra, and LU-SGS Solvers

Formalization of the discontinuous Galerkin (DG) discretization operators, numerical flux,
element/face block matrices, energy positivity and invertibility, LU-SGS block sweeps, mass
projection `Π_h`, conservative moment vector `ψ_d`, and coupled macroscopic block mass matrix
from Sections 4.1–4.2 (`\label{sec:dg-cis-scheme}` & `\label{sec:dg-macro-scheme}`) of
Jianan Zeng and Wei Su, *A general synthetic iterative scheme with high-order spatial
discretization for rarefied gas mixture flows* (`arXiv:2610.04880`).

## Main declarations

* **Upwind kinetic numerical flux (`\eqref{eq:dg-kinetic-upwind}`)**:
  `xiPos`, `xiNeg`, `upwindFlux`,
  `xiPos_nonneg`, `xiNeg_nonpos`,
  `xiPos_add_xiNeg`, `xiPos_sub_xiNeg`,
  `xiPos_neg`, `xiNeg_neg`,
  `upwindFlux_consistent`, `upwindFlux_conservative`,
  `upwindFlux_of_nonneg`, `upwindFlux_of_nonpos`.
* **DG element and face block matrices (`\eqref{eq:dg-vdf-expansion}`,
  `\eqref{eq:dg-kinetic-blocks}`)**:
  `lagrangeExpansion`, `elementMassMatrix`,
  `collisionMatrix`, `volumeTransportMatrix`,
  `faceFluxMatrix`, `offDiagBlockMatrix`,
  `diagBlockMatrix`, `isSymm_elementMassMatrix`,
  `posSemidef_elementMassMatrix`, `isSymm_collisionMatrix`,
  `posSemidef_collisionMatrix`,
  `dotProduct_diagBlockMatrix_mulVec_eq`,
  `dotProduct_diagBlockMatrix_mulVec_pos`,
  `isUnit_det_diagBlockMatrix`.
* **Concrete 1D `P₁` element `[0, 1]` non-vacuity witness**:
  `p1UnitBasis`, `p1UnitFaceMeasures`,
  `p1UnitFaceNormals`, `p1Unit_ibp`,
  `p1Unit_diagBlockMatrix_energy_pos`.
* **LU-SGS forward and backward block sweeps (`\eqref{eq:dg-kinetic-sweeps}`)**:
  `lusgsForwardSweep`, `lusgsBackwardSweep`,
  `diag_mulVec_lusgsForwardSweep_add`,
  `diag_mulVec_lusgsBackwardSweep_add`,
  `lusgsForwardSweep_solves_lower`,
  `lusgsBackwardSweep_solves_upper`.
* **Mass projection `Π_h`, moment vector `ψ_d`, and coupled macroscopic block mass matrix
  (`Section 4.2`, `\eqref{eq:dg-hot-projection}`)**:
  `quadratureLoadVector`, `massProjection`,
  `massProjection_spec`, `massProjection_add`,
  `massProjection_smul`, `momentBasis`,
  `macroBlockMassMatrix`, `isSymm_macroBlockMassMatrix`,
  `det_macroBlockMassMatrix`, `isUnit_det_macroBlockMassMatrix`.

## Source correspondence

* `4_schemes.tex`:
  * Section 4.1:
    - `\eqref{eq:dg-vdf-expansion}`: `lagrangeExpansion`;
    - `\eqref{eq:dg-kinetic-upwind}`: `xiPos`, `xiNeg`, `upwindFlux`, consistency and
      conservation;
    - `\eqref{eq:dg-kinetic-blocks}`: `elementMassMatrix`, `collisionMatrix`,
      `volumeTransportMatrix`, `faceFluxMatrix`, `offDiagBlockMatrix`, `diagBlockMatrix`,
      quadratic energy positivity, and invertibility;
    - `\eqref{eq:dg-kinetic-sweeps}`: `lusgsForwardSweep`, `lusgsBackwardSweep`, row identities,
      and exact triangular block solves.
  * Section 4.2:
    - `\eqref{eq:dg-hot-projection}` and projection equation: `quadratureLoadVector`,
      `massProjection`, specification, and linearity;
    - Conservative moment vector `ψ_d`: `momentBasis`;
    - Coupled macroscopic block mass matrix `M_i^W = M_i ⊗ I_{d+2}`: `macroBlockMassMatrix`,
      symmetry, determinant identity, and invertibility.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_04880

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix Kronecker RealInnerProductSpace

section UpwindFlux

/-- Positive split of the normal velocity: `ξ_n⁺ = (ξ_n + |ξ_n|) / 2`. -/
def xiPos (ξn : ℝ) : ℝ := (ξn + |ξn|) / 2

theorem xiPos_def (ξn : ℝ) : xiPos ξn = (ξn + |ξn|) / 2 := rfl

/-- Negative split of the normal velocity: `ξ_n⁻ = (ξ_n - |ξ_n|) / 2`. -/
def xiNeg (ξn : ℝ) : ℝ := (ξn - |ξn|) / 2

theorem xiNeg_def (ξn : ℝ) : xiNeg ξn = (ξn - |ξn|) / 2 := rfl

/-- The positive normal-velocity split `ξ_n⁺` is always nonnegative. -/
theorem xiPos_nonneg (ξn : ℝ) : 0 ≤ xiPos ξn := by
  rw [xiPos_def]
  linarith [neg_le_abs ξn]

/-- The negative normal-velocity split `ξ_n⁻` is always nonpositive. -/
theorem xiNeg_nonpos (ξn : ℝ) : xiNeg ξn ≤ 0 := by
  rw [xiNeg_def]
  linarith [le_abs_self ξn]

/-- Sum of splits recovers the normal velocity: `ξ_n⁺ + ξ_n⁻ = ξ_n`. -/
@[simp, grind =]
theorem xiPos_add_xiNeg (ξn : ℝ) : xiPos ξn + xiNeg ξn = ξn := by
  rw [xiPos_def, xiNeg_def]
  ring

/-- Difference of splits equals the normal speed magnitude: `ξ_n⁺ - ξ_n⁻ = |ξ_n|`. -/
@[simp, grind =]
theorem xiPos_sub_xiNeg (ξn : ℝ) : xiPos ξn - xiNeg ξn = |ξn| := by
  rw [xiPos_def, xiNeg_def]
  ring

/-- Positive split under normal reversal: `(-ξ_n)⁺ = -ξ_n⁻`. -/
@[simp, grind =]
theorem xiPos_neg (ξn : ℝ) : xiPos (-ξn) = -xiNeg ξn := by
  rw [xiPos_def, xiNeg_def, abs_neg]
  ring

/-- Negative split under normal reversal: `(-ξ_n)⁻ = -ξ_n⁺`. -/
@[simp, grind =]
theorem xiNeg_neg (ξn : ℝ) : xiNeg (-ξn) = -xiPos ξn := by
  rw [xiNeg_def, xiPos_def, abs_neg]
  ring

/-- Positive split simplifies to `ξ_n` when `0 ≤ ξ_n`. -/
@[simp, grind =]
theorem xiPos_of_nonneg {ξn : ℝ} (h : 0 ≤ ξn) : xiPos ξn = ξn := by
  rw [xiPos_def, abs_of_nonneg h]
  ring

/-- Positive split vanishes when `ξ_n ≤ 0`. -/
@[simp, grind =]
theorem xiPos_of_nonpos {ξn : ℝ} (h : ξn ≤ 0) : xiPos ξn = 0 := by
  rw [xiPos_def, abs_of_nonpos h]
  ring

/-- Negative split vanishes when `0 ≤ ξ_n`. -/
@[simp, grind =]
theorem xiNeg_of_nonneg {ξn : ℝ} (h : 0 ≤ ξn) : xiNeg ξn = 0 := by
  rw [xiNeg_def, abs_of_nonneg h]
  ring

/-- Negative split simplifies to `ξ_n` when `ξ_n ≤ 0`. -/
@[simp, grind =]
theorem xiNeg_of_nonpos {ξn : ℝ} (h : ξn ≤ 0) : xiNeg ξn = ξn := by
  rw [xiNeg_def, abs_of_nonpos h]
  ring

/-- Upwind kinetic numerical flux `F̂ = ξ_n⁺ * f⁻ + ξ_n⁻ * f⁺` at a face with normal velocity
`ξ_n = ⟪ξ, n⟫`, interior trace `f⁻`, and exterior trace `f⁺`. -/
def upwindFlux (ξn fMinus fPlus : ℝ) : ℝ :=
  xiPos ξn * fMinus + xiNeg ξn * fPlus

theorem upwindFlux_def (ξn fMinus fPlus : ℝ) :
    upwindFlux ξn fMinus fPlus = xiPos ξn * fMinus + xiNeg ξn * fPlus :=
  rfl

/-- Consistency of the upwind numerical flux: equal interior and exterior traces `f` recover the
physical normal flux `ξ_n * f`. -/
@[simp, grind =]
theorem upwindFlux_consistent (ξn f : ℝ) : upwindFlux ξn f f = ξn * f := by
  rw [upwindFlux_def, ← add_mul, xiPos_add_xiNeg]

/-- Local conservation of the upwind numerical flux across opposite outward normals `ξ_n` and
`-ξ_n` with swapped interior/exterior traces. -/
theorem upwindFlux_conservative (ξn fMinus fPlus : ℝ) :
    upwindFlux ξn fMinus fPlus + upwindFlux (-ξn) fPlus fMinus = 0 := by
  rw [upwindFlux_def, upwindFlux_def, xiPos_neg, xiNeg_neg]
  ring

/-- On outflow faces (`0 ≤ ξ_n`), the upwind flux selects the interior trace `ξ_n * f⁻`. -/
@[simp, grind =]
theorem upwindFlux_of_nonneg {ξn : ℝ} (h : 0 ≤ ξn) (fMinus fPlus : ℝ) :
    upwindFlux ξn fMinus fPlus = ξn * fMinus := by
  rw [upwindFlux_def, xiPos_of_nonneg h, xiNeg_of_nonneg h, zero_mul, add_zero]

/-- On inflow faces (`ξ_n ≤ 0`), the upwind flux selects the exterior trace `ξ_n * f⁺`. -/
@[simp, grind =]
theorem upwindFlux_of_nonpos {ξn : ℝ} (h : ξn ≤ 0) (fMinus fPlus : ℝ) :
    upwindFlux ξn fMinus fPlus = ξn * fPlus := by
  rw [upwindFlux_def, xiPos_of_nonpos h, xiNeg_of_nonpos h, zero_mul, zero_add]

end UpwindFlux

section DGElementMatrices

/-- Local DG polynomial expansion `∑ b, c b * ℓ b x` on an element from expansion coefficients
`c : Fin Np → ℝ` and basis functions `ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ`. -/
def lagrangeExpansion {Np d : ℕ} (c : Fin Np → ℝ)
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ b : Fin Np, c b * ℓ b x

theorem lagrangeExpansion_def {Np d : ℕ} (c : Fin Np → ℝ)
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lagrangeExpansion c ℓ x = ∑ b : Fin Np, c b * ℓ b x :=
  rfl

@[simp, grind =]
theorem lagrangeExpansion_zero {Np d : ℕ} (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lagrangeExpansion (0 : Fin Np → ℝ) ℓ x = 0 := by
  simp [lagrangeExpansion_def]

/-- Linearity of `lagrangeExpansion` under vector addition of coefficients. -/
theorem lagrangeExpansion_add {Np d : ℕ} (c₁ c₂ : Fin Np → ℝ)
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lagrangeExpansion (c₁ + c₂) ℓ x =
      lagrangeExpansion c₁ ℓ x + lagrangeExpansion c₂ ℓ x := by
  simp only [lagrangeExpansion_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `lagrangeExpansion`. -/
theorem lagrangeExpansion_smul {Np d : ℕ} (α : ℝ) (c : Fin Np → ℝ)
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lagrangeExpansion (α • c) ℓ x = α * lagrangeExpansion c ℓ x := by
  simp only [lagrangeExpansion_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Element mass matrix `(M_i)_{ab} = ∫ x in Ω, ℓ a x * ℓ b x ∂μ`. -/
def elementMassMatrix {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (Fin Np) (Fin Np) ℝ :=
  Matrix.of fun a b ↦ ∫ x in Ω, ℓ a x * ℓ b x ∂μ

theorem elementMassMatrix_def {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) :
    elementMassMatrix Ω μ ℓ = Matrix.of fun a b ↦ ∫ x in Ω, ℓ a x * ℓ b x ∂μ :=
  rfl

@[simp, grind =]
theorem elementMassMatrix_apply {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (a b : Fin Np) :
    elementMassMatrix Ω μ ℓ a b = ∫ x in Ω, ℓ a x * ℓ b x ∂μ :=
  rfl

/-- Element collision-loss matrix `(C_i)_{ab} = ∫ x in Ω, ν x * ℓ a x * ℓ b x ∂μ`. -/
def collisionMatrix {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin Np) (Fin Np) ℝ :=
  Matrix.of fun a b ↦ ∫ x in Ω, ν x * ℓ a x * ℓ b x ∂μ

theorem collisionMatrix_def {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) :
    collisionMatrix Ω μ ν ℓ = Matrix.of fun a b ↦ ∫ x in Ω, ν x * ℓ a x * ℓ b x ∂μ :=
  rfl

@[simp, grind =]
theorem collisionMatrix_apply {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) (a b : Fin Np) :
    collisionMatrix Ω μ ν ℓ a b = ∫ x in Ω, ν x * ℓ a x * ℓ b x ∂μ :=
  rfl

/-- Volume transport matrix `(J^{vol}_{i,m})_{ab} = ∫ x in Ω, (fderiv ℝ (ℓ a) x ξ) * ℓ b x ∂μ`,
where `fderiv ℝ (ℓ a) x ξ` is the directional derivative `⟪ξ, ∇ℓ_a(x)⟫`. -/
def volumeTransportMatrix {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d))
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin Np) (Fin Np) ℝ :=
  Matrix.of fun a b ↦ ∫ x in Ω, fderiv ℝ (ℓ a) x ξ * ℓ b x ∂μ

theorem volumeTransportMatrix_def {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d))
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) :
    volumeTransportMatrix Ω μ ξ ℓ =
      Matrix.of fun a b ↦ ∫ x in Ω, fderiv ℝ (ℓ a) x ξ * ℓ b x ∂μ :=
  rfl

@[simp, grind =]
theorem volumeTransportMatrix_apply {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d))
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) (a b : Fin Np) :
    volumeTransportMatrix Ω μ ξ ℓ a b = ∫ x in Ω, fderiv ℝ (ℓ a) x ξ * ℓ b x ∂μ :=
  rfl

/-- Element face outflow matrix
`(J^{face}_{i,m})_{ab} = ∑ k, ∫ x in Γ k, xiPos ⟪ξ, n k x⟫ * ℓ a x * ℓ b x ∂(μS k)`. -/
def faceFluxMatrix {Np d Kf : ℕ} (Γ : Fin Kf → Set (EuclideanSpace ℝ (Fin d)))
    (μS : Fin Kf → Measure (EuclideanSpace ℝ (Fin d)))
    (n : Fin Kf → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (Fin Np) (Fin Np) ℝ :=
  Matrix.of fun a b ↦ ∑ k : Fin Kf, ∫ x in Γ k, xiPos ⟪ξ, n k x⟫ * ℓ a x * ℓ b x ∂(μS k)

theorem faceFluxMatrix_def {Np d Kf : ℕ} (Γ : Fin Kf → Set (EuclideanSpace ℝ (Fin d)))
    (μS : Fin Kf → Measure (EuclideanSpace ℝ (Fin d)))
    (n : Fin Kf → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) :
    faceFluxMatrix Γ μS n ξ ℓ =
      Matrix.of fun a b ↦ ∑ k : Fin Kf, ∫ x in Γ k, xiPos ⟪ξ, n k x⟫ * ℓ a x * ℓ b x ∂(μS k) :=
  rfl

@[simp, grind =]
theorem faceFluxMatrix_apply {Np d Kf : ℕ} (Γ : Fin Kf → Set (EuclideanSpace ℝ (Fin d)))
    (μS : Fin Kf → Measure (EuclideanSpace ℝ (Fin d)))
    (n : Fin Kf → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (a b : Fin Np) :
    faceFluxMatrix Γ μS n ξ ℓ a b =
      ∑ k : Fin Kf, ∫ x in Γ k, xiPos ⟪ξ, n k x⟫ * ℓ a x * ℓ b x ∂(μS k) :=
  rfl

/-- Off-diagonal element-coupling block
`(A_{ij,m})_{ab} = ∫ x in Γ_ij, xiNeg ⟪ξ, n_ij x⟫ * ℓ_i a x * ℓ_j b x ∂μS`. -/
def offDiagBlockMatrix {Np d : ℕ} (Γij : Set (EuclideanSpace ℝ (Fin d)))
    (μS : Measure (EuclideanSpace ℝ (Fin d)))
    (nij : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d))
    (ℓi ℓj : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin Np) (Fin Np) ℝ :=
  Matrix.of fun a b ↦ ∫ x in Γij, xiNeg ⟪ξ, nij x⟫ * ℓi a x * ℓj b x ∂μS

theorem offDiagBlockMatrix_def {Np d : ℕ} (Γij : Set (EuclideanSpace ℝ (Fin d)))
    (μS : Measure (EuclideanSpace ℝ (Fin d)))
    (nij : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d))
    (ℓi ℓj : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) :
    offDiagBlockMatrix Γij μS nij ξ ℓi ℓj =
      Matrix.of fun a b ↦ ∫ x in Γij, xiNeg ⟪ξ, nij x⟫ * ℓi a x * ℓj b x ∂μS :=
  rfl

@[simp, grind =]
theorem offDiagBlockMatrix_apply {Np d : ℕ} (Γij : Set (EuclideanSpace ℝ (Fin d)))
    (μS : Measure (EuclideanSpace ℝ (Fin d)))
    (nij : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d))
    (ℓi ℓj : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) (a b : Fin Np) :
    offDiagBlockMatrix Γij μS nij ξ ℓi ℓj a b =
      ∫ x in Γij, xiNeg ⟪ξ, nij x⟫ * ℓi a x * ℓj b x ∂μS :=
  rfl

/-- Diagonal implicit DG kinetic block
`A_{ii,m} = Δt⁻¹ • M_i + C_i - J^{vol}_{i,m} + J^{face}_{i,m}`. -/
def diagBlockMatrix {Np d Kf : ℕ} (Δt : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (Γ : Fin Kf → Set (EuclideanSpace ℝ (Fin d)))
    (μS : Fin Kf → Measure (EuclideanSpace ℝ (Fin d)))
    (n : Fin Kf → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (Fin Np) (Fin Np) ℝ :=
  Δt⁻¹ • elementMassMatrix Ω μ ℓ + collisionMatrix Ω μ ν ℓ -
    volumeTransportMatrix Ω μ ξ ℓ + faceFluxMatrix Γ μS n ξ ℓ

theorem diagBlockMatrix_def {Np d Kf : ℕ} (Δt : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (Γ : Fin Kf → Set (EuclideanSpace ℝ (Fin d)))
    (μS : Fin Kf → Measure (EuclideanSpace ℝ (Fin d)))
    (n : Fin Kf → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) :
    diagBlockMatrix Δt Ω μ ν Γ μS n ξ ℓ =
      Δt⁻¹ • elementMassMatrix Ω μ ℓ + collisionMatrix Ω μ ν ℓ -
        volumeTransportMatrix Ω μ ξ ℓ + faceFluxMatrix Γ μS n ξ ℓ :=
  rfl

/-- The element mass matrix `M_i` is symmetric. -/
theorem isSymm_elementMassMatrix {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) :
    (elementMassMatrix Ω μ ℓ).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, elementMassMatrix_apply, mul_comm]

/-- The element collision matrix `C_i` is symmetric. -/
theorem isSymm_collisionMatrix {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) :
    (collisionMatrix Ω μ ν ℓ).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, collisionMatrix_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

private lemma dotProduct_integralMatrix_mulVec {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (hInt : ∀ a b, IntegrableOn (fun x ↦ w x * ℓ a x * ℓ b x) Ω μ) (v : Fin Np → ℝ) :
    v ⬝ᵥ ((Matrix.of fun a b ↦ ∫ x in Ω, w x * ℓ a x * ℓ b x ∂μ) *ᵥ v) =
      ∫ x in Ω, w x * (lagrangeExpansion v ℓ x) ^ 2 ∂μ := by
  have hInt_term : ∀ a b : Fin Np,
      IntegrableOn (fun x ↦ w x * (v a * ℓ a x) * (v b * ℓ b x)) Ω μ := fun a b ↦ by
    have hEq : (fun x ↦ w x * (v a * ℓ a x) * (v b * ℓ b x)) =
        fun x ↦ (v a * v b) * (w x * ℓ a x * ℓ b x) := funext fun x ↦ by ring
    rw [hEq]
    exact (hInt a b).const_mul (v a * v b)
  have hSum_int : ∀ a : Fin Np,
      IntegrableOn (fun x ↦ ∑ b : Fin Np, w x * (v a * ℓ a x) * (v b * ℓ b x)) Ω μ :=
    fun a ↦ integrable_finsetSum Finset.univ fun b _ ↦ hInt_term a b
  calc
    v ⬝ᵥ ((Matrix.of fun a b ↦ ∫ x in Ω, w x * ℓ a x * ℓ b x ∂μ) *ᵥ v)
        = ∑ a : Fin Np, ∑ b : Fin Np, ∫ x in Ω, w x * (v a * ℓ a x) * (v b * ℓ b x) ∂μ := by
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [mul_left_comm, mul_comm _ (v a * v b), ← smul_eq_mul, ← integral_smul]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp only [smul_eq_mul]
          ring
    _ = ∑ a : Fin Np, ∫ x in Ω, ∑ b : Fin Np, w x * (v a * ℓ a x) * (v b * ℓ b x) ∂μ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← integral_finsetSum Finset.univ fun b _ ↦ hInt_term a b]
    _ = ∫ x in Ω, ∑ a : Fin Np, ∑ b : Fin Np, w x * (v a * ℓ a x) * (v b * ℓ b x) ∂μ := by
          rw [← integral_finsetSum Finset.univ fun a _ ↦ hSum_int a]
    _ = ∫ x in Ω, w x * (lagrangeExpansion v ℓ x) ^ 2 ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp only [lagrangeExpansion_def, sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          ring

/-- Quadratic form of the element mass matrix `M_i` equals the `L²` energy
`∫ x in Ω, (lagrangeExpansion v ℓ x) ^ 2 ∂μ`. -/
theorem dotProduct_elementMassMatrix_mulVec {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (hInt : ∀ a b, IntegrableOn (fun x ↦ ℓ a x * ℓ b x) Ω μ) (v : Fin Np → ℝ) :
    v ⬝ᵥ (elementMassMatrix Ω μ ℓ *ᵥ v) = ∫ x in Ω, (lagrangeExpansion v ℓ x) ^ 2 ∂μ := by
  have hInt' : ∀ a b, IntegrableOn (fun x ↦ (1 : ℝ) * ℓ a x * ℓ b x) Ω μ := fun a b ↦ by
    simpa [one_mul] using hInt a b
  simpa [elementMassMatrix_def] using
    dotProduct_integralMatrix_mulVec Ω μ (fun _ ↦ 1) ℓ hInt' v

/-- The element mass matrix `M_i` is positive semidefinite when basis products are integrable on
`Ω`. -/
theorem posSemidef_elementMassMatrix {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (hInt : ∀ a b, IntegrableOn (fun x ↦ ℓ a x * ℓ b x) Ω μ) :
    (elementMassMatrix Ω μ ℓ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_elementMassMatrix Ω μ ℓ)) fun v ↦ ?_
  simp only [star_trivial, dotProduct_elementMassMatrix_mulVec Ω μ ℓ hInt v]
  exact setIntegral_nonneg_of_ae (ae_of_all _ fun x ↦ sq_nonneg _)

/-- Quadratic form of the collision matrix `C_i` equals the `ν`-weighted `L²` energy
`∫ x in Ω, ν x * (lagrangeExpansion v ℓ x) ^ 2 ∂μ`. -/
theorem dotProduct_collisionMatrix_mulVec {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (hInt : ∀ a b, IntegrableOn (fun x ↦ ν x * ℓ a x * ℓ b x) Ω μ) (v : Fin Np → ℝ) :
    v ⬝ᵥ (collisionMatrix Ω μ ν ℓ *ᵥ v) = ∫ x in Ω, ν x * (lagrangeExpansion v ℓ x) ^ 2 ∂μ :=
  dotProduct_integralMatrix_mulVec Ω μ ν ℓ hInt v

/-- For a nonnegative collision frequency `0 ≤ ν x` on `Ω`, the collision matrix `C_i` is
positive semidefinite. -/
theorem posSemidef_collisionMatrix {Np d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : ∀ x ∈ Ω, 0 ≤ ν x) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (hInt : ∀ a b, IntegrableOn (fun x ↦ ν x * ℓ a x * ℓ b x) Ω μ)
    (hΩ : MeasurableSet Ω) :
    (collisionMatrix Ω μ ν ℓ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_collisionMatrix Ω μ ν ℓ)) fun v ↦ ?_
  simp only [star_trivial, dotProduct_collisionMatrix_mulVec Ω μ ν ℓ hInt v]
  exact setIntegral_nonneg hΩ fun x hx ↦ mul_nonneg (hν x hx) (sq_nonneg _)

/-- Quadratic form of the face outflow matrix `J^{face}_{i,m}` equals the boundary outflow energy
`∑ k, ∫ x in Γ k, xiPos ⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2 ∂(μS k)`. -/
theorem dotProduct_faceFluxMatrix_mulVec {Np d Kf : ℕ}
    (Γ : Fin Kf → Set (EuclideanSpace ℝ (Fin d)))
    (μS : Fin Kf → Measure (EuclideanSpace ℝ (Fin d)))
    (n : Fin Kf → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (hInt : ∀ k a b, IntegrableOn (fun x ↦ xiPos ⟪ξ, n k x⟫ * ℓ a x * ℓ b x) (Γ k) (μS k))
    (v : Fin Np → ℝ) :
    v ⬝ᵥ (faceFluxMatrix Γ μS n ξ ℓ *ᵥ v) =
      ∑ k : Fin Kf, ∫ x in Γ k, xiPos ⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2 ∂(μS k) := by
  have hSwap :
      v ⬝ᵥ (faceFluxMatrix Γ μS n ξ ℓ *ᵥ v) =
        ∑ k : Fin Kf, v ⬝ᵥ
          ((Matrix.of fun a b ↦ ∫ x in Γ k, xiPos ⟪ξ, n k x⟫ * ℓ a x * ℓ b x ∂(μS k)) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, faceFluxMatrix_apply, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul]
    calc
      ∑ a : Fin Np, ∑ b : Fin Np,
          ∑ k : Fin Kf, v a * ((∫ x in Γ k, xiPos ⟪ξ, n k x⟫ * ℓ a x * ℓ b x ∂(μS k)) * v b)
          = ∑ a : Fin Np, ∑ k : Fin Kf, ∑ b : Fin Np,
              v a * ((∫ x in Γ k, xiPos ⟪ξ, n k x⟫ * ℓ a x * ℓ b x ∂(μS k)) * v b) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ k : Fin Kf, ∑ a : Fin Np, ∑ b : Fin Np,
              v a * ((∫ x in Γ k, xiPos ⟪ξ, n k x⟫ * ℓ a x * ℓ b x ∂(μS k)) * v b) :=
            Finset.sum_comm
  rw [hSwap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact dotProduct_integralMatrix_mulVec (Γ k) (μS k) (fun x ↦ xiPos ⟪ξ, n k x⟫) ℓ (hInt k) v

/-- Quadratic energy identity for the diagonal implicit kinetic block `A_{ii,m}`: under the
divergence theorem integration-by-parts identity for `(1 / 2) * (lagrangeExpansion v ℓ)^2`,
`v ⬝ᵥ (A_{ii,m} *ᵥ v)` equals
`Δt⁻¹ * (v ⬝ᵥ M_i *ᵥ v) + (v ⬝ᵥ C_i *ᵥ v) + (1 / 2) * ∑ k, ∫_{Γ k} |⟪ξ, n_k⟫| (v_h)^2`. -/
theorem dotProduct_diagBlockMatrix_mulVec_eq {Np d Kf : ℕ} (Δt : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (Γ : Fin Kf → Set (EuclideanSpace ℝ (Fin d)))
    (μS : Fin Kf → Measure (EuclideanSpace ℝ (Fin d)))
    (n : Fin Kf → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (hFaceInt : ∀ k a b,
      IntegrableOn (fun x ↦ xiPos ⟪ξ, n k x⟫ * ℓ a x * ℓ b x) (Γ k) (μS k))
    (hFaceFullInt : ∀ k (v : Fin Np → ℝ),
      IntegrableOn (fun x ↦ ⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2) (Γ k) (μS k))
    (hFaceAbsInt : ∀ k (v : Fin Np → ℝ),
      IntegrableOn (fun x ↦ |⟪ξ, n k x⟫| * (lagrangeExpansion v ℓ x) ^ 2) (Γ k) (μS k))
    (v : Fin Np → ℝ)
    (hIBP : v ⬝ᵥ (volumeTransportMatrix Ω μ ξ ℓ *ᵥ v) =
      (1 / 2 : ℝ) * ∑ k : Fin Kf,
        ∫ x in Γ k, ⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2 ∂(μS k)) :
    v ⬝ᵥ (diagBlockMatrix Δt Ω μ ν Γ μS n ξ ℓ *ᵥ v) =
      Δt⁻¹ * (v ⬝ᵥ (elementMassMatrix Ω μ ℓ *ᵥ v)) +
        (v ⬝ᵥ (collisionMatrix Ω μ ν ℓ *ᵥ v)) +
        (1 / 2 : ℝ) *
          ∑ k : Fin Kf, ∫ x in Γ k, |⟪ξ, n k x⟫| * (lagrangeExpansion v ℓ x) ^ 2 ∂(μS k) := by
  have hFacePosInt : ∀ k : Fin Kf,
      IntegrableOn (fun x ↦ xiPos ⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2) (Γ k) (μS k) := by
    intro k
    have hEq : (fun x ↦ xiPos ⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2) =
        fun x ↦ (1 / 2 : ℝ) * (⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2) +
          (1 / 2 : ℝ) * (|⟪ξ, n k x⟫| * (lagrangeExpansion v ℓ x) ^ 2) := funext fun x ↦ by
      rw [xiPos_def]
      ring
    rw [hEq]
    exact ((hFaceFullInt k v).const_mul (1 / 2)).add ((hFaceAbsInt k v).const_mul (1 / 2))
  have hSplit :
      v ⬝ᵥ (diagBlockMatrix Δt Ω μ ν Γ μS n ξ ℓ *ᵥ v) =
        Δt⁻¹ * (v ⬝ᵥ (elementMassMatrix Ω μ ℓ *ᵥ v)) +
          (v ⬝ᵥ (collisionMatrix Ω μ ν ℓ *ᵥ v)) -
          v ⬝ᵥ (volumeTransportMatrix Ω μ ξ ℓ *ᵥ v) +
          v ⬝ᵥ (faceFluxMatrix Γ μS n ξ ℓ *ᵥ v) := by
    simp only [diagBlockMatrix_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hFaceCombine :
      v ⬝ᵥ (faceFluxMatrix Γ μS n ξ ℓ *ᵥ v) -
          v ⬝ᵥ (volumeTransportMatrix Ω μ ξ ℓ *ᵥ v) =
        (1 / 2 : ℝ) *
          ∑ k : Fin Kf, ∫ x in Γ k, |⟪ξ, n k x⟫| * (lagrangeExpansion v ℓ x) ^ 2 ∂(μS k) := by
    rw [dotProduct_faceFluxMatrix_mulVec Γ μS n ξ ℓ hFaceInt v, hIBP]
    have hTerm : ∀ k : Fin Kf,
        ∫ x in Γ k, xiPos ⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2 ∂(μS k) -
            ∫ x in Γ k, (1 / 2 : ℝ) * (⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2) ∂(μS k) =
          ∫ x in Γ k, (1 / 2 : ℝ) * (|⟪ξ, n k x⟫| * (lagrangeExpansion v ℓ x) ^ 2) ∂(μS k) :=
      fun k ↦ by
        rw [← integral_sub (hFacePosInt k) ((hFaceFullInt k v).const_mul (1 / 2))]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [xiPos_def]
        ring
    have hPull : ∀ (k : Fin Kf) (g : EuclideanSpace ℝ (Fin d) → ℝ),
        (1 / 2 : ℝ) * ∫ x in Γ k, g x ∂(μS k) = ∫ x in Γ k, (1 / 2 : ℝ) * g x ∂(μS k) :=
      fun k g ↦ by
        rw [← smul_eq_mul (1 / 2 : ℝ), ← integral_smul]
        rfl
    calc
      ∑ k : Fin Kf,
          ∫ x in Γ k, xiPos ⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2 ∂(μS k) -
          (1 / 2 : ℝ) * ∑ k : Fin Kf,
            ∫ x in Γ k, ⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2 ∂(μS k)
          = ∑ k : Fin Kf,
              (∫ x in Γ k, xiPos ⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2 ∂(μS k) -
                ∫ x in Γ k, (1 / 2 : ℝ) *
                  (⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2) ∂(μS k)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hPull k _]
      _ = ∑ k : Fin Kf,
            ∫ x in Γ k, (1 / 2 : ℝ) * (|⟪ξ, n k x⟫| * (lagrangeExpansion v ℓ x) ^ 2) ∂(μS k) :=
            Finset.sum_congr rfl fun k _ ↦ hTerm k
      _ = (1 / 2 : ℝ) *
            ∑ k : Fin Kf, ∫ x in Γ k, |⟪ξ, n k x⟫| * (lagrangeExpansion v ℓ x) ^ 2 ∂(μS k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ (hPull k _).symm
  linarith [hSplit, hFaceCombine]

/-- Strict positivity of the quadratic energy `v ⬝ᵥ (A_{ii,m} *ᵥ v)` for all nonzero vectors
`v ≠ 0`, when `Δt > 0`, `ν ≥ 0`, and the element mass matrix `M_i` is positive definite. -/
theorem dotProduct_diagBlockMatrix_mulVec_pos {Np d Kf : ℕ} {Δt : ℝ} (hΔt : 0 < Δt)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {ν : EuclideanSpace ℝ (Fin d) → ℝ} (hν : ∀ x ∈ Ω, 0 ≤ ν x)
    (Γ : Fin Kf → Set (EuclideanSpace ℝ (Fin d)))
    (μS : Fin Kf → Measure (EuclideanSpace ℝ (Fin d)))
    (n : Fin Kf → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (hM : (elementMassMatrix Ω μ ℓ).PosDef)
    (hColInt : ∀ a b, IntegrableOn (fun x ↦ ν x * ℓ a x * ℓ b x) Ω μ) (hΩ : MeasurableSet Ω)
    (hFaceInt : ∀ k a b,
      IntegrableOn (fun x ↦ xiPos ⟪ξ, n k x⟫ * ℓ a x * ℓ b x) (Γ k) (μS k))
    (hFaceFullInt : ∀ k (v : Fin Np → ℝ),
      IntegrableOn (fun x ↦ ⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2) (Γ k) (μS k))
    (hFaceAbsInt : ∀ k (v : Fin Np → ℝ),
      IntegrableOn (fun x ↦ |⟪ξ, n k x⟫| * (lagrangeExpansion v ℓ x) ^ 2) (Γ k) (μS k))
    {v : Fin Np → ℝ} (hv : v ≠ 0)
    (hIBP : v ⬝ᵥ (volumeTransportMatrix Ω μ ξ ℓ *ᵥ v) =
      (1 / 2 : ℝ) * ∑ k : Fin Kf,
        ∫ x in Γ k, ⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2 ∂(μS k)) :
    0 < v ⬝ᵥ (diagBlockMatrix Δt Ω μ ν Γ μS n ξ ℓ *ᵥ v) := by
  have hEnergy := dotProduct_diagBlockMatrix_mulVec_eq Δt Ω μ ν Γ μS n ξ ℓ hFaceInt
    hFaceFullInt hFaceAbsInt v hIBP
  have hM_pos : 0 < Δt⁻¹ * (v ⬝ᵥ (elementMassMatrix Ω μ ℓ *ᵥ v)) := by
    have hM' := hM.dotProduct_mulVec_pos hv
    simp only [star_trivial] at hM'
    exact mul_pos (inv_pos.mpr hΔt) hM'
  have hC_nonneg : 0 ≤ v ⬝ᵥ (collisionMatrix Ω μ ν ℓ *ᵥ v) := by
    have hC := (posSemidef_collisionMatrix Ω μ hν ℓ hColInt hΩ).dotProduct_mulVec_nonneg v
    simpa only [star_trivial] using hC
  have hFace_nonneg : 0 ≤ (1 / 2 : ℝ) *
      ∑ k : Fin Kf, ∫ x in Γ k, |⟪ξ, n k x⟫| * (lagrangeExpansion v ℓ x) ^ 2 ∂(μS k) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact setIntegral_nonneg_of_ae (ae_of_all _ fun x ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
  linarith

/-- Invertibility of the diagonal implicit kinetic block `A_{ii,m}`: since its quadratic form is
strictly positive on every nonzero vector, `(A_{ii,m}).mulVec` is injective and `IsUnit A.det`. -/
theorem isUnit_det_diagBlockMatrix {Np d Kf : ℕ} {Δt : ℝ} (hΔt : 0 < Δt)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {ν : EuclideanSpace ℝ (Fin d) → ℝ} (hν : ∀ x ∈ Ω, 0 ≤ ν x)
    (Γ : Fin Kf → Set (EuclideanSpace ℝ (Fin d)))
    (μS : Fin Kf → Measure (EuclideanSpace ℝ (Fin d)))
    (n : Fin Kf → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (hM : (elementMassMatrix Ω μ ℓ).PosDef)
    (hColInt : ∀ a b, IntegrableOn (fun x ↦ ν x * ℓ a x * ℓ b x) Ω μ) (hΩ : MeasurableSet Ω)
    (hFaceInt : ∀ k a b,
      IntegrableOn (fun x ↦ xiPos ⟪ξ, n k x⟫ * ℓ a x * ℓ b x) (Γ k) (μS k))
    (hFaceFullInt : ∀ k (v : Fin Np → ℝ),
      IntegrableOn (fun x ↦ ⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2) (Γ k) (μS k))
    (hFaceAbsInt : ∀ k (v : Fin Np → ℝ),
      IntegrableOn (fun x ↦ |⟪ξ, n k x⟫| * (lagrangeExpansion v ℓ x) ^ 2) (Γ k) (μS k))
    (hIBP : ∀ v : Fin Np → ℝ, v ⬝ᵥ (volumeTransportMatrix Ω μ ξ ℓ *ᵥ v) =
      (1 / 2 : ℝ) * ∑ k : Fin Kf,
        ∫ x in Γ k, ⟪ξ, n k x⟫ * (lagrangeExpansion v ℓ x) ^ 2 ∂(μS k)) :
    IsUnit (diagBlockMatrix Δt Ω μ ν Γ μS n ξ ℓ).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u w huw
  by_contra hne
  have hsub : u - w ≠ 0 := sub_ne_zero.mpr hne
  have hpos := dotProduct_diagBlockMatrix_mulVec_pos hΔt Ω μ hν Γ μS n ξ ℓ hM hColInt hΩ
    hFaceInt hFaceFullInt hFaceAbsInt hsub (hIBP (u - w))
  have hzero : diagBlockMatrix Δt Ω μ ν Γ μS n ξ ℓ *ᵥ (u - w) = 0 := by
    rw [Matrix.mulVec_sub, huw, sub_self]
  rw [hzero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

end DGElementMatrices

section Concrete1DP1Witness

/-- Nodal `P₁` basis functions on the 1D reference element `[0, 1] ⊂ EuclideanSpace ℝ (Fin 1)`:
`ℓ₀(x) = 1 - x 0` and `ℓ₁(x) = x 0`. -/
def p1UnitBasis (a : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if a = 0 then 1 - x 0 else x 0

theorem p1UnitBasis_def (a : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    p1UnitBasis a x = if a = 0 then 1 - x 0 else x 0 :=
  rfl

@[simp, grind =]
theorem p1UnitBasis_zero (x : EuclideanSpace ℝ (Fin 1)) : p1UnitBasis 0 x = 1 - x 0 := rfl

@[simp, grind =]
theorem p1UnitBasis_one (x : EuclideanSpace ℝ (Fin 1)) : p1UnitBasis 1 x = x 0 := by
  simp [p1UnitBasis_def]

/-- Boundary Dirac surface measures on the two endpoints `{0}` and `{1}` of the 1D unit
interval in `EuclideanSpace ℝ (Fin 1)`. -/
def p1UnitFaceMeasures (k : Fin 2) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  if k = 0 then Measure.dirac 0 else Measure.dirac (EuclideanSpace.single 0 1)

/-- Outward unit normals on the two endpoints of `[0, 1]`: `-1` at `x = 0` and `+1` at `x = 1`.
-/
def p1UnitFaceNormals (k : Fin 2) (_ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  if k = 0 then EuclideanSpace.single 0 (-1) else EuclideanSpace.single 0 1

/-- Boundary face sets for `[0, 1]` in `EuclideanSpace ℝ (Fin 1)`. -/
def p1UnitFaces (k : Fin 2) : Set (EuclideanSpace ℝ (Fin 1)) :=
  if k = 0 then {0} else {EuclideanSpace.single 0 1}

/-- The 1D unit interval `{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 0 1}`. -/
def p1UnitDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

private def eucl1ToReal : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma volume_preserving_eucl1ToReal :
    MeasurePreserving eucl1ToReal volume volume := by
  change MeasurePreserving ((MeasurableEquiv.funUnique (Fin 1) ℝ) ∘ WithLp.ofLp) volume volume
  exact (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

private lemma preimage_eucl1ToReal_Icc :
    eucl1ToReal ⁻¹' Set.Icc (0 : ℝ) 1 = p1UnitDomain := by
  ext x
  simp [eucl1ToReal, p1UnitDomain]

private lemma setIntegral_p1UnitDomain (f : ℝ → ℝ) :
    (∫ x in p1UnitDomain, f (x 0)) = ∫ t in (0 : ℝ)..1, f t := by
  have hEmb : MeasurableEmbedding eucl1ToReal := eucl1ToReal.measurableEmbedding
  have hEq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) = fun x ↦ f (eucl1ToReal x) := by
    ext x
    simp [eucl1ToReal]
  have hPre :
      (∫ x in p1UnitDomain, f (x 0)) = ∫ t in Set.Icc (0 : ℝ) 1, f t := by
    rw [hEq, ← preimage_eucl1ToReal_Icc]
    exact volume_preserving_eucl1ToReal.setIntegral_preimage_emb hEmb f (Set.Icc 0 1)
  rw [hPre, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    setIntegral_congr_set Ioc_ae_eq_Icc]

private lemma integrableOn_p1UnitDomain_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) p1UnitDomain := by
  have hEmb : MeasurableEmbedding eucl1ToReal := eucl1ToReal.measurableEmbedding
  have hEq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) = f ∘ eucl1ToReal := by
    ext x
    simp [eucl1ToReal]
  rw [hEq, ← preimage_eucl1ToReal_Icc,
    volume_preserving_eucl1ToReal.integrableOn_comp_preimage hEmb]
  exact hf.continuousOn.integrableOn_Icc

private lemma fderiv_p1UnitBasis (a : Fin 2) (x ξ : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (p1UnitBasis a) x ξ = (if a = 0 then -1 else 1) * ξ 0 := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (if a = 0 then (-1 : ℝ) else 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0 ∘L
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
  have hHas : HasFDerivAt (p1UnitBasis a) L x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hDiff : ∀ h : EuclideanSpace ℝ (Fin 1),
        p1UnitBasis a (x + h) - p1UnitBasis a x - L h = 0 := by
      intro h
      fin_cases a
      · simp [L, p1UnitBasis_zero]
      · simp [L, p1UnitBasis_one]
    simp_rw [hDiff]
    exact Asymptotics.isLittleO_zero _ _
  rw [hHas.fderiv]
  fin_cases a <;> simp [L]

/-- Exact element mass matrix of the `P₁` basis on `[0, 1]`:
`M₀₀ = M₁₁ = 1 / 3` and `M₀₁ = M₁₀ = 1 / 6`. -/
theorem p1UnitMassMatrix_entries :
    elementMassMatrix p1UnitDomain volume p1UnitBasis 0 0 = 1 / 3 ∧
      elementMassMatrix p1UnitDomain volume p1UnitBasis 0 1 = 1 / 6 ∧
      elementMassMatrix p1UnitDomain volume p1UnitBasis 1 0 = 1 / 6 ∧
      elementMassMatrix p1UnitDomain volume p1UnitBasis 1 1 = 1 / 3 := by
  have h00 : (∫ t in (0 : ℝ)..1, (1 - t) * (1 - t)) = 1 / 3 := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 3 / 3) ((1 - t) * (1 - t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa [Pi.sub_def] using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      convert ((h1.pow 3).neg.div_const 3) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  have h01 : (∫ t in (0 : ℝ)..1, (1 - t) * t) = 1 / 6 := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - s ^ 3 / 3) ((1 - t) * t) t := fun t _ ↦ by
      convert (((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 3)) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  have h11 : (∫ t in (0 : ℝ)..1, t * t) = 1 / 3 := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t * t) t := fun t _ ↦ by
      convert ((hasDerivAt_pow 3 t).div_const 3) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [elementMassMatrix_apply, p1UnitBasis_zero] using
      (setIntegral_p1UnitDomain fun t ↦ (1 - t) * (1 - t)).trans h00
  · simpa [elementMassMatrix_apply, p1UnitBasis_zero, p1UnitBasis_one] using
      (setIntegral_p1UnitDomain fun t ↦ (1 - t) * t).trans h01
  · simpa [elementMassMatrix_apply, p1UnitBasis_zero, p1UnitBasis_one, mul_comm] using
      (setIntegral_p1UnitDomain fun t ↦ (1 - t) * t).trans h01
  · simpa [elementMassMatrix_apply, p1UnitBasis_one] using
      (setIntegral_p1UnitDomain fun t ↦ t * t).trans h11

/-- Positive definiteness of the 1D `P₁` element mass matrix on `[0, 1]`. -/
theorem posDef_p1UnitMassMatrix : (elementMassMatrix p1UnitDomain volume p1UnitBasis).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_elementMassMatrix p1UnitDomain volume p1UnitBasis))
    fun v hv ↦ ?_
  obtain ⟨h00, h01, h10, h11⟩ := p1UnitMassMatrix_entries
  have hQuad :
      star v ⬝ᵥ (elementMassMatrix p1UnitDomain volume p1UnitBasis *ᵥ v) =
        (v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2) / 3 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h01, h10, h11]
    ring
  rw [hQuad]
  have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv
    ext i
    fin_cases i <;> simp [hboth.1, hboth.2]
  have hSq : 0 < v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2 := by
    have hId : v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2 = (v 0 + v 1 / 2) ^ 2 + 3 / 4 * v 1 ^ 2 := by ring
    rcases hv01 with h0 | h1
    · by_cases h1' : v 1 = 0
      · rw [h1']
        nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_pos_of_ne_zero h1', sq_nonneg (v 0 + v 1 / 2)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 + v 1 / 2)]
  linarith

/-- Exact 1D FTC integration-by-parts identity for the `P₁` element `[0, 1]` with boundary
Dirac measures at `{0}` and `{1}` and outward normals `-1` and `+1`. -/
theorem p1Unit_ibp (ξ : EuclideanSpace ℝ (Fin 1)) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (volumeTransportMatrix p1UnitDomain volume ξ p1UnitBasis *ᵥ v) =
      (1 / 2 : ℝ) * ∑ k : Fin 2,
        ∫ x in p1UnitFaces k,
          ⟪ξ, p1UnitFaceNormals k x⟫ * (lagrangeExpansion v p1UnitBasis x) ^ 2
          ∂(p1UnitFaceMeasures k) := by
  have hLhs :
      v ⬝ᵥ (volumeTransportMatrix p1UnitDomain volume ξ p1UnitBasis *ᵥ v) =
        ξ 0 * ((v 1 ^ 2 - v 0 ^ 2) / 2) := by
    have h0 : ∫ x in p1UnitDomain, (1 - x 0) = (1 / 2 : ℝ) := by
      rw [setIntegral_p1UnitDomain fun t ↦ 1 - t]
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t :=
        fun t _ ↦ by
          have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
          have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) ((2 : ℕ) * t ^ (2 - 1) / 2) t :=
            (hasDerivAt_pow 2 t).div_const 2
          convert h1.sub h2 using 1
          ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      norm_num
    have h1 : ∫ x in p1UnitDomain, x 0 = (1 / 2 : ℝ) := by
      rw [setIntegral_p1UnitDomain fun t ↦ t]
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
        fun t _ ↦ by
          convert ((hasDerivAt_pow 2 t).div_const 2) using 1
          ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      norm_num
    have hJ00 : volumeTransportMatrix p1UnitDomain volume ξ p1UnitBasis 0 0 = -(ξ 0 / 2) := by
      rw [volumeTransportMatrix_apply]
      have hEq : (fun x ↦ fderiv ℝ (p1UnitBasis 0) x ξ * p1UnitBasis 0 x) =
          fun x ↦ (-ξ 0) • (1 - x 0) := funext fun x ↦ by
        rw [fderiv_p1UnitBasis, p1UnitBasis_zero]
        simp only [↓reduceIte, smul_eq_mul]
        ring
      rw [hEq, integral_smul, h0]
      simp only [smul_eq_mul]
      ring
    have hJ01 : volumeTransportMatrix p1UnitDomain volume ξ p1UnitBasis 0 1 = -(ξ 0 / 2) := by
      rw [volumeTransportMatrix_apply]
      have hEq : (fun x ↦ fderiv ℝ (p1UnitBasis 0) x ξ * p1UnitBasis 1 x) =
          fun x ↦ (-ξ 0) • (x 0) := funext fun x ↦ by
        rw [fderiv_p1UnitBasis, p1UnitBasis_one]
        simp only [↓reduceIte, smul_eq_mul]
        ring
      rw [hEq, integral_smul, h1]
      simp only [smul_eq_mul]
      ring
    have hJ10 : volumeTransportMatrix p1UnitDomain volume ξ p1UnitBasis 1 0 = ξ 0 / 2 := by
      rw [volumeTransportMatrix_apply]
      have hEq : (fun x ↦ fderiv ℝ (p1UnitBasis 1) x ξ * p1UnitBasis 0 x) =
          fun x ↦ (ξ 0) • (1 - x 0) := funext fun x ↦ by
        rw [fderiv_p1UnitBasis, p1UnitBasis_zero]
        simp only [Fin.reduceEq, ↓reduceIte, smul_eq_mul]
        ring
      rw [hEq, integral_smul, h0]
      simp only [smul_eq_mul]
      ring
    have hJ11 : volumeTransportMatrix p1UnitDomain volume ξ p1UnitBasis 1 1 = ξ 0 / 2 := by
      rw [volumeTransportMatrix_apply]
      have hEq : (fun x ↦ fderiv ℝ (p1UnitBasis 1) x ξ * p1UnitBasis 1 x) =
          fun x ↦ (ξ 0) • (x 0) := funext fun x ↦ by
        rw [fderiv_p1UnitBasis, p1UnitBasis_one]
        simp only [Fin.reduceEq, ↓reduceIte, smul_eq_mul]
        ring
      rw [hEq, integral_smul, h1]
      simp only [smul_eq_mul]
      ring
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hJ00, hJ01, hJ10, hJ11]
    ring
  have hRhs :
      (1 / 2 : ℝ) * ∑ k : Fin 2,
        ∫ x in p1UnitFaces k,
          ⟪ξ, p1UnitFaceNormals k x⟫ * (lagrangeExpansion v p1UnitBasis x) ^ 2
          ∂(p1UnitFaceMeasures k) =
        ξ 0 * ((v 1 ^ 2 - v 0 ^ 2) / 2) := by
    rw [Fin.sum_univ_two]
    have hk0 :
        ∫ x in p1UnitFaces 0,
          ⟪ξ, p1UnitFaceNormals 0 x⟫ * (lagrangeExpansion v p1UnitBasis x) ^ 2
          ∂(p1UnitFaceMeasures 0) = -ξ 0 * v 0 ^ 2 := by
      simp only [p1UnitFaces, p1UnitFaceMeasures, ↓reduceIte, setIntegral_dirac,
        Set.mem_singleton_iff, p1UnitFaceNormals, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        PiLp.zero_apply, PiLp.single_apply, lagrangeExpansion_def, Fin.sum_univ_two,
        p1UnitBasis_zero, p1UnitBasis_one]
      ring
    have hk1 :
        ∫ x in p1UnitFaces 1,
          ⟪ξ, p1UnitFaceNormals 1 x⟫ * (lagrangeExpansion v p1UnitBasis x) ^ 2
          ∂(p1UnitFaceMeasures 1) = ξ 0 * v 1 ^ 2 := by
      simp only [p1UnitFaces, p1UnitFaceMeasures, Fin.reduceEq, ↓reduceIte, setIntegral_dirac,
        Set.mem_singleton_iff, p1UnitFaceNormals, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        PiLp.single_apply, lagrangeExpansion_def, Fin.sum_univ_two, p1UnitBasis_zero,
        p1UnitBasis_one]
      ring
    rw [hk0, hk1]
    ring
  exact hLhs.trans hRhs.symm

private lemma integrableOn_dirac_singleton (p : EuclideanSpace ℝ (Fin 1))
    (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    IntegrableOn g {p} (Measure.dirac p) := by
  rw [IntegrableOn, Measure.restrict_singleton, Measure.dirac_apply' p (measurableSet_singleton p),
    Set.indicator_of_mem (Set.mem_singleton p), Pi.one_apply, one_smul]
  exact integrable_dirac (by simp)

/-- Non-vacuity witness on the 1D `P₁` reference element `[0, 1]`: for `0 < Δt`, constant `ν ≥ 0`,
and any velocity `ξ` and nonzero coefficient vector `v ≠ 0`, `diagBlockMatrix` has strictly
positive quadratic energy `0 < v ⬝ᵥ (A_{ii,m} *ᵥ v)` and invertible determinant `IsUnit A.det`
with zero external assumptions. -/
theorem p1Unit_diagBlockMatrix_energy_pos {Δt ν₀ : ℝ} (hΔt : 0 < Δt) (hν₀ : 0 ≤ ν₀)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    (∀ {v : Fin 2 → ℝ}, v ≠ 0 →
      0 < v ⬝ᵥ (diagBlockMatrix Δt p1UnitDomain volume (fun _ ↦ ν₀)
        p1UnitFaces p1UnitFaceMeasures p1UnitFaceNormals ξ p1UnitBasis *ᵥ v)) ∧
      IsUnit (diagBlockMatrix Δt p1UnitDomain volume (fun _ ↦ ν₀)
        p1UnitFaces p1UnitFaceMeasures p1UnitFaceNormals ξ p1UnitBasis).det := by
  have hΩ : MeasurableSet p1UnitDomain := by
    rw [← preimage_eucl1ToReal_Icc]
    exact measurableSet_Icc.preimage eucl1ToReal.measurable
  have hColInt : ∀ a b : Fin 2,
      IntegrableOn (fun x ↦ ν₀ * p1UnitBasis a x * p1UnitBasis b x) p1UnitDomain := fun a b ↦ by
    fin_cases a <;> fin_cases b
    · simpa [p1UnitBasis_zero] using
        integrableOn_p1UnitDomain_continuous (f := fun t ↦ ν₀ * (1 - t) * (1 - t)) (by fun_prop)
    · simpa [p1UnitBasis_zero, p1UnitBasis_one] using
        integrableOn_p1UnitDomain_continuous (f := fun t ↦ ν₀ * (1 - t) * t) (by fun_prop)
    · simpa [p1UnitBasis_zero, p1UnitBasis_one] using
        integrableOn_p1UnitDomain_continuous (f := fun t ↦ ν₀ * t * (1 - t)) (by fun_prop)
    · simpa [p1UnitBasis_one] using
        integrableOn_p1UnitDomain_continuous (f := fun t ↦ ν₀ * t * t) (by fun_prop)
  have hFaceInt : ∀ k a b : Fin 2,
      IntegrableOn (fun x ↦ xiPos ⟪ξ, p1UnitFaceNormals k x⟫ * p1UnitBasis a x * p1UnitBasis b x)
        (p1UnitFaces k) (p1UnitFaceMeasures k) := fun k a b ↦ by
    fin_cases k
    · exact integrableOn_dirac_singleton 0 _
    · exact integrableOn_dirac_singleton (EuclideanSpace.single 0 1) _
  have hFaceFullInt : ∀ (k : Fin 2) (v : Fin 2 → ℝ),
      IntegrableOn (fun x ↦ ⟪ξ, p1UnitFaceNormals k x⟫ *
        (lagrangeExpansion v p1UnitBasis x) ^ 2) (p1UnitFaces k) (p1UnitFaceMeasures k) :=
    fun k v ↦ by
      fin_cases k
      · exact integrableOn_dirac_singleton 0 _
      · exact integrableOn_dirac_singleton (EuclideanSpace.single 0 1) _
  have hFaceAbsInt : ∀ (k : Fin 2) (v : Fin 2 → ℝ),
      IntegrableOn (fun x ↦ |⟪ξ, p1UnitFaceNormals k x⟫| *
        (lagrangeExpansion v p1UnitBasis x) ^ 2) (p1UnitFaces k) (p1UnitFaceMeasures k) :=
    fun k v ↦ by
      fin_cases k
      · exact integrableOn_dirac_singleton 0 _
      · exact integrableOn_dirac_singleton (EuclideanSpace.single 0 1) _
  refine ⟨fun {v} hv ↦ dotProduct_diagBlockMatrix_mulVec_pos hΔt p1UnitDomain volume
      (fun _ _ ↦ hν₀) p1UnitFaces p1UnitFaceMeasures p1UnitFaceNormals ξ p1UnitBasis
      posDef_p1UnitMassMatrix hColInt hΩ hFaceInt hFaceFullInt hFaceAbsInt hv
      (p1Unit_ibp ξ v),
    isUnit_det_diagBlockMatrix hΔt p1UnitDomain volume (fun _ _ ↦ hν₀) p1UnitFaces
      p1UnitFaceMeasures p1UnitFaceNormals ξ p1UnitBasis posDef_p1UnitMassMatrix hColInt hΩ
      hFaceInt hFaceFullInt hFaceAbsInt (p1Unit_ibp ξ)⟩

end Concrete1DP1Witness

section LUSGSSweeps

/-- Recursive prefix builder for the forward LU-SGS sweep (`0, ..., k - 1`). -/
def lusgsForwardAux {N Np : ℕ} (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (R : Fin N → Fin Np → ℝ) : (k : ℕ) → (Fin k → Fin Np → ℝ)
  | 0 => finZeroElim
  | k + 1 =>
    let prev := lusgsForwardAux A R k
    if hk : k < N then
      let ik : Fin N := ⟨k, hk⟩
      let cur : Fin Np → ℝ := (A ik ik)⁻¹ *ᵥ
        (R ik - ∑ j : Fin k, A ik ⟨j.1, Nat.lt_trans j.2 hk⟩ *ᵥ prev j)
      Fin.snoc prev cur
    else
      Fin.snoc prev 0

private lemma lusgsForwardAux_cast {N Np : ℕ} (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (R : Fin N → Fin Np → ℝ) {k m : ℕ} (hkm : k ≤ m) (j : Fin k) :
    lusgsForwardAux A R m ⟨j.1, Nat.lt_of_lt_of_le j.2 hkm⟩ = lusgsForwardAux A R k j := by
  induction m with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0
    exact Fin.elim0 j
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · have hle : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hlt_m : j.1 < m := Nat.lt_of_lt_of_le j.2 hle
      dsimp only [lusgsForwardAux]
      split_ifs <;>
        exact (Fin.snoc_castSucc (α := fun _ ↦ Fin Np → ℝ) _ _ ⟨j.1, hlt_m⟩).trans (ih hle)

private lemma lusgsForwardAux_step {N Np : ℕ} (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (R : Fin N → Fin Np → ℝ) {k : ℕ} (hk : k < N) :
    let ik : Fin N := ⟨k, hk⟩
    lusgsForwardAux A R (k + 1) ⟨k, Nat.lt_succ_self k⟩ =
      (A ik ik)⁻¹ *ᵥ (R ik - ∑ j : Fin k, A ik ⟨j.1, Nat.lt_trans j.2 hk⟩ *ᵥ
        lusgsForwardAux A R k j) := by
  rw [lusgsForwardAux, dite_eq_left_of_eq_true (eq_true hk)]
  exact Fin.snoc_last _ _

/-- Forward LU-SGS sweep (`Eq. (4.1)`) along the upwind ordering `0, ..., N - 1`:
`Δf_i^{fwd} = A_{ii}⁻¹ (R_i - ∑_{j < i} A_{ij} Δf_j^{fwd})`. -/
def lusgsForwardSweep {N Np : ℕ} (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (R : Fin N → Fin Np → ℝ) (i : Fin N) : Fin Np → ℝ :=
  lusgsForwardAux A R N i

private lemma lusgsForwardSweep_eq_aux {N Np : ℕ} (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (R : Fin N → Fin Np → ℝ) (i : Fin N) :
    lusgsForwardSweep A R i = lusgsForwardAux A R N i :=
  rfl

/-- Exact recurrence identity satisfied by `lusgsForwardSweep`:
`lusgsForwardSweep A R i = (A i i)⁻¹ *ᵥ (R i - ∑ j, if j < i then A i j *ᵥ fwd j else 0)`. -/
theorem lusgsForwardSweep_eq {N Np : ℕ} (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (R : Fin N → Fin Np → ℝ) (i : Fin N) :
    lusgsForwardSweep A R i =
      (A i i)⁻¹ *ᵥ
        (R i - ∑ j : Fin N, if j < i then A i j *ᵥ lusgsForwardSweep A R j else 0) := by
  have hi_le : i.1 + 1 ≤ N := i.2
  have hCast :
      lusgsForwardAux A R N i =
        lusgsForwardAux A R (i.1 + 1) ⟨i.1, Nat.lt_succ_self i.1⟩ :=
    lusgsForwardAux_cast A R hi_le ⟨i.1, Nat.lt_succ_self i.1⟩
  have hStep := lusgsForwardAux_step A R i.2
  have hEq : lusgsForwardSweep A R i =
      (A i i)⁻¹ *ᵥ (R i - ∑ j : Fin i.1,
        A i ⟨j.1, Nat.lt_trans j.2 i.2⟩ *ᵥ lusgsForwardAux A R i.1 j) := by
    rw [lusgsForwardSweep_eq_aux]
    exact hCast.trans hStep
  rw [hEq]
  congr 2
  have hSum :
      (∑ j : Fin i.1, A i ⟨j.1, Nat.lt_trans j.2 i.2⟩ *ᵥ lusgsForwardAux A R i.1 j) =
        ∑ j : Fin N, if j < i then A i j *ᵥ lusgsForwardSweep A R j else 0 := by
    have hLhs :
        (∑ j : Fin i.1, A i ⟨j.1, Nat.lt_trans j.2 i.2⟩ *ᵥ lusgsForwardAux A R i.1 j) =
          ∑ j : Fin i.1, A i ⟨j.1, Nat.lt_trans j.2 i.2⟩ *ᵥ
            lusgsForwardSweep A R ⟨j.1, Nat.lt_trans j.2 i.2⟩ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [lusgsForwardSweep_eq_aux, ← lusgsForwardAux_cast A R (le_of_lt i.2) j]
    rw [hLhs, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (j : Fin i.1) _ ↦ (⟨j.1, Nat.lt_trans j.2 i.2⟩ : Fin N))
        ?_ ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, j.2⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact ⟨⟨j.1, hj.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _
      rfl
  rw [← hSum]

/-- Exact forward-sweep block-row identity when each diagonal block `A i i` is invertible:
`A i i *ᵥ fwd i + ∑ j, (if j < i then A i j *ᵥ fwd j else 0) = R i`. -/
theorem diag_mulVec_lusgsForwardSweep_add {N Np : ℕ}
    (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (hDiag : ∀ i, IsUnit (A i i).det) (R : Fin N → Fin Np → ℝ) (i : Fin N) :
    A i i *ᵥ lusgsForwardSweep A R i +
        (∑ j : Fin N, if j < i then A i j *ᵥ lusgsForwardSweep A R j else 0) =
      R i := by
  rw [lusgsForwardSweep_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hDiag i),
    Matrix.one_mulVec, sub_add_cancel]

/-- If all strict upper blocks vanish (`∀ i j, i < j → A i j = 0`) and diagonal blocks are
invertible, then `lusgsForwardSweep` solves the block linear system `∑ j, A i j *ᵥ x j = R i`
exactly. -/
theorem lusgsForwardSweep_solves_lower {N Np : ℕ}
    (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (hDiag : ∀ i, IsUnit (A i i).det)
    (hUpper : ∀ i j, i < j → A i j = 0)
    (R : Fin N → Fin Np → ℝ) (i : Fin N) :
    (∑ j : Fin N, A i j *ᵥ lusgsForwardSweep A R j) = R i := by
  have hRow := diag_mulVec_lusgsForwardSweep_add A hDiag R i
  have hSum :
      (∑ j : Fin N, A i j *ᵥ lusgsForwardSweep A R j) =
        A i i *ᵥ lusgsForwardSweep A R i +
          ∑ j : Fin N, if j < i then A i j *ᵥ lusgsForwardSweep A R j else 0 := by
    have hSplit : ∀ j : Fin N,
        A i j *ᵥ lusgsForwardSweep A R j =
          (if j = i then A i i *ᵥ lusgsForwardSweep A R i else 0) +
            (if j < i then A i j *ᵥ lusgsForwardSweep A R j else 0) := fun j ↦ by
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · simp [hlt.ne, hlt]
      · simp
      · simp [hgt.ne', not_lt_of_gt hgt, hUpper i j hgt]
    calc
      ∑ j : Fin N, A i j *ᵥ lusgsForwardSweep A R j
          = ∑ j : Fin N, ((if j = i then A i i *ᵥ lusgsForwardSweep A R i else 0) +
              (if j < i then A i j *ᵥ lusgsForwardSweep A R j else 0)) :=
            Finset.sum_congr rfl fun j _ ↦ hSplit j
      _ = (∑ j : Fin N, if j = i then A i i *ᵥ lusgsForwardSweep A R i else 0) +
              ∑ j : Fin N, if j < i then A i j *ᵥ lusgsForwardSweep A R j else 0 :=
            Finset.sum_add_distrib
      _ = A i i *ᵥ lusgsForwardSweep A R i +
              ∑ j : Fin N, if j < i then A i j *ᵥ lusgsForwardSweep A R j else 0 := by
            rw [Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
  exact hSum.trans hRow

/-- Recursive suffix builder for the backward LU-SGS sweep (`N - 1, ..., N - m`). -/
def lusgsBackwardAux {N Np : ℕ} (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (fwd : Fin N → Fin Np → ℝ) : (m : ℕ) → (Fin m → Fin Np → ℝ)
  | 0 => finZeroElim
  | m + 1 =>
    let prev := lusgsBackwardAux A fwd m
    if hm : m < N then
      let idx : Fin N := ⟨N - 1 - m, by omega⟩
      let cur : Fin Np → ℝ := fwd idx - (A idx idx)⁻¹ *ᵥ
        (∑ r : Fin m, A idx ⟨N - 1 - r.1, by omega⟩ *ᵥ prev r)
      Fin.snoc prev cur
    else
      Fin.snoc prev 0

private lemma lusgsBackwardAux_cast {N Np : ℕ} (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (fwd : Fin N → Fin Np → ℝ) {k m : ℕ} (hkm : k ≤ m) (j : Fin k) :
    lusgsBackwardAux A fwd m ⟨j.1, Nat.lt_of_lt_of_le j.2 hkm⟩ = lusgsBackwardAux A fwd k j := by
  induction m with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0
    exact Fin.elim0 j
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · have hle : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hlt_m : j.1 < m := Nat.lt_of_lt_of_le j.2 hle
      dsimp only [lusgsBackwardAux]
      split_ifs <;>
        exact (Fin.snoc_castSucc (α := fun _ ↦ Fin Np → ℝ) _ _ ⟨j.1, hlt_m⟩).trans (ih hle)

private lemma lusgsBackwardAux_step {N Np : ℕ} (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (fwd : Fin N → Fin Np → ℝ) {m : ℕ} (hm : m < N) :
    let idx : Fin N := ⟨N - 1 - m, by omega⟩
    lusgsBackwardAux A fwd (m + 1) ⟨m, Nat.lt_succ_self m⟩ =
      fwd idx - (A idx idx)⁻¹ *ᵥ
        (∑ r : Fin m, A idx ⟨N - 1 - r.1, by omega⟩ *ᵥ lusgsBackwardAux A fwd m r) := by
  rw [lusgsBackwardAux, dite_eq_left_of_eq_true (eq_true hm)]
  exact Fin.snoc_last _ _

/-- Backward LU-SGS sweep (`Eq. (4.1)`) computed in reverse order `N - 1, ..., 0`:
`Δf_i = Δf_i^{fwd} - A_{ii}⁻¹ ∑_{j > i} A_{ij} Δf_j`. -/
def lusgsBackwardSweep {N Np : ℕ} (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (R : Fin N → Fin Np → ℝ) (i : Fin N) : Fin Np → ℝ :=
  lusgsBackwardAux A (lusgsForwardSweep A R) N ⟨N - 1 - i.1, by omega⟩

private lemma lusgsBackwardSweep_eq_aux {N Np : ℕ} (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (R : Fin N → Fin Np → ℝ) (i : Fin N) :
    lusgsBackwardSweep A R i =
      lusgsBackwardAux A (lusgsForwardSweep A R) N ⟨N - 1 - i.1, by omega⟩ :=
  rfl

/-- Exact recurrence identity satisfied by `lusgsBackwardSweep`:
`lusgsBackwardSweep A R i = lusgsForwardSweep A R i - (A i i)⁻¹ *ᵥ (∑ j, if i < j then ...)`
summing over strict upper-triangular blocks `i < j`. -/
theorem lusgsBackwardSweep_eq {N Np : ℕ} (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (R : Fin N → Fin Np → ℝ) (i : Fin N) :
    lusgsBackwardSweep A R i =
      lusgsForwardSweep A R i - (A i i)⁻¹ *ᵥ
        (∑ j : Fin N, if i < j then A i j *ᵥ lusgsBackwardSweep A R j else 0) := by
  set m : ℕ := N - 1 - i.1
  have hm : m < N := by omega
  have hm_le : m + 1 ≤ N := hm
  have hi_eq : N - 1 - m = i.1 := by omega
  have hCast :
      lusgsBackwardAux A (lusgsForwardSweep A R) N ⟨m, hm⟩ =
        lusgsBackwardAux A (lusgsForwardSweep A R) (m + 1) ⟨m, Nat.lt_succ_self m⟩ :=
    lusgsBackwardAux_cast A (lusgsForwardSweep A R) hm_le ⟨m, Nat.lt_succ_self m⟩
  have hStep := lusgsBackwardAux_step A (lusgsForwardSweep A R) hm
  have hIdx : (⟨N - 1 - m, by omega⟩ : Fin N) = i := Fin.ext hi_eq
  have hEq : lusgsBackwardSweep A R i =
      lusgsForwardSweep A R i - (A i i)⁻¹ *ᵥ
        (∑ r : Fin m,
          A i ⟨N - 1 - r.1, by omega⟩ *ᵥ
          lusgsBackwardAux A (lusgsForwardSweep A R) m r) := by
    rw [lusgsBackwardSweep_eq_aux]
    have hJoin := hCast.trans hStep
    rw [show (⟨N - 1 - m, _⟩ : Fin N) = i from hIdx] at hJoin
    exact hJoin
  rw [hEq]
  congr 2
  have hSum :
      (∑ r : Fin m,
          A i ⟨N - 1 - r.1, by omega⟩ *ᵥ
          lusgsBackwardAux A (lusgsForwardSweep A R) m r) =
        ∑ j : Fin N, if i < j then A i j *ᵥ lusgsBackwardSweep A R j else 0 := by
    have hLhs :
        (∑ r : Fin m,
            A i ⟨N - 1 - r.1, by omega⟩ *ᵥ
            lusgsBackwardAux A (lusgsForwardSweep A R) m r) =
          ∑ r : Fin m,
            A i ⟨N - 1 - r.1, by omega⟩ *ᵥ
            lusgsBackwardSweep A R ⟨N - 1 - r.1, by omega⟩ := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr_sub : N - 1 - (N - 1 - r.1) = r.1 := by omega
      have hr_cast :
          lusgsBackwardSweep A R ⟨N - 1 - r.1, by omega⟩ =
            lusgsBackwardAux A (lusgsForwardSweep A R) m r := by
        rw [lusgsBackwardSweep_eq_aux]
        have hAux := lusgsBackwardAux_cast A (lusgsForwardSweep A R) (le_of_lt hm) r
        refine Eq.trans ?_ hAux
        congr 1
        exact Fin.ext hr_sub
      rw [hr_cast]
    rw [hLhs, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun (r : Fin m) _ ↦ (⟨N - 1 - r.1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro r _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change i.1 < N - 1 - r.1
      omega
    · intro r₁ _ r₂ _ h
      have hv : N - 1 - r₁.1 = N - 1 - r₂.1 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j hj
      rw [Finset.mem_filter] at hj
      have hj_gt : i.1 < j.1 := hj.2
      refine ⟨⟨N - 1 - j.1, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      dsimp only
      omega
    · intro r _
      rfl
  rw [← hSum]

/-- Exact backward-sweep block-row identity when each diagonal block `A i i` is invertible:
`A i i *ᵥ bwd i + ∑ j, (if i < j then A i j *ᵥ bwd j else 0) = A i i *ᵥ fwd i`. -/
theorem diag_mulVec_lusgsBackwardSweep_add {N Np : ℕ}
    (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (hDiag : ∀ i, IsUnit (A i i).det) (R : Fin N → Fin Np → ℝ) (i : Fin N) :
    A i i *ᵥ lusgsBackwardSweep A R i +
        (∑ j : Fin N, if i < j then A i j *ᵥ lusgsBackwardSweep A R j else 0) =
      A i i *ᵥ lusgsForwardSweep A R i := by
  rw [lusgsBackwardSweep_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (hDiag i), Matrix.one_mulVec, sub_add_cancel]

/-- If all strict lower blocks vanish (`∀ i j, j < i → A i j = 0`) and diagonal blocks are
invertible, then `lusgsBackwardSweep` solves the block linear system `∑ j, A i j *ᵥ x j = R i`
exactly. -/
theorem lusgsBackwardSweep_solves_upper {N Np : ℕ}
    (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (hDiag : ∀ i, IsUnit (A i i).det)
    (hLower : ∀ i j, j < i → A i j = 0)
    (R : Fin N → Fin Np → ℝ) (i : Fin N) :
    (∑ j : Fin N, A i j *ᵥ lusgsBackwardSweep A R j) = R i := by
  have hFwd : A i i *ᵥ lusgsForwardSweep A R i = R i := by
    have hRow := diag_mulVec_lusgsForwardSweep_add A hDiag R i
    have hZero : (∑ j : Fin N, if j < i then A i j *ᵥ lusgsForwardSweep A R j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with hlt
        · simp [hLower i j hlt]
        · rfl
    simpa [hZero] using hRow
  have hBwd := diag_mulVec_lusgsBackwardSweep_add A hDiag R i
  have hSum :
      (∑ j : Fin N, A i j *ᵥ lusgsBackwardSweep A R j) =
        A i i *ᵥ lusgsBackwardSweep A R i +
          ∑ j : Fin N, if i < j then A i j *ᵥ lusgsBackwardSweep A R j else 0 := by
    have hSplit : ∀ j : Fin N,
        A i j *ᵥ lusgsBackwardSweep A R j =
          (if j = i then A i i *ᵥ lusgsBackwardSweep A R i else 0) +
            (if i < j then A i j *ᵥ lusgsBackwardSweep A R j else 0) := fun j ↦ by
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · simp [hlt.ne, not_lt_of_gt hlt, hLower i j hlt]
      · simp
      · simp [hgt.ne', hgt]
    calc
      ∑ j : Fin N, A i j *ᵥ lusgsBackwardSweep A R j
          = ∑ j : Fin N, ((if j = i then A i i *ᵥ lusgsBackwardSweep A R i else 0) +
              (if i < j then A i j *ᵥ lusgsBackwardSweep A R j else 0)) :=
            Finset.sum_congr rfl fun j _ ↦ hSplit j
      _ = (∑ j : Fin N, if j = i then A i i *ᵥ lusgsBackwardSweep A R i else 0) +
              ∑ j : Fin N, if i < j then A i j *ᵥ lusgsBackwardSweep A R j else 0 :=
            Finset.sum_add_distrib
      _ = A i i *ᵥ lusgsBackwardSweep A R i +
              ∑ j : Fin N, if i < j then A i j *ᵥ lusgsBackwardSweep A R j else 0 := by
            rw [Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
  exact hSum.trans (hBwd.trans hFwd)

end LUSGSSweeps

section MacroProjectionAndMass

/-- Volume-quadrature load vector `L_a = ∑ q, ω q * ℓ a (xQ q) * z (xQ q)` appearing on the
right-hand side of the element mass projection equation (`Section 4.2`). -/
def quadratureLoadVector {Np Nq d : ℕ} (ω : Fin Nq → ℝ)
    (xQ : Fin Nq → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) : Fin Np → ℝ :=
  fun a ↦ ∑ q : Fin Nq, ω q * ℓ a (xQ q) * z (xQ q)

theorem quadratureLoadVector_def {Np Nq d : ℕ} (ω : Fin Nq → ℝ)
    (xQ : Fin Nq → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (a : Fin Np) :
    quadratureLoadVector ω xQ ℓ z a = ∑ q : Fin Nq, ω q * ℓ a (xQ q) * z (xQ q) :=
  rfl

/-- Elementwise mass projection coefficients `(Π_h z)_i = M_i⁻¹ *ᵥ L(z)` solving
`M_i *ᵥ (Π_h z)_i = quadratureLoadVector ω xQ ℓ z`. -/
def massProjection {Np Nq d : ℕ} (M : Matrix (Fin Np) (Fin Np) ℝ) (ω : Fin Nq → ℝ)
    (xQ : Fin Nq → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) : Fin Np → ℝ :=
  M⁻¹ *ᵥ quadratureLoadVector ω xQ ℓ z

theorem massProjection_def {Np Nq d : ℕ} (M : Matrix (Fin Np) (Fin Np) ℝ) (ω : Fin Nq → ℝ)
    (xQ : Fin Nq → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) :
    massProjection M ω xQ ℓ z = M⁻¹ *ᵥ quadratureLoadVector ω xQ ℓ z :=
  rfl

/-- Specification of the elementwise mass projection: whenever `M_i` is invertible (`IsUnit M.det`),
`M_i *ᵥ massProjection M ω xQ ℓ z = quadratureLoadVector ω xQ ℓ z`. -/
theorem massProjection_spec {Np Nq d : ℕ} {M : Matrix (Fin Np) (Fin Np) ℝ} (hM : IsUnit M.det)
    (ω : Fin Nq → ℝ) (xQ : Fin Nq → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) :
    M *ᵥ massProjection M ω xQ ℓ z = quadratureLoadVector ω xQ ℓ z := by
  rw [massProjection_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]

/-- Zero preservation of the mass projection: `Π_h 0 = 0`. -/
@[simp, grind =]
theorem massProjection_zero {Np Nq d : ℕ} (M : Matrix (Fin Np) (Fin Np) ℝ) (ω : Fin Nq → ℝ)
    (xQ : Fin Nq → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ) :
    massProjection M ω xQ ℓ 0 = 0 := by
  have hLoad : quadratureLoadVector ω xQ ℓ 0 = 0 := by
    ext a
    simp [quadratureLoadVector_def]
  rw [massProjection_def, hLoad, Matrix.mulVec_zero]

/-- Additivity of the elementwise mass projection: `Π_h (z₁ + z₂) = Π_h z₁ + Π_h z₂`. -/
theorem massProjection_add {Np Nq d : ℕ} (M : Matrix (Fin Np) (Fin Np) ℝ) (ω : Fin Nq → ℝ)
    (xQ : Fin Nq → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    massProjection M ω xQ ℓ (z₁ + z₂) =
      massProjection M ω xQ ℓ z₁ + massProjection M ω xQ ℓ z₂ := by
  have hLoad :
      quadratureLoadVector ω xQ ℓ (z₁ + z₂) =
        quadratureLoadVector ω xQ ℓ z₁ + quadratureLoadVector ω xQ ℓ z₂ := by
    ext a
    simp only [quadratureLoadVector_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [massProjection_def, hLoad, Matrix.mulVec_add, massProjection_def, massProjection_def]

/-- Scalar homogeneity of the elementwise mass projection: `Π_h (α • z) = α • Π_h z`. -/
theorem massProjection_smul {Np Nq d : ℕ} (M : Matrix (Fin Np) (Fin Np) ℝ) (ω : Fin Nq → ℝ)
    (xQ : Fin Nq → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ) (z : EuclideanSpace ℝ (Fin d) → ℝ) :
    massProjection M ω xQ ℓ (α • z) = α • massProjection M ω xQ ℓ z := by
  have hLoad :
      quadratureLoadVector ω xQ ℓ (α • z) = α • quadratureLoadVector ω xQ ℓ z := by
    ext a
    simp only [quadratureLoadVector_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [massProjection_def, hLoad, Matrix.mulVec_smul, massProjection_def]

/-- Collision-invariant moment vector `ψ_d(ξ) = (1, ξ_0, ..., ξ_{d-1}, ‖ξ‖^2 / 2)^T` of length
`d + 2` for `d ≤ 3`, retaining the full 3D molecular kinetic energy `‖ξ‖^2 / 2`. -/
def momentBasis (d : ℕ) (hd : d ≤ 3) (ξ : EuclideanSpace ℝ (Fin 3)) (k : Fin (d + 2)) : ℝ :=
  if h0 : k.1 = 0 then 1
  else if hk : k.1 ≤ d then ξ ⟨k.1 - 1, by omega⟩
  else ‖ξ‖ ^ 2 / 2

theorem momentBasis_def (d : ℕ) (hd : d ≤ 3) (ξ : EuclideanSpace ℝ (Fin 3)) (k : Fin (d + 2)) :
    momentBasis d hd ξ k =
      if k.1 = 0 then 1
      else if hk : k.1 ≤ d then ξ ⟨k.1 - 1, by omega⟩
      else ‖ξ‖ ^ 2 / 2 :=
  rfl

@[simp, grind =]
theorem momentBasis_zero (d : ℕ) (hd : d ≤ 3) (ξ : EuclideanSpace ℝ (Fin 3)) :
    momentBasis d hd ξ 0 = 1 := by
  simp [momentBasis]

@[simp, grind =]
theorem momentBasis_last (d : ℕ) (hd : d ≤ 3) (ξ : EuclideanSpace ℝ (Fin 3)) :
    momentBasis d hd ξ (Fin.last (d + 1)) = ‖ξ‖ ^ 2 / 2 := by
  simp [momentBasis]

/-- Momentum components `(ψ_d(ξ))_{j+1} = ξ_j` for `j : Fin d` (`d ≤ 3`). -/
theorem momentBasis_momentum {d : ℕ} (hd : d ≤ 3) (ξ : EuclideanSpace ℝ (Fin 3))
    {j : Fin d} :
    momentBasis d hd ξ ⟨j.1 + 1, by omega⟩ = ξ ⟨j.1, lt_of_lt_of_le j.2 hd⟩ := by
  have hle : j.1 + 1 ≤ d := j.2
  simp [momentBasis, hle]

/-- Coupled macroscopic element block mass matrix `M_i^W = M_i ⊗ I_{d + 2}` (`Section 4.2`). -/
def macroBlockMassMatrix {Np : ℕ} (M : Matrix (Fin Np) (Fin Np) ℝ) (d : ℕ) :
    Matrix (Fin Np × Fin (d + 2)) (Fin Np × Fin (d + 2)) ℝ :=
  M ⊗ₖ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)

theorem macroBlockMassMatrix_def {Np : ℕ} (M : Matrix (Fin Np) (Fin Np) ℝ) (d : ℕ) :
    macroBlockMassMatrix M d = M ⊗ₖ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) :=
  rfl

@[simp, grind =]
theorem macroBlockMassMatrix_apply {Np : ℕ} (M : Matrix (Fin Np) (Fin Np) ℝ) (d : ℕ)
    (i j : Fin Np × Fin (d + 2)) :
    macroBlockMassMatrix M d i j = if i.2 = j.2 then M i.1 j.1 else 0 := by
  rw [macroBlockMassMatrix_def, Matrix.kronecker_apply, Matrix.one_apply]
  split_ifs with h
  · simp [mul_one]
  · simp [mul_zero]

/-- Symmetry of the coupled macroscopic element block mass matrix `M_i^W = M_i ⊗ I_{d + 2}` when
`M_i` is symmetric. -/
theorem isSymm_macroBlockMassMatrix {Np : ℕ} {M : Matrix (Fin Np) (Fin Np) ℝ}
    (hM : M.IsSymm) (d : ℕ) :
    (macroBlockMassMatrix M d).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, macroBlockMassMatrix_apply, macroBlockMassMatrix_apply]
  by_cases hij : i.2 = j.2
  · simp only [hij, ↓reduceIte, hM.apply i.1 j.1]
  · have hji : j.2 ≠ i.2 := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]

/-- Determinant formula for the coupled macroscopic block mass matrix:
`det (M_i ⊗ I_{d + 2}) = (det M_i) ^ (d + 2)`. -/
theorem det_macroBlockMassMatrix {Np : ℕ} (M : Matrix (Fin Np) (Fin Np) ℝ) (d : ℕ) :
    (macroBlockMassMatrix M d).det = M.det ^ (d + 2) := by
  rw [macroBlockMassMatrix_def, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one,
    Fintype.card_fin]

/-- Invertibility of the coupled macroscopic block mass matrix `M_i^W = M_i ⊗ I_{d + 2}` whenever
`M_i` is invertible (`IsUnit M.det`). -/
theorem isUnit_det_macroBlockMassMatrix {Np : ℕ} {M : Matrix (Fin Np) (Fin Np) ℝ}
    (hM : IsUnit M.det) (d : ℕ) :
    IsUnit (macroBlockMassMatrix M d).det := by
  rw [det_macroBlockMassMatrix]
  exact hM.pow (d + 2)

end MacroProjectionAndMass

end

end

end Papers.arxiv_2610_04880
