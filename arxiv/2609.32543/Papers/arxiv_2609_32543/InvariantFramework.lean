module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Massey, "Near-cancellation of
   enstrophy and strain requires shear or a balanced vortex", arXiv:2609.32543 (v1),
   https://arxiv.org/abs/2609.32543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.SchurTriangular
public import PaperLib.RingTheory.Nilpotent.UpperTriangular
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Pointwise Velocity-Gradient Invariants, Schur–Henrici Decomposition, and Pressure Poisson Source

This module formalizes under standard Lean axioms the continuum pressure Poisson source equations
and the pointwise algebraic invariant framework for three-dimensional incompressible velocity
gradients from `arXiv:2609.32543v1`.

For a real velocity-gradient tensor `A : Matrix (Fin 3) (Fin 3) ℝ`, we define its symmetric strain
tensor `strainTensor A`, skew-symmetric spin tensor `rotationTensor A`, vorticity vector
`vorticityVec A`, enstrophy `enstrophy A`, squared strain `strainSq A`, and Frobenius magnitude
`gradMag A`, proving Bradshaw's difference-of-two-squares identity
`-(A ^ 2).trace = (1 / 2) * enstrophy A - strainSq A`. On `EuclideanSpace ℝ (Fin 3)`, we derive the
polarized advection divergence identity, incompressible self-advection divergence, divergence-free
vector Laplacian identity, Bradshaw's instantaneous pressure Poisson equation, and the
Reynolds-decomposed fluctuating pressure Poisson equation.

We then formalize the Chong–Perry–Cantwell invariants `secondInvariant A` and `thirdInvariant A`,
the depressed characteristic cubic `X ^ 3 + Q_a X + R_a` for trace-free tensors, complexification
`complexify A`, the eigenvalue multiset `eigenvalueMultiset A`, Henrici–Keylock shearing content
`shearingContentSq A`, and the explicit unitary Schur decomposition
`complexify A = U * (Matrix.diagonal lam + N) * star U` with `N` strictly upper triangular, proving
that shearing content enters `(1 / 2) * enstrophy A` and `strainSq A` in equal halves and drops out
of the pressure source. Finally, we define `IsSilent`, `IsPureShear`, the four dimensionless
measures (`cancellationDefect`, `normSecondInvariant`, `normThirdInvariant`, `shearFraction`), and
shared canonical carriers (`invariantMetric`, `planeShearLayer`, `equilateralMultiset`).

## Main declarations

- `Papers.arxiv_2609_32543.strainTensor`, `Papers.arxiv_2609_32543.rotationTensor`,
  `Papers.arxiv_2609_32543.vorticityVec`, `Papers.arxiv_2609_32543.enstrophy`,
  `Papers.arxiv_2609_32543.strainSq`, `Papers.arxiv_2609_32543.gradMag`,
  `Papers.arxiv_2609_32543.gradMagSq`,
  `Papers.arxiv_2609_32543.gradMagSq_eq_half_enstrophy_add_strainSq`,
  `Papers.arxiv_2609_32543.neg_trace_sq_eq_half_enstrophy_sub_strainSq`.
- `Papers.arxiv_2609_32543.velocityGradient`, `Papers.arxiv_2609_32543.divergence`,
  `Papers.arxiv_2609_32543.IsIncompressible`, `Papers.arxiv_2609_32543.convectiveAccel`,
  `Papers.arxiv_2609_32543.pressureGrad`, `Papers.arxiv_2609_32543.scalarLaplacian`,
  `Papers.arxiv_2609_32543.vectorLaplacian`,
  `Papers.arxiv_2609_32543.divergence_convectiveAccel`,
  `Papers.arxiv_2609_32543.scalarLaplacian_pressure_eq_half_enstrophy_sub_strainSq`,
  `Papers.arxiv_2609_32543.reynolds_fluctuating_pressure_poisson`.
- `Papers.arxiv_2609_32543.secondInvariant`, `Papers.arxiv_2609_32543.thirdInvariant`,
  `Papers.arxiv_2609_32543.charpoly_eq_cubic_of_trace_eq_zero`,
  `Papers.arxiv_2609_32543.eigenvalueMultiset`, `Papers.arxiv_2609_32543.shearingContentSq`,
  `Papers.arxiv_2609_32543.exists_schur_decomposition`,
  `Papers.arxiv_2609_32543.half_enstrophy_sub_strainSq_eq_neg_sum_eigenvalue_re`,
  `Papers.arxiv_2609_32543.half_enstrophy_eq_half_shearingContentSq_add_sum_im_sq`,
  `Papers.arxiv_2609_32543.strainSq_eq_half_shearingContentSq_add_sum_re_sq`.
- `Papers.arxiv_2609_32543.IsSilent`, `Papers.arxiv_2609_32543.IsPureShear`,
  `Papers.arxiv_2609_32543.cancellationDefect`, `Papers.arxiv_2609_32543.normSecondInvariant`,
  `Papers.arxiv_2609_32543.normThirdInvariant`, `Papers.arxiv_2609_32543.shearFraction`,
  `Papers.arxiv_2609_32543.invariantMetric`, `Papers.arxiv_2609_32543.planeShearLayer`,
  `Papers.arxiv_2609_32543.equilateralMultiset`.

## Source correspondence

- `arXiv:2609.32543v1`,  and : strain, rotation, vorticity, and
  enstrophy definitions, Bradshaw's difference-of-two-squares identity, continuum advection
  divergence, instantaneous pressure Poisson equation, and Reynolds-decomposed fluctuating pressure
  Poisson equation.
- `arXiv:2609.32543v1`, , , and :
  Chong–Perry–Cantwell invariants `Q_a, R_a`, depressed characteristic cubic, Schur–Henrici
  decomposition `A = U (Λ + N) U*`, exact enstrophy–strain–shear splitting, silent and pure-shear
  characterizations, dimensionless measures `χ, q̂, r̂, f`, and shared carriers `m`, `g t ⊗ n`, and
  the equilateral eigenvalue multiset.

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ContDiff

namespace Papers.arxiv_2609_32543

/-! ### Pointwise Velocity-Gradient Tensor, Strain, Vorticity, and Bradshaw's Identity -/

/-- A `3 × 3` real velocity-gradient tensor `A` is trace-free (`\mathrm{tr}(A) = 0`). -/
def IsTraceFree (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop := A.trace = 0
/-- Definitional expansion of `IsTraceFree`. -/
theorem isTraceFree_def (A : Matrix (Fin 3) (Fin 3) ℝ) : IsTraceFree A = (A.trace = 0) := by rfl
/-- Characterization of `IsTraceFree A` as `A.trace = 0`. -/
@[simp, grind =]
theorem isTraceFree_iff {A : Matrix (Fin 3) (Fin 3) ℝ} : IsTraceFree A ↔ A.trace = 0 := by rfl

/-- Symmetric strain-rate tensor `s_{ij} = \frac{1}{2}(a_{ij} + a_{ji})` of `A`. -/
def strainTensor (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.infinitesimalStrain A
/-- Definitional expansion of `strainTensor`. -/
theorem strainTensor_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    strainTensor A = Matrix.infinitesimalStrain A := by rfl
/-- Entrywise formula `s_{ij} = \frac{1}{2}(a_{ij} + a_{ji})` for `strainTensor`. -/
@[simp, grind =]
theorem strainTensor_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    strainTensor A i j = (1 / 2 : ℝ) * (A i j + A j i) := Matrix.infinitesimalStrain_apply A i j
/-- The strain-rate tensor `strainTensor A` is symmetric. -/
theorem isSymm_strainTensor (A : Matrix (Fin 3) (Fin 3) ℝ) : (strainTensor A).IsSymm :=
  Matrix.isSymm_infinitesimalStrain A
/-- The trace of `strainTensor A` equals `A.trace`. -/
@[simp, grind =]
theorem trace_strainTensor (A : Matrix (Fin 3) (Fin 3) ℝ) : (strainTensor A).trace = A.trace :=
  Matrix.trace_infinitesimalStrain A

/-- Skew-symmetric rotation (spin) tensor `\Omega_{ij} = \frac{1}{2}(a_{ij} - a_{ji})` of `A`. -/
def rotationTensor (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.infinitesimalRotation A
/-- Definitional expansion of `rotationTensor`. -/
theorem rotationTensor_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    rotationTensor A = Matrix.infinitesimalRotation A := by rfl
/-- Entrywise formula `\Omega_{ij} = \frac{1}{2}(a_{ij} - a_{ji})` for `rotationTensor`. -/
@[simp, grind =]
theorem rotationTensor_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    rotationTensor A i j = (1 / 2 : ℝ) * (A i j - A j i) := Matrix.infinitesimalRotation_apply A i j
/-- The rotation tensor `rotationTensor A` is skew-symmetric. -/
theorem transpose_rotationTensor (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (rotationTensor A)ᵀ = -rotationTensor A := Matrix.transpose_infinitesimalRotation A
/-- The trace of `rotationTensor A` vanishes identically. -/
@[simp, grind =]
theorem trace_rotationTensor (A : Matrix (Fin 3) (Fin 3) ℝ) : (rotationTensor A).trace = 0 :=
  Matrix.trace_infinitesimalRotation A
/-- Additive decomposition `A = s + \Omega` into symmetric strain and skew-symmetric rotation. -/
theorem strainTensor_add_rotationTensor (A : Matrix (Fin 3) (Fin 3) ℝ) :
    strainTensor A + rotationTensor A = A := Matrix.infinitesimalStrain_add_infinitesimalRotation A

/-- Vorticity vector `\boldsymbol{\omega} = (a_{32} - a_{23}, a_{13} - a_{31}, a_{21} - a_{12})`. -/
def vorticityVec (A : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1]
/-- Definitional expansion of `vorticityVec`. -/
theorem vorticityVec_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    vorticityVec A = WithLp.toLp 2 ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1] := by rfl
/-- First component `\omega_1 = a_{32} - a_{23}` of `vorticityVec A`. -/
@[simp, grind =]
theorem vorticityVec_zero (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (vorticityVec A).ofLp 0 = A 2 1 - A 1 2 := by rfl
/-- Second component `\omega_2 = a_{13} - a_{31}` of `vorticityVec A`. -/
@[simp, grind =]
theorem vorticityVec_one (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (vorticityVec A).ofLp 1 = A 0 2 - A 2 0 := by rfl
/-- Third component `\omega_3 = a_{21} - a_{12}` of `vorticityVec A`. -/
@[simp, grind =]
theorem vorticityVec_two (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (vorticityVec A).ofLp 2 = A 1 0 - A 0 1 := by rfl

/-- Enstrophy `\omega^2 = \omega_i \omega_i = \|\boldsymbol{\omega}\|^2` of `A`. -/
def enstrophy (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ‖vorticityVec A‖ ^ 2
/-- Definitional expansion of `enstrophy`. -/
theorem enstrophy_def (A : Matrix (Fin 3) (Fin 3) ℝ) : enstrophy A = ‖vorticityVec A‖ ^ 2 := by rfl
/-- Enstrophy is nonnegative. -/
theorem enstrophy_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ enstrophy A := sq_nonneg _

/-- Squared strain magnitude `s^2 = s_{ij} s_{ij} = \|s\|_{\mathrm{F}}^2` of `A`. -/
def strainSq (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ‖strainTensor A‖ ^ 2
/-- Definitional expansion of `strainSq`. -/
theorem strainSq_def (A : Matrix (Fin 3) (Fin 3) ℝ) : strainSq A = ‖strainTensor A‖ ^ 2 := by rfl
/-- Squared strain magnitude is nonnegative. -/
theorem strainSq_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ strainSq A := sq_nonneg _

/-- Frobenius magnitude `a = \|A\|_{\mathrm{F}}` of a velocity-gradient tensor `A`. -/
def gradMag (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ‖A‖
/-- Definitional expansion of `gradMag`. -/
theorem gradMag_def (A : Matrix (Fin 3) (Fin 3) ℝ) : gradMag A = ‖A‖ := by rfl
/-- Gradient magnitude is nonnegative. -/
theorem gradMag_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ gradMag A := norm_nonneg A

/-- Squared Frobenius magnitude `a^2 = \|A\|_{\mathrm{F}}^2` of `A`. -/
def gradMagSq (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ‖A‖ ^ 2
/-- Definitional expansion of `gradMagSq`. -/
theorem gradMagSq_def (A : Matrix (Fin 3) (Fin 3) ℝ) : gradMagSq A = ‖A‖ ^ 2 := by rfl
/-- `gradMagSq A` equals `(gradMag A) ^ 2`. -/
theorem gradMagSq_eq_gradMag_sq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gradMagSq A = (gradMag A) ^ 2 := by rfl
/-- Squared gradient magnitude is nonnegative. -/
theorem gradMagSq_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ gradMagSq A := sq_nonneg _

/-- `gradMagSq A = 0` if and only if `A = 0`. -/
@[simp, grind =]
theorem gradMagSq_eq_zero_iff {A : Matrix (Fin 3) (Fin 3) ℝ} : gradMagSq A = 0 ↔ A = 0 := by
  rw [gradMagSq_def, sq_eq_zero_iff, norm_eq_zero]

/-- `0 < gradMagSq A` if and only if `A ≠ 0`. -/
theorem gradMagSq_pos_iff {A : Matrix (Fin 3) (Fin 3) ℝ} : 0 < gradMagSq A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (gradMagSq_nonneg A), ne_comm, Ne, gradMagSq_eq_zero_iff]

/-- `0 < gradMag A` if and only if `A ≠ 0`. -/
theorem gradMag_pos_iff {A : Matrix (Fin 3) (Fin 3) ℝ} : 0 < gradMag A ↔ A ≠ 0 := by
  rw [gradMag_def, norm_pos_iff]

private lemma frobenius_norm_sq_real_eq_sum_sq {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    ‖M‖ ^ 2 = ∑ i : n, ∑ j : n, (M i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm

/-- Entrywise sum-of-squares expansion `gradMagSq A = \sum_{i, j} A_{ij}^2`. -/
theorem gradMagSq_eq_sum_sq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gradMagSq A = ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2 := by
  rw [gradMagSq_def, frobenius_norm_sq_real_eq_sum_sq]

/-- Entrywise sum-of-squares expansion `strainSq A = \sum_{i, j} s_{ij}^2`. -/
theorem strainSq_eq_sum_sq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    strainSq A = ∑ i : Fin 3, ∑ j : Fin 3, (strainTensor A i j) ^ 2 := by
  rw [strainSq_def, frobenius_norm_sq_real_eq_sum_sq]

/-- Componentwise sum-of-squares expansion `enstrophy A = \sum_i \omega_i^2`. -/
theorem enstrophy_eq_sum_sq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    enstrophy A = ∑ i : Fin 3, ((vorticityVec A).ofLp i) ^ 2 := by
  rw [enstrophy_def, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Half the enstrophy equals the squared Frobenius norm of the rotation tensor:
`\frac{1}{2} \omega^2 = \|\Omega\|_{\mathrm{F}}^2`. -/
theorem half_enstrophy_eq_rotationTensor_norm_sq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 / 2 : ℝ) * enstrophy A = ‖rotationTensor A‖ ^ 2 := by
  rw [enstrophy_eq_sum_sq, frobenius_norm_sq_real_eq_sum_sq]
  simp only [Fin.sum_univ_three, vorticityVec_zero, vorticityVec_one, vorticityVec_two,
    rotationTensor_apply]; ring

/-- Exact strain–enstrophy decomposition `a^2 = \frac{1}{2} \omega^2 + s^2`. -/
theorem gradMagSq_eq_half_enstrophy_add_strainSq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gradMagSq A = (1 / 2 : ℝ) * enstrophy A + strainSq A := by
  rw [gradMagSq_def, strainSq_def, strainTensor_def, half_enstrophy_eq_rotationTensor_norm_sq,
    rotationTensor_def, Matrix.frobenius_norm_sq_eq_infinitesimalStrain_add_infinitesimalRotation]
  ring

/-- Gradient magnitude expressed as `a = \sqrt{\frac{1}{2} \omega^2 + s^2}`. -/
theorem gradMag_eq_sqrt_half_enstrophy_add_strainSq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gradMag A = √((1 / 2 : ℝ) * enstrophy A + strainSq A) := by
  rw [← gradMagSq_eq_half_enstrophy_add_strainSq, gradMagSq_def, gradMag_def,
    Real.sqrt_sq (norm_nonneg A)]

/-- Bradshaw's difference-of-two-squares identity
`-\mathrm{tr}(A^2) = \frac{1}{2}\omega^2 - s^2`. -/
theorem neg_trace_sq_eq_half_enstrophy_sub_strainSq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    -(A ^ 2).trace = (1 / 2 : ℝ) * enstrophy A - strainSq A := by
  rw [half_enstrophy_eq_rotationTensor_norm_sq, frobenius_norm_sq_real_eq_sum_sq,
    strainSq_eq_sum_sq, sq A, Matrix.trace]
  simp only [Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply, rotationTensor_apply,
    strainTensor_apply]; ring

/-! ### Continuum Velocity Fields and Pressure Poisson Equations on `EuclideanSpace ℝ (Fin 3)` -/

/-- The `i`-th standard Euclidean unit basis vector `\boldsymbol{e}_i`. -/
def basisVec (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)

/-- Definitional expansion of `basisVec`. -/
theorem basisVec_def (i : Fin 3) : basisVec i = EuclideanSpace.single i (1 : ℝ) := by rfl

/-- Component evaluation `(basisVec i).ofLp j = \delta_{ij}`. -/
@[simp, grind =]
theorem basisVec_ofLp (i j : Fin 3) : (basisVec i).ofLp j = if j = i then 1 else 0 := by
  simp [basisVec_def, EuclideanSpace.single, PiLp.single_apply]

/-- Each standard basis vector `basisVec i` has unit Euclidean norm. -/
@[simp]
theorem norm_basisVec (i : Fin 3) : ‖basisVec i‖ = 1 := by
  rw [basisVec_def, PiLp.norm_single, norm_one]

/-- Orthonormality `\langle \boldsymbol{e}_i, \boldsymbol{e}_j \rangle = \delta_{ij}` of
`basisVec`. -/
theorem inner_basisVec (i j : Fin 3) : ⟪basisVec i, basisVec j⟫_ℝ = if i = j then 1 else 0 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, basisVec_ofLp, RCLike.inner_apply, conj_trivial]
  fin_cases i <;> fin_cases j <;> simp

private lemma euclidean_eq_sum_basisVec (z : EuclideanSpace ℝ (Fin 3)) :
    z = ∑ j : Fin 3, z.ofLp j • basisVec j := by
  ext k; simp [Finset.sum_apply, basisVec_ofLp]

/-- Spatial velocity-gradient tensor `a_{ij}(x) = \partial_j u_i(x)` of `u` at `x`. -/
def velocityGradient (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ u x (basisVec j)).ofLp i
/-- Definitional expansion of `velocityGradient`. -/
theorem velocityGradient_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    velocityGradient u x = Matrix.of fun i j ↦ (fderiv ℝ u x (basisVec j)).ofLp i := by rfl
/-- Entrywise evaluation `(velocityGradient u x) i j = \partial_j u_i(x)`. -/
@[simp, grind =]
theorem velocityGradient_apply (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    velocityGradient u x i j = (fderiv ℝ u x (basisVec j)).ofLp i := by rfl

/-- Linearity of `velocityGradient` under addition of differentiable vector fields. -/
theorem velocityGradient_add {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    velocityGradient (fun y ↦ u y + v y) x = velocityGradient u x + velocityGradient v x := by
  ext i j; have h : (fun y ↦ u y + v y) = u + v := rfl
  rw [Matrix.add_apply, velocityGradient_apply, h, (hu.hasFDerivAt.add hv.hasFDerivAt).fderiv]
  simp [velocityGradient_apply]

/-- Linearity of `velocityGradient` under subtraction of differentiable vector fields. -/
theorem velocityGradient_sub {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    velocityGradient (fun y ↦ u y - v y) x = velocityGradient u x - velocityGradient v x := by
  ext i j; have h : (fun y ↦ u y - v y) = u - v := rfl
  rw [Matrix.sub_apply, velocityGradient_apply, h, (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv]
  simp [velocityGradient_apply]

/-- Linearity of `velocityGradient` under constant scalar multiplication. -/
theorem velocityGradient_smul (c : ℝ) {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) :
    velocityGradient (fun y ↦ c • u y) x = c • velocityGradient u x := by
  ext i j; have h : (fun y ↦ c • u y) = c • u := rfl
  rw [Matrix.smul_apply, velocityGradient_apply, h, (hu.hasFDerivAt.const_smul c).fderiv]
  simp [velocityGradient_apply]

/-- Spatial divergence `\nabla \cdot u(x) = \partial_i u_i(x) = \mathrm{tr}(\nabla u(x))`. -/
def divergence (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (velocityGradient u x).trace
/-- Definitional expansion of `divergence`. -/
theorem divergence_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : divergence u x = (velocityGradient u x).trace := by rfl

/-- Additivity of `divergence` for differentiable vector fields. -/
theorem divergence_add {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    divergence (fun y ↦ u y + v y) x = divergence u x + divergence v x := by
  rw [divergence_def, velocityGradient_add hu hv, Matrix.trace_add, ← divergence_def,
    ← divergence_def]

/-- Linearity of `divergence` under subtraction of differentiable vector fields. -/
theorem divergence_sub {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    divergence (fun y ↦ u y - v y) x = divergence u x - divergence v x := by
  rw [divergence_def, velocityGradient_sub hu hv, Matrix.trace_sub, ← divergence_def,
    ← divergence_def]

/-- Linearity of `divergence` under scalar multiplication. -/
theorem divergence_smul (c : ℝ) {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) :
    divergence (fun y ↦ c • u y) x = c * divergence u x := by
  rw [divergence_def, velocityGradient_smul c hu, Matrix.trace_smul, smul_eq_mul, ← divergence_def]

/-- A vector field `u` is incompressible if it is differentiable and everywhere divergence-free. -/
def IsIncompressible (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Differentiable ℝ u ∧ ∀ x, divergence u x = 0
/-- Definitional expansion of `IsIncompressible`. -/
theorem isIncompressible_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsIncompressible u = (Differentiable ℝ u ∧ ∀ x, divergence u x = 0) := by rfl
/-- At every point `x`, the velocity gradient of an incompressible field is trace-free. -/
theorem IsIncompressible.isTraceFree_velocityGradient
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : IsIncompressible u)
    (x : EuclideanSpace ℝ (Fin 3)) : IsTraceFree (velocityGradient u x) := hu.2 x

/-- Directional convective acceleration `(u \cdot \nabla) v` evaluated at `x`. -/
def convectiveAccel (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := fderiv ℝ v x (u x)
/-- Definitional expansion of `convectiveAccel`. -/
theorem convectiveAccel_def (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : convectiveAccel u v x = fderiv ℝ v x (u x) := by rfl

/-- Componentwise expansion `((u \cdot \nabla) v)_i = \sum_j u_j \partial_j v_i`. -/
theorem convectiveAccel_ofLp (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (convectiveAccel u v x).ofLp i = ∑ j : Fin 3, (u x).ofLp j * velocityGradient v x i j := by
  rw [convectiveAccel_def]; conv_lhs => rw [euclidean_eq_sum_basisVec (u x)]
  rw [map_sum]; simp [Finset.sum_apply, velocityGradient_apply]

/-- Euclidean gradient `\nabla p(x)` of a scalar pressure field `p`. -/
def pressureGrad (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ fderiv ℝ p x (basisVec i)
/-- Definitional expansion of `pressureGrad`. -/
theorem pressureGrad_def (p : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    pressureGrad p x = WithLp.toLp 2 fun i ↦ fderiv ℝ p x (basisVec i) := by rfl
/-- Componentwise evaluation `(\nabla p(x))_i = \partial_i p(x)`. -/
@[simp, grind =]
theorem pressureGrad_ofLp (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (pressureGrad p x).ofLp i = fderiv ℝ p x (basisVec i) := by rfl

/-- Scalar Laplacian `\Delta p(x) = \partial_i \partial_i p(x) = \nabla \cdot (\nabla p)(x)`. -/
def scalarLaplacian (p : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  divergence (pressureGrad p) x
/-- Definitional expansion of `scalarLaplacian`. -/
theorem scalarLaplacian_def (p : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    scalarLaplacian p x = divergence (pressureGrad p) x := by rfl

/-- Componentwise vector Laplacian `\Delta u(x)` on `EuclideanSpace ℝ (Fin 3)`. -/
def vectorLaplacian (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ scalarLaplacian (fun y ↦ (u y).ofLp i) x
/-- Definitional expansion of `vectorLaplacian`. -/
theorem vectorLaplacian_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    vectorLaplacian u x = WithLp.toLp 2 fun i ↦ scalarLaplacian (fun y ↦ (u y).ofLp i) x := by rfl
/-- Componentwise evaluation `(\Delta u(x))_i = \Delta u_i(x)`. -/
@[simp, grind =]
theorem vectorLaplacian_ofLp (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (vectorLaplacian u x).ofLp i = scalarLaplacian (fun y ↦ (u y).ofLp i) x := by rfl

private lemma hasFDerivAt_ofLp {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {g' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hg : HasFDerivAt g g' x) (i : Fin 3) :
    HasFDerivAt (fun y ↦ (g y).ofLp i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp g') x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hg

private lemma fderiv_ofLp_apply {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g x) (i : Fin 3)
    (w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y ↦ (g y).ofLp i) x w = (fderiv ℝ g x w).ofLp i := by
  rw [(hasFDerivAt_ofLp hg.hasFDerivAt i).fderiv]; rfl

private lemma differentiable_toLp {f : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) :
    DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 (f y)) x := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.toContinuousLinearMap
  exact L.differentiableAt.comp x (differentiableAt_pi.mpr hf)

private lemma fderiv_toLp_ofLp {f : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : ∀ k, DifferentiableAt ℝ (fun y ↦ f y k) x)
    (i : Fin 3) (w : EuclideanSpace ℝ (Fin 3)) :
    (fderiv ℝ (fun y ↦ WithLp.toLp 2 (f y)) x w).ofLp i = fderiv ℝ (fun y ↦ f y i) x w :=
  (fderiv_ofLp_apply (differentiable_toLp hf) i w).symm

private lemma differentiableAt_mul_fun {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ f y * g y) x := hf.mul hg

private lemma fderiv_sum_apply {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 3) → ℝ} {x v : EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) :
    fderiv ℝ (fun y ↦ ∑ j ∈ s, f j y) x v = ∑ j ∈ s, fderiv ℝ (f j) x v := by
  rw [(HasFDerivAt.fun_sum fun j hj ↦ (hf j hj).hasFDerivAt).fderiv, sum_apply]

private lemma fderiv_mul_apply {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x v : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y ↦ f y * g y) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  have h : (fun y ↦ f y * g y) = f * g := rfl
  rw [h, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_fderiv_eval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin 3) → F} {x w : EuclideanSpace ℝ (Fin 3)} (hg : ContDiff ℝ 2 g) :
    HasFDerivAt (fun y ↦ fderiv ℝ g y w)
      ((ContinuousLinearMap.apply ℝ F w).comp (fderiv ℝ (fderiv ℝ g) x)) x := by
  have hfg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((hg.contDiffAt (x := x)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp x hfg.hasFDerivAt

private lemma fderiv_fderiv_eval_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin 3) → F} {x v w : EuclideanSpace ℝ (Fin 3)} (hg : ContDiff ℝ 2 g) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v = fderiv ℝ (fderiv ℝ g) x v w := by
  rw [(hasFDerivAt_fderiv_eval hg).fderiv]; rfl

private lemma pressureGrad_differentiableAt {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hp : ContDiff ℝ 2 p) :
    DifferentiableAt ℝ (pressureGrad p) x :=
  differentiable_toLp fun i ↦ (hasFDerivAt_fderiv_eval (w := basisVec i) hp).differentiableAt

/-- Additivity of `pressureGrad` for differentiable scalar fields. -/
theorem pressureGrad_add {p q : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    pressureGrad (fun y ↦ p y + q y) x = pressureGrad p x + pressureGrad q x := by
  ext i; have h : (fun y ↦ p y + q y) = p + q := rfl
  rw [PiLp.add_apply, pressureGrad_ofLp, h, (hp.hasFDerivAt.add hq.hasFDerivAt).fderiv]
  simp [pressureGrad_ofLp]

/-- Additivity of `scalarLaplacian` for `C^2` scalar fields. -/
theorem scalarLaplacian_add {p q : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) (x : EuclideanSpace ℝ (Fin 3)) :
    scalarLaplacian (fun y ↦ p y + q y) x = scalarLaplacian p x + scalarLaplacian q x := by
  have heq : pressureGrad (fun y ↦ p y + q y) = fun y ↦ pressureGrad p y + pressureGrad q y :=
    funext fun y ↦ pressureGrad_add (hp.differentiable two_ne_zero y)
      (hq.differentiable two_ne_zero y)
  rw [scalarLaplacian_def, heq,
    divergence_add (pressureGrad_differentiableAt hp) (pressureGrad_differentiableAt hq),
    ← scalarLaplacian_def, ← scalarLaplacian_def]

private lemma convectiveAccel_differentiableAt
    {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (hv : ContDiff ℝ 2 v) :
    DifferentiableAt ℝ (convectiveAccel u v) x := by
  have heq : convectiveAccel u v = fun y ↦ WithLp.toLp 2 fun i ↦
      ∑ j : Fin 3, (u y).ofLp j * (fderiv ℝ v y (basisVec j)).ofLp i := by
    ext y i; exact convectiveAccel_ofLp u v y i
  rw [heq]
  refine differentiable_toLp fun i ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
  exact differentiableAt_mul_fun (hasFDerivAt_ofLp hu.hasFDerivAt j).differentiableAt
    (hasFDerivAt_ofLp (hasFDerivAt_fderiv_eval hv) i).differentiableAt

/-- Polarized advection divergence identity: for `C^2` vector fields `u` and `v`,
`\nabla \cdot ((u \cdot \nabla) v)(x) = \mathrm{tr}(\nabla u(x) \, \nabla v(x)) +
(u(x) \cdot \nabla)(\nabla \cdot v)(x)`. -/
theorem divergence_convectiveAccel
    {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin 3)) :
    divergence (convectiveAccel u v) x =
      (velocityGradient u x * velocityGradient v x).trace + fderiv ℝ (divergence v) x (u x) := by
  have hu_diff : DifferentiableAt ℝ u x := hu.differentiable two_ne_zero x
  have hconv_diff : DifferentiableAt ℝ (convectiveAccel u v) x :=
    convectiveAccel_differentiableAt hu_diff hv
  have hsymm : IsSymmSndFDerivAt ℝ v x := (hv.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hterm (i : Fin 3) : velocityGradient (convectiveAccel u v) x i i =
      (∑ j : Fin 3, velocityGradient u x j i * velocityGradient v x i j) +
        ∑ j : Fin 3, (u x).ofLp j *
          (fderiv ℝ (fderiv ℝ v) x (basisVec j) (basisVec i)).ofLp i := by
    rw [velocityGradient_apply, ← fderiv_ofLp_apply hconv_diff i (basisVec i)]
    have hfun : (fun y ↦ (convectiveAccel u v y).ofLp i) =
        fun y ↦ ∑ j : Fin 3, (u y).ofLp j * (fderiv ℝ v y (basisVec j)).ofLp i :=
      funext fun y ↦ convectiveAccel_ofLp u v y i
    rw [hfun, fderiv_sum_apply Finset.univ fun j _ ↦
      differentiableAt_mul_fun (hasFDerivAt_ofLp hu_diff.hasFDerivAt j).differentiableAt
        (hasFDerivAt_ofLp (hasFDerivAt_fderiv_eval (x := x) (w := basisVec j) hv)
          i).differentiableAt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd1 := (hasFDerivAt_ofLp hu_diff.hasFDerivAt j).differentiableAt
    have hd2 := (hasFDerivAt_fderiv_eval (x := x) (w := basisVec j) hv).differentiableAt
    rw [fderiv_mul_apply hd1 (hasFDerivAt_ofLp hd2.hasFDerivAt i).differentiableAt,
      fderiv_ofLp_apply hu_diff j (basisVec i), fderiv_ofLp_apply hd2 i (basisVec i),
      fderiv_fderiv_eval_apply hv, hsymm.eq (basisVec i) (basisVec j), velocityGradient_apply,
      velocityGradient_apply]
  have hdiv_deriv : fderiv ℝ (divergence v) x (u x) = ∑ i : Fin 3, ∑ j : Fin 3,
      (u x).ofLp j * (fderiv ℝ (fderiv ℝ v) x (basisVec j) (basisVec i)).ofLp i := by
    have hdiv_eq : divergence v = fun y ↦ ∑ i : Fin 3, (fderiv ℝ v y (basisVec i)).ofLp i :=
      funext fun y ↦ by simp [divergence_def, Matrix.trace]
    rw [hdiv_eq, fderiv_sum_apply Finset.univ fun i _ ↦
      (hasFDerivAt_ofLp (hasFDerivAt_fderiv_eval hv) i).differentiableAt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_ofLp_apply (hasFDerivAt_fderiv_eval hv).differentiableAt i (u x),
      fderiv_fderiv_eval_apply hv]
    conv_lhs => rw [euclidean_eq_sum_basisVec (u x)]
    simp [map_sum, sum_apply, Finset.sum_apply]
  rw [divergence_def, Matrix.trace]
  simp only [Matrix.diag_apply, hterm, Finset.sum_add_distrib, hdiv_deriv]
  congr 1; rw [Finset.sum_comm, Matrix.trace]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.diag_apply, Matrix.mul_apply]

/-- For a `C^2` divergence-free vector field `u`, `\nabla \cdot ((u \cdot \nabla) u) =
\mathrm{tr}((\nabla u)^2)`. -/
theorem divergence_convectiveAccel_self_of_divergence_eq_zero
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 2 u) (hdiv : ∀ y, divergence u y = 0) (x : EuclideanSpace ℝ (Fin 3)) :
    divergence (convectiveAccel u u) x = ((velocityGradient u x) ^ 2).trace := by
  rw [divergence_convectiveAccel hu hu x, sq, funext hdiv, (hasFDerivAt_const (0 : ℝ) x).fderiv,
    zero_apply, add_zero]

private lemma scalarLaplacian_ofLp_eq_sum
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ 2 u)
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    scalarLaplacian (fun z ↦ (u z).ofLp i) y =
      ∑ j : Fin 3, (fderiv ℝ (fun z ↦ fderiv ℝ u z (basisVec j)) y (basisVec j)).ofLp i := by
  have hpg : pressureGrad (fun z ↦ (u z).ofLp i) =
      fun z ↦ WithLp.toLp 2 fun j ↦ (fderiv ℝ u z (basisVec j)).ofLp i := by
    ext z j; rw [pressureGrad_ofLp, fderiv_ofLp_apply (hu.differentiable two_ne_zero z) i]
  rw [scalarLaplacian_def, divergence_def, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, velocityGradient_apply, hpg, fderiv_toLp_ofLp (fun k ↦
    (hasFDerivAt_ofLp (hasFDerivAt_fderiv_eval (x := y) (w := basisVec k) hu) i).differentiableAt)]
  exact fderiv_ofLp_apply (hasFDerivAt_fderiv_eval (x := y) (w := basisVec j) hu).differentiableAt
    i (basisVec j)

private lemma vectorLaplacian_differentiableAt
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ 3 u) :
    DifferentiableAt ℝ (vectorLaplacian u) x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hfu2 : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (m := 2) (by norm_num)
  have heq : vectorLaplacian u = fun y ↦ WithLp.toLp 2 fun i ↦
      ∑ j : Fin 3, (fderiv ℝ (fun z ↦ fderiv ℝ u z (basisVec j)) y (basisVec j)).ofLp i := by
    ext y i; rw [vectorLaplacian_ofLp, scalarLaplacian_ofLp_eq_sum hu2 y i]
  rw [heq]
  refine differentiable_toLp fun i ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
  have hgj : ContDiff ℝ 2 (fun z ↦ fderiv ℝ u z (basisVec j)) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) (basisVec j)).contDiff.comp hfu2
  exact (hasFDerivAt_ofLp (hasFDerivAt_fderiv_eval (x := x) (w := basisVec j) hgj)
    i).differentiableAt

/-- For a `C^3` divergence-free vector field `u`, `\nabla \cdot \Delta u = 0` everywhere. -/
theorem divergence_vectorLaplacian_of_divergence_eq_zero
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 3 u) (hdiv : ∀ y, divergence u y = 0) (x : EuclideanSpace ℝ (Fin 3)) :
    divergence (vectorLaplacian u) x = 0 := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hfu2 : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (m := 2) (by norm_num)
  let g : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun j z ↦ fderiv ℝ u z (basisVec j)
  have hg2 : ∀ j, ContDiff ℝ 2 (g j) := fun j ↦
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) (basisVec j)).contDiff.comp hfu2
  have hv_eq : vectorLaplacian u = fun y ↦ WithLp.toLp 2 fun i ↦
      ∑ j : Fin 3, (fderiv ℝ (g j) y (basisVec j)).ofLp i := by
    ext y i; exact scalarLaplacian_ofLp_eq_sum hu2 y i
  have hterm (i : Fin 3) : velocityGradient (vectorLaplacian u) x i i =
      ∑ j : Fin 3, (fderiv ℝ (fderiv ℝ (g j)) x (basisVec j) (basisVec i)).ofLp i := by
    rw [velocityGradient_apply, hv_eq, fderiv_toLp_ofLp (fun k ↦ DifferentiableAt.fun_sum fun j _ ↦
      (hasFDerivAt_ofLp (hasFDerivAt_fderiv_eval (x := x) (w := basisVec j) (hg2 j))
        k).differentiableAt),
      fderiv_sum_apply Finset.univ fun j _ ↦
        (hasFDerivAt_ofLp (hasFDerivAt_fderiv_eval (x := x) (w := basisVec j) (hg2 j))
          i).differentiableAt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm_gj : IsSymmSndFDerivAt ℝ (g j) x :=
      ((hg2 j).contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    rw [fderiv_ofLp_apply (hasFDerivAt_fderiv_eval (hg2 j)).differentiableAt i (basisVec i),
      fderiv_fderiv_eval_apply (hg2 j), hsymm_gj.eq (basisVec i) (basisVec j)]
  rw [divergence_def, Matrix.trace]; simp only [Matrix.diag_apply, hterm]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hfun_zero : (fun y ↦ ∑ i : Fin 3, (fderiv ℝ (g j) y (basisVec i)).ofLp i) = fun _ ↦ 0 := by
    ext y
    have hsymm_u : IsSymmSndFDerivAt ℝ u y := (hu2.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
    have hswap_y (i : Fin 3) : fderiv ℝ (g j) y (basisVec i) = fderiv ℝ (g i) y (basisVec j) := by
      rw [fderiv_fderiv_eval_apply hu2, fderiv_fderiv_eval_apply hu2]
      exact hsymm_u.eq (basisVec i) (basisVec j)
    have hdiv_eq : divergence u = fun z ↦ ∑ i : Fin 3, (g i z).ofLp i :=
      funext fun z ↦ by simp [divergence_def, Matrix.trace, g]
    have h0 : fderiv ℝ (divergence u) y (basisVec j) = 0 := by
      rw [funext hdiv, (hasFDerivAt_const (0 : ℝ) y).fderiv, zero_apply]
    rw [hdiv_eq, fderiv_sum_apply Finset.univ fun i _ ↦
      (hasFDerivAt_ofLp ((hg2 i).differentiable two_ne_zero y).hasFDerivAt i).differentiableAt]
      at h0
    rw [← h0]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hswap_y i, fderiv_ofLp_apply ((hg2 i).differentiable two_ne_zero y) i (basisVec j)]
  have h0x : fderiv ℝ (fun y ↦ ∑ i : Fin 3, (fderiv ℝ (g j) y (basisVec i)).ofLp i)
      x (basisVec j) = 0 := by rw [hfun_zero, (hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply]
  rw [fderiv_sum_apply Finset.univ fun i _ ↦
    (hasFDerivAt_ofLp (hasFDerivAt_fderiv_eval (w := basisVec i) (hg2 j)) i).differentiableAt]
    at h0x
  rw [← h0x]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [fderiv_ofLp_apply (hasFDerivAt_fderiv_eval (hg2 j)).differentiableAt i (basisVec j),
      fderiv_fderiv_eval_apply (hg2 j)]

/-- Bradshaw's instantaneous pressure Poisson equation: for an incompressible `C^3` velocity field
`u`, kinematic pressure `p`, and differentiable divergence-free acceleration `accel` satisfying
`accel + (u \cdot \nabla) u + \nabla p = \nu \Delta u`,
`\Delta p(x) = \frac{1}{2}\omega^2(x) - s^2(x)`. -/
theorem scalarLaplacian_pressure_eq_half_enstrophy_sub_strainSq
    {u accel : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} {ν : ℝ}
    (hu : ContDiff ℝ 3 u) (haccel : Differentiable ℝ accel)
    (hdiv_u : ∀ y, divergence u y = 0) (hdiv_accel : ∀ y, divergence accel y = 0)
    (hmom : ∀ y, accel y + convectiveAccel u u y + pressureGrad p y = ν • vectorLaplacian u y)
    (x : EuclideanSpace ℝ (Fin 3)) :
    scalarLaplacian p x =
      (1 / 2 : ℝ) * enstrophy (velocityGradient u x) - strainSq (velocityGradient u x) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hpg_eq : pressureGrad p =
      fun y ↦ (ν • vectorLaplacian u y - accel y) - convectiveAccel u u y := by
    ext y i; have hy := congrArg (fun z ↦ z.ofLp i) (hmom y)
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hy ⊢; linarith
  have hd_vlap : DifferentiableAt ℝ (fun y ↦ ν • vectorLaplacian u y) x :=
    (vectorLaplacian_differentiableAt hu).const_smul ν
  have hd_sub1 : DifferentiableAt ℝ (fun y ↦ ν • vectorLaplacian u y - accel y) x :=
    hd_vlap.sub (haccel x)
  rw [scalarLaplacian_def, hpg_eq,
    divergence_sub hd_sub1
      (convectiveAccel_differentiableAt (hu2.differentiable two_ne_zero x) hu2),
    divergence_sub hd_vlap (haccel x), divergence_smul ν (vectorLaplacian_differentiableAt hu),
    divergence_vectorLaplacian_of_divergence_eq_zero hu hdiv_u x, hdiv_accel x,
    divergence_convectiveAccel_self_of_divergence_eq_zero hu2 hdiv_u x, mul_zero, sub_zero,
    zero_sub, neg_trace_sq_eq_half_enstrophy_sub_strainSq]

/-- Trace-form Reynolds-decomposed fluctuating pressure Poisson equation: subtracting the mean
Poisson equation `\Delta pbar = -\mathrm{tr}((\nabla ubar)^2) - meanTraceSq` from
`\Delta(pbar + p) = -\mathrm{tr}((\nabla(ubar + u))^2)` yields the linear mean-shear source plus the
turbulent nonlinear source. -/
theorem reynolds_fluctuating_pressure_poisson_of_trace_sq
    {ubar u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {pbar p : EuclideanSpace ℝ (Fin 3) → ℝ} {meanTraceSq : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hubar : DifferentiableAt ℝ ubar x) (hu : DifferentiableAt ℝ u x)
    (hpbar : ContDiff ℝ 2 pbar) (hp : ContDiff ℝ 2 p)
    (h_tot : scalarLaplacian (fun y ↦ pbar y + p y) x =
      -((velocityGradient (fun y ↦ ubar y + u y) x) ^ 2).trace)
    (h_mean : scalarLaplacian pbar x = -((velocityGradient ubar x) ^ 2).trace - meanTraceSq) :
    scalarLaplacian p x =
      -2 * (∑ i : Fin 3, ∑ j : Fin 3, velocityGradient ubar x i j * velocityGradient u x j i) -
        (((velocityGradient u x) ^ 2).trace - meanTraceSq) := by
  have hadd_lap := scalarLaplacian_add hpbar hp x
  rw [velocityGradient_add hubar hu] at h_tot
  let B := velocityGradient ubar x
  let A := velocityGradient u x
  have htr_expand : ((B + A) ^ 2).trace =
      (B ^ 2).trace + 2 * (∑ i : Fin 3, ∑ j : Fin 3, B i j * A j i) + (A ^ 2).trace := by
    have hsq : (B + A) ^ 2 = B ^ 2 + B * A + A * B + A ^ 2 := by
      simp only [sq, Matrix.add_mul, Matrix.mul_add]; abel
    have hBA : (B * A).trace = ∑ i : Fin 3, ∑ j : Fin 3, B i j * A j i := by
      simp [Matrix.trace, Matrix.mul_apply]
    rw [hsq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm A B, hBA]
    ring
  change scalarLaplacian (fun y ↦ pbar y + p y) x = -((B + A) ^ 2).trace at h_tot
  change scalarLaplacian pbar x = -(B ^ 2).trace - meanTraceSq at h_mean
  linarith

/-- Reynolds-decomposed fluctuating pressure Poisson equation for `C^2` incompressible mean and
fluctuating velocity fields `ubar, u`. -/
theorem reynolds_fluctuating_pressure_poisson
    {ubar u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {pbar p : EuclideanSpace ℝ (Fin 3) → ℝ} {meanTraceSq : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hubar : ContDiff ℝ 2 ubar) (hu : ContDiff ℝ 2 u)
    (hpbar : ContDiff ℝ 2 pbar) (hp : ContDiff ℝ 2 p)
    (hdiv_ubar : ∀ y, divergence ubar y = 0) (hdiv_u : ∀ y, divergence u y = 0)
    (h_tot : scalarLaplacian (fun y ↦ pbar y + p y) x =
      -divergence (convectiveAccel (fun y ↦ ubar y + u y) (fun y ↦ ubar y + u y)) x)
    (h_mean : scalarLaplacian pbar x = -divergence (convectiveAccel ubar ubar) x - meanTraceSq) :
    scalarLaplacian p x =
      -2 * (∑ i : Fin 3, ∑ j : Fin 3, velocityGradient ubar x i j * velocityGradient u x j i) -
        (((velocityGradient u x) ^ 2).trace - meanTraceSq) := by
  have hdiv_sum : ∀ y, divergence (fun z ↦ ubar z + u z) y = 0 := fun y ↦ by
    rw [divergence_add (hubar.differentiable two_ne_zero y) (hu.differentiable two_ne_zero y),
      hdiv_ubar y, hdiv_u y, add_zero]
  rw [divergence_convectiveAccel_self_of_divergence_eq_zero (hubar.add hu) hdiv_sum x] at h_tot
  rw [divergence_convectiveAccel_self_of_divergence_eq_zero hubar hdiv_ubar x] at h_mean
  exact reynolds_fluctuating_pressure_poisson_of_trace_sq
    (hubar.differentiable two_ne_zero x) (hu.differentiable two_ne_zero x) hpbar hp h_tot h_mean

/-! ### Invariants, Characteristic Cubic, Complexification, and Schur–Henrici Decomposition -/

/-- The Chong–Perry–Cantwell second invariant `Q_a = -\frac{1}{2}\mathrm{tr}(A^2)` of `A`. -/
def secondInvariant (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := -(1 / 2 : ℝ) * (A ^ 2).trace
/-- Definitional expansion of `secondInvariant`. -/
theorem secondInvariant_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    secondInvariant A = -(1 / 2 : ℝ) * (A ^ 2).trace := by rfl

/-- The Chong–Perry–Cantwell third invariant `R_a = -\det A` of `A`. -/
def thirdInvariant (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := -A.det
/-- Definitional expansion of `thirdInvariant`. -/
theorem thirdInvariant_def (A : Matrix (Fin 3) (Fin 3) ℝ) : thirdInvariant A = -A.det := by rfl

/-- `secondInvariant A = \frac{1}{2}(\frac{1}{2}\omega^2 - s^2)`. -/
theorem secondInvariant_eq_half_source (A : Matrix (Fin 3) (Fin 3) ℝ) :
    secondInvariant A = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * enstrophy A - strainSq A) := by
  rw [secondInvariant_def, ← neg_trace_sq_eq_half_enstrophy_sub_strainSq]; ring

/-- `-\mathrm{tr}(A^2) = 2 Q_a`. -/
theorem neg_trace_sq_eq_two_mul_secondInvariant (A : Matrix (Fin 3) (Fin 3) ℝ) :
    -(A ^ 2).trace = 2 * secondInvariant A := by rw [secondInvariant_def]; ring

/-- Depressed characteristic cubic `\chi_A(X) = X^3 + Q_a X + R_a` when `A.trace = 0`. -/
theorem charpoly_eq_cubic_of_trace_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.trace = 0) :
    A.charpoly = X ^ 3 + C (secondInvariant A) * X + C (thirdInvariant A) := by
  have htr : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply] using hA
  have hQ : secondInvariant A = A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 1 1 * A 2 2 -
      A 0 1 * A 1 0 - A 0 2 * A 2 0 - A 1 2 * A 2 1 := by
    have htr_sq : (A 0 0 + A 1 1 + A 2 2) ^ 2 = 0 := by rw [htr]; ring
    rw [secondInvariant_def, sq, Matrix.trace]
    simp only [Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply]; linarith
  have htr_poly : C (A 0 0 + A 1 1 + A 2 2) * (X : ℝ[X]) ^ 2 = 0 := by rw [htr, map_zero, zero_mul]
  rw [Matrix.charpoly, Matrix.det_fin_three, hQ, thirdInvariant_def, Matrix.det_fin_three]
  linear_combination -htr_poly + (by
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_sub,
      map_add, map_sub, map_neg, map_mul]
    ring :
    (A.charmatrix 0 0 * A.charmatrix 1 1 * A.charmatrix 2 2 -
      A.charmatrix 0 0 * A.charmatrix 1 2 * A.charmatrix 2 1 -
      A.charmatrix 0 1 * A.charmatrix 1 0 * A.charmatrix 2 2 +
      A.charmatrix 0 1 * A.charmatrix 1 2 * A.charmatrix 2 0 +
      A.charmatrix 0 2 * A.charmatrix 1 0 * A.charmatrix 2 1 -
      A.charmatrix 0 2 * A.charmatrix 1 1 * A.charmatrix 2 0) =
      X ^ 3 - C (A 0 0 + A 1 1 + A 2 2) * X ^ 2 +
        C (A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 1 1 * A 2 2 -
          A 0 1 * A 1 0 - A 0 2 * A 2 0 - A 1 2 * A 2 1) * X +
        C (-(A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
          A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0)))

/-- Entrywise complexification `A \mapsto A_{\mathbb{C}}` of a `3 × 3` real matrix. -/
def complexify (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℂ := A.map Complex.ofReal
/-- Definitional expansion of `complexify`. -/
theorem complexify_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    complexify A = A.map Complex.ofReal := by rfl
/-- Entrywise evaluation `(complexify A) i j = (A i j : ℂ)`. -/
@[simp, grind =]
theorem complexify_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    complexify A i j = (A i j : ℂ) := by rfl

private lemma complexify_eq_mapMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) :
    complexify A = RingHom.mapMatrix Complex.ofRealHom A := rfl

private lemma charpoly_complexify (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (complexify A).charpoly = A.charpoly.map Complex.ofRealHom :=
  Matrix.charpoly_map A Complex.ofRealHom

/-- Multiset of three complex eigenvalues of `A` counted with algebraic multiplicity. -/
def eigenvalueMultiset (A : Matrix (Fin 3) (Fin 3) ℝ) : Multiset ℂ := (complexify A).charpoly.roots
/-- Definitional expansion of `eigenvalueMultiset`. -/
theorem eigenvalueMultiset_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    eigenvalueMultiset A = (complexify A).charpoly.roots := by rfl

/-- Henrici–Keylock frame-invariant squared shearing content
`\sigma^2 = (complexify A).normalityDepartureSq`. -/
def shearingContentSq (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (complexify A).normalityDepartureSq
/-- Definitional expansion of `shearingContentSq`. -/
theorem shearingContentSq_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    shearingContentSq A = (complexify A).normalityDepartureSq := by rfl

/-- Every `3 × 3` real matrix has `3` complex eigenvalues counted with multiplicity. -/
@[simp]
theorem card_eigenvalueMultiset (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (eigenvalueMultiset A).card = 3 := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (complexify A)
  rw [eigenvalueMultiset_def,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT,
    Multiset.card_map]
  rfl

/-- Sum of the complex eigenvalues of `A` (with multiplicity) equals `(A.trace : ℂ)`. -/
theorem sum_eigenvalueMultiset_eq_trace (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (eigenvalueMultiset A).sum = (A.trace : ℂ) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (complexify A)
  rw [eigenvalueMultiset_def,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT]
  have htr := Matrix.trace_pow_eq_sum_diag_pow_of_mem_unitaryGroup_isUpperTriangular hU hT 1
  simp only [pow_one, Finset.sum_eq_multiset_sum] at htr
  rw [← htr, Matrix.trace, Matrix.trace]; simp [Matrix.diag_apply]

/-- Product of the complex eigenvalues of `A` (with multiplicity) equals `(A.det : ℂ)`. -/
theorem prod_eigenvalueMultiset_eq_det (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (eigenvalueMultiset A).prod = (A.det : ℂ) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (complexify A)
  rw [eigenvalueMultiset_def,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT]
  have hdet := Matrix.det_eq_prod_diag_of_mem_unitaryGroup_isUpperTriangular hU hT
  rw [Finset.prod_eq_multiset_prod] at hdet
  rw [← hdet, complexify_eq_mapMatrix, ← RingHom.map_det]; rfl

/-- Depressed characteristic cubic of `complexify A` when `A.trace = 0`. -/
theorem charpoly_complexify_eq_cubic_of_trace_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.trace = 0) : (complexify A).charpoly =
      X ^ 3 + C (secondInvariant A : ℂ) * X + C (thirdInvariant A : ℂ) := by
  rw [charpoly_complexify, charpoly_eq_cubic_of_trace_eq_zero hA]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

/-- Every eigenvalue `z ∈ eigenvalueMultiset A` of a trace-free `3 × 3` real matrix satisfies
`z ^ 3 + Q_a z + R_a = 0`. -/
theorem isRoot_cubic_of_mem_eigenvalueMultiset {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.trace = 0) {z : ℂ} (hz : z ∈ eigenvalueMultiset A) :
    z ^ 3 + (secondInvariant A : ℂ) * z + (thirdInvariant A : ℂ) = 0 := by
  have hroot : (complexify A).charpoly.IsRoot z := (Polynomial.mem_roots'.mp hz).2
  rw [charpoly_complexify_eq_cubic_of_trace_eq_zero hA] at hroot
  simpa [Polynomial.IsRoot] using hroot

/-- Conjugate symmetry `(eigenvalueMultiset A).map star = eigenvalueMultiset A`. -/
theorem conj_eigenvalueMultiset (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (eigenvalueMultiset A).map star = eigenvalueMultiset A := by
  let p : ℂ[X] := (complexify A).charpoly
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (complexify A)
  have hp_ne : p ≠ 0 := by
    rw [show p = (complexify A).charpoly from rfl,
      Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hU hT]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero _
  have hp_conj : p.map (starRingEnd ℂ) = p := by
    rw [show p = A.charpoly.map Complex.ofRealHom from charpoly_complexify A, Polynomial.map_map]
    congr 1; ext r; exact Complex.conj_ofReal r
  have hdvd_conj : ∀ (w : ℂ) (k : ℕ), (X - C w) ^ k ∣ p → (X - C (star w)) ^ k ∣ p := by
    intro w k ⟨q, hq⟩
    refine ⟨q.map (starRingEnd ℂ), ?_⟩
    have hmap := congrArg (Polynomial.map (starRingEnd ℂ)) hq
    rwa [hp_conj, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C] at hmap
  rw [eigenvalueMultiset_def, Multiset.ext]
  intro z
  rw [show z = star (star z) from (star_star z).symm,
    Multiset.count_map_eq_count' star p.roots star_injective (star z), star_star,
    Polynomial.count_roots, Polynomial.count_roots]
  exact le_antisymm ((Polynomial.le_rootMultiplicity_iff hp_ne).mpr (by
      simpa [star_star] using hdvd_conj (star z) _
        ((Polynomial.le_rootMultiplicity_iff hp_ne).mp le_rfl)))
    ((Polynomial.le_rootMultiplicity_iff hp_ne).mpr
      (hdvd_conj z _ ((Polynomial.le_rootMultiplicity_iff hp_ne).mp le_rfl)))

/-- Complexification preserves the squared Frobenius norm: `‖complexify A‖ ^ 2 = gradMagSq A`. -/
theorem frobenius_norm_sq_complexify (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖complexify A‖ ^ 2 = gradMagSq A := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, gradMagSq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [complexify_apply, Complex.normSq_ofReal, sq]

/-- Squared shearing content is nonnegative (`0 ≤ \sigma^2`). -/
theorem shearingContentSq_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ shearingContentSq A :=
  Matrix.normalityDepartureSq_nonneg (complexify A)

/-- Partition `a^2 = \sum_{\lambda} |\lambda|^2 + \sigma^2` of squared gradient magnitude. -/
theorem gradMagSq_eq_sum_norm_sq_add_shearingContentSq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gradMagSq A =
      ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum + shearingContentSq A := by
  rw [shearingContentSq_def, Matrix.normalityDepartureSq_eq_frobenius_norm_sq_sub,
    frobenius_norm_sq_complexify, eigenvalueMultiset_def]
  ring

/-- Squared shearing content never exceeds squared gradient magnitude (`\sigma^2 ≤ a^2`). -/
theorem shearingContentSq_le_gradMagSq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    shearingContentSq A ≤ gradMagSq A := by
  have hsum : 0 ≤ ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum :=
    Multiset.sum_nonneg fun x hx ↦ by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg _
  linarith [gradMagSq_eq_sum_norm_sq_add_shearingContentSq A]

/-! ### Explicit Unitary Schur Form `A = U (Λ + N) U*` and Exact Enstrophy–Strain–Shear Split -/

/-- Explicit unitary Schur decomposition `complexify A = U * (Matrix.diagonal lam + N) * star U`
with `U` unitary and `N` strictly upper-triangular. -/
theorem exists_schur_decomposition (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin 3) ℂ,
      ∃ (lam : Fin 3 → ℂ) (N : Matrix (Fin 3) (Fin 3) ℂ),
        N.IsStrictlyUpperTriangular ∧
        complexify A = U * (Matrix.diagonal lam + N) * star U := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (complexify A)
  let T : Matrix (Fin 3) (Fin 3) ℂ := star U * complexify A * U
  let lam : Fin 3 → ℂ := fun i ↦ T i i
  refine ⟨U, hU, lam, T - Matrix.diagonal lam, ?_, ?_⟩
  · rw [Matrix.isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag]
    exact ⟨hT.sub (Matrix.blockTriangular_diagonal lam), fun i ↦ by simp [lam]⟩
  · rw [add_sub_cancel (Matrix.diagonal lam) T]
    calc
      complexify A = (U * star U) * complexify A * (U * star U) := by
        rw [Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul, Matrix.mul_one]
      _ = U * T * star U := by simp only [T, Matrix.mul_assoc]

section SchurInvariance

variable {A : Matrix (Fin 3) (Fin 3) ℝ} {U : Matrix (Fin 3) (Fin 3) ℂ}
  {lam : Fin 3 → ℂ} {N : Matrix (Fin 3) (Fin 3) ℂ}

/-- `\Lambda \mathsf{N}` is strictly upper-triangular whenever `\mathsf{N}` is. -/
theorem isStrictlyUpperTriangular_diagonal_mul (lam : Fin 3 → ℂ)
    {N : Matrix (Fin 3) (Fin 3) ℂ} (hN : N.IsStrictlyUpperTriangular) :
    (Matrix.diagonal lam * N).IsStrictlyUpperTriangular :=
  hN.mul_left (Matrix.blockTriangular_diagonal lam)

/-- `\mathsf{N} \Lambda` is strictly upper-triangular whenever `\mathsf{N}` is. -/
theorem isStrictlyUpperTriangular_mul_diagonal (lam : Fin 3 → ℂ)
    {N : Matrix (Fin 3) (Fin 3) ℂ} (hN : N.IsStrictlyUpperTriangular) :
    (N * Matrix.diagonal lam).IsStrictlyUpperTriangular :=
  hN.mul_right (Matrix.blockTriangular_diagonal lam)

/-- `\mathsf{N}^2` is strictly upper-triangular whenever `\mathsf{N}` is. -/
theorem isStrictlyUpperTriangular_sq {N : Matrix (Fin 3) (Fin 3) ℂ}
    (hN : N.IsStrictlyUpperTriangular) : (N ^ 2).IsStrictlyUpperTriangular :=
  sq N ▸ hN.mul hN

private lemma star_mul_complexify_mul_eq (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hSchur : complexify A = U * (Matrix.diagonal lam + N) * star U) :
    star U * complexify A * U = Matrix.diagonal lam + N := by
  rw [hSchur]
  calc
    star U * (U * (Matrix.diagonal lam + N) * star U) * U =
        (star U * U) * (Matrix.diagonal lam + N) * (star U * U) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal lam + N := by
      rw [Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul, Matrix.mul_one]

/-- In any unitary Schur decomposition of `A`, `eigenvalueMultiset A = Finset.univ.val.map lam`. -/
theorem eigenvalueMultiset_eq_of_schur (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hN : N.IsStrictlyUpperTriangular)
    (hSchur : complexify A = U * (Matrix.diagonal lam + N) * star U) :
    eigenvalueMultiset A = Finset.univ.val.map lam := by
  have hconj := star_mul_complexify_mul_eq hU hSchur
  have hT : (star U * complexify A * U).IsUpperTriangular :=
    hconj ▸ (Matrix.blockTriangular_diagonal lam).add hN.isUpperTriangular
  rw [eigenvalueMultiset_def,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT]
  exact Multiset.map_congr rfl fun i _ ↦ by
    rw [hconj, Matrix.add_apply, Matrix.diagonal_apply_eq, hN.diag_eq_zero i, add_zero]

/-- In any unitary Schur decomposition of `A`, `‖N‖ ^ 2 = shearingContentSq A`. -/
theorem norm_sq_schur_nilpotent_eq_shearingContentSq (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hN : N.IsStrictlyUpperTriangular)
    (hSchur : complexify A = U * (Matrix.diagonal lam + N) * star U) :
    ‖N‖ ^ 2 = shearingContentSq A := by
  have hconj := star_mul_complexify_mul_eq hU hSchur
  have hT : (star U * complexify A * U).IsUpperTriangular :=
    hconj ▸ (Matrix.blockTriangular_diagonal lam).add hN.isUpperTriangular
  rw [shearingContentSq_def, Matrix.normalityDepartureSq_eq_sum_strictUpper hU hT,
    Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Complex.normSq_eq_norm_sq]
  rw [(Fintype.sum_prod_type fun p : Fin 3 × Fin 3 ↦ ‖N p.1 p.2‖ ^ 2).symm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hlt : p.1 < p.2
  · simp [hlt, hconj, Matrix.diagonal_apply_ne _ hlt.ne]
  · simp [hlt, hN hlt]

/-- In any unitary Schur decomposition of `A`, `a^2 = \sum_i |\lambda_i|^2 + \|\mathsf{N}\|^2`. -/
theorem gradMagSq_eq_sum_norm_sq_add_norm_sq_of_schur (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hN : N.IsStrictlyUpperTriangular)
    (hSchur : complexify A = U * (Matrix.diagonal lam + N) * star U) :
    gradMagSq A = (∑ i : Fin 3, ‖lam i‖ ^ 2) + ‖N‖ ^ 2 := by
  rw [gradMagSq_eq_sum_norm_sq_add_shearingContentSq,
    eigenvalueMultiset_eq_of_schur hU hN hSchur,
    norm_sq_schur_nilpotent_eq_shearingContentSq hU hN hSchur, Multiset.map_map]
  rfl

/-- In any unitary Schur decomposition of `A`, `((A ^ 2).trace : ℂ) = \sum_i \lambda_i^2`. -/
theorem trace_sq_eq_sum_sq_of_schur (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hN : N.IsStrictlyUpperTriangular)
    (hSchur : complexify A = U * (Matrix.diagonal lam + N) * star U) :
    ((A ^ 2).trace : ℂ) = ∑ i : Fin 3, (lam i) ^ 2 := by
  have hconj := star_mul_complexify_mul_eq hU hSchur
  have htr_strict : ∀ {M : Matrix (Fin 3) (Fin 3) ℂ},
      M.IsStrictlyUpperTriangular → M.trace = 0 := fun hM ↦ by
    rw [Matrix.trace]; exact Finset.sum_eq_zero fun i _ ↦ hM.diag_eq_zero i
  have hsq_A : ((A ^ 2).trace : ℂ) = ((complexify A) ^ 2).trace := by
    rw [complexify_eq_mapMatrix, ← map_pow, Matrix.trace, Matrix.trace]; simp
  have htr_conj : ((complexify A) ^ 2).trace = ((Matrix.diagonal lam + N) ^ 2).trace := by
    have hpow : (star U * complexify A * U) ^ 2 = star U * (complexify A) ^ 2 * U := by
      simp only [sq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U (star U), Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
    rw [← hconj, hpow, Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
  have hexp : (Matrix.diagonal lam + N) ^ 2 = Matrix.diagonal (fun i ↦ (lam i) ^ 2) +
      (Matrix.diagonal lam * N + N * Matrix.diagonal lam + N ^ 2) := by
    simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.diagonal_mul_diagonal]; abel
  rw [hsq_A, htr_conj, hexp, Matrix.trace_add, Matrix.trace_diagonal,
    htr_strict (((isStrictlyUpperTriangular_diagonal_mul lam hN).add
      (isStrictlyUpperTriangular_mul_diagonal lam hN)).add (isStrictlyUpperTriangular_sq hN)),
    add_zero]

/-- Complex source identity `((\frac{1}{2}\omega^2 - s^2) : ℂ) = -\sum_i \lambda_i^2` for any
unitary Schur decomposition of `A`. -/
theorem half_enstrophy_sub_strainSq_coe_eq_of_schur (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hN : N.IsStrictlyUpperTriangular)
    (hSchur : complexify A = U * (Matrix.diagonal lam + N) * star U) :
    (((1 / 2 : ℝ) * enstrophy A - strainSq A : ℝ) : ℂ) = -∑ i : Fin 3, (lam i) ^ 2 := by
  rw [← neg_trace_sq_eq_half_enstrophy_sub_strainSq, Complex.ofReal_neg,
    trace_sq_eq_sum_sq_of_schur hU hN hSchur]

/-- Real source identity `\frac{1}{2}\omega^2 - s^2 = -\sum_i \mathrm{Re}(\lambda_i^2)` for any
unitary Schur decomposition of `A`. -/
theorem half_enstrophy_sub_strainSq_eq_of_schur (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hN : N.IsStrictlyUpperTriangular)
    (hSchur : complexify A = U * (Matrix.diagonal lam + N) * star U) :
    (1 / 2 : ℝ) * enstrophy A - strainSq A = -∑ i : Fin 3, ((lam i) ^ 2).re := by
  simpa [Complex.neg_re, Complex.re_sum] using
    congrArg Complex.re (half_enstrophy_sub_strainSq_coe_eq_of_schur hU hN hSchur)

/-- Enstrophy Schur-splitting `\frac{1}{2}\omega^2 = \frac{1}{2}\sigma^2 + \sum_i
(\mathrm{Im}\,\lambda_i)^2` for any unitary Schur decomposition of `A`. -/
theorem half_enstrophy_eq_of_schur (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hN : N.IsStrictlyUpperTriangular)
    (hSchur : complexify A = U * (Matrix.diagonal lam + N) * star U) :
    (1 / 2 : ℝ) * enstrophy A =
      (1 / 2 : ℝ) * shearingContentSq A + ∑ i : Fin 3, (lam i).im ^ 2 := by
  have hsum := gradMagSq_eq_half_enstrophy_add_strainSq A
  have hmag := gradMagSq_eq_sum_norm_sq_add_norm_sq_of_schur hU hN hSchur
  rw [norm_sq_schur_nilpotent_eq_shearingContentSq hU hN hSchur] at hmag
  have hdiff := half_enstrophy_sub_strainSq_eq_of_schur hU hN hSchur
  have hnorm_re_im : (∑ i : Fin 3, ‖lam i‖ ^ 2) =
      (∑ i : Fin 3, (lam i).re ^ 2) + ∑ i : Fin 3, (lam i).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hsq_re : (∑ i : Fin 3, ((lam i) ^ 2).re) =
      (∑ i : Fin 3, (lam i).re ^ 2) - ∑ i : Fin 3, (lam i).im ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sq, Complex.mul_re, sq, sq]
  linarith

/-- Strain Schur-splitting `s^2 = \frac{1}{2}\sigma^2 + \sum_i (\mathrm{Re}\,\lambda_i)^2` for any
unitary Schur decomposition of `A`. -/
theorem strainSq_eq_of_schur (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hN : N.IsStrictlyUpperTriangular)
    (hSchur : complexify A = U * (Matrix.diagonal lam + N) * star U) :
    strainSq A = (1 / 2 : ℝ) * shearingContentSq A + ∑ i : Fin 3, (lam i).re ^ 2 := by
  have hsum := gradMagSq_eq_half_enstrophy_add_strainSq A
  have hmag := gradMagSq_eq_sum_norm_sq_add_norm_sq_of_schur hU hN hSchur
  rw [norm_sq_schur_nilpotent_eq_shearingContentSq hU hN hSchur] at hmag
  have hω := half_enstrophy_eq_of_schur hU hN hSchur
  have hnorm_re_im : (∑ i : Fin 3, ‖lam i‖ ^ 2) =
      (∑ i : Fin 3, (lam i).re ^ 2) + ∑ i : Fin 3, (lam i).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  linarith

end SchurInvariance

/-- Basis-free complex source-eigenvalue identity
`((\frac{1}{2}\omega^2 - s^2) : ℂ) = -\sum_{\lambda \in \mathrm{eig}(A)} \lambda^2`. -/
theorem half_enstrophy_sub_strainSq_coe_eq_neg_sum_eigenvalue_sq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (((1 / 2 : ℝ) * enstrophy A - strainSq A : ℝ) : ℂ) =
      -((eigenvalueMultiset A).map (· ^ 2)).sum := by
  obtain ⟨U, hU, lam, N, hN, hSchur⟩ := exists_schur_decomposition A
  rw [eigenvalueMultiset_eq_of_schur hU hN hSchur, Multiset.map_map]
  exact half_enstrophy_sub_strainSq_coe_eq_of_schur hU hN hSchur

/-- Basis-free real source-eigenvalue identity
`\frac{1}{2}\omega^2 - s^2 = -\sum_{\lambda \in \mathrm{eig}(A)} \mathrm{Re}(\lambda^2)`. -/
theorem half_enstrophy_sub_strainSq_eq_neg_sum_eigenvalue_re (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 / 2 : ℝ) * enstrophy A - strainSq A =
      -((eigenvalueMultiset A).map (fun z : ℂ ↦ (z ^ 2).re)).sum := by
  obtain ⟨U, hU, lam, N, hN, hSchur⟩ := exists_schur_decomposition A
  rw [eigenvalueMultiset_eq_of_schur hU hN hSchur, Multiset.map_map]
  exact half_enstrophy_sub_strainSq_eq_of_schur hU hN hSchur

/-- Basis-free enstrophy splitting
`\frac{1}{2}\omega^2 = \frac{1}{2}\sigma^2 + \sum_{\lambda} (\mathrm{Im}\,\lambda)^2`. -/
theorem half_enstrophy_eq_half_shearingContentSq_add_sum_im_sq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 / 2 : ℝ) * enstrophy A =
      (1 / 2 : ℝ) * shearingContentSq A +
        ((eigenvalueMultiset A).map (fun z : ℂ ↦ z.im ^ 2)).sum := by
  obtain ⟨U, hU, lam, N, hN, hSchur⟩ := exists_schur_decomposition A
  rw [eigenvalueMultiset_eq_of_schur hU hN hSchur, Multiset.map_map]
  exact half_enstrophy_eq_of_schur hU hN hSchur

/-- Basis-free strain splitting `s^2 = \frac{1}{2}\sigma^2 + \sum_{\lambda}
(\mathrm{Re}\,\lambda)^2`. -/
theorem strainSq_eq_half_shearingContentSq_add_sum_re_sq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    strainSq A =
      (1 / 2 : ℝ) * shearingContentSq A +
        ((eigenvalueMultiset A).map (fun z : ℂ ↦ z.re ^ 2)).sum := by
  obtain ⟨U, hU, lam, N, hN, hSchur⟩ := exists_schur_decomposition A
  rw [eigenvalueMultiset_eq_of_schur hU hN hSchur, Multiset.map_map]
  exact strainSq_eq_of_schur hU hN hSchur

/-! ### Silence, Pure Shear, Dimensionless Measures, and Shared Canonical Carriers -/

/-- A velocity-gradient tensor `A` is silent when `\frac{1}{2}\omega^2 - s^2 = 0`. -/
def IsSilent (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop := (1 / 2 : ℝ) * enstrophy A - strainSq A = 0
/-- Definitional expansion of `IsSilent`. -/
theorem isSilent_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsSilent A = ((1 / 2 : ℝ) * enstrophy A - strainSq A = 0) := by rfl
/-- Characterization of `IsSilent A` as `(1 / 2 : ℝ) * enstrophy A - strainSq A = 0`. -/
@[simp, grind =]
theorem isSilent_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    IsSilent A ↔ (1 / 2 : ℝ) * enstrophy A - strainSq A = 0 := by rfl

/-- `A` is silent if and only if `(A ^ 2).trace = 0`. -/
theorem isSilent_iff_trace_sq_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ} :
    IsSilent A ↔ (A ^ 2).trace = 0 := by
  rw [isSilent_iff, ← neg_trace_sq_eq_half_enstrophy_sub_strainSq, neg_eq_zero]

/-- `A` is silent if and only if its second invariant `Q_a` vanishes. -/
theorem isSilent_iff_secondInvariant_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ} :
    IsSilent A ↔ secondInvariant A = 0 := by
  rw [isSilent_iff, secondInvariant_eq_half_source]; constructor <;> intro h <;> linarith

/-- A velocity-gradient tensor `A` is pure shear when it is nilpotent (`IsNilpotent A`). -/
def IsPureShear (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop := IsNilpotent A
/-- Definitional expansion of `IsPureShear`. -/
theorem isPureShear_def (A : Matrix (Fin 3) (Fin 3) ℝ) : IsPureShear A = IsNilpotent A := by rfl
/-- Characterization of `IsPureShear A` as `IsNilpotent A`. -/
@[simp, grind =]
theorem isPureShear_iff {A : Matrix (Fin 3) (Fin 3) ℝ} : IsPureShear A ↔ IsNilpotent A := by rfl

private lemma conj_unitary_pow {U M : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) (k : ℕ) :
    (star U * M * U) ^ k = star U * M ^ k * U := by
  induction k with
  | zero => simp [Unitary.star_mul_self_of_mem hU]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul]

private lemma complex_eq_zero_of_pow_eq_zero {z : ℂ} {k : ℕ} (hz : z ^ k = 0) : z = 0 := by
  induction k with
  | zero => simp at hz
  | succ k ih => exact (mul_eq_zero.mp (pow_succ z k ▸ hz)).elim ih id

private lemma pow_three_eq_zero_of_eigenvalueMultiset_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ}
    (heig : eigenvalueMultiset A = Multiset.replicate 3 0) : A ^ 3 = 0 := by
  obtain ⟨U, hU, lam, N, hN, hSchur⟩ := exists_schur_decomposition A
  rw [eigenvalueMultiset_eq_of_schur hU hN hSchur] at heig
  have hlam_zero : ∀ i : Fin 3, lam i = 0 := fun i ↦
    (Multiset.mem_replicate.mp (heig ▸ Multiset.mem_map_of_mem lam (Finset.mem_univ i))).2
  have hdiag_zero : Matrix.diagonal lam = 0 := by
    ext i j; by_cases hij : i = j <;> simp [hij, hlam_zero]
  have hN3 : N ^ 3 = 0 := by simpa using hN.pow_card_eq_zero
  have hA3_complex : (complexify A) ^ 3 = 0 := by
    rw [hSchur, hdiag_zero, zero_add]
    calc
      (U * N * star U) ^ 3 = U * N ^ 3 * star U := by
        simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul,
          ← Matrix.mul_assoc (star U) U, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul]
      _ = 0 := by rw [hN3, Matrix.mul_zero, Matrix.zero_mul]
  ext i j; have hij := congrFun (congrFun hA3_complex i) j
  rw [complexify_eq_mapMatrix, ← map_pow] at hij
  exact Complex.ofReal_injective hij

/-- `A` is pure shear if and only if `eigenvalueMultiset A = Multiset.replicate 3 0`. -/
theorem isPureShear_iff_eigenvalueMultiset_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ} :
    IsPureShear A ↔ eigenvalueMultiset A = Multiset.replicate 3 0 := by
  refine ⟨?_, fun heig ↦ ⟨3, pow_three_eq_zero_of_eigenvalueMultiset_eq_zero heig⟩⟩
  rintro ⟨k, hk⟩
  obtain ⟨U, hU, lam, N, hN, hSchur⟩ := exists_schur_decomposition A
  have hconj := star_mul_complexify_mul_eq hU hSchur
  have hT : (Matrix.diagonal lam + N).IsUpperTriangular :=
    (Matrix.blockTriangular_diagonal lam).add hN.isUpperTriangular
  have hpow_T : (Matrix.diagonal lam + N) ^ k = 0 := by
    have hAk : (complexify A) ^ k = 0 := by rw [complexify_eq_mapMatrix, ← map_pow, hk, map_zero]
    rw [← hconj, conj_unitary_pow hU k, hAk, Matrix.mul_zero, Matrix.zero_mul]
  have hlam_zero : ∀ i : Fin 3, lam i = 0 := fun i ↦ by
    have hdiag := Matrix.pow_apply_diag_of_isUpperTriangular hT k i
    rw [hpow_T, Matrix.zero_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
      hN.diag_eq_zero i, add_zero] at hdiag
    exact complex_eq_zero_of_pow_eq_zero hdiag.symm
  rw [eigenvalueMultiset_eq_of_schur hU hN hSchur]
  refine Multiset.eq_replicate.mpr ⟨by simp, fun z hz ↦ ?_⟩
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz; exact hlam_zero i

/-- A `3 × 3` real matrix is pure shear if and only if `A ^ 3 = 0`. -/
theorem isPureShear_iff_pow_three_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ} :
    IsPureShear A ↔ A ^ 3 = 0 :=
  ⟨fun h ↦ pow_three_eq_zero_of_eigenvalueMultiset_eq_zero
    (isPureShear_iff_eigenvalueMultiset_eq_zero.mp h), fun h ↦ ⟨3, h⟩⟩

/-- Every pure-shear velocity-gradient tensor is trace-free (`A.trace = 0`). -/
theorem IsPureShear.trace_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (h : IsPureShear A) :
    A.trace = 0 := by
  have htr := sum_eigenvalueMultiset_eq_trace A
  rw [isPureShear_iff_eigenvalueMultiset_eq_zero.mp h, Multiset.sum_replicate, smul_zero] at htr
  exact Complex.ofReal_injective htr.symm

/-- Every pure-shear velocity-gradient tensor has zero determinant (`A.det = 0`). -/
theorem IsPureShear.det_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (h : IsPureShear A) :
    A.det = 0 := by
  have hdet := prod_eigenvalueMultiset_eq_det A
  rw [isPureShear_iff_eigenvalueMultiset_eq_zero.mp h, Multiset.prod_replicate,
    zero_pow (by decide)] at hdet
  exact Complex.ofReal_injective hdet.symm

/-- Every pure-shear velocity-gradient tensor is silent (`\frac{1}{2}\omega^2 - s^2 = 0`). -/
theorem IsPureShear.isSilent {A : Matrix (Fin 3) (Fin 3) ℝ} (h : IsPureShear A) : IsSilent A := by
  rw [isSilent_iff, half_enstrophy_sub_strainSq_eq_neg_sum_eigenvalue_re,
    isPureShear_iff_eigenvalueMultiset_eq_zero.mp h]; simp

/-- Dimensionless cancellation defect `\chi = \frac{|\frac{1}{2}\omega^2 - s^2|}{a^2}`. -/
def cancellationDefect (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  |(1 / 2 : ℝ) * enstrophy A - strainSq A| / gradMagSq A
/-- Definitional expansion of `cancellationDefect`. -/
theorem cancellationDefect_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cancellationDefect A = |(1 / 2 : ℝ) * enstrophy A - strainSq A| / gradMagSq A := by rfl

/-- Dimensionless second invariant `\hat{q} = \frac{Q_a}{a^2}`. -/
def normSecondInvariant (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := secondInvariant A / gradMagSq A
/-- Definitional expansion of `normSecondInvariant`. -/
theorem normSecondInvariant_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    normSecondInvariant A = secondInvariant A / gradMagSq A := by rfl

/-- Dimensionless third invariant `\hat{r} = \frac{R_a}{a^3}`. -/
def normThirdInvariant (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := thirdInvariant A / (gradMag A) ^ 3
/-- Definitional expansion of `normThirdInvariant`. -/
theorem normThirdInvariant_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    normThirdInvariant A = thirdInvariant A / (gradMag A) ^ 3 := by rfl

/-- Dimensionless shear fraction `f = \frac{\sigma^2}{a^2}`. -/
def shearFraction (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := shearingContentSq A / gradMagSq A
/-- Definitional expansion of `shearFraction`. -/
theorem shearFraction_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    shearFraction A = shearingContentSq A / gradMagSq A := by rfl

/-- `cancellationDefect A` is nonnegative. -/
theorem cancellationDefect_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ cancellationDefect A :=
  div_nonneg (abs_nonneg _) (gradMagSq_nonneg A)

/-- Exact relation `\chi = 2 |\hat{q}|`. -/
theorem cancellationDefect_eq_two_mul_abs_normSecondInvariant (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cancellationDefect A = 2 * |normSecondInvariant A| := by
  have hQ : (1 / 2 : ℝ) * enstrophy A - strainSq A = 2 * secondInvariant A := by
    linarith [secondInvariant_eq_half_source A]
  rw [cancellationDefect_def, normSecondInvariant_def, hQ, abs_div,
    abs_of_nonneg (gradMagSq_nonneg A), abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
    mul_div_assoc]

/-- `shearFraction A` is nonnegative. -/
theorem shearFraction_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ shearFraction A :=
  div_nonneg (shearingContentSq_nonneg A) (gradMagSq_nonneg A)

/-- `shearFraction A ≤ 1` for every `3 × 3` real matrix `A`. -/
theorem shearFraction_le_one (A : Matrix (Fin 3) (Fin 3) ℝ) : shearFraction A ≤ 1 := by
  rw [shearFraction_def]
  by_cases h0 : gradMagSq A = 0
  · rw [h0, div_zero]; norm_num
  · exact (div_le_one (lt_of_le_of_ne (gradMagSq_nonneg A) (Ne.symm h0))).mpr
      (shearingContentSq_le_gradMagSq A)

/-- For `A ≠ 0`, `1 - f = \frac{\sum_{\lambda} |\lambda|^2}{a^2}`. -/
theorem one_sub_shearFraction_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ≠ 0) :
    1 - shearFraction A =
      ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum / gradMagSq A := by
  have hne : gradMagSq A ≠ 0 := mt gradMagSq_eq_zero_iff.mp hA
  rw [shearFraction_def, one_sub_div hne, gradMagSq_eq_sum_norm_sq_add_shearingContentSq A,
    add_sub_cancel_right]

/-- For `A ≠ 0`, `shearFraction A = 1` if and only if `IsPureShear A`. -/
theorem shearFraction_eq_one_iff_isPureShear {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ≠ 0) :
    shearFraction A = 1 ↔ IsPureShear A := by
  obtain ⟨U, hU, lam, N, hN, hSchur⟩ := exists_schur_decomposition A
  have hpos : 0 < gradMagSq A := gradMagSq_pos_iff.mpr hA
  have hsub : shearFraction A = 1 ↔ 1 - shearFraction A = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hsum_eq : ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum =
      ∑ i : Fin 3, ‖lam i‖ ^ 2 := by
    rw [eigenvalueMultiset_eq_of_schur hU hN hSchur, Multiset.map_map]; rfl
  rw [hsub, one_sub_shearFraction_eq hA, hsum_eq, div_eq_zero_iff, or_iff_left hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    isPureShear_iff_eigenvalueMultiset_eq_zero, eigenvalueMultiset_eq_of_schur hU hN hSchur]
  refine ⟨fun h ↦ Multiset.eq_replicate.mpr ⟨by simp, fun z hz ↦ ?_⟩, fun h i _ ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
  · have hmem : lam i ∈ Multiset.replicate 3 (0 : ℂ) :=
      h ▸ Multiset.mem_map_of_mem lam (Finset.mem_univ i)
    rw [(Multiset.mem_replicate.mp hmem).2, norm_zero, zero_pow two_ne_zero]

/-- Normalised invariant metric `m = \max(2 |\hat{q}|, (2 |\hat{r}|)^{2/3})`. -/
def invariantMetric (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  max (2 * |normSecondInvariant A|) ((2 * |normThirdInvariant A|) ^ ((2 : ℝ) / 3))
/-- Definitional expansion of `invariantMetric`. -/
theorem invariantMetric_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    invariantMetric A =
      max (2 * |normSecondInvariant A|) ((2 * |normThirdInvariant A|) ^ ((2 : ℝ) / 3)) := by rfl
/-- `invariantMetric A` is nonnegative. -/
theorem invariantMetric_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ invariantMetric A := by
  rw [invariantMetric_def]; exact le_max_of_le_left (by positivity)
/-- `invariantMetric A` written as `m = \max(\chi, (2 |\hat{r}|)^{2/3})`. -/
theorem invariantMetric_eq_max_cancellationDefect (A : Matrix (Fin 3) (Fin 3) ℝ) :
    invariantMetric A =
      max (cancellationDefect A) ((2 * |normThirdInvariant A|) ^ ((2 : ℝ) / 3)) := by
  rw [invariantMetric_def, cancellationDefect_eq_two_mul_abs_normSecondInvariant]

/-- Rank-one plane shear layer `g \, \boldsymbol{t} \otimes \boldsymbol{n}`. -/
def planeShearLayer (g : ℝ) (t n : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  g • Matrix.vecMulVec t.ofLp n.ofLp
/-- Definitional expansion of `planeShearLayer`. -/
theorem planeShearLayer_def (g : ℝ) (t n : EuclideanSpace ℝ (Fin 3)) :
    planeShearLayer g t n = g • Matrix.vecMulVec t.ofLp n.ofLp := by rfl
/-- Entrywise evaluation `(planeShearLayer g t n) i j = g * t_i * n_j`. -/
@[simp, grind =]
theorem planeShearLayer_apply (g : ℝ) (t n : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    planeShearLayer g t n i j = g * t.ofLp i * n.ofLp j := by
  rw [planeShearLayer_def, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc]

/-- Trace of `planeShearLayer g t n` vanishes when `⟪t, n⟫_ℝ = 0`. -/
theorem planeShearLayer_trace_of_ortho {t n : EuclideanSpace ℝ (Fin 3)} (g : ℝ)
    (h : ⟪t, n⟫_ℝ = 0) : (planeShearLayer g t n).trace = 0 := by
  have hsum : ∑ i : Fin 3, t.ofLp i * n.ofLp i = 0 := by
    rw [PiLp.inner_apply] at h; simpa [RCLike.inner_apply, mul_comm] using h
  rw [Matrix.trace]
  calc
    ∑ i : Fin 3, planeShearLayer g t n i i = g * ∑ i : Fin 3, t.ofLp i * n.ofLp i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [planeShearLayer_apply, mul_assoc]
    _ = 0 := by rw [hsum, mul_zero]

/-- Square of `planeShearLayer g t n` vanishes when `⟪t, n⟫_ℝ = 0`. -/
theorem planeShearLayer_sq_of_ortho {t n : EuclideanSpace ℝ (Fin 3)} (g : ℝ)
    (h : ⟪t, n⟫_ℝ = 0) : (planeShearLayer g t n) ^ 2 = 0 := by
  have hsum : ∑ k : Fin 3, n.ofLp k * t.ofLp k = 0 := by
    rw [PiLp.inner_apply] at h; simpa [RCLike.inner_apply] using h
  ext i j; rw [sq, Matrix.mul_apply, Matrix.zero_apply]
  calc
    ∑ k : Fin 3, planeShearLayer g t n i k * planeShearLayer g t n k j =
        (g ^ 2 * t.ofLp i * n.ofLp j) * ∑ k : Fin 3, n.ofLp k * t.ofLp k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [planeShearLayer_apply, planeShearLayer_apply]; ring
    _ = 0 := by rw [hsum, mul_zero]

/-- Every orthogonal rank-one plane shear layer (`⟪t, n⟫_ℝ = 0`) is pure shear. -/
theorem isPureShear_planeShearLayer_of_ortho {t n : EuclideanSpace ℝ (Fin 3)} (g : ℝ)
    (h : ⟪t, n⟫_ℝ = 0) : IsPureShear (planeShearLayer g t n) :=
  ⟨2, planeShearLayer_sq_of_ortho g h⟩

/-- Squared gradient magnitude of `planeShearLayer g t n` for unit `t, n` equals `g ^ 2`. -/
theorem gradMagSq_planeShearLayer {t n : EuclideanSpace ℝ (Fin 3)} (g : ℝ)
    (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) : gradMagSq (planeShearLayer g t n) = g ^ 2 := by
  have ht_sq : ∑ i : Fin 3, (t.ofLp i) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) ht; rw [one_pow, EuclideanSpace.norm_sq_eq] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hn_sq : ∑ j : Fin 3, (n.ofLp j) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hn; rw [one_pow, EuclideanSpace.norm_sq_eq] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hrow : ∀ i : Fin 3, ∑ j : Fin 3, (planeShearLayer g t n i j) ^ 2 =
      g ^ 2 * (t.ofLp i) ^ 2 * ∑ j : Fin 3, (n.ofLp j) ^ 2 := fun i ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [planeShearLayer_apply]; ring
  rw [gradMagSq_eq_sum_sq]; simp_rw [hrow, hn_sq, mul_one, ← Finset.mul_sum, ht_sq, mul_one]

/-- Gradient magnitude of `planeShearLayer g t n` for unit `t, n` equals `|g|`. -/
theorem gradMag_planeShearLayer {t n : EuclideanSpace ℝ (Fin 3)} (g : ℝ)
    (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) : gradMag (planeShearLayer g t n) = |g| := by
  rw [← Real.sqrt_sq (gradMag_nonneg (planeShearLayer g t n)), ← gradMagSq_eq_gradMag_sq,
    gradMagSq_planeShearLayer g ht hn, Real.sqrt_sq_eq_abs]

/-- Equilateral three-eigenvalue multiset
`\{\lambda_0, \lambda_0 e^{2\pi i / 3}, \lambda_0 e^{-2\pi i / 3}\}`. -/
def equilateralMultiset (lam0 : ℂ) : Multiset ℂ :=
  {lam0, lam0 * Complex.exp (2 * Real.pi * Complex.I / 3),
    lam0 * Complex.exp (-2 * Real.pi * Complex.I / 3)}
/-- Definitional expansion of `equilateralMultiset`. -/
theorem equilateralMultiset_def (lam0 : ℂ) :
    equilateralMultiset lam0 =
      {lam0, lam0 * Complex.exp (2 * Real.pi * Complex.I / 3),
        lam0 * Complex.exp (-2 * Real.pi * Complex.I / 3)} := by rfl
/-- `equilateralMultiset lam0` has cardinality `3`. -/
@[simp]
theorem card_equilateralMultiset (lam0 : ℂ) : (equilateralMultiset lam0).card = 3 := by rfl
/-- `equilateralMultiset 0` reduces to `Multiset.replicate 3 0`. -/
@[simp]
theorem equilateralMultiset_zero : equilateralMultiset 0 = Multiset.replicate 3 0 := by
  refine Multiset.eq_replicate.mpr ⟨card_equilateralMultiset 0, fun z hz ↦ ?_⟩
  simp only [equilateralMultiset_def, zero_mul] at hz; simpa using hz

/-! ### Concrete Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 3)` -/

/-- Non-degenerate continuum witness: a steady swirling rigid-body rotation velocity field on
`EuclideanSpace ℝ (Fin 3)` with centrifugal pressure satisfies all hypotheses of Bradshaw's
instantaneous pressure Poisson equation and has strictly positive pressure Laplacian. -/
theorem exists_swirling_flow_pressure_poisson_pos :
    ∃ (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiff ℝ 3 u ∧ ContDiff ℝ 2 p ∧ IsIncompressible u ∧
      (∀ y, convectiveAccel u u y + pressureGrad p y = 0) ∧
      ∀ x, 0 < scalarLaplacian p x ∧
        scalarLaplacian p x =
          (1 / 2 : ℝ) * enstrophy (velocityGradient u x) - strainSq (velocityGradient u x) := by
  let P0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let P1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 ![-x.ofLp 1, x.ofLp 0, 0]
  let p : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * (x.ofLp 0 * x.ofLp 0 + x.ofLp 1 * x.ofLp 1)
  let L_u : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![-P1, P0, 0])
  have hu_eq : u = L_u := by ext x i; fin_cases i <;> rfl
  have hu3 : ContDiff ℝ 3 u := hu_eq ▸ L_u.contDiff
  have hp2 : ContDiff ℝ 2 p := by
    change ContDiff ℝ 2 (fun x ↦ (1 / 2 : ℝ) * (P0 x * P0 x + P1 x * P1 x))
    exact contDiff_const.mul ((P0.contDiff.mul P0.contDiff).add (P1.contDiff.mul P1.contDiff))
  let M_rot : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  have hgrad_u : ∀ x, velocityGradient u x = M_rot := fun x ↦ by
    ext i j; rw [velocityGradient_apply, hu_eq, L_u.fderiv]
    fin_cases i <;> fin_cases j <;> simp [L_u, P0, P1, M_rot, basisVec_ofLp]
  have hdiv_u : ∀ y, divergence u y = 0 := fun y ↦ by
    rw [divergence_def, hgrad_u y, Matrix.trace]; simp [Fin.sum_univ_three, M_rot]
  have hp_grad : ∀ y, pressureGrad p y = WithLp.toLp 2 ![y.ofLp 0, y.ofLp 1, 0] := fun y ↦ by
    have hp_eq : p = (1 / 2 : ℝ) • (⇑P0 * ⇑P0 + ⇑P1 * ⇑P1) := by ext z; simp [p, P0, P1]
    have hd := (((P0.hasFDerivAt (x := y)).mul (P0.hasFDerivAt (x := y))).add
      ((P1.hasFDerivAt (x := y)).mul (P1.hasFDerivAt (x := y)))).const_smul (1 / 2 : ℝ)
    ext i; rw [pressureGrad_ofLp, hp_eq, hd.fderiv]
    fin_cases i <;> simp [P0, P1, basisVec_ofLp] <;> ring
  have hmom : ∀ y, convectiveAccel u u y + pressureGrad p y = 0 := fun y ↦ by
    ext i; rw [PiLp.add_apply, PiLp.zero_apply, convectiveAccel_ofLp, hgrad_u y, hp_grad y]
    fin_cases i <;> simp [u, M_rot]
  have hdiv_zero : ∀ y, divergence (fun _ : EuclideanSpace ℝ (Fin 3) ↦
      (0 : EuclideanSpace ℝ (Fin 3))) y = 0 := fun y ↦ by
    simp [divergence_def, velocityGradient_def, Matrix.trace]
  refine ⟨u, p, hu3, hp2, ⟨hu3.differentiable (by norm_num), hdiv_u⟩, hmom, fun x ↦ ?_⟩
  have hlap_eq := scalarLaplacian_pressure_eq_half_enstrophy_sub_strainSq
    (u := u) (accel := fun _ ↦ 0) (p := p) (ν := 0) hu3 (differentiable_const 0) hdiv_u hdiv_zero
    (fun y ↦ by rw [zero_add, hmom y, zero_smul]) x
  refine ⟨?_, hlap_eq⟩
  rw [hlap_eq, ← neg_trace_sq_eq_half_enstrophy_sub_strainSq, hgrad_u x, sq, Matrix.trace]
  simp [Fin.sum_univ_three, Matrix.mul_apply, M_rot]

end Papers.arxiv_2609_32543
