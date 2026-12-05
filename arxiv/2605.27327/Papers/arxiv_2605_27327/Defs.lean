module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Hicken, "A collocation scheme that is
   equivalent to discontinuous Galerkin discretizations", arXiv:2605.27327v1,
   https://arxiv.org/abs/2605.27327v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.ModalBasis
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Data.Matrix.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Definitions for Modal-Collocation and Summation-by-Parts Operators

Core definitions and foundational matrix-quadrature identities for modal-collocation (MC) and
diagonal-norm summation-by-parts (SBP) discretizations on $D$-dimensional elements
$\Omega \subseteq \mathbb{R}^D$, stated on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`Matrix`, `MvPolynomial.restrictTotalDegree`, `MeasureTheory.Measure`, and
`NumericalAnalysis.DiscontinuousGalerkin.vandermondeMatrix`):

1. **Polynomial space dimension and $L^2(\Omega)$ orthonormality** (`\label{sec:prelim}`,
   `\label{eq:ortho}`): `polySpaceDim`, `finrank_restrictTotalDegree_eq`, `l2InnerOn`, and
   `IsL2OrthonormalOn`.
2. **Quadrature rules, Vandermonde matrices, and mass matrix** (`\label{eq:vandermonde}`):
   `IsPositiveInterior`, `IsExactOfDegreeOn`, `vandermondeMat`, `derivVandermondeMat`,
   `weightDiag`, `massMatrix`, and `massMatrix_eq_one_of_orthonormal_exact`.
3. **Diagonal-norm SBP operators, modal-collocation operators, and boundary compatibility**
   (`\label{def:sbp}`, `\label{def:mc}`, `\label{def:compatibility}`, `\label{eq:mc_nonortho}`,
   `\label{eq:proj_nonortho}`): `IsDiagonalNormSBP`, `mcOperator`, `IsModalCollocationOp`,
   `genMcOperator`, `AreCompatibleQuadratures`, `mcBoundaryProj`, and `genMcBoundaryProj`.

## Main declarations

- `Papers.arxiv_2605_27327`: `polySpaceDim`, `finrank_restrictTotalDegree_eq`, `l2InnerOn`,
  `IsL2OrthonormalOn`, `IsPositiveInterior`, `IsExactOfDegreeOn`, `vandermondeMat`,
  `derivVandermondeMat`, `weightDiag`, `massMatrix`, `massMatrix_eq_one_of_orthonormal_exact`,
  `IsDiagonalNormSBP`, `mcOperator`, `IsModalCollocationOp`, `genMcOperator`,
  `AreCompatibleQuadratures`, `mcBoundaryProj`, `genMcBoundaryProj`.

## Source correspondence

- `mc-sbp.tex` (`arXiv:2605.27327`, `\label{sec:methods}`):
  - `\label{sec:prelim}` & `\label{eq:ortho}`: `polySpaceDim`,
    `finrank_restrictTotalDegree_eq`, `l2InnerOn`, `IsL2OrthonormalOn`.
  - `\label{eq:vandermonde}`: `vandermondeMat`, `derivVandermondeMat`, `weightDiag`, `massMatrix`,
    `massMatrix_eq_one_of_orthonormal_exact`.
  - `\label{def:sbp}` (`\label{eq:sbp_accuracy}`, `\label{eq:sbp_boundary}`): `IsDiagonalNormSBP`.
  - `\label{def:mc}`: `mcOperator`, `IsModalCollocationOp`.
  - `\label{def:compatibility}` (`\label{eq:compatibility}`): `AreCompatibleQuadratures`,
    `mcBoundaryProj`.
  - `\label{sec:generalizations}` (`\label{eq:mc_nonortho}`, `\label{eq:proj_nonortho}`):
    `genMcOperator`, `genMcBoundaryProj`.
-/

@[expose] public section

namespace Papers.arxiv_2605_27327

open MeasureTheory
open scoped Matrix

/-! ### 1. Polynomial Space Dimension and $L^2(\Omega)$ Orthonormality -/

section PolynomialSpace

/-- Dimension $N_P = \binom{P + D}{D}$ of the space of $D$-variate polynomials of total degree
at most $P$. -/
def polySpaceDim (P D : ℕ) : ℕ :=
  (P + D).choose D

theorem polySpaceDim_def (P D : ℕ) : polySpaceDim P D = (P + D).choose D := rfl

@[simp, grind =]
theorem polySpaceDim_apply (P D : ℕ) : polySpaceDim P D = (P + D).choose D := rfl

/-- The `ℝ`-vector space `MvPolynomial.restrictTotalDegree (Fin D) ℝ P` of $D$-variate real
polynomials of total degree at most $P$ has dimension `polySpaceDim P D`. -/
theorem finrank_restrictTotalDegree_eq (P D : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin D) ℝ P) = polySpaceDim P D := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, polySpaceDim_def]

/-- Continuous $L^2(\Omega)$ inner product $\int_{\Omega} f(\bm{x}) g(\bm{x}) \, d\mu(\bm{x})$ on
a domain $\Omega \subseteq \mathbb{R}^D$. -/
noncomputable def l2InnerOn {D : ℕ} (μ : Measure (Fin D → ℝ)) (Ω : Set (Fin D → ℝ))
    (f g : (Fin D → ℝ) → ℝ) : ℝ :=
  ∫ x in Ω, f x * g x ∂μ

theorem l2InnerOn_def {D : ℕ} (μ : Measure (Fin D → ℝ)) (Ω : Set (Fin D → ℝ))
    (f g : (Fin D → ℝ) → ℝ) :
    l2InnerOn μ Ω f g = ∫ x in Ω, f x * g x ∂μ := rfl

@[simp, grind =]
theorem l2InnerOn_apply {D : ℕ} (μ : Measure (Fin D → ℝ)) (Ω : Set (Fin D → ℝ))
    (f g : (Fin D → ℝ) → ℝ) :
    l2InnerOn μ Ω f g = ∫ x in Ω, f x * g x ∂μ := rfl

/-- Orthonormality of a finite family $\{\mathcal{V}_i\}_{i=1}^{N_P}$ of functions on
$\Omega \subseteq \mathbb{R}^D$ with respect to $L^2(\Omega, \mu)$:
$\int_{\Omega} \mathcal{V}_i \mathcal{V}_j \, d\mu = \delta_{ij}$. -/
def IsL2OrthonormalOn {D NP : ℕ} (μ : Measure (Fin D → ℝ)) (Ω : Set (Fin D → ℝ))
    (V : Fin NP → (Fin D → ℝ) → ℝ) : Prop :=
  ∀ i j : Fin NP, l2InnerOn μ Ω (V i) (V j) = if i = j then 1 else 0

theorem isL2OrthonormalOn_def {D NP : ℕ} (μ : Measure (Fin D → ℝ)) (Ω : Set (Fin D → ℝ))
    (V : Fin NP → (Fin D → ℝ) → ℝ) :
    IsL2OrthonormalOn μ Ω V =
      ∀ i j : Fin NP, l2InnerOn μ Ω (V i) (V j) = if i = j then 1 else 0 := rfl

@[simp, grind =]
theorem isL2OrthonormalOn_iff {D NP : ℕ} (μ : Measure (Fin D → ℝ)) (Ω : Set (Fin D → ℝ))
    (V : Fin NP → (Fin D → ℝ) → ℝ) :
    IsL2OrthonormalOn μ Ω V ↔
      ∀ i j : Fin NP, l2InnerOn μ Ω (V i) (V j) = if i = j then 1 else 0 := Iff.rfl

end PolynomialSpace

/-! ### 2. Quadrature Rules, Vandermonde Matrices, and Mass Matrix -/

section QuadratureAndVandermonde

/-- A quadrature rule `(x, w)` is positive-interior on $\Omega \subseteq \mathbb{R}^D$ when every
node lies in $\Omega$ and every weight is strictly positive. -/
def IsPositiveInterior {D N : ℕ} (Ω : Set (Fin D → ℝ)) (x : Fin N → Fin D → ℝ)
    (w : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, x i ∈ Ω) ∧ (∀ i : Fin N, 0 < w i)

theorem isPositiveInterior_def {D N : ℕ} (Ω : Set (Fin D → ℝ)) (x : Fin N → Fin D → ℝ)
    (w : Fin N → ℝ) :
    IsPositiveInterior Ω x w = ((∀ i : Fin N, x i ∈ Ω) ∧ (∀ i : Fin N, 0 < w i)) := rfl

@[simp, grind =]
theorem isPositiveInterior_iff {D N : ℕ} (Ω : Set (Fin D → ℝ)) (x : Fin N → Fin D → ℝ)
    (w : Fin N → ℝ) :
    IsPositiveInterior Ω x w ↔ (∀ i : Fin N, x i ∈ Ω) ∧ (∀ i : Fin N, 0 < w i) := Iff.rfl

/-- A quadrature rule `(x, w)` is exact of total degree $Q$ on $(\Omega, \mu)$ when it integrates
every $D$-variate polynomial $p$ of total degree at most $Q$ exactly:
$\sum_{k=1}^N w_k p(\bm{x}_k) = \int_\Omega p(\bm{x}) \, d\mu(\bm{x})$. -/
def IsExactOfDegreeOn {D N : ℕ} (μ : Measure (Fin D → ℝ)) (Ω : Set (Fin D → ℝ))
    (x : Fin N → Fin D → ℝ) (w : Fin N → ℝ) (Q : ℕ) : Prop :=
  ∀ p : MvPolynomial (Fin D) ℝ, p.totalDegree ≤ Q →
    ∑ k : Fin N, w k * MvPolynomial.eval (x k) p = ∫ y in Ω, MvPolynomial.eval y p ∂μ

theorem isExactOfDegreeOn_def {D N : ℕ} (μ : Measure (Fin D → ℝ)) (Ω : Set (Fin D → ℝ))
    (x : Fin N → Fin D → ℝ) (w : Fin N → ℝ) (Q : ℕ) :
    IsExactOfDegreeOn μ Ω x w Q =
      ∀ p : MvPolynomial (Fin D) ℝ, p.totalDegree ≤ Q →
        ∑ k : Fin N, w k * MvPolynomial.eval (x k) p = ∫ y in Ω, MvPolynomial.eval y p ∂μ := rfl

@[simp, grind =]
theorem isExactOfDegreeOn_iff {D N : ℕ} (μ : Measure (Fin D → ℝ)) (Ω : Set (Fin D → ℝ))
    (x : Fin N → Fin D → ℝ) (w : Fin N → ℝ) (Q : ℕ) :
    IsExactOfDegreeOn μ Ω x w Q ↔
      ∀ p : MvPolynomial (Fin D) ℝ, p.totalDegree ≤ Q →
        ∑ k : Fin N, w k * MvPolynomial.eval (x k) p = ∫ y in Ω, MvPolynomial.eval y p ∂μ := Iff.rfl

/-- Generalized Vandermonde matrix $[\mat{V}]_{i, j} = \mathcal{V}_j(\bm{x}_i)$, reusing
`NumericalAnalysis.DiscontinuousGalerkin.vandermondeMatrix`. -/
def vandermondeMat {D N NP : ℕ} (V : Fin NP → (Fin D → ℝ) → ℝ)
    (x : Fin N → Fin D → ℝ) : Matrix (Fin N) (Fin NP) ℝ :=
  NumericalAnalysis.DiscontinuousGalerkin.vandermondeMatrix V x

theorem vandermondeMat_def {D N NP : ℕ} (V : Fin NP → (Fin D → ℝ) → ℝ)
    (x : Fin N → Fin D → ℝ) :
    vandermondeMat V x =
      NumericalAnalysis.DiscontinuousGalerkin.vandermondeMatrix V x := rfl

@[simp, grind =]
theorem vandermondeMat_apply {D N NP : ℕ} (V : Fin NP → (Fin D → ℝ) → ℝ)
    (x : Fin N → Fin D → ℝ) (i : Fin N) (j : Fin NP) :
    vandermondeMat V x i j = V j (x i) := rfl

/-- Partial-derivative Vandermonde matrix
$[\mat{V}_{x_d}]_{i, j} = \frac{\partial \mathcal{V}_j}{\partial x_d}(\bm{x}_i)$ obtained by
evaluating a coordinate derivative family `dV_d` at nodes `x`. -/
def derivVandermondeMat {D N NP : ℕ} (dV : Fin NP → (Fin D → ℝ) → ℝ)
    (x : Fin N → Fin D → ℝ) : Matrix (Fin N) (Fin NP) ℝ :=
  NumericalAnalysis.DiscontinuousGalerkin.vandermondeMatrix dV x

theorem derivVandermondeMat_def {D N NP : ℕ} (dV : Fin NP → (Fin D → ℝ) → ℝ)
    (x : Fin N → Fin D → ℝ) :
    derivVandermondeMat dV x =
      NumericalAnalysis.DiscontinuousGalerkin.vandermondeMatrix dV x := rfl

@[simp, grind =]
theorem derivVandermondeMat_apply {D N NP : ℕ} (dV : Fin NP → (Fin D → ℝ) → ℝ)
    (x : Fin N → Fin D → ℝ) (i : Fin N) (j : Fin NP) :
    derivVandermondeMat dV x i j = dV j (x i) := rfl

/-- Diagonal quadrature weight matrix $\mat{W} = \mathrm{diag}(w_1, \dots, w_N)$. -/
def weightDiag {N : ℕ} (w : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal w

theorem weightDiag_def {N : ℕ} (w : Fin N → ℝ) : weightDiag w = Matrix.diagonal w := rfl

@[simp, grind =]
theorem weightDiag_apply {N : ℕ} (w : Fin N → ℝ) (i j : Fin N) :
    weightDiag w i j = if i = j then w i else 0 := Matrix.diagonal_apply w i j

/-- Discrete quadrature mass matrix $\mat{M} = \hat{\mat{V}}^T \mat{W} \hat{\mat{V}}$. -/
def massMatrix {N NP : ℕ} (V : Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin NP) (Fin NP) ℝ :=
  Vᵀ * W * V

theorem massMatrix_def {N NP : ℕ} (V : Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    massMatrix V W = Vᵀ * W * V := rfl

/-- When $\{\mathcal{V}_j\}$ are polynomials of total degree at most $P$ that are orthonormal in
$L^2(\Omega, \mu)$ and the quadrature `(x, w)` is exact of degree $2P$, the discrete mass matrix
satisfies $\mat{V}^T \mat{W} \mat{V} = \mat{I}_{N_P}$. -/
theorem massMatrix_eq_one_of_orthonormal_exact {D N NP P : ℕ}
    {μ : Measure (Fin D → ℝ)} {Ω : Set (Fin D → ℝ)}
    {x : Fin N → Fin D → ℝ} {w : Fin N → ℝ}
    {polyV : Fin NP → MvPolynomial (Fin D) ℝ}
    (hdeg : ∀ j : Fin NP, (polyV j).totalDegree ≤ P)
    (horth : IsL2OrthonormalOn μ Ω (fun j y ↦ MvPolynomial.eval y (polyV j)))
    (hexact : IsExactOfDegreeOn μ Ω x w (2 * P)) :
    massMatrix (vandermondeMat (fun j y ↦ MvPolynomial.eval y (polyV j)) x) (weightDiag w) =
      (1 : Matrix (Fin NP) (Fin NP) ℝ) := by
  ext i j
  rw [massMatrix_def, Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∑ k : Fin N, (vandermondeMat (fun l y ↦ MvPolynomial.eval y (polyV l)) x)ᵀ i k *
      (weightDiag w * vandermondeMat (fun l y ↦ MvPolynomial.eval y (polyV l)) x) k j =
      ∑ k : Fin N, w k * MvPolynomial.eval (x k) (polyV i * polyV j) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.transpose_apply, vandermondeMat_apply, weightDiag_def, Matrix.diagonal_mul,
      map_mul]
    ring
  rw [hsum]
  have hprod_deg : (polyV i * polyV j).totalDegree ≤ 2 * P := by
    calc (polyV i * polyV j).totalDegree
        ≤ (polyV i).totalDegree + (polyV j).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ P + P := Nat.add_le_add (hdeg i) (hdeg j)
      _ = 2 * P := (two_mul P).symm
  rw [hexact (polyV i * polyV j) hprod_deg]
  have hint : ∫ y in Ω, MvPolynomial.eval y (polyV i * polyV j) ∂μ =
      l2InnerOn μ Ω (fun y ↦ MvPolynomial.eval y (polyV i))
        (fun y ↦ MvPolynomial.eval y (polyV j)) := by
    simp only [l2InnerOn_apply, map_mul]
  rw [hint, horth i j]

end QuadratureAndVandermonde

/-! ### 3. Diagonal-Norm SBP Operators, MC Operators, and Boundary Compatibility -/

section OperatorsAndCompatibility

/-- **Definition 1 (`\label{def:sbp}`)**: Diagonal-norm, first-derivative summation-by-parts
operator. A matrix $\mat{D}_{x_d} \in \mathbb{R}^{N \times N}$ is a diagonal-norm SBP operator
with respect to Vandermonde matrices $\mat{V}, \mat{V}_{x_d} \in \mathbb{R}^{N \times N_P}$,
positive diagonal norm weights $w_i > 0$, and boundary flux matrix
$[\mat{B}_{x_d}]_{ij} = \int_\Gamma \mathcal{V}_i \mathcal{V}_j n_{x_d} \, d\Gamma$ if:
1. Derivative accuracy (`\label{eq:sbp_accuracy}`): $\mat{D}_{x_d} \mat{V} = \mat{V}_{x_d}$;
2. Positive diagonal norm factorization: $\mat{Q}_{x_d} = \mat{W} \mat{D}_{x_d}$ with $w_i > 0$;
3. Boundary accuracy (`\label{eq:sbp_boundary}`):
   $\mat{V}^T (\mat{Q}_{x_d} + \mat{Q}_{x_d}^T) \mat{V} = \mat{B}_{x_d}$. -/
structure IsDiagonalNormSBP {N NP : ℕ} (V V_x : Matrix (Fin N) (Fin NP) ℝ)
    (w : Fin N → ℝ) (B_x : Matrix (Fin NP) (Fin NP) ℝ)
    (D_x : Matrix (Fin N) (Fin N) ℝ) : Prop where
  /-- Derivative accuracy $\mat{D}_{x_d} \mat{V} = \mat{V}_{x_d}$. -/
  deriv_accuracy : D_x * V = V_x
  /-- Positivity of diagonal norm weights $w_i > 0$. -/
  weights_pos : ∀ i : Fin N, 0 < w i
  /-- Boundary accuracy $\mat{V}^T (\mat{W} \mat{D}_{x_d} + (\mat{W} \mat{D}_{x_d})^T) \mat{V}
  = \mat{B}_{x_d}$. -/
  boundary_accuracy :
    Vᵀ * (weightDiag w * D_x + (weightDiag w * D_x)ᵀ) * V = B_x

/-- **Definition 2 (`\label{def:mc}`)**: First-derivative modal-collocation (MC) operator
$\mat{D}_{x_d} = \mat{V}_{x_d} \mat{V}^T \mat{W}$ in an orthonormal basis. -/
def mcOperator {N NP : ℕ} (V V_x : Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  V_x * Vᵀ * W

theorem mcOperator_def {N NP : ℕ} (V V_x : Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    mcOperator V V_x W = V_x * Vᵀ * W := rfl

/-- Predicate asserting that $\mat{D}_{x_d}$ is a modal-collocation operator constructed from
positive-weight degree-$2P$ exact quadrature and an orthonormal basis (`\label{def:mc}`). -/
def IsModalCollocationOp {N NP : ℕ} (V V_x : Matrix (Fin N) (Fin NP) ℝ)
    (w : Fin N → ℝ) (D_x : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i : Fin N, 0 < w i) ∧
    massMatrix V (weightDiag w) = 1 ∧
    D_x = mcOperator V V_x (weightDiag w)

/-- Generalized nonorthogonal first-derivative modal-collocation operator
$\mat{D}_{x_d} = \hat{\mat{V}}_{x_d} \mat{M}^{-1} \hat{\mat{V}}^T \mat{W}$
(`\label{eq:mc_nonortho}`), where $\mat{M} = \hat{\mat{V}}^T \mat{W} \hat{\mat{V}}$. -/
noncomputable def genMcOperator {N NP : ℕ} (Vhat Vhat_x : Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Vhat_x * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W

theorem genMcOperator_def {N NP : ℕ} (Vhat Vhat_x : Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    genMcOperator Vhat Vhat_x W = Vhat_x * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W := rfl

/-- **Definition 3 (`\label{def:compatibility}`)**: Degree-$P$ compatible volume and boundary
quadrature rules:
$\mat{V}^T \mat{W} \mat{V}_{x_d} + \mat{V}_{x_d}^T \mat{W} \mat{V}
= \mat{V}_\Gamma^T \mat{W}_\Gamma \mat{N}_{x_d} \mat{V}_\Gamma$ (`\label{eq:compatibility}`). -/
def AreCompatibleQuadratures {N M NP : ℕ} (V V_x : Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (V_Γ : Matrix (Fin M) (Fin NP) ℝ)
    (W_Γ N_x : Matrix (Fin M) (Fin M) ℝ) : Prop :=
  Vᵀ * W * V_x + V_xᵀ * W * V = V_Γᵀ * W_Γ * N_x * V_Γ

theorem areCompatibleQuadratures_def {N M NP : ℕ} (V V_x : Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (V_Γ : Matrix (Fin M) (Fin NP) ℝ)
    (W_Γ N_x : Matrix (Fin M) (Fin M) ℝ) :
    AreCompatibleQuadratures V V_x W V_Γ W_Γ N_x =
      (Vᵀ * W * V_x + V_xᵀ * W * V = V_Γᵀ * W_Γ * N_x * V_Γ) := rfl

@[simp, grind =]
theorem areCompatibleQuadratures_iff {N M NP : ℕ} (V V_x : Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (V_Γ : Matrix (Fin M) (Fin NP) ℝ)
    (W_Γ N_x : Matrix (Fin M) (Fin M) ℝ) :
    AreCompatibleQuadratures V V_x W V_Γ W_Γ N_x ↔
      Vᵀ * W * V_x + V_xᵀ * W * V = V_Γᵀ * W_Γ * N_x * V_Γ := Iff.rfl

/-- Modal-collocation boundary projection matrix $\mat{R}_\Gamma = \mat{V}_\Gamma \mat{V}^T \mat{W}$
(`\label{thm:mc_boundary}`). -/
def mcBoundaryProj {N M NP : ℕ} (V_Γ : Matrix (Fin M) (Fin NP) ℝ)
    (V : Matrix (Fin N) (Fin NP) ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  V_Γ * Vᵀ * W

theorem mcBoundaryProj_def {N M NP : ℕ} (V_Γ : Matrix (Fin M) (Fin NP) ℝ)
    (V : Matrix (Fin N) (Fin NP) ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    mcBoundaryProj V_Γ V W = V_Γ * Vᵀ * W := rfl

/-- Generalized nonorthogonal boundary projection matrix
$\mat{R}_\Gamma = \hat{\mat{V}}_\Gamma \mat{M}^{-1} \hat{\mat{V}}^T \mat{W}$
(`\label{eq:proj_nonortho}`). -/
noncomputable def genMcBoundaryProj {N M NP : ℕ} (Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ)
    (Vhat : Matrix (Fin N) (Fin NP) ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  Vhat_Γ * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W

theorem genMcBoundaryProj_def {N M NP : ℕ} (Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ)
    (Vhat : Matrix (Fin N) (Fin NP) ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    genMcBoundaryProj Vhat_Γ Vhat W = Vhat_Γ * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W := rfl

end OperatorsAndCompatibility

end Papers.arxiv_2605_27327
