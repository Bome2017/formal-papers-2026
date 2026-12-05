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

public import Papers.arxiv_2605_27327.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Modal-Collocation SBP Properties, Boundary Operators, and Nullspace Decomposition

Proofs of the structural results on first-derivative modal-collocation (MC) operators from
Sections 2.2, 2.3, and 3.4 of Hicken (`arXiv:2605.27327`):

1. **MC operators are diagonal-norm SBP operators** (`\label{thm:mc_are_sbp}`,
   `\label{eq:Q_identity}`, `\label{eq:E_identity}`): `mcStiffness`, `mcBoundaryOp`,
   `mcOperator_isDiagonalNormSBP`, `mcOperator_isDiagonalNormSBP_of_exact`, and the generalized
   nonorthogonal / $2P-1$ version `genMcOperator_isDiagonalNormSBP`.
2. **Projection conversion of exact polynomial differentiation operators** (`\label{prop:convert}`):
   `exists_derivVandermondeMat_eq_mul_of_mem_span`, `project_exact_diff_eq_mcOperator`, and
   `project_exact_diff_eq_genMcOperator`.
3. **Boundary operator identity under quadrature compatibility** (`\label{thm:mc_boundary}`,
   `\label{eq:mc_boundary}`): `mcBoundaryOp_eq_proj_mul` and `genMcBoundaryOp_eq_proj_mul`.
4. **Cholesky reduction of nonorthogonal bases** (`\label{sec:generalizations}`):
   `exists_cholesky_of_posWeights_rank`, `genMcOperator_eq_mcOperator_of_cholesky`, and
   `genMcBoundaryProj_eq_mcBoundaryProj_of_cholesky`.
5. **Nullspace complement and $\mat{W}$-orthonormal decomposition** (`\label{eq:Z_def}`):
   `exists_nullspace_complement_of_isUnit_mass` (for arbitrary invertible mass matrices, including
   indefinite quadrature weights) and `exists_weighted_orthonormal_nullspace_basis` (producing
   $\mat{Z} \in \mathbb{R}^{N \times (N - N_P)}$ with $\mat{V}^T \mat{W} \mat{Z} = \mat{0}$ and
   $\mat{Z}^T \mat{W} \mat{Z} = \mat{I}_{N - N_P}$).

## Main declarations

- `Papers.arxiv_2605_27327`: `mcStiffness`, `mcBoundaryOp`, `mcOperator_isDiagonalNormSBP`,
  `mcOperator_isDiagonalNormSBP_of_exact`, `genMcOperator_isDiagonalNormSBP`,
  `exists_derivVandermondeMat_eq_mul_of_mem_span`, `project_exact_diff_eq_mcOperator`,
  `project_exact_diff_eq_genMcOperator`, `mcBoundaryOp_eq_proj_mul`,
  `genMcBoundaryOp_eq_proj_mul`, `exists_cholesky_of_posWeights_rank`,
  `genMcOperator_eq_mcOperator_of_cholesky`, `genMcBoundaryProj_eq_mcBoundaryProj_of_cholesky`,
  `exists_nullspace_complement_of_isUnit_mass`, `exists_weighted_orthonormal_nullspace_basis`.

## Source correspondence

- `mc-sbp.tex` (`arXiv:2605.27327`):
  - `\label{thm:mc_are_sbp}` (`\label{eq:Q_identity}`, `\label{eq:E_identity}`): `mcStiffness`,
    `mcBoundaryOp`, `mcOperator_isDiagonalNormSBP`, `mcOperator_isDiagonalNormSBP_of_exact`.
  - `\label{prop:convert}`: `exists_derivVandermondeMat_eq_mul_of_mem_span`,
    `project_exact_diff_eq_mcOperator`.
  - `\label{thm:mc_boundary}` (`\label{eq:mc_boundary}`): `mcBoundaryOp_eq_proj_mul`.
  - `\label{sec:generalizations}`: `genMcOperator_isDiagonalNormSBP`,
    `project_exact_diff_eq_genMcOperator`, `genMcBoundaryOp_eq_proj_mul`,
    `exists_cholesky_of_posWeights_rank`, `genMcOperator_eq_mcOperator_of_cholesky`,
    `genMcBoundaryProj_eq_mcBoundaryProj_of_cholesky`.
  - `\label{eq:Z_def}`: `exists_nullspace_complement_of_isUnit_mass`,
    `exists_weighted_orthonormal_nullspace_basis`.
-/

@[expose] public section

namespace Papers.arxiv_2605_27327

open MeasureTheory NumericalAnalysis.DiscontinuousGalerkin
open scoped Matrix

/-! ### 1. MC Operators Are Diagonal-Norm SBP Operators (`\label{thm:mc_are_sbp}`) -/

section MCAsSBP

/-- Stiffness matrix $\mat{Q}_{x_d} = \mat{W} \mat{D}_{x_d}$ associated with a diagonal norm
$\mat{W}$ and differentiation matrix $\mat{D}_{x_d}$ (`\label{eq:Q_identity}`). -/
def mcStiffness {N : ℕ} (W D_x : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  W * D_x

theorem mcStiffness_def {N : ℕ} (W D_x : Matrix (Fin N) (Fin N) ℝ) :
    mcStiffness W D_x = W * D_x := rfl

/-- Symmetric SBP boundary matrix $\mat{E}_{x_d} = \mat{Q}_{x_d} + \mat{Q}_{x_d}^T$
(`\label{eq:E_identity}`). -/
def mcBoundaryOp {N : ℕ} (Q_x : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Q_x + Q_xᵀ

theorem mcBoundaryOp_def {N : ℕ} (Q_x : Matrix (Fin N) (Fin N) ℝ) :
    mcBoundaryOp Q_x = Q_x + Q_xᵀ := rfl

/-- Identity `\label{eq:Q_identity}`: for an MC operator $\mat{D}_{x_d} = \mat{V}_{x_d} \mat{V}^T
\mat{W}$, $\mat{Q}_{x_d} = \mat{W} \mat{V}_{x_d} \mat{V}^T \mat{W}$. -/
theorem mcStiffness_mcOperator {N NP : ℕ} (V V_x : Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    mcStiffness W (mcOperator V V_x W) = W * V_x * Vᵀ * W := by
  simp only [mcStiffness_def, mcOperator_def, Matrix.mul_assoc]

/-- Identity `\label{eq:E_identity}`: when $\mat{W}^T = \mat{W}$, the symmetric boundary matrix
of an MC operator satisfies $\mat{E}_{x_d} = \mat{W} \mat{V}_{x_d} \mat{V}^T \mat{W} +
\mat{W} \mat{V} \mat{V}_{x_d}^T \mat{W}$. -/
theorem mcBoundaryOp_mcOperator {N NP : ℕ} (V V_x : Matrix (Fin N) (Fin NP) ℝ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : Wᵀ = W) :
    mcBoundaryOp (mcStiffness W (mcOperator V V_x W)) =
      W * V_x * Vᵀ * W + W * V * V_xᵀ * W := by
  rw [mcBoundaryOp_def, mcStiffness_mcOperator]
  congr 1
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hW, Matrix.mul_assoc]

/-- **Theorem 1 (`\label{thm:mc_are_sbp}`)**: Every first-derivative modal-collocation operator
$\mat{D}_{x_d} = \mat{V}_{x_d} \mat{V}^T \mat{W}$ with positive weights $w_i > 0$, discrete
orthonormality $\mat{V}^T \mat{W} \mat{V} = \mat{I}_{N_P}$, and discrete boundary integration
by parts $\mat{V}^T \mat{W} \mat{V}_{x_d} + \mat{V}_{x_d}^T \mat{W} \mat{V} = \mat{B}_{x_d}$
is a diagonal-norm summation-by-parts operator. -/
theorem mcOperator_isDiagonalNormSBP {N NP : ℕ} {V V_x : Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {B_x : Matrix (Fin NP) (Fin NP) ℝ}
    (hw : ∀ i : Fin N, 0 < w i)
    (horth : massMatrix V (weightDiag w) = 1)
    (hboundary : Vᵀ * weightDiag w * V_x + V_xᵀ * weightDiag w * V = B_x) :
    IsDiagonalNormSBP V V_x w B_x (mcOperator V V_x (weightDiag w)) where
  deriv_accuracy := by
    calc mcOperator V V_x (weightDiag w) * V
        = V_x * (Vᵀ * weightDiag w * V) := by simp only [mcOperator_def, Matrix.mul_assoc]
      _ = V_x * (1 : Matrix (Fin NP) (Fin NP) ℝ) := by rw [← massMatrix_def, horth]
      _ = V_x := Matrix.mul_one V_x
  weights_pos := hw
  boundary_accuracy := by
    have hW : (weightDiag w)ᵀ = weightDiag w := Matrix.diagonal_transpose w
    have hE := mcBoundaryOp_mcOperator V V_x hW
    rw [mcBoundaryOp_def, mcStiffness_def] at hE
    calc Vᵀ * (weightDiag w * mcOperator V V_x (weightDiag w) +
            (weightDiag w * mcOperator V V_x (weightDiag w))ᵀ) * V
        = Vᵀ * (weightDiag w * V_x * Vᵀ * weightDiag w +
            weightDiag w * V * V_xᵀ * weightDiag w) * V := by rw [hE]
      _ = (Vᵀ * weightDiag w * V_x) * (Vᵀ * weightDiag w * V) +
            (Vᵀ * weightDiag w * V) * (V_xᵀ * weightDiag w * V) := by
          rw [Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc]
      _ = (Vᵀ * weightDiag w * V_x) * 1 + 1 * (V_xᵀ * weightDiag w * V) := by
          rw [← massMatrix_def, horth]
      _ = Vᵀ * weightDiag w * V_x + V_xᵀ * weightDiag w * V := by
          rw [Matrix.mul_one, Matrix.one_mul]
      _ = B_x := hboundary

/-- **Theorem 1 (`\label{thm:mc_are_sbp}`) — quadrature & divergence-theorem form**:
For an $L^2(\Omega, \mu)$-orthonormal polynomial basis $\{\mathcal{V}_j\}_{j=1}^{N_P}$ of total
degree $\le P$ whose derivatives $\{\frac{\partial \mathcal{V}_j}{\partial x_d}\}$ have total
degree $\le P$, a positive-interior degree-$2P$ exact quadrature rule `(x, w)`, and boundary
integrals $B_{x_d, ij} = \int_\Omega (\mathcal{V}_i \frac{\partial \mathcal{V}_j}{\partial x_d}
+ \frac{\partial \mathcal{V}_i}{\partial x_d} \mathcal{V}_j) \, d\mu$, the resulting MC operator
is a degree-$P$, diagonal-norm SBP operator. -/
theorem mcOperator_isDiagonalNormSBP_of_exact {D N NP P : ℕ}
    {μ : Measure (Fin D → ℝ)} {Ω : Set (Fin D → ℝ)}
    {x : Fin N → Fin D → ℝ} {w : Fin N → ℝ}
    {polyV polyVx : Fin NP → MvPolynomial (Fin D) ℝ}
    {B_x : Matrix (Fin NP) (Fin NP) ℝ}
    (hpos : IsPositiveInterior Ω x w)
    (hdegV : ∀ j : Fin NP, (polyV j).totalDegree ≤ P)
    (hdegVx : ∀ j : Fin NP, (polyVx j).totalDegree ≤ P)
    (horth : IsL2OrthonormalOn μ Ω (fun j y ↦ MvPolynomial.eval y (polyV j)))
    (hexact : IsExactOfDegreeOn μ Ω x w (2 * P))
    (hdiv : ∀ i j : Fin NP,
      ∫ y in Ω, (MvPolynomial.eval y (polyV i) * MvPolynomial.eval y (polyVx j) +
        MvPolynomial.eval y (polyVx i) * MvPolynomial.eval y (polyV j)) ∂μ = B_x i j) :
    IsDiagonalNormSBP
      (vandermondeMat (fun j y ↦ MvPolynomial.eval y (polyV j)) x)
      (derivVandermondeMat (fun j y ↦ MvPolynomial.eval y (polyVx j)) x)
      w B_x
      (mcOperator
        (vandermondeMat (fun j y ↦ MvPolynomial.eval y (polyV j)) x)
        (derivVandermondeMat (fun j y ↦ MvPolynomial.eval y (polyVx j)) x)
        (weightDiag w)) := by
  refine mcOperator_isDiagonalNormSBP hpos.2
    (massMatrix_eq_one_of_orthonormal_exact hdegV horth hexact) ?_
  ext i j
  rw [Matrix.add_apply, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  have hsum :
      ∑ k : Fin N, (vandermondeMat (fun l y ↦ MvPolynomial.eval y (polyV l)) x)ᵀ i k *
        (weightDiag w * derivVandermondeMat (fun l y ↦ MvPolynomial.eval y (polyVx l)) x) k j +
      ∑ k : Fin N, (derivVandermondeMat (fun l y ↦ MvPolynomial.eval y (polyVx l)) x)ᵀ i k *
        (weightDiag w * vandermondeMat (fun l y ↦ MvPolynomial.eval y (polyV l)) x) k j =
      ∑ k : Fin N, w k * MvPolynomial.eval (x k) (polyV i * polyVx j + polyVx i * polyV j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.transpose_apply, vandermondeMat_apply, derivVandermondeMat_apply,
      weightDiag_def, Matrix.diagonal_mul, map_add, map_mul]
    ring
  rw [hsum]
  have hdeg_sum : (polyV i * polyVx j + polyVx i * polyV j).totalDegree ≤ 2 * P := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · calc (polyV i * polyVx j).totalDegree
          ≤ (polyV i).totalDegree + (polyVx j).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ P + P := Nat.add_le_add (hdegV i) (hdegVx j)
        _ = 2 * P := (two_mul P).symm
    · calc (polyVx i * polyV j).totalDegree
          ≤ (polyVx i).totalDegree + (polyV j).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ P + P := Nat.add_le_add (hdegVx i) (hdegV j)
        _ = 2 * P := (two_mul P).symm
  rw [hexact _ hdeg_sum]
  simpa only [map_add, map_mul] using hdiv i j

/-- **Section 3.4 generalization of Theorem 1**: For a nonorthogonal basis $\hat{\mat{V}}$ with
invertible discrete mass matrix $\mat{M} = \hat{\mat{V}}^T \mat{W} \hat{\mat{V}}$ (such as on a
degree $2P-1$ exact volume quadrature), $\mat{D}_{x_d} = \hat{\mat{V}}_{x_d} \mat{M}^{-1}
\hat{\mat{V}}^T \mat{W}$ is also a diagonal-norm SBP operator. -/
theorem genMcOperator_isDiagonalNormSBP {N NP : ℕ} {Vhat Vhat_x : Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {B_x : Matrix (Fin NP) (Fin NP) ℝ}
    (hw : ∀ i : Fin N, 0 < w i)
    (hM : IsUnit (massMatrix Vhat (weightDiag w)).det)
    (hboundary : Vhatᵀ * weightDiag w * Vhat_x + Vhat_xᵀ * weightDiag w * Vhat = B_x) :
    IsDiagonalNormSBP Vhat Vhat_x w B_x (genMcOperator Vhat Vhat_x (weightDiag w)) := by
  set W := weightDiag w
  set M := massMatrix Vhat W
  have hW : Wᵀ = W := Matrix.diagonal_transpose w
  have hMT : Mᵀ = M := by
    simp only [M, massMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose, hW,
      Matrix.mul_assoc]
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hMT]
  refine ⟨?_, hw, ?_⟩
  · calc genMcOperator Vhat Vhat_x W * Vhat
        = Vhat_x * M⁻¹ * (Vhatᵀ * W * Vhat) := by
          simp only [genMcOperator_def, M, Matrix.mul_assoc]
      _ = Vhat_x * (M⁻¹ * M) := by simp only [M, massMatrix_def, Matrix.mul_assoc]
      _ = Vhat_x * (1 : Matrix (Fin NP) (Fin NP) ℝ) := by rw [Matrix.nonsing_inv_mul M hM]
      _ = Vhat_x := Matrix.mul_one Vhat_x
  · have hQ : W * genMcOperator Vhat Vhat_x W = W * Vhat_x * M⁻¹ * Vhatᵀ * W := by
      simp only [genMcOperator_def, M, Matrix.mul_assoc]
    have hQT : (W * Vhat_x * M⁻¹ * Vhatᵀ * W)ᵀ = W * Vhat * M⁻¹ * Vhat_xᵀ * W := by
      simp only [Matrix.transpose_mul, hW, hMinvT]
      simp only [Matrix.transpose_transpose, Matrix.mul_assoc]
    calc Vhatᵀ * (W * genMcOperator Vhat Vhat_x W + (W * genMcOperator Vhat Vhat_x W)ᵀ) * Vhat
        = Vhatᵀ * (W * Vhat_x * M⁻¹ * Vhatᵀ * W + (W * Vhat_x * M⁻¹ * Vhatᵀ * W)ᵀ) * Vhat := by
          rw [hQ]
      _ = Vhatᵀ * (W * Vhat_x * M⁻¹ * Vhatᵀ * W + W * Vhat * M⁻¹ * Vhat_xᵀ * W) * Vhat := by
          rw [hQT]
      _ = (Vhatᵀ * W * Vhat_x) * (M⁻¹ * (Vhatᵀ * W * Vhat)) +
            ((Vhatᵀ * W * Vhat) * M⁻¹) * (Vhat_xᵀ * W * Vhat) := by
          rw [Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc]
      _ = (Vhatᵀ * W * Vhat_x) * (M⁻¹ * M) + (M * M⁻¹) * (Vhat_xᵀ * W * Vhat) := by
          simp only [M, massMatrix_def]
      _ = (Vhatᵀ * W * Vhat_x) * 1 + 1 * (Vhat_xᵀ * W * Vhat) := by
          rw [Matrix.nonsing_inv_mul M hM, Matrix.mul_nonsing_inv M hM]
      _ = Vhatᵀ * W * Vhat_x + Vhat_xᵀ * W * Vhat := by
          rw [Matrix.mul_one, Matrix.one_mul]
      _ = B_x := hboundary

end MCAsSBP

/-! ### 2. Converting Exact Polynomial Differentiation Operators (`\label{prop:convert}`) -/

section ConvertToMC

/-- If every derivative function $\mathcal{V}_{x_d, j}$ lies in the linear span of
$\{\mathcal{V}_1, \dots, \mathcal{V}_{N_P}\}$, there exists a coefficient matrix
$\mat{C} \in \mathbb{R}^{N_P \times N_P}$ such that $\mat{V}_{x_d} = \mat{V} \mat{C}$. -/
theorem exists_derivVandermondeMat_eq_mul_of_mem_span {D N NP : ℕ}
    {V dV : Fin NP → (Fin D → ℝ) → ℝ} (x : Fin N → Fin D → ℝ)
    (hspan : ∀ j : Fin NP, ∃ c : Fin NP → ℝ, ∀ y : Fin D → ℝ, dV j y = ∑ l : Fin NP, c l * V l y) :
    ∃ C : Matrix (Fin NP) (Fin NP) ℝ,
      derivVandermondeMat dV x = vandermondeMat V x * C := by
  classical
  choose c hc using hspan
  refine ⟨Matrix.of fun l j ↦ c j l, ?_⟩
  ext i j
  simp only [derivVandermondeMat_apply, vandermondeMat_apply, Matrix.mul_apply, Matrix.of_apply,
    hc j (x i)]
  refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- **Proposition 2 (`\label{prop:convert}`)**: Let $\mat{D}_{x_d} \in \mathbb{R}^{N \times N}$
satisfy $\mat{D}_{x_d} \mat{V} = \mat{V}_{x_d}$ where $\mat{V}^T \mat{W} \mat{V} = \mat{I}_{N_P}$
and $\mat{V}_{x_d} = \mat{V} \mat{C}$ (since $\partial \mathcal{V}_j / \partial x_d \in
\mathbb{P}^{P-1}(\Omega) \subseteq \mathbb{P}^P(\Omega)$). Then projecting on both sides yields
the modal-collocation operator:
$\mat{V} \mat{V}^T \mat{W} \mat{D}_{x_d} \mat{V} \mat{V}^T \mat{W} =
\mat{V}_{x_d} \mat{V}^T \mat{W}$. -/
theorem project_exact_diff_eq_mcOperator {N NP : ℕ} {V V_x : Matrix (Fin N) (Fin NP) ℝ}
    {W D_x : Matrix (Fin N) (Fin N) ℝ}
    (horth : massMatrix V W = 1)
    (hacc : D_x * V = V_x)
    (hsub : ∃ C : Matrix (Fin NP) (Fin NP) ℝ, V_x = V * C) :
    (V * Vᵀ * W) * D_x * (V * Vᵀ * W) = mcOperator V V_x W := by
  rcases hsub with ⟨C, rfl⟩
  have hproj : V * Vᵀ * W * (V * C) = V * C := by
    calc V * Vᵀ * W * (V * C)
        = (V * (Vᵀ * W * V)) * C := by simp only [Matrix.mul_assoc]
      _ = (V * (1 : Matrix (Fin NP) (Fin NP) ℝ)) * C := by rw [← massMatrix_def, horth]
      _ = V * C := by rw [Matrix.mul_one V]
  calc (V * Vᵀ * W) * D_x * (V * Vᵀ * W)
      = (V * Vᵀ * W) * (D_x * V) * Vᵀ * W := by simp only [Matrix.mul_assoc]
    _ = (V * Vᵀ * W * (V * C)) * Vᵀ * W := by rw [hacc]
    _ = (V * C) * Vᵀ * W := by rw [hproj]
    _ = mcOperator V (V * C) W := rfl

/-- **Section 3.4 generalization of Proposition 2**: For a nonorthogonal basis $\hat{\mat{V}}$
with invertible mass matrix $\mat{M} = \hat{\mat{V}}^T \mat{W} \hat{\mat{V}}$,
$\hat{\mat{V}} \mat{M}^{-1} \hat{\mat{V}}^T \mat{W} \mat{D}_{x_d} \hat{\mat{V}} \mat{M}^{-1}
\hat{\mat{V}}^T \mat{W} = \hat{\mat{V}}_{x_d} \mat{M}^{-1} \hat{\mat{V}}^T \mat{W}$. -/
theorem project_exact_diff_eq_genMcOperator {N NP : ℕ} {Vhat Vhat_x : Matrix (Fin N) (Fin NP) ℝ}
    {W D_x : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsUnit (massMatrix Vhat W).det)
    (hacc : D_x * Vhat = Vhat_x)
    (hsub : ∃ C : Matrix (Fin NP) (Fin NP) ℝ, Vhat_x = Vhat * C) :
    (Vhat * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W) * D_x *
        (Vhat * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W) =
      genMcOperator Vhat Vhat_x W := by
  rcases hsub with ⟨C, rfl⟩
  set M := massMatrix Vhat W
  have hproj : Vhat * M⁻¹ * Vhatᵀ * W * (Vhat * C) = Vhat * C := by
    calc Vhat * M⁻¹ * Vhatᵀ * W * (Vhat * C)
        = (Vhat * (M⁻¹ * (Vhatᵀ * W * Vhat))) * C := by simp only [Matrix.mul_assoc]
      _ = (Vhat * (M⁻¹ * M)) * C := by simp only [M, massMatrix_def]
      _ = (Vhat * (1 : Matrix (Fin NP) (Fin NP) ℝ)) * C := by rw [Matrix.nonsing_inv_mul M hM]
      _ = Vhat * C := by rw [Matrix.mul_one Vhat]
  calc (Vhat * M⁻¹ * Vhatᵀ * W) * D_x * (Vhat * M⁻¹ * Vhatᵀ * W)
      = (Vhat * M⁻¹ * Vhatᵀ * W) * (D_x * Vhat) * M⁻¹ * Vhatᵀ * W := by
        simp only [Matrix.mul_assoc]
    _ = (Vhat * M⁻¹ * Vhatᵀ * W * (Vhat * C)) * M⁻¹ * Vhatᵀ * W := by rw [hacc]
    _ = (Vhat * C) * M⁻¹ * Vhatᵀ * W := by rw [hproj]
    _ = genMcOperator Vhat (Vhat * C) W := rfl

end ConvertToMC

/-! ### 3. Boundary Operator Representation (`\label{thm:mc_boundary}`) -/

section BoundaryOperator

/-- **Lemma 1 (`\label{thm:mc_boundary}`, Chan [Lemma 1])**: If $\mat{V}^T \mat{W} \mat{V} =
\mat{I}_{N_P}$, $\mat{W}^T = \mat{W}$, $\mat{V}_{x_d} = \mat{V} \mat{C}$ (polynomial derivative
closure in $\mathbb{P}^P(\Omega)$), and the volume and boundary quadratures are degree-$P$
compatible (`AreCompatibleQuadratures`), then
$\mat{E}_{x_d} = \mat{R}_\Gamma^T \mat{W}_\Gamma \mat{N}_{x_d} \mat{R}_\Gamma$
(`\label{eq:mc_boundary}`), where $\mat{R}_\Gamma = \mat{V}_\Gamma \mat{V}^T \mat{W}$. -/
theorem mcBoundaryOp_eq_proj_mul {N M NP : ℕ} {V V_x : Matrix (Fin N) (Fin NP) ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ} {V_Γ : Matrix (Fin M) (Fin NP) ℝ}
    {W_Γ N_x : Matrix (Fin M) (Fin M) ℝ}
    (hW : Wᵀ = W)
    (horth : massMatrix V W = 1)
    (hsub : ∃ C : Matrix (Fin NP) (Fin NP) ℝ, V_x = V * C)
    (hcompat : AreCompatibleQuadratures V V_x W V_Γ W_Γ N_x) :
    mcBoundaryOp (mcStiffness W (mcOperator V V_x W)) =
      (mcBoundaryProj V_Γ V W)ᵀ * W_Γ * N_x * mcBoundaryProj V_Γ V W := by
  rcases hsub with ⟨C, rfl⟩
  rw [mcBoundaryOp_mcOperator V (V * C) hW]
  have hproj : V * Vᵀ * W * (V * C) = V * C := by
    calc V * Vᵀ * W * (V * C)
        = (V * (Vᵀ * W * V)) * C := by simp only [Matrix.mul_assoc]
      _ = (V * (1 : Matrix (Fin NP) (Fin NP) ℝ)) * C := by rw [← massMatrix_def, horth]
      _ = V * C := by rw [Matrix.mul_one V]
  have h1 : W * (V * C) * Vᵀ * W = W * V * (Vᵀ * W * (V * C)) * Vᵀ * W := by
    calc W * (V * C) * Vᵀ * W
        = W * (V * Vᵀ * W * (V * C)) * Vᵀ * W := by rw [hproj]
      _ = W * V * (Vᵀ * W * (V * C)) * Vᵀ * W := by simp only [Matrix.mul_assoc]
  have h2 : W * V * (V * C)ᵀ * W = W * V * ((V * C)ᵀ * W * V) * Vᵀ * W := by
    have ht := congrArg Matrix.transpose h1
    simp only [Matrix.transpose_mul, hW] at ht
    simp only [Matrix.transpose_transpose, Matrix.mul_assoc] at ht
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    exact ht
  calc W * (V * C) * Vᵀ * W + W * V * (V * C)ᵀ * W
      = W * V * (Vᵀ * W * (V * C)) * Vᵀ * W + W * V * ((V * C)ᵀ * W * V) * Vᵀ * W := by
        rw [h1, h2]
    _ = W * V * (Vᵀ * W * (V * C) + (V * C)ᵀ * W * V) * Vᵀ * W := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    _ = W * V * (V_Γᵀ * W_Γ * N_x * V_Γ) * Vᵀ * W := by rw [hcompat]
    _ = (mcBoundaryProj V_Γ V W)ᵀ * W_Γ * N_x * mcBoundaryProj V_Γ V W := by
        simp only [mcBoundaryProj_def, Matrix.transpose_mul, hW]
        simp only [Matrix.transpose_transpose, Matrix.mul_assoc]

/-- **Section 3.4 generalization of Lemma 1**: For a nonorthogonal basis $\hat{\mat{V}}$ with
invertible mass matrix $\mat{M} = \hat{\mat{V}}^T \mat{W} \hat{\mat{V}}$, polynomial derivative
closure $\hat{\mat{V}}_{x_d} = \hat{\mat{V}} \mat{C}$, and degree-$P$ compatible volume and
boundary quadratures,
$\mat{E}_{x_d} = \mat{R}_\Gamma^T \mat{W}_\Gamma \mat{N}_{x_d} \mat{R}_\Gamma$ with
$\mat{R}_\Gamma = \hat{\mat{V}}_\Gamma \mat{M}^{-1} \hat{\mat{V}}^T \mat{W}$. -/
theorem genMcBoundaryOp_eq_proj_mul {N M NP : ℕ} {Vhat Vhat_x : Matrix (Fin N) (Fin NP) ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ} {Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ}
    {W_Γ N_x : Matrix (Fin M) (Fin M) ℝ}
    (hW : Wᵀ = W)
    (hM : IsUnit (massMatrix Vhat W).det)
    (hsub : ∃ C : Matrix (Fin NP) (Fin NP) ℝ, Vhat_x = Vhat * C)
    (hcompat : AreCompatibleQuadratures Vhat Vhat_x W Vhat_Γ W_Γ N_x) :
    mcBoundaryOp (mcStiffness W (genMcOperator Vhat Vhat_x W)) =
      (genMcBoundaryProj Vhat_Γ Vhat W)ᵀ * W_Γ * N_x * genMcBoundaryProj Vhat_Γ Vhat W := by
  rcases hsub with ⟨C, rfl⟩
  set MatM := massMatrix Vhat W
  have hMT : MatMᵀ = MatM := by
    simp only [MatM, massMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose, hW,
      Matrix.mul_assoc]
  have hMinvT : (MatM⁻¹)ᵀ = MatM⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hMT]
  have hproj : Vhat * MatM⁻¹ * Vhatᵀ * W * (Vhat * C) = Vhat * C := by
    calc Vhat * MatM⁻¹ * Vhatᵀ * W * (Vhat * C)
        = (Vhat * (MatM⁻¹ * MatM)) * C := by simp only [MatM, massMatrix_def, Matrix.mul_assoc]
      _ = (Vhat * (1 : Matrix (Fin NP) (Fin NP) ℝ)) * C := by rw [Matrix.nonsing_inv_mul MatM hM]
      _ = Vhat * C := by rw [Matrix.mul_one Vhat]
  have hQ : mcStiffness W (genMcOperator Vhat (Vhat * C) W) =
      W * (Vhat * C) * MatM⁻¹ * Vhatᵀ * W := by
    simp only [mcStiffness_def, genMcOperator_def, MatM, Matrix.mul_assoc]
  have hQT : (W * (Vhat * C) * MatM⁻¹ * Vhatᵀ * W)ᵀ =
      W * Vhat * MatM⁻¹ * (Vhat * C)ᵀ * W := by
    simp only [Matrix.transpose_mul, hW, hMinvT]
    simp only [Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [mcBoundaryOp_def, hQ, hQT]
  have h1 : W * (Vhat * C) * MatM⁻¹ * Vhatᵀ * W =
      W * Vhat * MatM⁻¹ * (Vhatᵀ * W * (Vhat * C)) * MatM⁻¹ * Vhatᵀ * W := by
    calc W * (Vhat * C) * MatM⁻¹ * Vhatᵀ * W
        = W * (Vhat * MatM⁻¹ * Vhatᵀ * W * (Vhat * C)) * MatM⁻¹ * Vhatᵀ * W := by rw [hproj]
      _ = W * Vhat * MatM⁻¹ * (Vhatᵀ * W * (Vhat * C)) * MatM⁻¹ * Vhatᵀ * W := by
          simp only [Matrix.mul_assoc]
  have h2 : W * Vhat * MatM⁻¹ * (Vhat * C)ᵀ * W =
      W * Vhat * MatM⁻¹ * ((Vhat * C)ᵀ * W * Vhat) * MatM⁻¹ * Vhatᵀ * W := by
    have ht := congrArg Matrix.transpose h1
    simp only [Matrix.transpose_mul, hW, hMinvT] at ht
    simp only [Matrix.transpose_transpose, Matrix.mul_assoc] at ht
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    exact ht
  calc W * (Vhat * C) * MatM⁻¹ * Vhatᵀ * W + W * Vhat * MatM⁻¹ * (Vhat * C)ᵀ * W
      = W * Vhat * MatM⁻¹ * (Vhatᵀ * W * (Vhat * C)) * MatM⁻¹ * Vhatᵀ * W +
          W * Vhat * MatM⁻¹ * ((Vhat * C)ᵀ * W * Vhat) * MatM⁻¹ * Vhatᵀ * W := by rw [h1, h2]
    _ = W * Vhat * MatM⁻¹ * (Vhatᵀ * W * (Vhat * C) + (Vhat * C)ᵀ * W * Vhat) *
          MatM⁻¹ * Vhatᵀ * W := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]
    _ = W * Vhat * MatM⁻¹ * (Vhat_Γᵀ * W_Γ * N_x * Vhat_Γ) * MatM⁻¹ * Vhatᵀ * W := by
        rw [hcompat]
    _ = (genMcBoundaryProj Vhat_Γ Vhat W)ᵀ * W_Γ * N_x * genMcBoundaryProj Vhat_Γ Vhat W := by
        simp only [genMcBoundaryProj_def, MatM, Matrix.transpose_mul, hW, hMinvT]
        simp only [Matrix.transpose_transpose, Matrix.mul_assoc]

end BoundaryOperator

/-! ### 4. Cholesky Reduction of Nonorthogonal Bases (`\label{sec:generalizations}`) -/

section CholeskyReduction

/-- **Existence of lower-triangular Cholesky factor $\mat{M} = \mat{L} \mat{L}^T$**:
When $N_P \le N$, weights $w_i > 0$ are strictly positive, and $\hat{\mat{V}}$ has full column
rank $N_P$, the discrete mass matrix $\mat{M} = \hat{\mat{V}}^T \mat{W} \hat{\mat{V}}$ factors
as $\mat{M} = \mat{L} \mat{L}^T$ with $\mat{L}$ lower triangular (`Lᵀ.IsUpperTriangular`) and
invertible (`IsUnit L.det`). -/
theorem exists_cholesky_of_posWeights_rank {N NP : ℕ} (hN : NP ≤ N)
    {w : Fin N → ℝ} (hw : ∀ i : Fin N, 0 < w i)
    {Vhat : Matrix (Fin N) (Fin NP) ℝ} (hrank : Vhat.rank = NP) :
    ∃ L : Matrix (Fin NP) (Fin NP) ℝ,
      Lᵀ.IsUpperTriangular ∧ IsUnit L.det ∧ massMatrix Vhat (weightDiag w) = L * Lᵀ := by
  have hrank_weighted : (sqrtWeightDiag w * Vhat).rank = NP := by
    have hle1 := Matrix.rank_mul_le_right (sqrtWeightDiag w) Vhat
    have hV_eq : Vhat = invSqrtWeightDiag w * (sqrtWeightDiag w * Vhat) := by
      rw [← Matrix.mul_assoc, invSqrtWeightDiag_mul_sqrtWeightDiag hw, Matrix.one_mul]
    have hle2 : Vhat.rank ≤ (sqrtWeightDiag w * Vhat).rank := by
      conv_lhs => rw [hV_eq]
      exact Matrix.rank_mul_le_right _ _
    omega
  obtain ⟨Qmat, Rmat, hQ, hR_tri, _, hQR, hfull⟩ :=
    Matrix.exists_thin_qr_factorization hN (sqrtWeightDiag w * Vhat)
  have hpos := hfull hrank_weighted
  have hR_det : IsUnit Rmat.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hR_tri]
    exact (Finset.prod_pos fun j _ ↦ hpos j).ne'
  have hQtQ : Qmatᵀ * Qmat = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQ
  have hsqrt_sq : (sqrtWeightDiag w)ᵀ * sqrtWeightDiag w = weightDiag w := by
    rw [sqrtWeightDiag_def, weightDiag_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1 with i
    exact Real.mul_self_sqrt (hw i).le
  refine ⟨Rmatᵀ, by simpa using hR_tri, by simpa using hR_det, ?_⟩
  calc massMatrix Vhat (weightDiag w)
      = Vhatᵀ * ((sqrtWeightDiag w)ᵀ * sqrtWeightDiag w) * Vhat := by
        rw [massMatrix_def, hsqrt_sq]
    _ = (sqrtWeightDiag w * Vhat)ᵀ * (sqrtWeightDiag w * Vhat) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Qmat * Rmat)ᵀ * (Qmat * Rmat) := by rw [hQR]
    _ = Rmatᵀ * (Qmatᵀ * Qmat) * Rmat := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Rmatᵀ * (Rmatᵀ)ᵀ := by rw [hQtQ, Matrix.mul_one, Matrix.transpose_transpose]

/-- **Section 3.4 Cholesky equivalence**: If $\mat{M} = \hat{\mat{V}}^T \mat{W} \hat{\mat{V}} =
\mat{L} \mat{L}^T$ with $\mat{L}$ invertible, then defining the transformed bases
$\mat{V} = \hat{\mat{V}} \mat{L}^{-T}$ and $\mat{V}_{x_d} = \hat{\mat{V}}_{x_d} \mat{L}^{-T}$
yields $\mat{V}^T \mat{W} \mat{V} = \mat{I}_{N_P}$ and
$\hat{\mat{V}}_{x_d} \mat{M}^{-1} \hat{\mat{V}}^T \mat{W} = \mat{V}_{x_d} \mat{V}^T \mat{W}$. -/
theorem genMcOperator_eq_mcOperator_of_cholesky {N NP : ℕ}
    {Vhat Vhat_x : Matrix (Fin N) (Fin NP) ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    {L : Matrix (Fin NP) (Fin NP) ℝ} (hL : IsUnit L.det)
    (hchol : massMatrix Vhat W = L * Lᵀ) :
    massMatrix (Vhat * (Lᵀ)⁻¹) W = 1 ∧
      genMcOperator Vhat Vhat_x W =
        mcOperator (Vhat * (Lᵀ)⁻¹) (Vhat_x * (Lᵀ)⁻¹) W := by
  have hLT : IsUnit Lᵀ.det := by simpa using hL
  have hLT_inv_T : ((Lᵀ)⁻¹)ᵀ = L⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  have hMinv : (massMatrix Vhat W)⁻¹ = (Lᵀ)⁻¹ * L⁻¹ := by
    rw [hchol, Matrix.mul_inv_rev]
  refine ⟨?_, ?_⟩
  · calc massMatrix (Vhat * (Lᵀ)⁻¹) W
        = ((Lᵀ)⁻¹)ᵀ * (Vhatᵀ * W * Vhat) * (Lᵀ)⁻¹ := by
          simp only [massMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = L⁻¹ * (L * Lᵀ) * (Lᵀ)⁻¹ := by rw [hLT_inv_T, ← massMatrix_def, hchol]
      _ = (L⁻¹ * L) * (Lᵀ * (Lᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [Matrix.nonsing_inv_mul L hL, Matrix.mul_nonsing_inv Lᵀ hLT]
      _ = 1 := Matrix.mul_one 1
  · calc genMcOperator Vhat Vhat_x W
        = Vhat_x * ((Lᵀ)⁻¹ * L⁻¹) * Vhatᵀ * W := by rw [genMcOperator_def, hMinv]
      _ = (Vhat_x * (Lᵀ)⁻¹) * (Vhat * (Lᵀ)⁻¹)ᵀ * W := by
          simp only [Matrix.transpose_mul, hLT_inv_T, Matrix.mul_assoc]
      _ = mcOperator (Vhat * (Lᵀ)⁻¹) (Vhat_x * (Lᵀ)⁻¹) W := rfl

/-- Boundary projection invariance under Cholesky orthonormalization
`\label{eq:proj_nonortho}`: $\hat{\mat{V}}_\Gamma \mat{M}^{-1} \hat{\mat{V}}^T \mat{W} =
(\hat{\mat{V}}_\Gamma \mat{L}^{-T}) (\hat{\mat{V}} \mat{L}^{-T})^T \mat{W}$. -/
theorem genMcBoundaryProj_eq_mcBoundaryProj_of_cholesky {N M NP : ℕ}
    {Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ} {Vhat : Matrix (Fin N) (Fin NP) ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ} {L : Matrix (Fin NP) (Fin NP) ℝ}
    (hchol : massMatrix Vhat W = L * Lᵀ) :
    genMcBoundaryProj Vhat_Γ Vhat W =
      mcBoundaryProj (Vhat_Γ * (Lᵀ)⁻¹) (Vhat * (Lᵀ)⁻¹) W := by
  have hLT_inv_T : ((Lᵀ)⁻¹)ᵀ = L⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  have hMinv : (massMatrix Vhat W)⁻¹ = (Lᵀ)⁻¹ * L⁻¹ := by
    rw [hchol, Matrix.mul_inv_rev]
  calc genMcBoundaryProj Vhat_Γ Vhat W
      = Vhat_Γ * ((Lᵀ)⁻¹ * L⁻¹) * Vhatᵀ * W := by rw [genMcBoundaryProj_def, hMinv]
    _ = (Vhat_Γ * (Lᵀ)⁻¹) * (Vhat * (Lᵀ)⁻¹)ᵀ * W := by
        simp only [Matrix.transpose_mul, hLT_inv_T, Matrix.mul_assoc]
    _ = mcBoundaryProj (Vhat_Γ * (Lᵀ)⁻¹) (Vhat * (Lᵀ)⁻¹) W := rfl

end CholeskyReduction

/-! ### 5. Nullspace Complement and $\mat{W}$-Orthonormal Basis (`\label{eq:Z_def}`) -/

section NullspaceDecomposition

/-- **General rank-nullity complement for invertible mass matrix**:
Whenever $\mat{M} = \hat{\mat{V}}^T \mat{W} \hat{\mat{V}}$ is invertible (including nonorthogonal
bases and indefinite/negative-weight quadrature rules), $N_P \le N$ and there exist a nullspace
basis matrix $\mat{Z} \in \mathbb{R}^{N \times (N - N_P)}$ and left-projection matrix
$\mat{L}_Z \in \mathbb{R}^{(N - N_P) \times N}$ satisfying:
1. $\hat{\mat{V}}^T \mat{W} \mat{Z} = \mat{0}_{N_P \times (N - N_P)}$;
2. $\mat{L}_Z \hat{\mat{V}} = \mat{0}_{(N - N_P) \times N_P}$ and
   $\mat{L}_Z \mat{Z} = \mat{I}_{N - N_P}$;
3. $\hat{\mat{V}} \mat{M}^{-1} \hat{\mat{V}}^T \mat{W} + \mat{Z} \mat{L}_Z = \mat{I}_N$, so
   every $\bm{u} \in \mathbb{R}^N$ decomposes uniquely as
   $\bm{u} = \hat{\mat{V}} (\mat{M}^{-1} \hat{\mat{V}}^T \mat{W} \bm{u}) +
   \mat{Z} (\mat{L}_Z \bm{u})$. -/
theorem exists_nullspace_complement_of_isUnit_mass {N NP : ℕ}
    {Vhat : Matrix (Fin N) (Fin NP) ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsUnit (massMatrix Vhat W).det) :
    NP ≤ N ∧
      ∃ (Z : Matrix (Fin N) (Fin (N - NP)) ℝ) (L_Z : Matrix (Fin (N - NP)) (Fin N) ℝ),
        Vhatᵀ * W * Z = 0 ∧
        L_Z * Vhat = 0 ∧
        L_Z * Z = 1 ∧
        Vhat * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W + Z * L_Z = 1 := by
  classical
  set M := massMatrix Vhat W
  let T : (Fin N → ℝ) →ₗ[ℝ] (Fin NP → ℝ) := Matrix.mulVecLin (Vhatᵀ * W)
  have hT_surj : Function.Surjective T := by
    intro y
    refine ⟨Vhat *ᵥ (M⁻¹ *ᵥ y), ?_⟩
    simp only [T, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    have hprod : (Vhatᵀ * W) * Vhat * M⁻¹ = 1 := by
      rw [← massMatrix_def, Matrix.mul_nonsing_inv M hM]
    rw [← Matrix.mul_assoc, hprod, Matrix.one_mulVec]
  have hrange : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hT_surj
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  rw [hrange, finrank_top, Module.finrank_pi, Module.finrank_pi] at hrk
  simp only [Fintype.card_fin] at hrk
  have hNP_le : NP ≤ N := by omega
  have hker_dim : Module.finrank ℝ (LinearMap.ker T) = N - NP := by omega
  refine ⟨hNP_le, ?_⟩
  let b : Module.Basis (Fin (N - NP)) ℝ (LinearMap.ker T) :=
    Module.finBasisOfFinrankEq ℝ (LinearMap.ker T) hker_dim
  let Z : Matrix (Fin N) (Fin (N - NP)) ℝ := Matrix.of fun i j ↦ (b j : Fin N → ℝ) i
  have hVZ : Vhatᵀ * W * Z = 0 := by
    ext k j
    have hmem : (Vhatᵀ * W) *ᵥ (b j : Fin N → ℝ) = 0 := (b j).2
    simpa [Z, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hmem k
  let P_cols : Matrix (Fin N) (Fin NP ⊕ Fin (N - NP)) ℝ :=
    Matrix.of fun i s ↦ Sum.elim (Vhat i) (Z i) s
  have hP_inj : Function.Injective (Matrix.mulVecLin P_cols) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    have hsplit : Vhat *ᵥ (c ∘ Sum.inl) + Z *ᵥ (c ∘ Sum.inr) = 0 := by
      ext i
      have hi := congrFun hc i
      simpa [P_cols, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hi
    have hc_inl : c ∘ Sum.inl = 0 := by
      have hmul := congrArg ((Vhatᵀ * W) *ᵥ ·) hsplit
      rw [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hVZ, Matrix.zero_mulVec, add_zero, ← massMatrix_def] at hmul
      have hmul' := congrArg (M⁻¹ *ᵥ ·) hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul'
      exact hmul'
    have hc_inr : c ∘ Sum.inr = 0 := by
      rw [hc_inl, Matrix.mulVec_zero, zero_add] at hsplit
      have hlin : (∑ j : Fin (N - NP), c (Sum.inr j) • (b j : Fin N → ℝ)) = 0 := by
        ext i
        simpa [Z, Matrix.mulVec, dotProduct, mul_comm] using congrFun hsplit i
      have hlin_sub : (∑ j : Fin (N - NP), c (Sum.inr j) • b j) = 0 :=
        Subtype.ext (by simpa using hlin)
      have hind := Fintype.linearIndependent_iff.mp b.linearIndependent (c ∘ Sum.inr) hlin_sub
      ext j
      exact hind j
    ext s
    rcases s with k | j
    · exact congrFun hc_inl k
    · exact congrFun hc_inr j
  have hfinrank_eq : Module.finrank ℝ (Fin NP ⊕ Fin (N - NP) → ℝ) =
      Module.finrank ℝ (Fin N → ℝ) := by
    simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin]
    omega
  have hP_bij : Function.Bijective (Matrix.mulVecLin P_cols) :=
    ⟨hP_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank_eq).mp hP_inj⟩
  let eLin := LinearEquiv.ofBijective (Matrix.mulVecLin P_cols) hP_bij
  let P_inv : Matrix (Fin NP ⊕ Fin (N - NP)) (Fin N) ℝ :=
    LinearMap.toMatrix' eLin.symm.toLinearMap
  have hP_left : P_inv * P_cols = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    refine LinearMap.ext fun f ↦ ?_
    have h1 : P_inv.toLin' (P_cols.toLin' f) = eLin.symm (eLin f) := by
      dsimp only [P_inv, eLin, LinearEquiv.ofBijective_apply]
      rw [Matrix.toLin'_toMatrix']
      rfl
    exact h1.trans (eLin.symm_apply_apply f)
  have hP_right : P_cols * P_inv = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    refine LinearMap.ext fun v ↦ ?_
    have h1 : P_cols.toLin' (P_inv.toLin' v) = eLin (eLin.symm v) := by
      dsimp only [P_inv, eLin, LinearEquiv.ofBijective_apply]
      rw [Matrix.toLin'_toMatrix']
      rfl
    exact h1.trans (eLin.apply_symm_apply v)
  let L_V : Matrix (Fin NP) (Fin N) ℝ := P_inv.submatrix Sum.inl id
  let L_Z : Matrix (Fin (N - NP)) (Fin N) ℝ := P_inv.submatrix Sum.inr id
  have hLV_V : L_V * Vhat = 1 := by
    ext k l
    have h := congrFun (congrFun hP_left (Sum.inl k)) (Sum.inl l)
    simpa [L_V, P_cols, Matrix.mul_apply, Matrix.one_apply] using h
  have hLV_Z : L_V * Z = 0 := by
    ext k j
    have h := congrFun (congrFun hP_left (Sum.inl k)) (Sum.inr j)
    simpa [L_V, P_cols, Matrix.mul_apply] using h
  have hLZ_V : L_Z * Vhat = 0 := by
    ext j l
    have h := congrFun (congrFun hP_left (Sum.inr j)) (Sum.inl l)
    simpa [L_Z, P_cols, Matrix.mul_apply] using h
  have hLZ_Z : L_Z * Z = 1 := by
    ext j₁ j₂
    have h := congrFun (congrFun hP_left (Sum.inr j₁)) (Sum.inr j₂)
    simpa [L_Z, P_cols, Matrix.mul_apply, Matrix.one_apply] using h
  have hdecomp : Vhat * L_V + Z * L_Z = 1 := by
    ext i k
    have h := congrFun (congrFun hP_right i) k
    simpa [P_cols, L_V, L_Z, Matrix.mul_apply, Fintype.sum_sum_type] using h
  have hLV_eq : L_V = M⁻¹ * Vhatᵀ * W := by
    have h1 : (M⁻¹ * Vhatᵀ * W) * Vhat = 1 := by
      calc (M⁻¹ * Vhatᵀ * W) * Vhat
          = M⁻¹ * (Vhatᵀ * W * Vhat) := by simp only [Matrix.mul_assoc]
        _ = M⁻¹ * M := by simp only [M, massMatrix_def]
        _ = 1 := Matrix.nonsing_inv_mul M hM
    have h2 : (M⁻¹ * Vhatᵀ * W) * Z = 0 := by
      simp only [Matrix.mul_assoc, hVZ, Matrix.mul_zero]
    calc L_V = (1 : Matrix (Fin NP) (Fin NP) ℝ) * L_V +
              (0 : Matrix (Fin NP) (Fin (N - NP)) ℝ) * L_Z := by
            rw [Matrix.one_mul, Matrix.zero_mul, add_zero]
      _ = ((M⁻¹ * Vhatᵀ * W) * Vhat) * L_V + ((M⁻¹ * Vhatᵀ * W) * Z) * L_Z := by rw [h1, h2]
      _ = (M⁻¹ * Vhatᵀ * W) * (Vhat * L_V + Z * L_Z) := by
            rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = (M⁻¹ * Vhatᵀ * W) * (1 : Matrix (Fin N) (Fin N) ℝ) := by rw [hdecomp]
      _ = M⁻¹ * Vhatᵀ * W := Matrix.mul_one _
  refine ⟨Z, L_Z, hVZ, hLZ_V, hLZ_Z, ?_⟩
  have hV_term : Vhat * L_V = Vhat * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W := by
    rw [hLV_eq]
    simp only [M, Matrix.mul_assoc]
  rwa [hV_term] at hdecomp

/-- **Equation `\label{eq:Z_def}` ($\mat{W}$-orthonormal nullspace basis)**:
When $w_i > 0$ (`W = weightDiag w`) and $\mat{V}^T \mat{W} \mat{V} = \mat{I}_{N_P}$, there exists
a nullspace basis matrix $\mat{Z} \in \mathbb{R}^{N \times (N - N_P)}$ such that:
1. $\mat{V}^T \mat{W} \mat{Z} = \mat{0}_{N_P \times (N - N_P)}$;
2. $\mat{Z}^T \mat{W} \mat{Z} = \mat{I}_{N - N_P}$;
3. $\mat{V} \mat{V}^T \mat{W} + \mat{Z} \mat{Z}^T \mat{W} = \mat{I}_N$ (orthogonal resolution of
   the identity in the $\mat{W}$-inner product). -/
theorem exists_weighted_orthonormal_nullspace_basis {N NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {w : Fin N → ℝ}
    (hw : ∀ i : Fin N, 0 < w i)
    (horth : massMatrix V (weightDiag w) = 1) :
    NP ≤ N ∧
      ∃ Z : Matrix (Fin N) (Fin (N - NP)) ℝ,
        Vᵀ * weightDiag w * Z = 0 ∧
        Zᵀ * weightDiag w * Z = 1 ∧
        V * Vᵀ * weightDiag w + Z * Zᵀ * weightDiag w = 1 := by
  classical
  have hM : IsUnit (massMatrix V (weightDiag w)).det := by
    rw [horth, Matrix.det_one]
    exact isUnit_one
  obtain ⟨hNP_le, Z₀, L_Z₀, hVZ₀, hLZ₀_V, hLZ₀_Z, hdecomp₀⟩ :=
    exists_nullspace_complement_of_isUnit_mass hM
  refine ⟨hNP_le, ?_⟩
  set S := sqrtWeightDiag w
  set Sinv := invSqrtWeightDiag w
  have hST : Sᵀ = S := Matrix.diagonal_transpose _
  have hSinvT : Sinvᵀ = Sinv := Matrix.diagonal_transpose _
  have hS_sq : S * S = weightDiag w := by
    dsimp only [S]
    rw [sqrtWeightDiag_def, weightDiag_def, Matrix.diagonal_mul_diagonal]
    congr 1 with i
    exact Real.mul_self_sqrt (hw i).le
  have hS_Sinv : S * Sinv = 1 := sqrtWeightDiag_mul_invSqrtWeightDiag hw
  have hSinv_S : Sinv * S = 1 := invSqrtWeightDiag_mul_sqrtWeightDiag hw
  have hrank_SZ₀ : (S * Z₀).rank = N - NP := by
    have hle1 := Matrix.rank_mul_le_right S Z₀
    have hZ_eq : Z₀ = Sinv * (S * Z₀) := by
      rw [← Matrix.mul_assoc, hSinv_S, Matrix.one_mul]
    have hle2 : Z₀.rank ≤ (S * Z₀).rank := by
      conv_lhs => rw [hZ_eq]
      exact Matrix.rank_mul_le_right _ _
    have hZ₀_rank : Z₀.rank = N - NP := by
      have hle_col : Z₀.rank ≤ N - NP := Matrix.rank_le_width Z₀
      have hge : N - NP ≤ Z₀.rank := by
        calc N - NP = (1 : Matrix (Fin (N - NP)) (Fin (N - NP)) ℝ).rank := by
              rw [Matrix.rank_one, Fintype.card_fin]
          _ = (L_Z₀ * Z₀).rank := by rw [hLZ₀_Z]
          _ ≤ Z₀.rank := Matrix.rank_mul_le_right L_Z₀ Z₀
      omega
    omega
  obtain ⟨Qmat, Rmat, hQ, hR_tri, _, hQR, hfull⟩ :=
    Matrix.exists_thin_qr_factorization (Nat.sub_le N NP) (S * Z₀)
  have hpos := hfull hrank_SZ₀
  have hR_det : IsUnit Rmat.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hR_tri]
    exact (Finset.prod_pos fun j _ ↦ hpos j).ne'
  have hQtQ : Qmatᵀ * Qmat = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQ
  let Z : Matrix (Fin N) (Fin (N - NP)) ℝ := Sinv * Qmat
  have hZ_eq : Z = Z₀ * Rmat⁻¹ := by
    calc Z = Sinv * (Qmat * (Rmat * Rmat⁻¹)) := by
          rw [Matrix.mul_nonsing_inv Rmat hR_det, Matrix.mul_one]
      _ = Sinv * ((Qmat * Rmat) * Rmat⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (Sinv * S) * Z₀ * Rmat⁻¹ := by rw [← hQR]; simp only [Matrix.mul_assoc]
      _ = Z₀ * Rmat⁻¹ := by rw [hSinv_S, Matrix.one_mul]
  have hVZ : Vᵀ * weightDiag w * Z = 0 := by
    rw [hZ_eq]
    calc Vᵀ * weightDiag w * (Z₀ * Rmat⁻¹)
        = (Vᵀ * weightDiag w * Z₀) * Rmat⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (0 : Matrix (Fin NP) (Fin (N - NP)) ℝ) * Rmat⁻¹ := by rw [hVZ₀]
      _ = 0 := Matrix.zero_mul _
  have hZWZ : Zᵀ * weightDiag w * Z = 1 := by
    calc Zᵀ * weightDiag w * Z
        = Qmatᵀ * (Sinvᵀ * (S * S) * Sinv) * Qmat := by
          simp only [Z, hS_sq, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Qmatᵀ * ((Sinv * S) * (S * Sinv)) * Qmat := by
          rw [hSinvT]; simp only [Matrix.mul_assoc]
      _ = Qmatᵀ * Qmat := by rw [hSinv_S, hS_Sinv, Matrix.one_mul, Matrix.mul_one]
      _ = 1 := hQtQ
  let L_Z : Matrix (Fin (N - NP)) (Fin N) ℝ := Rmat * L_Z₀
  have hLZ_V : L_Z * V = 0 := by
    simp only [L_Z, Matrix.mul_assoc, hLZ₀_V, Matrix.mul_zero]
  have hLZ_Z : L_Z * Z = 1 := by
    rw [hZ_eq]
    calc (Rmat * L_Z₀) * (Z₀ * Rmat⁻¹)
        = (Rmat * (L_Z₀ * Z₀)) * Rmat⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (Rmat * 1) * Rmat⁻¹ := by rw [hLZ₀_Z]
      _ = 1 := by rw [Matrix.mul_one Rmat, Matrix.mul_nonsing_inv Rmat hR_det]
  have hdecomp : V * Vᵀ * weightDiag w + Z * L_Z = 1 := by
    have hZL : Z * L_Z = Z₀ * L_Z₀ := by
      rw [hZ_eq]
      calc (Z₀ * Rmat⁻¹) * (Rmat * L_Z₀)
          = (Z₀ * (Rmat⁻¹ * Rmat)) * L_Z₀ := by simp only [Matrix.mul_assoc]
        _ = (Z₀ * (1 : Matrix (Fin (N - NP)) (Fin (N - NP)) ℝ)) * L_Z₀ := by
          rw [Matrix.nonsing_inv_mul Rmat hR_det]
        _ = Z₀ * L_Z₀ := by rw [Matrix.mul_one Z₀]
    rw [hZL]
    simpa only [horth, inv_one, Matrix.mul_one] using hdecomp₀
  have hLZ_eq : L_Z = Zᵀ * weightDiag w := by
    have h1 : (Zᵀ * weightDiag w) * V = 0 := by
      rw [weightDiag_def]
      have ht := congrArg Matrix.transpose hVZ
      simp only [weightDiag_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
        Matrix.transpose_transpose, Matrix.transpose_zero, Matrix.mul_assoc] at ht
      simpa only [Matrix.mul_assoc] using ht
    calc L_Z = (0 : Matrix (Fin (N - NP)) (Fin NP) ℝ) * (Vᵀ * weightDiag w) +
            (1 : Matrix (Fin (N - NP)) (Fin (N - NP)) ℝ) * L_Z := by
          rw [Matrix.zero_mul, Matrix.one_mul, zero_add]
      _ = ((Zᵀ * weightDiag w) * V) * (Vᵀ * weightDiag w) + (Zᵀ * weightDiag w * Z) * L_Z := by
          rw [h1, hZWZ]
      _ = (Zᵀ * weightDiag w) * (V * Vᵀ * weightDiag w + Z * L_Z) := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = (Zᵀ * weightDiag w) * (1 : Matrix (Fin N) (Fin N) ℝ) := by rw [hdecomp]
      _ = Zᵀ * weightDiag w := Matrix.mul_one (Zᵀ * weightDiag w)
  refine ⟨Z, hVZ, hZWZ, ?_⟩
  have hZ_term : Z * L_Z = Z * Zᵀ * weightDiag w := by
    rw [hLZ_eq]
    simp only [Matrix.mul_assoc]
  rwa [hZ_term] at hdecomp

end NullspaceDecomposition

end Papers.arxiv_2605_27327
