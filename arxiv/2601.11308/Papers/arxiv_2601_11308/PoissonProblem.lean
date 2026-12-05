module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferhat Sindy, Annalisa Buffa, Marco
   Picasso, "A Recovery-Based Error Indicator for Finite Difference Methods", arXiv:2601.11308,
   https://arxiv.org/abs/2601.11308, DOI: https://doi.org/10.1007/s10915-026-03514-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.InterpolationError
public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.ErrorIndicator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Recovery-Based Error Indicator and A-Priori Analysis for the 2D Poisson Problem

Formalizes the two-dimensional Poisson finite-difference reconstruction, a-priori `H^1`
interpolation error analysis, local/global recovery-based error indicators, fourth-order centered
Laplacian difference stencil consistency, and analytical benchmark problems from
`arXiv:2601.11308` (§3.1 `L160-243` and §4.1 `L371-530`):

1. **Unit square domain and Dirichlet Poisson problem** (`ex_article.tex` §3.1,
   `eq:Poisson_equation`, `L162-168`): `unitSquare = (0, 1)^2`, classical 2D Laplacian
   `laplacian2D`, and genuine boundary-value problem predicate `IsPoissonSolution u f g` encoding
   `-Δu = f` on `Ω` and `u = g` on `∂Ω = frontier Ω`.
2. **Uniform Cartesian FD grid, coarse interpolant mesh, and `Q_r` reconstruction**
   (`ex_article.tex` §3.1, `L169-193`): grid spacing `poissonGridStep N = 1 / (N + 1)`, nodes
   `poissonGridPoint N i j`, coarse mesh elements `poissonMeshCell K i j`, mesh parameter
   `poissonMeshSize N r = r / (N + 1)`, node coincidence with `FiniteElement.cartesianNode`, and
   tensor-product Lagrange FD reconstruction `poissonFDInterpFun` / `poissonFDInterp`.
3. **A-priori `H^1` convergence bounds** (`ex_article.tex` Proposition `thm:convergence_bounds`,
   `eq:conv_bound`, `L194-233`): step-by-step decomposition into Ciarlet `Q_r` interpolation error
   (`exists_poisson_exactInterp_h1_bound`), inverse inequality + `L^2` Lebesgue-constant nodal
   perturbation (`exists_poisson_nodalPerturb_h1_bound`), and the combined `O(h^r)` gradient error
   estimate (`poisson_convergence_bounds`, `poisson_convergence_bounds_of_dirichlet_bc`).
4. **Local and global Poisson recovery indicators** (`ex_article.tex` §3.1,
   `eq:indicator_poisson_global`, `eq:indicator_poisson_local`, `L234-243`): cellwise indicator
   `poissonLocalIndicator`, global indicator `poissonGlobalIndicator`, exact sum-of-squares cell
   decomposition (`poissonGlobalIndicator_sq_eq_sum`, `poissonGlobalIndicator_eq_sqrt_sum`),
   two-sided error sandwich, and quantitative asymptotic exactness.
5. **Fourth-order centered stencil and analytical test benchmarks** (`ex_article.tex` §4.1,
   `L371-530`): corrected 5-point fourth-order negative-Laplacian stencil
   `poissonFourthOrderStencil` (dividing by `12 * Δx^2`), real-carrier counterexample for the
   printed denominator omission (`poissonStencil_uncorrected_sq_coord_ne`), `O(Δx^4)` Taylor
   consistency on `C^6` functions (`poissonFourthOrderStencil_consistency_c6`), oscillatory test
   solution `poissonEx1Sol`, steep-gradient test function `poissonEx2Sol`, checkerboard
   coefficient `poissonEx3Coeff`, and concrete non-vacuity witnesses
   (`exists_poisson_convergence_and_indicator_witness`, `exists_poissonEx1_convergence_witness`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal BigOperators ContDiff

namespace Papers.arxiv_2601_11308

/-! ### 1. Unit Square Domain and 2D Dirichlet Poisson Problem -/

/-- Open unit square `Ω = (0, 1)^2 ⊆ ℝ^2`. -/
abbrev unitSquare : Opens (EuclideanSpace ℝ (Fin 2)) :=
  FiniteElement.openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)

theorem unitSquare_def :
    unitSquare = FiniteElement.openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) := rfl

theorem mem_unitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare ↔ ∀ k : Fin 2, 0 < x k ∧ x k < 1 := by
  rw [unitSquare_def, FiniteElement.mem_openBox_iff]; simp

theorem unitSquare_side_lt : ∀ k : Fin 2, (0 : Fin 2 → ℝ) k < (1 : Fin 2 → ℝ) k :=
  fun _ ↦ zero_lt_one

theorem closure_unitSquare_eq :
    closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | ∀ k : Fin 2, x k ∈ Set.Icc (0 : ℝ) 1} := by
  rw [unitSquare_def, FiniteElement.closure_openBox unitSquare_side_lt]; simp

theorem mem_closure_unitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∀ k : Fin 2, 0 ≤ x k ∧ x k ≤ 1 := by
  rw [closure_unitSquare_eq]; rfl

theorem mem_frontier_unitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ frontier (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ↔
      (∀ k : Fin 2, 0 ≤ x k ∧ x k ≤ 1) ∧ ¬ (∀ k : Fin 2, 0 < x k ∧ x k < 1) := by
  rw [frontier, unitSquare.isOpen.interior_eq, Set.mem_sdiff, mem_closure_unitSquare_iff]
  exact and_congr_right fun _ ↦ not_congr mem_unitSquare_iff

theorem volume_unitSquare :
    volume (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  rw [unitSquare_def,
    FiniteElement.volume_openBox_of_le (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ))
      (fun _ ↦ zero_le_one)]
  simp

/-- Standard basis vector `e_k` in `EuclideanSpace ℝ (Fin 2)`. -/
def basisVec2D (k : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (Pi.single k (1 : ℝ))

@[simp]
theorem basisVec2D_apply (k j : Fin 2) :
    basisVec2D k j = Pi.single (M := fun _ : Fin 2 ↦ ℝ) k (1 : ℝ) j := by rfl

@[simp]
theorem norm_basisVec2D (k : Fin 2) : ‖basisVec2D k‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; fin_cases k <;> simp [basisVec2D]

/-- Classical two-dimensional Laplacian `Δu(x) = ∂₁²u(x) + ∂₂²u(x)` on `ℝ^2`. -/
def laplacian2D (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ u y (basisVec2D k)) x (basisVec2D k)

@[simp]
theorem laplacian2D_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D u x =
      ∑ k : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ u y (basisVec2D k)) x (basisVec2D k) := by rfl

theorem laplacian2D_eq_sum_iteratedFDeriv {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    laplacian2D u x =
      ∑ k : Fin 2, iteratedFDeriv ℝ 2 u x (fun _ ↦ basisVec2D k) := by
  rw [laplacian2D_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x := by
    have h1 : ContDiffAt ℝ ((1 : ℕ) + 1) u x := hu
    exact (h1.fderiv_right le_rfl).differentiableAt one_ne_zero
  let ev : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (basisVec2D k)
  have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ u y (basisVec2D k))
      (ev.comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    ev.hasFDerivAt.comp x hdf.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    iteratedFDeriv_two_apply]

/-- Classical solution predicate for the two-dimensional Dirichlet Poisson boundary-value problem
`-Δu = f` in `Ω = (0, 1)^2` and `u = g` on `∂Ω = frontier Ω`, with
`u ∈ C^2(Ω) ∩ C^0(closure Ω)`. -/
def IsPoissonSolution (u f g : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContinuousOn u (closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    ContDiffOn ℝ 2 u (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ x ∈ unitSquare, -laplacian2D u x = f x) ∧
    (∀ x ∈ frontier (unitSquare : Set (EuclideanSpace ℝ (Fin 2))), u x = g x)

@[simp]
theorem isPoissonSolution_iff {u f g : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsPoissonSolution u f g ↔
      ContinuousOn u (closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        ContDiffOn ℝ 2 u (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ x ∈ unitSquare, -laplacian2D u x = f x) ∧
        (∀ x ∈ frontier (unitSquare : Set (EuclideanSpace ℝ (Fin 2))), u x = g x) := by rfl

/-! ### 2. Uniform Cartesian FD Grid, Coarse Interpolant Mesh, and `Q_r` Reconstruction -/

/-- Uniform finite-difference grid spacing `Δx = 1 / (N + 1)` on `[0, 1]^2`. -/
def poissonGridStep (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)

@[simp]
theorem poissonGridStep_apply (N : ℕ) : poissonGridStep N = 1 / ((N : ℝ) + 1) := by rfl

theorem poissonGridStep_pos (N : ℕ) : 0 < poissonGridStep N := by
  rw [poissonGridStep_apply]; positivity

/-- Uniform Cartesian finite-difference grid node `(i / (N + 1), j / (N + 1)) ∈ ℝ^2`. -/
def poissonGridPoint (N i j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(i : ℝ) / ((N : ℝ) + 1), (j : ℝ) / ((N : ℝ) + 1)]

@[simp]
theorem poissonGridPoint_zero (N i j : ℕ) :
    poissonGridPoint N i j 0 = (i : ℝ) / ((N : ℝ) + 1) := by rfl

@[simp]
theorem poissonGridPoint_one (N i j : ℕ) :
    poissonGridPoint N i j 1 = (j : ℝ) / ((N : ℝ) + 1) := by rfl

theorem poissonGridPoint_mem_closure {N i j : ℕ} (hi : i ≤ N + 1) (hj : j ≤ N + 1) :
    poissonGridPoint N i j ∈ closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [mem_closure_unitSquare_iff, Fin.forall_fin_two]
  have hden : 0 < (N : ℝ) + 1 := by positivity
  have hi' : (i : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hj
  exact ⟨⟨by rw [poissonGridPoint_zero]; positivity,
      by rw [poissonGridPoint_zero]; exact (div_le_one hden).mpr hi'⟩,
    ⟨by rw [poissonGridPoint_one]; positivity,
      by rw [poissonGridPoint_one]; exact (div_le_one hden).mpr hj'⟩⟩

theorem poissonGridPoint_mem_frontier {N i j : ℕ} (hi : i ≤ N + 1) (hj : j ≤ N + 1)
    (hbdy : i = 0 ∨ i = N + 1 ∨ j = 0 ∨ j = N + 1) :
    poissonGridPoint N i j ∈ frontier (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [mem_frontier_unitSquare_iff]
  refine ⟨mem_closure_unitSquare_iff.mp (poissonGridPoint_mem_closure hi hj), fun hin ↦ ?_⟩
  have hden : ((N : ℝ) + 1) ≠ 0 := by positivity
  rcases hbdy with rfl | rfl | rfl | rfl
  · have h0 := (hin 0).1; simp at h0
  · have h0 := (hin 0).2; push_cast at h0; simp [div_self hden] at h0
  · have h1 := (hin 1).1; simp at h1
  · have h1 := (hin 1).2; push_cast at h1; simp [div_self hden] at h1

/-- Coarse interpolant mesh parameter `h = r / (N + 1)` for degree `r` and grid size `N`. -/
def poissonMeshSize (N r : ℕ) : ℝ := (r : ℝ) / ((N : ℝ) + 1)

@[simp]
theorem poissonMeshSize_apply (N r : ℕ) :
    poissonMeshSize N r = (r : ℝ) / ((N : ℝ) + 1) := by rfl

theorem poissonMeshSize_pos (N : ℕ) {r : ℕ} (hr : 1 ≤ r) : 0 < poissonMeshSize N r := by
  rw [poissonMeshSize_apply]
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  positivity

theorem poissonGridStep_eq_poissonMeshSize_div (N : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    poissonGridStep N = poissonMeshSize N r / (r : ℝ) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [poissonGridStep_apply, poissonMeshSize_apply]; field_simp [hr0, hden]

/-- Coarse interpolant rectangle cell `Q_{ij} ⊆ (0, 1)^2` for `i, j ∈ Fin K`. -/
def poissonMeshCell (K : ℕ) (i j : Fin K) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  FiniteElement.meshCell (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) ![i, j]

theorem poissonMeshCell_def (K : ℕ) (i j : Fin K) :
    poissonMeshCell K i j =
      FiniteElement.meshCell (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) ![i, j] := by rfl

theorem poissonMeshCell_le (K : ℕ) (i j : Fin K) : poissonMeshCell K i j ≤ unitSquare := by
  rw [poissonMeshCell_def]; exact FiniteElement.meshCell_le unitSquare_side_lt ![i, j]

theorem mem_poissonMeshCell_iff {N K r : ℕ} (hr : 1 ≤ r) (hdiv : N + 1 = r * K)
    (i j : Fin K) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ poissonMeshCell K i j ↔
      (poissonGridPoint N (r * i.1) (r * j.1) 0 < x 0 ∧
        x 0 < poissonGridPoint N (r * (i.1 + 1)) (r * (j.1 + 1)) 0) ∧
      (poissonGridPoint N (r * i.1) (r * j.1) 1 < x 1 ∧
        x 1 < poissonGridPoint N (r * (i.1 + 1)) (r * (j.1 + 1)) 1) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) + 1 = (r : ℝ) * (K : ℝ) := by exact_mod_cast hdiv
  have hknot : ∀ m : ℕ, (m : ℝ) / (K : ℝ) = ((r * m : ℕ) : ℝ) / ((N : ℝ) + 1) := fun m ↦ by
    rw [hN1, Nat.cast_mul, mul_div_mul_left _ _ hr0]
  rw [poissonMeshCell_def, FiniteElement.mem_meshCell_iff, Fin.forall_fin_two]
  simp only [FiniteElement.cellLower_apply, FiniteElement.cellUpper_apply,
    FiniteElement.coarseKnot1D_apply, Pi.zero_apply, Pi.one_apply, sub_zero, mul_one, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_castSucc, Fin.val_succ,
    poissonGridPoint_zero, poissonGridPoint_one, hknot]

theorem cartesianMeshSize_eq_poissonMeshSize {N K r : ℕ} (hK : 1 ≤ K) (hr : 1 ≤ r)
    (hdiv : N + 1 = r * K) :
    FiniteElement.cartesianMeshSize (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) =
      poissonMeshSize N r := by
  have h1 : FiniteElement.cartesianMeshSize (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) =
      1 / (K : ℝ) := by
    rw [FiniteElement.cartesianMeshSize_def, FiniteElement.boxMeshSize_def]
    split_ifs with hne
    · refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by simp) ?_
      exact le_trans (by simp)
        (Finset.le_sup' (fun k : Fin 2 ↦ ((1 : Fin 2 → ℝ) k - (0 : Fin 2 → ℝ) k) / (K : ℝ) - 0)
          (Finset.mem_univ 0))
    · exact absurd ⟨0, Finset.mem_univ 0⟩ hne
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) + 1 = (r : ℝ) * (K : ℝ) := by exact_mod_cast hdiv
  rw [h1, poissonMeshSize_apply, hN1]; field_simp [hr0, hK0]

theorem hasBoundedAspectRatio_poissonMesh {K : ℕ} (hK : 1 ≤ K) :
    FiniteElement.HasBoundedAspectRatio (fun _ : Fin 2 ↦ 0)
      (fun k : Fin 2 ↦ ((1 : Fin 2 → ℝ) k - (0 : Fin 2 → ℝ) k) / ((fun _ : Fin 2 ↦ K) k : ℝ))
      1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hmesh := cartesianMeshSize_eq_poissonMeshSize (N := K - 1) hK le_rfl (by omega)
  rw [FiniteElement.hasBoundedAspectRatio_iff, ← FiniteElement.cartesianMeshSize_def, hmesh,
    poissonMeshSize_apply]
  have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast Nat.sub_add_cancel hK
  rw [hK1, Nat.cast_one]
  exact ⟨zero_lt_one, fun _ ↦ by simp [hK_pos], fun _ ↦ by simp⟩

/-- Exact node coincidence between global `Q_r` Lagrange nodes on the `K × K` interpolant mesh and
the uniform FD grid nodes `(x_{1,i}, x_{2,j})` when `N + 1 = r * K`. -/
theorem cartesianNode_eq_poissonGridPoint {N K r : ℕ} (hdiv : N + 1 = r * K)
    (ν : FiniteElement.CartesianNodeIdx (fun _ : Fin 2 ↦ K) r) :
    FiniteElement.cartesianNode (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) r ν =
      poissonGridPoint N (ν 0).1 (ν 1).1 := by
  have hN1 : ((r * K : ℕ) : ℝ) = (N : ℝ) + 1 := by exact_mod_cast hdiv.symm
  ext k; fin_cases k <;>
    simp [FiniteElement.cartesianNode_apply, FiniteElement.uniformNode1D_apply, hN1]

/-- Pointwise tensor-product degree-`r` Lagrange reconstruction `u_h(x_1, x_2)` of FD grid values
`u_fd` on the `K × K` interpolant mesh. -/
def poissonFDInterpFun (K r : ℕ) (u_fd : ℕ → ℕ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  FiniteElement.tensorLagrangeFun (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) r
    (fun ν ↦ u_fd (ν 0).1 (ν 1).1) x

@[simp]
theorem poissonFDInterpFun_apply (K r : ℕ) (u_fd : ℕ → ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    poissonFDInterpFun K r u_fd x =
      FiniteElement.tensorLagrangeFun (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) r
        (fun ν ↦ u_fd (ν 0).1 (ν 1).1) x := by rfl

private def fin2ProdEquiv (m : ℕ) : (Fin m × Fin m) ≃ (Fin 2 → Fin m) where
  toFun p := ![p.1, p.2]
  invFun ν := (ν 0, ν 1)
  left_inv p := by ext <;> rfl
  right_inv ν := by ext k; fin_cases k <;> rfl

theorem poissonFDInterpFun_eq_double_sum (K r : ℕ) (u_fd : ℕ → ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    poissonFDInterpFun K r u_fd x =
      ∑ i : Fin (r * K + 1), ∑ j : Fin (r * K + 1),
        u_fd i.1 j.1 * FiniteElement.globalLagrange1D 0 1 K r i (x 0) *
          FiniteElement.globalLagrange1D 0 1 K r j (x 1) := by
  rw [poissonFDInterpFun_apply, FiniteElement.tensorLagrangeFun_apply,
    ← Equiv.sum_comp (fin2ProdEquiv (r * K + 1)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [FiniteElement.tensorLagrangeBasis_apply, Fin.prod_univ_two]
  dsimp [fin2ProdEquiv]; ring

theorem poissonFDInterpFun_gridPoint {N K r : ℕ} (hK : 1 ≤ K) (hr : 1 ≤ r)
    (hdiv : N + 1 = r * K) (u_fd : ℕ → ℕ → ℝ) (i j : Fin (r * K + 1)) :
    poissonFDInterpFun K r u_fd (poissonGridPoint N i.1 j.1) = u_fd i.1 j.1 := by
  let μ : FiniteElement.CartesianNodeIdx (fun _ : Fin 2 ↦ K) r := ![i, j]
  have hpt : poissonGridPoint N i.1 j.1 =
      FiniteElement.cartesianNode (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) r μ :=
    (cartesianNode_eq_poissonGridPoint hdiv μ).symm
  rw [hpt, poissonFDInterpFun_apply,
    FiniteElement.tensorLagrangeFun_cartesianNode unitSquare_side_lt (fun _ ↦ hK) hr]
  rfl

/-- Sobolev `W^{1, 2}((0, 1)^2)` element `u_h` obtained by degree-`r` tensor-product Lagrange
interpolation of FD values `u_fd` on the `K × K` interpolant mesh. -/
def poissonFDInterp (K r : ℕ) (hK : 1 ≤ K) (hr : 1 ≤ r) (u_fd : ℕ → ℕ → ℝ) :
    TauCeti.Wkp volume unitSquare 2 1 :=
  FiniteElement.tensorLagrangeToWkp (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) r
    unitSquare_side_lt (fun _ ↦ hK) hr (fun ν ↦ u_fd (ν 0).1 (ν 1).1)

theorem poissonFDInterp_def (K r : ℕ) (hK : 1 ≤ K) (hr : 1 ≤ r) (u_fd : ℕ → ℕ → ℝ) :
    poissonFDInterp K r hK hr u_fd =
      FiniteElement.tensorLagrangeToWkp (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) r
        unitSquare_side_lt (fun _ ↦ hK) hr (fun ν ↦ u_fd (ν 0).1 (ν 1).1) := by rfl

theorem value_poissonFDInterp_ae (K r : ℕ) (hK : 1 ≤ K) (hr : 1 ≤ r) (u_fd : ℕ → ℕ → ℝ) :
    (TauCeti.Wkp.value 1 (poissonFDInterp K r hK hr u_fd) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
        poissonFDInterpFun K r u_fd := by
  rw [poissonFDInterp_def]
  exact FiniteElement.value_tensorLagrangeToWkp_ae unitSquare_side_lt (fun _ ↦ hK) hr _

/-- Exact `Q_r` Lagrange interpolant `I_h^r u_fn ∈ W^{1, 2}((0, 1)^2)` of a continuous function
`u_fn` on the `K × K` interpolant mesh. -/
def poissonExactInterp (K r : ℕ) (hK : 1 ≤ K) (hr : 1 ≤ r)
    (u_fn : EuclideanSpace ℝ (Fin 2) → ℝ) : TauCeti.Wkp volume unitSquare 2 1 :=
  FiniteElement.tensorLagrangeToWkp (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) r
    unitSquare_side_lt (fun _ ↦ hK) hr
    (fun ν ↦ u_fn (FiniteElement.cartesianNode 0 1 (fun _ ↦ K) r ν))

theorem poissonExactInterp_def (K r : ℕ) (hK : 1 ≤ K) (hr : 1 ≤ r)
    (u_fn : EuclideanSpace ℝ (Fin 2) → ℝ) :
    poissonExactInterp K r hK hr u_fn =
      FiniteElement.tensorLagrangeToWkp (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) r
        unitSquare_side_lt (fun _ ↦ hK) hr
        (fun ν ↦ u_fn (FiniteElement.cartesianNode 0 1 (fun _ ↦ K) r ν)) := by rfl

theorem poissonExactInterp_eq_poissonFDInterp {N K r : ℕ} (hK : 1 ≤ K) (hr : 1 ≤ r)
    (hdiv : N + 1 = r * K) (u_fn : EuclideanSpace ℝ (Fin 2) → ℝ) :
    poissonExactInterp K r hK hr u_fn =
      poissonFDInterp K r hK hr (fun i j ↦ u_fn (poissonGridPoint N i j)) := by
  rw [poissonExactInterp_def, poissonFDInterp_def]
  congr 1; ext ν; rw [cartesianNode_eq_poissonGridPoint hdiv ν]

/-! ### 3. A-Priori `H^1` Error Estimates for the Interpolated FD Solution -/

/-- Ciarlet `Q_r` Lagrange interpolation estimate
`‖∇(u - I_h^r u)‖_{L^2(Ω)} ≤ C_interp * h^r * |u|_{H^{r+1}(Ω)}` with `C_interp > 0` depending
only on `r`. -/
theorem exists_poisson_exactInterp_h1_bound {r : ℕ} (hr : 1 ≤ r) :
    ∃ C_interp > 0, ∀ {N K : ℕ} (hK : 1 ≤ K), N + 1 = r * K →
      ∀ (u : TauCeti.Wkp volume unitSquare 2 (r + 1)) (u_fn : EuclideanSpace ℝ (Fin 2) → ℝ),
        ContinuousOn u_fn (closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) →
        (TauCeti.Wkp.value (r + 1) u : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] u_fn →
        FiniteElement.gradientErrorNorm unitSquare
            (FiniteElement.lowerOrderN unitSquare (Nat.le_add_left 1 r) u)
            (poissonExactInterp K r hK hr u_fn) ≤
          C_interp * (poissonMeshSize N r) ^ r *
            FiniteElement.sobolevSeminorm unitSquare (r + 1) (r + 1) le_rfl u := by
  obtain ⟨C_interp, hC_interp, herr⟩ :=
    FiniteElement.exists_tensorLagrangeInterp_h1_error_const (d := 2) (r := r) (by decide) hr
      (by omega) (γ := 1) le_rfl
  refine ⟨C_interp, hC_interp, fun {N K} hK hdiv u u_fn hu_cont hu_ae ↦ ?_⟩
  rw [FiniteElement.gradientErrorNorm_def, poissonExactInterp_def,
    ← cartesianMeshSize_eq_poissonMeshSize hK hr hdiv]
  exact herr (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) unitSquare_side_lt (fun _ ↦ hK)
    (hasBoundedAspectRatio_poissonMesh hK) u u_fn hu_cont hu_ae

/-- Inverse inequality combined with `L^2(Ω)` nodal stability bounds
`‖∇(I_h^r u - u_h)‖_{L^2(Ω)} ≤ C_inv * h⁻¹ * Λ_r^2 * δ` across uniform grid nodes. -/
theorem exists_poisson_nodalPerturb_h1_bound {r : ℕ} (hr : 1 ≤ r) :
    ∃ C_inv > 0, ∀ {N K : ℕ} (hK : 1 ≤ K), N + 1 = r * K →
      ∀ (u_fn : EuclideanSpace ℝ (Fin 2) → ℝ) (u_fd : ℕ → ℕ → ℝ) {δ : ℝ},
        (∀ i ≤ N + 1, ∀ j ≤ N + 1, |u_fd i j - u_fn (poissonGridPoint N i j)| ≤ δ) →
        FiniteElement.gradientErrorNorm unitSquare
            (poissonExactInterp K r hK hr u_fn)
            (poissonFDInterp K r hK hr u_fd) ≤
          C_inv * (poissonMeshSize N r)⁻¹ *
            ((FiniteElement.refLebesgueConst r) ^ 2 * δ) := by
  obtain ⟨C_inv, hC_inv, hinv⟩ :=
    FiniteElement.exists_tensorLagrange_inverse_ineq_const (d := 2) (r := r) (by decide) hr
      (γ := 1) le_rfl
  refine ⟨C_inv, hC_inv, fun {N K} hK hdiv u_fn u_fd {δ} hδ ↦ ?_⟩
  have hnodal : ∀ ν : FiniteElement.CartesianNodeIdx (fun _ : Fin 2 ↦ K) r,
      |u_fd (ν 0).1 (ν 1).1 -
        u_fn (FiniteElement.cartesianNode 0 1 (fun _ ↦ K) r ν)| ≤ δ := fun ν ↦ by
    have h0 : (ν 0).1 < r * K + 1 := (ν 0).2
    have h1 : (ν 1).1 < r * K + 1 := (ν 1).2
    rw [cartesianNode_eq_poissonGridPoint hdiv ν]
    exact hδ (ν 0).1 (by omega) (ν 1).1 (by omega)
  have hL2 := FiniteElement.sobolevSeminorm_zero_tensorLagrangeInterp_sub_le
    (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ)) (M := fun _ ↦ K) unitSquare_side_lt
    (fun _ ↦ hK) hr u_fn (fun ν ↦ u_fd (ν 0).1 (ν 1).1) hnodal
  have hvol1 : (∏ k : Fin 2, ((1 : Fin 2 → ℝ) k - (0 : Fin 2 → ℝ) k)) ^ ((1 : ℝ) / 2) = 1 := by
    simp
  rw [hvol1, mul_one] at hL2
  have hH1 := hinv (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) unitSquare_side_lt (fun _ ↦ hK)
    (hasBoundedAspectRatio_poissonMesh hK)
    ((fun ν ↦ u_fn (FiniteElement.cartesianNode 0 1 (fun _ ↦ K) r ν)) -
      fun ν ↦ u_fd (ν 0).1 (ν 1).1)
  rw [map_sub, cartesianMeshSize_eq_poissonMeshSize hK hr hdiv] at hH1
  rw [FiniteElement.gradientErrorNorm_def, poissonExactInterp_def, poissonFDInterp_def]
  have hh_nn : 0 ≤ C_inv * (poissonMeshSize N r)⁻¹ :=
    mul_nonneg hC_inv.le (inv_nonneg.mpr (poissonMeshSize_pos N hr).le)
  exact hH1.trans (mul_le_mul_of_nonneg_left hL2 hh_nn)

/-- A-priori `H^1` convergence bound for the interpolated FD solution `u_h`: for any
`u ∈ H^{r+1}((0, 1)^2)` with continuous representative `u_fn` on `[0, 1]^2` and nodal FD error
constant `C₁ > 0`, there exists `C > 0` independent of `N`, `K`, `h`, and `u_fd` such that
`‖∇(u - u_h)‖_{L^2(Ω)} ≤ C * h^r` whenever
`|u_{ij} - u(x_{1,i}, x_{2,j})| ≤ C₁ * (1 / (N + 1))^{r+1}` across grid nodes
`0 ≤ i, j ≤ N + 1`. -/
theorem poisson_convergence_bounds {r : ℕ} (hr : 1 ≤ r)
    (u : TauCeti.Wkp volume unitSquare 2 (r + 1)) (u_fn : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hu_cont : ContinuousOn u_fn (closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hu_ae : (TauCeti.Wkp.value (r + 1) u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] u_fn)
    {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ C > 0, ∀ {N K : ℕ} (hK : 1 ≤ K), N + 1 = r * K →
      ∀ (u_fd : ℕ → ℕ → ℝ),
        (∀ i ≤ N + 1, ∀ j ≤ N + 1,
          |u_fd i j - u_fn (poissonGridPoint N i j)| ≤ C₁ * (poissonGridStep N) ^ (r + 1)) →
        FiniteElement.gradientErrorNorm unitSquare
            (FiniteElement.lowerOrderN unitSquare (Nat.le_add_left 1 r) u)
            (poissonFDInterp K r hK hr u_fd) ≤
          C * (poissonMeshSize N r) ^ r := by
  obtain ⟨C_interp, hC_interp, h1⟩ := exists_poisson_exactInterp_h1_bound hr
  obtain ⟨C_inv, hC_inv, h2⟩ := exists_poisson_nodalPerturb_h1_bound hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hLeb_pos : 0 < (FiniteElement.refLebesgueConst r) ^ 2 :=
    pow_pos (FiniteElement.refLebesgueConst_pos r) 2
  have hsem_nn : 0 ≤ FiniteElement.sobolevSeminorm unitSquare (r + 1) (r + 1) le_rfl u :=
    FiniteElement.sobolevSeminorm_nonneg _ _ _ _ _
  let C₃ : ℝ := C_inv * (FiniteElement.refLebesgueConst r) ^ 2 * C₁ / (r : ℝ) ^ (r + 1)
  have hC₃_pos : 0 < C₃ := by positivity
  let C : ℝ :=
    C_interp * FiniteElement.sobolevSeminorm unitSquare (r + 1) (r + 1) le_rfl u + C₃
  have hC_pos : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg hC_interp.le hsem_nn) hC₃_pos
  refine ⟨C, hC_pos, fun {N K} hK hdiv u_fd hfd ↦ ?_⟩
  have hh_pos : 0 < poissonMeshSize N r := poissonMeshSize_pos N hr
  have hterm1 := h1 hK hdiv u u_fn hu_cont hu_ae
  have hterm2 := h2 hK hdiv u_fn u_fd hfd
  have hscale : C_inv * (poissonMeshSize N r)⁻¹ *
        ((FiniteElement.refLebesgueConst r) ^ 2 * (C₁ * (poissonGridStep N) ^ (r + 1))) =
      C₃ * (poissonMeshSize N r) ^ r := by
    rw [poissonGridStep_eq_poissonMeshSize_div N hr, div_pow, pow_succ (poissonMeshSize N r) r]
    dsimp [C₃]; field_simp [hh_pos.ne', hr_pos.ne']
  calc FiniteElement.gradientErrorNorm unitSquare
        (FiniteElement.lowerOrderN unitSquare (Nat.le_add_left 1 r) u)
        (poissonFDInterp K r hK hr u_fd)
      ≤ FiniteElement.gradientErrorNorm unitSquare
          (FiniteElement.lowerOrderN unitSquare (Nat.le_add_left 1 r) u)
          (poissonExactInterp K r hK hr u_fn) +
        FiniteElement.gradientErrorNorm unitSquare
          (poissonExactInterp K r hK hr u_fn)
          (poissonFDInterp K r hK hr u_fd) :=
        FiniteElement.gradientErrorNorm_le_add _ _ _ _
    _ ≤ C_interp * (poissonMeshSize N r) ^ r *
          FiniteElement.sobolevSeminorm unitSquare (r + 1) (r + 1) le_rfl u +
        C₃ * (poissonMeshSize N r) ^ r :=
        add_le_add hterm1 (hterm2.trans_eq hscale)
    _ = C * (poissonMeshSize N r) ^ r := by dsimp [C]; ring

/-- Dirichlet boundary-value specialization of `poisson_convergence_bounds`: when `u_fn` solves
`IsPoissonSolution u_fn f g`, `u_fd` enforces exact Dirichlet boundary data `g` on boundary grid
nodes, and interior nodes `1 ≤ i, j ≤ N` satisfy order-`(r + 1)` FD accuracy, the `O(h^r)` `H^1`
error estimate holds. -/
theorem poisson_convergence_bounds_of_dirichlet_bc {r : ℕ} (hr : 1 ≤ r)
    (u : TauCeti.Wkp volume unitSquare 2 (r + 1)) (u_fn f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hpde : IsPoissonSolution u_fn f g)
    (hu_ae : (TauCeti.Wkp.value (r + 1) u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] u_fn)
    {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ C > 0, ∀ {N K : ℕ} (hK : 1 ≤ K), N + 1 = r * K →
      ∀ (u_fd : ℕ → ℕ → ℝ),
        (∀ i ≤ N + 1, ∀ j ≤ N + 1,
          (i = 0 ∨ i = N + 1 ∨ j = 0 ∨ j = N + 1) →
            u_fd i j = g (poissonGridPoint N i j)) →
        (∀ i, 1 ≤ i → i ≤ N → ∀ j, 1 ≤ j → j ≤ N →
          |u_fd i j - u_fn (poissonGridPoint N i j)| ≤ C₁ * (poissonGridStep N) ^ (r + 1)) →
        FiniteElement.gradientErrorNorm unitSquare
            (FiniteElement.lowerOrderN unitSquare (Nat.le_add_left 1 r) u)
            (poissonFDInterp K r hK hr u_fd) ≤
          C * (poissonMeshSize N r) ^ r := by
  obtain ⟨C, hC, hconv⟩ := poisson_convergence_bounds hr u u_fn hpde.1 hu_ae hC₁
  refine ⟨C, hC, fun {N K} hK hdiv u_fd hbc hint ↦ hconv hK hdiv u_fd fun i hi j hj ↦ ?_⟩
  by_cases hb : i = 0 ∨ i = N + 1 ∨ j = 0 ∨ j = N + 1
  · have hmem := poissonGridPoint_mem_frontier hi hj hb
    rw [hbc i hi j hj hb, hpde.2.2.2 _ hmem, sub_self, abs_zero]
    exact mul_nonneg hC₁.le (pow_nonneg (poissonGridStep_pos N).le _)
  · push Not at hb
    exact hint i (by omega) (by omega) j (by omega) (by omega)

/-! ### 4. Local and Global Poisson Recovery Error Indicators -/

/-- Local recovery-based error indicator `η_{Q_{ij}} = ‖G_h - ∇u_h‖_{L^2(Q_{ij})}` on cell
`Q_{ij}` of the `K × K` interpolant mesh. -/
def poissonLocalIndicator (K : ℕ) (i j : Fin K)
    (G_h : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (u_h : TauCeti.Wkp volume unitSquare 2 1) : ℝ :=
  FiniteElement.localErrorIndicator (poissonMeshCell_le K i j) G_h u_h

theorem poissonLocalIndicator_def (K : ℕ) (i j : Fin K)
    (G_h : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (u_h : TauCeti.Wkp volume unitSquare 2 1) :
    poissonLocalIndicator K i j G_h u_h =
      FiniteElement.localErrorIndicator (poissonMeshCell_le K i j) G_h u_h := by rfl

@[simp]
theorem poissonLocalIndicator_nonneg (K : ℕ) (i j : Fin K)
    (G_h : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (u_h : TauCeti.Wkp volume unitSquare 2 1) :
    0 ≤ poissonLocalIndicator K i j G_h u_h := by
  rw [poissonLocalIndicator_def]; exact FiniteElement.localErrorIndicator_nonneg _ _ _

/-- Global recovery-based error indicator `η_h = ‖G_h - ∇u_h‖_{L^2(Ω)}` on `Ω = (0, 1)^2`. -/
def poissonGlobalIndicator
    (G_h : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (u_h : TauCeti.Wkp volume unitSquare 2 1) : ℝ :=
  FiniteElement.globalErrorIndicator unitSquare G_h u_h

theorem poissonGlobalIndicator_def
    (G_h : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (u_h : TauCeti.Wkp volume unitSquare 2 1) :
    poissonGlobalIndicator G_h u_h =
      FiniteElement.globalErrorIndicator unitSquare G_h u_h := by rfl

@[simp]
theorem poissonGlobalIndicator_nonneg
    (G_h : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (u_h : TauCeti.Wkp volume unitSquare 2 1) :
    0 ≤ poissonGlobalIndicator G_h u_h := by
  rw [poissonGlobalIndicator_def]; exact FiniteElement.globalErrorIndicator_nonneg _ _ _

/-- Exact sum-of-squares decomposition `η_h^2 = ∑_{i=0}^{K-1} ∑_{j=0}^{K-1} η_{Q_{ij}}^2` across
the `K × K` interpolant mesh (`K = (N + 1) / r`). -/
theorem poissonGlobalIndicator_sq_eq_sum {K : ℕ} (hK : 1 ≤ K)
    (G_h : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (u_h : TauCeti.Wkp volume unitSquare 2 1) :
    poissonGlobalIndicator G_h u_h ^ 2 =
      ∑ i : Fin K, ∑ j : Fin K, poissonLocalIndicator K i j G_h u_h ^ 2 := by
  rw [poissonGlobalIndicator_def,
    FiniteElement.globalErrorIndicator_sq_eq_sum_meshCell
      (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ)) (M := fun _ ↦ K)
      unitSquare_side_lt (fun _ ↦ hK) G_h u_h,
    ← Equiv.sum_comp (fin2ProdEquiv K), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [poissonLocalIndicator_def]; rfl

/-- Root-sum-of-squares formula `η_h = √(∑_{i=0}^{K-1} ∑_{j=0}^{K-1} η_{Q_{ij}}^2)`. -/
theorem poissonGlobalIndicator_eq_sqrt_sum {K : ℕ} (hK : 1 ≤ K)
    (G_h : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (u_h : TauCeti.Wkp volume unitSquare 2 1) :
    poissonGlobalIndicator G_h u_h =
      √(∑ i : Fin K, ∑ j : Fin K, poissonLocalIndicator K i j G_h u_h ^ 2) := by
  rw [← poissonGlobalIndicator_sq_eq_sum hK G_h u_h,
    Real.sqrt_sq (poissonGlobalIndicator_nonneg G_h u_h)]

/-- Two-sided error sandwich for the Poisson recovery indicator on `Ω = (0, 1)^2`. -/
theorem poisson_indicator_two_sided_sandwich
    (u u_h : TauCeti.Wkp volume unitSquare 2 1)
    (G_h : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))))) :
    -FiniteElement.recoveredGradientErrorNorm unitSquare u G_h +
        poissonGlobalIndicator G_h u_h ≤
      FiniteElement.gradientErrorNorm unitSquare u u_h ∧
    FiniteElement.gradientErrorNorm unitSquare u u_h ≤
      FiniteElement.recoveredGradientErrorNorm unitSquare u G_h +
        poissonGlobalIndicator G_h u_h := by
  rw [poissonGlobalIndicator_def]
  exact FiniteElement.errorIndicator_two_sided_sandwich unitSquare u u_h G_h

/-- Quantitative asymptotic exactness of `poissonGlobalIndicator` under order-`h^r` lower gradient
error saturation and order-`h^{r+ρ}` recovered gradient superconvergence. -/
theorem poisson_indicator_asymptotic_exactness
    {u u_h : TauCeti.Wkp volume unitSquare 2 1}
    {G_h : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))))}
    {N r : ℕ} {C₁ C_sup ρ : ℝ}
    (hr : 1 ≤ r) (hC₁ : 0 < C₁)
    (hlow : C₁ * (poissonMeshSize N r) ^ r ≤ FiniteElement.gradientErrorNorm unitSquare u u_h)
    (hsup : FiniteElement.recoveredGradientErrorNorm unitSquare u G_h ≤
      C_sup * (poissonMeshSize N r) ^ ((r : ℝ) + ρ)) :
    |FiniteElement.effectivityIndex (poissonGlobalIndicator G_h u_h)
        (FiniteElement.gradientErrorNorm unitSquare u u_h) - 1| ≤
      (C_sup / C₁) * (poissonMeshSize N r) ^ ρ := by
  rw [poissonGlobalIndicator_def]
  exact FiniteElement.asymptotic_exactness_of_superconvergence_pow hC₁ (poissonMeshSize_pos N hr)
    hlow hsup

/-! ### 5. Fourth-Order Centered Stencil and Analytical Benchmark Problems -/

/-- Corrected fourth-order 5-point centered negative-Laplacian finite-difference stencil on the
uniform grid with spacing `Δx = 1 / (N + 1)`, dividing by `12 * Δx^2` in each coordinate
direction. -/
def poissonFourthOrderStencil (N : ℕ) (u_fd : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (u_fd (i - 2) j - 16 * u_fd (i - 1) j + 30 * u_fd i j -
      16 * u_fd (i + 1) j + u_fd (i + 2) j) / (12 * (poissonGridStep N) ^ 2) +
  (u_fd i (j - 2) - 16 * u_fd i (j - 1) + 30 * u_fd i j -
      16 * u_fd i (j + 1) + u_fd i (j + 2)) / (12 * (poissonGridStep N) ^ 2)

@[simp]
theorem poissonFourthOrderStencil_apply (N : ℕ) (u_fd : ℕ → ℕ → ℝ) (i j : ℕ) :
    poissonFourthOrderStencil N u_fd i j =
      (u_fd (i - 2) j - 16 * u_fd (i - 1) j + 30 * u_fd i j -
          16 * u_fd (i + 1) j + u_fd (i + 2) j) / (12 * (poissonGridStep N) ^ 2) +
      (u_fd i (j - 2) - 16 * u_fd i (j - 1) + 30 * u_fd i j -
          16 * u_fd i (j + 1) + u_fd i (j + 2)) / (12 * (poissonGridStep N) ^ 2) := by rfl

theorem laplacian2D_sq_coord (x : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D (fun y ↦ (y 0) ^ 2) x = 2 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2) = fun y ↦ (p0 y) ^ 2 := rfl
  have hd0 : (fun y ↦ fderiv ℝ (fun z ↦ (p0 z) ^ 2) y (basisVec2D 0)) = fun y ↦ 2 * p0 y := by
    ext y; rw [((p0.hasFDerivAt (x := y)).pow 2).fderiv]; simp [p0, basisVec2D]
  have hd1 : (fun y ↦ fderiv ℝ (fun z ↦ (p0 z) ^ 2) y (basisVec2D 1)) = fun _ ↦ 0 := by
    ext y; rw [((p0.hasFDerivAt (x := y)).pow 2).fderiv]; simp [p0, basisVec2D]
  rw [heq, laplacian2D_apply, Fin.sum_univ_two, hd0, hd1, (p0.hasFDerivAt.const_mul 2).fderiv]
  simp [p0, basisVec2D]

/-- Exact consistency of `poissonFourthOrderStencil` on the quadratic polynomial
`u(x_1, x_2) = x_1^2` (`-Δu = -2`) at all interior grid indices `2 ≤ i`. -/
theorem poissonFourthOrderStencil_sq_coord (N : ℕ) {i j : ℕ} (hi : 2 ≤ i) :
    poissonFourthOrderStencil N (fun a b ↦ (poissonGridPoint N a b 0) ^ 2) i j = -2 := by
  have hi2 : ((i - 2 : ℕ) : ℝ) = (i : ℝ) - 2 := by rw [Nat.cast_sub hi]; norm_num
  have hi1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ i)]; norm_num
  have hden : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [poissonFourthOrderStencil_apply, poissonGridStep_apply]
  simp only [poissonGridPoint_zero, hi2, hi1, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  field_simp [hden]; ring

/-- Real-carrier counterexample showing that omitting the factor `12` from the denominator of the
fourth-order 5-point difference formula yields `-24 ≠ -2 = -Δ(x_1^2)` at every interior grid node
`2 ≤ i`. -/
theorem poissonStencil_uncorrected_sq_coord_ne (N : ℕ) {i j : ℕ} (hi : 2 ≤ i) :
    let u_sq : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
    let u_fd : ℕ → ℕ → ℝ := fun a b ↦ u_sq (poissonGridPoint N a b)
    (u_fd (i - 2) j - 16 * u_fd (i - 1) j + 30 * u_fd i j -
        16 * u_fd (i + 1) j + u_fd (i + 2) j) / (poissonGridStep N) ^ 2 +
      (u_fd i (j - 2) - 16 * u_fd i (j - 1) + 30 * u_fd i j -
        16 * u_fd i (j + 1) + u_fd i (j + 2)) / (poissonGridStep N) ^ 2 = -24 ∧
    -laplacian2D u_sq (poissonGridPoint N i j) = -2 := by
  intro u_sq u_fd
  have h12 :
      (u_fd (i - 2) j - 16 * u_fd (i - 1) j + 30 * u_fd i j -
          16 * u_fd (i + 1) j + u_fd (i + 2) j) / (poissonGridStep N) ^ 2 +
        (u_fd i (j - 2) - 16 * u_fd i (j - 1) + 30 * u_fd i j -
          16 * u_fd i (j + 1) + u_fd i (j + 2)) / (poissonGridStep N) ^ 2 =
      12 * poissonFourthOrderStencil N u_fd i j := by
    rw [poissonFourthOrderStencil_apply]; ring
  refine ⟨?_, by rw [laplacian2D_sq_coord]⟩
  rw [h12, poissonFourthOrderStencil_sq_coord N hi]; norm_num

private lemma directional_fivePoint_taylor_bound {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (k : Fin 2) {h_step M₆ : ℝ}
    (hh : 0 < h_step)
    (hcd : ∀ s ∈ Set.Icc (-2 : ℝ) 2, ContDiffAt ℝ 6 u (x + (s * h_step) • basisVec2D k))
    (hbd : ∀ s ∈ Set.Icc (-2 : ℝ) 2,
      ‖iteratedFDeriv ℝ 6 u (x + (s * h_step) • basisVec2D k)‖ ≤ M₆) :
    |(u (x + (-2 * h_step) • basisVec2D k) - 16 * u (x + (-1 * h_step) • basisVec2D k) +
        30 * u x - 16 * u (x + (1 * h_step) • basisVec2D k) +
        u (x + (2 * h_step) • basisVec2D k)) / (12 * h_step ^ 2) -
      (-iteratedFDeriv ℝ 2 u x (fun _ ↦ basisVec2D k))| ≤
      (1 / 9) * M₆ * h_step ^ 4 := by
  let v : EuclideanSpace ℝ (Fin 2) := h_step • basisVec2D k
  have hv_norm : ‖v‖ = h_step := by
    dsimp [v]; rw [norm_smul, Real.norm_of_nonneg hh.le, norm_basisVec2D, mul_one]
  let D : ℕ → ℝ := fun p ↦ iteratedFDeriv ℝ p u x (fun _ ↦ v)
  let R : ℝ → ℝ := fun m ↦
    ∫ t in (0 : ℝ)..1, (1 - t) ^ 5 • iteratedFDeriv ℝ 6 u (x + t • (m • v)) (fun _ ↦ m • v)
  have htaylor : ∀ m : ℝ, |m| ≤ 2 →
      u (x + (m * h_step) • basisVec2D k) =
        u x + m * D 1 + (1 / 2) * m ^ 2 * D 2 + (1 / 6) * m ^ 3 * D 3 +
          (1 / 24) * m ^ 4 * D 4 + (1 / 120) * m ^ 5 * D 5 + (1 / 120) * R m ∧
        |R m| ≤ M₆ * |m| ^ 6 * h_step ^ 6 := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := abs_le.mp hm
    have htm_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, t * m ∈ Set.Icc (-2 : ℝ) 2 :=
      fun t ⟨ht0, ht1⟩ ↦ ⟨by nlinarith, by nlinarith⟩
    have hpt : ∀ t : ℝ, x + t • (m • v) = x + ((t * m) * h_step) • basisVec2D k := fun t ↦ by
      dsimp [v]; rw [smul_smul, smul_smul, mul_assoc]
    have hexp := map_add_eq_sum_add_integral_iteratedFDeriv (n := 5) (f := u) (x := x)
      (y := m • v) fun t ht ↦ by
      have h6 : ContDiffAt ℝ ((5 : ℕ) + 1) u (x + ((t * m) * h_step) • basisVec2D k) :=
        hcd (t * m) (htm_mem t ht)
      rwa [hpt t]
    have hmult : ∀ p : ℕ,
        iteratedFDeriv ℝ p u x (fun _ : Fin p ↦ m • v) = m ^ p * D p := fun p ↦ by
      simpa [D, Finset.prod_const, Finset.card_fin] using
        (iteratedFDeriv ℝ p u x).map_smul_univ (fun _ : Fin p ↦ m) (fun _ : Fin p ↦ v)
    have hD0 : D 0 = u x := iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := u) (x := x) (m := fun _ ↦ v)
    have hxmv : x + (m * h_step) • basisVec2D k = x + m • v := by dsimp [v]; rw [smul_smul]
    constructor
    · rw [hxmv, hexp]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        hmult, hD0, smul_eq_mul, Nat.factorial]
      dsimp [R]; norm_num; ring
    · have hnorm_R := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := M₆ * |m| ^ 6 * h_step ^ 6)
        (f := fun t ↦ (1 - t) ^ 5 • iteratedFDeriv ℝ 6 u (x + t • (m • v)) (fun _ ↦ m • v))
        fun t ht ↦ by
          rw [Set.uIoc_of_le zero_le_one] at ht
          have ht0 : 0 < t := ht.1
          have ht1 : t ≤ 1 := ht.2
          have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1⟩
          have h1t : (1 - t) ^ 5 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          have hop : ‖iteratedFDeriv ℝ 6 u (x + t • (m • v)) (fun _ : Fin 6 ↦ m • v)‖ ≤
              M₆ * |m| ^ 6 * h_step ^ 6 := by
            refine ((iteratedFDeriv ℝ 6 u _).le_opNorm _).trans ?_
            rw [Finset.prod_const, Finset.card_fin, norm_smul, Real.norm_eq_abs, hv_norm, hpt t]
            calc ‖iteratedFDeriv ℝ 6 u (x + ((t * m) * h_step) • basisVec2D k)‖ *
                  (|m| * h_step) ^ 6
                ≤ M₆ * (|m| * h_step) ^ 6 :=
                  mul_le_mul_of_nonneg_right (hbd (t * m) (htm_mem t ht_icc)) (by positivity)
              _ = M₆ * |m| ^ 6 * h_step ^ 6 := by ring
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) 5)]
          nlinarith [norm_nonneg (iteratedFDeriv ℝ 6 u (x + t • (m • v)) (fun _ ↦ m • v))]
      simpa [R, Real.norm_eq_abs] using hnorm_R
  obtain ⟨he_m2, hb_m2⟩ := htaylor (-2) (by norm_num)
  obtain ⟨he_m1, hb_m1⟩ := htaylor (-1) (by norm_num)
  obtain ⟨he_p1, hb_p1⟩ := htaylor 1 (by norm_num)
  obtain ⟨he_p2, hb_p2⟩ := htaylor 2 (by norm_num)
  have hD2 : D 2 = h_step ^ 2 * iteratedFDeriv ℝ 2 u x (fun _ ↦ basisVec2D k) := by
    simpa [D, v, Finset.prod_const, Finset.card_fin] using
      (iteratedFDeriv ℝ 2 u x).map_smul_univ (fun _ : Fin 2 ↦ h_step)
        (fun _ : Fin 2 ↦ basisVec2D k)
  have halg :
      (u (x + (-2 * h_step) • basisVec2D k) - 16 * u (x + (-1 * h_step) • basisVec2D k) +
        30 * u x - 16 * u (x + (1 * h_step) • basisVec2D k) +
        u (x + (2 * h_step) • basisVec2D k)) / (12 * h_step ^ 2) -
      (-iteratedFDeriv ℝ 2 u x (fun _ ↦ basisVec2D k)) =
      (R (-2) - 16 * R (-1) - 16 * R 1 + R 2) / (1440 * h_step ^ 2) := by
    rw [he_m2, he_m1, he_p1, he_p2, hD2]; field_simp [hh.ne']; ring
  have hnum : |R (-2) - 16 * R (-1) - 16 * R 1 + R 2| ≤ 160 * M₆ * h_step ^ 6 := by
    have htri : |R (-2) - 16 * R (-1) - 16 * R 1 + R 2| ≤
        |R (-2)| + 16 * |R (-1)| + 16 * |R 1| + |R 2| := by
      have h1 := abs_add_le (R (-2) - 16 * R (-1) - 16 * R 1) (R 2)
      have h2 := abs_sub (R (-2) - 16 * R (-1)) (16 * R 1)
      have h3 := abs_sub (R (-2)) (16 * R (-1))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)] at h2 h3
      linarith
    norm_num at hb_m2 hb_m1 hb_p1 hb_p2; linarith
  rw [halg, abs_div, abs_of_pos (by positivity : 0 < 1440 * h_step ^ 2)]
  calc |R (-2) - 16 * R (-1) - 16 * R 1 + R 2| / (1440 * h_step ^ 2)
      ≤ (160 * M₆ * h_step ^ 6) / (1440 * h_step ^ 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (1 / 9) * M₆ * h_step ^ 4 := by field_simp [hh.ne']; ring

/-- Fourth-order Taylor consistency of `poissonFourthOrderStencil` on `C^6` functions: if `u` is
`C^6` on `[0, 1]^2` with `‖D^6 u(x)‖ ≤ M₆` on `[0, 1]^2`, then at every interior grid node
`1 < i < N`, `1 < j < N`, the truncation error against `-Δu(x_{1,i}, x_{2,j})` is at most
`(2 / 9) * M₆ * (1 / (N + 1))^4`. -/
theorem poissonFourthOrderStencil_consistency_c6 {u : EuclideanSpace ℝ (Fin 2) → ℝ} {M₆ : ℝ}
    (hu : ∀ x ∈ closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))), ContDiffAt ℝ 6 u x)
    (hbd : ∀ x ∈ closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
      ‖iteratedFDeriv ℝ 6 u x‖ ≤ M₆)
    (N : ℕ) {i j : ℕ} (hi1 : 1 < i) (hiN : i < N) (hj1 : 1 < j) (hjN : j < N) :
    |poissonFourthOrderStencil N (fun a b ↦ u (poissonGridPoint N a b)) i j -
        (-laplacian2D u (poissonGridPoint N i j))| ≤
      (2 / 9) * M₆ * (poissonGridStep N) ^ 4 := by
  let x := poissonGridPoint N i j
  let h := poissonGridStep N
  have hh : 0 < h := poissonGridStep_pos N
  have hden : 0 < (N : ℝ) + 1 := by positivity
  have hmem0 : ∀ s ∈ Set.Icc (-2 : ℝ) 2,
      x + (s * h) • basisVec2D 0 ∈ closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro s ⟨hs1, hs2⟩
    rw [mem_closure_unitSquare_iff, Fin.forall_fin_two]
    have hi_lo : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    have hi_hi : (i : ℝ) + 2 ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : i + 2 ≤ N + 1)
    have hj_hi : (j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : j ≤ N + 1)
    have h0_eq : (x + (s * h) • basisVec2D 0) 0 = ((i : ℝ) + s) / ((N : ℝ) + 1) := by
      simp only [x, h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, poissonGridPoint_zero,
        poissonGridStep_apply, basisVec2D_apply, Pi.single_eq_same]
      field_simp [hden.ne']
    have h1_eq : (x + (s * h) • basisVec2D 0) 1 = (j : ℝ) / ((N : ℝ) + 1) := by
      simp [x, basisVec2D_apply]
    rw [h0_eq, h1_eq]
    exact ⟨⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩,
      ⟨by positivity, (div_le_one hden).mpr hj_hi⟩⟩
  have hmem1 : ∀ s ∈ Set.Icc (-2 : ℝ) 2,
      x + (s * h) • basisVec2D 1 ∈ closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro s ⟨hs1, hs2⟩
    rw [mem_closure_unitSquare_iff, Fin.forall_fin_two]
    have hj_lo : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hj_hi : (j : ℝ) + 2 ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : j + 2 ≤ N + 1)
    have hi_hi : (i : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : i ≤ N + 1)
    have h0_eq : (x + (s * h) • basisVec2D 1) 0 = (i : ℝ) / ((N : ℝ) + 1) := by
      simp [x, basisVec2D_apply]
    have h1_eq : (x + (s * h) • basisVec2D 1) 1 = ((j : ℝ) + s) / ((N : ℝ) + 1) := by
      simp only [x, h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, poissonGridPoint_one,
        poissonGridStep_apply, basisVec2D_apply, Pi.single_eq_same]
      field_simp [hden.ne']
    rw [h0_eq, h1_eq]
    exact ⟨⟨by positivity, (div_le_one hden).mpr hi_hi⟩,
      ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩⟩
  have hshift0 : ∀ (a : ℕ) (m : ℝ), (a : ℝ) = (i : ℝ) + m →
      poissonGridPoint N a j = x + (m * h) • basisVec2D 0 := fun a m ham ↦
    PiLp.ext (Fin.forall_fin_two.mpr
      ⟨by simp only [x, h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, poissonGridPoint_zero,
            poissonGridStep_apply, basisVec2D_apply, Pi.single_eq_same, ham]
          field_simp [hden.ne'],
       by simp [x, basisVec2D_apply]⟩)
  have hshift1 : ∀ (b : ℕ) (m : ℝ), (b : ℝ) = (j : ℝ) + m →
      poissonGridPoint N i b = x + (m * h) • basisVec2D 1 := fun b m hbm ↦
    PiLp.ext (Fin.forall_fin_two.mpr
      ⟨by simp [x, basisVec2D_apply],
       by simp only [x, h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, poissonGridPoint_one,
            poissonGridStep_apply, basisVec2D_apply, Pi.single_eq_same, hbm]
          field_simp [hden.ne']⟩)
  have hb0 := directional_fivePoint_taylor_bound (u := u) (x := x) 0 hh
    (fun s hs ↦ hu _ (hmem0 s hs)) (fun s hs ↦ hbd _ (hmem0 s hs))
  have hb1 := directional_fivePoint_taylor_bound (u := u) (x := x) 1 hh
    (fun s hs ↦ hu _ (hmem1 s hs)) (fun s hs ↦ hbd _ (hmem1 s hs))
  have hcd2 : ContDiffAt ℝ 2 u x :=
    (hu x (poissonGridPoint_mem_closure (by omega) (by omega))).of_le (by decide)
  rw [poissonFourthOrderStencil_apply,
    hshift0 (i - 2) (-2) (by rw [Nat.cast_sub (by omega : 2 ≤ i)]; ring),
    hshift0 (i - 1) (-1) (by rw [Nat.cast_sub (by omega : 1 ≤ i)]; ring),
    hshift0 (i + 1) 1 (by push_cast; ring),
    hshift0 (i + 2) 2 (by push_cast; ring),
    hshift1 (j - 2) (-2) (by rw [Nat.cast_sub (by omega : 2 ≤ j)]; ring),
    hshift1 (j - 1) (-1) (by rw [Nat.cast_sub (by omega : 1 ≤ j)]; ring),
    hshift1 (j + 1) 1 (by push_cast; ring),
    hshift1 (j + 2) 2 (by push_cast; ring),
    laplacian2D_eq_sum_iteratedFDeriv hcd2, Fin.sum_univ_two]
  dsimp only [x, h] at hb0 hb1 ⊢
  set S0 := (u (poissonGridPoint N i j + (-2 * poissonGridStep N) • basisVec2D 0) -
      16 * u (poissonGridPoint N i j + (-1 * poissonGridStep N) • basisVec2D 0) +
      30 * u (poissonGridPoint N i j) -
      16 * u (poissonGridPoint N i j + (1 * poissonGridStep N) • basisVec2D 0) +
      u (poissonGridPoint N i j + (2 * poissonGridStep N) • basisVec2D 0)) /
      (12 * poissonGridStep N ^ 2)
  set S1 := (u (poissonGridPoint N i j + (-2 * poissonGridStep N) • basisVec2D 1) -
      16 * u (poissonGridPoint N i j + (-1 * poissonGridStep N) • basisVec2D 1) +
      30 * u (poissonGridPoint N i j) -
      16 * u (poissonGridPoint N i j + (1 * poissonGridStep N) • basisVec2D 1) +
      u (poissonGridPoint N i j + (2 * poissonGridStep N) • basisVec2D 1)) /
      (12 * poissonGridStep N ^ 2)
  set D0 := iteratedFDeriv ℝ 2 u (poissonGridPoint N i j) (fun _ ↦ basisVec2D 0)
  set D1 := iteratedFDeriv ℝ 2 u (poissonGridPoint N i j) (fun _ ↦ basisVec2D 1)
  have hsplit : (S0 + S1) - -(D0 + D1) = (S0 - (-D0)) + (S1 - (-D1)) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- Oscillatory exact test solution `u(x_1, x_2) = sin(8π x_1) sin(8π x_2)` on `(0, 1)^2`. -/
def poissonEx1Sol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (8 * Real.pi * x 0) * Real.sin (8 * Real.pi * x 1)

@[simp]
theorem poissonEx1Sol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    poissonEx1Sol x = Real.sin (8 * Real.pi * x 0) * Real.sin (8 * Real.pi * x 1) := by rfl

/-- Poisson right-hand side `f(x_1, x_2) = 128 π^2 sin(8π x_1) sin(8π x_2)` associated with
`poissonEx1Sol`. -/
def poissonEx1Source (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  128 * Real.pi ^ 2 * poissonEx1Sol x

@[simp]
theorem poissonEx1Source_apply (x : EuclideanSpace ℝ (Fin 2)) :
    poissonEx1Source x = 128 * Real.pi ^ 2 * poissonEx1Sol x := by rfl

theorem contDiff_poissonEx1Sol : ContDiff ℝ (⊤ : ℕ∞) poissonEx1Sol := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have heq : poissonEx1Sol =
      fun x ↦ Real.sin (8 * Real.pi * p0 x) * Real.sin (8 * Real.pi * p1 x) := by
    ext x; simp [poissonEx1Sol_apply, p0, p1]
  rw [heq]; fun_prop

theorem laplacian2D_poissonEx1Sol (x : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D poissonEx1Sol x = -128 * Real.pi ^ 2 * poissonEx1Sol x := by
  let p : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun k ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k
  let freq : ℝ := 8 * Real.pi
  let s : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun k z ↦ Real.sin (freq * p k z)
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun k z ↦ Real.cos (freq * p k z)
  have hsin : ∀ (k : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (s k) (Real.cos (freq * p k y) • (freq • p k)) y :=
    fun k y ↦ ((p k).hasFDerivAt.const_mul freq).sin
  have hcos : ∀ (k : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (c k) (-Real.sin (freq * p k y) • (freq • p k)) y :=
    fun k y ↦ ((p k).hasFDerivAt.const_mul freq).cos
  have hsol : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt poissonEx1Sol
        (s 0 y • (Real.cos (freq * p 1 y) • (freq • p 1)) +
          s 1 y • (Real.cos (freq * p 0 y) • (freq • p 0))) y := by
    intro y
    have heq : poissonEx1Sol = s 0 * s 1 := by ext z; simp [poissonEx1Sol_apply, s, freq, p]
    rw [heq]; exact (hsin 0 y).mul (hsin 1 y)
  have hd0 : (fun y ↦ fderiv ℝ poissonEx1Sol y (basisVec2D 0)) =
      fun y ↦ freq * ((c 0 * s 1) y) := by
    ext y; rw [(hsol y).fderiv]; simp [s, c, p, basisVec2D]; ring
  have hd1 : (fun y ↦ fderiv ℝ poissonEx1Sol y (basisVec2D 1)) =
      fun y ↦ freq * ((s 0 * c 1) y) := by
    ext y; rw [(hsol y).fderiv]; simp [s, c, p, basisVec2D]; ring
  have hdd0 : fderiv ℝ (fun y ↦ fderiv ℝ poissonEx1Sol y (basisVec2D 0)) x (basisVec2D 0) =
      -(freq ^ 2) * poissonEx1Sol x := by
    rw [hd0, (((hcos 0 x).mul (hsin 1 x)).const_mul freq).fderiv]
    simp [s, c, p, basisVec2D, poissonEx1Sol_apply, freq]; ring
  have hdd1 : fderiv ℝ (fun y ↦ fderiv ℝ poissonEx1Sol y (basisVec2D 1)) x (basisVec2D 1) =
      -(freq ^ 2) * poissonEx1Sol x := by
    rw [hd1, (((hsin 0 x).mul (hcos 1 x)).const_mul freq).fderiv]
    simp [s, c, p, basisVec2D, poissonEx1Sol_apply, freq]; ring
  rw [laplacian2D_apply, Fin.sum_univ_two, hdd0, hdd1]; dsimp [freq]; ring

theorem poissonEx1Sol_frontier_eq_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :
    poissonEx1Sol x = 0 := by
  rw [mem_frontier_unitSquare_iff, Fin.forall_fin_two, Fin.forall_fin_two] at hx
  obtain ⟨⟨⟨h0_lo, h0_hi⟩, ⟨h1_lo, h1_hi⟩⟩, hnot⟩ := hx
  have hbdy : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 := by
    by_contra h; push Not at h
    exact hnot ⟨⟨lt_of_le_of_ne h0_lo h.1.symm, lt_of_le_of_ne h0_hi h.2.1⟩,
      ⟨lt_of_le_of_ne h1_lo h.2.2.1.symm, lt_of_le_of_ne h1_hi h.2.2.2⟩⟩
  have h8pi : Real.sin (8 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 8
  rw [poissonEx1Sol_apply]
  rcases hbdy with h | h | h | h <;> simp [h, h8pi]

/-- `poissonEx1Sol` solves the homogeneous Dirichlet Poisson problem on `(0, 1)^2` with source
`poissonEx1Source`. -/
theorem isPoissonSolution_poissonEx1Sol :
    IsPoissonSolution poissonEx1Sol poissonEx1Source 0 := by
  rw [isPoissonSolution_iff]
  refine ⟨contDiff_poissonEx1Sol.continuous.continuousOn,
    (contDiff_poissonEx1Sol.of_le (by simp)).contDiffOn,
    fun x _ ↦ ?_, fun x hx ↦ poissonEx1Sol_frontier_eq_zero hx⟩
  rw [laplacian2D_poissonEx1Sol, poissonEx1Source_apply]; ring

/-- Canonical Sobolev `W^{m, 2}((0, 1)^2)` element associated with `poissonEx1Sol` for every
regularity order `m : ℕ`. -/
def poissonEx1Wkp (m : ℕ) : TauCeti.Wkp volume unitSquare 2 m :=
  FiniteElement.smoothToWkp unitSquare (FiniteElement.isBounded_openBox 0 1) m
    poissonEx1Sol contDiff_poissonEx1Sol

theorem value_poissonEx1Wkp_ae (m : ℕ) :
    (TauCeti.Wkp.value m (poissonEx1Wkp m) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
        poissonEx1Sol :=
  FiniteElement.value_smoothToWkp_ae unitSquare (FiniteElement.isBounded_openBox 0 1) m
    poissonEx1Sol contDiff_poissonEx1Sol

/-- Steep-gradient radial test function
`u(x_1, x_2) = arctan(25 * (√(x_1^2 + x_2^2) - 1 / 2))`. -/
def poissonEx2Sol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arctan (25 * (√((x 0) ^ 2 + (x 1) ^ 2) - 1 / 2))

@[simp]
theorem poissonEx2Sol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    poissonEx2Sol x = Real.arctan (25 * (√((x 0) ^ 2 + (x 1) ^ 2) - 1 / 2)) := by rfl

theorem continuous_poissonEx2Sol : Continuous poissonEx2Sol := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have heq : poissonEx2Sol =
      fun x ↦ Real.arctan (25 * (√((p0 x) ^ 2 + (p1 x) ^ 2) - 1 / 2)) := by
    ext x; simp [poissonEx2Sol_apply, p0, p1]
  rw [heq]
  exact Real.continuous_arctan.comp (continuous_const.mul
    ((Real.continuous_sqrt.comp ((p0.continuous.pow 2).add (p1.continuous.pow 2))).sub
      continuous_const))

theorem continuousOn_poissonEx2Sol_closure :
    ContinuousOn poissonEx2Sol (closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :=
  continuous_poissonEx2Sol.continuousOn

theorem contDiffOn_poissonEx2Sol_unitSquare :
    ContDiffOn ℝ (⊤ : ℕ∞) poissonEx2Sol (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  change x ∈ unitSquare at hx
  rw [mem_unitSquare_iff, Fin.forall_fin_two] at hx
  have hpos : (x 0) ^ 2 + (x 1) ^ 2 ≠ 0 := by
    have h0 : 0 < (x 0) ^ 2 := sq_pos_of_pos hx.1.1
    have h1 : 0 < (x 1) ^ 2 := sq_pos_of_pos hx.2.1
    linarith
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have heq : poissonEx2Sol =
      fun y ↦ Real.arctan (25 * (√((p0 y) ^ 2 + (p1 y) ^ 2) - 1 / 2)) := by
    ext y; simp [poissonEx2Sol_apply, p0, p1]
  rw [heq]
  have hsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ (p0 y) ^ 2 + (p1 y) ^ 2) x :=
    ((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).contDiffAt
  have hrt : ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ √((p0 y) ^ 2 + (p1 y) ^ 2)) x :=
    (Real.contDiffAt_sqrt hpos).comp x hsq
  have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ 25 * (√((p0 y) ^ 2 + (p1 y) ^ 2) - 1 / 2)) x :=
    contDiffAt_const.mul (hrt.sub contDiffAt_const)
  exact (Real.contDiff_arctan.contDiffAt.comp x harg).contDiffWithinAt

/-- Checkerboard discontinuous diffusion coefficient `a(x_1, x_2)` on `(0, 1)^2`. -/
def poissonEx3Coeff (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if (x 0 ≤ 1 / 2 ∧ x 1 ≤ 1 / 2) ∨ (1 / 2 < x 0 ∧ 1 / 2 < x 1) then 1 / 2 else 10

@[simp]
theorem poissonEx3Coeff_apply (x : EuclideanSpace ℝ (Fin 2)) :
    poissonEx3Coeff x =
      if (x 0 ≤ 1 / 2 ∧ x 1 ≤ 1 / 2) ∨ (1 / 2 < x 0 ∧ 1 / 2 < x 1) then 1 / 2 else 10 := by rfl

theorem poissonEx3Coeff_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    1 / 2 ≤ poissonEx3Coeff x ∧ poissonEx3Coeff x ≤ 10 := by
  rw [poissonEx3Coeff_apply]; split_ifs <;> norm_num

/-! ### 6. Concrete Non-Vacuity Witnesses -/

private lemma ae_zero_false_of_continuous_ne_zero {F : Type*} [NormedAddCommGroup F]
    (f : EuclideanSpace ℝ (Fin 2) → F) (hf : Continuous f)
    {U : Opens (EuclideanSpace ℝ (Fin 2))} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ U) (hne : f x₀ ≠ 0)
    (hae : f =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))] 0) : False := by
  have hpos := (U.isOpen.inter (isOpen_ne.preimage hf)).measure_pos volume ⟨x₀, hx₀, hne⟩
  have hae' : ∀ᵐ x ∂volume.restrict (U : Set _), f x = 0 := hae
  rw [ae_restrict_iff' U.isOpen.measurableSet] at hae'
  exact hpos.ne' (by simpa [ae_iff, not_imp, Set.inter_def] using hae')

private lemma poissonFDInterp_ne_zero_of_node_ne_zero {N K r : ℕ} (hK : 1 ≤ K) (hr : 1 ≤ r)
    (hdiv : N + 1 = r * K) {u_fd : ℕ → ℕ → ℝ} (i j : Fin (r * K + 1))
    (hne : u_fd i.1 j.1 ≠ 0) :
    poissonFDInterp K r hK hr u_fd ≠ 0 := fun huh0 ↦ by
  have hcont : Continuous (poissonFDInterpFun K r u_fd) :=
    (FiniteElement.exists_lipschitzWith_tensorLagrangeFun unitSquare_side_lt (fun _ ↦ hK) hr _
      |>.choose_spec.continuous)
  have hv := value_poissonFDInterp_ae K r hK hr u_fd
  rw [← TauCeti.Wkp.valueL_apply (mu := volume) (Omega := unitSquare) (p := 2) 1,
    huh0, map_zero] at hv
  have hae0 : poissonFDInterpFun K r u_fd
      =ᵐ[volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] 0 :=
    hv.symm.trans (Lp.coeFn_zero _ _ _)
  have hsub : (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (poissonFDInterpFun K r u_fd) ⁻¹' {0} := fun x hx ↦ by
    by_contra hnx
    exact ae_zero_false_of_continuous_ne_zero _ hcont hx hnx hae0
  have hmem := poissonGridPoint_mem_closure (N := N) (i := i.1) (j := j.1)
    (by omega) (by omega)
  have h0 : poissonFDInterpFun K r u_fd (poissonGridPoint N i.1 j.1) = 0 :=
    closure_minimal hsub (isClosed_singleton.preimage hcont) hmem
  rw [poissonFDInterpFun_gridPoint hK hr hdiv u_fd i j] at h0
  exact hne h0

/-- Concrete non-vacuity witness on `(0, 1)^2` for `N = 3, r = 1, K = 4` (`h = 1 / 4`):
constructs a genuine harmonic Dirichlet Poisson solution `u_fn(x) = x_1` (`u ∈ H^2(Ω)`), a
second-order FD approximation `u_fd` matching exact Dirichlet boundary values with interior nodal
perturbation `(1 / (N + 1))^2 = 1 / 16` at `(1, 1)`, and recovered gradient `G_h = ∇u` such that
`u_h ≠ 0`, `0 < gradientErrorNorm`, `0 < poissonGlobalIndicator`, the cellwise sum-of-squares
identity holds across all `4 × 4` cells, and `poisson_convergence_bounds_of_dirichlet_bc`
holds. -/
theorem exists_poisson_convergence_and_indicator_witness :
    let N : ℕ := 3
    let r : ℕ := 1
    let K : ℕ := 4
    let hK : 1 ≤ K := by decide
    let hr : 1 ≤ r := le_rfl
    let u_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    ∃ (u : TauCeti.Wkp volume unitSquare 2 2)
      (u_fd : ℕ → ℕ → ℝ)
      (G_h : Lp (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
      (C : ℝ),
      0 < C ∧
      IsPoissonSolution u_fn 0 u_fn ∧
      poissonFDInterp K r hK hr u_fd ≠ 0 ∧
      0 < FiniteElement.gradientErrorNorm unitSquare
            (FiniteElement.lowerOrderN unitSquare (Nat.le_add_left 1 1) u)
            (poissonFDInterp K r hK hr u_fd) ∧
      0 < poissonGlobalIndicator G_h (poissonFDInterp K r hK hr u_fd) ∧
      poissonGlobalIndicator G_h (poissonFDInterp K r hK hr u_fd) ^ 2 =
        ∑ i : Fin K, ∑ j : Fin K,
          poissonLocalIndicator K i j G_h (poissonFDInterp K r hK hr u_fd) ^ 2 ∧
      FiniteElement.gradientErrorNorm unitSquare
          (FiniteElement.lowerOrderN unitSquare (Nat.le_add_left 1 1) u)
          (poissonFDInterp K r hK hr u_fd) ≤
        C * (poissonMeshSize N r) ^ r := by
  intro N r K hK hr u_fn
  let q1 : FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ 1) :=
    ⟨FiniteElement.monomialFun ![1, 0],
      FiniteElement.monomialFun_mem_coordPolySubmodule fun k ↦ by fin_cases k <;> decide⟩
  let q2 : FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ 2) :=
    ⟨q1.1, FiniteElement.totalDegreePolySubmodule_le_coordPolySubmodule (fun _ ↦ by decide)
      (FiniteElement.monomialFun_mem_totalDegreePolySubmodule (d := 1) (α := ![1, 0])
        (by decide))⟩
  have hq1_eq : q1.1 = u_fn := by
    ext x; simp [q1, u_fn, FiniteElement.monomialFun_def, Fin.prod_univ_two]
  let u : TauCeti.Wkp volume unitSquare 2 2 :=
    FiniteElement.polyToWkp unitSquare (FiniteElement.isBounded_openBox 0 1) 2 q2
  let u1 : TauCeti.Wkp volume unitSquare 2 1 :=
    FiniteElement.lowerOrderN unitSquare (Nat.le_add_left 1 1) u
  let u_fd : ℕ → ℕ → ℝ := fun i j ↦
    poissonGridPoint N i j 0 + if i = 1 ∧ j = 1 then (1 / 16 : ℝ) else 0
  let u_h := poissonFDInterp K r hK hr u_fd
  let G_h := TauCeti.Wkp.iteratedGradient 0 u1
  have hpde : IsPoissonSolution u_fn 0 u_fn := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
    have hu_p0 : u_fn = p0 := by ext x; simp [u_fn, p0]
    rw [isPoissonSolution_iff, hu_p0]
    refine ⟨p0.continuous.continuousOn, p0.contDiff.contDiffOn, fun x _ ↦ ?_, fun _ _ ↦ rfl⟩
    have hf0 : ∀ k : Fin 2,
        (fun y ↦ fderiv ℝ p0 y (basisVec2D k)) = fun _ ↦ p0 (basisVec2D k) :=
      fun k ↦ by ext y; rw [p0.fderiv]
    rw [laplacian2D_apply, Fin.sum_univ_two, hf0 0, hf0 1]; simp
  have hu_ae : (TauCeti.Wkp.value 2 u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] u_fn :=
    (FiniteElement.value_polyToWkp_ae unitSquare (FiniteElement.isBounded_openBox 0 1) 2 q2).trans
      (Filter.EventuallyEq.of_eq hq1_eq)
  obtain ⟨C, hC, hconv⟩ :=
    poisson_convergence_bounds_of_dirichlet_bc hr u u_fn 0 u_fn hpde hu_ae (C₁ := 1) zero_lt_one
  have hbc : ∀ i ≤ N + 1, ∀ j ≤ N + 1, (i = 0 ∨ i = N + 1 ∨ j = 0 ∨ j = N + 1) →
      u_fd i j = u_fn (poissonGridPoint N i j) := by
    intro i _ j _ hb
    have hne : ¬ (i = 1 ∧ j = 1) := by rcases hb with rfl | rfl | rfl | rfl <;> simp [N]
    simp [u_fd, u_fn, hne]
  have hint : ∀ i, 1 ≤ i → i ≤ N → ∀ j, 1 ≤ j → j ≤ N →
      |u_fd i j - u_fn (poissonGridPoint N i j)| ≤ 1 * (poissonGridStep N) ^ 2 := by
    intro i _ _ j _ _; dsimp [u_fd, u_fn, N]; split_ifs <;> norm_num [poissonGridStep_apply]
  have hbound := hconv hK (by decide : N + 1 = r * K) u_fd hbc hint
  have hu1_eq : u1 = poissonExactInterp K r hK hr u_fn := by
    have hlow :
        u1 = FiniteElement.polyToWkp unitSquare (FiniteElement.isBounded_openBox 0 1) 1 q1 := by
      apply TauCeti.Wkp.ext 1; apply Lp.ext
      rw [FiniteElement.value_lowerOrderN]
      exact (FiniteElement.value_polyToWkp_ae unitSquare
          (FiniteElement.isBounded_openBox 0 1) 2 q2).trans
        (FiniteElement.value_polyToWkp_ae unitSquare
          (FiniteElement.isBounded_openBox 0 1) 1 q1).symm
    rw [hlow, poissonExactInterp_def, ← hq1_eq,
      FiniteElement.tensorLagrangeToWkp_interp_eq_polyToWkp unitSquare_side_lt (fun _ ↦ hK) hr q1]
  have herr_pos : 0 < FiniteElement.gradientErrorNorm unitSquare u1 u_h := by
    refine lt_of_le_of_ne (FiniteElement.gradientErrorNorm_nonneg _ _ _) (Ne.symm fun h0 ↦ ?_)
    rw [FiniteElement.gradientErrorNorm_def] at h0
    let α : FiniteElement.CartesianCellIdx (fun _ : Fin 2 ↦ K) := fun _ ↦ (⟨0, by decide⟩ : Fin 4)
    let Q₀₀ := FiniteElement.meshCell (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) α
    let c_err : FiniteElement.CartesianNodeIdx (fun _ : Fin 2 ↦ K) r → ℝ :=
      fun ν ↦ if (ν 0).1 = 1 ∧ (ν 1).1 = 1 then -(1 / 16 : ℝ) else 0
    have herr_eq : u1 - u_h =
        FiniteElement.tensorLagrangeToWkp (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) r
          unitSquare_side_lt (fun _ ↦ hK) hr c_err := by
      dsimp only [u_h]
      rw [hu1_eq, poissonExactInterp_eq_poissonFDInterp hK hr (by decide : N + 1 = r * K) u_fn,
        poissonFDInterp_def, poissonFDInterp_def, ← map_sub]
      congr 1; ext ν; dsimp [u_fd, u_fn, c_err]; split_ifs <;> ring
    have hcell0 : FiniteElement.sobolevSeminorm Q₀₀ 1 1 le_rfl
        (TauCeti.Wkp.restrictL
          (FiniteElement.meshCell_le unitSquare_side_lt α) 1 (u1 - u_h)) = 0 :=
      le_antisymm
        ((FiniteElement.sobolevSeminorm_restrictL_le
          (FiniteElement.meshCell_le unitSquare_side_lt α) 1 1 le_rfl (u1 - u_h)).trans_eq h0)
        (FiniteElement.sobolevSeminorm_nonneg _ _ _ _ _)
    let p_cell := FiniteElement.cellCoordPoly 0 1 (fun _ ↦ K) r c_err α
    have hp_cd : ContDiff ℝ (⊤ : ℕ∞) p_cell.1 :=
      FiniteElement.contDiff_of_mem_coordPolySubmodule p_cell.2
    have hbndQ₀₀ : Bornology.IsBounded (Q₀₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
      dsimp only [Q₀₀]; rw [FiniteElement.meshCell_def]; exact FiniteElement.isBounded_openBox _ _
    have hrest :
        TauCeti.Wkp.restrictL (FiniteElement.meshCell_le unitSquare_side_lt α) 1 (u1 - u_h) =
          FiniteElement.polyToWkp Q₀₀ hbndQ₀₀ 1 p_cell := by
      rw [herr_eq]
      exact FiniteElement.restrictL_tensorLagrangeToWkp_eq_polyToWkp unitSquare_side_lt
        (fun _ ↦ hK) hr c_err α
    rw [hrest, FiniteElement.sobolevSeminorm_of_contDiffOn Q₀₀ 1 1 le_rfl _
      ((hp_cd.of_le (by simp)).contDiffOn)
      (FiniteElement.value_polyToWkp_ae Q₀₀ hbndQ₀₀ 1 p_cell)] at hcell0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 8, 1 / 8]
    have hx₀ : x₀ ∈ Q₀₀ := FiniteElement.mem_meshCell_iff.mpr fun k ↦ by
      fin_cases k <;>
        norm_num [x₀, FiniteElement.cellLower_apply, FiniteElement.cellUpper_apply,
          FiniteElement.coarseKnot1D_apply, K, α]
    have hcont1 : Continuous (iteratedFDeriv ℝ 1 p_cell.1) :=
      hp_cd.continuous_iteratedFDeriv (m := 1) (by simp)
    have hfin : IsFiniteMeasure (volume.restrict (Q₀₀ : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨by dsimp [Q₀₀]; rw [Measure.restrict_apply_univ, FiniteElement.meshCell_def]
          exact (FiniteElement.volume_openBox_ne_top _ _).lt_top⟩
    have hmem1 : MemLp (iteratedFDeriv ℝ 1 p_cell.1) 2 (volume.restrict (Q₀₀ : Set _)) := by
      obtain ⟨y₀, _, hy₀⟩ := hbndQ₀₀.isCompact_closure.exists_isMaxOn
        ⟨x₀, subset_closure hx₀⟩ hcont1.norm.continuousOn
      exact MemLp.of_bound hcont1.aestronglyMeasurable ‖iteratedFDeriv ℝ 1 p_cell.1 y₀‖
        ((ae_restrict_mem Q₀₀.isOpen.measurableSet).mono fun x hx ↦ hy₀ (subset_closure hx))
    have hae0 : iteratedFDeriv ℝ 1 p_cell.1 =ᵐ[volume.restrict (Q₀₀ : Set _)] 0 :=
      (eLpNorm_eq_zero_iff (p := 2) (by norm_num)).mp
        ((ENNReal.toReal_eq_zero_iff _).mp hcell0 |>.resolve_right hmem1.eLpNorm_ne_top)
    have hzero_on : ∀ x ∈ Q₀₀, fderiv ℝ p_cell.1 x = 0 := fun x hx ↦ by
      refine ContinuousLinearMap.ext fun w ↦ ?_
      have hi0 : iteratedFDeriv ℝ 1 p_cell.1 x = 0 := by
        by_contra hne
        exact ae_zero_false_of_continuous_ne_zero (iteratedFDeriv ℝ 1 p_cell.1) hcont1 hx hne hae0
      have h1 : iteratedFDeriv ℝ 1 p_cell.1 x (fun _ ↦ w) = 0 := by rw [hi0]; simp
      rwa [iteratedFDeriv_one_apply] at h1
    let diag : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ s • (basisVec2D 0 + basisVec2D 1)
    let φ : ℝ → ℝ := fun s ↦ p_cell.1 (diag s)
    have hφ_cont : Continuous φ :=
      hp_cd.continuous.comp (continuous_id.smul continuous_const)
    have hderiv0 : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 4), HasDerivAt φ 0 t := fun t ht ↦ by
      have hpt : diag t ∈ Q₀₀ := FiniteElement.mem_meshCell_iff.mpr fun k ↦ by
        fin_cases k <;>
          simpa [diag, basisVec2D, FiniteElement.cellLower_apply, FiniteElement.cellUpper_apply,
            FiniteElement.coarseKnot1D_apply, K, α] using ht
      have hp_at : HasFDerivAt p_cell.1 (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (diag t) := by
        rw [← hzero_on (diag t) hpt]; exact (hp_cd.differentiable (by simp) (diag t)).hasFDerivAt
      have hline : HasDerivAt diag (basisVec2D 0 + basisVec2D 1) t := by
        simpa [diag] using (hasDerivAt_id t).smul_const (basisVec2D 0 + basisVec2D 1)
      have htend : Filter.Tendsto (fun s ↦ ‖s - t‖⁻¹ * ‖φ s - φ t‖) (nhds t) (nhds 0) := by
        simpa [φ] using hasFDerivAt_iff_tendsto.mp (hp_at.comp t hline.hasFDerivAt)
      exact hasDerivAt_iff_hasFDerivAt.mpr (hasFDerivAt_iff_tendsto.mpr (by simpa using htend))
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ (0 : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 4) hφ_cont.continuousOn hderiv0
    have hhab : ∀ k : Fin 2,
        FiniteElement.cellLower (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) α k <
          FiniteElement.cellUpper (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) α k := fun k ↦ by
      fin_cases k <;>
        norm_num [FiniteElement.cellLower_apply, FiniteElement.cellUpper_apply,
          FiniteElement.coarseKnot1D_apply, K, α]
    have hcl_Q : closure (Q₀₀ : Set (EuclideanSpace ℝ (Fin 2))) =
        {x | ∀ k : Fin 2, x k ∈ Set.Icc
          (FiniteElement.cellLower 0 1 (fun _ ↦ K) α k)
          (FiniteElement.cellUpper 0 1 (fun _ ↦ K) α k)} := by
      dsimp [Q₀₀]; rw [FiniteElement.meshCell_def, FiniteElement.closure_openBox hhab]
    let ν00 : FiniteElement.CartesianNodeIdx (fun _ : Fin 2 ↦ K) r :=
      fun _ ↦ (⟨0, by decide⟩ : Fin 5)
    let ν11 : FiniteElement.CartesianNodeIdx (fun _ : Fin 2 ↦ K) r :=
      fun _ ↦ (⟨1, by decide⟩ : Fin 5)
    have hpt0 : diag 0 = FiniteElement.cartesianNode 0 1 (fun _ ↦ K) r ν00 := by
      ext k; fin_cases k <;>
        simp [diag, ν00, FiniteElement.cartesianNode_apply, FiniteElement.uniformNode1D_apply]
    have hpt1 : diag (1 / 4) = FiniteElement.cartesianNode 0 1 (fun _ ↦ K) r ν11 := by
      ext k; fin_cases k <;>
        norm_num [diag, basisVec2D, ν11, K, r, FiniteElement.cartesianNode_apply,
          FiniteElement.uniformNode1D_apply]
    have hm0 : diag 0 ∈ closure (Q₀₀ : Set _) := by
      rw [hcl_Q]; intro k; fin_cases k <;>
        norm_num [diag, FiniteElement.cellLower_apply, FiniteElement.cellUpper_apply,
          FiniteElement.coarseKnot1D_apply, K, α]
    have hm1 : diag (1 / 4) ∈ closure (Q₀₀ : Set _) := by
      rw [hcl_Q]; intro k; fin_cases k <;>
        norm_num [diag, basisVec2D, FiniteElement.cellLower_apply, FiniteElement.cellUpper_apply,
          FiniteElement.coarseKnot1D_apply, K, α]
    have hφ0 : φ 0 = 0 := by
      dsimp [φ, p_cell]
      rw [FiniteElement.cellCoordPoly_eq_tensorLagrangeFun_on_closure unitSquare_side_lt
        (fun _ ↦ hK) hr c_err α hm0, hpt0,
        FiniteElement.tensorLagrangeFun_cartesianNode unitSquare_side_lt (fun _ ↦ hK) hr]
      simp [c_err, ν00]
    have hφ1 : φ (1 / 4) = -(1 / 16) := by
      dsimp [φ, p_cell]
      rw [FiniteElement.cellCoordPoly_eq_tensorLagrangeFun_on_closure unitSquare_side_lt
        (fun _ ↦ hK) hr c_err α hm1, hpt1,
        FiniteElement.tensorLagrangeFun_cartesianNode unitSquare_side_lt (fun _ ↦ hK) hr]
      simp [c_err, ν11]
    rw [hφ0, hφ1] at hc; norm_num at hc
  have huh_ne : u_h ≠ 0 :=
    poissonFDInterp_ne_zero_of_node_ne_zero hK hr (by decide : N + 1 = r * K)
      ⟨4, by decide⟩ ⟨0, by decide⟩ (by norm_num [u_fd, poissonGridPoint_zero, N])
  have hind_eq : poissonGlobalIndicator G_h u_h =
      FiniteElement.gradientErrorNorm unitSquare u1 u_h := by
    rw [poissonGlobalIndicator_def, FiniteElement.globalErrorIndicator_def,
      FiniteElement.gradientErrorNorm_eq_norm_sub]
  refine ⟨u, u_fd, G_h, C, hC, hpde, huh_ne, herr_pos, hind_eq ▸ herr_pos,
    poissonGlobalIndicator_sq_eq_sum hK G_h u_h, hbound⟩

/-- Oscillatory Poisson convergence witness on `N = 5, r = 1, K = 6` (`N + 1 = 6`):
instantiates `IsPoissonSolution poissonEx1Sol poissonEx1Source 0`, nonzero interpolated FD
reconstruction `u_h ≠ 0`, and `poisson_convergence_bounds_of_dirichlet_bc`. -/
theorem exists_poissonEx1_convergence_witness :
    let N : ℕ := 5
    let r : ℕ := 1
    let K : ℕ := 6
    let hK : 1 ≤ K := by decide
    let hr : 1 ≤ r := le_rfl
    let u_fd : ℕ → ℕ → ℝ := fun i j ↦ poissonEx1Sol (poissonGridPoint N i j)
    IsPoissonSolution poissonEx1Sol poissonEx1Source 0 ∧
      poissonFDInterp K r hK hr u_fd ≠ 0 ∧
      ∃ C > 0,
        FiniteElement.gradientErrorNorm unitSquare
            (FiniteElement.lowerOrderN unitSquare (Nat.le_add_left 1 1) (poissonEx1Wkp 2))
            (poissonFDInterp K r hK hr u_fd) ≤
          C * (poissonMeshSize N r) ^ r := by
  intro N r K hK hr u_fd
  obtain ⟨C, hC, hconv⟩ := poisson_convergence_bounds_of_dirichlet_bc hr (poissonEx1Wkp 2)
    poissonEx1Sol poissonEx1Source 0 isPoissonSolution_poissonEx1Sol (value_poissonEx1Wkp_ae 2)
    (C₁ := 1) zero_lt_one
  have hbc : ∀ i ≤ N + 1, ∀ j ≤ N + 1, (i = 0 ∨ i = N + 1 ∨ j = 0 ∨ j = N + 1) →
      u_fd i j = (0 : EuclideanSpace ℝ (Fin 2) → ℝ) (poissonGridPoint N i j) :=
    fun i hi j hj hb ↦ poissonEx1Sol_frontier_eq_zero (poissonGridPoint_mem_frontier hi hj hb)
  have hint : ∀ i, 1 ≤ i → i ≤ N → ∀ j, 1 ≤ j → j ≤ N →
      |u_fd i j - poissonEx1Sol (poissonGridPoint N i j)| ≤ 1 * (poissonGridStep N) ^ 2 := by
    intro i _ _ j _ _; dsimp only [u_fd]; rw [sub_self, abs_zero, one_mul]; exact sq_nonneg _
  have hsin_ne : Real.sin (8 * Real.pi * ((1 : ℝ) / 6)) ≠ 0 := by
    have heq : 8 * Real.pi * ((1 : ℝ) / 6) = Real.pi / 3 + Real.pi := by ring
    rw [heq, Real.sin_add_pi, Real.sin_pi_div_three, neg_ne_zero]; positivity
  have h11_ne : u_fd 1 1 ≠ 0 := by
    dsimp [u_fd, N]
    rw [poissonEx1Sol_apply, poissonGridPoint_zero, poissonGridPoint_one]
    push_cast
    have harg : (1 : ℝ) / (5 + 1) = (1 : ℝ) / 6 := by norm_num
    rw [harg]; exact mul_ne_zero hsin_ne hsin_ne
  have huh_ne : poissonFDInterp K r hK hr u_fd ≠ 0 :=
    poissonFDInterp_ne_zero_of_node_ne_zero hK hr (by decide : N + 1 = r * K)
      ⟨1, by decide⟩ ⟨1, by decide⟩ h11_ne
  exact ⟨isPoissonSolution_poissonEx1Sol, huh_ne, C, hC,
    hconv hK (by decide : N + 1 = r * K) u_fd hbc hint⟩

end Papers.arxiv_2601_11308
end
