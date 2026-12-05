module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Maria Cavallazzi, Miguel Pérez
   Cuadrado, Alfredo Pinelli, "Restoring Convergence Order in Explicit Runge-Kutta Integration
   of Hyperbolic PDE with Time-Dependent Boundary Conditions", arXiv:2604.09183 (v1),
   https://arxiv.org/abs/2604.09183. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

import Mathlib.Data.Finset.Fold
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Classical RK4, Stability-Augmented Objectives, Gershgorin Bounds, and Linearised 1D Euler Modes

Stage-order, classical quartic order, and linear stability polynomials for `shuOsherRK3Tableau` and
the classical four-stage Runge–Kutta scheme (`rk4Tableau`), the discrete grid $L^2$ error norm and
stability-augmented optimisation cost functional, Gershgorin eigenvalue enclosure and constructive
Courant–Friedrichs–Lewy (CFL) spectral stability for the finite-grid semi-discrete spatial
differentiation operator (with quantitative comparisons across standard, accuracy-only, and
stability-augmented boundary closures), and modal hyperbolicity and characteristic diagonalisation
of the one-dimensional linearised supersonic Euler equations.

## Main declarations

- `shuOsherRK3Tableau_hasStageOrder_one`, `not_shuOsherRK3Tableau_hasStageOrder_two`,
  `det_shuOsherRK3Tableau_stabilityPencil`, `shuOsherRK3Tableau_stabilityFunction`, `IsOrderFour`,
  `rk4Tableau`, `rk4Tableau_isOrderFour`, `rk4Tableau_hasStageOrder_one`,
  `not_rk4Tableau_hasStageOrder_two`, `rk4Tableau_stabilityFunction`.
- `discreteGridL2Error`, `accuracyCost`, `maxAmpExcess`, `spectralPenalty`,
  `stabilityAugmentedCost`, `accuracyCost_le_stabilityAugmentedCost`,
  `stabilityAugmentedCost_eq_accuracyCost_iff`.
- `semiDiscreteMatrix`, `gershgorinRadius`, `semiDiscreteMatrix_eigenvalue_mem_gershgorin_disc`,
  `advectionMatrix_eigenvalue_mem_gershgorin_disc`, `spectral_stability_of_gershgorin_cfl`,
  `table1_row1_gershgorinRadius_strict_comparison`,
  `table1_row2_gershgorinRadius_strict_comparison`,
  `table1_row1_spectralExcursion_strict_comparison`,
  `table1_row2_spectralExcursion_strict_comparison`.
- `soundSpeed`, `linearizedEulerMatrix`, `det_sub_linearizedEulerMatrix`,
  `hasEigenvalue_linearizedEulerMatrix_iff`, `supersonic_eigenvalues_pos`,
  `benchmark_euler_eigenvalue_bounds`, `eulerRightEigenmatrix`, `eulerLeftEigenmatrix`,
  `eulerModal_diagonalization`.

## Source correspondence

- `main.tex` (arXiv:2604.09183v1, all theorems proved in Lean with
  standard axioms):
  - Section 3 (`\label{sec:ssprk3}`, `\label{eq:ssprk3-tableau}`) and Section 4.1
    (`\label{sec:rk4-optim}`): SSP-RK3 and RK4 stage order $q = 1$, classical order $4$, and
    polynomial stability functions.
  - Section 4 (`\label{sec:optimisation}`, `\label{eq:cost}`, `\label{eq:l2err}`,
    `\label{eq:cost-aug}`, `\label{tab:weights}`): discrete $L^2$ grid error, stability-augmented
    cost functional, and Table 1 boundary closure weights.
  - Section 5.3 (`\label{eq:gershgorin}`): finite-grid semi-discrete matrix, Gershgorin disc
    bounds, constructive CFL stability, and boundary-row spectral comparisons.
  - Section 6 (`\label{sec:euler}`, `\label{eq:euler}`): linearised 1D supersonic Euler matrix,
    characteristic eigenvalues, benchmark bounds, and explicit modal diagonalisation.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2604_09183

/-! ### 1. SSP-RK3, Classical RK4, Stage Order 1, Order 4, and Stability Polynomials -/

/-- Stage order $C(1)$ (`T.HasStageOrder 1`) is equivalent to node consistency
`T.IsNodeConsistent`. -/
theorem hasStageOrder_one_iff_isNodeConsistent {s : ℕ} (T : ButcherTableau s) :
    T.HasStageOrder 1 ↔ T.IsNodeConsistent := by
  refine ⟨fun h ↦ h.isNodeConsistent le_rfl, fun h i k hk1 hkq ↦ ?_⟩
  have hk : k = 1 := by omega
  subst hk; simpa using (h i).symm
/-- For every explicit Butcher tableau `T`, the stage stability pencil `I_s - z • A_ℂ` is unit
lower-triangular and has determinant `1` at every `z : ℂ`. -/
theorem det_stabilityPencil_of_isExplicit {s : ℕ} {T : ButcherTableau s} (hT : T.IsExplicit)
    (z : ℂ) : (T.stabilityPencil z).det = 1 := by
  have hlow : (T.stabilityPencil z).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    simp [ButcherTableau.stabilityPencil_apply, Matrix.one_apply_ne (ne_of_lt hij'),
      (ButcherTableau.isExplicit_iff.mp hT) i j (le_of_lt hij')]
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  exact Finset.prod_eq_one fun i _ ↦ by
    simp [ButcherTableau.stabilityPencil_apply, (ButcherTableau.isExplicit_iff.mp hT) i i le_rfl]
/-- The 3-stage Shu–Osher SSP-RK3 Butcher tableau has stage order $q = 1$. -/
theorem shuOsherRK3Tableau_hasStageOrder_one : shuOsherRK3Tableau.HasStageOrder 1 :=
  (hasStageOrder_one_iff_isNodeConsistent shuOsherRK3Tableau).mpr
    shuOsherRK3Tableau_isNodeConsistent
/-- The 3-stage Shu–Osher SSP-RK3 Butcher tableau does not satisfy stage order $q = 2$. -/
theorem not_shuOsherRK3Tableau_hasStageOrder_two : ¬ shuOsherRK3Tableau.HasStageOrder 2 :=
  fun h ↦ by
    have h1 := h 1 2 (by omega) le_rfl
    simp only [Fin.sum_univ_three, Fin.isValue, shuOsherRK3Tableau_matrix_one_zero,
      shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
      shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 2),
      shuOsherRK3Tableau_nodes_zero, shuOsherRK3Tableau_nodes_one] at h1
    norm_num at h1
/-- Determinant of the 3-stage Shu–Osher SSP-RK3 stability pencil: `det(I_3 - z A_ℂ) = 1`. -/
theorem det_shuOsherRK3Tableau_stabilityPencil (z : ℂ) :
    (shuOsherRK3Tableau.stabilityPencil z).det = 1 :=
  det_stabilityPencil_of_isExplicit shuOsherRK3Tableau_isExplicit z
/-- Closed-form polynomial expansion of `Dahlquist.expTaylorPoly 3 z`. -/
theorem expTaylorPoly_three_eq (z : ℂ) :
    Dahlquist.expTaylorPoly 3 z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
  simp only [Dahlquist.expTaylorPoly_succ, Dahlquist.expTaylorPoly_zero, Nat.factorial]
  push_cast; ring
/-- Closed-form cubic stability polynomial `R(z) = 1 + z + z^2 / 2 + z^3 / 6` of
`shuOsherRK3Tableau`. -/
theorem shuOsherRK3Tableau_stabilityFunction_eq (z : ℂ) :
    shuOsherRK3Tableau.stabilityFunction z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
  have hdet : (shuOsherRK3Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_shuOsherRK3Tableau_stabilityPencil]; exact one_ne_zero
  have hu : IsUnit (shuOsherRK3Tableau.stabilityPencil z).det := isUnit_iff_ne_zero.mpr hdet
  let v : Fin 3 → ℂ := ![1, 1 + z, 1 + z / 2 + z ^ 2 / 4]
  have hpencil : shuOsherRK3Tableau.stabilityPencil z *ᵥ v = 1 := by
    ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp [v, ButcherTableau.stabilityPencil_apply]; ring
  have hinv : (shuOsherRK3Tableau.stabilityPencil z)⁻¹ *ᵥ (1 : Fin 3 → ℂ) = v := by
    rw [← hpencil, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  rw [shuOsherRK3Tableau.stabilityFunction_of_det_ne_zero hdet, hinv, dotProduct,
    Fin.sum_univ_three]
  simp [v, ButcherTableau.complexWeights_apply]; ring
/-- The linear stability function of `shuOsherRK3Tableau` coincides with the cubic truncated
exponential Taylor polynomial `Dahlquist.expTaylorPoly 3`. -/
theorem shuOsherRK3Tableau_stabilityFunction (z : ℂ) :
    shuOsherRK3Tableau.stabilityFunction z = Dahlquist.expTaylorPoly 3 z := by
  rw [shuOsherRK3Tableau_stabilityFunction_eq, expTaylorPoly_three_eq]
/-- Classical order-4 Butcher tree conditions on an `s`-stage Runge–Kutta tableau `T`:
`T.IsOrderThree` together with the four quartic tree equations
$\sum_i b_i c_i^3 = 1/4$, $\sum_{i,j} b_i c_i a_{ij} c_j = 1/8$,
$\sum_{i,j} b_i a_{ij} c_j^2 = 1/12$, and $\sum_{i,j,k} b_i a_{ij} a_{jk} c_k = 1/24$. -/
def IsOrderFour {s : ℕ} (T : ButcherTableau s) : Prop :=
  T.IsOrderThree ∧ (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24
lemma isOrderFour_def {s : ℕ} (T : ButcherTableau s) :
    IsOrderFour T = (T.IsOrderThree ∧ (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24) := rfl
@[simp, grind =] lemma isOrderFour_iff {s : ℕ} {T : ButcherTableau s} :
    IsOrderFour T ↔ T.IsOrderThree ∧ (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24 := Iff.rfl
/-- Classical order-4 Butcher conditions imply the order-3 conditions. -/
theorem IsOrderFour.isOrderThree {s : ℕ} {T : ButcherTableau s} (h : IsOrderFour T) :
    T.IsOrderThree := h.1
/-- Classical order-4 Butcher conditions imply the order-2 conditions. -/
theorem IsOrderFour.isOrderTwo {s : ℕ} {T : ButcherTableau s} (h : IsOrderFour T) :
    T.IsOrderTwo := h.1.1
/-- Classical order-4 Butcher conditions imply the order-1 condition. -/
theorem IsOrderFour.isOrderOne {s : ℕ} {T : ButcherTableau s} (h : IsOrderFour T) :
    T.IsOrderOne := h.1.1.1
/-- The 3-stage Shu–Osher SSP-RK3 tableau violates the classical order-4 Butcher conditions. -/
theorem not_shuOsherRK3Tableau_isOrderFour : ¬ IsOrderFour shuOsherRK3Tableau := fun h ↦ by
  have htall := h.2.2.2.2
  simp only [Fin.sum_univ_three] at htall
  simp at htall
/-- The classical 4-stage explicit Runge–Kutta Butcher tableau (`rk4Tableau`) with nodes
`c = (0, 1/2, 1/2, 1)`, weights `b = (1/6, 1/3, 1/3, 1/6)`, and subdiagonal entries
`a_{10} = 1/2`, `a_{21} = 1/2`, `a_{32} = 1`. -/
noncomputable def rk4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1
lemma rk4Tableau_def : rk4Tableau =
    ⟨Matrix.of fun i j ↦
      match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0,
     fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6,
     fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1⟩ := rfl
/-- Upper-triangular entries `i ≤ j` of `rk4Tableau.matrix` vanish. -/
@[simp, grind =] lemma rk4Tableau_matrix_of_le {i j : Fin 4} (hij : i ≤ j) :
    rk4Tableau.matrix i j = 0 := by fin_cases i <;> fin_cases j <;> simp_all [rk4Tableau]
@[simp, grind =] lemma rk4Tableau_matrix_one_zero : rk4Tableau.matrix 1 0 = 1 / 2 := rfl
@[simp, grind =] lemma rk4Tableau_matrix_two_one : rk4Tableau.matrix 2 1 = 1 / 2 := rfl
@[simp, grind =] lemma rk4Tableau_matrix_three_two : rk4Tableau.matrix 3 2 = 1 := rfl
@[simp, grind =] lemma rk4Tableau_weights_zero : rk4Tableau.weights 0 = 1 / 6 := rfl
@[simp, grind =] lemma rk4Tableau_weights_one : rk4Tableau.weights 1 = 1 / 3 := rfl
@[simp, grind =] lemma rk4Tableau_weights_two : rk4Tableau.weights 2 = 1 / 3 := rfl
@[simp, grind =] lemma rk4Tableau_weights_three : rk4Tableau.weights 3 = 1 / 6 := rfl
@[simp, grind =] lemma rk4Tableau_nodes_zero : rk4Tableau.nodes 0 = 0 := rfl
@[simp, grind =] lemma rk4Tableau_nodes_one : rk4Tableau.nodes 1 = 1 / 2 := rfl
@[simp, grind =] lemma rk4Tableau_nodes_two : rk4Tableau.nodes 2 = 1 / 2 := rfl
@[simp, grind =] lemma rk4Tableau_nodes_three : rk4Tableau.nodes 3 = 1 := rfl
/-- The classical 4-stage Runge–Kutta tableau is explicit. -/
theorem rk4Tableau_isExplicit : rk4Tableau.IsExplicit := fun _ _ hij ↦ rk4Tableau_matrix_of_le hij
/-- The classical 4-stage Runge–Kutta tableau is node-consistent (`∑_j a_{ij} = c_i`). -/
theorem rk4Tableau_isNodeConsistent : rk4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num [rk4Tableau]
/-- The classical 4-stage Runge–Kutta tableau satisfies the classical order-3 Butcher conditions. -/
theorem rk4Tableau_isOrderThree : rk4Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four]; norm_num [rk4Tableau]
/-- The classical 4-stage Runge–Kutta tableau satisfies all classical order-4 Butcher conditions. -/
theorem rk4Tableau_isOrderFour : IsOrderFour rk4Tableau := by
  rw [isOrderFour_iff]
  refine ⟨rk4Tableau_isOrderThree, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Fin.sum_univ_four]; norm_num [rk4Tableau]
/-- The classical 4-stage Runge–Kutta tableau has stage order $q = 1$. -/
theorem rk4Tableau_hasStageOrder_one : rk4Tableau.HasStageOrder 1 :=
  (hasStageOrder_one_iff_isNodeConsistent rk4Tableau).mpr rk4Tableau_isNodeConsistent
/-- The classical 4-stage Runge–Kutta tableau does not satisfy stage order $q = 2$ (confirming
classical order $p = 4$ with stage order $q = 1$). -/
theorem not_rk4Tableau_hasStageOrder_two : ¬ rk4Tableau.HasStageOrder 2 := fun h ↦ by
  have h1 := h 1 2 (by omega) le_rfl
  norm_num [Fin.sum_univ_four, rk4Tableau] at h1
/-- Determinant of the classical 4-stage Runge–Kutta stability pencil: `det(I_4 - z A_ℂ) = 1`. -/
theorem det_rk4Tableau_stabilityPencil (z : ℂ) : (rk4Tableau.stabilityPencil z).det = 1 :=
  det_stabilityPencil_of_isExplicit rk4Tableau_isExplicit z
/-- Closed-form polynomial expansion of `Dahlquist.expTaylorPoly 4 z`. -/
private theorem expTaylorPoly_four_eq (z : ℂ) :
    Dahlquist.expTaylorPoly 4 z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by
  rw [Dahlquist.expTaylorPoly_succ, expTaylorPoly_three_eq]; norm_num [Nat.factorial]
/-- Closed-form quartic stability polynomial `R(z) = 1 + z + z^2 / 2 + z^3 / 6 + z^4 / 24` of
`rk4Tableau`. -/
theorem rk4Tableau_stabilityFunction_eq (z : ℂ) :
    rk4Tableau.stabilityFunction z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by
  have hdet : (rk4Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_rk4Tableau_stabilityPencil]; exact one_ne_zero
  have hu : IsUnit (rk4Tableau.stabilityPencil z).det := isUnit_iff_ne_zero.mpr hdet
  let v : Fin 4 → ℂ := ![1, 1 + z / 2, 1 + z / 2 + z ^ 2 / 4, 1 + z + z ^ 2 / 2 + z ^ 3 / 4]
  have hpencil : rk4Tableau.stabilityPencil z *ᵥ v = 1 := by
    ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases i <;> simp [v, ButcherTableau.stabilityPencil_apply, rk4Tableau] <;> ring
  have hinv : (rk4Tableau.stabilityPencil z)⁻¹ *ᵥ (1 : Fin 4 → ℂ) = v := by
    rw [← hpencil, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  rw [rk4Tableau.stabilityFunction_of_det_ne_zero hdet, hinv, dotProduct, Fin.sum_univ_four]
  simp [v, ButcherTableau.complexWeights_apply, rk4Tableau]; ring
/-- The linear stability function of `rk4Tableau` coincides with the quartic truncated exponential
Taylor polynomial `Dahlquist.expTaylorPoly 4`. -/
theorem rk4Tableau_stabilityFunction (z : ℂ) :
    rk4Tableau.stabilityFunction z = Dahlquist.expTaylorPoly 4 z := by
  rw [rk4Tableau_stabilityFunction_eq, expTaylorPoly_four_eq]

/-! ### 2. Discrete $L^2$ Grid Error and Stability-Augmented Optimisation Objective -/

/-- Root-mean-square discrete $L^2$ grid error
$\left(N^{-1} \sum_{i=0}^{N-1} (u^{\mathrm{num}}_i - u^{\mathrm{ex}}_i)^2\right)^{1/2}$ between
two grid functions on `Fin N`. -/
noncomputable def discreteGridL2Error {N : ℕ} (uNum uEx : Fin N → ℝ) : ℝ :=
  Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N, (uNum i - uEx i) ^ 2)
lemma discreteGridL2Error_def {N : ℕ} (uNum uEx : Fin N → ℝ) :
    discreteGridL2Error uNum uEx =
      Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N, (uNum i - uEx i) ^ 2) := rfl
/-- Non-negativity of the discrete $L^2$ grid error. -/
theorem discreteGridL2Error_nonneg {N : ℕ} (uNum uEx : Fin N → ℝ) :
    0 ≤ discreteGridL2Error uNum uEx := Real.sqrt_nonneg _
/-- Identical numerical and exact grid vectors yield zero discrete $L^2$ error. -/
@[simp, grind =] theorem discreteGridL2Error_self {N : ℕ} (u : Fin N → ℝ) :
    discreteGridL2Error u u = 0 := by rw [discreteGridL2Error_def]; simp
/-- Symmetry of the discrete $L^2$ grid error. -/
theorem discreteGridL2Error_comm {N : ℕ} (uNum uEx : Fin N → ℝ) :
    discreteGridL2Error uNum uEx = discreteGridL2Error uEx uNum := by
  rw [discreteGridL2Error_def, discreteGridL2Error_def]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- The discrete $L^2$ grid error vanishes if and only if `uNum = uEx`. -/
theorem discreteGridL2Error_eq_zero_iff {N : ℕ} {uNum uEx : Fin N → ℝ} :
    discreteGridL2Error uNum uEx = 0 ↔ uNum = uEx := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [discreteGridL2Error_def]; simp [Subsingleton.elim uNum uEx]
  · have hN_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
    have hsum_nn : 0 ≤ ∑ i : Fin N, (uNum i - uEx i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [discreteGridL2Error_def, Real.sqrt_eq_zero (mul_nonneg hN_pos.le hsum_nn),
      mul_eq_zero, or_iff_right hN_pos.ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    exact ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))),
      fun h _ _ ↦ by simp [h]⟩
/-- Triangle inequality for `discreteGridL2Error` on `Fin N → ℝ`. -/
theorem discreteGridL2Error_triangle {N : ℕ} (u v w : Fin N → ℝ) :
    discreteGridL2Error u w ≤ discreteGridL2Error u v + discreteGridL2Error v w := by
  let a : Fin N → ℝ := fun i ↦ u i - v i
  let b : Fin N → ℝ := fun i ↦ v i - w i
  have hsum_a : 0 ≤ ∑ i : Fin N, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_b : 0 ≤ ∑ i : Fin N, b i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  have hsq : (∑ i : Fin N, (u i - w i) ^ 2) ≤
      (Real.sqrt (∑ i : Fin N, a i ^ 2) + Real.sqrt (∑ i : Fin N, b i ^ 2)) ^ 2 := by
    have hexp : (∑ i : Fin N, (u i - w i) ^ 2) =
        (∑ i : Fin N, a i ^ 2) + 2 * (∑ i : Fin N, a i * b i) + (∑ i : Fin N, b i ^ 2) := by
      simp only [a, b, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : (Real.sqrt (∑ i : Fin N, a i ^ 2) + Real.sqrt (∑ i : Fin N, b i ^ 2)) ^ 2 =
        (∑ i : Fin N, a i ^ 2) +
          2 * (Real.sqrt (∑ i : Fin N, a i ^ 2) * Real.sqrt (∑ i : Fin N, b i ^ 2)) +
          (∑ i : Fin N, b i ^ 2) := by nlinarith [Real.sq_sqrt hsum_a, Real.sq_sqrt hsum_b]
    linarith
  have hmink : Real.sqrt (∑ i : Fin N, (u i - w i) ^ 2) ≤
      Real.sqrt (∑ i : Fin N, a i ^ 2) + Real.sqrt (∑ i : Fin N, b i ^ 2) :=
    (Real.sqrt_le_left (by positivity)).mpr hsq
  have hfac : ∀ f g : Fin N → ℝ, discreteGridL2Error f g =
      Real.sqrt ((N : ℝ)⁻¹) * Real.sqrt (∑ i : Fin N, (f i - g i) ^ 2) := fun f g ↦ by
    rw [discreteGridL2Error_def, Real.sqrt_mul (by positivity)]
  rw [hfac u w, hfac u v, hfac v w, ← mul_add]
  exact mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg _)
/-- On a non-empty grid (`0 < N`), constant grid vectors evaluate to `|c₁ - c₂|`. -/
theorem discreteGridL2Error_const {N : ℕ} (hN : 0 < N) (c₁ c₂ : ℝ) :
    discreteGridL2Error (fun _ : Fin N ↦ c₁) (fun _ : Fin N ↦ c₂) = |c₁ - c₂| := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [discreteGridL2Error_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hN0, one_mul, Real.sqrt_sq_eq_abs]
/-- Pure accuracy convergence-order objective `(pTarget - pEmp) ^ 2`. -/
def accuracyCost (pTarget pEmp : ℝ) : ℝ := (pTarget - pEmp) ^ 2
lemma accuracyCost_def (pTarget pEmp : ℝ) : accuracyCost pTarget pEmp = (pTarget - pEmp) ^ 2 := rfl
/-- Non-negativity of `accuracyCost`. -/
theorem accuracyCost_nonneg (pTarget pEmp : ℝ) : 0 ≤ accuracyCost pTarget pEmp := sq_nonneg _
/-- `accuracyCost` vanishes if and only if `pEmp = pTarget`. -/
theorem accuracyCost_eq_zero_iff {pTarget pEmp : ℝ} :
    accuracyCost pTarget pEmp = 0 ↔ pEmp = pTarget := by
  rw [accuracyCost_def, sq_eq_zero_iff, sub_eq_zero, eq_comm]
/-- Maximum positive linear amplification excess
$\max\!\bigl(0, \max_i (|R(\Delta t \, \lambda_i)| - 1)\bigr)$ over a finite spectrum
`eig : Fin m → ℂ`, totalised cleanly to `0` when `m = 0` or when all scaled eigenvalues lie inside
the stability region. -/
noncomputable def maxAmpExcess {m : ℕ} (R : ℂ → ℂ) (Δt : ℝ) (eig : Fin m → ℂ) : ℝ :=
  (Finset.univ : Finset (Fin m)).fold max 0 (fun i ↦ ‖R ((Δt : ℂ) * eig i)‖ - 1)
lemma maxAmpExcess_def {m : ℕ} (R : ℂ → ℂ) (Δt : ℝ) (eig : Fin m → ℂ) :
    maxAmpExcess R Δt eig =
      (Finset.univ : Finset (Fin m)).fold max 0 (fun i ↦ ‖R ((Δt : ℂ) * eig i)‖ - 1) := rfl
@[simp, grind =] lemma maxAmpExcess_zero_modes (R : ℂ → ℂ) (Δt : ℝ) (eig : Fin 0 → ℂ) :
    maxAmpExcess R Δt eig = 0 := by simp [maxAmpExcess_def]
/-- `maxAmpExcess` is always non-negative. -/
theorem maxAmpExcess_nonneg {m : ℕ} (R : ℂ → ℂ) (Δt : ℝ) (eig : Fin m → ℂ) :
    0 ≤ maxAmpExcess R Δt eig := by
  rw [maxAmpExcess_def, Finset.le_fold_max]; exact Or.inl le_rfl
/-- Each mode excess `‖R (Δt * eig i)‖ - 1` is bounded above by `maxAmpExcess`. -/
theorem sub_one_le_maxAmpExcess {m : ℕ} (R : ℂ → ℂ) (Δt : ℝ) (eig : Fin m → ℂ) (i : Fin m) :
    ‖R ((Δt : ℂ) * eig i)‖ - 1 ≤ maxAmpExcess R Δt eig := by
  rw [maxAmpExcess_def, Finset.le_fold_max]; exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩
/-- For `[NeZero m]`, `maxAmpExcess` equals `max 0 (Finset.univ.sup' ...)` over the non-empty
eigenvalue index set `Fin m`. -/
theorem maxAmpExcess_eq_max_sup' {m : ℕ} [NeZero m] (R : ℂ → ℂ) (Δt : ℝ) (eig : Fin m → ℂ) :
    maxAmpExcess R Δt eig =
      max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖R ((Δt : ℂ) * eig i)‖ - 1)) := by
  refine le_antisymm ?_ (max_le (maxAmpExcess_nonneg R Δt eig)
    (Finset.sup'_le _ _ fun i _ ↦ sub_one_le_maxAmpExcess R Δt eig i))
  rw [maxAmpExcess_def, Finset.fold_max_le]
  exact ⟨le_max_left _ _, fun i hi ↦
    (Finset.le_sup' (fun j ↦ ‖R ((Δt : ℂ) * eig j)‖ - 1) hi).trans (le_max_right _ _)⟩
/-- `maxAmpExcess` vanishes if and only if every scaled eigenvalue `Δt * eig i` belongs to
`Dahlquist.stabilityRegion R`. -/
theorem maxAmpExcess_eq_zero_iff {m : ℕ} {R : ℂ → ℂ} {Δt : ℝ} {eig : Fin m → ℂ} :
    maxAmpExcess R Δt eig = 0 ↔ ∀ i : Fin m, ((Δt : ℂ) * eig i) ∈ Dahlquist.stabilityRegion R := by
  refine ⟨fun h i ↦ ?_, fun h ↦ le_antisymm ?_ (maxAmpExcess_nonneg R Δt eig)⟩
  · have hi := sub_one_le_maxAmpExcess R Δt eig i
    rw [h] at hi; rw [Dahlquist.mem_stabilityRegion_iff]; linarith
  · rw [maxAmpExcess_def, Finset.fold_max_le]
    exact ⟨le_rfl, fun i _ ↦ by linarith [Dahlquist.mem_stabilityRegion_iff.mp (h i)]⟩
/-- Quadratic spectral stability penalty `(maxAmpExcess R Δt eig) ^ 2`. -/
noncomputable def spectralPenalty {m : ℕ} (R : ℂ → ℂ) (Δt : ℝ) (eig : Fin m → ℂ) : ℝ :=
  (maxAmpExcess R Δt eig) ^ 2
lemma spectralPenalty_def {m : ℕ} (R : ℂ → ℂ) (Δt : ℝ) (eig : Fin m → ℂ) :
    spectralPenalty R Δt eig = (maxAmpExcess R Δt eig) ^ 2 := rfl
/-- Non-negativity of `spectralPenalty`. -/
theorem spectralPenalty_nonneg {m : ℕ} (R : ℂ → ℂ) (Δt : ℝ) (eig : Fin m → ℂ) :
    0 ≤ spectralPenalty R Δt eig := sq_nonneg _
/-- Stability-augmented differential-evolution objective
`(pTarget - pEmp)^2 + μ * max(0, max_i (|R(Δt λ_i)| - 1))^2`. -/
noncomputable def stabilityAugmentedCost {m : ℕ} (pTarget pEmp μ : ℝ) (R : ℂ → ℂ) (Δt : ℝ)
    (eig : Fin m → ℂ) : ℝ :=
  accuracyCost pTarget pEmp + μ * (maxAmpExcess R Δt eig) ^ 2
lemma stabilityAugmentedCost_def {m : ℕ} (pTarget pEmp μ : ℝ) (R : ℂ → ℂ) (Δt : ℝ)
    (eig : Fin m → ℂ) :
    stabilityAugmentedCost pTarget pEmp μ R Δt eig =
      accuracyCost pTarget pEmp + μ * (maxAmpExcess R Δt eig) ^ 2 := rfl
/-- Equivalence of `stabilityAugmentedCost` with `accuracyCost + μ * spectralPenalty`. -/
theorem stabilityAugmentedCost_eq_add_spectralPenalty {m : ℕ} (pTarget pEmp μ : ℝ) (R : ℂ → ℂ)
    (Δt : ℝ) (eig : Fin m → ℂ) :
    stabilityAugmentedCost pTarget pEmp μ R Δt eig =
      accuracyCost pTarget pEmp + μ * spectralPenalty R Δt eig := rfl
/-- For non-negative penalty weight `0 ≤ μ`, the stability-augmented objective dominates
`accuracyCost`. -/
theorem accuracyCost_le_stabilityAugmentedCost {m : ℕ} {pTarget pEmp μ : ℝ} (hμ : 0 ≤ μ)
    (R : ℂ → ℂ) (Δt : ℝ) (eig : Fin m → ℂ) :
    accuracyCost pTarget pEmp ≤ stabilityAugmentedCost pTarget pEmp μ R Δt eig := by
  rw [stabilityAugmentedCost_def]; linarith [mul_nonneg hμ (sq_nonneg (maxAmpExcess R Δt eig))]
/-- For strictly positive penalty weight `0 < μ`, the stability-augmented objective equals the pure
accuracy cost if and only if every scaled eigenvalue `Δt * eig i` lies in
`Dahlquist.stabilityRegion R`. -/
theorem stabilityAugmentedCost_eq_accuracyCost_iff {m : ℕ} {pTarget pEmp μ : ℝ} (hμ : 0 < μ)
    {R : ℂ → ℂ} {Δt : ℝ} {eig : Fin m → ℂ} :
    stabilityAugmentedCost pTarget pEmp μ R Δt eig = accuracyCost pTarget pEmp ↔
      ∀ i : Fin m, ((Δt : ℂ) * eig i) ∈ Dahlquist.stabilityRegion R := by
  rw [stabilityAugmentedCost_def, add_eq_left, mul_eq_zero, or_iff_right hμ.ne', sq_eq_zero_iff,
    maxAmpExcess_eq_zero_iff]
/-- For strictly positive penalty weight `0 < μ`, total augmented cost vanishes if and only if
`pEmp = pTarget` and all scaled eigenvalues lie in `Dahlquist.stabilityRegion R`. -/
theorem stabilityAugmentedCost_eq_zero_iff {m : ℕ} {pTarget pEmp μ : ℝ} (hμ : 0 < μ)
    {R : ℂ → ℂ} {Δt : ℝ} {eig : Fin m → ℂ} :
    stabilityAugmentedCost pTarget pEmp μ R Δt eig = 0 ↔
      pEmp = pTarget ∧ ∀ i : Fin m, ((Δt : ℂ) * eig i) ∈ Dahlquist.stabilityRegion R := by
  have h1 : 0 ≤ accuracyCost pTarget pEmp := accuracyCost_nonneg pTarget pEmp
  have h2 : 0 ≤ μ * (maxAmpExcess R Δt eig) ^ 2 := mul_nonneg hμ.le (sq_nonneg _)
  rw [stabilityAugmentedCost_def]
  refine ⟨fun h ↦ ?_, fun ⟨hp, hstab⟩ ↦ ?_⟩
  · have ha : accuracyCost pTarget pEmp = 0 := by linarith
    have hb : μ * (maxAmpExcess R Δt eig) ^ 2 = 0 := by linarith
    rw [mul_eq_zero, or_iff_right hμ.ne', sq_eq_zero_iff] at hb
    exact ⟨accuracyCost_eq_zero_iff.mp ha, maxAmpExcess_eq_zero_iff.mp hb⟩
  · rw [accuracyCost_eq_zero_iff.mpr hp, maxAmpExcess_eq_zero_iff.mpr hstab]; ring

/-! ### 3. Semi-Discrete Operator Matrix, Gershgorin Bounds, and Table 1 Spectral Comparisons -/

/-- The finite-grid `N × N` semi-discrete spatial first-derivative operator matrix
$\mathbf{D} / \Delta x$ on `Fin N`: row `0` vanishes (inflow Dirichlet node), rows `1` and `2`
(when `5 ≤ N`) carry the 5-point closures `w₁` and `w₂` on columns `0 .. 4` scaled by `Δx⁻¹`,
interior rows `3 ≤ i` with `i + 2 < N` carry the 6-point 5th-order upwind weights
`(-1/30, 1/4, -1, 1/3, 1/2, -1/20)` at columns `i - 3 .. i + 2` scaled by `Δx⁻¹`, and outflow rows
`N - 2` and `N - 1` (when `5 ≤ N`) carry `(-1/12, 1/2, -3/2, 5/6, 1/4)` and
`(1/4, -4/3, 3, -4, 25/12)` on columns `N - 5 .. N - 1` scaled by `Δx⁻¹` (`0` if `N < 5`). -/
noncomputable def semiDiscreteMatrix (N : ℕ) (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  if _ : 5 ≤ N then
    Matrix.of fun i j ↦
      if i.1 = 0 then 0
      else if i.1 = 1 then if hj : j.1 < 5 then Δx⁻¹ * w₁ ⟨j.1, hj⟩ else 0
      else if i.1 = 2 then if hj : j.1 < 5 then Δx⁻¹ * w₂ ⟨j.1, hj⟩ else 0
      else if i.1 + 2 < N then
        Δx⁻¹ * (if j.1 + 3 = i.1 then -1 / 30 else if j.1 + 2 = i.1 then 1 / 4
          else if j.1 + 1 = i.1 then -1 else if j.1 = i.1 then 1 / 3
          else if j.1 = i.1 + 1 then 1 / 2 else if j.1 = i.1 + 2 then -1 / 20 else 0)
      else if i.1 + 2 = N then
        if hj : N - 5 ≤ j.1 then
          Δx⁻¹ * (![-1 / 12, 1 / 2, -3 / 2, 5 / 6, 1 / 4] : Fin 5 → ℝ) ⟨j.1 - (N - 5), by omega⟩
        else 0
      else
        if hj : N - 5 ≤ j.1 then
          Δx⁻¹ * (![1 / 4, -4 / 3, 3, -4, 25 / 12] : Fin 5 → ℝ) ⟨j.1 - (N - 5), by omega⟩
        else 0
  else 0
/-- When `N < 5`, `semiDiscreteMatrix` totalises to the zero matrix. -/
@[simp, grind =] lemma semiDiscreteMatrix_of_lt_five {N : ℕ} (hN : N < 5) (w₁ w₂ : Fin 5 → ℝ)
    (Δx : ℝ) : semiDiscreteMatrix N w₁ w₂ Δx = 0 := by simp [semiDiscreteMatrix, not_le.mpr hN]
/-- Row `0` (inflow boundary node) of `semiDiscreteMatrix` vanishes identically. -/
@[simp, grind =] lemma semiDiscreteMatrix_row_zero {N : ℕ} (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ)
    {i j : Fin N} (hi : i.1 = 0) : semiDiscreteMatrix N w₁ w₂ Δx i j = 0 := by
  by_cases hN : 5 ≤ N <;> simp [semiDiscreteMatrix, hN, hi]
/-- Row `1` of `semiDiscreteMatrix` for `5 ≤ N`. -/
@[simp, grind =] lemma semiDiscreteMatrix_row_one {N : ℕ} (hN : 5 ≤ N) (w₁ w₂ : Fin 5 → ℝ)
    (Δx : ℝ) (j : Fin N) :
    semiDiscreteMatrix N w₁ w₂ Δx ⟨1, by omega⟩ j =
      if hj : j.1 < 5 then Δx⁻¹ * w₁ ⟨j.1, hj⟩ else 0 := by simp [semiDiscreteMatrix, hN]
/-- Row `2` of `semiDiscreteMatrix` for `5 ≤ N`. -/
@[simp, grind =] lemma semiDiscreteMatrix_row_two {N : ℕ} (hN : 5 ≤ N) (w₁ w₂ : Fin 5 → ℝ)
    (Δx : ℝ) (j : Fin N) :
    semiDiscreteMatrix N w₁ w₂ Δx ⟨2, by omega⟩ j =
      if hj : j.1 < 5 then Δx⁻¹ * w₂ ⟨j.1, hj⟩ else 0 := by simp [semiDiscreteMatrix, hN]
/-- Interior row (`3 ≤ i` and `i + 2 < N`) of `semiDiscreteMatrix`. -/
theorem semiDiscreteMatrix_row_interior {N : ℕ} (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ) {i j : Fin N}
    (hi3 : 3 ≤ i.1) (hiN : i.1 + 2 < N) :
    semiDiscreteMatrix N w₁ w₂ Δx i j =
      Δx⁻¹ * (if j.1 + 3 = i.1 then -1 / 30 else if j.1 + 2 = i.1 then 1 / 4
        else if j.1 + 1 = i.1 then -1 else if j.1 = i.1 then 1 / 3
        else if j.1 = i.1 + 1 then 1 / 2 else if j.1 = i.1 + 2 then -1 / 20 else 0) := by
  have hN : 5 ≤ N := by omega
  have hi0 : i.1 ≠ 0 := by omega
  have hi1 : i.1 ≠ 1 := by omega
  have hi2 : i.1 ≠ 2 := by omega
  simp only [semiDiscreteMatrix, hN, ↓reduceDIte, Matrix.of_apply, hi0, hi1, hi2, hiN, ↓reduceIte]
/-- Penultimate outflow row (`i = N - 2`, `5 ≤ N`) of `semiDiscreteMatrix`. -/
theorem semiDiscreteMatrix_row_outflow_penultimate {N : ℕ} (hN : 5 ≤ N) (w₁ w₂ : Fin 5 → ℝ)
    (Δx : ℝ) {i j : Fin N} (hi : i.1 + 2 = N) :
    semiDiscreteMatrix N w₁ w₂ Δx i j =
      if hj : N - 5 ≤ j.1 then
        Δx⁻¹ * (![-1 / 12, 1 / 2, -3 / 2, 5 / 6, 1 / 4] : Fin 5 → ℝ) ⟨j.1 - (N - 5), by omega⟩
      else 0 := by
  have hi0 : i.1 ≠ 0 := by omega
  have hi1 : i.1 ≠ 1 := by omega
  have hi2 : i.1 ≠ 2 := by omega
  simp only [semiDiscreteMatrix, hN, ↓reduceDIte, Matrix.of_apply, hi0, hi1, hi2, hi, lt_irrefl,
    ↓reduceIte]
/-- Final outflow row (`i = N - 1`, `5 ≤ N`) of `semiDiscreteMatrix`. -/
theorem semiDiscreteMatrix_row_outflow_last {N : ℕ} (hN : 5 ≤ N) (w₁ w₂ : Fin 5 → ℝ)
    (Δx : ℝ) {i j : Fin N} (hi : i.1 + 1 = N) :
    semiDiscreteMatrix N w₁ w₂ Δx i j =
      if hj : N - 5 ≤ j.1 then
        Δx⁻¹ * (![1 / 4, -4 / 3, 3, -4, 25 / 12] : Fin 5 → ℝ) ⟨j.1 - (N - 5), by omega⟩
      else 0 := by
  have hi0 : i.1 ≠ 0 := by omega
  have hi1 : i.1 ≠ 1 := by omega
  have hi2 : i.1 ≠ 2 := by omega
  have hnotlt : ¬ i.1 + 2 < N := by omega
  have hnotpen : i.1 + 2 ≠ N := by omega
  simp only [semiDiscreteMatrix, hN, ↓reduceDIte, Matrix.of_apply, hi0, hi1, hi2, hnotlt, hnotpen,
    ↓reduceIte]
/-- Off-diagonal row-sum Gershgorin radius $R_i(M) = \sum_{j \neq i} \|M_{ij}\|$ of a complex
square matrix `M`. -/
noncomputable def gershgorinRadius {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (i : n) : ℝ := ∑ j ∈ Finset.univ.erase i, ‖M i j‖
lemma gershgorinRadius_def {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (i : n) :
    gershgorinRadius M i = ∑ j ∈ Finset.univ.erase i, ‖M i j‖ := rfl
/-- Non-negativity of `gershgorinRadius`. -/
theorem gershgorinRadius_nonneg {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (i : n) : 0 ≤ gershgorinRadius M i := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
/-- Scalar homogeneity `R_i(α • M) = ‖α‖ * R_i(M)` of `gershgorinRadius`. -/
@[simp, grind =] theorem gershgorinRadius_smul {n : Type*} [Fintype n] [DecidableEq n] (α : ℂ)
    (M : Matrix n n ℂ) (i : n) :
    gershgorinRadius (α • M) i = ‖α‖ * gershgorinRadius M i := by
  rw [gershgorinRadius_def, gershgorinRadius_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp
/-- For a real matrix embedded into `ℂ`, `gershgorinRadius` equals `∑_{j ≠ i} |A i j|`. -/
theorem gershgorinRadius_map_ofReal {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (i : n) :
    gershgorinRadius (A.map Complex.ofReal) i = ∑ j ∈ Finset.univ.erase i, |A i j| := by
  rw [gershgorinRadius_def]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.norm_real]
/-- **Gershgorin Eigenvalue Enclosure for `semiDiscreteMatrix`**: every complex eigenvalue `μ : ℂ`
of `(semiDiscreteMatrix N w₁ w₂ Δx).map Complex.ofReal` lies in at least one Gershgorin disc
`Metric.closedBall (M i i) (gershgorinRadius M i)` for `i : Fin N`. -/
theorem semiDiscreteMatrix_eigenvalue_mem_gershgorin_disc {N : ℕ} {w₁ w₂ : Fin 5 → ℝ} {Δx : ℝ}
    {μ : ℂ} (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((semiDiscreteMatrix N w₁ w₂ Δx).map Complex.ofReal)) μ) :
    let M := (semiDiscreteMatrix N w₁ w₂ Δx).map Complex.ofReal
    ∃ i : Fin N, μ ∈ Metric.closedBall (M i i) (gershgorinRadius M i) :=
  eigenvalue_mem_ball hμ
/-- **Gershgorin Eigenvalue Enclosure for the Advection Operator `-c D`**: every complex eigenvalue
`μ : ℂ` of `(-c : ℂ) • (semiDiscreteMatrix N w₁ w₂ Δx).map Complex.ofReal` lies in at least one
Gershgorin disc `Metric.closedBall (A i i) (gershgorinRadius A i)` for `i : Fin N`. -/
theorem advectionMatrix_eigenvalue_mem_gershgorin_disc {N : ℕ} {w₁ w₂ : Fin 5 → ℝ} {Δx c : ℝ}
    {μ : ℂ} (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((-c : ℂ) • (semiDiscreteMatrix N w₁ w₂ Δx).map Complex.ofReal)) μ) :
    let A := (-c : ℂ) • (semiDiscreteMatrix N w₁ w₂ Δx).map Complex.ofReal
    ∃ i : Fin N, μ ∈ Metric.closedBall (A i i) (gershgorinRadius A i) :=
  eigenvalue_mem_ball hμ
/-- **Constructive Gershgorin CFL Stability**: if every scaled Gershgorin disc
`Metric.closedBall (Δt * M i i) (|Δt| * gershgorinRadius M i)` is contained in
`Dahlquist.stabilityRegion R`, then every complex eigenvalue `μ : ℂ` of `M` satisfies
`((Δt : ℂ) * μ) ∈ Dahlquist.stabilityRegion R`. -/
theorem spectral_stability_of_gershgorin_cfl {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} {R : ℂ → ℂ}
    {Δt : ℝ}
    (hcfl : ∀ i : Fin N, ∀ z ∈ Metric.closedBall ((Δt : ℂ) * M i i) (|Δt| * gershgorinRadius M i),
      z ∈ Dahlquist.stabilityRegion R)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' M) μ) :
    ((Δt : ℂ) * μ) ∈ Dahlquist.stabilityRegion R := by
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, dist_eq_norm] at hi
  refine hcfl i ((Δt : ℂ) * μ) ?_
  rw [Metric.mem_closedBall, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg Δt)
/-- Every point `μ` in the `i`-th Gershgorin disc satisfies the spectral excursion bound
`‖μ‖ ≤ ‖M i i‖ + gershgorinRadius M i`. -/
theorem norm_le_of_mem_gershgorin_disc {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} {i : n} {μ : ℂ}
    (hμ : μ ∈ Metric.closedBall (M i i) (gershgorinRadius M i)) :
    ‖μ‖ ≤ ‖M i i‖ + gershgorinRadius M i := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hμ
  have htri : ‖μ‖ ≤ ‖M i i‖ + ‖μ - M i i‖ := by
    simpa [add_sub_cancel] using norm_add_le (M i i) (μ - M i i)
  linarith
/-- Off-diagonal Gershgorin weight sum `∑_{j ≠ m} |w j|` of a 5-point boundary stencil at node
`m : Fin 5`. -/
def stencilOffDiagL1 (m : Fin 5) (w : Fin 5 → ℝ) : ℝ := ∑ j ∈ Finset.univ.erase m, |w j|
lemma stencilOffDiagL1_def (m : Fin 5) (w : Fin 5 → ℝ) :
    stencilOffDiagL1 m w = ∑ j ∈ Finset.univ.erase m, |w j| := rfl
/-- Total spectral excursion `|w m| + ∑_{j ≠ m} |w j|` of a 5-point boundary stencil at node
`m : Fin 5`. -/
def stencilSpectralExcursion (m : Fin 5) (w : Fin 5 → ℝ) : ℝ := |w m| + stencilOffDiagL1 m w
lemma stencilSpectralExcursion_def (m : Fin 5) (w : Fin 5 → ℝ) :
    stencilSpectralExcursion m w = |w m| + stencilOffDiagL1 m w := rfl
/-- `stencilSpectralExcursion m w` equals the full $\ell^1$ stencil norm `∑ j : Fin 5, |w j|`. -/
theorem stencilSpectralExcursion_eq_sum_abs (m : Fin 5) (w : Fin 5 → ℝ) :
    stencilSpectralExcursion m w = ∑ j : Fin 5, |w j| := by
  rw [stencilSpectralExcursion_def, stencilOffDiagL1_def,
    Finset.add_sum_erase Finset.univ (fun j ↦ |w j|) (Finset.mem_univ m)]
private lemma sum_erase_fin_five_embed {N m : ℕ} (hN : 5 ≤ N) (hm : m < 5) (w : Fin 5 → ℝ)
    (Δx : ℝ) :
    (∑ j ∈ Finset.univ.erase (⟨m, by omega⟩ : Fin N),
        |if hj : j.1 < 5 then Δx⁻¹ * w ⟨j.1, hj⟩ else 0|) =
      |Δx|⁻¹ * stencilOffDiagL1 ⟨m, hm⟩ w := by
  let emb : Fin 5 ↪ Fin N :=
    ⟨fun k ↦ ⟨k.1, by omega⟩, fun _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩
  have hsub : Finset.map emb (Finset.univ.erase ⟨m, hm⟩) ⊆
      Finset.univ.erase (⟨m, by omega⟩ : Fin N) := by
    intro j hj; rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩; rw [Finset.mem_erase] at hk ⊢
    exact ⟨fun heq ↦ hk.1 (Fin.ext (congrArg Fin.val heq : k.1 = m)), Finset.mem_univ _⟩
  have hzero : ∀ j ∈ Finset.univ.erase (⟨m, by omega⟩ : Fin N),
      j ∉ Finset.map emb (Finset.univ.erase ⟨m, hm⟩) →
        |(if hj : j.1 < 5 then Δx⁻¹ * w ⟨j.1, hj⟩ else 0 : ℝ)| = 0 := by
    intro j hj hnot; by_cases hj5 : j.1 < 5
    · exfalso; apply hnot
      refine Finset.mem_map.mpr ⟨⟨j.1, hj5⟩, Finset.mem_erase.mpr ⟨fun hkm ↦ ?_, Finset.mem_univ _⟩,
        Fin.ext rfl⟩
      exact (Finset.mem_erase.mp hj).1 (Fin.ext (congrArg Fin.val hkm : j.1 = m))
    · simp [hj5]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_map, stencilOffDiagL1_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk5 : (emb k).1 < 5 := k.2; simp only [hk5, ↓reduceDIte, abs_mul, abs_inv]; rfl
/-- For `5 ≤ N` and `0 < Δx`, row `1` of `(semiDiscreteMatrix N w₁ w₂ Δx).map Complex.ofReal` has
Gershgorin radius `Δx⁻¹ * stencilOffDiagL1 1 w₁` and spectral excursion
`Δx⁻¹ * stencilSpectralExcursion 1 w₁`. -/
theorem semiDiscreteMatrix_row_one_gershgorin {N : ℕ} (hN : 5 ≤ N) (w₁ w₂ : Fin 5 → ℝ)
    {Δx : ℝ} (hΔx : 0 < Δx) :
    let M := (semiDiscreteMatrix N w₁ w₂ Δx).map Complex.ofReal
    let r₁ : Fin N := ⟨1, by omega⟩
    gershgorinRadius M r₁ = Δx⁻¹ * stencilOffDiagL1 1 w₁ ∧
      ‖M r₁ r₁‖ + gershgorinRadius M r₁ = Δx⁻¹ * stencilSpectralExcursion 1 w₁ := by
  intro M r₁; dsimp only [r₁]
  have hrad : gershgorinRadius M ⟨1, by omega⟩ = Δx⁻¹ * stencilOffDiagL1 1 w₁ := by
    rw [gershgorinRadius_map_ofReal]
    have hcongr := Finset.sum_congr (s₁ := Finset.univ.erase (⟨1, by omega⟩ : Fin N)) rfl
      fun j _ ↦ congrArg abs (semiDiscreteMatrix_row_one hN w₁ w₂ Δx j)
    rw [hcongr, sum_erase_fin_five_embed (m := 1) hN (by decide) w₁ Δx, abs_of_pos hΔx]; rfl
  refine ⟨hrad, ?_⟩
  have hdiag : ‖M ⟨1, by omega⟩ ⟨1, by omega⟩‖ = Δx⁻¹ * |w₁ 1| := by
    change ‖((semiDiscreteMatrix N w₁ w₂ Δx ⟨1, by omega⟩ ⟨1, by omega⟩ : ℝ) : ℂ)‖ = Δx⁻¹ * |w₁ 1|
    rw [Complex.norm_real, Real.norm_eq_abs, semiDiscreteMatrix_row_one hN]
    have h15 : (⟨1, by omega⟩ : Fin N).1 < 5 := by norm_num
    simp only [h15, ↓reduceDIte, abs_mul, abs_inv, abs_of_pos hΔx]; rfl
  rw [hdiag, hrad, stencilSpectralExcursion_def, mul_add]
/-- For `5 ≤ N` and `0 < Δx`, row `2` of `(semiDiscreteMatrix N w₁ w₂ Δx).map Complex.ofReal` has
Gershgorin radius `Δx⁻¹ * stencilOffDiagL1 2 w₂` and spectral excursion
`Δx⁻¹ * stencilSpectralExcursion 2 w₂`. -/
theorem semiDiscreteMatrix_row_two_gershgorin {N : ℕ} (hN : 5 ≤ N) (w₁ w₂ : Fin 5 → ℝ)
    {Δx : ℝ} (hΔx : 0 < Δx) :
    let M := (semiDiscreteMatrix N w₁ w₂ Δx).map Complex.ofReal
    let r₂ : Fin N := ⟨2, by omega⟩
    gershgorinRadius M r₂ = Δx⁻¹ * stencilOffDiagL1 2 w₂ ∧
      ‖M r₂ r₂‖ + gershgorinRadius M r₂ = Δx⁻¹ * stencilSpectralExcursion 2 w₂ := by
  intro M r₂; dsimp only [r₂]
  have hrad : gershgorinRadius M ⟨2, by omega⟩ = Δx⁻¹ * stencilOffDiagL1 2 w₂ := by
    rw [gershgorinRadius_map_ofReal]
    have hcongr := Finset.sum_congr (s₁ := Finset.univ.erase (⟨2, by omega⟩ : Fin N)) rfl
      fun j _ ↦ congrArg abs (semiDiscreteMatrix_row_two hN w₁ w₂ Δx j)
    rw [hcongr, sum_erase_fin_five_embed (m := 2) hN (by decide) w₂ Δx, abs_of_pos hΔx]; rfl
  refine ⟨hrad, ?_⟩
  have hdiag : ‖M ⟨2, by omega⟩ ⟨2, by omega⟩‖ = Δx⁻¹ * |w₂ 2| := by
    change ‖((semiDiscreteMatrix N w₁ w₂ Δx ⟨2, by omega⟩ ⟨2, by omega⟩ : ℝ) : ℂ)‖ = Δx⁻¹ * |w₂ 2|
    rw [Complex.norm_real, Real.norm_eq_abs, semiDiscreteMatrix_row_two hN]
    have h25 : (⟨2, by omega⟩ : Fin N).1 < 5 := by norm_num
    simp only [h25, ↓reduceDIte, abs_mul, abs_inv, abs_of_pos hΔx]; rfl
  rw [hdiag, hrad, stencilSpectralExcursion_def, mul_add]
/-- Classical Taylor boundary closure weights at node `1`: `(-3/2, 2, -1/2, 0, 0)`. -/
noncomputable def table1Std1 : Fin 5 → ℝ := ![-3 / 2, 2, -1 / 2, 0, 0]
/-- Classical Taylor boundary closure weights at node `2`: `(1/6, -1, 1/2, 1/3, 0)`. -/
noncomputable def table1Std2 : Fin 5 → ℝ := ![1 / 6, -1, 1 / 2, 1 / 3, 0]
/-- SSP-RK3 accuracy-only optimised boundary closure weights at node `1`. -/
noncomputable def table1Acc1 : Fin 5 → ℝ :=
  ![-3813 / 10000, -10401 / 10000, 28808 / 10000, -21158 / 10000, 6565 / 10000]
/-- SSP-RK3 accuracy-only optimised boundary closure weights at node `2`. -/
noncomputable def table1Acc2 : Fin 5 → ℝ :=
  ![13259 / 10000, -41180 / 10000, 26053 / 10000, 8400 / 10000, -6533 / 10000]
/-- SSP-RK3 stability-augmented optimised boundary closure weights at node `1`. -/
noncomputable def table1Stab1 : Fin 5 → ℝ :=
  ![-17107 / 10000, 19061 / 10000, 468 / 10000, 274 / 10000, -2695 / 10000]
/-- SSP-RK3 stability-augmented optimised boundary closure weights at node `2`. -/
noncomputable def table1Stab2 : Fin 5 → ℝ :=
  ![-11578 / 10000, 10039 / 10000, 11578 / 10000, -16957 / 10000, 6917 / 10000]
lemma table1Std1_def : table1Std1 = ![-3 / 2, 2, -1 / 2, 0, 0] := rfl
lemma table1Std2_def : table1Std2 = ![1 / 6, -1, 1 / 2, 1 / 3, 0] := rfl
lemma table1Acc1_def :
    table1Acc1 = ![-3813 / 10000, -10401 / 10000, 28808 / 10000, -21158 / 10000, 6565 / 10000] :=
  rfl
lemma table1Acc2_def :
    table1Acc2 = ![13259 / 10000, -41180 / 10000, 26053 / 10000, 8400 / 10000, -6533 / 10000] :=
  rfl
lemma table1Stab1_def :
    table1Stab1 = ![-17107 / 10000, 19061 / 10000, 468 / 10000, 274 / 10000, -2695 / 10000] := rfl
lemma table1Stab2_def :
    table1Stab2 = ![-11578 / 10000, 10039 / 10000, 11578 / 10000, -16957 / 10000, 6917 / 10000] :=
  rfl
/-- Exact off-diagonal $\ell^1$ Gershgorin factors at node `1` across the three SSP-RK3 boundary
closure variants: `2` (standard), `60344 / 10000` (accuracy-only), and `20544 / 10000`
(stability-augmented). -/
theorem table1_row1_offDiagL1_values :
    stencilOffDiagL1 1 table1Std1 = 2 ∧ stencilOffDiagL1 1 table1Acc1 = 60344 / 10000 ∧
      stencilOffDiagL1 1 table1Stab1 = 20544 / 10000 := by
  have hsum : ∀ w : Fin 5 → ℝ, stencilOffDiagL1 1 w = |w 0| + |w 2| + |w 3| + |w 4| := fun w ↦ by
    have h := stencilSpectralExcursion_eq_sum_abs 1 w
    rw [stencilSpectralExcursion_def, Fin.sum_univ_five] at h; linarith
  refine ⟨?_, ?_, ?_⟩ <;> · rw [hsum]; norm_num [table1Std1, table1Acc1, table1Stab1]
/-- Exact off-diagonal $\ell^1$ Gershgorin factors at node `2` across the three SSP-RK3 boundary
closure variants: `3 / 2` (standard), `69372 / 10000` (accuracy-only), and `45491 / 10000`
(stability-augmented). -/
theorem table1_row2_offDiagL1_values :
    stencilOffDiagL1 2 table1Std2 = 3 / 2 ∧ stencilOffDiagL1 2 table1Acc2 = 69372 / 10000 ∧
      stencilOffDiagL1 2 table1Stab2 = 45491 / 10000 := by
  have hsum : ∀ w : Fin 5 → ℝ, stencilOffDiagL1 2 w = |w 0| + |w 1| + |w 3| + |w 4| := fun w ↦ by
    have h := stencilSpectralExcursion_eq_sum_abs 2 w
    rw [stencilSpectralExcursion_def, Fin.sum_univ_five] at h; linarith
  refine ⟨?_, ?_, ?_⟩ <;> · rw [hsum]; norm_num [table1Std2, table1Acc2, table1Stab2]
/-- Exact spectral excursions `|w m| + ∑_{j ≠ m} |w j|` at nodes `1` and `2` across the three
SSP-RK3 boundary closure variants. -/
theorem table1_spectralExcursion_values :
    stencilSpectralExcursion 1 table1Std1 = 4 ∧
      stencilSpectralExcursion 1 table1Acc1 = 70745 / 10000 ∧
      stencilSpectralExcursion 1 table1Stab1 = 39605 / 10000 ∧
      stencilSpectralExcursion 2 table1Std2 = 2 ∧
      stencilSpectralExcursion 2 table1Acc2 = 95425 / 10000 ∧
      stencilSpectralExcursion 2 table1Stab2 = 57069 / 10000 := by
  simp only [stencilSpectralExcursion_eq_sum_abs, Fin.sum_univ_five]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [table1Std1, table1Acc1, table1Stab1, table1Std2, table1Acc2, table1Stab2]
/-- For `5 ≤ N` and `0 < Δx`, the row-1 off-diagonal Gershgorin radius of `semiDiscreteMatrix` for
the accuracy-only closure strictly exceeds both the standard and stability-augmented closures. -/
theorem table1_row1_gershgorinRadius_strict_comparison {N : ℕ} (hN : 5 ≤ N) {Δx : ℝ}
    (hΔx : 0 < Δx) :
    let r₁ : Fin N := ⟨1, by omega⟩
    let MStd := (semiDiscreteMatrix N table1Std1 table1Std2 Δx).map Complex.ofReal
    let MAcc := (semiDiscreteMatrix N table1Acc1 table1Acc2 Δx).map Complex.ofReal
    let MStab := (semiDiscreteMatrix N table1Stab1 table1Stab2 Δx).map Complex.ofReal
    gershgorinRadius MStd r₁ < gershgorinRadius MAcc r₁ ∧
      gershgorinRadius MStab r₁ < gershgorinRadius MAcc r₁ := by
  intro r₁ MStd MAcc MStab
  rw [(semiDiscreteMatrix_row_one_gershgorin hN table1Std1 table1Std2 hΔx).1,
    (semiDiscreteMatrix_row_one_gershgorin hN table1Acc1 table1Acc2 hΔx).1,
    (semiDiscreteMatrix_row_one_gershgorin hN table1Stab1 table1Stab2 hΔx).1]
  obtain ⟨hstd, hacc, hstab⟩ := table1_row1_offDiagL1_values; rw [hstd, hacc, hstab]
  have hinv : 0 < Δx⁻¹ := inv_pos.mpr hΔx
  exact ⟨mul_lt_mul_of_pos_left (by norm_num) hinv, mul_lt_mul_of_pos_left (by norm_num) hinv⟩
/-- For `5 ≤ N` and `0 < Δx`, the row-2 off-diagonal Gershgorin radius of `semiDiscreteMatrix` for
the accuracy-only closure strictly exceeds both the standard and stability-augmented closures. -/
theorem table1_row2_gershgorinRadius_strict_comparison {N : ℕ} (hN : 5 ≤ N) {Δx : ℝ}
    (hΔx : 0 < Δx) :
    let r₂ : Fin N := ⟨2, by omega⟩
    let MStd := (semiDiscreteMatrix N table1Std1 table1Std2 Δx).map Complex.ofReal
    let MAcc := (semiDiscreteMatrix N table1Acc1 table1Acc2 Δx).map Complex.ofReal
    let MStab := (semiDiscreteMatrix N table1Stab1 table1Stab2 Δx).map Complex.ofReal
    gershgorinRadius MStd r₂ < gershgorinRadius MAcc r₂ ∧
      gershgorinRadius MStab r₂ < gershgorinRadius MAcc r₂ := by
  intro r₂ MStd MAcc MStab
  rw [(semiDiscreteMatrix_row_two_gershgorin hN table1Std1 table1Std2 hΔx).1,
    (semiDiscreteMatrix_row_two_gershgorin hN table1Acc1 table1Acc2 hΔx).1,
    (semiDiscreteMatrix_row_two_gershgorin hN table1Stab1 table1Stab2 hΔx).1]
  obtain ⟨hstd, hacc, hstab⟩ := table1_row2_offDiagL1_values; rw [hstd, hacc, hstab]
  have hinv : 0 < Δx⁻¹ := inv_pos.mpr hΔx
  exact ⟨mul_lt_mul_of_pos_left (by norm_num) hinv, mul_lt_mul_of_pos_left (by norm_num) hinv⟩
/-- For `5 ≤ N` and `0 < Δx`, the row-1 total spectral excursion `‖M 1 1‖ + gershgorinRadius M 1`
of the accuracy-only closure strictly exceeds both the standard and stability-augmented closures
(with the stability-augmented excursion strictly tighter than even the standard Taylor closure). -/
theorem table1_row1_spectralExcursion_strict_comparison {N : ℕ} (hN : 5 ≤ N) {Δx : ℝ}
    (hΔx : 0 < Δx) :
    let r₁ : Fin N := ⟨1, by omega⟩
    let MStd := (semiDiscreteMatrix N table1Std1 table1Std2 Δx).map Complex.ofReal
    let MAcc := (semiDiscreteMatrix N table1Acc1 table1Acc2 Δx).map Complex.ofReal
    let MStab := (semiDiscreteMatrix N table1Stab1 table1Stab2 Δx).map Complex.ofReal
    ‖MStab r₁ r₁‖ + gershgorinRadius MStab r₁ < ‖MStd r₁ r₁‖ + gershgorinRadius MStd r₁ ∧
      ‖MStd r₁ r₁‖ + gershgorinRadius MStd r₁ < ‖MAcc r₁ r₁‖ + gershgorinRadius MAcc r₁ ∧
      ‖MStab r₁ r₁‖ + gershgorinRadius MStab r₁ < ‖MAcc r₁ r₁‖ + gershgorinRadius MAcc r₁ := by
  intro r₁ MStd MAcc MStab
  rw [(semiDiscreteMatrix_row_one_gershgorin hN table1Std1 table1Std2 hΔx).2,
    (semiDiscreteMatrix_row_one_gershgorin hN table1Acc1 table1Acc2 hΔx).2,
    (semiDiscreteMatrix_row_one_gershgorin hN table1Stab1 table1Stab2 hΔx).2]
  obtain ⟨hstd1, hacc1, hstab1, _, _, _⟩ := table1_spectralExcursion_values
  rw [hstd1, hacc1, hstab1]
  have hinv : 0 < Δx⁻¹ := inv_pos.mpr hΔx
  exact ⟨mul_lt_mul_of_pos_left (by norm_num) hinv, mul_lt_mul_of_pos_left (by norm_num) hinv,
    mul_lt_mul_of_pos_left (by norm_num) hinv⟩
/-- For `5 ≤ N` and `0 < Δx`, the row-2 total spectral excursion `‖M 2 2‖ + gershgorinRadius M 2`
of the accuracy-only closure strictly exceeds both the standard and stability-augmented closures. -/
theorem table1_row2_spectralExcursion_strict_comparison {N : ℕ} (hN : 5 ≤ N) {Δx : ℝ}
    (hΔx : 0 < Δx) :
    let r₂ : Fin N := ⟨2, by omega⟩
    let MStd := (semiDiscreteMatrix N table1Std1 table1Std2 Δx).map Complex.ofReal
    let MAcc := (semiDiscreteMatrix N table1Acc1 table1Acc2 Δx).map Complex.ofReal
    let MStab := (semiDiscreteMatrix N table1Stab1 table1Stab2 Δx).map Complex.ofReal
    ‖MStd r₂ r₂‖ + gershgorinRadius MStd r₂ < ‖MAcc r₂ r₂‖ + gershgorinRadius MAcc r₂ ∧
      ‖MStab r₂ r₂‖ + gershgorinRadius MStab r₂ < ‖MAcc r₂ r₂‖ + gershgorinRadius MAcc r₂ := by
  intro r₂ MStd MAcc MStab
  rw [(semiDiscreteMatrix_row_two_gershgorin hN table1Std1 table1Std2 hΔx).2,
    (semiDiscreteMatrix_row_two_gershgorin hN table1Acc1 table1Acc2 hΔx).2,
    (semiDiscreteMatrix_row_two_gershgorin hN table1Stab1 table1Stab2 hΔx).2]
  obtain ⟨_, _, _, hstd2, hacc2, hstab2⟩ := table1_spectralExcursion_values
  rw [hstd2, hacc2, hstab2]
  have hinv : 0 < Δx⁻¹ := inv_pos.mpr hΔx
  exact ⟨mul_lt_mul_of_pos_left (by norm_num) hinv, mul_lt_mul_of_pos_left (by norm_num) hinv⟩

/-! ### 4. Linearised 1D Supersonic Euler Equations and Modal Diagonalisation -/

/-- Isentropic acoustic sound speed $c_0 = \sqrt{\gamma p_0 / \rho_0}$. -/
noncomputable def soundSpeed (ρ₀ p₀ γ : ℝ) : ℝ := Real.sqrt (γ * p₀ / ρ₀)
lemma soundSpeed_def (ρ₀ p₀ γ : ℝ) : soundSpeed ρ₀ p₀ γ = Real.sqrt (γ * p₀ / ρ₀) := rfl
/-- Non-negativity of `soundSpeed`. -/
theorem soundSpeed_nonneg (ρ₀ p₀ γ : ℝ) : 0 ≤ soundSpeed ρ₀ p₀ γ := Real.sqrt_nonneg _
/-- Strict positivity of `soundSpeed` on any thermodynamic state `0 < ρ₀`, `0 < p₀`, `0 < γ`. -/
theorem soundSpeed_pos {ρ₀ p₀ γ : ℝ} (hρ : 0 < ρ₀) (hp : 0 < p₀) (hγ : 0 < γ) :
    0 < soundSpeed ρ₀ p₀ γ := Real.sqrt_pos.mpr (div_pos (mul_pos hγ hp) hρ)
/-- Squared acoustic sound speed `(soundSpeed ρ₀ p₀ γ) ^ 2 = γ * p₀ / ρ₀` for `0 < ρ₀` and
`0 ≤ γ * p₀`. -/
theorem soundSpeed_sq {ρ₀ p₀ γ : ℝ} (hρ : 0 < ρ₀) (hγp : 0 ≤ γ * p₀) :
    (soundSpeed ρ₀ p₀ γ) ^ 2 = γ * p₀ / ρ₀ := Real.sq_sqrt (div_nonneg hγp hρ.le)
/-- The `3 × 3` primitive-perturbation flux matrix of the one-dimensional linearised Euler
equations around uniform state `(ρ₀, u₀, p₀)` with adiabatic index `γ`, having rows
`(u₀, ρ₀, 0)`, `(0, u₀, ρ₀⁻¹)`, and `(0, γ * p₀, u₀)`. -/
noncomputable def linearizedEulerMatrix (ρ₀ u₀ p₀ γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => u₀ | 0, 1 => ρ₀ | 1, 1 => u₀ | 1, 2 => ρ₀⁻¹
    | 2, 1 => γ * p₀ | 2, 2 => u₀ | _, _ => 0
lemma linearizedEulerMatrix_def (ρ₀ u₀ p₀ γ : ℝ) :
    linearizedEulerMatrix ρ₀ u₀ p₀ γ = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => u₀ | 0, 1 => ρ₀ | 1, 1 => u₀ | 1, 2 => ρ₀⁻¹
      | 2, 1 => γ * p₀ | 2, 2 => u₀ | _, _ => 0 := rfl
@[simp, grind =] lemma linearizedEulerMatrix_zero_zero (ρ₀ u₀ p₀ γ : ℝ) :
    linearizedEulerMatrix ρ₀ u₀ p₀ γ 0 0 = u₀ := rfl
@[simp, grind =] lemma linearizedEulerMatrix_zero_one (ρ₀ u₀ p₀ γ : ℝ) :
    linearizedEulerMatrix ρ₀ u₀ p₀ γ 0 1 = ρ₀ := rfl
@[simp, grind =] lemma linearizedEulerMatrix_zero_two (ρ₀ u₀ p₀ γ : ℝ) :
    linearizedEulerMatrix ρ₀ u₀ p₀ γ 0 2 = 0 := rfl
@[simp, grind =] lemma linearizedEulerMatrix_one_zero (ρ₀ u₀ p₀ γ : ℝ) :
    linearizedEulerMatrix ρ₀ u₀ p₀ γ 1 0 = 0 := rfl
@[simp, grind =] lemma linearizedEulerMatrix_one_one (ρ₀ u₀ p₀ γ : ℝ) :
    linearizedEulerMatrix ρ₀ u₀ p₀ γ 1 1 = u₀ := rfl
@[simp, grind =] lemma linearizedEulerMatrix_one_two (ρ₀ u₀ p₀ γ : ℝ) :
    linearizedEulerMatrix ρ₀ u₀ p₀ γ 1 2 = ρ₀⁻¹ := rfl
@[simp, grind =] lemma linearizedEulerMatrix_two_zero (ρ₀ u₀ p₀ γ : ℝ) :
    linearizedEulerMatrix ρ₀ u₀ p₀ γ 2 0 = 0 := rfl
@[simp, grind =] lemma linearizedEulerMatrix_two_one (ρ₀ u₀ p₀ γ : ℝ) :
    linearizedEulerMatrix ρ₀ u₀ p₀ γ 2 1 = γ * p₀ := rfl
@[simp, grind =] lemma linearizedEulerMatrix_two_two (ρ₀ u₀ p₀ γ : ℝ) :
    linearizedEulerMatrix ρ₀ u₀ p₀ γ 2 2 = u₀ := rfl
/-- Characteristic determinant factorisation of `linearizedEulerMatrix`: for `0 < ρ₀` and
`0 ≤ γ * p₀`, `det(μ I_3 - A) = (μ - (u₀ - c₀)) * (μ - u₀) * (μ - (u₀ + c₀))`. -/
theorem det_sub_linearizedEulerMatrix {ρ₀ u₀ p₀ γ : ℝ} (hρ : 0 < ρ₀) (hγp : 0 ≤ γ * p₀)
    (μ : ℝ) :
    ((μ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) - linearizedEulerMatrix ρ₀ u₀ p₀ γ).det =
      (μ - (u₀ - soundSpeed ρ₀ p₀ γ)) * (μ - u₀) * (μ - (u₀ + soundSpeed ρ₀ p₀ γ)) := by
  have hdiv : ρ₀⁻¹ * (γ * p₀) = (soundSpeed ρ₀ p₀ γ) ^ 2 := by
    rw [soundSpeed_sq hρ hγp, div_eq_inv_mul]
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Fin.isValue, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2),
    Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0),
    Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2),
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1),
    linearizedEulerMatrix_zero_zero, linearizedEulerMatrix_zero_one,
    linearizedEulerMatrix_zero_two, linearizedEulerMatrix_one_zero,
    linearizedEulerMatrix_one_one, linearizedEulerMatrix_one_two,
    linearizedEulerMatrix_two_zero, linearizedEulerMatrix_two_one,
    linearizedEulerMatrix_two_two]
  linear_combination -(μ - u₀) * hdiv
/-- Exact eigenvalue spectrum of `linearizedEulerMatrix`: for `0 < ρ₀`, `0 < p₀`, `0 < γ`, the
eigenvalues of `A` are precisely `u₀ - c₀`, `u₀`, and `u₀ + c₀`. -/
theorem hasEigenvalue_linearizedEulerMatrix_iff {ρ₀ u₀ p₀ γ : ℝ} (hρ : 0 < ρ₀) (hp : 0 < p₀)
    (hγ : 0 < γ) {μ : ℝ} :
    Module.End.HasEigenvalue (Matrix.toLin' (linearizedEulerMatrix ρ₀ u₀ p₀ γ)) μ ↔
      μ = u₀ - soundSpeed ρ₀ p₀ γ ∨ μ = u₀ ∨ μ = u₀ + soundSpeed ρ₀ p₀ γ := by
  let A := linearizedEulerMatrix ρ₀ u₀ p₀ γ
  have hlin : Matrix.toLin' A - μ • (1 : Module.End ℝ (Fin 3 → ℝ)) =
      -Matrix.toLin' ((μ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) - A) := by ext v i; simp
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, hlin, LinearMap.ker_neg,
    ← LinearMap.det_eq_zero_iff_ker_ne_bot, LinearMap.det_toLin',
    det_sub_linearizedEulerMatrix hρ (mul_nonneg hγ.le hp.le) μ]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]
/-- Under supersonic flow (`soundSpeed ρ₀ p₀ γ < u₀`) with `0 < ρ₀`, `0 < p₀`, `0 < γ`, all three
characteristic speeds `u₀ - c₀ < u₀ < u₀ + c₀` are strictly positive and pairwise distinct, and
every eigenvalue of `linearizedEulerMatrix ρ₀ u₀ p₀ γ` is strictly positive. -/
theorem supersonic_eigenvalues_pos {ρ₀ u₀ p₀ γ : ℝ} (hρ : 0 < ρ₀) (hp : 0 < p₀) (hγ : 0 < γ)
    (hsup : soundSpeed ρ₀ p₀ γ < u₀) :
    let c₀ := soundSpeed ρ₀ p₀ γ
    0 < u₀ - c₀ ∧ u₀ - c₀ < u₀ ∧ u₀ < u₀ + c₀ ∧
      u₀ - c₀ ≠ u₀ ∧ u₀ ≠ u₀ + c₀ ∧ u₀ - c₀ ≠ u₀ + c₀ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (linearizedEulerMatrix ρ₀ u₀ p₀ γ)) μ →
        0 < μ := by
  intro c₀; have hc : 0 < c₀ := soundSpeed_pos hρ hp hγ
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro μ hμ
  rcases (hasEigenvalue_linearizedEulerMatrix_iff hρ hp hγ).mp hμ with rfl | rfl | rfl <;> linarith
/-- Tight rational enclosures for the supersonic Euler benchmark state
`(ρ₀, u₀, p₀) = (1, 5 / 2, 1)` with `γ = 7 / 5`:
`1.18 < c₀ < 1.19`, `1.31 < u₀ - c₀ < 1.32`, and `3.68 < u₀ + c₀ < 3.69` (confirming supersonic
positivity of all three characteristic speeds). -/
theorem benchmark_euler_eigenvalue_bounds :
    let c₀ := soundSpeed 1 1 (7 / 5)
    118 / 100 < c₀ ∧ c₀ < 119 / 100 ∧
      (131 / 100 < 5 / 2 - c₀ ∧ 5 / 2 - c₀ < 132 / 100) ∧
      (368 / 100 < 5 / 2 + c₀ ∧ 5 / 2 + c₀ < 369 / 100) ∧
      (∀ μ : ℝ,
        Module.End.HasEigenvalue (Matrix.toLin' (linearizedEulerMatrix 1 (5 / 2) 1 (7 / 5))) μ →
          0 < μ) := by
  intro c₀
  have hc_lo : (118 / 100 : ℝ) < c₀ := by
    dsimp only [c₀]; rw [soundSpeed_def, Real.lt_sqrt (by norm_num)]; norm_num
  have hc_hi : c₀ < 119 / 100 := by
    dsimp only [c₀]; rw [soundSpeed_def, Real.sqrt_lt' (by norm_num)]; norm_num
  have hsup : soundSpeed 1 1 (7 / 5) < 5 / 2 := by change c₀ < 5 / 2; linarith
  have hpos := (supersonic_eigenvalues_pos (ρ₀ := 1) (u₀ := 5 / 2) (p₀ := 1) (γ := 7 / 5)
    (by norm_num) (by norm_num) (by norm_num) hsup).2.2.2.2.2.2
  exact ⟨hc_lo, hc_hi, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hpos⟩
/-- Right acoustic-entropy modal matrix `R` of the 1D linearised Euler system, with columns
`(1, -c₀ / ρ₀, c₀^2)ᵀ`, `(1, 0, 0)ᵀ`, and `(1, c₀ / ρ₀, c₀^2)ᵀ` where `c₀ = soundSpeed ρ₀ p₀ γ`. -/
noncomputable def eulerRightEigenmatrix (ρ₀ p₀ γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c₀ := soundSpeed ρ₀ p₀ γ
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, _ => 1 | 1, 0 => -c₀ / ρ₀ | 1, 2 => c₀ / ρ₀
    | 2, 0 => c₀ ^ 2 | 2, 2 => c₀ ^ 2 | _, _ => 0
lemma eulerRightEigenmatrix_def (ρ₀ p₀ γ : ℝ) :
    eulerRightEigenmatrix ρ₀ p₀ γ =
      let c₀ := soundSpeed ρ₀ p₀ γ
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, _ => 1 | 1, 0 => -c₀ / ρ₀ | 1, 2 => c₀ / ρ₀
        | 2, 0 => c₀ ^ 2 | 2, 2 => c₀ ^ 2 | _, _ => 0 := rfl
/-- Left acoustic-entropy modal matrix `L = R⁻¹` of the 1D linearised Euler system, with rows
`(0, -ρ₀ / (2 c₀), 1 / (2 c₀^2))`, `(1, 0, -1 / c₀^2)`, and `(0, ρ₀ / (2 c₀), 1 / (2 c₀^2))`. -/
noncomputable def eulerLeftEigenmatrix (ρ₀ p₀ γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c₀ := soundSpeed ρ₀ p₀ γ
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => -ρ₀ / (2 * c₀) | 0, 2 => 1 / (2 * c₀ ^ 2) | 1, 0 => 1
    | 1, 2 => -1 / c₀ ^ 2 | 2, 1 => ρ₀ / (2 * c₀) | 2, 2 => 1 / (2 * c₀ ^ 2) | _, _ => 0
lemma eulerLeftEigenmatrix_def (ρ₀ p₀ γ : ℝ) :
    eulerLeftEigenmatrix ρ₀ p₀ γ =
      let c₀ := soundSpeed ρ₀ p₀ γ
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 1 => -ρ₀ / (2 * c₀) | 0, 2 => 1 / (2 * c₀ ^ 2) | 1, 0 => 1
        | 1, 2 => -1 / c₀ ^ 2 | 2, 1 => ρ₀ / (2 * c₀) | 2, 2 => 1 / (2 * c₀ ^ 2) | _, _ => 0 := rfl
/-- Left-right modal inversion identity `L * R = I_3` for `0 < ρ₀`, `0 < p₀`, `0 < γ`. -/
theorem eulerLeftEigenmatrix_mul_right {ρ₀ p₀ γ : ℝ} (hρ : 0 < ρ₀) (hp : 0 < p₀) (hγ : 0 < γ) :
    eulerLeftEigenmatrix ρ₀ p₀ γ * eulerRightEigenmatrix ρ₀ p₀ γ = 1 := by
  have hc : soundSpeed ρ₀ p₀ γ ≠ 0 := (soundSpeed_pos hρ hp hγ).ne'
  have hρ0 : ρ₀ ≠ 0 := hρ.ne'
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [eulerLeftEigenmatrix, eulerRightEigenmatrix] <;> field_simp [hc, hρ0] <;> ring
/-- Right-left modal inversion identity `R * L = I_3` for `0 < ρ₀`, `0 < p₀`, `0 < γ`. -/
theorem eulerRightEigenmatrix_mul_left {ρ₀ p₀ γ : ℝ} (hρ : 0 < ρ₀) (hp : 0 < p₀) (hγ : 0 < γ) :
    eulerRightEigenmatrix ρ₀ p₀ γ * eulerLeftEigenmatrix ρ₀ p₀ γ = 1 := by
  have hc : soundSpeed ρ₀ p₀ γ ≠ 0 := (soundSpeed_pos hρ hp hγ).ne'
  have hρ0 : ρ₀ ≠ 0 := hρ.ne'
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [eulerLeftEigenmatrix, eulerRightEigenmatrix] <;> field_simp [hc, hρ0] <;> ring
/-- Right eigenmatrix intertwining identity `A * R = R * diag(u₀ - c₀, u₀, u₀ + c₀)` for `0 < ρ₀`,
`0 < p₀`, `0 < γ`. -/
theorem linearizedEulerMatrix_mul_right {ρ₀ u₀ p₀ γ : ℝ} (hρ : 0 < ρ₀) (hp : 0 < p₀)
    (hγ : 0 < γ) :
    linearizedEulerMatrix ρ₀ u₀ p₀ γ * eulerRightEigenmatrix ρ₀ p₀ γ =
      eulerRightEigenmatrix ρ₀ p₀ γ *
        Matrix.diagonal (fun i : Fin 3 ↦
          match i.1 with
          | 0 => u₀ - soundSpeed ρ₀ p₀ γ | 1 => u₀ | _ => u₀ + soundSpeed ρ₀ p₀ γ) := by
  have hρ0 : ρ₀ ≠ 0 := hρ.ne'
  have hc2 : γ * p₀ = ρ₀ * (soundSpeed ρ₀ p₀ γ) ^ 2 := by
    rw [soundSpeed_sq hρ (mul_nonneg hγ.le hp.le), mul_div_cancel₀ _ hρ0]
  ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [linearizedEulerMatrix, eulerRightEigenmatrix, hc2] <;> field_simp [hρ0] <;> ring
/-- **Characteristic Modal Diagonalisation of the Linearised 1D Euler Matrix**: for `0 < ρ₀`,
`0 < p₀`, `0 < γ`, `L * A * R = diag(u₀ - c₀, u₀, u₀ + c₀)` decouples the primitive Euler system
into three independent scalar characteristic advection modes. -/
theorem eulerModal_diagonalization {ρ₀ u₀ p₀ γ : ℝ} (hρ : 0 < ρ₀) (hp : 0 < p₀) (hγ : 0 < γ) :
    eulerLeftEigenmatrix ρ₀ p₀ γ * linearizedEulerMatrix ρ₀ u₀ p₀ γ *
        eulerRightEigenmatrix ρ₀ p₀ γ =
      Matrix.diagonal (fun i : Fin 3 ↦
        match i.1 with
        | 0 => u₀ - soundSpeed ρ₀ p₀ γ | 1 => u₀ | _ => u₀ + soundSpeed ρ₀ p₀ γ) := by
  rw [Matrix.mul_assoc, linearizedEulerMatrix_mul_right hρ hp hγ, ← Matrix.mul_assoc,
    eulerLeftEigenmatrix_mul_right hρ hp hγ, Matrix.one_mul]
/-- Left eigenmatrix intertwining identity `L * A = diag(u₀ - c₀, u₀, u₀ + c₀) * L` for `0 < ρ₀`,
`0 < p₀`, `0 < γ`. -/
theorem eulerLeftEigenmatrix_mul_linearizedEulerMatrix {ρ₀ u₀ p₀ γ : ℝ} (hρ : 0 < ρ₀)
    (hp : 0 < p₀) (hγ : 0 < γ) :
    eulerLeftEigenmatrix ρ₀ p₀ γ * linearizedEulerMatrix ρ₀ u₀ p₀ γ =
      Matrix.diagonal (fun i : Fin 3 ↦
        match i.1 with
        | 0 => u₀ - soundSpeed ρ₀ p₀ γ | 1 => u₀ | _ => u₀ + soundSpeed ρ₀ p₀ γ) *
        eulerLeftEigenmatrix ρ₀ p₀ γ := by
  calc
    eulerLeftEigenmatrix ρ₀ p₀ γ * linearizedEulerMatrix ρ₀ u₀ p₀ γ
      = (eulerLeftEigenmatrix ρ₀ p₀ γ * linearizedEulerMatrix ρ₀ u₀ p₀ γ *
          eulerRightEigenmatrix ρ₀ p₀ γ) * eulerLeftEigenmatrix ρ₀ p₀ γ := by
        rw [Matrix.mul_assoc, eulerRightEigenmatrix_mul_left hρ hp hγ, Matrix.mul_one]
    _ = Matrix.diagonal (fun i : Fin 3 ↦
          match i.1 with
          | 0 => u₀ - soundSpeed ρ₀ p₀ γ | 1 => u₀ | _ => u₀ + soundSpeed ρ₀ p₀ γ) *
          eulerLeftEigenmatrix ρ₀ p₀ γ := by
        rw [eulerModal_diagonalization hρ hp hγ]

end Papers.arxiv_2604_09183
