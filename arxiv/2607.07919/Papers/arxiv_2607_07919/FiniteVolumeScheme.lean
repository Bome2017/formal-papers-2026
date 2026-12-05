module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Wang, Chun Liu, Wenrui Hao, "Learning
   the Energy Landscapes of Dynamical Systems via Energetic Variational Optimal Transport under
   Data Quantity--Quality Trade-offs", arXiv:2607.07919, https://arxiv.org/abs/2607.07919.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity

/-!
# Finite-Volume Fokker--Planck Discretization and Discrete Mass Conservation

This module formalizes the uniform Cartesian grid, Donor-Cell upwind convection flux, second-order
central-difference Laplacian (including 2D 5-point and 3D 7-point stencils), even ghost-cell
boundary reflection, zero-flux boundary step, and
exact discrete mass conservation from Appendix A.5 of `arXiv:2607.07919`
(`v1`).

## Main declarations

* `Papers.arxiv_2607_07919.FVMGridIndex`, `Papers.arxiv_2607_07919.fvmGridPoint`,
  `Papers.arxiv_2607_07919.fvmFaceMidpoint`, `Papers.arxiv_2607_07919.fvmDriftFaceField`, and
  `Papers.arxiv_2607_07919.euclidL1Norm`: uniform Cartesian grid and interface carriers.
* `Papers.arxiv_2607_07919.donorCellFlux`, `Papers.arxiv_2607_07919.centralDiffLaplacian`, and
  `Papers.arxiv_2607_07919.evenGhostExtend`: Donor-Cell upwind flux, central-difference Laplacian
  (`centralDiffLaplacian_two`, `centralDiffLaplacian_three`), and mirror ghost extension with
  homogeneous Neumann boundary stencil reduction
  (`centralDiffLaplacian_evenGhostExtend_left_boundary`).
* `Papers.arxiv_2607_07919.fvmInterfaceFlux`, `Papers.arxiv_2607_07919.fvmStep`,
  `Papers.arxiv_2607_07919.fvmGhostStep`,
  `Papers.arxiv_2607_07919.fvmStep_eq_fvmGhostStep_of_zeroNormalBoundaryDrift`, and
  `Papers.arxiv_2607_07919.sum_fvmStep_eq_sum`: zero-flux vs ghost-reflection equivalence and
  exact discrete mass conservation across arbitrary time steps.

## Source correspondence

* Appendix A.5, `\label{alg:fp_solver}` and 2D/3D stencils (`arXiv:2607.07919`, `ws-m3as.tex`,
  lines 619--665): `donorCellFlux`, `centralDiffLaplacian`, `centralDiffLaplacian_two`,
  `centralDiffLaplacian_three`, `fvmStep`, `fvmGhostStep`.
* Appendix A.5, `\label{eq:ghost_2d}` and `\label{eq:zeroflux}` (`arXiv:2607.07919`, `ws-m3as.tex`,
  lines 666--700): `evenGhostExtend`, `centralDiffLaplacian_evenGhostExtend_left_boundary`,
  `fvmInterfaceFlux_zero`, `fvmInterfaceFlux_succ_last`,
  `fvmStep_eq_fvmGhostStep_of_zeroNormalBoundaryDrift`, `sum_fvmStep_eq_sum`.

## Formalization Notes

None (see `Papers.arxiv_2607_07919.FiniteVolumeStability` for the time-step CFL stability
analysis).
-/

public section

namespace Papers.arxiv_2607_07919

/-! ### 1. Uniform Cartesian Grid and Interface Carriers -/

/-- Active multi-index on a $d$-dimensional tensor-product Cartesian grid with $N_k + 1$ nodes
$\{0, 1, \dots, N_k\}$ along coordinate axis $k$. -/
abbrev FVMGridIndex {d : ℕ} (N : Fin d → ℕ) : Type :=
  ∀ k : Fin d, Fin (N k + 1)

/-- Canonical embedding of an active grid multi-index into the integer lattice `Fin d → ℤ`. -/
def fvmIntIndex {d : ℕ} {N : Fin d → ℕ} (idx : FVMGridIndex N) : Fin d → ℤ :=
  fun k ↦ (idx k : ℕ)

theorem fvmIntIndex_def {d : ℕ} {N : Fin d → ℕ} (idx : FVMGridIndex N) :
    fvmIntIndex idx = fun k ↦ ((idx k : ℕ) : ℤ) := by rfl

@[simp, grind =]
theorem fvmIntIndex_apply {d : ℕ} {N : Fin d → ℕ} (idx : FVMGridIndex N) (k : Fin d) :
    fvmIntIndex idx k = (idx k : ℕ) := by rfl

/-- Constructor for a two-dimensional grid index `(i, j) : FVMGridIndex N`. -/
def fvmIdx2 {N : Fin 2 → ℕ} (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1)) : FVMGridIndex N :=
  Fin.cons i (Fin.cons j (fun x ↦ x.elim0))

theorem fvmIdx2_def {N : Fin 2 → ℕ} (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1)) :
    fvmIdx2 i j = Fin.cons i (Fin.cons j (fun x ↦ x.elim0)) := by rfl

@[simp, grind =]
theorem fvmIdx2_zero {N : Fin 2 → ℕ} (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1)) :
    fvmIdx2 i j 0 = i := by rfl

@[simp, grind =]
theorem fvmIdx2_one {N : Fin 2 → ℕ} (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1)) :
    fvmIdx2 i j 1 = j := by rfl

@[simp, grind =]
theorem fvmIntIndex_fvmIdx2 {N : Fin 2 → ℕ} (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1)) :
    fvmIntIndex (fvmIdx2 i j) = ![(i : ℤ), (j : ℤ)] := by
  funext k; fin_cases k <;> rfl

/-- Constructor for a three-dimensional grid index `(i, j, k) : FVMGridIndex N`. -/
def fvmIdx3 {N : Fin 3 → ℕ} (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1)) (k : Fin (N 2 + 1)) :
    FVMGridIndex N :=
  Fin.cons i (Fin.cons j (Fin.cons k (fun x ↦ x.elim0)))

theorem fvmIdx3_def {N : Fin 3 → ℕ} (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1)) (k : Fin (N 2 + 1)) :
    fvmIdx3 i j k = Fin.cons i (Fin.cons j (Fin.cons k (fun x ↦ x.elim0))) := by rfl

@[simp, grind =]
theorem fvmIdx3_zero {N : Fin 3 → ℕ} (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1)) (k : Fin (N 2 + 1)) :
    fvmIdx3 i j k 0 = i := by rfl

@[simp, grind =]
theorem fvmIdx3_one {N : Fin 3 → ℕ} (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1)) (k : Fin (N 2 + 1)) :
    fvmIdx3 i j k 1 = j := by rfl

@[simp, grind =]
theorem fvmIdx3_two {N : Fin 3 → ℕ} (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1)) (k : Fin (N 2 + 1)) :
    fvmIdx3 i j k 2 = k := by rfl

@[simp, grind =]
theorem fvmIntIndex_fvmIdx3 {N : Fin 3 → ℕ} (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1))
    (k : Fin (N 2 + 1)) :
    fvmIntIndex (fvmIdx3 i j k) = ![(i : ℤ), (j : ℤ), (k : ℤ)] := by
  funext l; fin_cases l <;> rfl

/-- Physical grid node $x_{\mathbf{i}} = x_0 + h \mathbf{i}$ in `EuclideanSpace ℝ (Fin d)`
associated with grid index `idx : FVMGridIndex N` and uniform mesh spacing `h`. -/
noncomputable def fvmGridPoint {d : ℕ} {N : Fin d → ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (idx : FVMGridIndex N) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ x₀ k + ((idx k : ℕ) : ℝ) * h

theorem fvmGridPoint_def {d : ℕ} {N : Fin d → ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (idx : FVMGridIndex N) :
    fvmGridPoint x₀ h idx = WithLp.toLp 2 fun k ↦ x₀ k + ((idx k : ℕ) : ℝ) * h := by rfl

@[simp, grind =]
theorem fvmGridPoint_apply {d : ℕ} {N : Fin d → ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (idx : FVMGridIndex N) (k : Fin d) :
    fvmGridPoint x₀ h idx k = x₀ k + ((idx k : ℕ) : ℝ) * h := by rfl

/-- Physical midpoint $x_{z + \frac{1}{2} e_k}$ in `EuclideanSpace ℝ (Fin d)` of the cell face
orthogonal to axis `k` between integer lattice indices `z` and `Function.update z k (z k + 1)`. -/
noncomputable def fvmFaceMidpoint {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (k : Fin d) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun l ↦ x₀ l + ((z l : ℝ) + if l = k then (1 / 2 : ℝ) else 0) * h

theorem fvmFaceMidpoint_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (k : Fin d) (z : Fin d → ℤ) :
    fvmFaceMidpoint x₀ h k z =
      WithLp.toLp 2 fun l ↦ x₀ l + ((z l : ℝ) + if l = k then (1 / 2 : ℝ) else 0) * h := by rfl

@[simp, grind =]
theorem fvmFaceMidpoint_apply {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (k : Fin d) (z : Fin d → ℤ) (l : Fin d) :
    fvmFaceMidpoint x₀ h k z l = x₀ l + ((z l : ℝ) + if l = k then (1 / 2 : ℝ) else 0) * h := by
  rfl

/-- Normal drift velocity $a^k(x_{z + \frac{1}{2} e_k})$ induced on cell interfaces by an ambient
vector field `a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def fvmDriftFaceField {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin d) (z : Fin d → ℤ) : ℝ :=
  a (fvmFaceMidpoint x₀ h k z) k

theorem fvmDriftFaceField_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin d) (z : Fin d → ℤ) :
    fvmDriftFaceField x₀ h a k z = a (fvmFaceMidpoint x₀ h k z) k := by rfl

/-- Coordinate $\ell^1$-norm $\|v\|_1 = \sum_{k=0}^{d-1} |v_k|$ of a vector in
`EuclideanSpace ℝ (Fin d)`. -/
def euclidL1Norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, |v k|

theorem euclidL1Norm_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    euclidL1Norm v = ∑ k : Fin d, |v k| := by rfl

/-- The coordinate $\ell^1$-norm `euclidL1Norm` is nonnegative. -/
theorem euclidL1Norm_nonneg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ euclidL1Norm v :=
  Finset.sum_nonneg fun k _ ↦ abs_nonneg (v k)

/-- Every coordinate magnitude `|v k|` is bounded above by `euclidL1Norm v`. -/
theorem abs_apply_le_euclidL1Norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |v k| ≤ euclidL1Norm v :=
  Finset.single_le_sum (fun l _ ↦ abs_nonneg (v l)) (Finset.mem_univ k)

/-! ### 2. Donor-Cell Upwind Numerical Flux -/

/-- Donor-Cell first-order upwind convective flux
$F = \max(a_{\mathrm{face}}, 0)\,\rho_{\mathrm{left}} +
\min(a_{\mathrm{face}}, 0)\,\rho_{\mathrm{right}}$ across a cell interface. -/
def donorCellFlux (aFace ρLeft ρRight : ℝ) : ℝ :=
  max aFace 0 * ρLeft + min aFace 0 * ρRight

theorem donorCellFlux_def (aFace ρLeft ρRight : ℝ) :
    donorCellFlux aFace ρLeft ρRight = max aFace 0 * ρLeft + min aFace 0 * ρRight := by rfl

/-- Nonnegative left-cell upwind weight $\max(a_{\mathrm{face}}, 0)$. -/
def donorCellLeftCoeff (aFace : ℝ) : ℝ := max aFace 0

theorem donorCellLeftCoeff_def (aFace : ℝ) : donorCellLeftCoeff aFace = max aFace 0 := by rfl

/-- Nonnegative right-to-left upwind weight $-\min(a_{\mathrm{face}}, 0)$. -/
def donorCellRightOutflow (aFace : ℝ) : ℝ := -min aFace 0

theorem donorCellRightOutflow_def (aFace : ℝ) :
    donorCellRightOutflow aFace = -min aFace 0 := by rfl

/-- The left-cell Donor-Cell coefficient is nonnegative. -/
theorem donorCellLeftCoeff_nonneg (aFace : ℝ) : 0 ≤ donorCellLeftCoeff aFace :=
  le_max_right aFace 0

/-- The opposite-sign right-cell Donor-Cell coefficient $-\min(a_{\mathrm{face}}, 0)$ is
nonnegative. -/
theorem donorCellRightOutflow_nonneg (aFace : ℝ) : 0 ≤ donorCellRightOutflow aFace := by
  rw [donorCellRightOutflow_def]; linarith [min_le_right aFace 0]

/-- Decomposition of `donorCellFlux` into nonnegative left-to-right and right-to-left transport
weights. -/
theorem donorCellFlux_eq_coeffs (aFace ρLeft ρRight : ℝ) :
    donorCellFlux aFace ρLeft ρRight =
      donorCellLeftCoeff aFace * ρLeft - donorCellRightOutflow aFace * ρRight := by
  rw [donorCellFlux_def, donorCellLeftCoeff_def, donorCellRightOutflow_def]; ring

@[simp, grind =]
theorem donorCellFlux_of_nonneg {aFace : ℝ} (ha : 0 ≤ aFace) (ρLeft ρRight : ℝ) :
    donorCellFlux aFace ρLeft ρRight = aFace * ρLeft := by
  rw [donorCellFlux_def, max_eq_left ha, min_eq_right ha]; ring

@[simp, grind =]
theorem donorCellFlux_of_nonpos {aFace : ℝ} (ha : aFace ≤ 0) (ρLeft ρRight : ℝ) :
    donorCellFlux aFace ρLeft ρRight = aFace * ρRight := by
  rw [donorCellFlux_def, max_eq_right ha, min_eq_left ha]; ring

/-- Vanishing of the Donor-Cell flux at zero interface velocity. -/
@[grind =]
theorem donorCellFlux_zero_left (ρLeft ρRight : ℝ) : donorCellFlux 0 ρLeft ρRight = 0 := by
  rw [donorCellFlux_def]; simp

/-- Vanishing of the Donor-Cell flux on zero left and right densities. -/
@[grind =]
theorem donorCellFlux_zero_densities (aFace : ℝ) : donorCellFlux aFace 0 0 = 0 := by
  rw [donorCellFlux_def]; ring

/-- Consistency of the Donor-Cell flux on equal left and right states. -/
@[simp, grind =]
theorem donorCellFlux_self (aFace ρ : ℝ) : donorCellFlux aFace ρ ρ = aFace * ρ := by
  rw [donorCellFlux_def, ← add_mul, max_add_min, add_zero]

/-- Additivity of `donorCellFlux` in the pair `(ρLeft, ρRight)` for fixed interface velocity. -/
theorem donorCellFlux_add_densities (aFace ρL₁ ρR₁ ρL₂ ρR₂ : ℝ) :
    donorCellFlux aFace (ρL₁ + ρL₂) (ρR₁ + ρR₂) =
      donorCellFlux aFace ρL₁ ρR₁ + donorCellFlux aFace ρL₂ ρR₂ := by
  rw [donorCellFlux_def, donorCellFlux_def, donorCellFlux_def]; ring

/-- Linearity of `donorCellFlux` under subtraction of density pairs. -/
theorem donorCellFlux_sub_densities (aFace ρL₁ ρR₁ ρL₂ ρR₂ : ℝ) :
    donorCellFlux aFace (ρL₁ - ρL₂) (ρR₁ - ρR₂) =
      donorCellFlux aFace ρL₁ ρR₁ - donorCellFlux aFace ρL₂ ρR₂ := by
  rw [donorCellFlux_def, donorCellFlux_def, donorCellFlux_def]; ring

/-- Homogeneity of `donorCellFlux` in the pair `(ρLeft, ρRight)` for fixed interface velocity. -/
theorem donorCellFlux_smul_densities (aFace c ρLeft ρRight : ℝ) :
    donorCellFlux aFace (c * ρLeft) (c * ρRight) = c * donorCellFlux aFace ρLeft ρRight := by
  rw [donorCellFlux_def, donorCellFlux_def]; ring

/-- `donorCellFlux` is monotone nondecreasing in its left state `ρLeft`. -/
theorem donorCellFlux_mono_left (aFace : ℝ) {ρL₁ ρL₂ : ℝ} (hL : ρL₁ ≤ ρL₂) (ρRight : ℝ) :
    donorCellFlux aFace ρL₁ ρRight ≤ donorCellFlux aFace ρL₂ ρRight := by
  rw [donorCellFlux_def, donorCellFlux_def]
  have hpos : 0 ≤ max aFace 0 := le_max_right aFace 0
  nlinarith

/-- `donorCellFlux` is monotone nonincreasing in its right state `ρRight`. -/
theorem donorCellFlux_anti_right (aFace ρLeft : ℝ) {ρR₁ ρR₂ : ℝ} (hR : ρR₁ ≤ ρR₂) :
    donorCellFlux aFace ρLeft ρR₂ ≤ donorCellFlux aFace ρLeft ρR₁ := by
  rw [donorCellFlux_def, donorCellFlux_def]
  have hneg : min aFace 0 ≤ 0 := min_le_right aFace 0
  nlinarith

/-! ### 3. Central-Difference Discrete Laplacian and Even Ghost-Cell Reflection -/

/-- Unscaled second-order central-difference Laplacian stencil
$(\Delta_h^{\mathrm{stencil}} \rho)_{\mathbf{i}} =
\sum_{k=0}^{d-1} (\rho_{\mathbf{i} + e_k} + \rho_{\mathbf{i} - e_k} - 2 \rho_{\mathbf{i}})$
on the integer lattice `Fin d → ℤ` (multiplied by $1 / h^2$ in physical units). -/
def centralDiffLaplacian {d : ℕ} (ρExt : (Fin d → ℤ) → ℝ) (i : Fin d → ℤ) : ℝ :=
  ∑ k : Fin d,
    (ρExt (Function.update i k (i k + 1)) + ρExt (Function.update i k (i k - 1)) - 2 * ρExt i)

theorem centralDiffLaplacian_def {d : ℕ} (ρExt : (Fin d → ℤ) → ℝ) (i : Fin d → ℤ) :
    centralDiffLaplacian ρExt i =
      ∑ k : Fin d,
        (ρExt (Function.update i k (i k + 1)) + ρExt (Function.update i k (i k - 1)) -
          2 * ρExt i) := by rfl

@[simp]
theorem centralDiffLaplacian_const {d : ℕ} (c : ℝ) (i : Fin d → ℤ) :
    centralDiffLaplacian (fun _ ↦ c) i = 0 := by
  rw [centralDiffLaplacian_def]
  exact Finset.sum_eq_zero fun k _ ↦ by ring

/-- Additivity of `centralDiffLaplacian` in the extended lattice field. -/
theorem centralDiffLaplacian_add {d : ℕ} (ρ₁ ρ₂ : (Fin d → ℤ) → ℝ) (i : Fin d → ℤ) :
    centralDiffLaplacian (fun z ↦ ρ₁ z + ρ₂ z) i =
      centralDiffLaplacian ρ₁ i + centralDiffLaplacian ρ₂ i := by
  simp only [centralDiffLaplacian_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Linearity of `centralDiffLaplacian` under subtraction of extended lattice fields. -/
theorem centralDiffLaplacian_sub {d : ℕ} (ρ₁ ρ₂ : (Fin d → ℤ) → ℝ) (i : Fin d → ℤ) :
    centralDiffLaplacian (fun z ↦ ρ₁ z - ρ₂ z) i =
      centralDiffLaplacian ρ₁ i - centralDiffLaplacian ρ₂ i := by
  simp only [centralDiffLaplacian_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Scalar homogeneity of `centralDiffLaplacian`. -/
theorem centralDiffLaplacian_smul {d : ℕ} (c : ℝ) (ρExt : (Fin d → ℤ) → ℝ) (i : Fin d → ℤ) :
    centralDiffLaplacian (fun z ↦ c * ρExt z) i = c * centralDiffLaplacian ρExt i := by
  simp only [centralDiffLaplacian_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma update_vec2_zero {α : Type*} (a b x : α) :
    Function.update ![a, b] 0 x = ![x, b] := by funext k; fin_cases k <;> rfl

private lemma update_vec2_one {α : Type*} (a b x : α) :
    Function.update ![a, b] 1 x = ![a, x] := by funext k; fin_cases k <;> rfl

private lemma update_vec3_zero {α : Type*} (a b c x : α) :
    Function.update ![a, b, c] 0 x = ![x, b, c] := by funext k; fin_cases k <;> rfl

private lemma update_vec3_one {α : Type*} (a b c x : α) :
    Function.update ![a, b, c] 1 x = ![a, x, c] := by funext k; fin_cases k <;> rfl

private lemma update_vec3_two {α : Type*} (a b c x : α) :
    Function.update ![a, b, c] 2 x = ![a, b, x] := by funext k; fin_cases k <;> rfl

/-- Explicit two-dimensional five-point central-difference Laplacian stencil:
$(\Delta_h \rho)_{i, j} = \rho_{i+1, j} + \rho_{i-1, j} + \rho_{i, j+1} + \rho_{i, j-1}
- 4 \rho_{i, j}$. -/
theorem centralDiffLaplacian_two (ρExt : (Fin 2 → ℤ) → ℝ) (i j : ℤ) :
    centralDiffLaplacian ρExt ![i, j] =
      ρExt ![i + 1, j] + ρExt ![i - 1, j] + ρExt ![i, j + 1] + ρExt ![i, j - 1] -
        4 * ρExt ![i, j] := by
  rw [centralDiffLaplacian_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    update_vec2_zero, update_vec2_one]
  ring

/-- Explicit three-dimensional seven-point central-difference Laplacian stencil:
$(\Delta_h \rho)_{i, j, k} = \rho_{i+1, j, k} + \rho_{i-1, j, k} + \rho_{i, j+1, k} +
\rho_{i, j-1, k} + \rho_{i, j, k+1} + \rho_{i, j, k-1} - 6 \rho_{i, j, k}$. -/
theorem centralDiffLaplacian_three (ρExt : (Fin 3 → ℤ) → ℝ) (i j k : ℤ) :
    centralDiffLaplacian ρExt ![i, j, k] =
      ρExt ![i + 1, j, k] + ρExt ![i - 1, j, k] +
        ρExt ![i, j + 1, k] + ρExt ![i, j - 1, k] +
        ρExt ![i, j, k + 1] + ρExt ![i, j, k - 1] - 6 * ρExt ![i, j, k] := by
  rw [centralDiffLaplacian_def, Fin.sum_univ_three]
  have h2 : (![i, j, k] : Fin 3 → ℤ) 2 = k := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2,
    update_vec3_zero, update_vec3_one, update_vec3_two]
  ring

/-- Clamping projection from an integer lattice coordinate `m : ℤ` onto `Fin (n + 1)`, sending
`m ≤ 0` to `0`, `0 ≤ m ≤ n` to `m`, and `m ≥ n` to `n`. -/
def clampGridCoord (n : ℕ) (m : ℤ) : Fin (n + 1) :=
  ⟨min n m.toNat, Nat.lt_succ_of_le (Nat.min_le_left n m.toNat)⟩

theorem clampGridCoord_def (n : ℕ) (m : ℤ) :
    clampGridCoord n m = ⟨min n m.toNat, Nat.lt_succ_of_le (Nat.min_le_left n m.toNat)⟩ := by rfl

@[simp, grind =]
theorem clampGridCoord_coe_fin (n : ℕ) (j : Fin (n + 1)) : clampGridCoord n (j : ℕ) = j := by
  apply Fin.ext
  simp only [clampGridCoord_def, Int.toNat_natCast]
  exact Nat.min_eq_right (Nat.le_of_lt_succ j.isLt)

@[simp, grind =]
theorem clampGridCoord_of_nonpos (n : ℕ) {m : ℤ} (hm : m ≤ 0) : clampGridCoord n m = 0 := by
  apply Fin.ext
  simp only [clampGridCoord_def, Fin.val_zero]
  have hto : m.toNat = 0 := Int.toNat_of_nonpos hm
  omega

@[simp, grind =]
theorem clampGridCoord_of_ge (n : ℕ) {m : ℤ} (hm : (n : ℤ) ≤ m) :
    clampGridCoord n m = Fin.last n := by
  apply Fin.ext; simp only [clampGridCoord_def, Fin.val_last]; omega

theorem clampGridCoord_of_bounds (n : ℕ) {m : ℤ} (hm0 : 0 ≤ m) (hmn : m ≤ n) :
    ((clampGridCoord n m : ℕ) : ℤ) = m := by
  simp only [clampGridCoord_def]; omega

/-- Even ghost-cell mirror extension of an active grid field `ρ : FVMGridIndex N → ℝ` to the full
integer lattice `Fin d → ℤ`, clamping negative indices (in particular `-1`) to `0` and upper ghost
indices (in particular `N k + 1`) to `N k`. -/
def evenGhostExtend {d : ℕ} {N : Fin d → ℕ} (ρ : FVMGridIndex N → ℝ) (i : Fin d → ℤ) : ℝ :=
  ρ fun k ↦ clampGridCoord (N k) (i k)

theorem evenGhostExtend_def {d : ℕ} {N : Fin d → ℕ} (ρ : FVMGridIndex N → ℝ) (i : Fin d → ℤ) :
    evenGhostExtend ρ i = ρ fun k ↦ clampGridCoord (N k) (i k) := by rfl

@[simp, grind =]
theorem evenGhostExtend_fvmIntIndex {d : ℕ} {N : Fin d → ℕ} (ρ : FVMGridIndex N → ℝ)
    (idx : FVMGridIndex N) : evenGhostExtend ρ (fvmIntIndex idx) = ρ idx := by
  rw [evenGhostExtend_def]; congr 1; funext k; exact clampGridCoord_coe_fin (N k) (idx k)

/-- General coordinatewise lower ghost reflection: setting coordinate `k` to `-1` agrees with
setting coordinate `k` to `0`. -/
@[simp, grind =]
theorem evenGhostExtend_update_neg_one {d : ℕ} {N : Fin d → ℕ} (ρ : FVMGridIndex N → ℝ)
    (i : Fin d → ℤ) (k : Fin d) :
    evenGhostExtend ρ (Function.update i k (-1)) =
      evenGhostExtend ρ (Function.update i k 0) := by
  rw [evenGhostExtend_def, evenGhostExtend_def]
  congr 1; funext l
  by_cases hlk : l = k
  · subst hlk; simp
  · simp [hlk]

/-- General coordinatewise upper ghost reflection: setting coordinate `k` to `N k + 1` agrees with
setting coordinate `k` to `N k`. -/
@[simp, grind =]
theorem evenGhostExtend_update_succ_last {d : ℕ} {N : Fin d → ℕ} (ρ : FVMGridIndex N → ℝ)
    (i : Fin d → ℤ) (k : Fin d) :
    evenGhostExtend ρ (Function.update i k ((N k : ℤ) + 1)) =
      evenGhostExtend ρ (Function.update i k (N k : ℤ)) := by
  rw [evenGhostExtend_def, evenGhostExtend_def]
  congr 1; funext l
  by_cases hlk : l = k
  · subst hlk
    have h1 : (N l : ℤ) ≤ (N l : ℤ) + 1 := by omega
    rw [Function.update_self, Function.update_self,
      clampGridCoord_of_ge (N l) h1, clampGridCoord_of_ge (N l) le_rfl]
  · simp [hlk]

/-- Two-dimensional left $x$-boundary even ghost reflection $\rho_{-1, j} = \rho_{0, j}$. -/
@[simp, grind =]
theorem evenGhostExtend_neg_one {N : Fin 2 → ℕ} (ρ : FVMGridIndex N → ℝ) (j : ℤ) :
    evenGhostExtend ρ ![-1, j] = evenGhostExtend ρ ![0, j] := by
  simpa only [update_vec2_zero] using evenGhostExtend_update_neg_one ρ ![0, j] 0

/-- Two-dimensional right $x$-boundary even ghost reflection
$\rho_{N_x + 1, j} = \rho_{N_x, j}$. -/
@[simp, grind =]
theorem evenGhostExtend_succ_last {N : Fin 2 → ℕ} (ρ : FVMGridIndex N → ℝ) (j : ℤ) :
    evenGhostExtend ρ ![(N 0 : ℤ) + 1, j] = evenGhostExtend ρ ![(N 0 : ℤ), j] := by
  simpa only [update_vec2_zero] using evenGhostExtend_update_succ_last ρ ![(N 0 : ℤ), j] 0

/-- Two-dimensional bottom $y$-boundary even ghost reflection $\rho_{i, -1} = \rho_{i, 0}$. -/
@[simp, grind =]
theorem evenGhostExtend_neg_one_y {N : Fin 2 → ℕ} (ρ : FVMGridIndex N → ℝ) (i : ℤ) :
    evenGhostExtend ρ ![i, -1] = evenGhostExtend ρ ![i, 0] := by
  simpa only [update_vec2_one] using evenGhostExtend_update_neg_one ρ ![i, 0] 1

/-- Two-dimensional top $y$-boundary even ghost reflection
$\rho_{i, N_y + 1} = \rho_{i, N_y}$. -/
@[simp, grind =]
theorem evenGhostExtend_succ_last_y {N : Fin 2 → ℕ} (ρ : FVMGridIndex N → ℝ) (i : ℤ) :
    evenGhostExtend ρ ![i, (N 1 : ℤ) + 1] = evenGhostExtend ρ ![i, (N 1 : ℤ)] := by
  simpa only [update_vec2_one] using evenGhostExtend_update_succ_last ρ ![i, (N 1 : ℤ)] 1

/-- Homogeneous Neumann boundary reduction of the two-dimensional five-point Laplacian at a left
$x$-boundary node $(0, j)$: under even ghost reflection $\rho_{-1, j} = \rho_{0, j}$, the outward
neighbor cancels against one copy of $\rho_{0, j}$, leaving
$(\Delta_h \rho)_{0, j} = \rho_{1, j} + \rho_{0, j+1} + \rho_{0, j-1} - 3 \rho_{0, j}$. -/
theorem centralDiffLaplacian_evenGhostExtend_left_boundary {N : Fin 2 → ℕ}
    (ρ : FVMGridIndex N → ℝ) (j : ℤ) :
    centralDiffLaplacian (evenGhostExtend ρ) ![0, j] =
      evenGhostExtend ρ ![1, j] + evenGhostExtend ρ ![0, j + 1] +
        evenGhostExtend ρ ![0, j - 1] - 3 * evenGhostExtend ρ ![0, j] := by
  rw [centralDiffLaplacian_two]
  have h01 : (0 : ℤ) + 1 = 1 := by ring
  have h0m : (0 : ℤ) - 1 = -1 := by ring
  rw [h01, h0m, evenGhostExtend_neg_one]; ring

/-- Evaluation of the two-dimensional left-boundary homogeneous Neumann Laplacian directly in terms
of active grid values `ρ` when `1 ≤ N 0` and `0 < j < N 1`. -/
theorem centralDiffLaplacian_evenGhostExtend_left_boundary_active {N : Fin 2 → ℕ}
    (hN0 : 1 ≤ N 0) {j : Fin (N 1 + 1)} (hj_pos : 0 < (j : ℕ)) (hj_lt : (j : ℕ) < N 1)
    (ρ : FVMGridIndex N → ℝ) :
    centralDiffLaplacian (evenGhostExtend ρ) ![0, (j : ℤ)] =
      ρ (fvmIdx2 ⟨1, by omega⟩ j) + ρ (fvmIdx2 0 ⟨(j : ℕ) + 1, by omega⟩) +
        ρ (fvmIdx2 0 ⟨(j : ℕ) - 1, by omega⟩) - 3 * ρ (fvmIdx2 0 j) := by
  rw [centralDiffLaplacian_evenGhostExtend_left_boundary]
  have h1 : evenGhostExtend ρ ![1, (j : ℤ)] = ρ (fvmIdx2 ⟨1, by omega⟩ j) := by
    simpa [fvmIntIndex_fvmIdx2] using evenGhostExtend_fvmIntIndex ρ (fvmIdx2 ⟨1, by omega⟩ j)
  have h2 : evenGhostExtend ρ ![0, (j : ℤ) + 1] = ρ (fvmIdx2 0 ⟨(j : ℕ) + 1, by omega⟩) := by
    have hj1 : (((⟨(j : ℕ) + 1, by omega⟩ : Fin (N 1 + 1)) : ℕ) : ℤ) = (j : ℤ) + 1 := by simp
    simpa [fvmIntIndex_fvmIdx2, hj1] using
      evenGhostExtend_fvmIntIndex ρ (fvmIdx2 0 ⟨(j : ℕ) + 1, by omega⟩)
  have h3 : evenGhostExtend ρ ![0, (j : ℤ) - 1] = ρ (fvmIdx2 0 ⟨(j : ℕ) - 1, by omega⟩) := by
    have hjm : (((⟨(j : ℕ) - 1, by omega⟩ : Fin (N 1 + 1)) : ℕ) : ℤ) = (j : ℤ) - 1 := by
      simp; omega
    simpa [fvmIntIndex_fvmIdx2, hjm] using
      evenGhostExtend_fvmIntIndex ρ (fvmIdx2 0 ⟨(j : ℕ) - 1, by omega⟩)
  have h0 : evenGhostExtend ρ ![0, (j : ℤ)] = ρ (fvmIdx2 0 j) := by
    simpa [fvmIntIndex_fvmIdx2] using evenGhostExtend_fvmIntIndex ρ (fvmIdx2 0 j)
  rw [h1, h2, h3, h0]

/-! ### 4. Zero-Flux Boundary Finite-Volume Fokker–Planck Step and Mass Conservation -/

section ConservativeStep

variable {d : ℕ} {N : Fin d → ℕ}

/-- Total numerical Fokker–Planck flux (Donor-Cell upwind convection minus second-order central
diffusion) across the $m$-th interface orthogonal to direction `k` along the transverse grid fiber
of `idx`. Exterior boundary faces `m = 0` ($-\frac{1}{2}$) and `m = N k + 1` ($N_k + \frac{1}{2}$)
carry identically zero total flux. -/
noncomputable def fvmInterfaceFlux (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h : ℝ)
    (ρ : FVMGridIndex N → ℝ) (k : Fin d) (idx : FVMGridIndex N) (m : ℕ) : ℝ :=
  if hm : 1 ≤ m ∧ m ≤ N k then
    let idxLeft : FVMGridIndex N := Function.update idx k ⟨m - 1, by omega⟩
    let idxRight : FVMGridIndex N := Function.update idx k ⟨m, by omega⟩
    let zFace : Fin d → ℤ := Function.update (fvmIntIndex idx) k ((m : ℤ) - 1)
    donorCellFlux (aFace k zFace) (ρ idxLeft) (ρ idxRight) -
      σ ^ 2 / (2 * h) * (ρ idxRight - ρ idxLeft)
  else 0

theorem fvmInterfaceFlux_def (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h : ℝ)
    (ρ : FVMGridIndex N → ℝ) (k : Fin d) (idx : FVMGridIndex N) (m : ℕ) :
    fvmInterfaceFlux aFace σ h ρ k idx m =
      if hm : 1 ≤ m ∧ m ≤ N k then
        donorCellFlux (aFace k (Function.update (fvmIntIndex idx) k ((m : ℤ) - 1)))
            (ρ (Function.update idx k ⟨m - 1, by omega⟩))
            (ρ (Function.update idx k ⟨m, by omega⟩)) -
          σ ^ 2 / (2 * h) *
            (ρ (Function.update idx k ⟨m, by omega⟩) -
              ρ (Function.update idx k ⟨m - 1, by omega⟩))
      else 0 := by rfl

/-- Zero boundary-face flux at the lower domain boundary face `m = 0` ($i_k = -\frac{1}{2}$). -/
@[simp, grind =]
theorem fvmInterfaceFlux_zero (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h : ℝ)
    (ρ : FVMGridIndex N → ℝ) (k : Fin d) (idx : FVMGridIndex N) :
    fvmInterfaceFlux aFace σ h ρ k idx 0 = 0 := by simp [fvmInterfaceFlux_def]

/-- Zero boundary-face flux at the upper domain boundary face `m = N k + 1`
($i_k = N_k + \frac{1}{2}$). -/
@[simp, grind =]
theorem fvmInterfaceFlux_succ_last (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h : ℝ)
    (ρ : FVMGridIndex N → ℝ) (k : Fin d) (idx : FVMGridIndex N) :
    fvmInterfaceFlux aFace σ h ρ k idx (N k + 1) = 0 := by
  rw [fvmInterfaceFlux_def]; split_ifs with hm
  · omega
  · rfl

/-- Evaluation of `fvmInterfaceFlux` at an interior interface `1 ≤ m ∧ m ≤ N k`. -/
theorem fvmInterfaceFlux_of_mem (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h : ℝ)
    (ρ : FVMGridIndex N → ℝ) (k : Fin d) (idx : FVMGridIndex N)
    {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N k) :
    fvmInterfaceFlux aFace σ h ρ k idx m =
      donorCellFlux (aFace k (Function.update (fvmIntIndex idx) k ((m : ℤ) - 1)))
          (ρ (Function.update idx k ⟨m - 1, by omega⟩))
          (ρ (Function.update idx k ⟨m, by omega⟩)) -
        σ ^ 2 / (2 * h) *
          (ρ (Function.update idx k ⟨m, by omega⟩) -
            ρ (Function.update idx k ⟨m - 1, by omega⟩)) := by
  rw [fvmInterfaceFlux_def]; split_ifs with hm
  · rfl
  · exact False.elim (hm ⟨hm1, hmN⟩)

/-- `fvmInterfaceFlux` along axis `k` depends on `idx` only through its transverse coordinates
`{l | l ≠ k}`. -/
@[simp, grind =]
theorem fvmInterfaceFlux_update_self (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h : ℝ)
    (ρ : FVMGridIndex N → ℝ) (k : Fin d) (idx : FVMGridIndex N) (j : Fin (N k + 1)) (m : ℕ) :
    fvmInterfaceFlux aFace σ h ρ k (Function.update idx k j) m =
      fvmInterfaceFlux aFace σ h ρ k idx m := by
  rw [fvmInterfaceFlux_def, fvmInterfaceFlux_def]
  split_ifs with hm
  · have hup :
        Function.update (fvmIntIndex (Function.update idx k j)) k ((m : ℤ) - 1) =
          Function.update (fvmIntIndex idx) k ((m : ℤ) - 1) := by
      funext l; by_cases hlk : l = k
      · subst hlk; simp
      · simp [hlk]
    simp only [Function.update_idem, hup]
  · rfl

theorem fvmInterfaceFlux_add (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h : ℝ)
    (ρ μ : FVMGridIndex N → ℝ) (k : Fin d) (idx : FVMGridIndex N) (m : ℕ) :
    fvmInterfaceFlux aFace σ h (fun i ↦ ρ i + μ i) k idx m =
      fvmInterfaceFlux aFace σ h ρ k idx m + fvmInterfaceFlux aFace σ h μ k idx m := by
  rw [fvmInterfaceFlux_def, fvmInterfaceFlux_def, fvmInterfaceFlux_def]
  split_ifs
  · rw [donorCellFlux_add_densities]; ring
  · ring

theorem fvmInterfaceFlux_sub (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h : ℝ)
    (ρ μ : FVMGridIndex N → ℝ) (k : Fin d) (idx : FVMGridIndex N) (m : ℕ) :
    fvmInterfaceFlux aFace σ h (fun i ↦ ρ i - μ i) k idx m =
      fvmInterfaceFlux aFace σ h ρ k idx m - fvmInterfaceFlux aFace σ h μ k idx m := by
  rw [fvmInterfaceFlux_def, fvmInterfaceFlux_def, fvmInterfaceFlux_def]
  split_ifs
  · rw [donorCellFlux_sub_densities]; ring
  · ring

theorem fvmInterfaceFlux_smul (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h c : ℝ)
    (ρ : FVMGridIndex N → ℝ) (k : Fin d) (idx : FVMGridIndex N) (m : ℕ) :
    fvmInterfaceFlux aFace σ h (fun i ↦ c * ρ i) k idx m =
      c * fvmInterfaceFlux aFace σ h ρ k idx m := by
  rw [fvmInterfaceFlux_def, fvmInterfaceFlux_def]
  split_ifs
  · rw [donorCellFlux_smul_densities]; ring
  · ring

/-- Formula for `fvmInterfaceFlux` across an interior right cell face `idx k < N k`. -/
theorem fvmInterfaceFlux_right_of_lt (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h : ℝ)
    (ρ : FVMGridIndex N → ℝ) (k : Fin d) (idx : FVMGridIndex N) (hlt : (idx k : ℕ) < N k) :
    fvmInterfaceFlux aFace σ h ρ k idx ((idx k : ℕ) + 1) =
      donorCellFlux (aFace k (fvmIntIndex idx)) (ρ idx)
          (ρ (Function.update idx k ⟨(idx k : ℕ) + 1, by omega⟩)) -
        σ ^ 2 / (2 * h) *
          (ρ (Function.update idx k ⟨(idx k : ℕ) + 1, by omega⟩) - ρ idx) := by
  rw [fvmInterfaceFlux_of_mem aFace σ h ρ k idx (by omega) (by omega)]
  have hself : Function.update idx k ⟨((idx k : ℕ) + 1) - 1, by omega⟩ = idx := by
    funext l; by_cases hlk : l = k
    · subst hlk; apply Fin.ext; simp
    · simp [hlk]
  have hz : Function.update (fvmIntIndex idx) k ((((idx k : ℕ) + 1 : ℕ) : ℤ) - 1) =
      fvmIntIndex idx := by
    funext l; by_cases hlk : l = k
    · subst hlk; simp
    · simp [hlk]
  rw [hself, hz]

/-- Formula for `fvmInterfaceFlux` across an interior left cell face `0 < idx k`. -/
theorem fvmInterfaceFlux_left_of_pos (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h : ℝ)
    (ρ : FVMGridIndex N → ℝ) (k : Fin d) (idx : FVMGridIndex N) (hpos : 0 < (idx k : ℕ)) :
    fvmInterfaceFlux aFace σ h ρ k idx (idx k : ℕ) =
      donorCellFlux (aFace k (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1)))
          (ρ (Function.update idx k ⟨(idx k : ℕ) - 1, by omega⟩)) (ρ idx) -
        σ ^ 2 / (2 * h) *
          (ρ idx - ρ (Function.update idx k ⟨(idx k : ℕ) - 1, by omega⟩)) := by
  rw [fvmInterfaceFlux_of_mem aFace σ h ρ k idx (by omega) (by omega)]
  have hself : Function.update idx k ⟨(idx k : ℕ), by omega⟩ = idx := by
    funext l; by_cases hlk : l = k
    · subst hlk; apply Fin.ext; simp
    · simp [hlk]
  rw [hself]; rfl

/-- Conservative explicit forward-Euler finite-volume Fokker–Planck update with zero boundary-face
fluxes across all exterior faces of the grid `FVMGridIndex N`. -/
noncomputable def fvmStep (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ)
    (ρ : FVMGridIndex N → ℝ) (idx : FVMGridIndex N) : ℝ :=
  ρ idx - (Δt / h) * ∑ k : Fin d,
    (fvmInterfaceFlux aFace σ h ρ k idx ((idx k : ℕ) + 1) -
      fvmInterfaceFlux aFace σ h ρ k idx (idx k : ℕ))

theorem fvmStep_def (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ)
    (ρ : FVMGridIndex N → ℝ) (idx : FVMGridIndex N) :
    fvmStep aFace σ h Δt ρ idx =
      ρ idx - (Δt / h) * ∑ k : Fin d,
        (fvmInterfaceFlux aFace σ h ρ k idx ((idx k : ℕ) + 1) -
          fvmInterfaceFlux aFace σ h ρ k idx (idx k : ℕ)) := by rfl

/-- Additivity of `fvmStep` in the density field `ρ`. -/
theorem fvmStep_add (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ)
    (ρ μ : FVMGridIndex N → ℝ) (idx : FVMGridIndex N) :
    fvmStep aFace σ h Δt (fun i ↦ ρ i + μ i) idx =
      fvmStep aFace σ h Δt ρ idx + fvmStep aFace σ h Δt μ idx := by
  simp only [fvmStep_def, fvmInterfaceFlux_add, add_sub_add_comm, Finset.sum_add_distrib]
  ring

/-- Linearity of `fvmStep` under subtraction of density fields. -/
theorem fvmStep_sub (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ)
    (ρ μ : FVMGridIndex N → ℝ) (idx : FVMGridIndex N) :
    fvmStep aFace σ h Δt (fun i ↦ ρ i - μ i) idx =
      fvmStep aFace σ h Δt ρ idx - fvmStep aFace σ h Δt μ idx := by
  simp only [fvmStep_def, fvmInterfaceFlux_sub, sub_sub_sub_comm, Finset.sum_sub_distrib]
  ring

/-- Scalar homogeneity of `fvmStep` in the density field `ρ`. -/
theorem fvmStep_smul (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt c : ℝ)
    (ρ : FVMGridIndex N → ℝ) (idx : FVMGridIndex N) :
    fvmStep aFace σ h Δt (fun i ↦ c * ρ i) idx = c * fvmStep aFace σ h Δt ρ idx := by
  simp only [fvmStep_def, fvmInterfaceFlux_smul, ← mul_sub, ← Finset.mul_sum]
  ring

@[simp]
theorem fvmStep_zero_densities (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ)
    (idx : FVMGridIndex N) : fvmStep aFace σ h Δt (fun _ ↦ 0) idx = 0 := by
  simpa using fvmStep_smul aFace σ h Δt 0 (fun _ ↦ 0) idx

/-- Stencil form of the explicit forward-Euler finite-volume update evaluated via the even
ghost-cell extension `evenGhostExtend ρ` and `centralDiffLaplacian`. -/
noncomputable def fvmGhostStep (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ)
    (ρ : FVMGridIndex N → ℝ) (idx : FVMGridIndex N) : ℝ :=
  let i := fvmIntIndex idx
  let ρExt := evenGhostExtend ρ
  ρ idx -
    (Δt / h) * ∑ k : Fin d,
      (donorCellFlux (aFace k i) (ρExt i) (ρExt (Function.update i k (i k + 1))) -
        donorCellFlux (aFace k (Function.update i k (i k - 1)))
          (ρExt (Function.update i k (i k - 1))) (ρExt i)) +
    (σ ^ 2 * Δt / (2 * h ^ 2)) * centralDiffLaplacian ρExt i

theorem fvmGhostStep_def (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ)
    (ρ : FVMGridIndex N → ℝ) (idx : FVMGridIndex N) :
    fvmGhostStep aFace σ h Δt ρ idx =
      ρ idx -
        (Δt / h) * ∑ k : Fin d,
          (donorCellFlux (aFace k (fvmIntIndex idx))
              (evenGhostExtend ρ (fvmIntIndex idx))
              (evenGhostExtend ρ (Function.update (fvmIntIndex idx) k
                (fvmIntIndex idx k + 1))) -
            donorCellFlux
              (aFace k (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1)))
              (evenGhostExtend ρ (Function.update (fvmIntIndex idx) k
                (fvmIntIndex idx k - 1)))
              (evenGhostExtend ρ (fvmIntIndex idx))) +
        (σ ^ 2 * Δt / (2 * h ^ 2)) *
          centralDiffLaplacian (evenGhostExtend ρ) (fvmIntIndex idx) := by rfl

end ConservativeStep

/-- Explicit two-dimensional five-point upwind + central-difference update formula at `(i, j)`. -/
theorem fvmGhostStep_two {N : Fin 2 → ℕ}
    (aFace : Fin 2 → (Fin 2 → ℤ) → ℝ) (σ h Δt : ℝ)
    (ρ : FVMGridIndex N → ℝ) (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1)) :
    let ρExt := evenGhostExtend ρ
    let iz : ℤ := i
    let jz : ℤ := j
    fvmGhostStep aFace σ h Δt ρ (fvmIdx2 i j) =
      ρ (fvmIdx2 i j) -
        (Δt / h) *
          (donorCellFlux (aFace 0 ![iz, jz]) (ρExt ![iz, jz]) (ρExt ![iz + 1, jz]) -
            donorCellFlux (aFace 0 ![iz - 1, jz]) (ρExt ![iz - 1, jz]) (ρExt ![iz, jz]) +
            donorCellFlux (aFace 1 ![iz, jz]) (ρExt ![iz, jz]) (ρExt ![iz, jz + 1]) -
            donorCellFlux (aFace 1 ![iz, jz - 1]) (ρExt ![iz, jz - 1]) (ρExt ![iz, jz])) +
        (σ ^ 2 * Δt / (2 * h ^ 2)) * centralDiffLaplacian ρExt ![iz, jz] := by
  dsimp only
  rw [fvmGhostStep_def, fvmIntIndex_fvmIdx2, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    update_vec2_zero, update_vec2_one]
  ring

/-- Explicit three-dimensional seven-point upwind + central-difference update formula at
`(i, j, k)`. -/
theorem fvmGhostStep_three {N : Fin 3 → ℕ}
    (aFace : Fin 3 → (Fin 3 → ℤ) → ℝ) (σ h Δt : ℝ)
    (ρ : FVMGridIndex N → ℝ) (i : Fin (N 0 + 1)) (j : Fin (N 1 + 1)) (k : Fin (N 2 + 1)) :
    let ρExt := evenGhostExtend ρ
    let iz : ℤ := i
    let jz : ℤ := j
    let kz : ℤ := k
    fvmGhostStep aFace σ h Δt ρ (fvmIdx3 i j k) =
      ρ (fvmIdx3 i j k) -
        (Δt / h) *
          ((donorCellFlux (aFace 0 ![iz, jz, kz]) (ρExt ![iz, jz, kz]) (ρExt ![iz + 1, jz, kz]) -
              donorCellFlux (aFace 0 ![iz - 1, jz, kz])
                (ρExt ![iz - 1, jz, kz]) (ρExt ![iz, jz, kz])) +
            (donorCellFlux (aFace 1 ![iz, jz, kz]) (ρExt ![iz, jz, kz]) (ρExt ![iz, jz + 1, kz]) -
              donorCellFlux (aFace 1 ![iz, jz - 1, kz])
                (ρExt ![iz, jz - 1, kz]) (ρExt ![iz, jz, kz])) +
            (donorCellFlux (aFace 2 ![iz, jz, kz]) (ρExt ![iz, jz, kz]) (ρExt ![iz, jz, kz + 1]) -
              donorCellFlux (aFace 2 ![iz, jz, kz - 1])
                (ρExt ![iz, jz, kz - 1]) (ρExt ![iz, jz, kz]))) +
        (σ ^ 2 * Δt / (2 * h ^ 2)) * centralDiffLaplacian ρExt ![iz, jz, kz] := by
  dsimp only
  rw [fvmGhostStep_def, fvmIntIndex_fvmIdx3, Fin.sum_univ_three]
  have h2 : (![(i : ℤ), (j : ℤ), (k : ℤ)] : Fin 3 → ℤ) 2 = (k : ℤ) := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2,
    update_vec3_zero, update_vec3_one, update_vec3_two]

section EquivalenceAndConservation

variable {d : ℕ} {N : Fin d → ℕ}

/-- Predicate characterizing strictly interior nodes `0 < idx k < N k` for every axis `k`. -/
def IsStrictlyInteriorGridIndex (idx : FVMGridIndex N) : Prop :=
  ∀ k : Fin d, 0 < (idx k : ℕ) ∧ (idx k : ℕ) < N k

@[simp, grind =]
theorem isStrictlyInteriorGridIndex_iff (idx : FVMGridIndex N) :
    IsStrictlyInteriorGridIndex idx ↔ ∀ k : Fin d, 0 < (idx k : ℕ) ∧ (idx k : ℕ) < N k := by rfl

/-- Predicate stating that the normal interface drift vanishes on all exterior boundary faces
($i_k = -\frac{1}{2}$ and $i_k = N_k + \frac{1}{2}$) of `FVMGridIndex N`. -/
def HasZeroNormalBoundaryDrift (N : Fin d → ℕ) (aFace : Fin d → (Fin d → ℤ) → ℝ) : Prop :=
  ∀ (k : Fin d) (idx : FVMGridIndex N),
    aFace k (Function.update (fvmIntIndex idx) k (-1)) = 0 ∧
      aFace k (Function.update (fvmIntIndex idx) k (N k : ℤ)) = 0

@[simp, grind =]
theorem hasZeroNormalBoundaryDrift_iff (N : Fin d → ℕ) (aFace : Fin d → (Fin d → ℤ) → ℝ) :
    HasZeroNormalBoundaryDrift N aFace ↔
      ∀ (k : Fin d) (idx : FVMGridIndex N),
        aFace k (Function.update (fvmIntIndex idx) k (-1)) = 0 ∧
          aFace k (Function.update (fvmIntIndex idx) k (N k : ℤ)) = 0 := by rfl

private lemma evenGhostExtend_update_succ_of_lt (ρ : FVMGridIndex N → ℝ) (idx : FVMGridIndex N)
    (k : Fin d) (hlt : (idx k : ℕ) < N k) :
    evenGhostExtend ρ (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k + 1)) =
      ρ (Function.update idx k ⟨(idx k : ℕ) + 1, by omega⟩) := by
  have hidx : Function.update (fvmIntIndex idx) k (fvmIntIndex idx k + 1) =
      fvmIntIndex (Function.update idx k ⟨(idx k : ℕ) + 1, by omega⟩) := by
    funext l; by_cases hlk : l = k
    · subst hlk; simp
    · simp [hlk]
  rw [hidx, evenGhostExtend_fvmIntIndex]

private lemma evenGhostExtend_update_pred_of_pos (ρ : FVMGridIndex N → ℝ) (idx : FVMGridIndex N)
    (k : Fin d) (hpos : 0 < (idx k : ℕ)) :
    evenGhostExtend ρ (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1)) =
      ρ (Function.update idx k ⟨(idx k : ℕ) - 1, by omega⟩) := by
  have hidx : Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1) =
      fvmIntIndex (Function.update idx k ⟨(idx k : ℕ) - 1, by omega⟩) := by
    funext l; by_cases hlk : l = k
    · subst hlk; simp; omega
    · simp [hlk]
  rw [hidx, evenGhostExtend_fvmIntIndex]

private lemma div_mul_div_two_sq (Δt σ h : ℝ) :
    (Δt / h) * (σ ^ 2 / (2 * h)) = σ ^ 2 * Δt / (2 * h ^ 2) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hinv : (2 * h ^ 2)⁻¹ = h⁻¹ * (2 * h)⁻¹ := by rw [← mul_inv, sq]; ring_nf
  rw [hinv]; ring

private lemma fvmStep_eq_fvmGhostStep_of_face_conds
    (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ)
    (ρ : FVMGridIndex N → ℝ) (idx : FVMGridIndex N)
    (hL_cond : ∀ k : Fin d, 0 < (idx k : ℕ) ∨
      aFace k (Function.update (fvmIntIndex idx) k (-1)) = 0)
    (hR_cond : ∀ k : Fin d, (idx k : ℕ) < N k ∨
      aFace k (Function.update (fvmIntIndex idx) k (N k : ℤ)) = 0) :
    fvmStep aFace σ h Δt ρ idx = fvmGhostStep aFace σ h Δt ρ idx := by
  rw [fvmStep_def, fvmGhostStep_def, centralDiffLaplacian_def]
  suffices hsum :
      -(Δt / h) * ∑ k : Fin d,
          (fvmInterfaceFlux aFace σ h ρ k idx ((idx k : ℕ) + 1) -
            fvmInterfaceFlux aFace σ h ρ k idx (idx k : ℕ)) =
        -(Δt / h) * ∑ k : Fin d,
            (donorCellFlux (aFace k (fvmIntIndex idx))
                (evenGhostExtend ρ (fvmIntIndex idx))
                (evenGhostExtend ρ (Function.update (fvmIntIndex idx) k
                  (fvmIntIndex idx k + 1))) -
              donorCellFlux
                (aFace k (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1)))
                (evenGhostExtend ρ (Function.update (fvmIntIndex idx) k
                  (fvmIntIndex idx k - 1)))
                (evenGhostExtend ρ (fvmIntIndex idx))) +
          (σ ^ 2 * Δt / (2 * h ^ 2)) * ∑ k : Fin d,
            (evenGhostExtend ρ (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k + 1)) +
              evenGhostExtend ρ (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1)) -
              2 * evenGhostExtend ρ (fvmIntIndex idx)) by linarith
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hR_eq : -(Δt / h) * fvmInterfaceFlux aFace σ h ρ k idx ((idx k : ℕ) + 1) =
      -(Δt / h) * donorCellFlux (aFace k (fvmIntIndex idx))
          (evenGhostExtend ρ (fvmIntIndex idx))
          (evenGhostExtend ρ (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k + 1))) +
        (σ ^ 2 * Δt / (2 * h ^ 2)) *
          (evenGhostExtend ρ (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k + 1)) -
            evenGhostExtend ρ (fvmIntIndex idx)) := by
    by_cases hlt : (idx k : ℕ) < N k
    · rw [fvmInterfaceFlux_right_of_lt aFace σ h ρ k idx hlt, evenGhostExtend_fvmIntIndex,
        evenGhostExtend_update_succ_of_lt ρ idx k hlt, ← div_mul_div_two_sq Δt σ h]; ring
    · have haBdry := (hR_cond k).resolve_left hlt
      have heqN : (idx k : ℕ) = N k := by have := (idx k).isLt; omega
      have hzN : fvmIntIndex idx = Function.update (fvmIntIndex idx) k (N k : ℤ) := by
        funext l; by_cases hlk : l = k
        · subst hlk; simp [heqN]
        · simp [hlk]
      have hghost : evenGhostExtend ρ (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k + 1))
          = evenGhostExtend ρ (fvmIntIndex idx) := by
        rw [show Function.update (fvmIntIndex idx) k (fvmIntIndex idx k + 1) =
            Function.update (fvmIntIndex idx) k ((N k : ℤ) + 1) by simp [heqN],
          evenGhostExtend_update_succ_last, ← hzN]
      rw [heqN, fvmInterfaceFlux_succ_last, show aFace k (fvmIntIndex idx) = 0 from hzN ▸ haBdry,
        hghost, donorCellFlux_zero_left]; ring
  have hL_eq : (Δt / h) * fvmInterfaceFlux aFace σ h ρ k idx (idx k : ℕ) =
      (Δt / h) * donorCellFlux
          (aFace k (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1)))
          (evenGhostExtend ρ (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1)))
          (evenGhostExtend ρ (fvmIntIndex idx)) +
        (σ ^ 2 * Δt / (2 * h ^ 2)) *
          (evenGhostExtend ρ (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1)) -
            evenGhostExtend ρ (fvmIntIndex idx)) := by
    by_cases hpos : 0 < (idx k : ℕ)
    · rw [fvmInterfaceFlux_left_of_pos aFace σ h ρ k idx hpos, evenGhostExtend_fvmIntIndex,
        evenGhostExtend_update_pred_of_pos ρ idx k hpos, ← div_mul_div_two_sq Δt σ h]; ring
    · have haBdry := (hL_cond k).resolve_left hpos
      have heq0 : (idx k : ℕ) = 0 := by omega
      have hzm1 : Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1) =
          Function.update (fvmIntIndex idx) k (-1) := by simp [heq0]
      have hz0 : fvmIntIndex idx = Function.update (fvmIntIndex idx) k 0 := by
        funext l; by_cases hlk : l = k
        · subst hlk; simp [heq0]
        · simp [hlk]
      have hghost : evenGhostExtend ρ (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1))
          = evenGhostExtend ρ (fvmIntIndex idx) := by
        rw [hzm1, evenGhostExtend_update_neg_one, ← hz0]
      rw [heq0, fvmInterfaceFlux_zero,
        show aFace k (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1)) = 0 from
          hzm1 ▸ haBdry, hghost, donorCellFlux_zero_left]; ring
  linarith

/-- At every strictly interior grid node (`0 < idx k < N k` in all directions), the conservative
zero-flux finite-volume update `fvmStep` coincides identically with the Donor-Cell + central
Laplacian stencil update `fvmGhostStep`. -/
theorem fvmStep_eq_fvmGhostStep_of_interior (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ)
    (ρ : FVMGridIndex N → ℝ) {idx : FVMGridIndex N} (hint : IsStrictlyInteriorGridIndex idx) :
    fvmStep aFace σ h Δt ρ idx = fvmGhostStep aFace σ h Δt ρ idx :=
  fvmStep_eq_fvmGhostStep_of_face_conds aFace σ h Δt ρ idx
    (fun k ↦ Or.inl (hint k).1) (fun k ↦ Or.inl (hint k).2)

/-- Under vanishing normal drift on exterior boundary faces (`HasZeroNormalBoundaryDrift`), even
ghost-cell reflection annihilates both convective and diffusive boundary fluxes, so `fvmStep` and
`fvmGhostStep` coincide identically at every active node `idx : FVMGridIndex N` (interior, face,
edge, and corner nodes alike). -/
theorem fvmStep_eq_fvmGhostStep_of_zeroNormalBoundaryDrift
    {aFace : Fin d → (Fin d → ℤ) → ℝ} (haBdry : HasZeroNormalBoundaryDrift N aFace)
    (σ h Δt : ℝ) (ρ : FVMGridIndex N → ℝ) (idx : FVMGridIndex N) :
    fvmStep aFace σ h Δt ρ idx = fvmGhostStep aFace σ h Δt ρ idx :=
  fvmStep_eq_fvmGhostStep_of_face_conds aFace σ h Δt ρ idx
    (fun k ↦ Or.inr (haBdry k idx).1) (fun k ↦ Or.inr (haBdry k idx).2)

private lemma sum_fin_succ_sub {n : ℕ} (f : ℕ → ℝ) :
    (∑ j : Fin (n + 1), (f ((j : ℕ) + 1) - f (j : ℕ))) = f (n + 1) - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]; ring

private lemma sum_fvmInterfaceFlux_diff_eq_zero
    (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h : ℝ) (ρ : FVMGridIndex N → ℝ) (k : Fin d) :
    (∑ idx : FVMGridIndex N,
        (fvmInterfaceFlux aFace σ h ρ k idx ((idx k : ℕ) + 1) -
          fvmInterfaceFlux aFace σ h ρ k idx (idx k : ℕ))) = 0 := by
  let e := (Equiv.piSplitAt k (fun l ↦ Fin (N l + 1))).symm
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun rest _ ↦ ?_
  let idx0 : FVMGridIndex N := e (0, rest)
  have he_upd : ∀ j : Fin (N k + 1), e (j, rest) = Function.update idx0 k j := by
    intro j; funext l; by_cases hlk : l = k
    · subst hlk; simp [e, idx0]
    · simp [e, idx0, hlk]
  have hterm : ∀ j : Fin (N k + 1),
      fvmInterfaceFlux aFace σ h ρ k (e (j, rest)) ((e (j, rest) k : ℕ) + 1) -
        fvmInterfaceFlux aFace σ h ρ k (e (j, rest)) (e (j, rest) k : ℕ) =
      fvmInterfaceFlux aFace σ h ρ k idx0 ((j : ℕ) + 1) -
        fvmInterfaceFlux aFace σ h ρ k idx0 (j : ℕ) := by
    intro j; rw [he_upd j]; simp
  simp_rw [hterm]
  rw [sum_fin_succ_sub (fun m ↦ fvmInterfaceFlux aFace σ h ρ k idx0 m),
    fvmInterfaceFlux_succ_last, fvmInterfaceFlux_zero, sub_self]

/-- Exact discrete mass conservation for the zero-flux finite-volume Fokker–Planck step across
arbitrary spatial dimension `d`, grid sizes `N`, interface velocities `aFace`, diffusion intensity
`σ`, mesh spacing `h`, and time step `Δt`. -/
theorem sum_fvmStep_eq_sum (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ)
    (ρ : FVMGridIndex N → ℝ) :
    (∑ idx : FVMGridIndex N, fvmStep aFace σ h Δt ρ idx) = ∑ idx : FVMGridIndex N, ρ idx := by
  rw [Finset.sum_congr rfl fun idx _ ↦ fvmStep_def aFace σ h Δt ρ idx, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_eq_zero fun k _ ↦ sum_fvmInterfaceFlux_diff_eq_zero aFace σ h ρ k]
  ring

/-- Cell-volume-weighted discrete mass conservation:
$\sum_{\mathbf{i}} h^d \rho_{\mathbf{i}}^{n+1} = \sum_{\mathbf{i}} h^d \rho_{\mathbf{i}}^n$. -/
theorem sum_cellVolume_mul_fvmStep_eq (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ)
    (ρ : FVMGridIndex N → ℝ) :
    (∑ idx : FVMGridIndex N, h ^ d * fvmStep aFace σ h Δt ρ idx) =
      ∑ idx : FVMGridIndex N, h ^ d * ρ idx := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_fvmStep_eq_sum]

/-- Exact discrete mass conservation for the $n$-fold iterate `(fvmStep aFace σ h Δt)^[n]`. -/
theorem sum_fvmStep_iterate_eq_sum (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ) (n : ℕ)
    (ρ : FVMGridIndex N → ℝ) :
    (∑ idx : FVMGridIndex N, (fvmStep aFace σ h Δt)^[n] ρ idx) =
      ∑ idx : FVMGridIndex N, ρ idx := by
  induction n with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', sum_fvmStep_eq_sum, ih]

/-- Cell-volume-weighted discrete mass conservation for the $n$-fold iterate
`(fvmStep aFace σ h Δt)^[n]`. -/
theorem sum_cellVolume_mul_fvmStep_iterate_eq (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ)
    (n : ℕ) (ρ : FVMGridIndex N → ℝ) :
    (∑ idx : FVMGridIndex N, h ^ d * (fvmStep aFace σ h Δt)^[n] ρ idx) =
      ∑ idx : FVMGridIndex N, h ^ d * ρ idx := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_fvmStep_iterate_eq_sum]

end EquivalenceAndConservation

end Papers.arxiv_2607_07919
