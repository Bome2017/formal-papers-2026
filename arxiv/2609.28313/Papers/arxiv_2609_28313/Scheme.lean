module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Duprez, Vanessa Lleras, Alexei
   Lozinski, Vincent Vigon, Lisl Weynans, "phi-FD, a second order finite difference scheme for
   geometries defined by a level-set function: the Neumann case", arXiv:2609.28313,
   https://arxiv.org/abs/2609.28313. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.GridFlux
public import PaperLib.NumericalAnalysis.FiniteDifference.OneSidedDifference
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The $\varphi$-FD Scheme for Poisson–Neumann Problems

Formalization of Section 2 of Duprez, Lleras, Lozinski, Vigon, and Weynans
(`arXiv:2609.28313`): the Cartesian grid $x_\alpha = \alpha h$, level-set interior and boundary
node sets $\Omega_h^{\mathrm{in}}$, $\partial\Omega_h$, and $\Omega_h$, the 5-point discrete
Laplacian $\Delta_h$, the four-branch discrete gradient $\nabla_h$ (centered, one-sided
second-order forward/backward, and boundary-isolated interior fallback), the coupled-interior-node
selection rule $x_{\alpha_0}$ with threshold $|\varphi_{\alpha_0}| \ge \tau h$, and the
continuous/discrete Neumann boundary residuals.

## Main declarations

* `Papers.arxiv_2609_28313.gridPt`, `Papers.arxiv_2609_28313.unitDir0`,
  `Papers.arxiv_2609_28313.unitDir1`, `Papers.arxiv_2609_28313.unitDirs`:
  2D Cartesian grid points $x_\alpha = \alpha h$ and cardinal direction set $\underline{\delta}$.
* `Papers.arxiv_2609_28313.omegaIn`, `Papers.arxiv_2609_28313.bdryOmega`,
  `Papers.arxiv_2609_28313.omegaH`: interior, boundary, and computational grid index sets.
* `Papers.arxiv_2609_28313.discreteLaplacian`: 5-point discrete Laplacian $\Delta_h$.
* `Papers.arxiv_2609_28313.discretePartial`, `Papers.arxiv_2609_28313.discreteGrad`,
  `Papers.arxiv_2609_28313.IsBoundaryIsolatedDir`,
  `Papers.arxiv_2609_28313.IsBoundaryIsolated`: discrete directional derivatives `\eqref{eq:grad}`
  and boundary-isolation predicates.
* `Papers.arxiv_2609_28313.nearestGridNode`, `Papers.arxiv_2609_28313.tauCoupledNode`:
  nearest-node selector and $\tau$-threshold coupled interior node rule.
* `Papers.arxiv_2609_28313.continuousNeumannResidual`,
  `Papers.arxiv_2609_28313.discreteNeumannResidual`,
  `Papers.arxiv_2609_28313.boundaryEquationResidual`,
  `Papers.arxiv_2609_28313.interiorEquationResidual`: continuous and discrete PDE/boundary
  residuals `\eqref{eq:Neumann}`, `\eqref{eq:sys}`, `\eqref{eq:scalar_field}`.

## Source correspondence

* `phiFD_neumann.tex`:
  - Grid and domain sets `\Omega_h^{\text{in}}`, `\partial\Omega_h`, `\Omega_h` (lines 80–86).
  - Five-point Laplacian `\Delta_h` and discrete system `\eqref{eq:sys}` (lines 88–99).
  - Discrete gradient `\eqref{eq:grad}` and boundary-isolated condition (lines 100–109).
  - Scalar field `F = p \varphi` `\eqref{eq:scalar_field}` and `\alpha_0` rule (lines 112–118).

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace Set
open scoped Gradient

namespace Papers.arxiv_2609_28313

/-! ### 1. Cartesian Grid and Cardinal Directions -/

section Grid

/-- First cardinal lattice unit vector `e₀ = (1, 0) ∈ ℤ²`. -/
@[expose] def unitDir0 : Fin 2 → ℤ := Pi.single (0 : Fin 2) 1

/-- Second cardinal lattice unit vector `e₁ = (0, 1) ∈ ℤ²`. -/
@[expose] def unitDir1 : Fin 2 → ℤ := Pi.single (1 : Fin 2) 1

/-- Cardinal lattice basis vector `e_k` for `k : Fin 2`. -/
@[expose] def unitDir (k : Fin 2) : Fin 2 → ℤ := Pi.single k 1

lemma unitDir_zero : unitDir 0 = unitDir0 := rfl
lemma unitDir_one : unitDir 1 = unitDir1 := rfl

@[simp] lemma unitDir_apply_self (k : Fin 2) : unitDir k k = 1 := Pi.single_eq_same k 1
@[simp] lemma unitDir_apply_ne {i k : Fin 2} (hik : i ≠ k) : unitDir k i = 0 :=
  Pi.single_eq_of_ne hik 1

/-- The four-element cardinal direction set `δ̲ = {e₀, e₁, -e₀, -e₁} ⊂ ℤ²`. -/
@[expose] def unitDirs : Finset (Fin 2 → ℤ) :=
  {unitDir0, unitDir1, -unitDir0, -unitDir1}

lemma unitDir0_ne_unitDir1 : unitDir0 ≠ unitDir1 := by
  intro h
  have h0 := congrFun h 0
  simp [unitDir0, unitDir1] at h0

lemma unitDir0_ne_neg_unitDir0 : unitDir0 ≠ -unitDir0 := by
  intro h
  have h0 := congrFun h 0
  simp [unitDir0] at h0

lemma unitDir0_ne_neg_unitDir1 : unitDir0 ≠ -unitDir1 := by
  intro h
  have h0 := congrFun h 0
  simp [unitDir0, unitDir1] at h0

lemma unitDir1_ne_neg_unitDir0 : unitDir1 ≠ -unitDir0 := by
  intro h
  have h0 := congrFun h 0
  simp [unitDir0, unitDir1] at h0

lemma unitDir1_ne_neg_unitDir1 : unitDir1 ≠ -unitDir1 := by
  intro h
  have h1 := congrFun h 1
  simp [unitDir1] at h1

lemma neg_unitDir0_ne_neg_unitDir1 : -unitDir0 ≠ -unitDir1 := by
  intro h
  exact unitDir0_ne_unitDir1 (neg_injective h)

@[simp]
lemma mem_unitDirs_iff {δ : Fin 2 → ℤ} :
    δ ∈ unitDirs ↔ δ = unitDir0 ∨ δ = unitDir1 ∨ δ = -unitDir0 ∨ δ = -unitDir1 := by
  simp [unitDirs]

/-- Sum over `unitDirs` expands into the four cardinal directions. -/
lemma sum_unitDirs (f : (Fin 2 → ℤ) → ℝ) :
    ∑ δ ∈ unitDirs, f δ = f unitDir0 + f unitDir1 + f (-unitDir0) + f (-unitDir1) := by
  have h1 : unitDir0 ∉ ({unitDir1, -unitDir0, -unitDir1} : Finset (Fin 2 → ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨unitDir0_ne_unitDir1, unitDir0_ne_neg_unitDir0, unitDir0_ne_neg_unitDir1⟩
  have h2 : unitDir1 ∉ ({-unitDir0, -unitDir1} : Finset (Fin 2 → ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨unitDir1_ne_neg_unitDir0, unitDir1_ne_neg_unitDir1⟩
  have h3 : -unitDir0 ∉ ({-unitDir1} : Finset (Fin 2 → ℤ)) := by
    simpa only [Finset.mem_singleton] using neg_unitDir0_ne_neg_unitDir1
  rw [unitDirs, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton]
  ring

/-- Every `δ ∈ unitDirs` has `-δ ∈ unitDirs`. -/
lemma neg_mem_unitDirs {δ : Fin 2 → ℤ} (hδ : δ ∈ unitDirs) : -δ ∈ unitDirs := by
  rcases mem_unitDirs_iff.mp hδ with rfl | rfl | rfl | rfl <;> simp

/-- Cartesian grid point `x_α = α h` in `EuclideanSpace ℝ (Fin 2)`, wrapping
`NumericalAnalysis.gridPoint h 0 α`. -/
@[expose] noncomputable def gridPt (h : ℝ) (α : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin 2) :=
  NumericalAnalysis.gridPoint h 0 α

lemma gridPt_def (h : ℝ) : gridPt h = NumericalAnalysis.gridPoint h 0 := rfl

@[simp, grind =]
lemma gridPt_apply (h : ℝ) (α : Fin 2 → ℤ) (k : Fin 2) :
    gridPt h α k = (α k : ℝ) * h := by
  simp [gridPt]

@[simp]
lemma gridPt_zero (h : ℝ) : gridPt h 0 = 0 := by
  simp [gridPt]

lemma gridPt_add (h : ℝ) (α β : Fin 2 → ℤ) :
    gridPt h (α + β) = gridPt h α + gridPt h β := by
  ext k
  simp [Pi.add_apply, Int.cast_add, add_mul]

lemma gridPt_sub (h : ℝ) (α β : Fin 2 → ℤ) :
    gridPt h (α - β) = gridPt h α - gridPt h β := by
  ext k
  simp [Pi.sub_apply, Int.cast_sub, sub_mul]

lemma gridPt_add_zsmul_unitDir (h : ℝ) (α : Fin 2 → ℤ) (k : Fin 2) (m : ℤ) :
    gridPt h (α + m • unitDir k) = NumericalAnalysis.gridShift h k m (gridPt h α) := by
  ext i
  by_cases hik : i = k
  · subst hik
    simp [Int.cast_add, add_mul]
  · simp [hik]

lemma gridPt_add_unitDir (h : ℝ) (α : Fin 2 → ℤ) (k : Fin 2) :
    gridPt h (α + unitDir k) = gridPt h α + h • EuclideanSpace.single k 1 := by
  simpa using gridPt_add_zsmul_unitDir h α k 1

lemma gridPt_sub_unitDir (h : ℝ) (α : Fin 2 → ℤ) (k : Fin 2) :
    gridPt h (α - unitDir k) = gridPt h α - h • EuclideanSpace.single k 1 := by
  rw [sub_eq_add_neg, show -(unitDir k) = (-1 : ℤ) • unitDir k by simp]
  rw [gridPt_add_zsmul_unitDir]
  simp [NumericalAnalysis.gridShift_apply, sub_eq_add_neg]

lemma gridPt_injective {h : ℝ} (hh : h ≠ 0) : Function.Injective (gridPt h) := by
  intro α β hab
  ext k
  have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) hab
  simp only [gridPt_apply] at hk
  exact_mod_cast mul_right_cancel₀ hh hk

/-- Norm of `gridPt h (α + δ) - gridPt h α` equals `|h|` for every `δ ∈ unitDirs`. -/
lemma norm_gridPt_add_unitDir_sub {h : ℝ} {α δ : Fin 2 → ℤ} (hδ : δ ∈ unitDirs) :
    ‖gridPt h (α + δ) - gridPt h α‖ = |h| := by
  rw [gridPt_add, add_sub_cancel_left]
  have hsingle : ∃ k : Fin 2, ∃ s : ℝ, |s| = 1 ∧
      gridPt h δ = (s * h) • EuclideanSpace.single k 1 := by
    rcases mem_unitDirs_iff.mp hδ with rfl | rfl | rfl | rfl
    · refine ⟨0, 1, by simp, ?_⟩; ext i; fin_cases i <;> simp [unitDir0]
    · refine ⟨1, 1, by simp, ?_⟩; ext i; fin_cases i <;> simp [unitDir1]
    · refine ⟨0, -1, by simp, ?_⟩; ext i; fin_cases i <;> simp [unitDir0]
    · refine ⟨1, -1, by simp, ?_⟩; ext i; fin_cases i <;> simp [unitDir1]
  obtain ⟨k, s, hs, hEq⟩ := hsingle
  have he : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
  rw [hEq, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, hs, one_mul]

/-- Squared integer Euclidean distance between two grid indices. -/
@[expose] def sqGridDist (α β : Fin 2 → ℤ) : ℕ :=
  (α 0 - β 0).natAbs ^ 2 + (α 1 - β 1).natAbs ^ 2

lemma sqGridDist_def (α β : Fin 2 → ℤ) :
    sqGridDist α β = (α 0 - β 0).natAbs ^ 2 + (α 1 - β 1).natAbs ^ 2 := rfl

@[simp] lemma sqGridDist_self (α : Fin 2 → ℤ) : sqGridDist α α = 0 := by
  simp [sqGridDist]

lemma sqGridDist_comm (α β : Fin 2 → ℤ) : sqGridDist α β = sqGridDist β α := by
  simp only [sqGridDist]
  rw [← Int.natAbs_neg (α 0 - β 0), neg_sub, ← Int.natAbs_neg (α 1 - β 1), neg_sub]

/-- Euclidean squared distance `‖gridPt h α - gridPt h β‖ ^ 2` equals `sqGridDist α β * h ^ 2`. -/
lemma norm_gridPt_sub_sq (h : ℝ) (α β : Fin 2 → ℤ) :
    ‖gridPt h α - gridPt h β‖ ^ 2 = (sqGridDist α β : ℝ) * h ^ 2 := by
  rw [← gridPt_sub, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sqGridDist]
  have hcast : ∀ z : ℤ, ((z.natAbs : ℝ) ^ 2) = (z : ℝ) ^ 2 := fun z ↦ by
    rw [← Int.cast_natCast z.natAbs, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  simp only [gridPt_apply, Pi.sub_apply, Int.cast_sub, Nat.cast_add, Nat.cast_pow, hcast]
  ring

lemma norm_gridPt_sub_eq_sqrt (h : ℝ) (α β : Fin 2 → ℤ) :
    ‖gridPt h α - gridPt h β‖ = Real.sqrt (sqGridDist α β : ℝ) * |h| := by
  have hnonneg : 0 ≤ ‖gridPt h α - gridPt h β‖ := norm_nonneg _
  rw [← Real.sqrt_sq hnonneg, norm_gridPt_sub_sq, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq_eq_abs]

lemma norm_gridPt_sub_le_iff {h : ℝ} (hh : 0 < h) (α β γ : Fin 2 → ℤ) :
    ‖gridPt h α - gridPt h β‖ ≤ ‖gridPt h α - gridPt h γ‖ ↔
      sqGridDist α β ≤ sqGridDist α γ := by
  rw [norm_gridPt_sub_eq_sqrt, norm_gridPt_sub_eq_sqrt, abs_of_pos hh]
  constructor
  · intro hle
    have h1 : Real.sqrt (sqGridDist α β : ℝ) ≤ Real.sqrt (sqGridDist α γ : ℝ) :=
      le_of_mul_le_mul_right hle hh
    exact_mod_cast (Real.sqrt_le_sqrt_iff (Nat.cast_nonneg _)).mp h1
  · intro hle
    have h1 : Real.sqrt (sqGridDist α β : ℝ) ≤ Real.sqrt (sqGridDist α γ : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr hle)
    exact mul_le_mul_of_nonneg_right h1 hh.le

end Grid

/-! ### 2. Interior, Boundary, and Computational Grid Domains -/

section DomainSubsets

variable (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℝ)

/-- Interior grid index set `Ω_h^{in} = {α ∈ ℤ² : φ(x_α) < 0}`. -/
def omegaIn : Set (Fin 2 → ℤ) :=
  {α | φ (gridPt h α) < 0}

/-- Boundary grid index set `∂Ω_h = {α ∉ Ω_h^{in} : ∃ δ ∈ δ̲, α + δ ∈ Ω_h^{in}}`. -/
def bdryOmega : Set (Fin 2 → ℤ) :=
  {α | α ∉ omegaIn φ h ∧ ∃ δ ∈ unitDirs, α + δ ∈ omegaIn φ h}

/-- Computational grid index set `Ω_h = Ω_h^{in} ∪ ∂Ω_h`. -/
def omegaH : Set (Fin 2 → ℤ) :=
  omegaIn φ h ∪ bdryOmega φ h

@[simp] lemma mem_omegaIn_iff {α : Fin 2 → ℤ} :
    α ∈ omegaIn φ h ↔ φ (gridPt h α) < 0 := Iff.rfl

@[simp] lemma mem_bdryOmega_iff {α : Fin 2 → ℤ} :
    α ∈ bdryOmega φ h ↔ α ∉ omegaIn φ h ∧ ∃ δ ∈ unitDirs, α + δ ∈ omegaIn φ h := Iff.rfl

@[simp] lemma mem_omegaH_iff {α : Fin 2 → ℤ} :
    α ∈ omegaH φ h ↔ α ∈ omegaIn φ h ∨ α ∈ bdryOmega φ h := Iff.rfl

lemma mem_omegaH_of_mem_omegaIn {α : Fin 2 → ℤ} (hα : α ∈ omegaIn φ h) :
    α ∈ omegaH φ h := Or.inl hα

lemma mem_omegaH_of_mem_bdryOmega {α : Fin 2 → ℤ} (hα : α ∈ bdryOmega φ h) :
    α ∈ omegaH φ h := Or.inr hα

lemma not_mem_omegaIn_of_mem_bdryOmega {α : Fin 2 → ℤ} (hα : α ∈ bdryOmega φ h) :
    α ∉ omegaIn φ h := hα.1

lemma not_mem_bdryOmega_of_mem_omegaIn {α : Fin 2 → ℤ} (hα : α ∈ omegaIn φ h) :
    α ∉ bdryOmega φ h := fun hbd ↦ hbd.1 hα

lemma nonneg_of_mem_bdryOmega {α : Fin 2 → ℤ} (hα : α ∈ bdryOmega φ h) :
    0 ≤ φ (gridPt h α) := not_lt.mp hα.1

lemma omegaIn_nonempty_of_mem_bdryOmega {α : Fin 2 → ℤ} (hα : α ∈ bdryOmega φ h) :
    (omegaIn φ h).Nonempty := by
  rcases hα.2 with ⟨δ, _, hδ⟩
  exact ⟨α + δ, hδ⟩

/-- Every 4-neighbor `α + δ` (`δ ∈ unitDirs`) of an interior node `α ∈ Ω_h^{in}` lies in `Ω_h`. -/
lemma mem_omegaH_add_of_mem_omegaIn {α δ : Fin 2 → ℤ}
    (hα : α ∈ omegaIn φ h) (hδ : δ ∈ unitDirs) :
    α + δ ∈ omegaH φ h := by
  by_cases had : α + δ ∈ omegaIn φ h
  · exact Or.inl had
  · refine Or.inr ⟨had, -δ, neg_mem_unitDirs hδ, ?_⟩
    simpa [add_assoc] using hα

lemma mem_omegaH_add_unitDir_of_mem_omegaIn {α : Fin 2 → ℤ}
    (hα : α ∈ omegaIn φ h) (k : Fin 2) :
    α + unitDir k ∈ omegaH φ h := by
  apply mem_omegaH_add_of_mem_omegaIn φ h hα
  fin_cases k <;> simp [unitDir, unitDir0, unitDir1]

lemma mem_omegaH_sub_unitDir_of_mem_omegaIn {α : Fin 2 → ℤ}
    (hα : α ∈ omegaIn φ h) (k : Fin 2) :
    α - unitDir k ∈ omegaH φ h := by
  rw [sub_eq_add_neg]
  apply mem_omegaH_add_of_mem_omegaIn φ h hα
  fin_cases k <;> simp [unitDir, unitDir0, unitDir1]

end DomainSubsets

/-! ### 3. Five-Point Discrete Laplacian and Four-Branch Discrete Gradient -/

section Operators

/-- Standard 5-point discrete Laplacian `(Δ_h v)_α = (∑_{δ ∈ δ̲} v_{α+δ} - 4 v_α) / h²`. -/
@[expose] noncomputable def discreteLaplacian (h : ℝ) (v : (Fin 2 → ℤ) → ℝ)
    (α : Fin 2 → ℤ) : ℝ :=
  (∑ δ ∈ unitDirs, v (α + δ) - 4 * v α) / h ^ 2

lemma discreteLaplacian_def (h : ℝ) (v : (Fin 2 → ℤ) → ℝ) :
    discreteLaplacian h v = fun α ↦ (∑ δ ∈ unitDirs, v (α + δ) - 4 * v α) / h ^ 2 := rfl

lemma discreteLaplacian_apply (h : ℝ) (v : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    discreteLaplacian h v α =
      (v (α + unitDir0) + v (α - unitDir0) - 2 * v α) / h ^ 2 +
        (v (α + unitDir1) + v (α - unitDir1) - 2 * v α) / h ^ 2 := by
  rw [discreteLaplacian, sum_unitDirs]
  simp only [← sub_eq_add_neg]
  ring

lemma discreteLaplacian_congr {h : ℝ} {v w : (Fin 2 → ℤ) → ℝ} {α : Fin 2 → ℤ}
    (h0 : v α = w α) (hnb : ∀ δ ∈ unitDirs, v (α + δ) = w (α + δ)) :
    discreteLaplacian h v α = discreteLaplacian h w α := by
  simp only [discreteLaplacian, h0]
  congr 2
  exact Finset.sum_congr rfl fun δ hδ ↦ hnb δ hδ

@[simp] lemma discreteLaplacian_const (h c : ℝ) (α : Fin 2 → ℤ) :
    discreteLaplacian h (fun _ ↦ c) α = 0 := by
  rw [discreteLaplacian_apply]
  ring

@[simp] lemma discreteLaplacian_add (h : ℝ) (v w : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    discreteLaplacian h (fun β ↦ v β + w β) α =
      discreteLaplacian h v α + discreteLaplacian h w α := by
  simp only [discreteLaplacian_apply]
  ring

@[simp] lemma discreteLaplacian_sub (h : ℝ) (v w : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    discreteLaplacian h (fun β ↦ v β - w β) α =
      discreteLaplacian h v α - discreteLaplacian h w α := by
  simp only [discreteLaplacian_apply]
  ring

@[simp] lemma discreteLaplacian_smul (h c : ℝ) (v : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    discreteLaplacian h (fun β ↦ c * v β) α = c * discreteLaplacian h v α := by
  simp only [discreteLaplacian_apply]
  ring

/-- A node `α` is boundary-isolated in coordinate direction `k : Fin 2` when neither the centered
stencil `{α ± e_k}`, the forward 2nd-order stencil `{α, α + e_k, α + 2e_k}`, nor the backward
2nd-order stencil `{α, α - e_k, α - 2e_k}` lies inside `Ω`. -/
def IsBoundaryIsolatedDir (Ω : Set (Fin 2 → ℤ)) (k : Fin 2) (α : Fin 2 → ℤ) : Prop :=
  ¬ (α + unitDir k ∈ Ω ∧ α - unitDir k ∈ Ω) ∧
  ¬ (α + unitDir k ∈ Ω ∧ α + (2 : ℤ) • unitDir k ∈ Ω ∧ α - unitDir k ∉ Ω) ∧
  ¬ (α - unitDir k ∈ Ω ∧ α - (2 : ℤ) • unitDir k ∈ Ω ∧ α + unitDir k ∉ Ω)

/-- A node `α` is boundary-isolated if it is boundary-isolated in at least one coordinate
direction `k : Fin 2`. -/
def IsBoundaryIsolated (Ω : Set (Fin 2 → ℤ)) (α : Fin 2 → ℤ) : Prop :=
  ∃ k : Fin 2, IsBoundaryIsolatedDir Ω k α

@[simp] lemma isBoundaryIsolated_iff (Ω : Set (Fin 2 → ℤ)) (α : Fin 2 → ℤ) :
    IsBoundaryIsolated Ω α ↔ ∃ k : Fin 2, IsBoundaryIsolatedDir Ω k α := Iff.rfl

lemma isBoundaryIsolatedDir_iff_mem_not (Ω : Set (Fin 2 → ℤ)) (k : Fin 2) (α : Fin 2 → ℤ) :
    IsBoundaryIsolatedDir Ω k α ↔
      ¬ (α + unitDir k ∈ Ω ∧ α - unitDir k ∈ Ω) ∧
      ¬ (α + unitDir k ∈ Ω ∧ α + (2 : ℤ) • unitDir k ∈ Ω) ∧
      ¬ (α - unitDir k ∈ Ω ∧ α - (2 : ℤ) • unitDir k ∈ Ω) := by
  rw [IsBoundaryIsolatedDir]
  tauto

/-- Interior nodes `α ∈ Ω_h^{in}` are never boundary-isolated in either direction. -/
lemma not_isBoundaryIsolatedDir_of_mem_omegaIn {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {h : ℝ}
    {α : Fin 2 → ℤ} (hα : α ∈ omegaIn φ h) (k : Fin 2) :
    ¬ IsBoundaryIsolatedDir (omegaH φ h) k α := by
  intro hIso
  exact hIso.1 ⟨mem_omegaH_add_unitDir_of_mem_omegaIn φ h hα k,
    mem_omegaH_sub_unitDir_of_mem_omegaIn φ h hα k⟩

/-- Four-branch discrete directional derivative `\partial_{e_k} v_\alpha` from `\eqref{eq:grad}`. -/
noncomputable def discretePartial (Ω : Set (Fin 2 → ℤ)) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    (h : ℝ) (k : Fin 2) (v : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) : ℝ :=
  @ite _ (α + unitDir k ∈ Ω ∧ α - unitDir k ∈ Ω) (Classical.propDecidable _)
    ((v (α + unitDir k) - v (α - unitDir k)) / (2 * h))
    (@ite _ (α + unitDir k ∈ Ω ∧ α + (2 : ℤ) • unitDir k ∈ Ω ∧ α - unitDir k ∉ Ω)
      (Classical.propDecidable _)
      ((-3 * v α + 4 * v (α + unitDir k) - v (α + (2 : ℤ) • unitDir k)) / (2 * h))
      (@ite _ (α - unitDir k ∈ Ω ∧ α - (2 : ℤ) • unitDir k ∈ Ω ∧ α + unitDir k ∉ Ω)
        (Classical.propDecidable _)
        ((3 * v α - 4 * v (α - unitDir k) + v (α - (2 : ℤ) • unitDir k)) / (2 * h))
        ((v (α₀ α + unitDir k) - v (α₀ α - unitDir k)) / (2 * h))))

lemma discretePartial_centered {Ω : Set (Fin 2 → ℤ)} {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)}
    {h : ℝ} {k : Fin 2} (v : (Fin 2 → ℤ) → ℝ) {α : Fin 2 → ℤ}
    (hp : α + unitDir k ∈ Ω) (hm : α - unitDir k ∈ Ω) :
    discretePartial Ω α₀ h k v α = (v (α + unitDir k) - v (α - unitDir k)) / (2 * h) := by
  unfold discretePartial
  split_ifs <;> first | rfl | (exfalso; tauto)

lemma discretePartial_forward {Ω : Set (Fin 2 → ℤ)} {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)}
    {h : ℝ} {k : Fin 2} (v : (Fin 2 → ℤ) → ℝ) {α : Fin 2 → ℤ}
    (hp : α + unitDir k ∈ Ω) (hp2 : α + (2 : ℤ) • unitDir k ∈ Ω)
    (hm : α - unitDir k ∉ Ω) :
    discretePartial Ω α₀ h k v α =
      (-3 * v α + 4 * v (α + unitDir k) - v (α + (2 : ℤ) • unitDir k)) / (2 * h) := by
  unfold discretePartial
  split_ifs <;> first | rfl | (exfalso; tauto)

lemma discretePartial_backward {Ω : Set (Fin 2 → ℤ)} {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)}
    {h : ℝ} {k : Fin 2} (v : (Fin 2 → ℤ) → ℝ) {α : Fin 2 → ℤ}
    (hm : α - unitDir k ∈ Ω) (hm2 : α - (2 : ℤ) • unitDir k ∈ Ω)
    (hp : α + unitDir k ∉ Ω) :
    discretePartial Ω α₀ h k v α =
      (3 * v α - 4 * v (α - unitDir k) + v (α - (2 : ℤ) • unitDir k)) / (2 * h) := by
  unfold discretePartial
  split_ifs <;> first | rfl | (exfalso; tauto)

lemma discretePartial_isolated {Ω : Set (Fin 2 → ℤ)} {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)}
    {h : ℝ} {k : Fin 2} (v : (Fin 2 → ℤ) → ℝ) {α : Fin 2 → ℤ}
    (hIso : IsBoundaryIsolatedDir Ω k α) :
    discretePartial Ω α₀ h k v α =
      (v (α₀ α + unitDir k) - v (α₀ α - unitDir k)) / (2 * h) := by
  rcases hIso with ⟨h1, h2, h3⟩
  unfold discretePartial
  split_ifs
  rfl

/-- Case split over the four stencil branches of `discretePartial`. -/
lemma discretePartial_cases (Ω : Set (Fin 2 → ℤ)) (k : Fin 2) (α : Fin 2 → ℤ) :
    (α + unitDir k ∈ Ω ∧ α - unitDir k ∈ Ω) ∨
    (α + unitDir k ∈ Ω ∧ α + (2 : ℤ) • unitDir k ∈ Ω ∧ α - unitDir k ∉ Ω) ∨
    (α - unitDir k ∈ Ω ∧ α - (2 : ℤ) • unitDir k ∈ Ω ∧ α + unitDir k ∉ Ω) ∨
    IsBoundaryIsolatedDir Ω k α := by
  by_cases h1 : α + unitDir k ∈ Ω ∧ α - unitDir k ∈ Ω
  · exact Or.inl h1
  · by_cases h2 : α + unitDir k ∈ Ω ∧ α + (2 : ℤ) • unitDir k ∈ Ω ∧ α - unitDir k ∉ Ω
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : α - unitDir k ∈ Ω ∧ α - (2 : ℤ) • unitDir k ∈ Ω ∧ α + unitDir k ∉ Ω
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))

lemma discretePartial_congr_on_omegaH {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} {k : Fin 2}
    {v w : (Fin 2 → ℤ) → ℝ} {α : Fin 2 → ℤ}
    (hα : α ∈ omegaH φ h) (hα₀ : α₀ α ∈ omegaIn φ h)
    (hvw : ∀ β ∈ omegaH φ h, v β = w β) :
    discretePartial (omegaH φ h) α₀ h k v α = discretePartial (omegaH φ h) α₀ h k w α := by
  rcases discretePartial_cases (omegaH φ h) k α with
    ⟨hp, hm⟩ | ⟨hp, hp2, hm⟩ | ⟨hm, hm2, hp⟩ | hIso
  · rw [discretePartial_centered v hp hm, discretePartial_centered w hp hm,
      hvw _ hp, hvw _ hm]
  · rw [discretePartial_forward v hp hp2 hm, discretePartial_forward w hp hp2 hm,
      hvw _ hα, hvw _ hp, hvw _ hp2]
  · rw [discretePartial_backward v hm hm2 hp, discretePartial_backward w hm hm2 hp,
      hvw _ hα, hvw _ hm, hvw _ hm2]
  · rw [discretePartial_isolated v hIso, discretePartial_isolated w hIso,
      hvw _ (mem_omegaH_add_unitDir_of_mem_omegaIn φ h hα₀ k),
      hvw _ (mem_omegaH_sub_unitDir_of_mem_omegaIn φ h hα₀ k)]

@[simp] lemma discretePartial_const (Ω : Set (Fin 2 → ℤ)) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    (h : ℝ) (k : Fin 2) (c : ℝ) (α : Fin 2 → ℤ) :
    discretePartial Ω α₀ h k (fun _ ↦ c) α = 0 := by
  rcases discretePartial_cases Ω k α with
    ⟨hp, hm⟩ | ⟨hp, hp2, hm⟩ | ⟨hm, hm2, hp⟩ | hIso
  · rw [discretePartial_centered _ hp hm]; ring
  · rw [discretePartial_forward _ hp hp2 hm]; ring
  · rw [discretePartial_backward _ hm hm2 hp]; ring
  · rw [discretePartial_isolated _ hIso]; ring

@[simp] lemma discretePartial_add (Ω : Set (Fin 2 → ℤ)) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    (h : ℝ) (k : Fin 2) (v w : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    discretePartial Ω α₀ h k (fun β ↦ v β + w β) α =
      discretePartial Ω α₀ h k v α + discretePartial Ω α₀ h k w α := by
  rcases discretePartial_cases Ω k α with
    ⟨hp, hm⟩ | ⟨hp, hp2, hm⟩ | ⟨hm, hm2, hp⟩ | hIso
  · rw [discretePartial_centered _ hp hm, discretePartial_centered _ hp hm,
      discretePartial_centered _ hp hm]; ring
  · rw [discretePartial_forward _ hp hp2 hm, discretePartial_forward _ hp hp2 hm,
      discretePartial_forward _ hp hp2 hm]; ring
  · rw [discretePartial_backward _ hm hm2 hp, discretePartial_backward _ hm hm2 hp,
      discretePartial_backward _ hm hm2 hp]; ring
  · rw [discretePartial_isolated _ hIso, discretePartial_isolated _ hIso,
      discretePartial_isolated _ hIso]; ring

@[simp] lemma discretePartial_sub (Ω : Set (Fin 2 → ℤ)) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    (h : ℝ) (k : Fin 2) (v w : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    discretePartial Ω α₀ h k (fun β ↦ v β - w β) α =
      discretePartial Ω α₀ h k v α - discretePartial Ω α₀ h k w α := by
  rcases discretePartial_cases Ω k α with
    ⟨hp, hm⟩ | ⟨hp, hp2, hm⟩ | ⟨hm, hm2, hp⟩ | hIso
  · rw [discretePartial_centered _ hp hm, discretePartial_centered _ hp hm,
      discretePartial_centered _ hp hm]; ring
  · rw [discretePartial_forward _ hp hp2 hm, discretePartial_forward _ hp hp2 hm,
      discretePartial_forward _ hp hp2 hm]; ring
  · rw [discretePartial_backward _ hm hm2 hp, discretePartial_backward _ hm hm2 hp,
      discretePartial_backward _ hm hm2 hp]; ring
  · rw [discretePartial_isolated _ hIso, discretePartial_isolated _ hIso,
      discretePartial_isolated _ hIso]; ring

@[simp] lemma discretePartial_smul (Ω : Set (Fin 2 → ℤ)) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    (h : ℝ) (k : Fin 2) (c : ℝ) (v : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    discretePartial Ω α₀ h k (fun β ↦ c * v β) α = c * discretePartial Ω α₀ h k v α := by
  rcases discretePartial_cases Ω k α with
    ⟨hp, hm⟩ | ⟨hp, hp2, hm⟩ | ⟨hm, hm2, hp⟩ | hIso
  · rw [discretePartial_centered _ hp hm, discretePartial_centered _ hp hm]; ring
  · rw [discretePartial_forward _ hp hp2 hm, discretePartial_forward _ hp hp2 hm]; ring
  · rw [discretePartial_backward _ hm hm2 hp, discretePartial_backward _ hm hm2 hp]; ring
  · rw [discretePartial_isolated _ hIso, discretePartial_isolated _ hIso]; ring

/-- Exact identification of `discretePartial` with `NumericalAnalysis.dirCenteredFirstDiff`,
`dirForwardSecondOrderDiff`, and `dirBackwardSecondOrderDiff` when `v = u ∘ gridPt h`. -/
lemma discretePartial_comp_gridPt_centered {Ω : Set (Fin 2 → ℤ)}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} {k : Fin 2} (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {α : Fin 2 → ℤ} (hp : α + unitDir k ∈ Ω) (hm : α - unitDir k ∈ Ω) :
    discretePartial Ω α₀ h k (u ∘ gridPt h) α =
      NumericalAnalysis.dirCenteredFirstDiff k h u (gridPt h α) := by
  rw [discretePartial_centered (u ∘ gridPt h) hp hm,
    NumericalAnalysis.dirCenteredFirstDiff_apply, Function.comp_apply, Function.comp_apply,
    gridPt_add_unitDir, gridPt_sub_unitDir, div_eq_inv_mul, mul_comm (2 * h)⁻¹]

lemma discretePartial_comp_gridPt_forward {Ω : Set (Fin 2 → ℤ)}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} {k : Fin 2} (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {α : Fin 2 → ℤ} (hp : α + unitDir k ∈ Ω) (hp2 : α + (2 : ℤ) • unitDir k ∈ Ω)
    (hm : α - unitDir k ∉ Ω) :
    discretePartial Ω α₀ h k (u ∘ gridPt h) α =
      NumericalAnalysis.dirForwardSecondOrderDiff k h u (gridPt h α) := by
  rw [discretePartial_forward (u ∘ gridPt h) hp hp2 hm,
    NumericalAnalysis.dirForwardSecondOrderDiff_apply, Function.comp_apply, Function.comp_apply,
    Function.comp_apply, gridPt_add_unitDir, gridPt_add_zsmul_unitDir,
    NumericalAnalysis.gridShift_apply, Int.cast_ofNat, div_eq_inv_mul, mul_comm (2 * h)⁻¹]

lemma discretePartial_comp_gridPt_backward {Ω : Set (Fin 2 → ℤ)}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} {k : Fin 2} (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {α : Fin 2 → ℤ} (hm : α - unitDir k ∈ Ω) (hm2 : α - (2 : ℤ) • unitDir k ∈ Ω)
    (hp : α + unitDir k ∉ Ω) :
    discretePartial Ω α₀ h k (u ∘ gridPt h) α =
      NumericalAnalysis.dirBackwardSecondOrderDiff k h u (gridPt h α) := by
  rw [discretePartial_backward (u ∘ gridPt h) hm hm2 hp,
    NumericalAnalysis.dirBackwardSecondOrderDiff_apply, Function.comp_apply, Function.comp_apply,
    Function.comp_apply, gridPt_sub_unitDir,
    show α - (2 : ℤ) • unitDir k = α + (-2 : ℤ) • unitDir k by module,
    gridPt_add_zsmul_unitDir, NumericalAnalysis.gridShift_apply, Int.cast_neg, Int.cast_ofNat,
    neg_mul, neg_smul, ← sub_eq_add_neg, div_eq_inv_mul, mul_comm (2 * h)⁻¹]

lemma discretePartial_comp_gridPt_isolated {Ω : Set (Fin 2 → ℤ)}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} {k : Fin 2} (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {α : Fin 2 → ℤ} (hIso : IsBoundaryIsolatedDir Ω k α) :
    discretePartial Ω α₀ h k (u ∘ gridPt h) α =
      NumericalAnalysis.dirCenteredFirstDiff k h u (gridPt h (α₀ α)) := by
  rw [discretePartial_isolated (u ∘ gridPt h) hIso,
    NumericalAnalysis.dirCenteredFirstDiff_apply, Function.comp_apply, Function.comp_apply,
    gridPt_add_unitDir, gridPt_sub_unitDir, div_eq_inv_mul, mul_comm (2 * h)⁻¹]

/-- Discrete gradient vector `∇_h v_α = (∂_{e₀} v_α, ∂_{e₁} v_α) ∈ EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def discreteGrad (Ω : Set (Fin 2 → ℤ))
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) (v : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun k : Fin 2 ↦ discretePartial Ω α₀ h k v α

@[simp] lemma discreteGrad_apply (Ω : Set (Fin 2 → ℤ)) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    (h : ℝ) (v : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) (k : Fin 2) :
    discreteGrad Ω α₀ h v α k = discretePartial Ω α₀ h k v α := rfl

lemma discreteGrad_congr_on_omegaH {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} {v w : (Fin 2 → ℤ) → ℝ} {α : Fin 2 → ℤ}
    (hα : α ∈ omegaH φ h) (hα₀ : α₀ α ∈ omegaIn φ h)
    (hvw : ∀ β ∈ omegaH φ h, v β = w β) :
    discreteGrad (omegaH φ h) α₀ h v α = discreteGrad (omegaH φ h) α₀ h w α := by
  ext k
  exact discretePartial_congr_on_omegaH hα hα₀ hvw

@[simp] lemma discreteGrad_const (Ω : Set (Fin 2 → ℤ)) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    (h c : ℝ) (α : Fin 2 → ℤ) :
    discreteGrad Ω α₀ h (fun _ ↦ c) α = 0 := by
  ext k; simp

@[simp] lemma discreteGrad_add (Ω : Set (Fin 2 → ℤ)) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    (h : ℝ) (v w : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    discreteGrad Ω α₀ h (fun β ↦ v β + w β) α =
      discreteGrad Ω α₀ h v α + discreteGrad Ω α₀ h w α := by
  ext k; simp

@[simp] lemma discreteGrad_sub (Ω : Set (Fin 2 → ℤ)) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    (h : ℝ) (v w : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    discreteGrad Ω α₀ h (fun β ↦ v β - w β) α =
      discreteGrad Ω α₀ h v α - discreteGrad Ω α₀ h w α := by
  ext k; simp

@[simp] lemma discreteGrad_smul (Ω : Set (Fin 2 → ℤ)) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    (h c : ℝ) (v : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    discreteGrad Ω α₀ h (fun β ↦ c * v β) α = c • discreteGrad Ω α₀ h v α := by
  ext k; simp

end Operators

/-! ### 4. Coupled Interior Node Selection Rule (`α₀`) -/

section CoupledNode

/-- Minimum squared integer grid distance from `α` to a set `S : Set (Fin 2 → ℤ)` (returns `0` if
`S` is empty). -/
noncomputable def minSqGridDist (S : Set (Fin 2 → ℤ)) (α : Fin 2 → ℤ) : ℕ :=
  @dite _ (∃ d : ℕ, ∃ β ∈ S, sqGridDist α β = d) (Classical.propDecidable _)
    (fun hS ↦ @Nat.find (fun d ↦ ∃ β ∈ S, sqGridDist α β = d) (Classical.decPred _) hS)
    (fun _ ↦ 0)

/-- Nearest node in `S : Set (Fin 2 → ℤ)` to `α` in Euclidean distance (defaults to `α` if `S` is
empty). -/
noncomputable def nearestGridNode (S : Set (Fin 2 → ℤ)) (α : Fin 2 → ℤ) : Fin 2 → ℤ :=
  @dite _ (∃ β : Fin 2 → ℤ, β ∈ S) (Classical.propDecidable _)
    (fun hS ↦ Classical.choose (@Nat.find_spec (fun d ↦ ∃ β ∈ S, sqGridDist α β = d)
      (Classical.decPred _)
      (⟨sqGridDist α (Classical.choose hS), Classical.choose hS, Classical.choose_spec hS, rfl⟩ :
        ∃ d : ℕ, ∃ β ∈ S, sqGridDist α β = d)))
    (fun _ ↦ α)

lemma nearestGridNode_mem {S : Set (Fin 2 → ℤ)} (hS : S.Nonempty) (α : Fin 2 → ℤ) :
    nearestGridNode S α ∈ S := by
  classical
  have hex : ∃ β : Fin 2 → ℤ, β ∈ S := hS
  unfold nearestGridNode
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec (@Nat.find_spec (fun d ↦ ∃ β ∈ S, sqGridDist α β = d)
    (Classical.decPred _)
    (⟨sqGridDist α (Classical.choose hex), Classical.choose hex,
      Classical.choose_spec hex, rfl⟩ : ∃ d : ℕ, ∃ β ∈ S, sqGridDist α β = d))).1

lemma sqGridDist_nearestGridNode_le {S : Set (Fin 2 → ℤ)} (α : Fin 2 → ℤ) {γ : Fin 2 → ℤ}
    (hγ : γ ∈ S) :
    sqGridDist α (nearestGridNode S α) ≤ sqGridDist α γ := by
  classical
  have hex : ∃ β : Fin 2 → ℤ, β ∈ S := ⟨γ, hγ⟩
  unfold nearestGridNode
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hspec := Classical.choose_spec (@Nat.find_spec (fun d ↦ ∃ β ∈ S, sqGridDist α β = d)
    (Classical.decPred _)
    (⟨sqGridDist α (Classical.choose hex), Classical.choose hex,
      Classical.choose_spec hex, rfl⟩ : ∃ d : ℕ, ∃ β ∈ S, sqGridDist α β = d))
  rw [hspec.2]
  exact @Nat.find_min' (fun d ↦ ∃ β ∈ S, sqGridDist α β = d) (Classical.decPred _) _
    (sqGridDist α γ) ⟨γ, hγ, rfl⟩

lemma norm_gridPt_sub_nearestGridNode_le {S : Set (Fin 2 → ℤ)} {h : ℝ} (hh : 0 < h)
    (α : Fin 2 → ℤ) {γ : Fin 2 → ℤ} (hγ : γ ∈ S) :
    ‖gridPt h α - gridPt h (nearestGridNode S α)‖ ≤ ‖gridPt h α - gridPt h γ‖ :=
  (norm_gridPt_sub_le_iff hh α _ γ).mpr (sqGridDist_nearestGridNode_le α hγ)

/-- Subset of interior nodes satisfying the paper's threshold `|φ(x_β)| ≥ τ h`. -/
def tauCoupledSet (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (h τ : ℝ) : Set (Fin 2 → ℤ) :=
  {β ∈ omegaIn φ h | τ * h ≤ |φ (gridPt h β)|}

@[simp] lemma mem_tauCoupledSet_iff {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {h τ : ℝ}
    {β : Fin 2 → ℤ} :
    β ∈ tauCoupledSet φ h τ ↔ β ∈ omegaIn φ h ∧ τ * h ≤ |φ (gridPt h β)| := Iff.rfl

/-- Paper's coupled interior node rule `α₀`: nearest interior node among those satisfying
`|φ(x_β)| ≥ τ h` (with `τ = 0.1` in the paper), falling back to the nearest interior node if none
qualifies. -/
noncomputable def tauCoupledNode (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (h τ : ℝ)
    (α : Fin 2 → ℤ) : Fin 2 → ℤ :=
  @ite _ ((tauCoupledSet φ h τ).Nonempty) (Classical.propDecidable _)
    (nearestGridNode (tauCoupledSet φ h τ) α)
    (nearestGridNode (omegaIn φ h) α)

lemma tauCoupledNode_eq_of_nonempty {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {h τ : ℝ}
    (hτ : (tauCoupledSet φ h τ).Nonempty) (α : Fin 2 → ℤ) :
    tauCoupledNode φ h τ α = nearestGridNode (tauCoupledSet φ h τ) α := by
  classical
  unfold tauCoupledNode
  split_ifs
  rfl

lemma tauCoupledNode_eq_of_empty {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {h τ : ℝ}
    (hτ : ¬ (tauCoupledSet φ h τ).Nonempty) (α : Fin 2 → ℤ) :
    tauCoupledNode φ h τ α = nearestGridNode (omegaIn φ h) α := by
  classical
  unfold tauCoupledNode
  split_ifs
  rfl

lemma tauCoupledNode_mem_omegaIn {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {h τ : ℝ}
    (hIn : (omegaIn φ h).Nonempty) (α : Fin 2 → ℤ) :
    tauCoupledNode φ h τ α ∈ omegaIn φ h := by
  classical
  unfold tauCoupledNode
  split_ifs with hτ
  · exact (nearestGridNode_mem hτ α).1
  · exact nearestGridNode_mem hIn α

lemma tauCoupledNode_abs_ge {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {h τ : ℝ}
    (hτ : (tauCoupledSet φ h τ).Nonempty) (α : Fin 2 → ℤ) :
    τ * h ≤ |φ (gridPt h (tauCoupledNode φ h τ α))| := by
  classical
  unfold tauCoupledNode
  split_ifs
  exact (nearestGridNode_mem hτ α).2

lemma norm_gridPt_sub_tauCoupledNode_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {h τ : ℝ}
    (hh : 0 < h) (α : Fin 2 → ℤ) {γ : Fin 2 → ℤ} (hγ : γ ∈ tauCoupledSet φ h τ) :
    ‖gridPt h α - gridPt h (tauCoupledNode φ h τ α)‖ ≤ ‖gridPt h α - gridPt h γ‖ := by
  classical
  have hτ : (tauCoupledSet φ h τ).Nonempty := ⟨γ, hγ⟩
  unfold tauCoupledNode
  split_ifs
  exact norm_gridPt_sub_nearestGridNode_le hh α hγ

end CoupledNode

/-! ### 5. Continuous and Discrete PDE / Boundary Residuals -/

section Residuals

/-- Discrete boundary data `G_α = g(x_α) * ‖∇_h φ_α‖` from Section 2. -/
@[expose] noncomputable def discreteBoundaryData (Ω : Set (Fin 2 → ℤ))
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ)
    (g φ : EuclideanSpace ℝ (Fin 2) → ℝ) (α : Fin 2 → ℤ) : ℝ :=
  g (gridPt h α) * ‖discreteGrad Ω α₀ h (φ ∘ gridPt h) α‖

lemma discreteBoundaryData_apply (Ω : Set (Fin 2 → ℤ)) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    (h : ℝ) (g φ : EuclideanSpace ℝ (Fin 2) → ℝ) (α : Fin 2 → ℤ) :
    discreteBoundaryData Ω α₀ h g φ α =
      g (gridPt h α) * ‖discreteGrad Ω α₀ h (φ ∘ gridPt h) α‖ := rfl

/-- Continuous Neumann residual `F(x) = ⟪∇ u x, ∇ φ x⟫ - g x * ‖∇ φ x‖` from
`\eqref{eq:scalar_field}` (for homogeneous Neumann `g = 0`, `F(x) = ⟪∇ u x, ∇ φ x⟫`). -/
@[expose] noncomputable def continuousNeumannResidual (φ u g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪gradient u x, gradient φ x⟫_ℝ - g x * ‖gradient φ x‖

lemma continuousNeumannResidual_def (φ u g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    continuousNeumannResidual φ u g =
      fun x ↦ ⟪gradient u x, gradient φ x⟫_ℝ - g x * ‖gradient φ x‖ := rfl

lemma continuousNeumannResidual_apply (φ u g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    continuousNeumannResidual φ u g x =
      ⟪gradient u x, gradient φ x⟫_ℝ - g x * ‖gradient φ x‖ := rfl

lemma continuousNeumannResidual_zero_rhs (φ u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    continuousNeumannResidual φ u 0 x = ⟪gradient u x, gradient φ x⟫_ℝ := by
  simp [continuousNeumannResidual]

/-- Discrete Neumann residual `F_{h,β} = ⟪∇_h v_β, ∇_h φ_β⟫ - g(x_β) ‖∇_h φ_β‖`. -/
@[expose] noncomputable def discreteNeumannResidual (Ω : Set (Fin 2 → ℤ))
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ)
    (φ g : EuclideanSpace ℝ (Fin 2) → ℝ) (v : (Fin 2 → ℤ) → ℝ) (β : Fin 2 → ℤ) : ℝ :=
  ⟪discreteGrad Ω α₀ h v β, discreteGrad Ω α₀ h (φ ∘ gridPt h) β⟫_ℝ -
    discreteBoundaryData Ω α₀ h g φ β

lemma discreteNeumannResidual_apply (Ω : Set (Fin 2 → ℤ)) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    (h : ℝ) (φ g : EuclideanSpace ℝ (Fin 2) → ℝ) (v : (Fin 2 → ℤ) → ℝ) (β : Fin 2 → ℤ) :
    discreteNeumannResidual Ω α₀ h φ g v β =
      ⟪discreteGrad Ω α₀ h v β, discreteGrad Ω α₀ h (φ ∘ gridPt h) β⟫_ℝ -
        discreteBoundaryData Ω α₀ h g φ β := rfl

/-- Boundary equation residual of `\eqref{eq:sys}` at `α ∈ ∂Ω_h`:
`φ(x_α) * F_h(α₀ α) - φ(x_{α₀ α}) * F_h(α)`. -/
@[expose] noncomputable def boundaryEquationResidual (φ g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) (v : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) : ℝ :=
  φ (gridPt h α) * discreteNeumannResidual (omegaH φ h) α₀ h φ g v (α₀ α) -
    φ (gridPt h (α₀ α)) * discreteNeumannResidual (omegaH φ h) α₀ h φ g v α

lemma boundaryEquationResidual_apply (φ g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) (v : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    boundaryEquationResidual φ g α₀ h v α =
      φ (gridPt h α) * discreteNeumannResidual (omegaH φ h) α₀ h φ g v (α₀ α) -
        φ (gridPt h (α₀ α)) * discreteNeumannResidual (omegaH φ h) α₀ h φ g v α := rfl

/-- Interior equation residual of `\eqref{eq:sys}` at `α ∈ Ω_h^{in}`:
`-Δ_h v_α + v_α - f(x_α)`. -/
@[expose] noncomputable def interiorEquationResidual (h : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) : ℝ :=
  -discreteLaplacian h v α + v α - f (gridPt h α)

lemma interiorEquationResidual_apply (h : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    interiorEquationResidual h f v α =
      -discreteLaplacian h v α + v α - f (gridPt h α) := rfl

end Residuals

end Papers.arxiv_2609_28313
