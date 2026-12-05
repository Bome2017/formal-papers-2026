module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, Yingxi Miao, Haocheng Yang,
   "An Efficient Energy Stable Structure Preserving Method for The Landau-Lifshitz Equation",
   arXiv:2602.10689 (v1), https://arxiv.org/abs/2602.10689. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Discrete Spatial Grid Operators, Resolvents, and 1D/3D Neumann Laplacians

Formalization in Lean 4 (under standard Lean axioms) of the discrete spatial grid vector fields,
negative-semidefinite discrete Laplacians, implicit resolvent operators `(I - η L)⁻¹`, and
one- and three-dimensional discrete Neumann Laplacians used in Sections 2, 3, and 4 of Changjian
Xie, Yingxi Miao, and Haocheng Yang, *"An Efficient Energy Stable Structure Preserving Method for
The Landau-Lifshitz Equation"* (`arXiv:2602.10689v1`, https://arxiv.org/abs/2602.10689).

## Main declarations

All declarations live in `Papers.«arxiv-2602.10689»`:

- **Grid fields and $L^2$ inner product**: `GridField`, `applyGridMatrix`, `applyGridMatrix_def`,
  `applyGridMatrix_apply`, `applyGridMatrix_one`, `applyGridMatrix_mul`, `gridDot`,
  `gridDot_eq_sum_comp`, `gridDot_applyGridMatrix_left`, `gridNormSq`, `gridNormSq_nonneg`,
  `gridNormSq_eq_zero_iff`.
- **Negative-semidefinite matrices and resolvents**: `IsNegSemidefMatrix`,
  `isUnit_one_sub_smul_of_isNegSemidef`, `isUnit_det_one_sub_smul_of_isNegSemidef`,
  `discreteResolvent`, `applyResolvent`, `applyGridMatrix_one_sub_smul_applyResolvent`,
  `applyResolvent_applyGridMatrix_one_sub_smul`, `applyResolvent_eq_iff`,
  `dotProduct_discreteResolvent_mulVec_le`, `gridNormSq_applyResolvent_le`.
- **Concrete 1D and 3D Neumann Laplacians**: `neumannLaplacianOp1D`,
  `isSymm_neumannLaplacianOp1D`, `dotProduct_neumannLaplacianOp1D_mulVec`,
  `isNegSemidefMatrix_neumannLaplacianOp1D`, `neumannLaplacianOp3D`,
  `neumannLaplacianOp3D_mulVec`, `isSymm_neumannLaplacianOp3D`,
  `dotProduct_neumannLaplacianOp3D_mulVec`, `isNegSemidefMatrix_neumannLaplacianOp3D`.

## Source correspondence

- `draft1_simulation_v1.tex` (`arXiv:2602.10689v1`):
  - Section 2 (`\label{boundary-large}`): homogeneous Neumann boundary condition on `[0, 1]` and
    `[0, 1]³`.
  - Section 3 (lines 335–481, 537–677): componentwise discrete Laplacian `Δ_h` and implicit
    diffusion/damping resolvents `(I - η Δ_h)⁻¹`.
  - Section 4 (lines 684–882): 1D and 3D spatial grid discretizations.
-/

@[expose] public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2602_10689

/-! ### 1. Discrete Vector Grid Fields and Matrix Actions -/

section GridFields

/-- A discrete three-component vector field on a spatial grid `V`. -/
abbrev GridField (V : Type*) := V → (Fin 3 → ℝ)

variable {V : Type*} [Fintype V]

/-- Componentwise application of a scalar grid matrix `L : Matrix V V ℝ` to a three-component
vector grid field `u : GridField V`. -/
def applyGridMatrix (L : Matrix V V ℝ) (u : GridField V) : GridField V :=
  fun x k ↦ (L *ᵥ fun y ↦ u y k) x

/-- Definitional unfolding of `applyGridMatrix`. -/
theorem applyGridMatrix_def (L : Matrix V V ℝ) (u : GridField V) :
    applyGridMatrix L u = fun x k ↦ (L *ᵥ fun y ↦ u y k) x := rfl

/-- Componentwise entry formula for `applyGridMatrix`. -/
@[simp, grind =]
theorem applyGridMatrix_apply (L : Matrix V V ℝ) (u : GridField V) (x : V) (k : Fin 3) :
    applyGridMatrix L u x k = (L *ᵥ fun y ↦ u y k) x := rfl

/-- Component slice identity for `applyGridMatrix`. -/
theorem applyGridMatrix_comp (L : Matrix V V ℝ) (u : GridField V) (k : Fin 3) :
    (fun x ↦ applyGridMatrix L u x k) = L *ᵥ fun y ↦ u y k := rfl

@[simp, grind =] theorem applyGridMatrix_zero_right (L : Matrix V V ℝ) :
    applyGridMatrix L (0 : GridField V) = 0 := by
  ext x k; change (L *ᵥ (0 : V → ℝ)) x = 0; rw [Matrix.mulVec_zero, Pi.zero_apply]

@[simp, grind =] theorem applyGridMatrix_zero_left (u : GridField V) :
    applyGridMatrix (0 : Matrix V V ℝ) u = 0 := by ext x k; simp [applyGridMatrix_apply]

@[simp, grind =] theorem applyGridMatrix_one [DecidableEq V] (u : GridField V) :
    applyGridMatrix (1 : Matrix V V ℝ) u = u := by ext x k; simp [applyGridMatrix_apply]

@[simp] theorem applyGridMatrix_add_right (L : Matrix V V ℝ) (u v : GridField V) :
    applyGridMatrix L (u + v) = applyGridMatrix L u + applyGridMatrix L v := by
  ext x k; simp only [applyGridMatrix_apply, Pi.add_apply]
  change (L *ᵥ ((fun y ↦ u y k) + fun y ↦ v y k)) x = _; rw [Matrix.mulVec_add, Pi.add_apply]

@[simp] theorem applyGridMatrix_sub_right (L : Matrix V V ℝ) (u v : GridField V) :
    applyGridMatrix L (u - v) = applyGridMatrix L u - applyGridMatrix L v := by
  ext x k; simp only [applyGridMatrix_apply, Pi.sub_apply]
  change (L *ᵥ ((fun y ↦ u y k) - fun y ↦ v y k)) x = _; rw [Matrix.mulVec_sub, Pi.sub_apply]

@[simp] theorem applyGridMatrix_neg_right (L : Matrix V V ℝ) (u : GridField V) :
    applyGridMatrix L (-u) = -applyGridMatrix L u := by
  ext x k; simp only [applyGridMatrix_apply, Pi.neg_apply]
  change (L *ᵥ -(fun y ↦ u y k)) x = _; rw [Matrix.mulVec_neg, Pi.neg_apply]

@[simp] theorem applyGridMatrix_smul_right (L : Matrix V V ℝ) (c : ℝ) (u : GridField V) :
    applyGridMatrix L (c • u) = c • applyGridMatrix L u := by
  ext x k; simp only [applyGridMatrix_apply, Pi.smul_apply]
  change (L *ᵥ (c • fun y ↦ u y k)) x = _; rw [Matrix.mulVec_smul, Pi.smul_apply]

@[simp] theorem applyGridMatrix_add_left (A B : Matrix V V ℝ) (u : GridField V) :
    applyGridMatrix (A + B) u = applyGridMatrix A u + applyGridMatrix B u := by
  ext x k; simp [applyGridMatrix_apply, Matrix.add_mulVec]

@[simp] theorem applyGridMatrix_sub_left (A B : Matrix V V ℝ) (u : GridField V) :
    applyGridMatrix (A - B) u = applyGridMatrix A u - applyGridMatrix B u := by
  ext x k; simp [applyGridMatrix_apply, Matrix.sub_mulVec]

@[simp] theorem applyGridMatrix_neg_left (A : Matrix V V ℝ) (u : GridField V) :
    applyGridMatrix (-A) u = -applyGridMatrix A u := by
  ext x k; simp [applyGridMatrix_apply, Matrix.neg_mulVec]

@[simp] theorem applyGridMatrix_smul_left (c : ℝ) (A : Matrix V V ℝ) (u : GridField V) :
    applyGridMatrix (c • A) u = c • applyGridMatrix A u := by
  ext x k; simp [applyGridMatrix_apply, Matrix.smul_mulVec]

/-- Multiplicative compatibility of `applyGridMatrix` with matrix multiplication. -/
theorem applyGridMatrix_mul (A B : Matrix V V ℝ) (u : GridField V) :
    applyGridMatrix (A * B) u = applyGridMatrix A (applyGridMatrix B u) := by
  ext x k
  rw [applyGridMatrix_apply, applyGridMatrix_apply, applyGridMatrix_comp, Matrix.mulVec_mulVec]

/-- Discrete $L^2$ inner product on three-component vector grid fields over `V`. -/
def gridDot (u v : GridField V) : ℝ := ∑ x : V, u x ⬝ᵥ v x

/-- Definitional unfolding of `gridDot`. -/
theorem gridDot_def (u v : GridField V) : gridDot u v = ∑ x : V, u x ⬝ᵥ v x := rfl

/-- Component-first decomposition of `gridDot` across the three vector components. -/
theorem gridDot_eq_sum_comp (u v : GridField V) :
    gridDot u v = ∑ k : Fin 3, (fun x ↦ u x k) ⬝ᵥ (fun x ↦ v x k) := by
  simp only [gridDot_def, dotProduct]; exact Finset.sum_comm

theorem gridDot_comm (u v : GridField V) : gridDot u v = gridDot v u :=
  Finset.sum_congr rfl fun x _ ↦ dotProduct_comm (u x) (v x)

@[simp] theorem gridDot_zero_left (v : GridField V) : gridDot (0 : GridField V) v = 0 := by
  simp [gridDot_def]

@[simp] theorem gridDot_zero_right (u : GridField V) : gridDot u (0 : GridField V) = 0 := by
  simp [gridDot_def]

theorem gridDot_add_left (u₁ u₂ v : GridField V) :
    gridDot (u₁ + u₂) v = gridDot u₁ v + gridDot u₂ v := by
  simp [gridDot_def, add_dotProduct, Finset.sum_add_distrib]

theorem gridDot_add_right (u v₁ v₂ : GridField V) :
    gridDot u (v₁ + v₂) = gridDot u v₁ + gridDot u v₂ := by
  simp [gridDot_def, dotProduct_add, Finset.sum_add_distrib]

theorem gridDot_sub_left (u₁ u₂ v : GridField V) :
    gridDot (u₁ - u₂) v = gridDot u₁ v - gridDot u₂ v := by
  simp [gridDot_def, sub_dotProduct, Finset.sum_sub_distrib]

theorem gridDot_sub_right (u v₁ v₂ : GridField V) :
    gridDot u (v₁ - v₂) = gridDot u v₁ - gridDot u v₂ := by
  simp [gridDot_def, dotProduct_sub, Finset.sum_sub_distrib]

theorem gridDot_neg_left (u v : GridField V) : gridDot (-u) v = -gridDot u v := by
  simp [gridDot_def, neg_dotProduct]

theorem gridDot_neg_right (u v : GridField V) : gridDot u (-v) = -gridDot u v := by
  simp [gridDot_def, dotProduct_neg]

theorem gridDot_smul_left (c : ℝ) (u v : GridField V) :
    gridDot (c • u) v = c * gridDot u v := by
  simp [gridDot_def, smul_dotProduct, Finset.mul_sum]

theorem gridDot_smul_right (c : ℝ) (u v : GridField V) :
    gridDot u (c • v) = c * gridDot u v := by
  simp [gridDot_def, dotProduct_smul, Finset.mul_sum]

/-- Adjoint identity for `applyGridMatrix` with respect to `gridDot`. -/
theorem gridDot_applyGridMatrix_left (A : Matrix V V ℝ) (u v : GridField V) :
    gridDot (applyGridMatrix A u) v = gridDot u (applyGridMatrix Aᵀ v) := by
  simp only [gridDot_eq_sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (A *ᵥ fun x ↦ u x k) ⬝ᵥ (fun x ↦ v x k) = (fun x ↦ u x k) ⬝ᵥ (Aᵀ *ᵥ fun x ↦ v x k)
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

/-- Discrete $L^2$ norm squared on three-component vector grid fields over `V`. -/
def gridNormSq (u : GridField V) : ℝ := gridDot u u

/-- Definitional unfolding of `gridNormSq`. -/
theorem gridNormSq_def (u : GridField V) : gridNormSq u = gridDot u u := rfl

/-- Explicit sum-of-squares expansion of `gridNormSq`. -/
theorem gridNormSq_eq_sum_sq (u : GridField V) :
    gridNormSq u = ∑ x : V, ∑ k : Fin 3, (u x k) ^ 2 := by
  simp [gridNormSq_def, gridDot_def, dotProduct, sq]

theorem gridNormSq_nonneg (u : GridField V) : 0 ≤ gridNormSq u := by
  rw [gridNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem gridNormSq_zero : gridNormSq (0 : GridField V) = 0 := by simp [gridNormSq_def]

/-- Definite non-degeneracy of the discrete $L^2$ norm squared: `gridNormSq u = 0 ↔ u = 0`. -/
theorem gridNormSq_eq_zero_iff (u : GridField V) : gridNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h; rw [gridNormSq_eq_sum_sq] at h
    have hx : ∀ x ∈ Finset.univ, ∑ k : Fin 3, u x k ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h
    ext x k
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (hx x (Finset.mem_univ x)) k (Finset.mem_univ k))
  · rintro rfl; exact gridNormSq_zero

theorem gridNormSq_pos_of_ne_zero {u : GridField V} (hu : u ≠ 0) : 0 < gridNormSq u :=
  lt_of_le_of_ne (gridNormSq_nonneg u) (fun h ↦ hu ((gridNormSq_eq_zero_iff u).mp h.symm))

@[simp] theorem gridNormSq_neg (u : GridField V) : gridNormSq (-u) = gridNormSq u := by
  simp [gridNormSq_def, gridDot_neg_left, gridDot_neg_right]

theorem gridNormSq_smul (c : ℝ) (u : GridField V) :
    gridNormSq (c • u) = c ^ 2 * gridNormSq u := by
  simp only [gridNormSq_def, gridDot_smul_left, gridDot_smul_right]; ring

theorem gridNormSq_add (u v : GridField V) :
    gridNormSq (u + v) = gridNormSq u + 2 * gridDot u v + gridNormSq v := by
  simp only [gridNormSq_def, gridDot_add_left, gridDot_add_right, gridDot_comm v u]; ring

theorem gridNormSq_sub (u v : GridField V) :
    gridNormSq (u - v) = gridNormSq u - 2 * gridDot u v + gridNormSq v := by
  simp only [gridNormSq_def, gridDot_sub_left, gridDot_sub_right, gridDot_comm v u]; ring

end GridFields

/-! ### 2. Negative-Semidefinite Matrices and Discrete Resolvents -/

section Resolvents

variable {V : Type*} [Fintype V]

/-- A real square matrix `L` on `V` is negative semidefinite if `v ⬝ᵥ (L *ᵥ v) ≤ 0` for all
vectors `v : V → ℝ`. -/
def IsNegSemidefMatrix (L : Matrix V V ℝ) : Prop := ∀ v : V → ℝ, v ⬝ᵥ (L *ᵥ v) ≤ 0

theorem isNegSemidefMatrix_def (L : Matrix V V ℝ) :
    IsNegSemidefMatrix L ↔ ∀ v : V → ℝ, v ⬝ᵥ (L *ᵥ v) ≤ 0 := Iff.rfl

theorem isNegSemidefMatrix_iff (L : Matrix V V ℝ) :
    IsNegSemidefMatrix L ↔ ∀ v : V → ℝ, v ⬝ᵥ (L *ᵥ v) ≤ 0 := Iff.rfl

theorem isNegSemidefMatrix_zero : IsNegSemidefMatrix (0 : Matrix V V ℝ) := fun v ↦ by simp

theorem IsNegSemidefMatrix.add {A B : Matrix V V ℝ} (hA : IsNegSemidefMatrix A)
    (hB : IsNegSemidefMatrix B) : IsNegSemidefMatrix (A + B) := fun v ↦ by
  rw [Matrix.add_mulVec, dotProduct_add]; exact add_nonpos (hA v) (hB v)

theorem IsNegSemidefMatrix.smul_nonneg {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {c : ℝ} (hc : 0 ≤ c) : IsNegSemidefMatrix (c • L) := fun v ↦ by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hL v)

/-- Pairing `u` with `applyGridMatrix L u` is nonpositive whenever `L` is negative semidefinite. -/
theorem gridDot_applyGridMatrix_self_le_zero {L : Matrix V V ℝ}
    (hL : IsNegSemidefMatrix L) (u : GridField V) : gridDot u (applyGridMatrix L u) ≤ 0 := by
  rw [gridDot_eq_sum_comp]; exact Finset.sum_nonpos fun k _ ↦ hL fun x ↦ u x k

section InvertibleResolvent

variable [DecidableEq V]

/-- For every negative-semidefinite matrix `L` and every `η ≥ 0`, `1 - η • L` is invertible. -/
theorem isUnit_one_sub_smul_of_isNegSemidef {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {η : ℝ} (hη : 0 ≤ η) : IsUnit (1 - η • L) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u w huw
  have hv : (1 - η • L) *ᵥ (u - w) = 0 := by rw [Matrix.mulVec_sub, huw, sub_self]
  have hdot : (u - w) ⬝ᵥ ((1 - η • L) *ᵥ (u - w)) = 0 := by rw [hv, dotProduct_zero]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hdot
  have hle : (u - w) ⬝ᵥ (L *ᵥ (u - w)) ≤ 0 := hL (u - w)
  have hnonneg : 0 ≤ (u - w) ⬝ᵥ (u - w) := by
    simp only [dotProduct, ← sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod : η * ((u - w) ⬝ᵥ (L *ᵥ (u - w))) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη hle
  have hzero : (u - w) ⬝ᵥ (u - w) = 0 := by linarith
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hzero)

/-- For every negative-semidefinite matrix `L` and every `η ≥ 0`, `(1 - η • L).det` is a unit. -/
theorem isUnit_det_one_sub_smul_of_isNegSemidef {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {η : ℝ} (hη : 0 ≤ η) : IsUnit (1 - η • L).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_isNegSemidef hL hη)

/-- The discrete matrix resolvent `(1 - η • L)⁻¹` of a grid operator `L` with step `η`. -/
noncomputable def discreteResolvent (L : Matrix V V ℝ) (η : ℝ) : Matrix V V ℝ := (1 - η • L)⁻¹

theorem discreteResolvent_def (L : Matrix V V ℝ) (η : ℝ) :
    discreteResolvent L η = (1 - η • L)⁻¹ := rfl

@[simp, grind =] theorem discreteResolvent_zero_right (L : Matrix V V ℝ) :
    discreteResolvent L 0 = 1 := by simp [discreteResolvent]

@[simp, grind =] theorem discreteResolvent_zero_left (η : ℝ) :
    discreteResolvent (0 : Matrix V V ℝ) η = 1 := by simp [discreteResolvent]

/-- Left inverse identity `(1 - η • L) * discreteResolvent L η = 1`. -/
theorem one_sub_smul_mul_discreteResolvent {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {η : ℝ} (hη : 0 ≤ η) : (1 - η • L) * discreteResolvent L η = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_one_sub_smul_of_isNegSemidef hL hη)

/-- Right inverse identity `discreteResolvent L η * (1 - η • L) = 1`. -/
theorem discreteResolvent_mul_one_sub_smul {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {η : ℝ} (hη : 0 ≤ η) : discreteResolvent L η * (1 - η • L) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_one_sub_smul_of_isNegSemidef hL hη)

/-- Symmetry of `discreteResolvent L η` whenever `L` is symmetric. -/
theorem isSymm_discreteResolvent {L : Matrix V V ℝ} (hSym : L.IsSymm) (η : ℝ) :
    (discreteResolvent L η).IsSymm := by
  rw [discreteResolvent_def, Matrix.IsSymm, Matrix.transpose_nonsing_inv]
  congr 1; rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hSym.eq]

/-- Scalar characterization: `discreteResolvent L η *ᵥ f = v ↔ v - η • (L *ᵥ v) = f`. -/
theorem discreteResolvent_mulVec_eq_iff {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {η : ℝ} (hη : 0 ≤ η) (f v : V → ℝ) :
    discreteResolvent L η *ᵥ f = v ↔ v - η • (L *ᵥ v) = f := by
  have hrewrite : (1 - η • L) *ᵥ v = v - η • (L *ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  constructor
  · intro h
    rw [← hrewrite, ← h, Matrix.mulVec_mulVec, one_sub_smul_mul_discreteResolvent hL hη,
      Matrix.one_mulVec]
  · intro h
    rw [← hrewrite] at h
    rw [← h, Matrix.mulVec_mulVec, discreteResolvent_mul_one_sub_smul hL hη, Matrix.one_mulVec]

/-- Discrete scalar Euclidean $L^2$-contractivity of `discreteResolvent`. -/
theorem dotProduct_discreteResolvent_mulVec_le {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {η : ℝ} (hη : 0 ≤ η) (v : V → ℝ) :
    (discreteResolvent L η *ᵥ v) ⬝ᵥ (discreteResolvent L η *ᵥ v) ≤ v ⬝ᵥ v := by
  let w : V → ℝ := discreteResolvent L η *ᵥ v
  have hrel : w - η • (L *ᵥ w) = v := (discreteResolvent_mulVec_eq_iff hL hη v w).mp rfl
  have hexp :
      v ⬝ᵥ v = w ⬝ᵥ w - 2 * η * (w ⬝ᵥ (L *ᵥ w)) + η ^ 2 * ((L *ᵥ w) ⬝ᵥ (L *ᵥ w)) := by
    rw [← hrel]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (L *ᵥ w) w]
    ring
  have hLw : w ⬝ᵥ (L *ᵥ w) ≤ 0 := hL w
  have hterm1 : 0 ≤ -2 * η * (w ⬝ᵥ (L *ᵥ w)) := by nlinarith
  have hnormLw : 0 ≤ (L *ᵥ w) ⬝ᵥ (L *ᵥ w) := by
    simp only [dotProduct, ← sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hterm2 : 0 ≤ η ^ 2 * ((L *ᵥ w) ⬝ᵥ (L *ᵥ w)) := mul_nonneg (sq_nonneg η) hnormLw
  change w ⬝ᵥ w ≤ v ⬝ᵥ v; linarith

/-- Componentwise application of the discrete resolvent `(1 - η • L)⁻¹` to a `GridField V`. -/
noncomputable def applyResolvent (L : Matrix V V ℝ) (η : ℝ) (u : GridField V) : GridField V :=
  applyGridMatrix (discreteResolvent L η) u

theorem applyResolvent_def (L : Matrix V V ℝ) (η : ℝ) (u : GridField V) :
    applyResolvent L η u = applyGridMatrix (discreteResolvent L η) u := rfl

@[simp, grind =] theorem applyResolvent_apply (L : Matrix V V ℝ) (η : ℝ) (u : GridField V)
    (x : V) (k : Fin 3) :
    applyResolvent L η u x k = (discreteResolvent L η *ᵥ fun y ↦ u y k) x := rfl

theorem applyResolvent_comp (L : Matrix V V ℝ) (η : ℝ) (u : GridField V) (k : Fin 3) :
    (fun x ↦ applyResolvent L η u x k) = discreteResolvent L η *ᵥ fun y ↦ u y k := rfl

@[simp, grind =] theorem applyResolvent_zero_eta (L : Matrix V V ℝ) (u : GridField V) :
    applyResolvent L 0 u = u := by simp [applyResolvent_def]

@[simp, grind =] theorem applyResolvent_zero_matrix (η : ℝ) (u : GridField V) :
    applyResolvent (0 : Matrix V V ℝ) η u = u := by simp [applyResolvent_def]

@[simp, grind =] theorem applyResolvent_zero_field (L : Matrix V V ℝ) (η : ℝ) :
    applyResolvent L η (0 : GridField V) = 0 := by simp [applyResolvent_def]

@[simp] theorem applyResolvent_add (L : Matrix V V ℝ) (η : ℝ) (u v : GridField V) :
    applyResolvent L η (u + v) = applyResolvent L η u + applyResolvent L η v := by
  simp [applyResolvent_def]

@[simp] theorem applyResolvent_sub (L : Matrix V V ℝ) (η : ℝ) (u v : GridField V) :
    applyResolvent L η (u - v) = applyResolvent L η u - applyResolvent L η v := by
  simp [applyResolvent_def]

@[simp] theorem applyResolvent_neg (L : Matrix V V ℝ) (η : ℝ) (u : GridField V) :
    applyResolvent L η (-u) = -applyResolvent L η u := by simp [applyResolvent_def]

@[simp] theorem applyResolvent_smul (L : Matrix V V ℝ) (η c : ℝ) (u : GridField V) :
    applyResolvent L η (c • u) = c • applyResolvent L η u := by simp [applyResolvent_def]

/-- Left inverse identity on grid fields: `(1 - η • L) (applyResolvent L η u) = u`. -/
theorem applyGridMatrix_one_sub_smul_applyResolvent {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {η : ℝ} (hη : 0 ≤ η) (u : GridField V) :
    applyGridMatrix (1 - η • L) (applyResolvent L η u) = u := by
  rw [applyResolvent_def, ← applyGridMatrix_mul, one_sub_smul_mul_discreteResolvent hL hη,
    applyGridMatrix_one]

/-- Right inverse identity on grid fields: `applyResolvent L η ((1 - η • L) u) = u`. -/
theorem applyResolvent_applyGridMatrix_one_sub_smul {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {η : ℝ} (hη : 0 ≤ η) (u : GridField V) :
    applyResolvent L η (applyGridMatrix (1 - η • L) u) = u := by
  rw [applyResolvent_def, ← applyGridMatrix_mul, discreteResolvent_mul_one_sub_smul hL hη,
    applyGridMatrix_one]

/-- Equivalence characterizing the resolvent equation on grid fields:
`applyResolvent L η f = u ↔ u - η • applyGridMatrix L u = f`. -/
theorem applyResolvent_eq_iff {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {η : ℝ} (hη : 0 ≤ η) (f u : GridField V) :
    applyResolvent L η f = u ↔ u - η • applyGridMatrix L u = f := by
  have hrewrite : applyGridMatrix (1 - η • L) u = u - η • applyGridMatrix L u := by
    rw [applyGridMatrix_sub_left, applyGridMatrix_one, applyGridMatrix_smul_left]
  constructor
  · intro h; rw [← hrewrite, ← h, applyGridMatrix_one_sub_smul_applyResolvent hL hη f]
  · intro h; rw [← hrewrite] at h; rw [← h, applyResolvent_applyGridMatrix_one_sub_smul hL hη u]

/-- Backward-Euler implicit step identity:
`applyResolvent L η f - η • applyGridMatrix L (applyResolvent L η f) = f`. -/
theorem applyResolvent_sub_smul_applyGridMatrix {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {η : ℝ} (hη : 0 ≤ η) (f : GridField V) :
    applyResolvent L η f - η • applyGridMatrix L (applyResolvent L η f) = f :=
  (applyResolvent_eq_iff hL hη f _).mp rfl

/-- Discrete $L^2$-contractivity of `applyResolvent`:
`gridNormSq (applyResolvent L η f) ≤ gridNormSq f` for negative-semidefinite `L` and `η ≥ 0`. -/
theorem gridNormSq_applyResolvent_le {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {η : ℝ} (hη : 0 ≤ η) (f : GridField V) :
    gridNormSq (applyResolvent L η f) ≤ gridNormSq f := by
  rw [gridNormSq_def, gridNormSq_def, gridDot_eq_sum_comp, gridDot_eq_sum_comp]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simpa only [applyResolvent_comp] using dotProduct_discreteResolvent_mulVec_le hL hη fun x ↦ f x k

end InvertibleResolvent

end Resolvents

/-! ### 3. Concrete 1D and 3D Discrete Neumann Laplacians -/

section KroneckerHelpers

private lemma isSymm_kronecker {α β : Type*} (A : Matrix α α ℝ) (B : Matrix β β ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm) : (A ⊗ₖ B).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.kroneckerMap_transpose, hA.eq, hB.eq]

private lemma kronecker_one_mulVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℝ) (v : α × β → ℝ) (i : α) (j : β) :
    ((A ⊗ₖ (1 : Matrix β β ℝ)) *ᵥ v) (i, j) = (A *ᵥ fun a ↦ v (a, j)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply]
  calc ∑ a : α, ∑ b : β, A i a * (if j = b then (1 : ℝ) else 0) * v (a, b)
      = ∑ a : α, ∑ b : β, if b = j then A i a * v (a, b) else 0 :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            by_cases h : j = b <;> [subst h; have hb : b ≠ j := Ne.symm h] <;> simp_all
    _ = ∑ a : α, A i a * v (a, j) := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma one_kronecker_mulVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (B : Matrix β β ℝ) (v : α × β → ℝ) (i : α) (j : β) :
    (((1 : Matrix α α ℝ) ⊗ₖ B) *ᵥ v) (i, j) = (B *ᵥ fun b ↦ v (i, b)) j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply]
  calc ∑ a : α, ∑ b : β, (if i = a then (1 : ℝ) else 0) * B j b * v (a, b)
      = ∑ a : α, if a = i then ∑ b : β, B j b * v (a, b) else 0 :=
          Finset.sum_congr rfl fun a _ ↦ by
            by_cases h : i = a <;> [subst h; have ha : a ≠ i := Ne.symm h] <;> simp_all
    _ = ∑ b : β, B j b * v (i, b) := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma dotProduct_kronecker_one_mulVec {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (A : Matrix α α ℝ) (v : α × β → ℝ) :
    v ⬝ᵥ ((A ⊗ₖ (1 : Matrix β β ℝ)) *ᵥ v) =
      ∑ j : β, (fun a ↦ v (a, j)) ⬝ᵥ (A *ᵥ fun a ↦ v (a, j)) := by
  simp only [dotProduct, Fintype.sum_prod_type]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [kronecker_one_mulVec]

private lemma dotProduct_one_kronecker_mulVec {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (B : Matrix β β ℝ) (v : α × β → ℝ) :
    v ⬝ᵥ (((1 : Matrix α α ℝ) ⊗ₖ B) *ᵥ v) =
      ∑ i : α, (fun b ↦ v (i, b)) ⬝ᵥ (B *ᵥ fun b ↦ v (i, b)) := by
  simp only [dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [one_kronecker_mulVec]

end KroneckerHelpers

section NeumannOperators

/-- One-dimensional discrete Neumann Laplacian `Δ_h` on an `N`-node uniform grid with mesh size
`h`, defined as `-(1 / h ^ 2) • Matrix.neumannLaplacian1D N` (symmetric and negative
semidefinite). -/
noncomputable def neumannLaplacianOp1D (N : ℕ) (h : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (-(1 / h ^ 2)) • Matrix.neumannLaplacian1D N

theorem neumannLaplacianOp1D_def (N : ℕ) (h : ℝ) :
    neumannLaplacianOp1D N h = (-(1 / h ^ 2)) • Matrix.neumannLaplacian1D N := rfl

theorem neumannLaplacianOp1D_apply (N : ℕ) (h : ℝ) (i j : Fin N) :
    neumannLaplacianOp1D N h i j = -(1 / h ^ 2) * Matrix.neumannLaplacian1D N i j := rfl

@[simp, grind =] theorem neumannLaplacianOp1D_one (h : ℝ) : neumannLaplacianOp1D 1 h = 0 := by
  rw [neumannLaplacianOp1D_def, Matrix.neumannLaplacian1D_one, smul_zero]

@[simp, grind =] theorem neumannLaplacianOp1D_zero_step (N : ℕ) :
    neumannLaplacianOp1D N 0 = 0 := by simp [neumannLaplacianOp1D_def]

/-- Symmetry of the 1D discrete Neumann Laplacian `neumannLaplacianOp1D N h`. -/
theorem isSymm_neumannLaplacianOp1D (N : ℕ) (h : ℝ) : (neumannLaplacianOp1D N h).IsSymm := by
  rw [neumannLaplacianOp1D_def, Matrix.IsSymm, Matrix.transpose_smul,
    (Matrix.isSymm_neumannLaplacian1D N).eq]

/-- Discrete Dirichlet energy identity for `neumannLaplacianOp1D`:
`v ⬝ᵥ (Δ_h *ᵥ v) = -(1 / h ^ 2) * ∑ i : Fin (N - 1), (v_{i+1} - v_i)^2`. -/
theorem dotProduct_neumannLaplacianOp1D_mulVec (N : ℕ) (h : ℝ) (v : Fin N → ℝ) :
    v ⬝ᵥ (neumannLaplacianOp1D N h *ᵥ v) =
      -(1 / h ^ 2) * ∑ i : Fin (N - 1), (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) ^ 2 := by
  rw [neumannLaplacianOp1D_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_neumannLaplacian1D_mulVec]

/-- Negative semidefiniteness of the 1D discrete Neumann Laplacian `neumannLaplacianOp1D N h`. -/
theorem isNegSemidefMatrix_neumannLaplacianOp1D (N : ℕ) (h : ℝ) :
    IsNegSemidefMatrix (neumannLaplacianOp1D N h) := by
  intro v; rw [dotProduct_neumannLaplacianOp1D_mulVec]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every constant 1D grid vector lies in the kernel of `neumannLaplacianOp1D N h`. -/
theorem neumannLaplacianOp1D_mulVec_const (N : ℕ) (h c : ℝ) :
    neumannLaplacianOp1D N h *ᵥ Function.const (Fin N) c = 0 := by
  rw [neumannLaplacianOp1D_def, Matrix.smul_mulVec,
    Matrix.neumannLaplacian1D_mulVec_const_eq_zero, smul_zero]

/-- Invertibility of `1 - η • neumannLaplacianOp1D N h` for every `η ≥ 0`. -/
theorem isUnit_one_sub_smul_neumannLaplacianOp1D (N : ℕ) (h : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    IsUnit (1 - η • neumannLaplacianOp1D N h) :=
  isUnit_one_sub_smul_of_isNegSemidef (isNegSemidefMatrix_neumannLaplacianOp1D N h) hη

/-- Discrete $L^2$-contractivity of the 1D Neumann resolvent for every `η ≥ 0`. -/
theorem gridNormSq_applyResolvent_neumannLaplacianOp1D_le (N : ℕ) (h : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (f : GridField (Fin N)) :
    gridNormSq (applyResolvent (neumannLaplacianOp1D N h) η f) ≤ gridNormSq f :=
  gridNormSq_applyResolvent_le (isNegSemidefMatrix_neumannLaplacianOp1D N h) hη f

/-- Three-dimensional discrete Neumann Laplacian `Δ_h` on a rectangular tensor-product grid
`Fin Nx × Fin Ny × Fin Nz` with mesh sizes `hx`, `hy`, `hz`, constructed as the Kronecker sum
`L_x ⊗ I_y ⊗ I_z + I_x ⊗ L_y ⊗ I_z + I_x ⊗ I_y ⊗ L_z`. -/
noncomputable def neumannLaplacianOp3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    Matrix (Fin Nx × Fin Ny × Fin Nz) (Fin Nx × Fin Ny × Fin Nz) ℝ :=
  neumannLaplacianOp1D Nx hx ⊗ₖ (1 : Matrix (Fin Ny × Fin Nz) (Fin Ny × Fin Nz) ℝ) +
    (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
      (neumannLaplacianOp1D Ny hy ⊗ₖ (1 : Matrix (Fin Nz) (Fin Nz) ℝ)) +
    (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
      ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) ⊗ₖ neumannLaplacianOp1D Nz hz)

theorem neumannLaplacianOp3D_def (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    neumannLaplacianOp3D Nx Ny Nz hx hy hz =
      neumannLaplacianOp1D Nx hx ⊗ₖ (1 : Matrix (Fin Ny × Fin Nz) (Fin Ny × Fin Nz) ℝ) +
        (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
          (neumannLaplacianOp1D Ny hy ⊗ₖ (1 : Matrix (Fin Nz) (Fin Nz) ℝ)) +
        (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
          ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) ⊗ₖ neumannLaplacianOp1D Nz hz) := rfl

theorem neumannLaplacianOp3D_apply (Nx Ny Nz : ℕ) (hx hy hz : ℝ)
    (p q : Fin Nx × Fin Ny × Fin Nz) :
    neumannLaplacianOp3D Nx Ny Nz hx hy hz p q =
      (if p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 then neumannLaplacianOp1D Nx hx p.1 q.1 else 0) +
      (if p.1 = q.1 ∧ p.2.2 = q.2.2 then neumannLaplacianOp1D Ny hy p.2.1 q.2.1 else 0) +
      (if p.1 = q.1 ∧ p.2.1 = q.2.1 then neumannLaplacianOp1D Nz hz p.2.2 q.2.2 else 0) := by
  simp only [neumannLaplacianOp3D_def, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

/-- Action of `neumannLaplacianOp3D` as the sum of 1D discrete Neumann Laplacians along the three
coordinate fibers. -/
theorem neumannLaplacianOp3D_mulVec (Nx Ny Nz : ℕ) (hx hy hz : ℝ)
    (v : Fin Nx × Fin Ny × Fin Nz → ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) :
    (neumannLaplacianOp3D Nx Ny Nz hx hy hz *ᵥ v) (i, j, k) =
      (neumannLaplacianOp1D Nx hx *ᵥ fun a ↦ v (a, j, k)) i +
      (neumannLaplacianOp1D Ny hy *ᵥ fun b ↦ v (i, b, k)) j +
      (neumannLaplacianOp1D Nz hz *ᵥ fun c ↦ v (i, j, c)) k := by
  rw [neumannLaplacianOp3D_def, Matrix.add_mulVec, Matrix.add_mulVec]
  simp only [Pi.add_apply]
  rw [kronecker_one_mulVec (neumannLaplacianOp1D Nx hx) v i (j, k),
    one_kronecker_mulVec _ v i (j, k),
    kronecker_one_mulVec (neumannLaplacianOp1D Ny hy) (fun p ↦ v (i, p)) j k,
    one_kronecker_mulVec _ v i (j, k),
    one_kronecker_mulVec (neumannLaplacianOp1D Nz hz) (fun p ↦ v (i, p)) j k]

/-- Symmetry of the 3D discrete Neumann Laplacian `neumannLaplacianOp3D`. -/
theorem isSymm_neumannLaplacianOp3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    (neumannLaplacianOp3D Nx Ny Nz hx hy hz).IsSymm := by
  have hxSym :
      (neumannLaplacianOp1D Nx hx ⊗ₖ (1 : Matrix (Fin Ny × Fin Nz) (Fin Ny × Fin Nz) ℝ)).IsSymm :=
    isSymm_kronecker _ _ (isSymm_neumannLaplacianOp1D Nx hx) Matrix.isSymm_one
  have hySym :
      ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
        (neumannLaplacianOp1D Ny hy ⊗ₖ (1 : Matrix (Fin Nz) (Fin Nz) ℝ))).IsSymm :=
    isSymm_kronecker _ _ Matrix.isSymm_one
      (isSymm_kronecker _ _ (isSymm_neumannLaplacianOp1D Ny hy) Matrix.isSymm_one)
  have hzSym :
      ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
        ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) ⊗ₖ neumannLaplacianOp1D Nz hz)).IsSymm :=
    isSymm_kronecker _ _ Matrix.isSymm_one
      (isSymm_kronecker _ _ Matrix.isSymm_one (isSymm_neumannLaplacianOp1D Nz hz))
  rw [neumannLaplacianOp3D_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add,
    hxSym.eq, hySym.eq, hzSym.eq]

/-- Fiberwise quadratic-form decomposition of `neumannLaplacianOp3D` into sums of 1D discrete
Neumann Laplacian quadratic forms along the `x`-, `y`-, and `z`-fibers. -/
theorem dotProduct_neumannLaplacianOp3D_mulVec (Nx Ny Nz : ℕ) (hx hy hz : ℝ)
    (v : Fin Nx × Fin Ny × Fin Nz → ℝ) :
    v ⬝ᵥ (neumannLaplacianOp3D Nx Ny Nz hx hy hz *ᵥ v) =
      (∑ j : Fin Ny, ∑ k : Fin Nz,
        (fun i ↦ v (i, j, k)) ⬝ᵥ (neumannLaplacianOp1D Nx hx *ᵥ fun i ↦ v (i, j, k))) +
      (∑ i : Fin Nx, ∑ k : Fin Nz,
        (fun j ↦ v (i, j, k)) ⬝ᵥ (neumannLaplacianOp1D Ny hy *ᵥ fun j ↦ v (i, j, k))) +
      (∑ i : Fin Nx, ∑ j : Fin Ny,
        (fun k ↦ v (i, j, k)) ⬝ᵥ (neumannLaplacianOp1D Nz hz *ᵥ fun k ↦ v (i, j, k))) := by
  rw [neumannLaplacianOp3D_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add,
    dotProduct_add]
  congr 1
  · congr 1
    · rw [dotProduct_kronecker_one_mulVec, Fintype.sum_prod_type]
    · rw [dotProduct_one_kronecker_mulVec]
      exact Finset.sum_congr rfl fun i _ ↦ dotProduct_kronecker_one_mulVec _ _
  · rw [dotProduct_one_kronecker_mulVec]
    exact Finset.sum_congr rfl fun i _ ↦ dotProduct_one_kronecker_mulVec _ _

/-- Negative semidefiniteness of the 3D discrete Neumann Laplacian `neumannLaplacianOp3D` via its
fiberwise decomposition into 1D negative-semidefinite Neumann Laplacians. -/
theorem isNegSemidefMatrix_neumannLaplacianOp3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    IsNegSemidefMatrix (neumannLaplacianOp3D Nx Ny Nz hx hy hz) := by
  intro v; rw [dotProduct_neumannLaplacianOp3D_mulVec]
  have hxle : ∑ j : Fin Ny, ∑ k : Fin Nz,
      (fun i ↦ v (i, j, k)) ⬝ᵥ (neumannLaplacianOp1D Nx hx *ᵥ fun i ↦ v (i, j, k)) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun k _ ↦
      isNegSemidefMatrix_neumannLaplacianOp1D Nx hx fun i ↦ v (i, j, k)
  have hyle : ∑ i : Fin Nx, ∑ k : Fin Nz,
      (fun j ↦ v (i, j, k)) ⬝ᵥ (neumannLaplacianOp1D Ny hy *ᵥ fun j ↦ v (i, j, k)) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun k _ ↦
      isNegSemidefMatrix_neumannLaplacianOp1D Ny hy fun j ↦ v (i, j, k)
  have hzle : ∑ i : Fin Nx, ∑ j : Fin Ny,
      (fun k ↦ v (i, j, k)) ⬝ᵥ (neumannLaplacianOp1D Nz hz *ᵥ fun k ↦ v (i, j, k)) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦
      isNegSemidefMatrix_neumannLaplacianOp1D Nz hz fun k ↦ v (i, j, k)
  linarith

/-- Every constant 3D grid vector lies in the kernel of `neumannLaplacianOp3D`. -/
theorem neumannLaplacianOp3D_mulVec_const (Nx Ny Nz : ℕ) (hx hy hz c : ℝ) :
    neumannLaplacianOp3D Nx Ny Nz hx hy hz *ᵥ
        Function.const (Fin Nx × Fin Ny × Fin Nz) c = 0 := by
  ext ⟨i, j, k⟩; rw [neumannLaplacianOp3D_mulVec]
  have hx0 : (neumannLaplacianOp1D Nx hx *ᵥ Function.const (Fin Nx) c) i = 0 := by
    rw [neumannLaplacianOp1D_mulVec_const, Pi.zero_apply]
  have hy0 : (neumannLaplacianOp1D Ny hy *ᵥ Function.const (Fin Ny) c) j = 0 := by
    rw [neumannLaplacianOp1D_mulVec_const, Pi.zero_apply]
  have hz0 : (neumannLaplacianOp1D Nz hz *ᵥ Function.const (Fin Nz) c) k = 0 := by
    rw [neumannLaplacianOp1D_mulVec_const, Pi.zero_apply]
  change (neumannLaplacianOp1D Nx hx *ᵥ Function.const (Fin Nx) c) i +
      (neumannLaplacianOp1D Ny hy *ᵥ Function.const (Fin Ny) c) j +
      (neumannLaplacianOp1D Nz hz *ᵥ Function.const (Fin Nz) c) k = 0
  linarith

/-- Invertibility of `1 - η • neumannLaplacianOp3D Nx Ny Nz hx hy hz` for every `η ≥ 0`. -/
theorem isUnit_one_sub_smul_neumannLaplacianOp3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ) {η : ℝ}
    (hη : 0 ≤ η) : IsUnit (1 - η • neumannLaplacianOp3D Nx Ny Nz hx hy hz) :=
  isUnit_one_sub_smul_of_isNegSemidef
    (isNegSemidefMatrix_neumannLaplacianOp3D Nx Ny Nz hx hy hz) hη

/-- Discrete $L^2$-contractivity of the 3D Neumann resolvent for every `η ≥ 0`. -/
theorem gridNormSq_applyResolvent_neumannLaplacianOp3D_le (Nx Ny Nz : ℕ) (hx hy hz : ℝ)
    {η : ℝ} (hη : 0 ≤ η) (f : GridField (Fin Nx × Fin Ny × Fin Nz)) :
    gridNormSq (applyResolvent (neumannLaplacianOp3D Nx Ny Nz hx hy hz) η f) ≤
      gridNormSq f :=
  gridNormSq_applyResolvent_le
    (isNegSemidefMatrix_neumannLaplacianOp3D Nx Ny Nz hx hy hz) hη f

end NeumannOperators

/-! ### 4. Concrete 1D and 3D Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete 1D alternating-mode witness on `Fin 3` showing strict negative Dirichlet energy
for `neumannLaplacianOp1D 3 1`. -/
theorem neumannLaplacianOp1D_three_strict_neg :
    (![1, 0, -1] : Fin 3 → ℝ) ⬝ᵥ
      (neumannLaplacianOp1D 3 1 *ᵥ (![1, 0, -1] : Fin 3 → ℝ)) = -2 := by
  rw [dotProduct_neumannLaplacianOp1D_mulVec, Fin.sum_univ_two]; norm_num

/-- Concrete 3D non-constant witness on `Fin 2 × Fin 2 × Fin 2` showing strict negative
Dirichlet energy for `neumannLaplacianOp3D 2 2 2 1 1 1`. -/
theorem neumannLaplacianOp3D_two_strict_neg :
    let v : Fin 2 × Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
    v ⬝ᵥ (neumannLaplacianOp3D 2 2 2 1 1 1 *ᵥ v) = -16 := by
  intro v; rw [dotProduct_neumannLaplacianOp3D_mulVec]
  simp only [dotProduct_neumannLaplacianOp1D_mulVec, v]
  norm_num [Fin.sum_univ_two, Fin.sum_univ_one]

end Witnesses

end Papers.arxiv_2602_10689
end
