module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Artiano, Andrés M. Rueda-Ramírez, Oswald Knoth, Hendrik Ranocha, and Gregor Gassner,
"GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using
Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods",
arXiv:2610.15775 (2026-10-11), https://arxiv.org/abs/2610.15775. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Papers.arxiv_2610_15775.LocalSchurElimination

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Global Schur-Complement Interface Condensation

Formalization of the column-wide HEVI stage system `(γdt)⁻¹ I - J^V`, element-block-diagonal
inversion (`elemBlockDiag_isUnit_iff`, `elemBlockDiag_inv_diag_eq`), two-sided (`4 Nz × 4 Nz`,
bandwidth `(3, 3)`) and one-sided (`3 Nz × 3 Nz`, bandwidth `(4, 5)`) interface condensation,
elemental `3 × 3` local Schur complements, off-diagonal sparsity, solve equivalence, and a
concrete `Nz = 2, N = 2` witness under standard Lean axioms.

## Main declarations

- **Column system & block-diagonal helpers**: `Papers.arxiv_2610_15775.columnSystemMatrix`,
  `elemBlockDiag_isUnit_iff`, `elemBlockDiag_inv_eq`, `elemBlockDiag_tripleMul_apply`.
- **Two-sided condensation (`2 ≤ N`)**: `Papers.arxiv_2610_15775.twoSidedCondensationEquiv`,
  `Papers.arxiv_2610_15775.twoSidedA` .. `Papers.arxiv_2610_15775.twoSidedD`,
  `Papers.arxiv_2610_15775.twoSidedSchur`, `twoSidedA12_eq_zero`, `twoSidedLocalSchur_eq`,
  `twoSidedSchur_subBlock_eq_zero`, `twoSidedSchur_supBlock_eq_zero`, `twoSidedSchur_isBanded`.
- **One-sided condensation (`1 ≤ N`)**: `Papers.arxiv_2610_15775.oneSidedCondensationEquiv`,
  `Papers.arxiv_2610_15775.oneSidedA` .. `Papers.arxiv_2610_15775.oneSidedD`,
  `Papers.arxiv_2610_15775.oneSidedSchur`, `oneSidedD_offDiag_eq_zero`,
  `oneSidedB_densityCol_eq_zero`, `oneSidedSchur_diag_two_zero`,
  `oneSidedSchur_offDiag_densityCol_eq_zero`, `oneSidedSchur_isBanded`,
  `twoSided_solve_iff_oneSided`, `exists_globalSchurCondensation_witness`.

## Source correspondence

- `main.tex` (, ,
  , , , lines 1045–1185, 1209–1227, 1235).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open NumericalAnalysis NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

namespace Papers.arxiv_2610_15775

/-! ### 1. Column System Matrix and Element-Block-Diagonal Inversion -/

section ColumnSystemAndBlockDiag
variable (Nz N : ℕ) (γdt c₀ : ℝ) (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ)

/-- Column-wide HEVI stage linear system matrix `(γdt)⁻¹ I - J^V` on
`Fin Nz × Fin 3 × Fin (N + 1)` in element-wise variable-grouped ordering `(ρ, ρθ, ρw̃)`. -/
noncomputable def columnSystemMatrix :
    Matrix (Fin Nz × Fin 3 × Fin (N + 1)) (Fin Nz × Fin 3 × Fin (N + 1)) ℝ :=
  γdt⁻¹ • (1 : Matrix (Fin Nz × Fin 3 × Fin (N + 1)) (Fin Nz × Fin 3 × Fin (N + 1)) ℝ) -
    verticalJacobian Nz N c₀ Jvol n θ α g
lemma columnSystemMatrix_def : columnSystemMatrix Nz N γdt c₀ Jvol n θ α g =
    γdt⁻¹ • (1 : Matrix (Fin Nz × Fin 3 × Fin (N + 1)) (Fin Nz × Fin 3 × Fin (N + 1)) ℝ) -
      verticalJacobian Nz N c₀ Jvol n θ α g := by rfl

/-- On element-diagonal blocks `(e, ·) (e, ·)`, `columnSystemMatrix` equals `elemSystemMatrix`. -/
@[simp, grind =] theorem columnSystemMatrix_diag (e : Fin Nz) (r c : Fin 3 × Fin (N + 1)) :
    columnSystemMatrix Nz N γdt c₀ Jvol n θ α g (e, r) (e, c) =
      elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e r c := by
  rcases r with ⟨v, k⟩; rcases c with ⟨v', m⟩
  simp [columnSystemMatrix_def, elemSystemMatrix_apply, Matrix.one_apply, Prod.ext_iff,
    verticalJacobian_diag, jacBlockDiag_apply]

/-- For distinct elements `e ≠ e'`, `columnSystemMatrix` equals `-verticalJacobian`. -/
theorem columnSystemMatrix_ne_elem {e e' : Fin Nz} (hne : e ≠ e') (r c : Fin 3 × Fin (N + 1)) :
    columnSystemMatrix Nz N γdt c₀ Jvol n θ α g (e, r) (e', c) =
      -verticalJacobian Nz N c₀ Jvol n θ α g (e, r) (e', c) := by
  simp [columnSystemMatrix_def, hne]

/-- Lower-neighbor off-diagonal block (`e.1 = e'.1 + 1`) of `columnSystemMatrix`. -/
theorem columnSystemMatrix_subBlock {e e' : Fin Nz} (he : e.1 = e'.1 + 1)
    (r c : Fin 3 × Fin (N + 1)) :
    columnSystemMatrix Nz N γdt c₀ Jvol n θ α g (e, r) (e', c) =
      -jacBlockSub N c₀ (n e' (Fin.last N)) (θ e' (Fin.last N))
        (twoPointAvg (θ e' (Fin.last N)) (θ e 0)) (α e' (Fin.last N)) (Jvol e 0) r c := by
  rw [columnSystemMatrix_ne_elem Nz N γdt c₀ Jvol n θ α g (fun h ↦ by subst h; omega),
    verticalJacobian_subBlock Nz N c₀ Jvol n θ α g he]

/-- Upper-neighbor off-diagonal block (`e.1 + 1 = e'.1`) of `columnSystemMatrix`. -/
theorem columnSystemMatrix_supBlock {e e' : Fin Nz} (he : e.1 + 1 = e'.1)
    (r c : Fin 3 × Fin (N + 1)) :
    columnSystemMatrix Nz N γdt c₀ Jvol n θ α g (e, r) (e', c) =
      -jacBlockSup N c₀ (n e (Fin.last N)) (θ e' 0)
        (twoPointAvg (θ e (Fin.last N)) (θ e' 0)) (α e' 0) (Jvol e (Fin.last N)) r c := by
  rw [columnSystemMatrix_ne_elem Nz N γdt c₀ Jvol n θ α g (fun h ↦ by subst h; omega),
    verticalJacobian_supBlock Nz N c₀ Jvol n θ α g he]

/-- Non-adjacent element blocks (`|e - e'| > 1`) of `columnSystemMatrix` vanish identically. -/
theorem columnSystemMatrix_offDiag_eq_zero {e e' : Fin Nz} (hne : e ≠ e')
    (hsub : e.1 ≠ e'.1 + 1) (hsup : e.1 + 1 ≠ e'.1) (r c : Fin 3 × Fin (N + 1)) :
    columnSystemMatrix Nz N γdt c₀ Jvol n θ α g (e, r) (e', c) = 0 := by
  rw [columnSystemMatrix_ne_elem Nz N γdt c₀ Jvol n θ α g hne,
    verticalJacobian_offDiag_eq_zero Nz N c₀ Jvol n θ α g hne hsub hsup, neg_zero]

private lemma columnSystemMatrix_subBlock_zero_of {e e' : Fin Nz} (he : e.1 = e'.1 + 1)
    {r c : Fin 3 × Fin (N + 1)} (h : r.2 ≠ 0 ∨ c.2 ≠ Fin.last N ∨ c.1 = 0) :
    columnSystemMatrix Nz N γdt c₀ Jvol n θ α g (e, r) (e', c) = 0 := by
  rcases r with ⟨v, k⟩; rcases c with ⟨v', m⟩
  rw [columnSystemMatrix_subBlock Nz N γdt c₀ Jvol n θ α g he, jacBlockSub_apply, neg_eq_zero]
  rcases h with hk | hm | hv'
  · simp [hk]
  · simp [hm]
  · dsimp at hv'; subst hv'; split_ifs <;> [fin_cases v <;> simp; rfl]

private lemma columnSystemMatrix_supBlock_zero_of {e e' : Fin Nz} (he : e.1 + 1 = e'.1)
    {r c : Fin 3 × Fin (N + 1)} (h : r.2 ≠ Fin.last N ∨ c.2 ≠ 0 ∨ c.1 = 0) :
    columnSystemMatrix Nz N γdt c₀ Jvol n θ α g (e, r) (e', c) = 0 := by
  rcases r with ⟨v, k⟩; rcases c with ⟨v', m⟩
  rw [columnSystemMatrix_supBlock Nz N γdt c₀ Jvol n θ α g he, jacBlockSup_apply, neg_eq_zero]
  rcases h with hk | hm | hv'
  · simp [hk]
  · simp [hm]
  · dsimp at hv'; subst hv'; split_ifs <;> [fin_cases v <;> simp; rfl]
end ColumnSystemAndBlockDiag

section BlockDiagHelpers
variable {ιE ιA ιD : Type*} [Fintype ιE] [DecidableEq ιE] [Fintype ιA] [DecidableEq ιA]

/-- Determinant of an element-block-diagonal matrix on `ιE × ιA` is the product of block dets. -/
theorem elemBlockDiag_det_eq {A : Matrix (ιE × ιA) (ιE × ιA) ℝ}
    (hOff : ∀ {e e' : ιE}, e ≠ e' → ∀ i j : ιA, A (e, i) (e', j) = 0) :
    A.det = ∏ e : ιE, (Matrix.of fun i j ↦ A (e, i) (e, j)).det := by
  have hre : A.reindex (Equiv.prodComm ιE ιA) (Equiv.prodComm ιE ιA) =
      Matrix.blockDiagonal fun e : ιE ↦ Matrix.of fun i j : ιA ↦ A (e, i) (e, j) := by
    ext ⟨i, e⟩ ⟨j, e'⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply, Matrix.of_apply]
    split_ifs with hee <;> [subst hee; exact hOff hee i j]; rfl
  rw [← Matrix.det_reindex_self (Equiv.prodComm ιE ιA) A, hre, Matrix.det_blockDiagonal]

/-- An element-block-diagonal matrix `A` is invertible iff every diagonal block is invertible. -/
theorem elemBlockDiag_isUnit_iff {A : Matrix (ιE × ιA) (ιE × ιA) ℝ}
    (hOff : ∀ {e e' : ιE}, e ≠ e' → ∀ i j : ιA, A (e, i) (e', j) = 0) :
    IsUnit A ↔ ∀ e : ιE, IsUnit (Matrix.of fun i j ↦ A (e, i) (e, j)) := by
  simp_rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [elemBlockDiag_det_eq hOff, Finset.prod_ne_zero_iff]; simp

/-- Block-diagonal inverse formula for an invertible element-block-diagonal matrix `A`. -/
theorem elemBlockDiag_inv_eq {A : Matrix (ιE × ιA) (ιE × ιA) ℝ}
    (hOff : ∀ {e e' : ιE}, e ≠ e' → ∀ i j : ιA, A (e, i) (e', j) = 0) (hA : IsUnit A) :
    A⁻¹ = Matrix.of fun (e, i) (e', j) ↦
      if e = e' then (Matrix.of fun a b ↦ A (e, a) (e, b))⁻¹ i j else 0 := by
  have hAe := (elemBlockDiag_isUnit_iff hOff).mp hA
  apply Matrix.inv_eq_right_inv; ext ⟨e, i⟩ ⟨e', j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.one_apply,
    Prod.ext_iff]
  rw [Finset.sum_eq_single e]
  · by_cases hee : e = e'
    · subst hee; let Ae : Matrix ιA ιA ℝ := Matrix.of fun a b ↦ A (e, a) (e, b)
      simpa [Ae, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun
        (Matrix.mul_nonsing_inv Ae ((Ae.isUnit_iff_isUnit_det).mp (hAe e))) i) j
    · simp [hee]
  · intro e₁ _ he₁; simp [fun b ↦ hOff he₁.symm i b]
  · exact fun he ↦ absurd (Finset.mem_univ e) he

/-- Diagonal `(e, ·) (e, ·)` block of `A⁻¹` for invertible element-block-diagonal `A`. -/
theorem elemBlockDiag_inv_diag_eq {A : Matrix (ιE × ιA) (ιE × ιA) ℝ}
    (hOff : ∀ {e e' : ιE}, e ≠ e' → ∀ i j : ιA, A (e, i) (e', j) = 0) (hA : IsUnit A)
    (e : ιE) (i j : ιA) :
    A⁻¹ (e, i) (e, j) = (Matrix.of fun a b ↦ A (e, a) (e, b))⁻¹ i j := by
  rw [elemBlockDiag_inv_eq hOff hA]; simp

/-- Off-diagonal entries (`e ≠ e'`) of `A⁻¹` vanish for any element-block-diagonal `A`. -/
theorem elemBlockDiag_inv_offDiag_eq_zero {A : Matrix (ιE × ιA) (ιE × ιA) ℝ}
    (hOff : ∀ {e e' : ιE}, e ≠ e' → ∀ i j : ιA, A (e, i) (e', j) = 0)
    {e e' : ιE} (hne : e ≠ e') (i j : ιA) : A⁻¹ (e, i) (e', j) = 0 := by
  by_cases hA : IsUnit A
  · rw [elemBlockDiag_inv_eq hOff hA]; simp [hne]
  · rw [Matrix.nonsing_inv_apply_not_isUnit A (mt (A.isUnit_iff_isUnit_det).mpr hA)]; rfl

/-- Element-wise sum decomposition of `(C * A⁻¹ * B) (e, r) (e', c)` for block-diagonal `A`. -/
theorem elemBlockDiag_tripleMul_apply {A : Matrix (ιE × ιA) (ιE × ιA) ℝ}
    (hOff : ∀ {e e' : ιE}, e ≠ e' → ∀ i j : ιA, A (e, i) (e', j) = 0)
    (C : Matrix (ιE × ιD) (ιE × ιA) ℝ) (B : Matrix (ιE × ιA) (ιE × ιD) ℝ)
    (e e' : ιE) (r c : ιD) :
    (C * A⁻¹ * B) (e, r) (e', c) =
      ∑ e₁ : ιE, ((Matrix.of fun r' i ↦ C (e, r') (e₁, i)) *
        (Matrix.of fun i j ↦ A⁻¹ (e₁, i) (e₁, j)) *
        (Matrix.of fun j c' ↦ B (e₁, j) (e', c'))) r c := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply]
  refine Finset.sum_congr rfl fun e₂ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; rw [Finset.sum_eq_single e₂]
  · intro e₁ _ he₁; simp [elemBlockDiag_inv_offDiag_eq_zero hOff he₁]
  · exact fun he₂ ↦ absurd (Finset.mem_univ e₂) he₂

/-- Single-element collapse of `(C * A⁻¹ * B) (e, r) (e', c)` when `A` and `C` are
element-block-diagonal. -/
theorem elemBlockDiag_tripleMul_of_left_blockDiag {A : Matrix (ιE × ιA) (ιE × ιA) ℝ}
    (hOffA : ∀ {e e' : ιE}, e ≠ e' → ∀ i j : ιA, A (e, i) (e', j) = 0)
    {C : Matrix (ιE × ιD) (ιE × ιA) ℝ}
    (hOffC : ∀ {e e' : ιE}, e ≠ e' → ∀ r i, C (e, r) (e', i) = 0)
    (B : Matrix (ιE × ιA) (ιE × ιD) ℝ) (e e' : ιE) (r c : ιD) :
    (C * A⁻¹ * B) (e, r) (e', c) =
      ((Matrix.of fun r' i ↦ C (e, r') (e, i)) *
        (Matrix.of fun i j ↦ A⁻¹ (e, i) (e, j)) *
        (Matrix.of fun j c' ↦ B (e, j) (e', c'))) r c := by
  rw [elemBlockDiag_tripleMul_apply hOffA C B e e' r c, Finset.sum_eq_single e]
  · intro e₁ _ he₁
    have hC0 : (Matrix.of fun r' i ↦ C (e, r') (e₁, i)) = 0 := by
      ext r' i; exact hOffC he₁.symm r' i
    simp [hC0]
  · exact fun he ↦ absurd (Finset.mem_univ e) he

/-- Invertibility equivalence for `M.reindex σ σ = fromBlocks A B C D` when `A` is invertible. -/
theorem reindex_isUnit_iff_schur {ι : Type*} [Fintype ι] [Fintype ιD]
    [DecidableEq ι] [DecidableEq ιD] {M : Matrix ι ι ℝ} (σ : ι ≃ (ιA ⊕ ιD))
    {A : Matrix ιA ιA ℝ} {B : Matrix ιA ιD ℝ} {C : Matrix ιD ιA ℝ} {D : Matrix ιD ιD ℝ}
    (hre : M.reindex σ σ = Matrix.fromBlocks A B C D) (hA : IsUnit A) :
    IsUnit M ↔ IsUnit (D - C * A⁻¹ * B) := by
  cases hA.nonempty_invertible
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self σ M, ← Matrix.isUnit_iff_isUnit_det,
    hre, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁, Matrix.invOf_eq_nonsing_inv]

/-- Linear-solve equivalence for `M.reindex σ σ = fromBlocks A B C D` when `IsUnit A`. -/
theorem reindex_solve_iff_schur {ι : Type*} [Fintype ι] [Fintype ιD]
    {M : Matrix ι ι ℝ} (σ : ι ≃ (ιA ⊕ ιD))
    {A : Matrix ιA ιA ℝ} {B : Matrix ιA ιD ℝ} {C : Matrix ιD ιA ℝ} {D : Matrix ιD ιD ℝ}
    (hre : M.reindex σ σ = Matrix.fromBlocks A B C D) (hA : IsUnit A) (u rhs : ι → ℝ) :
    M *ᵥ u = rhs ↔
      let uA : ιA → ℝ := fun p ↦ u (σ.symm (Sum.inl p))
      let uD : ιD → ℝ := fun q ↦ u (σ.symm (Sum.inr q))
      let fA : ιA → ℝ := fun p ↦ rhs (σ.symm (Sum.inl p))
      let fD : ιD → ℝ := fun q ↦ rhs (σ.symm (Sum.inr q))
      (D - C * A⁻¹ * B) *ᵥ uD = fD - C *ᵥ (A⁻¹ *ᵥ fA) ∧ uA = A⁻¹ *ᵥ (fA - B *ᵥ uD) := by
  let uA : ιA → ℝ := fun p ↦ u (σ.symm (Sum.inl p))
  let uD : ιD → ℝ := fun q ↦ u (σ.symm (Sum.inr q))
  let fA : ιA → ℝ := fun p ↦ rhs (σ.symm (Sum.inl p))
  let fD : ιD → ℝ := fun q ↦ rhs (σ.symm (Sum.inr q))
  dsimp only
  have hrec : ∀ w : ι → ℝ, w = Sum.elim (fun p ↦ w (σ.symm (Sum.inl p)))
      (fun q ↦ w (σ.symm (Sum.inr q))) ∘ σ := fun w ↦ by
    ext idx; rcases hσ : σ idx with p | q <;>
      simp only [Function.comp_apply, hσ, Sum.elim_inl, Sum.elim_inr] <;>
      rw [← hσ, σ.symm_apply_apply]
  have hmul : M *ᵥ (Sum.elim uA uD ∘ σ) = Sum.elim fA fD ∘ σ ↔
      M.reindex σ σ *ᵥ Sum.elim uA uD = Sum.elim fA fD := by
    refine ⟨fun h ↦ funext fun s ↦ ?_, fun h ↦ funext fun idx ↦ ?_⟩
    · simpa [Matrix.mulVec, dotProduct, Matrix.reindex_apply, σ.apply_symm_apply] using
        (Equiv.sum_comp σ.symm fun j ↦ M (σ.symm s) j * Sum.elim uA uD (σ j)).trans
          (by simpa [Matrix.mulVec, dotProduct, σ.apply_symm_apply] using congrFun h (σ.symm s))
    · have hsum : ∑ s : ιA ⊕ ιD, M.reindex σ σ (σ idx) s * Sum.elim uA uD s =
          ∑ j : ι, M idx j * Sum.elim uA uD (σ j) := by
        simpa [Matrix.reindex_apply, σ.symm_apply_apply] using
          Equiv.sum_comp σ.symm fun j ↦ M.reindex σ σ (σ idx) (σ j) * Sum.elim uA uD (σ j)
      simpa [Matrix.mulVec, dotProduct] using hsum.symm.trans (congrFun h (σ idx))
  conv_lhs => rw [hrec u, hrec rhs, hmul, hre]
  exact schurSystem_solve_iff_of_isUnit hA B C D uA uD fA fD
end BlockDiagHelpers

/-! ### 2. Two-Sided Interface Condensation -/

section TwoSidedCondensation

/-- Elemental local DOF index type for two-sided condensation (`N + 1` density nodes, `N - 1`
interior `ρθ` nodes, and `N - 1` interior `ρw̃` nodes). -/
abbrev TwoSidedLocalIdx (N : ℕ) : Type := (Fin (N + 1) ⊕ Fin (N - 1)) ⊕ Fin (N - 1)

/-- Embedding of an interior node index `j : Fin (N - 1)` into `Fin (N + 1)` as `j + 1`. -/
def twoSidedInteriorNode {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) : Fin (N + 1) :=
  ⟨j.1 + 1, by omega⟩
lemma twoSidedInteriorNode_def {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    twoSidedInteriorNode hN j = ⟨j.1 + 1, by omega⟩ := by rfl
@[simp, grind =] lemma twoSidedInteriorNode_val {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    (twoSidedInteriorNode hN j).1 = j.1 + 1 := by rfl
lemma twoSidedInteriorNode_injective {N : ℕ} (hN : 2 ≤ N) :
    Function.Injective (twoSidedInteriorNode hN) := fun _ _ h ↦
  Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
@[simp] lemma twoSidedInteriorNode_ne_zero {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    twoSidedInteriorNode hN j ≠ 0 := fun h ↦ by have : j.1 + 1 = 0 := congrArg Fin.val h; omega
@[simp] lemma twoSidedInteriorNode_ne_last {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    twoSidedInteriorNode hN j ≠ Fin.last N := fun h ↦ by
  have : j.1 + 1 = N := congrArg Fin.val h; omega

/-- Condensed edge `(variable, node)` lookup for two-sided condensation (`Fin 4`), ordered
verbatim as `((ρθ)_0, (ρw̃)_0, (ρw̃)_N, (ρθ)_N)`. -/
def twoSidedCondNode (N : ℕ) (c : Fin 4) : Fin 3 × Fin (N + 1) :=
  match c with | 0 => (1, 0) | 1 => (2, 0) | 2 => (2, Fin.last N) | 3 => (1, Fin.last N)
lemma twoSidedCondNode_def (N : ℕ) (c : Fin 4) : twoSidedCondNode N c =
    match c with | 0 => (1, 0) | 1 => (2, 0) | 2 => (2, Fin.last N) | 3 => (1, Fin.last N) := by
  rfl

/-- Elemental DOF partition for two-sided interface condensation (`2 ≤ N`), splitting
`Fin 3 × Fin (N + 1)` into `TwoSidedLocalIdx N ⊕ Fin 4`. -/
def twoSidedElemEquiv {N : ℕ} (hN : 2 ≤ N) :
    (Fin 3 × Fin (N + 1)) ≃ (TwoSidedLocalIdx N ⊕ Fin 4) where
  toFun p := match p.1 with
    | 0 => Sum.inl (Sum.inl (Sum.inl p.2))
    | 1 => if hk0 : p.2 = 0 then Sum.inr 0 else if hkN : p.2 = Fin.last N then Sum.inr 3
        else Sum.inl (Sum.inl (Sum.inr ⟨p.2.1 - 1, by
          have : p.2.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
          have : p.2.1 ≠ N := fun h ↦ hkN (Fin.ext h); omega⟩))
    | 2 => if hk0 : p.2 = 0 then Sum.inr 1 else if hkN : p.2 = Fin.last N then Sum.inr 2
        else Sum.inl (Sum.inr ⟨p.2.1 - 1, by
          have : p.2.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
          have : p.2.1 ≠ N := fun h ↦ hkN (Fin.ext h); omega⟩)
  invFun s := match s with
    | Sum.inl (Sum.inl (Sum.inl k)) => (0, k)
    | Sum.inl (Sum.inl (Sum.inr j)) => (1, twoSidedInteriorNode hN j)
    | Sum.inl (Sum.inr j) => (2, twoSidedInteriorNode hN j)
    | Sum.inr c => twoSidedCondNode N c
  left_inv := fun ⟨v, k⟩ ↦ by
    have h0N : (0 : Fin (N + 1)) ≠ Fin.last N := fun h ↦ by
      have : 0 = N := congrArg Fin.val h; omega
    fin_cases v
    · rfl
    all_goals
      by_cases hk0 : k = 0
      · subst hk0; simp [twoSidedCondNode_def]
      · by_cases hkN : k = Fin.last N
        · subst hkN; simp [h0N.symm, twoSidedCondNode_def]
        · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
          simp only [hk0, hkN, ↓reduceDIte, twoSidedInteriorNode_def]
          ext <;> simp [Nat.sub_add_cancel hkpos]
  right_inv := fun s ↦ by
    have hN0 : (Fin.last N : Fin (N + 1)) ≠ 0 := fun h ↦ by
      have : N = 0 := congrArg Fin.val h; omega
    rcases s with ((k | j) | j) | c
    · rfl
    · simp [twoSidedInteriorNode_ne_zero hN j, twoSidedInteriorNode_ne_last hN j]
    · simp [twoSidedInteriorNode_ne_zero hN j, twoSidedInteriorNode_ne_last hN j]
    · fin_cases c <;> simp [twoSidedCondNode_def, hN0]

@[simp, grind =] lemma twoSidedElemEquiv_symm_inl_rho {N : ℕ} (hN : 2 ≤ N) (k : Fin (N + 1)) :
    (twoSidedElemEquiv hN).symm (Sum.inl (Sum.inl (Sum.inl k))) = (0, k) := by rfl
@[simp, grind =] lemma twoSidedElemEquiv_symm_inl_theta {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    (twoSidedElemEquiv hN).symm (Sum.inl (Sum.inl (Sum.inr j))) =
      (1, twoSidedInteriorNode hN j) := by rfl
@[simp, grind =] lemma twoSidedElemEquiv_symm_inl_mom {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    (twoSidedElemEquiv hN).symm (Sum.inl (Sum.inr j)) = (2, twoSidedInteriorNode hN j) := by rfl
@[simp, grind =] lemma twoSidedElemEquiv_symm_inr {N : ℕ} (hN : 2 ≤ N) (c : Fin 4) :
    (twoSidedElemEquiv hN).symm (Sum.inr c) = twoSidedCondNode N c := by rfl

/-- Global column permutation for two-sided interface condensation, grouping local DOFs
`Fin Nz × TwoSidedLocalIdx N` ahead of the `4 Nz` condensed interface DOFs `Fin Nz × Fin 4`. -/
def twoSidedCondensationEquiv (Nz : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (Fin Nz × Fin 3 × Fin (N + 1)) ≃ ((Fin Nz × TwoSidedLocalIdx N) ⊕ (Fin Nz × Fin 4)) :=
  (Equiv.prodCongr (Equiv.refl (Fin Nz)) (twoSidedElemEquiv hN)).trans
    (Equiv.prodSumDistrib (Fin Nz) (TwoSidedLocalIdx N) (Fin 4))
@[simp, grind =] lemma twoSidedCondensationEquiv_symm_inl (Nz : ℕ) {N : ℕ} (hN : 2 ≤ N)
    (e : Fin Nz) (i : TwoSidedLocalIdx N) :
    (twoSidedCondensationEquiv Nz hN).symm (Sum.inl (e, i)) =
      (e, (twoSidedElemEquiv hN).symm (Sum.inl i)) := by rfl
@[simp, grind =] lemma twoSidedCondensationEquiv_symm_inr (Nz : ℕ) {N : ℕ} (hN : 2 ≤ N)
    (e : Fin Nz) (c : Fin 4) :
    (twoSidedCondensationEquiv Nz hN).symm (Sum.inr (e, c)) = (e, twoSidedCondNode N c) := by rfl

section TwoSidedBlocks
variable (Nz : ℕ) {N : ℕ} (hN : 2 ≤ N) (γdt c₀ : ℝ) (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ)

/-- Global local-local block `𝒜` under two-sided condensation. -/
noncomputable def twoSidedA :
    Matrix (Fin Nz × TwoSidedLocalIdx N) (Fin Nz × TwoSidedLocalIdx N) ℝ :=
  Matrix.of fun (e, i) (e', j) ↦ columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
    ((twoSidedCondensationEquiv Nz hN).symm (Sum.inl (e, i)))
    ((twoSidedCondensationEquiv Nz hN).symm (Sum.inl (e', j)))
/-- Global local-edge coupling block `ℬ` under two-sided condensation. -/
noncomputable def twoSidedB : Matrix (Fin Nz × TwoSidedLocalIdx N) (Fin Nz × Fin 4) ℝ :=
  Matrix.of fun (e, i) (e', c) ↦ columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
    ((twoSidedCondensationEquiv Nz hN).symm (Sum.inl (e, i)))
    ((twoSidedCondensationEquiv Nz hN).symm (Sum.inr (e', c)))
/-- Global edge-local coupling block `𝒞` under two-sided condensation. -/
noncomputable def twoSidedC : Matrix (Fin Nz × Fin 4) (Fin Nz × TwoSidedLocalIdx N) ℝ :=
  Matrix.of fun (e, r) (e', j) ↦ columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
    ((twoSidedCondensationEquiv Nz hN).symm (Sum.inr (e, r)))
    ((twoSidedCondensationEquiv Nz hN).symm (Sum.inl (e', j)))
/-- Global raw edge-edge block `𝒟` under two-sided condensation. -/
noncomputable def twoSidedD : Matrix (Fin Nz × Fin 4) (Fin Nz × Fin 4) ℝ :=
  Matrix.of fun (e, r) (e', c) ↦ columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
    ((twoSidedCondensationEquiv Nz hN).symm (Sum.inr (e, r)))
    ((twoSidedCondensationEquiv Nz hN).symm (Sum.inr (e', c)))
/-- Global `4 Nz × 4 Nz` Schur complement `𝒮 = 𝒟 - 𝒞 𝒜⁻¹ ℬ` under two-sided condensation. -/
noncomputable def twoSidedSchur : Matrix (Fin Nz × Fin 4) (Fin Nz × Fin 4) ℝ :=
  twoSidedD Nz hN γdt c₀ Jvol n θ α g -
    twoSidedC Nz hN γdt c₀ Jvol n θ α g * (twoSidedA Nz hN γdt c₀ Jvol n θ α g)⁻¹ *
      twoSidedB Nz hN γdt c₀ Jvol n θ α g

lemma twoSidedA_apply (e e' : Fin Nz) (i j : TwoSidedLocalIdx N) :
    twoSidedA Nz hN γdt c₀ Jvol n θ α g (e, i) (e', j) =
      columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
        (e, (twoSidedElemEquiv hN).symm (Sum.inl i))
        (e', (twoSidedElemEquiv hN).symm (Sum.inl j)) := by rfl
lemma twoSidedB_apply (e e' : Fin Nz) (i : TwoSidedLocalIdx N) (c : Fin 4) :
    twoSidedB Nz hN γdt c₀ Jvol n θ α g (e, i) (e', c) =
      columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
        (e, (twoSidedElemEquiv hN).symm (Sum.inl i)) (e', twoSidedCondNode N c) := by rfl
lemma twoSidedC_apply (e e' : Fin Nz) (r : Fin 4) (j : TwoSidedLocalIdx N) :
    twoSidedC Nz hN γdt c₀ Jvol n θ α g (e, r) (e', j) =
      columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
        (e, twoSidedCondNode N r) (e', (twoSidedElemEquiv hN).symm (Sum.inl j)) := by rfl
lemma twoSidedD_apply (e e' : Fin Nz) (r c : Fin 4) :
    twoSidedD Nz hN γdt c₀ Jvol n θ α g (e, r) (e', c) =
      columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
        (e, twoSidedCondNode N r) (e', twoSidedCondNode N c) := by rfl
lemma twoSidedSchur_def : twoSidedSchur Nz hN γdt c₀ Jvol n θ α g =
    twoSidedD Nz hN γdt c₀ Jvol n θ α g -
      twoSidedC Nz hN γdt c₀ Jvol n θ α g * (twoSidedA Nz hN γdt c₀ Jvol n θ α g)⁻¹ *
        twoSidedB Nz hN γdt c₀ Jvol n θ α g := by rfl

/-- **`2 × 2` global partition of `columnSystemMatrix` under two-sided condensation**. -/
theorem columnSystemMatrix_reindex_twoSided :
    (columnSystemMatrix Nz N γdt c₀ Jvol n θ α g).reindex
        (twoSidedCondensationEquiv Nz hN) (twoSidedCondensationEquiv Nz hN) =
      Matrix.fromBlocks
        (twoSidedA Nz hN γdt c₀ Jvol n θ α g) (twoSidedB Nz hN γdt c₀ Jvol n θ α g)
        (twoSidedC Nz hN γdt c₀ Jvol n θ α g) (twoSidedD Nz hN γdt c₀ Jvol n θ α g) := by
  ext (⟨e, i⟩ | ⟨e, r⟩) (⟨e', j⟩ | ⟨e', c⟩) <;> rfl

private lemma columnSystemMatrix_twoSidedLocalCol_ne_elem_eq_zero {e e' : Fin Nz} (hne : e ≠ e')
    (r : Fin 3 × Fin (N + 1)) (j : TwoSidedLocalIdx N) :
    columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
      (e, r) (e', (twoSidedElemEquiv hN).symm (Sum.inl j)) = 0 := by
  rcases r with ⟨v, k⟩
  by_cases hsub : e.1 = e'.1 + 1
  · refine columnSystemMatrix_subBlock_zero_of Nz N γdt c₀ Jvol n θ α g hsub (Or.inr ?_)
    rcases j with (m | m) | m
    · exact Or.inr rfl
    · exact Or.inl (twoSidedInteriorNode_ne_last hN m)
    · exact Or.inl (twoSidedInteriorNode_ne_last hN m)
  · by_cases hsup : e.1 + 1 = e'.1
    · refine columnSystemMatrix_supBlock_zero_of Nz N γdt c₀ Jvol n θ α g hsup (Or.inr ?_)
      rcases j with (m | m) | m
      · exact Or.inr rfl
      · exact Or.inl (twoSidedInteriorNode_ne_zero hN m)
      · exact Or.inl (twoSidedInteriorNode_ne_zero hN m)
    · exact columnSystemMatrix_offDiag_eq_zero Nz N γdt c₀ Jvol n θ α g hne hsub hsup _ _

/-- **`twoSidedA` is element-block-diagonal** (`e ≠ e'` blocks vanish). -/
theorem twoSidedA_offDiag_eq_zero {e e' : Fin Nz} (hne : e ≠ e') (i j : TwoSidedLocalIdx N) :
    twoSidedA Nz hN γdt c₀ Jvol n θ α g (e, i) (e', j) = 0 :=
  columnSystemMatrix_twoSidedLocalCol_ne_elem_eq_zero Nz hN γdt c₀ Jvol n θ α g hne _ j
/-- **`twoSidedC` is element-block-diagonal** (`e ≠ e'` blocks vanish). -/
theorem twoSidedC_offDiag_eq_zero {e e' : Fin Nz} (hne : e ≠ e')
    (r : Fin 4) (j : TwoSidedLocalIdx N) :
    twoSidedC Nz hN γdt c₀ Jvol n θ α g (e, r) (e', j) = 0 :=
  columnSystemMatrix_twoSidedLocalCol_ne_elem_eq_zero Nz hN γdt c₀ Jvol n θ α g hne _ j
/-- Elemental retained diagonal block `𝒜_e` of `twoSidedA`. -/
noncomputable def twoSidedElemA (e : Fin Nz) :
    Matrix (TwoSidedLocalIdx N) (TwoSidedLocalIdx N) ℝ :=
  Matrix.of fun i j ↦ twoSidedA Nz hN γdt c₀ Jvol n θ α g (e, i) (e, j)
lemma twoSidedElemA_apply (e : Fin Nz) (i j : TwoSidedLocalIdx N) :
    twoSidedElemA Nz hN γdt c₀ Jvol n θ α g e i j = elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e
      ((twoSidedElemEquiv hN).symm (Sum.inl i)) ((twoSidedElemEquiv hN).symm (Sum.inl j)) := by
  simp [twoSidedElemA, twoSidedA_apply]
end TwoSidedBlocks

/-- `(1, 1)` density block of `twoSidedElemA` (`(N + 1) × (N + 1)`). -/
noncomputable def twoSidedA11 (N : ℕ) (γdt : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  elemA11 N γdt
/-- `(1, 2)` rectangular `(N + 1) × (N - 1)` block of `twoSidedElemA`. -/
noncomputable def twoSidedA12 (Nz : ℕ) {N : ℕ} (hN : 2 ≤ N) (c₀ : ℝ)
    (Jvol n α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) : Matrix (Fin (N + 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun k j ↦ elemA12 Nz N c₀ Jvol n α e k (twoSidedInteriorNode hN j)
/-- `(1, 3)` rectangular `(N + 1) × (N - 1)` block of `twoSidedElemA`. -/
noncomputable def twoSidedA13 (Nz : ℕ) {N : ℕ} (hN : 2 ≤ N) (Jvol n : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) : Matrix (Fin (N + 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun k j ↦ elemA13 Nz N Jvol n e k (twoSidedInteriorNode hN j)
/-- `(2, 2)` interior `ρθ` `(N - 1) × (N - 1)` block of `twoSidedElemA`. -/
noncomputable def twoSidedA22 (Nz : ℕ) {N : ℕ} (hN : 2 ≤ N) (γdt c₀ : ℝ)
    (Jvol n θ α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun i j ↦
    elemA22 Nz N γdt c₀ Jvol n θ α e (twoSidedInteriorNode hN i) (twoSidedInteriorNode hN j)
/-- `(2, 3)` interior `(N - 1) × (N - 1)` block of `twoSidedElemA`. -/
noncomputable def twoSidedA23 (Nz : ℕ) {N : ℕ} (hN : 2 ≤ N) (Jvol n θ : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun i j ↦
    elemA23 Nz N Jvol n θ e (twoSidedInteriorNode hN i) (twoSidedInteriorNode hN j)
/-- `(3, 1)` rectangular `(N - 1) × (N + 1)` gravity block of `twoSidedElemA`. -/
def twoSidedA31 (Nz : ℕ) {N : ℕ} (hN : 2 ≤ N) (g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    Matrix (Fin (N - 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i m ↦ elemA31 Nz N g e (twoSidedInteriorNode hN i) m
/-- `(3, 2)` interior `(N - 1) × (N - 1)` block of `twoSidedElemA`. -/
noncomputable def twoSidedA32 (Nz : ℕ) {N : ℕ} (hN : 2 ≤ N) (Jvol n α : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun i j ↦
    elemA32 Nz N Jvol n α e (twoSidedInteriorNode hN i) (twoSidedInteriorNode hN j)
/-- `(3, 3)` interior momentum `(N - 1) × (N - 1)` block of `twoSidedElemA`. -/
noncomputable def twoSidedA33 (Nz : ℕ) {N : ℕ} (hN : 2 ≤ N) (γdt c₀ : ℝ)
    (Jvol n : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun i j ↦
    elemA33 Nz N γdt c₀ Jvol n e (twoSidedInteriorNode hN i) (twoSidedInteriorNode hN j)
lemma twoSidedA11_def (N : ℕ) (γdt : ℝ) : twoSidedA11 N γdt = elemA11 N γdt := by rfl

section TwoSidedStructure
variable (Nz : ℕ) {N : ℕ} (hN : 2 ≤ N) (γdt c₀ : ℝ) (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ)

/-- **Rectangular `3 × 3` block decomposition of `twoSidedElemA`**. -/
theorem twoSidedElemA_eq_fromBlocks3 (e : Fin Nz) :
    twoSidedElemA Nz hN γdt c₀ Jvol n θ α g e =
      Matrix.fromBlocks3
        (twoSidedA11 N γdt) (twoSidedA12 Nz hN c₀ Jvol n α e) (twoSidedA13 Nz hN Jvol n e)
        0 (twoSidedA22 Nz hN γdt c₀ Jvol n θ α e) (twoSidedA23 Nz hN Jvol n θ e)
        (twoSidedA31 Nz hN g e) (twoSidedA32 Nz hN Jvol n α e)
        (twoSidedA33 Nz hN γdt c₀ Jvol n e) := by
  ext ((k | i) | i) ((m | j) | j) <;>
    simp [twoSidedElemA_apply, elemSystemMatrix_apply, jacBlockDiagSub_00, jacBlockDiagSub_01,
      jacBlockDiagSub_02, jacBlockDiagSub_10, jacBlockDiagSub_11, jacBlockDiagSub_12,
      jacBlockDiagSub_20, jacBlockDiagSub_21, jacBlockDiagSub_22, twoSidedA11_def, twoSidedA12,
      twoSidedA13, twoSidedA22, twoSidedA23, twoSidedA31, twoSidedA32, twoSidedA33, elemA11_def,
      elemA12_def, elemA13_def, elemA22_def, elemA23_def, elemA31_def, elemA32_def, elemA33_def,
      Matrix.one_apply, twoSidedInteriorNode_def]

/-- **Vanishing of `twoSidedA12`**: both LMARS corners belong to condensed `ρθ` DOFs. -/
theorem twoSidedA12_eq_zero (Jvol n α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    twoSidedA12 Nz hN c₀ Jvol n α e = 0 := by
  ext k j; simp only [twoSidedA12, Matrix.of_apply, Matrix.zero_apply]
  by_cases hkj : k = twoSidedInteriorNode hN j
  · subst hkj
    exact elemA12_diag_eq_zero_of_interior_node Nz N c₀ Jvol n α e
      (twoSidedInteriorNode_ne_zero hN j) (twoSidedInteriorNode_ne_last hN j)
  · exact elemA12_isDiag Nz N c₀ Jvol n α e hkj

/-- `twoSidedA22` reduces to `(γdt)⁻¹ I` since all interior `bdyNThetaDiag` entries vanish. -/
theorem twoSidedA22_eq_smul_one (Jvol n θ α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    twoSidedA22 Nz hN γdt c₀ Jvol n θ α e =
      γdt⁻¹ • (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) := by
  ext i j
  simp only [twoSidedA22, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp [elemA22_diag, bdyNThetaDiag_def, twoSidedInteriorNode_ne_zero hN i,
      twoSidedInteriorNode_ne_last hN i]
  · simp [elemA22_isDiag Nz N γdt c₀ Jvol n θ α e
      ((twoSidedInteriorNode_injective hN).ne hij), hij]

/-- `twoSidedA33` reduces to `(γdt)⁻¹ I` since all interior `bdyNMomDiag` entries vanish. -/
theorem twoSidedA33_eq_smul_one (Jvol n : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    twoSidedA33 Nz hN γdt c₀ Jvol n e = γdt⁻¹ • (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) := by
  ext i j
  simp only [twoSidedA33, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp [elemA33_diag, bdyNMomDiag_def, twoSidedInteriorNode_ne_zero hN i,
      twoSidedInteriorNode_ne_last hN i]
  · simp [elemA33_isDiag Nz N γdt c₀ Jvol n e ((twoSidedInteriorNode_injective hN).ne hij), hij]

/-- Elemental `(N - 1) × (N - 1)` local Schur complement `𝒮_e` of `twoSidedElemA`. -/
noncomputable def twoSidedLocalSchur (e : Fin Nz) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  upperTriLocalSchur
    (twoSidedA11 N γdt) (twoSidedA12 Nz hN c₀ Jvol n α e) (twoSidedA13 Nz hN Jvol n e)
    (twoSidedA22 Nz hN γdt c₀ Jvol n θ α e) (twoSidedA23 Nz hN Jvol n θ e)
    (twoSidedA31 Nz hN g e) (twoSidedA32 Nz hN Jvol n α e) (twoSidedA33 Nz hN γdt c₀ Jvol n e)
lemma twoSidedLocalSchur_def (e : Fin Nz) : twoSidedLocalSchur Nz hN γdt c₀ Jvol n θ α g e =
    upperTriLocalSchur
      (twoSidedA11 N γdt) (twoSidedA12 Nz hN c₀ Jvol n α e) (twoSidedA13 Nz hN Jvol n e)
      (twoSidedA22 Nz hN γdt c₀ Jvol n θ α e) (twoSidedA23 Nz hN Jvol n θ e)
      (twoSidedA31 Nz hN g e) (twoSidedA32 Nz hN Jvol n α e)
      (twoSidedA33 Nz hN γdt c₀ Jvol n e) := by rfl

/-- **Simplified two-sided elemental Schur formula**: because `twoSidedA12 = 0`,
`twoSidedLocalSchur` equals `𝒜_{33} - 𝒜_{31} 𝒜_{11}⁻¹ 𝒜_{13} - 𝒜_{32} 𝒜_{22}⁻¹ 𝒜_{23}`. -/
theorem twoSidedLocalSchur_eq (e : Fin Nz) :
    twoSidedLocalSchur Nz hN γdt c₀ Jvol n θ α g e =
      twoSidedA33 Nz hN γdt c₀ Jvol n e -
        twoSidedA31 Nz hN g e * (twoSidedA11 N γdt)⁻¹ * twoSidedA13 Nz hN Jvol n e -
        twoSidedA32 Nz hN Jvol n α e *
          (twoSidedA22 Nz hN γdt c₀ Jvol n θ α e)⁻¹ * twoSidedA23 Nz hN Jvol n θ e := by
  rw [twoSidedLocalSchur_def, twoSidedA12_eq_zero, upperTriLocalSchur_eq_of_A12_zero]

/-- For `γdt ≠ 0`, `twoSidedElemA` is invertible iff `twoSidedLocalSchur` is invertible. -/
theorem twoSidedElemA_isUnit_iff_localSchur {γdt : ℝ} (hγ : γdt ≠ 0) (e : Fin Nz) :
    IsUnit (twoSidedElemA Nz hN γdt c₀ Jvol n θ α g e) ↔
      IsUnit (twoSidedLocalSchur Nz hN γdt c₀ Jvol n θ α g e) := by
  have h22 : IsUnit (twoSidedA22 Nz hN γdt c₀ Jvol n θ α e) := by
    rw [twoSidedA22_eq_smul_one]
    exact isUnit_iff_exists_inv.mpr ⟨γdt • (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ), by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hγ, one_smul, Matrix.one_mul]⟩
  rw [twoSidedElemA_eq_fromBlocks3, twoSidedA11_def,
    isUnit_fromBlocks3_upperTri21_iff (elemA11_isUnit N hγ) h22, ← twoSidedA11_def,
    ← twoSidedLocalSchur_def]

/-- For `γdt ≠ 0`, `twoSidedA` is invertible iff every `twoSidedLocalSchur ... e` is a unit. -/
theorem twoSidedA_isUnit_iff {γdt : ℝ} (hγ : γdt ≠ 0) :
    IsUnit (twoSidedA Nz hN γdt c₀ Jvol n θ α g) ↔
      ∀ e : Fin Nz, IsUnit (twoSidedLocalSchur Nz hN γdt c₀ Jvol n θ α g e) := by
  rw [elemBlockDiag_isUnit_iff (fun h ↦ twoSidedA_offDiag_eq_zero Nz hN γdt c₀ Jvol n θ α g h)]
  exact forall_congr' fun e ↦ twoSidedElemA_isUnit_iff_localSchur Nz hN c₀ Jvol n θ α g hγ e
private lemma twoSidedCondNode_snd_of_lt {c : Fin 4} (hc : c.1 < 2) :
    (twoSidedCondNode N c).2 = 0 := by fin_cases c <;> (dsimp at hc ⊢; first | rfl | omega)
private lemma twoSidedCondNode_snd_of_ge {c : Fin 4} (hc : 2 ≤ c.1) :
    (twoSidedCondNode N c).2 = Fin.last N := by
  fin_cases c <;> (dsimp at hc ⊢; first | rfl | omega)
private lemma zero_ne_last_of_two_le {M : ℕ} (hM : 2 ≤ M) :
    (0 : Fin (M + 1)) ≠ Fin.last M := fun h ↦ by have : 0 = M := congrArg Fin.val h; omega
/-- All non-adjacent element blocks (`|e - e'| > 1`) of `twoSidedB` vanish. -/
theorem twoSidedB_offDiag_eq_zero {e e' : Fin Nz} (hne : e ≠ e') (hsub : e.1 ≠ e'.1 + 1)
    (hsup : e.1 + 1 ≠ e'.1) (i : TwoSidedLocalIdx N) (c : Fin 4) :
    twoSidedB Nz hN γdt c₀ Jvol n θ α g (e, i) (e', c) = 0 :=
  columnSystemMatrix_offDiag_eq_zero Nz N γdt c₀ Jvol n θ α g hne hsub hsup _ _
/-- In a sub-diagonal block (`e.1 = e'.1 + 1`) of `twoSidedB`, entries outside row `ρ_0` and
columns `2, 3` vanish. -/
theorem twoSidedB_subBlock_eq_zero {e e' : Fin Nz} (he : e.1 = e'.1 + 1)
    (i : TwoSidedLocalIdx N) (c : Fin 4) (hi : i ≠ Sum.inl (Sum.inl 0) ∨ c.1 < 2) :
    twoSidedB Nz hN γdt c₀ Jvol n θ α g (e, i) (e', c) = 0 := by
  rw [twoSidedB_apply]
  refine columnSystemMatrix_subBlock_zero_of Nz N γdt c₀ Jvol n θ α g he (hi.elim ?_ ?_)
  · intro hi; left; rcases i with (k | j) | j
    · exact fun hk ↦ hi (hk ▸ rfl)
    · exact twoSidedInteriorNode_ne_zero hN j
    · exact twoSidedInteriorNode_ne_zero hN j
  · intro hc; right; left; rw [twoSidedCondNode_snd_of_lt hc]; exact zero_ne_last_of_two_le hN
/-- In a super-diagonal block (`e.1 + 1 = e'.1`) of `twoSidedB`, entries outside row `ρ_N` and
columns `0, 1` vanish. -/
theorem twoSidedB_supBlock_eq_zero {e e' : Fin Nz} (he : e.1 + 1 = e'.1)
    (i : TwoSidedLocalIdx N) (c : Fin 4) (hi : i ≠ Sum.inl (Sum.inl (Fin.last N)) ∨ 2 ≤ c.1) :
    twoSidedB Nz hN γdt c₀ Jvol n θ α g (e, i) (e', c) = 0 := by
  rw [twoSidedB_apply]
  refine columnSystemMatrix_supBlock_zero_of Nz N γdt c₀ Jvol n θ α g he (hi.elim ?_ ?_)
  · intro hi; left; rcases i with (k | j) | j
    · exact fun hk ↦ hi (hk ▸ rfl)
    · exact twoSidedInteriorNode_ne_last hN j
    · exact twoSidedInteriorNode_ne_last hN j
  · intro hc; right; left; rw [twoSidedCondNode_snd_of_ge hc]
    exact (zero_ne_last_of_two_le hN).symm
/-- All non-adjacent element blocks (`|e - e'| > 1`) of `twoSidedD` vanish. -/
theorem twoSidedD_offDiag_eq_zero {e e' : Fin Nz} (hne : e ≠ e') (hsub : e.1 ≠ e'.1 + 1)
    (hsup : e.1 + 1 ≠ e'.1) (r c : Fin 4) :
    twoSidedD Nz hN γdt c₀ Jvol n θ α g (e, r) (e', c) = 0 :=
  columnSystemMatrix_offDiag_eq_zero Nz N γdt c₀ Jvol n θ α g hne hsub hsup _ _
/-- Sub-diagonal `4 × 4` block sparsity of `twoSidedD` (`e.1 = e'.1 + 1`): only rows `0, 1` and
columns `2, 3` can be nonzero. -/
theorem twoSidedD_subBlock_eq_zero {e e' : Fin Nz} (he : e.1 = e'.1 + 1)
    (r c : Fin 4) (hrc : 2 ≤ r.1 ∨ c.1 < 2) :
    twoSidedD Nz hN γdt c₀ Jvol n θ α g (e, r) (e', c) = 0 := by
  rw [twoSidedD_apply]
  refine columnSystemMatrix_subBlock_zero_of Nz N γdt c₀ Jvol n θ α g he (hrc.elim ?_ ?_)
  · intro hr; left; rw [twoSidedCondNode_snd_of_ge hr]; exact (zero_ne_last_of_two_le hN).symm
  · intro hc; right; left; rw [twoSidedCondNode_snd_of_lt hc]; exact zero_ne_last_of_two_le hN
/-- Super-diagonal `4 × 4` block sparsity of `twoSidedD` (`e.1 + 1 = e'.1`): only rows `2, 3` and
columns `0, 1` can be nonzero. -/
theorem twoSidedD_supBlock_eq_zero {e e' : Fin Nz} (he : e.1 + 1 = e'.1)
    (r c : Fin 4) (hrc : r.1 < 2 ∨ 2 ≤ c.1) :
    twoSidedD Nz hN γdt c₀ Jvol n θ α g (e, r) (e', c) = 0 := by
  rw [twoSidedD_apply]
  refine columnSystemMatrix_supBlock_zero_of Nz N γdt c₀ Jvol n θ α g he (hrc.elim ?_ ?_)
  · intro hr; left; rw [twoSidedCondNode_snd_of_lt hr]; exact zero_ne_last_of_two_le hN
  · intro hc; right; left; rw [twoSidedCondNode_snd_of_ge hc]
    exact (zero_ne_last_of_two_le hN).symm
private lemma twoSidedElemA_boundaryDensityCol (e : Fin Nz)
    {k : Fin (N + 1)} (hk : k = 0 ∨ k = Fin.last N) (i : TwoSidedLocalIdx N) :
    twoSidedElemA Nz hN γdt c₀ Jvol n θ α g e i (Sum.inl (Sum.inl k)) =
      if i = Sum.inl (Sum.inl k) then γdt⁻¹ else 0 := by
  rcases i with (m | j) | j
  · simp [twoSidedElemA_apply, elemSystemMatrix_apply, jacBlockDiagSub_00]
  · simp [twoSidedElemA_apply, elemSystemMatrix_apply, jacBlockDiagSub_10]
  · have hne : twoSidedInteriorNode hN j ≠ k :=
      hk.elim (fun h ↦ h ▸ twoSidedInteriorNode_ne_zero hN j)
        (fun h ↦ h ▸ twoSidedInteriorNode_ne_last hN j)
    simp [twoSidedElemA_apply, elemSystemMatrix_apply, jacBlockDiagSub_20,
      Matrix.diagonal_apply_ne _ hne]
private lemma twoSidedElemA_inv_boundaryDensityCol (e : Fin Nz)
    (hAe : IsUnit (twoSidedElemA Nz hN γdt c₀ Jvol n θ α g e))
    {k : Fin (N + 1)} (hk : k = 0 ∨ k = Fin.last N) (i : TwoSidedLocalIdx N) :
    (twoSidedElemA Nz hN γdt c₀ Jvol n θ α g e)⁻¹ i (Sum.inl (Sum.inl k)) =
      if i = Sum.inl (Sum.inl k) then γdt else 0 := by
  let M := twoSidedElemA Nz hN γdt c₀ Jvol n θ α g e
  let uk : TwoSidedLocalIdx N := Sum.inl (Sum.inl k)
  have hcol : ∀ row, M row uk = if row = uk then γdt⁻¹ else 0 :=
    twoSidedElemA_boundaryDensityCol Nz hN γdt c₀ Jvol n θ α g e hk
  have hmul_single : ∀ v : ℝ, M *ᵥ Pi.single uk v = Pi.single uk (γdt⁻¹ * v) := fun v ↦
    funext fun row ↦ by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single uk]
      · simp only [Pi.single_apply, ↓reduceIte, hcol row]; split_ifs <;> ring
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · exact fun huk ↦ absurd (Finset.mem_univ uk) huk
  have hγ : γdt ≠ 0 := fun hγ0 ↦ by
    have h0 : M *ᵥ Pi.single uk (1 : ℝ) = 0 := by
      rw [hmul_single 1, hγ0, inv_zero, zero_mul, Pi.single_zero]
    simpa using congrFun (Matrix.mulVec_injective_of_isUnit hAe
      (h0.trans (Matrix.mulVec_zero M).symm)) uk
  have hMγ : M *ᵥ Pi.single uk γdt = Pi.single uk 1 := by rw [hmul_single γdt, inv_mul_cancel₀ hγ]
  have hi := congrFun (show M⁻¹ *ᵥ Pi.single uk 1 = Pi.single uk γdt by
    rw [← hMγ, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((M.isUnit_iff_isUnit_det).mp hAe),
      Matrix.one_mulVec]) i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single uk] at hi
  · simpa [Pi.single_apply, uk] using hi
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · exact fun huk ↦ absurd (Finset.mem_univ uk) huk

private lemma twoSidedTriple_eq_zero_of_boundaryCol (e e' : Fin Nz) (r c : Fin 4)
    {k : Fin (N + 1)} (hk : k = 0 ∨ k = Fin.last N)
    (hB_other : ∀ j, j ≠ Sum.inl (Sum.inl k) →
      twoSidedB Nz hN γdt c₀ Jvol n θ α g (e, j) (e', c) = 0)
    (hCB_zero : twoSidedC Nz hN γdt c₀ Jvol n θ α g (e, r) (e, Sum.inl (Sum.inl k)) = 0 ∨
      twoSidedB Nz hN γdt c₀ Jvol n θ α g (e, Sum.inl (Sum.inl k)) (e', c) = 0) :
    (twoSidedC Nz hN γdt c₀ Jvol n θ α g * (twoSidedA Nz hN γdt c₀ Jvol n θ α g)⁻¹ *
      twoSidedB Nz hN γdt c₀ Jvol n θ α g) (e, r) (e', c) = 0 := by
  rw [elemBlockDiag_tripleMul_of_left_blockDiag
    (fun h ↦ twoSidedA_offDiag_eq_zero Nz hN γdt c₀ Jvol n θ α g h)
    (fun h ↦ twoSidedC_offDiag_eq_zero Nz hN γdt c₀ Jvol n θ α g h)]
  by_cases hA : IsUnit (twoSidedA Nz hN γdt c₀ Jvol n θ α g)
  · have hAe : IsUnit (twoSidedElemA Nz hN γdt c₀ Jvol n θ α g e) :=
      (elemBlockDiag_isUnit_iff
        (fun h ↦ twoSidedA_offDiag_eq_zero Nz hN γdt c₀ Jvol n θ α g h)).mp hA e
    have hinv : ∀ i j, (twoSidedA Nz hN γdt c₀ Jvol n θ α g)⁻¹ (e, i) (e, j) =
        (twoSidedElemA Nz hN γdt c₀ Jvol n θ α g e)⁻¹ i j :=
      elemBlockDiag_inv_diag_eq
        (fun h ↦ twoSidedA_offDiag_eq_zero Nz hN γdt c₀ Jvol n θ α g h) hA e
    simp only [Matrix.mul_apply, Matrix.of_apply, hinv]
    rw [Finset.sum_eq_single (Sum.inl (Sum.inl k))]
    · rw [Finset.sum_eq_single (Sum.inl (Sum.inl k))]
      · rcases hCB_zero with hC0 | hB0 <;> [simp [hC0]; simp [hB0]]
      · intro i _ hi
        rw [twoSidedElemA_inv_boundaryDensityCol Nz hN γdt c₀ Jvol n θ α g e hAe hk i]; simp [hi]
      · exact fun h0 ↦ absurd (Finset.mem_univ _) h0
    · intro j _ hj; simp [hB_other j hj]
    · exact fun h0 ↦ absurd (Finset.mem_univ _) h0
  · rw [Matrix.nonsing_inv_apply_not_isUnit _
      (mt ((twoSidedA Nz hN γdt c₀ Jvol n θ α g).isUnit_iff_isUnit_det).mpr hA)]
    simp [Matrix.mul_apply]

/-- **All non-adjacent element blocks (`|e - e'| > 1`) of `twoSidedSchur` vanish**. -/
theorem twoSidedSchur_offDiag_eq_zero {e e' : Fin Nz} (hne : e ≠ e') (hsub : e.1 ≠ e'.1 + 1)
    (hsup : e.1 + 1 ≠ e'.1) (r c : Fin 4) :
    twoSidedSchur Nz hN γdt c₀ Jvol n θ α g (e, r) (e', c) = 0 := by
  rw [twoSidedSchur_def, Matrix.sub_apply,
    twoSidedD_offDiag_eq_zero Nz hN γdt c₀ Jvol n θ α g hne hsub hsup,
    elemBlockDiag_tripleMul_of_left_blockDiag
      (fun h ↦ twoSidedA_offDiag_eq_zero Nz hN γdt c₀ Jvol n θ α g h)
      (fun h ↦ twoSidedC_offDiag_eq_zero Nz hN γdt c₀ Jvol n θ α g h)]
  have hB0 : (Matrix.of fun j c' ↦ twoSidedB Nz hN γdt c₀ Jvol n θ α g (e, j) (e', c')) = 0 := by
    ext j c'; exact twoSidedB_offDiag_eq_zero Nz hN γdt c₀ Jvol n θ α g hne hsub hsup j c'
  simp [hB0]

/-- **Sub-diagonal `2 × 2` subblock sparsity of `twoSidedSchur`** (`e.1 = e'.1 + 1`): rows `2, 3`
and columns `0, 1` vanish identically. -/
theorem twoSidedSchur_subBlock_eq_zero {e e' : Fin Nz} (he : e.1 = e'.1 + 1)
    (r c : Fin 4) (hrc : 2 ≤ r.1 ∨ c.1 < 2) :
    twoSidedSchur Nz hN γdt c₀ Jvol n θ α g (e, r) (e', c) = 0 := by
  rw [twoSidedSchur_def, Matrix.sub_apply,
    twoSidedD_subBlock_eq_zero Nz hN γdt c₀ Jvol n θ α g he r c hrc,
    twoSidedTriple_eq_zero_of_boundaryCol Nz hN γdt c₀ Jvol n θ α g e e' r c (Or.inl rfl)
      (fun j hj ↦ twoSidedB_subBlock_eq_zero Nz hN γdt c₀ Jvol n θ α g he j c (Or.inl hj)),
    sub_zero]
  rcases hrc with hr | hc
  · left; have hN0 := (zero_ne_last_of_two_le hN).symm
    fin_cases r <;> (dsimp at hr ⊢; first | omega |
      simp [twoSidedC_apply, twoSidedCondNode_def, elemSystemMatrix_apply,
        jacBlockDiagSub_10, jacBlockDiagSub_20, Matrix.diagonal_apply_ne _ hN0])
  · exact Or.inr (twoSidedB_subBlock_eq_zero Nz hN γdt c₀ Jvol n θ α g he _ c (Or.inr hc))

/-- **Super-diagonal `2 × 2` subblock sparsity of `twoSidedSchur`** (`e.1 + 1 = e'.1`): rows
`0, 1` and columns `2, 3` vanish identically. -/
theorem twoSidedSchur_supBlock_eq_zero {e e' : Fin Nz} (he : e.1 + 1 = e'.1)
    (r c : Fin 4) (hrc : r.1 < 2 ∨ 2 ≤ c.1) :
    twoSidedSchur Nz hN γdt c₀ Jvol n θ α g (e, r) (e', c) = 0 := by
  rw [twoSidedSchur_def, Matrix.sub_apply,
    twoSidedD_supBlock_eq_zero Nz hN γdt c₀ Jvol n θ α g he r c hrc,
    twoSidedTriple_eq_zero_of_boundaryCol Nz hN γdt c₀ Jvol n θ α g e e' r c (Or.inr rfl)
      (fun j hj ↦ twoSidedB_supBlock_eq_zero Nz hN γdt c₀ Jvol n θ α g he j c (Or.inl hj)),
    sub_zero]
  rcases hrc with hr | hc
  · left; have h0N := zero_ne_last_of_two_le hN
    fin_cases r <;> (dsimp at hr ⊢; first | omega |
      simp [twoSidedC_apply, twoSidedCondNode_def, elemSystemMatrix_apply,
        jacBlockDiagSub_10, jacBlockDiagSub_20, Matrix.diagonal_apply_ne _ h0N])
  · exact Or.inr (twoSidedB_supBlock_eq_zero Nz hN γdt c₀ Jvol n θ α g he _ c (Or.inr hc))

/-- **Bandwidth `(k_l, k_u) = (3, 3)` of `twoSidedSchur`** on the flattened `4 Nz × 4 Nz` system
indexed via `finProdFinEquiv`. -/
theorem twoSidedSchur_isBanded :
    ((twoSidedSchur Nz hN γdt c₀ Jvol n θ α g).reindex
      finProdFinEquiv finProdFinEquiv).IsBanded 3 3 := by
  rw [Matrix.isBanded_def]; intro i j hij
  obtain ⟨⟨e, r⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨e', c⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have hi_val : (finProdFinEquiv (e, r)).1 = r.1 + 4 * e.1 := rfl
  have hj_val : (finProdFinEquiv (e', c)).1 = c.1 + 4 * e'.1 := rfl
  have hr_lt : r.1 < 4 := r.2; have hc_lt : c.1 < 4 := c.2
  by_cases hee : e = e'
  · subst hee; omega
  · by_cases hsub : e.1 = e'.1 + 1
    · by_cases hrc : 2 ≤ r.1 ∨ c.1 < 2
      · exact twoSidedSchur_subBlock_eq_zero Nz hN γdt c₀ Jvol n θ α g hsub r c hrc
      · omega
    · by_cases hsup : e.1 + 1 = e'.1
      · by_cases hrc : r.1 < 2 ∨ 2 ≤ c.1
        · exact twoSidedSchur_supBlock_eq_zero Nz hN γdt c₀ Jvol n θ α g hsup r c hrc
        · omega
      · exact twoSidedSchur_offDiag_eq_zero Nz hN γdt c₀ Jvol n θ α g hee hsub hsup r c
end TwoSidedStructure
end TwoSidedCondensation

/-! ### 3. One-Sided Interface Condensation -/

section OneSidedCondensation

/-- Elemental local DOF index type for one-sided condensation: all three prognostic variables
`(ρ, ρθ, ρw̃)` retained on the `N` nodes `0 .. N - 1`. -/
abbrev OneSidedLocalIdx (N : ℕ) : Type := (Fin N ⊕ Fin N) ⊕ Fin N

/-- Condensed upper-edge `(variable, node)` lookup for one-sided condensation (`Fin 3`), ordered
verbatim as `(ρ_N, (ρw̃)_N, (ρθ)_N)` at `Fin.last N`. -/
def oneSidedCondNode (N : ℕ) (c : Fin 3) : Fin 3 × Fin (N + 1) :=
  match c with | 0 => (0, Fin.last N) | 1 => (2, Fin.last N) | 2 => (1, Fin.last N)
lemma oneSidedCondNode_def (N : ℕ) (c : Fin 3) : oneSidedCondNode N c =
    match c with | 0 => (0, Fin.last N) | 1 => (2, Fin.last N) | 2 => (1, Fin.last N) := by rfl
@[simp] lemma oneSidedCondNode_snd (N : ℕ) (c : Fin 3) :
    (oneSidedCondNode N c).2 = Fin.last N := by fin_cases c <;> rfl

/-- Elemental DOF partition for one-sided interface condensation, splitting
`Fin 3 × Fin (N + 1)` into `OneSidedLocalIdx N ⊕ Fin 3`. -/
def oneSidedElemEquiv (N : ℕ) : (Fin 3 × Fin (N + 1)) ≃ (OneSidedLocalIdx N ⊕ Fin 3) where
  toFun p :=
    if hk : p.2 = Fin.last N then Sum.inr (match p.1 with | 0 => 0 | 1 => 2 | 2 => 1)
    else let j : Fin N := ⟨p.2.1, by
        have := p.2.2; have : p.2.1 ≠ N := fun h ↦ hk (Fin.ext h); omega⟩
      match p.1 with
      | 0 => Sum.inl (Sum.inl (Sum.inl j)) | 1 => Sum.inl (Sum.inl (Sum.inr j))
      | 2 => Sum.inl (Sum.inr j)
  invFun s := match s with
    | Sum.inl (Sum.inl (Sum.inl j)) => (0, j.castSucc)
    | Sum.inl (Sum.inl (Sum.inr j)) => (1, j.castSucc)
    | Sum.inl (Sum.inr j) => (2, j.castSucc)
    | Sum.inr c => oneSidedCondNode N c
  left_inv := fun ⟨v, k⟩ ↦ by
    by_cases hk : k = Fin.last N
    · subst hk; fin_cases v <;> simp [oneSidedCondNode_def]
    · fin_cases v <;> simp [hk]
  right_inv := fun s ↦ by
    rcases s with ((j | j) | j) | c
    · simp [(Fin.castSucc_lt_last j).ne]
    · simp [(Fin.castSucc_lt_last j).ne]
    · simp [(Fin.castSucc_lt_last j).ne]
    · fin_cases c <;> simp [oneSidedCondNode_def]

@[simp, grind =] lemma oneSidedElemEquiv_symm_inl_rho (N : ℕ) (j : Fin N) :
    (oneSidedElemEquiv N).symm (Sum.inl (Sum.inl (Sum.inl j))) = (0, j.castSucc) := by rfl
@[simp, grind =] lemma oneSidedElemEquiv_symm_inl_theta (N : ℕ) (j : Fin N) :
    (oneSidedElemEquiv N).symm (Sum.inl (Sum.inl (Sum.inr j))) = (1, j.castSucc) := by rfl
@[simp, grind =] lemma oneSidedElemEquiv_symm_inl_mom (N : ℕ) (j : Fin N) :
    (oneSidedElemEquiv N).symm (Sum.inl (Sum.inr j)) = (2, j.castSucc) := by rfl
@[simp, grind =] lemma oneSidedElemEquiv_symm_inr (N : ℕ) (c : Fin 3) :
    (oneSidedElemEquiv N).symm (Sum.inr c) = oneSidedCondNode N c := by rfl

/-- Global column permutation for one-sided interface condensation, grouping
`Fin Nz × OneSidedLocalIdx N` ahead of `Fin Nz × Fin 3`. -/
def oneSidedCondensationEquiv (Nz N : ℕ) :
    (Fin Nz × Fin 3 × Fin (N + 1)) ≃ ((Fin Nz × OneSidedLocalIdx N) ⊕ (Fin Nz × Fin 3)) :=
  (Equiv.prodCongr (Equiv.refl (Fin Nz)) (oneSidedElemEquiv N)).trans
    (Equiv.prodSumDistrib (Fin Nz) (OneSidedLocalIdx N) (Fin 3))
@[simp, grind =] lemma oneSidedCondensationEquiv_symm_inl (Nz N : ℕ)
    (e : Fin Nz) (i : OneSidedLocalIdx N) :
    (oneSidedCondensationEquiv Nz N).symm (Sum.inl (e, i)) =
      (e, (oneSidedElemEquiv N).symm (Sum.inl i)) := by rfl
@[simp, grind =] lemma oneSidedCondensationEquiv_symm_inr (Nz N : ℕ) (e : Fin Nz) (c : Fin 3) :
    (oneSidedCondensationEquiv Nz N).symm (Sum.inr (e, c)) = (e, oneSidedCondNode N c) := by rfl

section OneSidedBlocks
variable (Nz N : ℕ) (γdt c₀ : ℝ) (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ)

/-- Global local-local block `𝒜` under one-sided condensation. -/
noncomputable def oneSidedA :
    Matrix (Fin Nz × OneSidedLocalIdx N) (Fin Nz × OneSidedLocalIdx N) ℝ :=
  Matrix.of fun (e, i) (e', j) ↦ columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
    (e, (oneSidedElemEquiv N).symm (Sum.inl i)) (e', (oneSidedElemEquiv N).symm (Sum.inl j))
/-- Global local-edge coupling block `ℬ` under one-sided condensation. -/
noncomputable def oneSidedB : Matrix (Fin Nz × OneSidedLocalIdx N) (Fin Nz × Fin 3) ℝ :=
  Matrix.of fun (e, i) (e', c) ↦ columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
    (e, (oneSidedElemEquiv N).symm (Sum.inl i)) (e', oneSidedCondNode N c)
/-- Global edge-local coupling block `𝒞` under one-sided condensation. -/
noncomputable def oneSidedC : Matrix (Fin Nz × Fin 3) (Fin Nz × OneSidedLocalIdx N) ℝ :=
  Matrix.of fun (e, r) (e', j) ↦ columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
    (e, oneSidedCondNode N r) (e', (oneSidedElemEquiv N).symm (Sum.inl j))
/-- Global raw edge-edge block `𝒟` under one-sided condensation. -/
noncomputable def oneSidedD : Matrix (Fin Nz × Fin 3) (Fin Nz × Fin 3) ℝ :=
  Matrix.of fun (e, r) (e', c) ↦ columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
    (e, oneSidedCondNode N r) (e', oneSidedCondNode N c)
/-- Global `3 Nz × 3 Nz` Schur complement `𝒮 = 𝒟 - 𝒞 𝒜⁻¹ ℬ` under one-sided condensation. -/
noncomputable def oneSidedSchur : Matrix (Fin Nz × Fin 3) (Fin Nz × Fin 3) ℝ :=
  oneSidedD Nz N γdt c₀ Jvol n θ α g -
    oneSidedC Nz N γdt c₀ Jvol n θ α g * (oneSidedA Nz N γdt c₀ Jvol n θ α g)⁻¹ *
      oneSidedB Nz N γdt c₀ Jvol n θ α g

lemma oneSidedA_apply (e e' : Fin Nz) (i j : OneSidedLocalIdx N) :
    oneSidedA Nz N γdt c₀ Jvol n θ α g (e, i) (e', j) =
      columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
        (e, (oneSidedElemEquiv N).symm (Sum.inl i))
        (e', (oneSidedElemEquiv N).symm (Sum.inl j)) := by rfl
lemma oneSidedB_apply (e e' : Fin Nz) (i : OneSidedLocalIdx N) (c : Fin 3) :
    oneSidedB Nz N γdt c₀ Jvol n θ α g (e, i) (e', c) =
      columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
        (e, (oneSidedElemEquiv N).symm (Sum.inl i)) (e', oneSidedCondNode N c) := by rfl
lemma oneSidedC_apply (e e' : Fin Nz) (r : Fin 3) (j : OneSidedLocalIdx N) :
    oneSidedC Nz N γdt c₀ Jvol n θ α g (e, r) (e', j) =
      columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
        (e, oneSidedCondNode N r) (e', (oneSidedElemEquiv N).symm (Sum.inl j)) := by rfl
lemma oneSidedD_apply (e e' : Fin Nz) (r c : Fin 3) :
    oneSidedD Nz N γdt c₀ Jvol n θ α g (e, r) (e', c) =
      columnSystemMatrix Nz N γdt c₀ Jvol n θ α g
        (e, oneSidedCondNode N r) (e', oneSidedCondNode N c) := by rfl
lemma oneSidedSchur_def : oneSidedSchur Nz N γdt c₀ Jvol n θ α g =
    oneSidedD Nz N γdt c₀ Jvol n θ α g -
      oneSidedC Nz N γdt c₀ Jvol n θ α g * (oneSidedA Nz N γdt c₀ Jvol n θ α g)⁻¹ *
        oneSidedB Nz N γdt c₀ Jvol n θ α g := by rfl

/-- **`2 × 2` global partition of `columnSystemMatrix` under one-sided condensation**. -/
theorem columnSystemMatrix_reindex_oneSided :
    (columnSystemMatrix Nz N γdt c₀ Jvol n θ α g).reindex
        (oneSidedCondensationEquiv Nz N) (oneSidedCondensationEquiv Nz N) =
      Matrix.fromBlocks
        (oneSidedA Nz N γdt c₀ Jvol n θ α g) (oneSidedB Nz N γdt c₀ Jvol n θ α g)
        (oneSidedC Nz N γdt c₀ Jvol n θ α g) (oneSidedD Nz N γdt c₀ Jvol n θ α g) := by
  ext (⟨e, i⟩ | ⟨e, r⟩) (⟨e', j⟩ | ⟨e', c⟩) <;> rfl

private lemma oneSidedLocal_snd_ne_last {M : ℕ} (i : OneSidedLocalIdx M) :
    ((oneSidedElemEquiv M).symm (Sum.inl i)).2 ≠ Fin.last M := by
  rcases i with (j | j) | j <;> exact (Fin.castSucc_lt_last j).ne

/-- **`oneSidedA` is element-block-diagonal** (`e ≠ e'` blocks vanish). -/
theorem oneSidedA_offDiag_eq_zero {e e' : Fin Nz} (hne : e ≠ e') (i j : OneSidedLocalIdx N) :
    oneSidedA Nz N γdt c₀ Jvol n θ α g (e, i) (e', j) = 0 := by
  rw [oneSidedA_apply]
  by_cases hsub : e.1 = e'.1 + 1
  · exact columnSystemMatrix_subBlock_zero_of Nz N γdt c₀ Jvol n θ α g hsub
      (Or.inr (Or.inl (oneSidedLocal_snd_ne_last j)))
  · by_cases hsup : e.1 + 1 = e'.1
    · exact columnSystemMatrix_supBlock_zero_of Nz N γdt c₀ Jvol n θ α g hsup
        (Or.inl (oneSidedLocal_snd_ne_last i))
    · exact columnSystemMatrix_offDiag_eq_zero Nz N γdt c₀ Jvol n θ α g hne hsub hsup _ _

/-- Elemental retained diagonal block `𝒜_e` of `oneSidedA`. -/
noncomputable def oneSidedElemA (e : Fin Nz) :
    Matrix (OneSidedLocalIdx N) (OneSidedLocalIdx N) ℝ :=
  Matrix.of fun i j ↦ oneSidedA Nz N γdt c₀ Jvol n θ α g (e, i) (e, j)
end OneSidedBlocks

/-- Uniform `N × N` `(1, 1)` block of `oneSidedElemA`. -/
noncomputable def oneSidedA11 (N : ℕ) (γdt : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  γdt⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)
/-- Uniform `N × N` `(1, 2)` block of `oneSidedElemA` (retains node-`0` LMARS corner). -/
noncomputable def oneSidedA12 (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ elemA12 Nz N c₀ Jvol n α e i.castSucc j.castSucc
/-- Uniform `N × N` `(1, 3)` block of `oneSidedElemA`. -/
noncomputable def oneSidedA13 (Nz N : ℕ) (Jvol n : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ elemA13 Nz N Jvol n e i.castSucc j.castSucc
/-- Uniform `N × N` `(2, 2)` block of `oneSidedElemA`. -/
noncomputable def oneSidedA22 (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ elemA22 Nz N γdt c₀ Jvol n θ α e i.castSucc j.castSucc
/-- Uniform `N × N` `(2, 3)` block of `oneSidedElemA`. -/
noncomputable def oneSidedA23 (Nz N : ℕ) (Jvol n θ : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ elemA23 Nz N Jvol n θ e i.castSucc j.castSucc
/-- Uniform `N × N` `(3, 1)` block of `oneSidedElemA`. -/
def oneSidedA31 (Nz N : ℕ) (g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ elemA31 Nz N g e i.castSucc j.castSucc
/-- Uniform `N × N` `(3, 2)` block of `oneSidedElemA`. -/
noncomputable def oneSidedA32 (Nz N : ℕ) (Jvol n α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ elemA32 Nz N Jvol n α e i.castSucc j.castSucc
/-- Uniform `N × N` `(3, 3)` block of `oneSidedElemA`. -/
noncomputable def oneSidedA33 (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ elemA33 Nz N γdt c₀ Jvol n e i.castSucc j.castSucc

section OneSidedStructure
variable (Nz N : ℕ) (γdt c₀ : ℝ) (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ)

/-- **Uniform `3 × 3` block decomposition of `oneSidedElemA`**. -/
theorem oneSidedElemA_eq_fromBlocks3 (e : Fin Nz) :
    oneSidedElemA Nz N γdt c₀ Jvol n θ α g e =
      Matrix.fromBlocks3
        (oneSidedA11 N γdt) (oneSidedA12 Nz N c₀ Jvol n α e) (oneSidedA13 Nz N Jvol n e)
        0 (oneSidedA22 Nz N γdt c₀ Jvol n θ α e) (oneSidedA23 Nz N Jvol n θ e)
        (oneSidedA31 Nz N g e) (oneSidedA32 Nz N Jvol n α e)
        (oneSidedA33 Nz N γdt c₀ Jvol n e) := by
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [oneSidedElemA, oneSidedA_apply, elemSystemMatrix_apply, jacBlockDiagSub_00,
      jacBlockDiagSub_01, jacBlockDiagSub_02, jacBlockDiagSub_10, jacBlockDiagSub_11,
      jacBlockDiagSub_12, jacBlockDiagSub_20, jacBlockDiagSub_21, jacBlockDiagSub_22, oneSidedA11,
      oneSidedA12, oneSidedA13, oneSidedA22, oneSidedA23, oneSidedA31, oneSidedA32, oneSidedA33,
      elemA12_def, elemA13_def, elemA22_def, elemA23_def, elemA31_def, elemA32_def, elemA33_def,
      Matrix.one_apply]

/-- `oneSidedA12` is diagonal. -/
theorem oneSidedA12_isDiag (Jvol n α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    (oneSidedA12 Nz N c₀ Jvol n α e).IsDiag := fun _ _ hij ↦
  elemA12_isDiag Nz N c₀ Jvol n α e (Fin.castSucc_injective N |>.ne hij)

/-- Every entry of `oneSidedA12` outside `(0, 0)` vanishes (only the node-`0` corner remains). -/
theorem oneSidedA12_eq_zero_of_ne_zero (Jvol n α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz)
    {i j : Fin N} (hij : i.1 ≠ 0 ∨ j.1 ≠ 0) :
    oneSidedA12 Nz N c₀ Jvol n α e i j = 0 := by
  by_cases h : i = j
  · subst h
    exact elemA12_diag_eq_zero_of_interior_node Nz N c₀ Jvol n α e
      (fun h0 ↦ (hij.elim id id) (congrArg Fin.val h0)) (Fin.castSucc_lt_last i).ne
  · exact oneSidedA12_isDiag Nz N c₀ Jvol n α e h

/-- In the bottom element (`e.1 = 0`, `1 ≤ N`), `oneSidedA12` vanishes identically. -/
theorem oneSidedA12_wallBottom_eq_zero {Nz N : ℕ} (hN : 1 ≤ N) (c₀ : ℝ)
    (Jvol n θ α : Fin Nz → Fin (N + 1) → ℝ) {e : Fin Nz} (he : e.1 = 0) :
    oneSidedA12 Nz N c₀ Jvol n α e = 0 := by
  ext i j
  by_cases hij : i.1 = 0 ∧ j.1 = 0
  · have hi : i.castSucc = 0 := Fin.ext hij.1; have hj : j.castSucc = 0 := Fin.ext hij.2
    simpa [oneSidedA12, hi, hj] using elemA12_wallBottom_eq_zero hN c₀ Jvol n θ α he
  · exact oneSidedA12_eq_zero_of_ne_zero Nz N c₀ Jvol n α e (by omega)

/-- Elemental `N × N` local Schur complement `𝒮_e` of `oneSidedElemA`. -/
noncomputable def oneSidedLocalSchur (e : Fin Nz) : Matrix (Fin N) (Fin N) ℝ :=
  upperTriLocalSchur
    (oneSidedA11 N γdt) (oneSidedA12 Nz N c₀ Jvol n α e) (oneSidedA13 Nz N Jvol n e)
    (oneSidedA22 Nz N γdt c₀ Jvol n θ α e) (oneSidedA23 Nz N Jvol n θ e)
    (oneSidedA31 Nz N g e) (oneSidedA32 Nz N Jvol n α e) (oneSidedA33 Nz N γdt c₀ Jvol n e)
lemma oneSidedLocalSchur_def (e : Fin Nz) : oneSidedLocalSchur Nz N γdt c₀ Jvol n θ α g e =
    upperTriLocalSchur
      (oneSidedA11 N γdt) (oneSidedA12 Nz N c₀ Jvol n α e) (oneSidedA13 Nz N Jvol n e)
      (oneSidedA22 Nz N γdt c₀ Jvol n θ α e) (oneSidedA23 Nz N Jvol n θ e)
      (oneSidedA31 Nz N g e) (oneSidedA32 Nz N Jvol n α e)
      (oneSidedA33 Nz N γdt c₀ Jvol n e) := by rfl

/-- `oneSidedElemA` is invertible iff `oneSidedLocalSchur` is invertible when `γdt ≠ 0` and
all diagonal entries of `oneSidedA22` are nonzero. -/
theorem oneSidedElemA_isUnit_iff_localSchur {γdt : ℝ} (hγ : γdt ≠ 0) (e : Fin Nz)
    (h22 : ∀ i : Fin N, oneSidedA22 Nz N γdt c₀ Jvol n θ α e i i ≠ 0) :
    IsUnit (oneSidedElemA Nz N γdt c₀ Jvol n θ α g e) ↔
      IsUnit (oneSidedLocalSchur Nz N γdt c₀ Jvol n θ α g e) := by
  have h11 : IsUnit (oneSidedA11 N γdt) :=
    isUnit_iff_exists_inv.mpr ⟨γdt • (1 : Matrix (Fin N) (Fin N) ℝ), by
      rw [oneSidedA11, smul_mul_smul_comm, inv_mul_cancel₀ hγ, one_smul, Matrix.one_mul]⟩
  have h22_diag : oneSidedA22 Nz N γdt c₀ Jvol n θ α e =
      Matrix.diagonal fun i ↦ oneSidedA22 Nz N γdt c₀ Jvol n θ α e i i := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [oneSidedA22, elemA22_isDiag Nz N γdt c₀ Jvol n θ α e
        ((Fin.castSucc_injective N).ne hij), Matrix.diagonal_apply_ne _ hij]
  have h22_unit : IsUnit (oneSidedA22 Nz N γdt c₀ Jvol n θ α e) := by
    rw [h22_diag, Matrix.isUnit_diagonal]
    exact Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (h22 i)
  rw [oneSidedElemA_eq_fromBlocks3, isUnit_fromBlocks3_upperTri21_iff h11 h22_unit,
    ← oneSidedLocalSchur_def]

/-- Global invertibility criterion for `oneSidedA` via elemental `oneSidedLocalSchur`. -/
theorem oneSidedA_isUnit_iff {γdt : ℝ} (hγ : γdt ≠ 0)
    (h22 : ∀ e i, oneSidedA22 Nz N γdt c₀ Jvol n θ α e i i ≠ 0) :
    IsUnit (oneSidedA Nz N γdt c₀ Jvol n θ α g) ↔
      ∀ e : Fin Nz, IsUnit (oneSidedLocalSchur Nz N γdt c₀ Jvol n θ α g e) := by
  rw [elemBlockDiag_isUnit_iff (fun hne ↦ oneSidedA_offDiag_eq_zero Nz N γdt c₀ Jvol n θ α g hne)]
  exact forall_congr' fun e ↦
    oneSidedElemA_isUnit_iff_localSchur Nz N c₀ Jvol n θ α g hγ e (h22 e)

/-- **`oneSidedD` is strictly element-block-diagonal for `1 ≤ N`**: raw `𝒟` has no off-diagonal
blocks at all. -/
theorem oneSidedD_offDiag_eq_zero {Nz N : ℕ} (hN : 1 ≤ N) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) {e e' : Fin Nz} (hne : e ≠ e') (r c : Fin 3) :
    oneSidedD Nz N γdt c₀ Jvol n θ α g (e, r) (e', c) = 0 := by
  have hN0 : (Fin.last N : Fin (N + 1)) ≠ 0 := fun h ↦ by
    have : N = 0 := congrArg Fin.val h; omega
  rw [oneSidedD_apply]
  by_cases hsub : e.1 = e'.1 + 1
  · exact columnSystemMatrix_subBlock_zero_of Nz N γdt c₀ Jvol n θ α g hsub
      (Or.inl (by rw [oneSidedCondNode_snd]; exact hN0))
  · by_cases hsup : e.1 + 1 = e'.1
    · exact columnSystemMatrix_supBlock_zero_of Nz N γdt c₀ Jvol n θ α g hsup
        (Or.inr (Or.inl (by rw [oneSidedCondNode_snd]; exact hN0)))
    · exact columnSystemMatrix_offDiag_eq_zero Nz N γdt c₀ Jvol n θ α g hne hsub hsup _ _

/-- The `(2, 0)` (1-indexed `(3, 1)`) entry of each diagonal block of `oneSidedD` vanishes. -/
theorem oneSidedD_diag_two_zero (e : Fin Nz) :
    oneSidedD Nz N γdt c₀ Jvol n θ α g (e, 2) (e, 0) = 0 := by
  simp [oneSidedD_apply, oneSidedCondNode_def, elemSystemMatrix_apply, jacBlockDiagSub_10]
/-- The `(0, 2)` (1-indexed `(1, 3)`) entry of each diagonal block of `oneSidedD` equals the
node-`N` LMARS corner entry of `elemA12`. -/
theorem oneSidedD_diag_zero_two (e : Fin Nz) :
    oneSidedD Nz N γdt c₀ Jvol n θ α g (e, 0) (e, 2) =
      elemA12 Nz N c₀ Jvol n α e (Fin.last N) (Fin.last N) := by
  simp [oneSidedD_apply, oneSidedCondNode_def, elemSystemMatrix_apply, jacBlockDiagSub_01,
    elemA12_def]
/-- **Vanishing of the `ρ_N` column of `oneSidedB`**: density enters momentum only pointwise, so
the column of `ℬ` associated with `ρ_N` vanishes identically. -/
theorem oneSidedB_densityCol_eq_zero (p : Fin Nz × OneSidedLocalIdx N) (e' : Fin Nz) :
    oneSidedB Nz N γdt c₀ Jvol n θ α g p (e', 0) = 0 := by
  rcases p with ⟨e, i⟩; rw [oneSidedB_apply]
  by_cases hee : e = e'
  · subst hee; rcases i with (j | j) | j <;>
      simp [oneSidedCondNode_def, elemSystemMatrix_apply, jacBlockDiagSub_00, jacBlockDiagSub_10,
        jacBlockDiagSub_20, (Fin.castSucc_lt_last j).ne]
  · by_cases hsub : e.1 = e'.1 + 1
    · exact columnSystemMatrix_subBlock_zero_of Nz N γdt c₀ Jvol n θ α g hsub
        (Or.inr (Or.inr rfl))
    · by_cases hsup : e.1 + 1 = e'.1
      · exact columnSystemMatrix_supBlock_zero_of Nz N γdt c₀ Jvol n θ α g hsup
          (Or.inr (Or.inr rfl))
      · exact columnSystemMatrix_offDiag_eq_zero Nz N γdt c₀ Jvol n θ α g hee hsub hsup _ _
/-- `oneSidedB` vanishes unless `e = e'` or `e.1 = e'.1 + 1`. -/
theorem oneSidedB_offDiag_eq_zero {e e' : Fin Nz} (hne : e ≠ e') (hsub : e.1 ≠ e'.1 + 1)
    (i : OneSidedLocalIdx N) (c : Fin 3) :
    oneSidedB Nz N γdt c₀ Jvol n θ α g (e, i) (e', c) = 0 := by
  rw [oneSidedB_apply]
  by_cases hsup : e.1 + 1 = e'.1
  · exact columnSystemMatrix_supBlock_zero_of Nz N γdt c₀ Jvol n θ α g hsup
      (Or.inl (oneSidedLocal_snd_ne_last i))
  · exact columnSystemMatrix_offDiag_eq_zero Nz N γdt c₀ Jvol n θ α g hne hsub hsup _ _
/-- `oneSidedC` vanishes unless `e = e'` or `e.1 + 1 = e'.1`. -/
theorem oneSidedC_offDiag_eq_zero {e e' : Fin Nz} (hne : e ≠ e') (hsup : e.1 + 1 ≠ e'.1)
    (r : Fin 3) (j : OneSidedLocalIdx N) :
    oneSidedC Nz N γdt c₀ Jvol n θ α g (e, r) (e', j) = 0 := by
  rw [oneSidedC_apply]
  by_cases hsub : e.1 = e'.1 + 1
  · exact columnSystemMatrix_subBlock_zero_of Nz N γdt c₀ Jvol n θ α g hsub
      (Or.inr (Or.inl (oneSidedLocal_snd_ne_last j)))
  · exact columnSystemMatrix_offDiag_eq_zero Nz N γdt c₀ Jvol n θ α g hne hsub hsup _ _
/-- **Block-tridiagonal structure of `oneSidedSchur` (`|e - e'| > 1` vanishes)**, induced
entirely by `-𝒞 𝒜⁻¹ ℬ`. -/
theorem oneSidedSchur_offDiag_eq_zero {Nz N : ℕ} (hN : 1 ≤ N) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) {e e' : Fin Nz}
    (hne : e ≠ e') (hsub : e.1 ≠ e'.1 + 1) (hsup : e.1 + 1 ≠ e'.1) (r c : Fin 3) :
    oneSidedSchur Nz N γdt c₀ Jvol n θ α g (e, r) (e', c) = 0 := by
  rw [oneSidedSchur_def, Matrix.sub_apply, oneSidedD_offDiag_eq_zero hN γdt c₀ Jvol n θ α g hne,
    elemBlockDiag_tripleMul_apply (fun h ↦ oneSidedA_offDiag_eq_zero Nz N γdt c₀ Jvol n θ α g h),
    sub_eq_zero, eq_comm]
  refine Finset.sum_eq_zero fun e₁ _ ↦ ?_
  by_cases hC : e ≠ e₁ ∧ e.1 + 1 ≠ e₁.1
  · have hC0 : (Matrix.of fun r' i ↦ oneSidedC Nz N γdt c₀ Jvol n θ α g (e, r') (e₁, i)) = 0 := by
      ext r' i; exact oneSidedC_offDiag_eq_zero Nz N γdt c₀ Jvol n θ α g hC.1 hC.2 r' i
    simp [hC0]
  · have hB : e₁ ≠ e' ∧ e₁.1 ≠ e'.1 + 1 :=
      ⟨fun h ↦ by subst h; exact hC ⟨hne, hsup⟩,
       fun h ↦ hC ⟨fun he1 ↦ by subst he1; exact hsub h, fun he1 ↦ hne (Fin.ext (by omega))⟩⟩
    have hB0 : (Matrix.of fun j c' ↦
        oneSidedB Nz N γdt c₀ Jvol n θ α g (e₁, j) (e', c')) = 0 := by
      ext j c'; exact oneSidedB_offDiag_eq_zero Nz N γdt c₀ Jvol n θ α g hB.1 hB.2 j c'
    simp [hB0]
/-- **Coincidence of the `ρ_N` column of `oneSidedSchur` with `oneSidedD`**. -/
theorem oneSidedSchur_densityCol_eq_D (q : Fin Nz × Fin 3) (e' : Fin Nz) :
    oneSidedSchur Nz N γdt c₀ Jvol n θ α g q (e', 0) =
      oneSidedD Nz N γdt c₀ Jvol n θ α g q (e', 0) := by
  rw [oneSidedSchur_def, Matrix.sub_apply, sub_eq_self, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun p _ ↦ by
    rw [oneSidedB_densityCol_eq_zero Nz N γdt c₀ Jvol n θ α g p e', mul_zero]
/-- **Structural `(3, 1)` (0-indexed `(2, 0)`) diagonal zero of `oneSidedSchur`**. -/
theorem oneSidedSchur_diag_two_zero (e : Fin Nz) :
    oneSidedSchur Nz N γdt c₀ Jvol n θ α g (e, 2) (e, 0) = 0 := by
  rw [oneSidedSchur_densityCol_eq_D, oneSidedD_diag_two_zero]
/-- **Zero first column of every off-diagonal `3 × 3` LU-block of `oneSidedSchur`**. -/
theorem oneSidedSchur_offDiag_densityCol_eq_zero {Nz N : ℕ} (hN : 1 ≤ N) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) {e e' : Fin Nz} (hne : e ≠ e') (r : Fin 3) :
    oneSidedSchur Nz N γdt c₀ Jvol n θ α g (e, r) (e', 0) = 0 := by
  rw [oneSidedSchur_densityCol_eq_D, oneSidedD_offDiag_eq_zero hN γdt c₀ Jvol n θ α g hne]
/-- **Bandwidth `(k_l, k_u) = (4, 5)` of `oneSidedSchur`** on the flattened `3 Nz × 3 Nz` system
indexed via `finProdFinEquiv`. -/
theorem oneSidedSchur_isBanded {Nz N : ℕ} (hN : 1 ≤ N) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) :
    ((oneSidedSchur Nz N γdt c₀ Jvol n θ α g).reindex
      finProdFinEquiv finProdFinEquiv).IsBanded 4 5 := by
  rw [Matrix.isBanded_def]; intro i j hij
  obtain ⟨⟨e, r⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨e', c⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have hi_val : (finProdFinEquiv (e, r)).1 = r.1 + 3 * e.1 := rfl
  have hj_val : (finProdFinEquiv (e', c)).1 = c.1 + 3 * e'.1 := rfl
  have hr_lt : r.1 < 3 := r.2; have hc_lt : c.1 < 3 := c.2
  by_cases hee : e = e'
  · subst hee; omega
  · by_cases hsub : e.1 = e'.1 + 1
    · by_cases hc0 : c = 0
      · subst hc0; exact oneSidedSchur_offDiag_densityCol_eq_zero hN γdt c₀ Jvol n θ α g hee r
      · have : 0 < c.1 := Nat.pos_of_ne_zero fun h ↦ hc0 (Fin.ext h); omega
    · by_cases hsup : e.1 + 1 = e'.1
      · omega
      · exact oneSidedSchur_offDiag_eq_zero hN γdt c₀ Jvol n θ α g hee hsub hsup r c
end OneSidedStructure
end OneSidedCondensation

/-! ### 4. Equivalence of Two-Sided and One-Sided Column Solves -/

section SolveEquivalence
variable (Nz : ℕ) {N : ℕ} (γdt c₀ : ℝ) (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ)
/-- Invertibility of `columnSystemMatrix` via `twoSidedSchur` when `IsUnit twoSidedA`. -/
theorem columnSystemMatrix_isUnit_iff_twoSided (hN : 2 ≤ N)
    (hA : IsUnit (twoSidedA Nz hN γdt c₀ Jvol n θ α g)) :
    IsUnit (columnSystemMatrix Nz N γdt c₀ Jvol n θ α g) ↔
      IsUnit (twoSidedSchur Nz hN γdt c₀ Jvol n θ α g) :=
  reindex_isUnit_iff_schur (twoSidedCondensationEquiv Nz hN)
    (columnSystemMatrix_reindex_twoSided Nz hN γdt c₀ Jvol n θ α g) hA
/-- **Two-sided condensed solve characterization**. -/
theorem columnSystemMatrix_solve_iff_twoSided (hN : 2 ≤ N)
    (hA : IsUnit (twoSidedA Nz hN γdt c₀ Jvol n θ α g))
    (u rhs : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ) :
    columnSystemMatrix Nz N γdt c₀ Jvol n θ α g *ᵥ u = rhs ↔
      let σ := twoSidedCondensationEquiv Nz hN
      twoSidedSchur Nz hN γdt c₀ Jvol n θ α g *ᵥ (fun q ↦ u (σ.symm (Sum.inr q))) =
        (fun q ↦ rhs (σ.symm (Sum.inr q))) - twoSidedC Nz hN γdt c₀ Jvol n θ α g *ᵥ
          ((twoSidedA Nz hN γdt c₀ Jvol n θ α g)⁻¹ *ᵥ fun p ↦ rhs (σ.symm (Sum.inl p))) ∧
        (fun p ↦ u (σ.symm (Sum.inl p))) = (twoSidedA Nz hN γdt c₀ Jvol n θ α g)⁻¹ *ᵥ
          ((fun p ↦ rhs (σ.symm (Sum.inl p))) -
            twoSidedB Nz hN γdt c₀ Jvol n θ α g *ᵥ fun q ↦ u (σ.symm (Sum.inr q))) :=
  reindex_solve_iff_schur (twoSidedCondensationEquiv Nz hN)
    (columnSystemMatrix_reindex_twoSided Nz hN γdt c₀ Jvol n θ α g) hA u rhs
/-- Invertibility of `columnSystemMatrix` via `oneSidedSchur` when `IsUnit oneSidedA`. -/
theorem columnSystemMatrix_isUnit_iff_oneSided (N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ)
    (hA : IsUnit (oneSidedA Nz N γdt c₀ Jvol n θ α g)) :
    IsUnit (columnSystemMatrix Nz N γdt c₀ Jvol n θ α g) ↔
      IsUnit (oneSidedSchur Nz N γdt c₀ Jvol n θ α g) :=
  reindex_isUnit_iff_schur (oneSidedCondensationEquiv Nz N)
    (columnSystemMatrix_reindex_oneSided Nz N γdt c₀ Jvol n θ α g) hA
/-- **One-sided condensed solve characterization**. -/
theorem columnSystemMatrix_solve_iff_oneSided (N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ)
    (hA : IsUnit (oneSidedA Nz N γdt c₀ Jvol n θ α g))
    (u rhs : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ) :
    columnSystemMatrix Nz N γdt c₀ Jvol n θ α g *ᵥ u = rhs ↔
      let σ := oneSidedCondensationEquiv Nz N
      oneSidedSchur Nz N γdt c₀ Jvol n θ α g *ᵥ (fun q ↦ u (σ.symm (Sum.inr q))) =
        (fun q ↦ rhs (σ.symm (Sum.inr q))) - oneSidedC Nz N γdt c₀ Jvol n θ α g *ᵥ
          ((oneSidedA Nz N γdt c₀ Jvol n θ α g)⁻¹ *ᵥ fun p ↦ rhs (σ.symm (Sum.inl p))) ∧
        (fun p ↦ u (σ.symm (Sum.inl p))) = (oneSidedA Nz N γdt c₀ Jvol n θ α g)⁻¹ *ᵥ
          ((fun p ↦ rhs (σ.symm (Sum.inl p))) -
            oneSidedB Nz N γdt c₀ Jvol n θ α g *ᵥ fun q ↦ u (σ.symm (Sum.inr q))) :=
  reindex_solve_iff_schur (oneSidedCondensationEquiv Nz N)
    (columnSystemMatrix_reindex_oneSided Nz N γdt c₀ Jvol n θ α g) hA u rhs
/-- Simultaneous invertibility equivalence between `twoSidedSchur` and `oneSidedSchur`. -/
theorem twoSidedSchur_isUnit_iff_oneSidedSchur (hN : 2 ≤ N)
    (hA2 : IsUnit (twoSidedA Nz hN γdt c₀ Jvol n θ α g))
    (hA1 : IsUnit (oneSidedA Nz N γdt c₀ Jvol n θ α g)) :
    IsUnit (twoSidedSchur Nz hN γdt c₀ Jvol n θ α g) ↔
      IsUnit (oneSidedSchur Nz N γdt c₀ Jvol n θ α g) :=
  (columnSystemMatrix_isUnit_iff_twoSided Nz γdt c₀ Jvol n θ α g hN hA2).symm.trans
    (columnSystemMatrix_isUnit_iff_oneSided Nz N γdt c₀ Jvol n θ α g hA1)
/-- **Equivalence of two-sided and one-sided condensed linear solves**: both vertical unknown
orderings solve the exact same column linear system. -/
theorem twoSided_solve_iff_oneSided (hN : 2 ≤ N)
    (hA2 : IsUnit (twoSidedA Nz hN γdt c₀ Jvol n θ α g))
    (hA1 : IsUnit (oneSidedA Nz N γdt c₀ Jvol n θ α g))
    (u rhs : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ) :
    (let σ₂ := twoSidedCondensationEquiv Nz hN
     twoSidedSchur Nz hN γdt c₀ Jvol n θ α g *ᵥ (fun q ↦ u (σ₂.symm (Sum.inr q))) =
       (fun q ↦ rhs (σ₂.symm (Sum.inr q))) - twoSidedC Nz hN γdt c₀ Jvol n θ α g *ᵥ
         ((twoSidedA Nz hN γdt c₀ Jvol n θ α g)⁻¹ *ᵥ fun p ↦ rhs (σ₂.symm (Sum.inl p))) ∧
       (fun p ↦ u (σ₂.symm (Sum.inl p))) = (twoSidedA Nz hN γdt c₀ Jvol n θ α g)⁻¹ *ᵥ
         ((fun p ↦ rhs (σ₂.symm (Sum.inl p))) -
           twoSidedB Nz hN γdt c₀ Jvol n θ α g *ᵥ fun q ↦ u (σ₂.symm (Sum.inr q)))) ↔
    (let σ₁ := oneSidedCondensationEquiv Nz N
     oneSidedSchur Nz N γdt c₀ Jvol n θ α g *ᵥ (fun q ↦ u (σ₁.symm (Sum.inr q))) =
       (fun q ↦ rhs (σ₁.symm (Sum.inr q))) - oneSidedC Nz N γdt c₀ Jvol n θ α g *ᵥ
         ((oneSidedA Nz N γdt c₀ Jvol n θ α g)⁻¹ *ᵥ fun p ↦ rhs (σ₁.symm (Sum.inl p))) ∧
       (fun p ↦ u (σ₁.symm (Sum.inl p))) = (oneSidedA Nz N γdt c₀ Jvol n θ α g)⁻¹ *ᵥ
         ((fun p ↦ rhs (σ₁.symm (Sum.inl p))) -
           oneSidedB Nz N γdt c₀ Jvol n θ α g *ᵥ fun q ↦ u (σ₁.symm (Sum.inr q)))) :=
  (columnSystemMatrix_solve_iff_twoSided Nz γdt c₀ Jvol n θ α g hN hA2 u rhs).symm.trans
    (columnSystemMatrix_solve_iff_oneSided Nz N γdt c₀ Jvol n θ α g hA1 u rhs)
end SolveEquivalence

/-! ### 5. Concrete Two-Element Quadratic Non-Vacuity Witness (`Nz = 2`, `N = 2`) -/

section Witness
private lemma gllDiffMatrix_two :
    gllDiffMatrix 2 = !![(-3 / 2 : ℝ), 2, -1 / 2; -1 / 2, 0, 1 / 2; 1 / 2, -2, 3 / 2] := by
  have hlast : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by decide)
  ext i j
  have hrow : gllDiffMatrix 2 i 0 + gllDiffMatrix 2 i 1 + gllDiffMatrix 2 i 2 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using sum_gllDiffMatrix_row 2 i
  have hmX := congrFun (gllDiffMatrix_mulVec_eval_poly (P := 2)
    (Polynomial.natDegree_X_le.trans (by decide))) i
  have hmX2 := congrFun (gllDiffMatrix_mulVec_eval_poly (P := 2)
    (by simp : (Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2)) i
  simp only [Matrix.mulVec, dotProduct, Polynomial.eval_X, Polynomial.eval_pow,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C] at hmX hmX2
  rw [Fin.sum_univ_three, gllRefNodes_zero 2, gllRefNodes_two_one, hlast] at hmX hmX2
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    (simp only [gllRefNodes_zero 2, gllRefNodes_two_one, hlast, Nat.cast_ofNat] at hmX2;
      norm_num only at hmX hmX2;
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      linarith)
private lemma gllRefWeights_two_eq (k : Fin (2 + 1)) :
    gllRefWeights 2 k = ![(1 / 3 : ℝ), 4 / 3, 1 / 3] k := by
  have hsum : gllRefWeights 2 0 + gllRefWeights 2 1 + gllRefWeights 2 2 = 2 := by
    simpa [Fin.sum_univ_three, add_assoc, -gllRefWeights_apply] using
      sum_gllRefWeights (N := 2) (by decide)
  have hs0 : sbpBoundaryOp 3 0 0 = -1 := by
    simp [sbpBoundaryOp_apply_of_two_le (by decide : 2 ≤ 3)]
  have hs2 : sbpBoundaryOp 3 2 2 = 1 := by
    simp [sbpBoundaryOp_apply_of_two_le (by decide : 2 ≤ 3)]
  have h00 := congrFun (congrFun gll_sbp_identity_two 0) 0
  have h22 := congrFun (congrFun gll_sbp_identity_two 2) 2
  simp only [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply, gllDiffMatrix_two,
    hs0, hs2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val] at h00 h22
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> linarith
private lemma gllSkewMatrix_two :
    gllSkewMatrix 2 = !![(0 : ℝ), 4 / 3, -1 / 3; -4 / 3, 0, 4 / 3; 1 / 3, -4 / 3, 0] := by
  ext i j
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    simp only [gllSkewMatrix_apply, sbpSkewMatrix_apply, stiffnessMatrix_apply, gllDiffMatrix_two,
      gllRefWeights_two_eq, sbpBoundaryOp_apply_of_two_le (by decide : 2 ≤ 3)] <;> norm_num
@[simp] private lemma csm_zero_one (N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin 2 → Fin (N + 1) → ℝ) (r c : Fin 3 × Fin (N + 1)) :
    columnSystemMatrix 2 N γdt c₀ Jvol n θ α g (0, r) (1, c) =
      -jacBlockSup N c₀ (n 0 (Fin.last N)) (θ 1 0)
        (twoPointAvg (θ 0 (Fin.last N)) (θ 1 0)) (α 1 0) (Jvol 0 (Fin.last N)) r c :=
  columnSystemMatrix_supBlock 2 N γdt c₀ Jvol n θ α g (e := 0) (e' := 1) rfl r c
@[simp] private lemma csm_one_zero (N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin 2 → Fin (N + 1) → ℝ) (r c : Fin 3 × Fin (N + 1)) :
    columnSystemMatrix 2 N γdt c₀ Jvol n θ α g (1, r) (0, c) =
      -jacBlockSub N c₀ (n 0 (Fin.last N)) (θ 0 (Fin.last N))
        (twoPointAvg (θ 0 (Fin.last N)) (θ 1 0)) (α 0 (Fin.last N)) (Jvol 1 0) r c :=
  columnSystemMatrix_subBlock 2 N γdt c₀ Jvol n θ α g (e := 1) (e' := 0) rfl r c
private lemma isUnit_of_rowSum_lt_two_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hdom : ∀ i, ∑ j : ι, |M i j| < 2 * |M i i|) : IsUnit M := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro u w huw; by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  obtain ⟨i, _, himax⟩ :=
    Finset.exists_max_image Finset.univ (fun k ↦ |(u - w) k|) ⟨i₀, Finset.mem_univ i₀⟩
  have hvi_pos : 0 < |(u - w) i| :=
    lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hi₀)) (himax i₀ (Finset.mem_univ i₀))
  have hrow0 : ∑ j : ι, M i j * (u - w) j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using
      congrFun (show M *ᵥ (u - w) = 0 by rw [Matrix.mulVec_sub, huw, sub_self]) i
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ M i j * (u - w) j) (Finset.mem_univ i)
  have hdiag_eq : M i i * (u - w) i = -∑ j ∈ Finset.univ.erase i, M i j * (u - w) j := by linarith
  have habs_le : |M i i| * |(u - w) i| ≤ (∑ j ∈ Finset.univ.erase i, |M i j|) * |(u - w) i| := by
    calc |M i i| * |(u - w) i| = |M i i * (u - w) i| := (abs_mul _ _).symm
      _ = |∑ j ∈ Finset.univ.erase i, M i j * (u - w) j| := by rw [hdiag_eq, abs_neg]
      _ ≤ ∑ j ∈ Finset.univ.erase i, |M i j * (u - w) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, |M i j| * |(u - w) i| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, |M i j|) * |(u - w) i| := (Finset.sum_mul _ _ _).symm
  have hsum_abs := Finset.add_sum_erase Finset.univ (fun j ↦ |M i j|) (Finset.mem_univ i)
  nlinarith [hdom i]
private lemma isUnit_submatrix_of_rowSum_lt_two_diag {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {M : Matrix ι ι ℝ}
    (hdom : ∀ i, ∑ j : ι, |M i j| < 2 * |M i i|) {f : κ → ι} (hf : Function.Injective f) :
    IsUnit (Matrix.of fun a b ↦ M (f a) (f b)) := by
  classical
  refine isUnit_of_rowSum_lt_two_diag fun a ↦ ?_
  have himg : ∑ b : κ, |M (f a) (f b)| = ∑ j ∈ Finset.univ.image f, |M (f a) j| :=
    (Finset.sum_image (f := fun j ↦ |M (f a) j|) fun _ _ _ _ h ↦ hf h).symm
  have hle : ∑ j ∈ Finset.univ.image f, |M (f a) j| ≤ ∑ j : ι, |M (f a) j| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
  simp only [Matrix.of_apply]; linarith [hdom (f a)]
/-- **Concrete two-element quadratic column witness (`Nz = 2`, `N = 2`)**:
for a 2-element column with quadratic elements (`N = 2`, `M = 3` LGL nodes per element), positive
stage step `γdt = 1 / 10`, sound speed `c₀ = 1`, and strictly positive physical profiles
`Jvol = n = θ = α = g = 1`, both condensed systems and local blocks are invertible (`IsUnit`),
`twoSidedSchur` exhibits nonzero interface coupling `twoSidedSchur (0, 3) (1, 0) = -3 / 2`, and
`oneSidedD` has zero off-diagonal blocks and LMARS corner `oneSidedD (0, 0) (0, 2) = 3 / 2`
while `-𝒞 𝒜⁻¹ ℬ` induces nonzero inter-element coupling `oneSidedSchur (0, 0) (1, 1) ≠ 0`. -/
theorem exists_globalSchurCondensation_witness :
    let Nz := 2; let N := 2; let hN2 : 2 ≤ N := by decide
    let γdt : ℝ := 1 / 10; let c₀ : ℝ := 1
    let oneF : Fin Nz → Fin (N + 1) → ℝ := fun _ _ ↦ 1
    IsUnit (columnSystemMatrix Nz N γdt c₀ oneF oneF oneF oneF oneF) ∧
      IsUnit (twoSidedA Nz hN2 γdt c₀ oneF oneF oneF oneF oneF) ∧
      IsUnit (twoSidedSchur Nz hN2 γdt c₀ oneF oneF oneF oneF oneF) ∧
      IsUnit (oneSidedA Nz N γdt c₀ oneF oneF oneF oneF oneF) ∧
      IsUnit (oneSidedSchur Nz N γdt c₀ oneF oneF oneF oneF oneF) ∧
      twoSidedSchur Nz hN2 γdt c₀ oneF oneF oneF oneF oneF (0, 3) (1, 0) = -(3 / 2 : ℝ) ∧
      (∀ r c : Fin 3, oneSidedD Nz N γdt c₀ oneF oneF oneF oneF oneF (0, r) (1, c) = 0) ∧
      oneSidedD Nz N γdt c₀ oneF oneF oneF oneF oneF (0, 0) (0, 2) = 3 / 2 ∧
      oneSidedSchur Nz N γdt c₀ oneF oneF oneF oneF oneF (0, 0) (1, 1) ≠ 0 := by
  dsimp only; let hN2 : 2 ≤ 2 := by decide
  let oneF : Fin 2 → Fin (2 + 1) → ℝ := fun _ _ ↦ 1
  have hdom : ∀ p : Fin 2 × Fin 3 × Fin (2 + 1),
      ∑ q : Fin 2 × Fin 3 × Fin (2 + 1),
        |columnSystemMatrix 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF p q| <
        2 * |columnSystemMatrix 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF p p| := by
    intro ⟨e, v, k⟩
    simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
    rcases (by fin_cases e <;> simp : e = 0 ∨ e = 1) with rfl | rfl <;>
      rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      (simp [jacBlockDiagSub_00, jacBlockDiagSub_01, jacBlockDiagSub_02, jacBlockDiagSub_10,
        jacBlockDiagSub_11, jacBlockDiagSub_12, jacBlockDiagSub_20, jacBlockDiagSub_21,
        jacBlockDiagSub_22, jacBlockSub_apply, jacBlockSup_apply, bdyNDiag_def, bdyNThetaDiag_def,
        bdyNMomDiag_def, wallBoundaryOp_apply, gllSkewMatrix_two, gllRefWeights_two_eq,
        -gllRefWeights_apply, oneF]; norm_num)
  have hCol := isUnit_of_rowSum_lt_two_diag hdom
  have hA2 : IsUnit (twoSidedA 2 hN2 (1 / 10) 1 oneF oneF oneF oneF oneF) :=
    isUnit_submatrix_of_rowSum_lt_two_diag hdom
      ((twoSidedCondensationEquiv 2 hN2).symm.injective.comp Sum.inl_injective)
  have hS2 := (columnSystemMatrix_isUnit_iff_twoSided 2 (1 / 10) 1 oneF oneF oneF oneF oneF hN2
    hA2).mp hCol
  have hA1 : IsUnit (oneSidedA 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF) :=
    isUnit_submatrix_of_rowSum_lt_two_diag hdom
      ((oneSidedCondensationEquiv 2 2).symm.injective.comp Sum.inl_injective)
  have hS1 := (columnSystemMatrix_isUnit_iff_oneSided 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF
    hA1).mp hCol
  have hS2_val :
      twoSidedSchur 2 hN2 (1 / 10) 1 oneF oneF oneF oneF oneF (0, 3) (1, 0) = -(3 / 2 : ℝ) := by
    have hC3 : twoSidedC 2 hN2 (1 / 10) 1 oneF oneF oneF oneF oneF
        (0, 3) (0, Sum.inl (Sum.inl (Fin.last 2))) = 0 := by
      rw [twoSidedC_apply, columnSystemMatrix_diag, twoSidedCondNode_def,
        twoSidedElemEquiv_symm_inl_rho]
      simp [elemSystemMatrix_apply, jacBlockDiagSub_10]
    rw [twoSidedSchur_def, Matrix.sub_apply,
      twoSidedTriple_eq_zero_of_boundaryCol 2 hN2 (1 / 10) 1 oneF oneF oneF oneF oneF 0 1 3 0
        (Or.inr rfl) (fun j hj ↦ twoSidedB_supBlock_eq_zero 2 hN2 (1 / 10) 1 oneF oneF oneF oneF
          oneF (e := 0) (e' := 1) rfl j 0 (Or.inl hj)) (Or.inl hC3), sub_zero, twoSidedD_apply]
    simp [twoSidedCondNode_def, jacBlockSup_apply, gllRefWeights_two_eq,
      -gllRefWeights_apply, oneF]; norm_num
  have hD1_off : ∀ r c : Fin 3,
      oneSidedD 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF (0, r) (1, c) = 0 :=
    oneSidedD_offDiag_eq_zero (by decide : 1 ≤ 2) (1 / 10) 1 oneF oneF oneF oneF oneF
      (by decide : (0 : Fin 2) ≠ 1)
  have hD1_corner :
      oneSidedD 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF (0, 0) (0, 2) = 3 / 2 := by
    rw [oneSidedD_diag_zero_two, elemA12_diag, bdyNDiag_def, gllRefWeights_two_eq]
    norm_num [oneF, Fin.last]
  have hS1_ne : oneSidedSchur 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF (0, 0) (1, 1) ≠ 0 := by
    let A1 := oneSidedElemA 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF 1
    have hA1e : IsUnit A1 :=
      (elemBlockDiag_isUnit_iff
        (fun h ↦ oneSidedA_offDiag_eq_zero 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF h)).mp hA1 1
    let y : OneSidedLocalIdx 2 → ℝ := Matrix.vec3 ![-3477 / 269140, -189 / 67285]
      ![-34323 / 269140, -3477 / 134570] ![3477 / 26914, 378 / 13457]
    let w : OneSidedLocalIdx 2 → ℝ :=
      fun i ↦ oneSidedC 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF (0, 0) (1, i)
    let b : OneSidedLocalIdx 2 → ℝ :=
      fun j ↦ oneSidedB 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF (1, j) (1, 1)
    have hAy : A1ᵀ *ᵥ y = w := by
      ext ((m | m) | m) <;>
        rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1) with rfl | rfl <;>
        (simp [A1, y, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          oneSidedElemA, oneSidedA_apply, oneSidedC_apply, oneSidedCondNode_def,
          elemSystemMatrix_apply, Matrix.one_apply, jacBlockDiagSub_00, jacBlockDiagSub_01,
          jacBlockDiagSub_02, jacBlockDiagSub_10, jacBlockDiagSub_11, jacBlockDiagSub_12,
          jacBlockDiagSub_20, jacBlockDiagSub_21, jacBlockDiagSub_22, jacBlockSup_apply,
          bdyNDiag_def, bdyNThetaDiag_def, bdyNMomDiag_def, wallBoundaryOp_apply,
          gllSkewMatrix_two, gllRefWeights_two_eq, -gllRefWeights_apply, oneF]; norm_num)
    have htriple :
        (oneSidedC 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF *
          (oneSidedA 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF)⁻¹ *
          oneSidedB 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF) (0, 0) (1, 1) = y ⬝ᵥ b := by
      rw [elemBlockDiag_tripleMul_apply
        (fun h ↦ oneSidedA_offDiag_eq_zero 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF h),
        Fin.sum_univ_two]
      have hB0 : (Matrix.of fun j c' ↦
          oneSidedB 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF (0, j) (1, c')) = 0 := by
        ext j c'
        exact oneSidedB_offDiag_eq_zero 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF
          (by decide) (by decide) j c'
      have hinv1 : (Matrix.of fun i j ↦
          (oneSidedA 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF)⁻¹ (1, i) (1, j)) = A1⁻¹ := by
        ext i j; exact elemBlockDiag_inv_diag_eq
          (fun h ↦ oneSidedA_offDiag_eq_zero 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF h) hA1 1 i j
      have hprod : ((Matrix.of fun r' i ↦
          oneSidedC 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF (0, r') (1, i)) * A1⁻¹ *
          (Matrix.of fun j c' ↦
            oneSidedB 2 2 (1 / 10) 1 oneF oneF oneF oneF oneF (1, j) (1, c'))) 0 1 =
          w ⬝ᵥ (A1⁻¹ *ᵥ b) := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fintype.sum_sum_type, Fin.sum_univ_two, w, b]; ring
      rw [hB0, Matrix.mul_zero, Matrix.zero_apply, zero_add, hinv1, hprod, ← hAy,
        Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.vecMul_vecMul,
        Matrix.mul_nonsing_inv _ ((A1.isUnit_iff_isUnit_det).mp hA1e), Matrix.vecMul_one]
    rw [oneSidedSchur_def, Matrix.sub_apply, hD1_off 0 1, htriple, zero_sub, neg_ne_zero]
    simp [y, b, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, oneSidedB_apply,
      oneSidedCondNode_def, jacBlockDiagSub_02, jacBlockDiagSub_12, jacBlockDiagSub_22,
      bdyNMomDiag_def, wallBoundaryOp_apply, gllSkewMatrix_two, gllRefWeights_two_eq,
      -gllRefWeights_apply, oneF]; norm_num
  exact ⟨hCol, hA2, hS2, hA1, hS1, hS2_val, hD1_off, hD1_corner, hS1_ne⟩
end Witness

end Papers.arxiv_2610_15775
