module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madalina Erascu, Johannes Middeke,
   "Automatic Generation of Polynomial Symmetry Breaking Constraints", arXiv:2602.08297,
   https://arxiv.org/abs/2602.08297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2602_08297.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Case Study: 0-1 Bin Packing Kronecker Formulation and Symmetry Families

This module formalizes Subsections 3.1 and 3.3 (`main.tex:727-904`) and the block-preserving
product isomorphism (`main.tex:1031-1040`) of Erascu and Middeke, *Automatic Generation of
Polynomial Symmetry Breaking Constraints* (`arXiv:2602.08297`):

- The 0-1 bin packing model `(BP)` (`BinPackingInstance`, `main.tex:727-755`) and its Kronecker
  product / column-vectorization formulation (`vecMat`, `allOnesRow`, `firstBasisRow`,
  `capacityRow`, `zeroIdMat`, `main.tex:790-830`), together with exact equivalence to an
  `IntegerProgram` instance (`BinPackingInstance.toIntegerProgram`).
- Block-diagonal item permutations `M̂_σ = diag(1, M_σ)` (`hatPerm`, `hatPermMatrix`) and the two
  commuting Kronecker symmetry families `M_τ ⊗ 1_{m+1}` (`binPermSymmetry`, `main.tex:832-860`)
  and `1_n ⊗ M̂_σ` (`itemPermSymmetry`, `main.tex:863-903`), both proved to lie in the symmetry
  group of `(BP)`.
- Size boundaries `0 = i₀ < i₁ < ... < i_ℓ = m` (`SizeBoundaries`, 0-indexed shift of
  `1 = i₁ < ... < i_{ℓ+1} = m + 1`), the block-preserving subgroup `S_{i₁,...,i_{ℓ+1}}`
  (`blockPreservingSubgroup`), its characterization `σ ∈ S_{i₁,...,i_{ℓ+1}} ↔ ∀ a, s (σ a) = s a`,
  product isomorphism `S_{i₁,...,i_{ℓ+1}} ≃* ∏ⱼ S_{i_{j+1} - i_j}` (`blockPreservingSubgroupEquiv`),
  and exact cardinality `∏ⱼ (i_{j+1} - i_j)!` (`card_blockPreservingSubgroup`).
-/

public section

namespace Papers.arxiv_2602_08297

open Matrix MvPolynomial
open scoped Kronecker

/-! ### 0-1 Bin Packing Model `(BP)` and Kronecker Vectorization -/

/-- A 0-1 bin packing instance `(BP)` (`main.tex:728-755`) with `m` items of positive sizes
`s₁, ..., sₘ > 0` and `n` bins of positive capacity `B > 0`. -/
@[ext]
structure BinPackingInstance (m n : ℕ) where
  /-- Bin capacity `B > 0`. -/
  capacity : ℝ
  /-- Positivity of bin capacity. -/
  capacity_pos : 0 < capacity
  /-- Object sizes `s₁, ..., sₘ`. -/
  sizes : Fin m → ℝ
  /-- Positivity of object sizes. -/
  sizes_pos : ∀ i, 0 < sizes i

namespace BinPackingInstance

/-- Direct `(BP)` feasibility on the `(m + 1) × n` variable matrix `V` (`main.tex:729-750`,
`802-809`), where row `0` stores bin indicators `y₁, ..., yₙ` and row `i.succ` stores assignments
`x_{i,1}, ..., x_{i,n}`. -/
def IsFeasibleMat {m n : ℕ} (bp : BinPackingInstance m n)
    (V : Matrix (Fin (m + 1)) (Fin n) ℝ) : Prop :=
  (∀ k : Fin n, V 0 k = 0 ∨ V 0 k = 1) ∧
    (∀ (i : Fin m) (k : Fin n), V i.succ k = 0 ∨ V i.succ k = 1) ∧
    (∀ k : Fin n, ∑ i : Fin m, bp.sizes i * V i.succ k ≤ bp.capacity * V 0 k) ∧
    (∀ i : Fin m, ∑ k : Fin n, V i.succ k = 1)

/-- Characterization of `BinPackingInstance.IsFeasibleMat`. -/
theorem isFeasibleMat_iff {m n : ℕ} (bp : BinPackingInstance m n)
    (V : Matrix (Fin (m + 1)) (Fin n) ℝ) :
    bp.IsFeasibleMat V ↔
      (∀ k : Fin n, V 0 k = 0 ∨ V 0 k = 1) ∧
      (∀ (i : Fin m) (k : Fin n), V i.succ k = 0 ∨ V i.succ k = 1) ∧
      (∀ k : Fin n, ∑ i : Fin m, bp.sizes i * V i.succ k ≤ bp.capacity * V 0 k) ∧
      (∀ i : Fin m, ∑ k : Fin n, V i.succ k = 1) := by
  rfl

/-- Direct `(BP)` objective `y₁ + ... + yₙ` on the variable matrix `V` (`main.tex:734`). -/
def objectiveMat {m n : ℕ} (V : Matrix (Fin (m + 1)) (Fin n) ℝ) : ℝ :=
  ∑ k : Fin n, V 0 k

/-- Formula for `objectiveMat`. -/
theorem objectiveMat_eq {m n : ℕ} (V : Matrix (Fin (m + 1)) (Fin n) ℝ) :
    objectiveMat V = ∑ k : Fin n, V 0 k := by
  rfl

end BinPackingInstance

/-- Column-major vectorization `vec(V)` of an `(m + 1) × n` matrix `V` (`main.tex:802-818`). -/
def vecMat {m n : ℕ} (V : Matrix (Fin (m + 1)) (Fin n) ℝ) : Fin n × Fin (m + 1) → ℝ :=
  fun p ↦ V p.2 p.1

/-- Evaluation of `vecMat`. -/
@[simp]
theorem vecMat_apply {m n : ℕ} (V : Matrix (Fin (m + 1)) (Fin n) ℝ)
    (k : Fin n) (r : Fin (m + 1)) :
    vecMat V (k, r) = V r k := by
  rfl

/-- Bijection between `(m + 1) × n` matrices and column-major vectorized tuples. -/
def vecMatEquiv (m n : ℕ) : Matrix (Fin (m + 1)) (Fin n) ℝ ≃ (Fin n × Fin (m + 1) → ℝ) where
  toFun := vecMat
  invFun v := Matrix.of fun r k ↦ v (k, r)
  left_inv V := by ext r k; rfl
  right_inv v := by ext ⟨k, r⟩; rfl

/-- The `1 × q` all-ones row vector `e = (1, ..., 1)` (`main.tex:792`). -/
def allOnesRow (q : ℕ) : Matrix (Fin 1) (Fin q) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- The `1 × (m + 1)` first canonical basis row vector `e₁ = (1, 0, ..., 0)` (`main.tex:790`). -/
def firstBasisRow (m : ℕ) : Matrix (Fin 1) (Fin (m + 1)) ℝ :=
  Matrix.of fun _ r ↦ if r = 0 then 1 else 0

/-- The `1 × (m + 1)` capacity-and-sizes row vector `u = (B, -s₁, ..., -sₘ)` (`main.tex:819`). -/
def capacityRow {m n : ℕ} (bp : BinPackingInstance m n) : Matrix (Fin 1) (Fin (m + 1)) ℝ :=
  Matrix.of fun _ r ↦ Fin.cases bp.capacity (fun i ↦ -bp.sizes i) r

/-- The `m × (m + 1)` matrix `(0  1_m)` (`main.tex:826-829`). -/
def zeroIdMat (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) ℝ :=
  Matrix.of fun i r ↦ Fin.cases 0 (fun j ↦ if i = j then 1 else 0) r

/-- Kronecker objective identity `(e ⊗ e₁) vec(V) = y₁ + ... + yₙ` (`main.tex:815-818`). -/
theorem kronecker_objective_eq {m n : ℕ} (V : Matrix (Fin (m + 1)) (Fin n) ℝ) :
    ((allOnesRow n ⊗ₖ firstBasisRow m) *ᵥ vecMat V) (0, 0) =
      BinPackingInstance.objectiveMat V := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, BinPackingInstance.objectiveMat_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp [allOnesRow, firstBasisRow, Matrix.kroneckerMap_apply]
  · intro r _ hr
    simp [allOnesRow, firstBasisRow, Matrix.kroneckerMap_apply, hr]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Kronecker capacity-constraint identity `((1_n ⊗ u) vec(V))_k = B y_k - ∑ᵢ sᵢ x_{i,k}`
(`main.tex:819-822`). -/
theorem kronecker_capacity_eq {m n : ℕ} (bp : BinPackingInstance m n)
    (V : Matrix (Fin (m + 1)) (Fin n) ℝ) (k : Fin n) :
    (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ capacityRow bp) *ᵥ vecMat V) (k, 0) =
      bp.capacity * V 0 k - ∑ i : Fin m, bp.sizes i * V i.succ k := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · rw [Fin.sum_univ_succ]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, capacityRow, Matrix.of_apply,
      Fin.cases_zero, Fin.cases_succ, one_mul, vecMat_apply, neg_mul, Finset.sum_neg_distrib,
      sub_eq_add_neg]
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hk')]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Kronecker assignment-constraint identity `((e ⊗ (0 1_m)) vec(V))_i = ∑_k x_{i,k}`
(`main.tex:825-827`). -/
theorem kronecker_assignment_eq {m n : ℕ} (V : Matrix (Fin (m + 1)) (Fin n) ℝ) (i : Fin m) :
    ((allOnesRow n ⊗ₖ zeroIdMat m) *ᵥ vecMat V) (0, i) = ∑ k : Fin n, V i.succ k := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single i.succ]
  · simp [allOnesRow, zeroIdMat, Matrix.kroneckerMap_apply]
  · intro r _ hr
    cases r using Fin.cases with
    | zero => simp [allOnesRow, zeroIdMat, Matrix.kroneckerMap_apply]
    | succ j =>
      have hij : i ≠ j := fun h ↦ hr (congrArg Fin.succ h.symm)
      simp [allOnesRow, zeroIdMat, Matrix.kroneckerMap_apply, hij]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Flatten a column-major `(m + 1) × n` matrix `V` into a vector in `ℝ^{n(m + 1)}`. -/
def flattenMat {m n : ℕ} (V : Matrix (Fin (m + 1)) (Fin n) ℝ) : Fin (n * (m + 1)) → ℝ :=
  vecMat V ∘ finProdFinEquiv.symm

/-- Reconstruct an `(m + 1) × n` matrix from a flattened vector in `ℝ^{n(m + 1)}`. -/
def unflattenMat {m n : ℕ} (z : Fin (n * (m + 1)) → ℝ) : Matrix (Fin (m + 1)) (Fin n) ℝ :=
  Matrix.of fun r k ↦ z (finProdFinEquiv (k, r))

/-- `unflattenMat` is left-inverse to `flattenMat`. -/
@[simp]
theorem unflattenMat_flattenMat {m n : ℕ} (V : Matrix (Fin (m + 1)) (Fin n) ℝ) :
    unflattenMat (flattenMat V) = V := by
  ext r k
  simp [unflattenMat, flattenMat]

/-- `flattenMat` is right-inverse to `unflattenMat`. -/
@[simp]
theorem flattenMat_unflattenMat {m n : ℕ} (z : Fin (n * (m + 1)) → ℝ) :
    flattenMat (unflattenMat z) = z := by
  ext idx
  rcases h : finProdFinEquiv.symm idx with ⟨k, r⟩
  have hidx : idx = finProdFinEquiv (k, r) := by rw [← h, Equiv.apply_symm_apply]
  rw [hidx]
  simp [flattenMat, unflattenMat]

namespace BinPackingInstance

/-- Embed a 0-1 bin packing instance `(BP)` as a standard `IntegerProgram (n + m + m) (n * (m + 1))`
instance `(IP)` (`main.tex:729-750, 815-829`), splitting the equality `(e ⊗ (0 1_m)) z = e` into
`(e ⊗ (0 1_m)) z ≥ e` and `-(e ⊗ (0 1_m)) z ≥ -e`. -/
noncomputable def toIntegerProgram {m n : ℕ} (bp : BinPackingInstance m n) :
    IntegerProgram (n + m + m) (n * (m + 1)) where
  objective := ∑ k : Fin n, MvPolynomial.X (finProdFinEquiv (k, (0 : Fin (m + 1))))
  constraintMatrix := Matrix.of fun row col ↦
    let p := finProdFinEquiv.symm col
    if h1 : row.val < n then
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ capacityRow bp) (⟨row.val, h1⟩, 0) p
    else if h2 : row.val < n + m then
      (allOnesRow n ⊗ₖ zeroIdMat m) (0, ⟨row.val - n, by omega⟩) p
    else
      -((allOnesRow n ⊗ₖ zeroIdMat m) (0, ⟨row.val - (n + m), by omega⟩) p)
  constraintRhs := fun row ↦
    if row.val < n then 0
    else if row.val < n + m then 1
    else -1
  domain := {0, 1}

/-- The objective of `bp.toIntegerProgram` evaluated at `flattenMat V` equals `objectiveMat V`. -/
theorem toIntegerProgram_objective_eq {m n : ℕ} (bp : BinPackingInstance m n)
    (V : Matrix (Fin (m + 1)) (Fin n) ℝ) :
    MvPolynomial.eval (flattenMat V) bp.toIntegerProgram.objective = objectiveMat V := by
  simp [toIntegerProgram, flattenMat, objectiveMat]

/-- Feasibility of `flattenMat V` for `bp.toIntegerProgram` is equivalent to direct `(BP)`
feasibility `bp.IsFeasibleMat V`. -/
theorem toIntegerProgram_isFeasible_iff {m n : ℕ} (bp : BinPackingInstance m n)
    (V : Matrix (Fin (m + 1)) (Fin n) ℝ) :
    bp.toIntegerProgram.IsFeasible (flattenMat V) ↔ bp.IsFeasibleMat V := by
  rw [IntegerProgram.isFeasible_iff, bp.isFeasibleMat_iff]
  have hmul_row : ∀ row : Fin (n + m + m),
      (bp.toIntegerProgram.constraintMatrix *ᵥ flattenMat V) row =
        if h1 : row.val < n then
          (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ capacityRow bp) *ᵥ vecMat V) (⟨row.val, h1⟩, 0)
        else if h2 : row.val < n + m then
          ((allOnesRow n ⊗ₖ zeroIdMat m) *ᵥ vecMat V) (0, ⟨row.val - n, by omega⟩)
        else
          -(((allOnesRow n ⊗ₖ zeroIdMat m) *ᵥ vecMat V) (0, ⟨row.val - (n + m), by omega⟩)) := by
    intro row
    rw [Matrix.mulVec, dotProduct]
    have hsum := Equiv.sum_comp finProdFinEquiv (fun col : Fin (n * (m + 1)) ↦
      bp.toIntegerProgram.constraintMatrix row col * flattenMat V col)
    rw [← hsum]
    by_cases h1 : row.val < n
    · simp only [toIntegerProgram, Matrix.of_apply, h1, ↓reduceDIte, flattenMat,
        Function.comp_apply, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct]
    · by_cases h2 : row.val < n + m
      · simp only [toIntegerProgram, Matrix.of_apply, h1, h2, ↓reduceDIte, flattenMat,
          Function.comp_apply, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct]
      · simp only [toIntegerProgram, Matrix.of_apply, h1, h2, ↓reduceDIte, flattenMat,
          Function.comp_apply, Equiv.symm_apply_apply, neg_mul, Finset.sum_neg_distrib,
          Matrix.mulVec, dotProduct]
  constructor
  · rintro ⟨hdom, hcon⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      have hk := hdom (finProdFinEquiv (k, (0 : Fin (m + 1))))
      simpa [toIntegerProgram, flattenMat] using hk
    · intro i k
      have hik := hdom (finProdFinEquiv (k, i.succ))
      simpa [toIntegerProgram, flattenMat] using hik
    · intro k
      have hrow := hcon ⟨k.val, by omega⟩
      rw [hmul_row] at hrow
      have hk1 : (⟨k.val, by omega⟩ : Fin (n + m + m)).val < n := k.isLt
      simp only [toIntegerProgram, hk1, ↓reduceIte, ↓reduceDIte] at hrow
      rw [kronecker_capacity_eq] at hrow
      linarith
    · intro i
      have hge := hcon ⟨n + i.val, by omega⟩
      have hle := hcon ⟨n + m + i.val, by omega⟩
      rw [hmul_row] at hge hle
      have h1a : ¬ (n + i.val < n) := by omega
      have h2a : n + i.val < n + m := by omega
      have h1b : ¬ (n + m + i.val < n) := by omega
      have h2b : ¬ (n + m + i.val < n + m) := by omega
      simp only [toIntegerProgram, h1a, h2a, ↓reduceIte, ↓reduceDIte] at hge
      simp only [toIntegerProgram, h1b, h2b, ↓reduceIte, ↓reduceDIte] at hle
      have hi1 : (⟨n + i.val - n, by omega⟩ : Fin m) = i :=
        Fin.ext (Nat.add_sub_cancel_left n i.val)
      have hi2 : (⟨n + m + i.val - (n + m), by omega⟩ : Fin m) = i :=
        Fin.ext (Nat.add_sub_cancel_left (n + m) i.val)
      rw [hi1, kronecker_assignment_eq] at hge
      rw [hi2, kronecker_assignment_eq] at hle
      linarith
  · rintro ⟨hy01, hx01, hcap, hassign⟩
    refine ⟨?_, ?_⟩
    · intro col
      rcases hpair : finProdFinEquiv.symm col with ⟨k, r⟩
      cases r using Fin.cases with
      | zero =>
        simpa [toIntegerProgram, flattenMat, hpair] using hy01 k
      | succ i =>
        simpa [toIntegerProgram, flattenMat, hpair] using hx01 i k
    · intro row
      rw [hmul_row]
      by_cases h1 : row.val < n
      · simp only [toIntegerProgram, h1, ↓reduceIte, ↓reduceDIte]
        rw [kronecker_capacity_eq]
        linarith [hcap ⟨row.val, h1⟩]
      · by_cases h2 : row.val < n + m
        · simp only [toIntegerProgram, h1, h2, ↓reduceIte, ↓reduceDIte]
          rw [kronecker_assignment_eq, hassign]
        · simp only [toIntegerProgram, h1, h2, ↓reduceIte, ↓reduceDIte]
          rw [kronecker_assignment_eq, hassign]

end BinPackingInstance

/-! ### Block-Diagonal Item Permutations `M̂_σ` and Kronecker Symmetry Matrices -/

/-- The permutation on `Fin (m + 1)` fixing `0` and acting as `σ` on `i.succ`, corresponding to
`M̂_σ = diag(1, M_σ)` (`main.tex:797-798`). -/
def hatPerm {m : ℕ} : Equiv.Perm (Fin m) →* Equiv.Perm (Fin (m + 1)) where
  toFun σ :=
    { toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
      invFun := Fin.cases 0 (fun i ↦ (σ⁻¹ i).succ)
      left_inv := fun r ↦ by cases r using Fin.cases <;> simp
      right_inv := fun r ↦ by cases r using Fin.cases <;> simp }
  map_one' := by
    refine Equiv.ext fun r ↦ ?_
    cases r using Fin.cases <;> rfl
  map_mul' σ τ := by
    refine Equiv.ext fun r ↦ ?_
    cases r using Fin.cases <;> rfl

/-- `hatPerm σ` fixes `0`. -/
@[simp]
theorem hatPerm_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) : hatPerm σ 0 = 0 := by
  rfl

/-- `hatPerm σ` maps `i.succ` to `(σ i).succ`. -/
@[simp]
theorem hatPerm_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    hatPerm σ i.succ = (σ i).succ := by
  rfl

/-- `hatPerm` is injective. -/
theorem hatPerm_injective (m : ℕ) : Function.Injective (hatPerm (m := m)) := by
  intro σ τ h
  refine Equiv.ext fun i ↦ Fin.succ_injective _ ?_
  simpa using congrArg (fun e : Equiv.Perm (Fin (m + 1)) ↦ e i.succ) h

/-- The `(m + 1) × (m + 1)` block-diagonal permutation matrix `M̂_σ = diag(1, M_σ)`
(`main.tex:797-798`). -/
def hatPermMatrix {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (hatPerm σ).permMatrix ℝ

/-- Top-left block entry `(M̂_σ)_{0,0} = 1`. -/
@[simp]
theorem hatPermMatrix_zero_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    hatPermMatrix σ 0 0 = 1 := by
  simp [hatPermMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- Top-right block entries `(M̂_σ)_{0, j+1} = 0`. -/
@[simp]
theorem hatPermMatrix_zero_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    hatPermMatrix σ 0 j.succ = 0 := by
  simp [hatPermMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    (Fin.succ_ne_zero j).symm]

/-- Bottom-left block entries `(M̂_σ)_{i+1, 0} = 0`. -/
@[simp]
theorem hatPermMatrix_succ_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    hatPermMatrix σ i.succ 0 = 0 := by
  simp [hatPermMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- Bottom-right block equals `M_σ`: `(M̂_σ)_{i+1, j+1} = (M_σ)_{i,j}`. -/
@[simp]
theorem hatPermMatrix_succ_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    hatPermMatrix σ i.succ j.succ = (σ.permMatrix ℝ) i j := by
  simp [hatPermMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- The permutation on `Fin (n * (m + 1))` induced by `(τ, ρ) ∈ S_n × S_{m+1}` via
`finProdFinEquiv`, representing the Kronecker product `M_τ ⊗ M_ρ`. -/
def prodPerm {m n : ℕ} (τ : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin (n * (m + 1))) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr τ ρ).trans finProdFinEquiv)

/-- Evaluation of `prodPerm` on flattened coordinates. -/
@[simp]
theorem prodPerm_apply_finProdFinEquiv {m n : ℕ}
    (τ : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin (m + 1))) (k : Fin n) (r : Fin (m + 1)) :
    prodPerm τ ρ (finProdFinEquiv (k, r)) = finProdFinEquiv (τ k, ρ r) := by
  simp [prodPerm]

/-- `prodPerm 1 1` is the identity permutation. -/
@[simp]
theorem prodPerm_one {m n : ℕ} :
    prodPerm (m := m) (n := n) 1 1 = 1 := by
  refine Equiv.ext fun idx ↦ ?_
  rcases h : finProdFinEquiv.symm idx with ⟨k, r⟩
  have hidx : idx = finProdFinEquiv (k, r) := by rw [← h, Equiv.apply_symm_apply]
  rw [hidx]
  simp [prodPerm]

/-- `prodPerm` respects composition componentwise. -/
theorem prodPerm_mul {m n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n))
    (ρ₁ ρ₂ : Equiv.Perm (Fin (m + 1))) :
    prodPerm (τ₁ * τ₂) (ρ₁ * ρ₂) = prodPerm τ₁ ρ₁ * prodPerm τ₂ ρ₂ := by
  refine Equiv.ext fun idx ↦ ?_
  rcases h : finProdFinEquiv.symm idx with ⟨k, r⟩
  have hidx : idx = finProdFinEquiv (k, r) := by
    rw [← h, Equiv.apply_symm_apply]
  rw [hidx]
  simp [prodPerm, Equiv.Perm.mul_apply]

/-- `prodPerm` respects inverses componentwise. -/
@[simp]
theorem prodPerm_inv {m n : ℕ} (τ : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin (m + 1))) :
    (prodPerm τ ρ)⁻¹ = prodPerm τ⁻¹ ρ⁻¹ := by
  refine (eq_inv_of_mul_eq_one_left (a := prodPerm τ⁻¹ ρ⁻¹) (b := prodPerm τ ρ) ?_).symm
  rw [← prodPerm_mul, inv_mul_cancel, inv_mul_cancel, prodPerm_one]

/-- Reindexing `(prodPerm τ ρ).permMatrix ℝ` by `finProdFinEquiv` yields the Kronecker product
`τ.permMatrix ℝ ⊗ₖ ρ.permMatrix ℝ`. -/
theorem prodPerm_permMatrix_submatrix {m n : ℕ}
    (τ : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin (m + 1))) :
    ((prodPerm τ ρ).permMatrix ℝ).submatrix finProdFinEquiv finProdFinEquiv =
      τ.permMatrix ℝ ⊗ₖ ρ.permMatrix ℝ := by
  ext ⟨k₁, r₁⟩ ⟨k₂, r₂⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    prodPerm_apply_finProdFinEquiv, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hk : τ k₁ = k₂ <;> by_cases hr : ρ r₁ = r₂ <;> simp [hk, hr]

/-- The bin-permutation symmetry matrix `M_τ ⊗ 1_{m+1}` in `O_{n(m+1)}(ℝ)` (`main.tex:832-860`). -/
def binPermSymmetry (m : ℕ) {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Matrix.orthogonalGroup (Fin (n * (m + 1))) ℝ :=
  permMatrixOrthogonal (prodPerm τ 1)

/-- The item-permutation symmetry matrix `1_n ⊗ M̂_σ` in `O_{n(m+1)}(ℝ)` (`main.tex:878-903`). -/
def itemPermSymmetry (n : ℕ) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Matrix.orthogonalGroup (Fin (n * (m + 1))) ℝ :=
  permMatrixOrthogonal (prodPerm 1 (hatPerm σ))

/-- `binPermSymmetry m 1 = 1`. -/
@[simp]
theorem binPermSymmetry_one (m n : ℕ) :
    binPermSymmetry m (1 : Equiv.Perm (Fin n)) = 1 := by
  simp [binPermSymmetry]

/-- `itemPermSymmetry n 1 = 1`. -/
@[simp]
theorem itemPermSymmetry_one (m n : ℕ) :
    itemPermSymmetry n (1 : Equiv.Perm (Fin m)) = 1 := by
  simp [itemPermSymmetry]

/-- Anti-multiplicativity of `binPermSymmetry`. -/
theorem binPermSymmetry_mul (m : ℕ) {n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) :
    binPermSymmetry m (τ₁ * τ₂) = binPermSymmetry m τ₂ * binPermSymmetry m τ₁ := by
  simp only [binPermSymmetry, ← permMatrixOrthogonal_mul, ← prodPerm_mul, mul_one]

/-- Anti-multiplicativity of `itemPermSymmetry`. -/
theorem itemPermSymmetry_mul (n : ℕ) {m : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin m)) :
    itemPermSymmetry n (σ₁ * σ₂) = itemPermSymmetry n σ₂ * itemPermSymmetry n σ₁ := by
  simp only [itemPermSymmetry, map_mul, ← permMatrixOrthogonal_mul, ← prodPerm_mul, mul_one]

/-- Inverse of `binPermSymmetry`. -/
@[simp]
theorem binPermSymmetry_inv (m : ℕ) {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (binPermSymmetry m τ)⁻¹ = binPermSymmetry m τ⁻¹ := by
  simp [binPermSymmetry]

/-- Inverse of `itemPermSymmetry`. -/
@[simp]
theorem itemPermSymmetry_inv (n : ℕ) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (itemPermSymmetry n σ)⁻¹ = itemPermSymmetry n σ⁻¹ := by
  simp [itemPermSymmetry]

/-- Both symmetry families commute: `(M_τ ⊗ 1_{m+1}) (1_n ⊗ M̂_σ) = (1_n ⊗ M̂_σ) (M_τ ⊗ 1_{m+1})`
(`main.tex:1041`). -/
theorem binPermSymmetry_comm_itemPermSymmetry {m n : ℕ}
    (τ : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)) :
    binPermSymmetry m τ * itemPermSymmetry n σ =
      itemPermSymmetry n σ * binPermSymmetry m τ := by
  dsimp only [binPermSymmetry, itemPermSymmetry]
  rw [← permMatrixOrthogonal_mul, ← permMatrixOrthogonal_mul,
    ← prodPerm_mul, ← prodPerm_mul, one_mul, mul_one, one_mul, mul_one]

/-- Product formula `(M_τ ⊗ 1_{m+1}) (1_n ⊗ M̂_σ) = M_τ ⊗ M̂_σ`. -/
theorem binPermSymmetry_mul_itemPermSymmetry {m n : ℕ}
    (τ : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)) :
    binPermSymmetry m τ * itemPermSymmetry n σ =
      permMatrixOrthogonal (prodPerm τ (hatPerm σ)) := by
  dsimp only [binPermSymmetry, itemPermSymmetry]
  rw [← permMatrixOrthogonal_mul, ← prodPerm_mul, one_mul, mul_one]

/-! ### Kronecker Matrix Invariance Identities (Section 3.3, `main.tex:832-903`) -/

/-- Helper: `e M_τ = e` for every permutation `τ ∈ S_n` (`main.tex:837`). -/
theorem allOnesRow_mul_permMatrix {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    allOnesRow n * τ.permMatrix ℝ = allOnesRow n := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ⁻¹ j)]
  · simp [allOnesRow, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro k _ hk
    have hne : τ k ≠ j := by
      intro h
      exact hk (by simp [← h])
    simp [allOnesRow, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Type 1 objective invariance: `(e ⊗ e₁) (M_τ ⊗ 1_{m+1}) = e ⊗ e₁` (`main.tex:835-840`). -/
theorem kronecker_obj_binPerm {m n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (allOnesRow n ⊗ₖ firstBasisRow m) *
        (τ.permMatrix ℝ ⊗ₖ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) =
      allOnesRow n ⊗ₖ firstBasisRow m := by
  rw [← Matrix.mul_kronecker_mul, allOnesRow_mul_permMatrix, Matrix.mul_one]

/-- Type 1 assignment-constraint invariance:
`(e ⊗ (0 1_m)) (M_τ ⊗ 1_{m+1}) = e ⊗ (0 1_m)` (`main.tex:846-848`). -/
theorem kronecker_assign_binPerm {m n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (allOnesRow n ⊗ₖ zeroIdMat m) *
        (τ.permMatrix ℝ ⊗ₖ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) =
      allOnesRow n ⊗ₖ zeroIdMat m := by
  rw [← Matrix.mul_kronecker_mul, allOnesRow_mul_permMatrix, Matrix.mul_one]

/-- Type 1 capacity-constraint covariance:
`(1_n ⊗ u) (M_τ ⊗ 1_{m+1}) = (M_τ ⊗ 1₁) (1_n ⊗ u)` (`main.tex:853-855`). -/
theorem kronecker_cap_binPerm {m n : ℕ} (bp : BinPackingInstance m n) (τ : Equiv.Perm (Fin n)) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ capacityRow bp) *
        (τ.permMatrix ℝ ⊗ₖ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) =
      (τ.permMatrix ℝ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ capacityRow bp) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

/-- Every bin permutation `M_τ ⊗ 1_{m+1}` lies in the symmetry group of `(BP)`
(`main.tex:858-860`). -/
theorem binPermSymmetry_mem_symmetryGroup {m n : ℕ} (bp : BinPackingInstance m n)
    (τ : Equiv.Perm (Fin n)) :
    binPermSymmetry m τ ∈ bp.toIntegerProgram.symmetryGroup := by
  rw [IntegerProgram.mem_symmetryGroup_iff, IntegerProgram.isSymmetry_iff]
  refine ⟨permMatrixOrthogonal_mem_permMatrixGroup (prodPerm τ 1), fun z hz ↦ ?_⟩
  let V : Matrix (Fin (m + 1)) (Fin n) ℝ := unflattenMat z
  have hzV : z = flattenMat V := (flattenMat_unflattenMat z).symm
  let V' : Matrix (Fin (m + 1)) (Fin n) ℝ := Matrix.of fun r k ↦ V r (τ k)
  have hact : ((binPermSymmetry m τ : Matrix (Fin (n * (m + 1))) (Fin (n * (m + 1))) ℝ) *ᵥ z) =
      flattenMat V' := by
    rw [binPermSymmetry, permMatrixOrthogonal_coe, Matrix.permMatrix_mulVec, hzV]
    ext idx
    rcases h : finProdFinEquiv.symm idx with ⟨k, r⟩
    have hidx : idx = finProdFinEquiv (k, r) := by rw [← h, Equiv.apply_symm_apply]
    rw [hidx]
    simp [flattenMat, V', prodPerm]
  have hobj : MvPolynomial.eval (flattenMat V') bp.toIntegerProgram.objective =
      MvPolynomial.eval (flattenMat V) bp.toIntegerProgram.objective := by
    rw [bp.toIntegerProgram_objective_eq, bp.toIntegerProgram_objective_eq,
      BinPackingInstance.objectiveMat_eq, BinPackingInstance.objectiveMat_eq]
    simpa [V'] using Equiv.sum_comp τ (fun k ↦ V 0 k)
  rw [hact, hzV]
  refine ⟨hobj, ?_⟩
  have hdomV' : ∀ i, flattenMat V' i ∈ bp.toIntegerProgram.domain := by
    rw [← hact]
    exact permMatrix_mulVec_mem_domain
      (permMatrixOrthogonal_mem_permMatrixGroup (prodPerm τ 1)) hz
  have hdomV : ∀ i, flattenMat V i ∈ bp.toIntegerProgram.domain := hzV ▸ hz
  have hfeas_iff :
      bp.toIntegerProgram.IsFeasible (flattenMat V') ↔
        bp.toIntegerProgram.IsFeasible (flattenMat V) := by
    rw [bp.toIntegerProgram_isFeasible_iff, bp.toIntegerProgram_isFeasible_iff,
      bp.isFeasibleMat_iff, bp.isFeasibleMat_iff]
    constructor
    · rintro ⟨hy, hx, hcap, hassign⟩
      refine ⟨fun k ↦ by simpa [V'] using hy (τ⁻¹ k),
        fun i k ↦ by simpa [V'] using hx i (τ⁻¹ k),
        fun k ↦ by simpa [V'] using hcap (τ⁻¹ k),
        fun i ↦ ?_⟩
      have hi := hassign i
      simpa [V', Equiv.sum_comp τ (fun k ↦ V i.succ k)] using hi
    · rintro ⟨hy, hx, hcap, hassign⟩
      refine ⟨fun k ↦ hy (τ k), fun i k ↦ hx i (τ k), fun k ↦ hcap (τ k), fun i ↦ ?_⟩
      simpa [V', Equiv.sum_comp τ (fun k ↦ V i.succ k)] using hassign i
  rw [IntegerProgram.isFeasible_iff, IntegerProgram.isFeasible_iff] at hfeas_iff
  exact ⟨fun h ↦ (hfeas_iff.mp ⟨hdomV', h⟩).2, fun h ↦ (hfeas_iff.mpr ⟨hdomV, h⟩).2⟩

/-- Type 2 objective invariance: `(e ⊗ e₁) (1_n ⊗ M̂_σ) = e ⊗ e₁` (`main.tex:882-885`). -/
theorem kronecker_obj_itemPerm {m n : ℕ} (σ : Equiv.Perm (Fin m)) :
    (allOnesRow n ⊗ₖ firstBasisRow m) *
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ hatPermMatrix σ) =
      allOnesRow n ⊗ₖ firstBasisRow m := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  congr 1
  ext i r
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (m + 1))]
  · cases r using Fin.cases with
    | zero => simp [firstBasisRow]
    | succ j => simp [firstBasisRow]
  · intro k _ hk
    simp [firstBasisRow, hk]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Row invariance `u M̂_σ = u` whenever `σ` preserves item sizes (`main.tex:893-894`). -/
theorem capacityRow_mul_hatPermMatrix {m n : ℕ} (bp : BinPackingInstance m n)
    {σ : Equiv.Perm (Fin m)} (hσ : ∀ a : Fin m, bp.sizes (σ a) = bp.sizes a) :
    capacityRow bp * hatPermMatrix σ = capacityRow bp := by
  ext i r
  rw [Matrix.mul_apply]
  cases r using Fin.cases with
  | zero =>
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp [capacityRow]
    · intro k _ hk
      cases k using Fin.cases with
      | zero => exact absurd rfl hk
      | succ a => simp [hatPermMatrix_succ_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  | succ j =>
    rw [Finset.sum_eq_single (σ⁻¹ j).succ]
    · have h1 : σ (σ⁻¹ j) = j := by simp
      simp only [capacityRow, Matrix.of_apply, Fin.cases_succ, hatPermMatrix_succ_succ,
        Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
        h1, ↓reduceIte, mul_one]
      have h := hσ (σ⁻¹ j)
      rw [h1] at h
      rw [h]
    · intro k _ hk
      cases k using Fin.cases with
      | zero => simp [hatPermMatrix_zero_succ]
      | succ a =>
        have hne : σ a ≠ j := by
          intro hEq
          apply hk
          apply congrArg Fin.succ
          simp [← hEq]
        simp [hatPermMatrix_succ_succ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
          Equiv.toPEquiv_apply, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Type 2 capacity-constraint invariance: `(1_n ⊗ u) (1_n ⊗ M̂_σ) = 1_n ⊗ u`
(`main.tex:888-894`). -/
theorem kronecker_cap_itemPerm {m n : ℕ} (bp : BinPackingInstance m n)
    {σ : Equiv.Perm (Fin m)} (hσ : ∀ a : Fin m, bp.sizes (σ a) = bp.sizes a) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ capacityRow bp) *
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ hatPermMatrix σ) =
      (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ capacityRow bp := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, capacityRow_mul_hatPermMatrix bp hσ]

/-- Type 2 assignment-constraint covariance:
`(e ⊗ (0 1_m)) (1_n ⊗ M̂_σ) = (1₁ ⊗ M_σ) (e ⊗ (0 1_m))` (`main.tex:896-900`). -/
theorem kronecker_assign_itemPerm {m n : ℕ} (σ : Equiv.Perm (Fin m)) :
    (allOnesRow n ⊗ₖ zeroIdMat m) *
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ hatPermMatrix σ) =
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ σ.permMatrix ℝ) *
        (allOnesRow n ⊗ₖ zeroIdMat m) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  ext i r
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∑ k : Fin (m + 1), zeroIdMat m i k * hatPermMatrix σ k r =
      hatPermMatrix σ i.succ r := by
    rw [Finset.sum_eq_single i.succ]
    · simp [zeroIdMat]
    · intro k _ hk
      cases k using Fin.cases with
      | zero => simp [zeroIdMat]
      | succ a =>
        have hia : i ≠ a := fun h ↦ hk (congrArg Fin.succ h.symm)
        simp [zeroIdMat, hia]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hL]
  cases r using Fin.cases with
  | zero =>
    simp [hatPermMatrix_succ_zero, zeroIdMat]
  | succ j =>
    rw [Finset.sum_eq_single j]
    · simp [hatPermMatrix_succ_succ, zeroIdMat]
    · intro a _ haj
      simp [zeroIdMat, haj]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Every size-preserving item permutation `1_n ⊗ M̂_σ` lies in the symmetry group of `(BP)`
(`main.tex:878-903`). -/
theorem itemPermSymmetry_mem_symmetryGroup {m n : ℕ} (bp : BinPackingInstance m n)
    {σ : Equiv.Perm (Fin m)} (hσ : ∀ a : Fin m, bp.sizes (σ a) = bp.sizes a) :
    itemPermSymmetry n σ ∈ bp.toIntegerProgram.symmetryGroup := by
  rw [IntegerProgram.mem_symmetryGroup_iff, IntegerProgram.isSymmetry_iff]
  refine ⟨permMatrixOrthogonal_mem_permMatrixGroup (prodPerm 1 (hatPerm σ)), fun z hz ↦ ?_⟩
  let V : Matrix (Fin (m + 1)) (Fin n) ℝ := unflattenMat z
  have hzV : z = flattenMat V := (flattenMat_unflattenMat z).symm
  let V' : Matrix (Fin (m + 1)) (Fin n) ℝ :=
    Matrix.of fun r k ↦ V (hatPerm σ r) k
  have hact :
      ((itemPermSymmetry n σ : Matrix (Fin (n * (m + 1))) (Fin (n * (m + 1))) ℝ) *ᵥ z) =
        flattenMat V' := by
    rw [itemPermSymmetry, permMatrixOrthogonal_coe, Matrix.permMatrix_mulVec, hzV]
    ext idx
    rcases h : finProdFinEquiv.symm idx with ⟨k, r⟩
    have hidx : idx = finProdFinEquiv (k, r) := by rw [← h, Equiv.apply_symm_apply]
    rw [hidx]
    simp [flattenMat, V', prodPerm]
  have hobj : MvPolynomial.eval (flattenMat V') bp.toIntegerProgram.objective =
      MvPolynomial.eval (flattenMat V) bp.toIntegerProgram.objective := by
    rw [bp.toIntegerProgram_objective_eq, bp.toIntegerProgram_objective_eq,
      BinPackingInstance.objectiveMat_eq, BinPackingInstance.objectiveMat_eq]
    simp [V']
  rw [hact, hzV]
  refine ⟨hobj, ?_⟩
  have hdomV' : ∀ i, flattenMat V' i ∈ bp.toIntegerProgram.domain := by
    rw [← hact]
    exact permMatrix_mulVec_mem_domain
      (permMatrixOrthogonal_mem_permMatrixGroup (prodPerm 1 (hatPerm σ))) hz
  have hdomV : ∀ i, flattenMat V i ∈ bp.toIntegerProgram.domain := hzV ▸ hz
  have hsum_size : ∀ k : Fin n,
      ∑ i : Fin m, bp.sizes i * V' i.succ k = ∑ i : Fin m, bp.sizes i * V i.succ k := by
    intro k
    have h1 : ∀ i : Fin m, bp.sizes i * V' i.succ k = bp.sizes (σ i) * V (σ i).succ k := by
      intro i
      simp only [V', Matrix.of_apply, hatPerm_succ, hσ i]
    simp_rw [h1]
    exact Equiv.sum_comp σ (fun i ↦ bp.sizes i * V i.succ k)
  have hfeas_iff :
      bp.toIntegerProgram.IsFeasible (flattenMat V') ↔
        bp.toIntegerProgram.IsFeasible (flattenMat V) := by
    rw [bp.toIntegerProgram_isFeasible_iff, bp.toIntegerProgram_isFeasible_iff,
      bp.isFeasibleMat_iff, bp.isFeasibleMat_iff]
    constructor
    · rintro ⟨hy, hx, hcap, hassign⟩
      refine ⟨fun k ↦ by simpa [V'] using hy k,
        fun i k ↦ by simpa [V'] using hx (σ⁻¹ i) k,
        fun k ↦ ?_,
        fun i ↦ by simpa [V'] using hassign (σ⁻¹ i)⟩
      have hk := hcap k
      rw [hsum_size k] at hk
      simpa [V'] using hk
    · rintro ⟨hy, hx, hcap, hassign⟩
      refine ⟨fun k ↦ by simpa [V'] using hy k,
        fun i k ↦ by simpa [V'] using hx (σ i) k,
        fun k ↦ ?_,
        fun i ↦ by simpa [V'] using hassign (σ i)⟩
      rw [hsum_size k]
      simpa [V'] using hcap k
  rw [IntegerProgram.isFeasible_iff, IntegerProgram.isFeasible_iff] at hfeas_iff
  exact ⟨fun h ↦ (hfeas_iff.mp ⟨hdomV', h⟩).2, fun h ↦ (hfeas_iff.mpr ⟨hdomV, h⟩).2⟩

/-! ### Size Boundaries, Block-Preserving Subgroup, Isomorphism, and Cardinality -/

/-- Size boundaries `0 = i₀ < i₁ < ... < i_ℓ = m` partitioning sorted item sizes `s : Fin m → ℝ`
into `ℓ` contiguous equal-size blocks (`main.tex:863-870`, shifted from 1-indexed
`1 = i₁ < ... < i_{ℓ+1} = m + 1` to 0-indexed `Fin`). -/
structure SizeBoundaries {m : ℕ} (s : Fin m → ℝ) (ℓ : ℕ) where
  /-- Strictly increasing boundary indices `i₀, ..., i_ℓ`. -/
  bounds : Fin (ℓ + 1) → ℕ
  /-- Left endpoint `i₀ = 0`. -/
  bounds_zero : bounds 0 = 0
  /-- Right endpoint `i_ℓ = m`. -/
  bounds_last : bounds (Fin.last ℓ) = m
  /-- Strict monotonicity `i₀ < i₁ < ... < i_ℓ`. -/
  strictMono : StrictMono bounds
  /-- Sizes are constant on each block `[i_j, i_{j+1})`. -/
  const_on_block : ∀ (j : Fin ℓ) (a b : Fin m),
    bounds j.castSucc ≤ a.val → a.val < bounds j.succ →
    bounds j.castSucc ≤ b.val → b.val < bounds j.succ → s a = s b
  /-- Sizes strictly increase across every boundary `i_{j+1}`. -/
  strict_between_blocks : ∀ (j : Fin ℓ) (a b : Fin m),
    a.val < bounds j.succ → bounds j.succ ≤ b.val → s a < s b

/-- The `j`-th size block `{a : Fin m | i_j ≤ a < i_{j+1}}`. -/
def blockSet {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ) (j : Fin ℓ) : Set (Fin m) :=
  {a | sb.bounds j.castSucc ≤ a.val ∧ a.val < sb.bounds j.succ}

/-- Membership characterization for `blockSet`. -/
theorem mem_blockSet_iff {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ) (j : Fin ℓ)
    (a : Fin m) :
    a ∈ blockSet sb j ↔ sb.bounds j.castSucc ≤ a.val ∧ a.val < sb.bounds j.succ := by
  rfl

/-- Every boundary index satisfies `bounds k ≤ m`. -/
theorem SizeBoundaries.bounds_le {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ)
    (k : Fin (ℓ + 1)) : sb.bounds k ≤ m :=
  calc sb.bounds k
      ≤ sb.bounds (Fin.last ℓ) := sb.strictMono.monotone (Fin.le_last k)
    _ = m := sb.bounds_last

/-- Every block `[i_j, i_{j+1})` has positive length. -/
theorem SizeBoundaries.bounds_castSucc_lt_succ {m ℓ : ℕ} {s : Fin m → ℝ}
    (sb : SizeBoundaries s ℓ) (j : Fin ℓ) :
    sb.bounds j.castSucc < sb.bounds j.succ :=
  sb.strictMono Fin.castSucc_lt_succ

/-- The starting index `i_j` of block `j` as an element of `Fin m`. -/
def blockStart {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ) (j : Fin ℓ) : Fin m :=
  ⟨sb.bounds j.castSucc, lt_of_lt_of_le (sb.bounds_castSucc_lt_succ j) (sb.bounds_le j.succ)⟩

/-- Value of `blockStart`. -/
@[simp]
theorem blockStart_val {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ) (j : Fin ℓ) :
    (blockStart sb j).val = sb.bounds j.castSucc := by
  rfl

/-- `blockStart sb j` lies in `blockSet sb j`. -/
theorem blockStart_mem {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ) (j : Fin ℓ) :
    blockStart sb j ∈ blockSet sb j :=
  ⟨le_rfl, sb.bounds_castSucc_lt_succ j⟩

/-- Every index `a : Fin m` belongs to a unique block `j : Fin ℓ`. -/
theorem SizeBoundaries.existsUnique_block {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ)
    (a : Fin m) : ∃! j : Fin ℓ, a ∈ blockSet sb j := by
  have hex : ∃ j : Fin ℓ, a ∈ blockSet sb j := by
    let S : Finset (Fin (ℓ + 1)) := Finset.univ.filter fun k ↦ sb.bounds k ≤ a.val
    have h0 : (0 : Fin (ℓ + 1)) ∈ S := by
      simp [S, sb.bounds_zero]
    let kmax : Fin (ℓ + 1) := S.max' ⟨0, h0⟩
    have hkmax_le : sb.bounds kmax ≤ a.val := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0⟩)).2
    have hkmax_lt : kmax.val < ℓ := by
      by_contra hge
      have hval : kmax.val = ℓ := by omega
      have heq : kmax = Fin.last ℓ := Fin.ext (by simpa [Fin.val_last] using hval)
      rw [heq, sb.bounds_last] at hkmax_le
      omega
    let j : Fin ℓ := ⟨kmax.val, hkmax_lt⟩
    refine ⟨j, hkmax_le, ?_⟩
    by_contra hnotlt
    push Not at hnotlt
    have hmem : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotlt⟩
    have hle := S.le_max' j.succ hmem
    have hlt : kmax < j.succ := by
      change kmax.val < j.val + 1
      dsimp only [j]
      omega
    exact not_lt_of_ge hle hlt
  rcases hex with ⟨j, hj⟩
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : j'.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    have h1 : sb.bounds j'.succ ≤ sb.bounds j.castSucc := sb.strictMono.monotone hstep
    exact not_lt_of_ge (le_trans h1 hj.1) hj'.2
  · have hstep : j.succ ≤ j'.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    have h1 : sb.bounds j.succ ≤ sb.bounds j'.castSucc := sb.strictMono.monotone hstep
    exact not_lt_of_ge (le_trans h1 hj'.1) hj.2

/-- Two indices have equal size iff they belong to the same size block. -/
theorem SizeBoundaries.sizes_eq_iff_same_block {m ℓ : ℕ} {s : Fin m → ℝ}
    (sb : SizeBoundaries s ℓ) {a b : Fin m} {ja jb : Fin ℓ}
    (ha : a ∈ blockSet sb ja) (hb : b ∈ blockSet sb jb) :
    s a = s b ↔ ja = jb := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstep : ja.succ ≤ jb.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      have h1 : sb.bounds ja.succ ≤ b.val :=
        le_trans (sb.strictMono.monotone hstep) hb.1
      exact ne_of_lt (sb.strict_between_blocks ja a b ha.2 h1) heq
    · have hstep : jb.succ ≤ ja.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
      have h1 : sb.bounds jb.succ ≤ a.val :=
        le_trans (sb.strictMono.monotone hstep) ha.1
      exact ne_of_gt (sb.strict_between_blocks jb b a hb.2 h1) heq
  · rintro rfl
    exact sb.const_on_block ja a b ha.1 ha.2 hb.1 hb.2

/-- The block-preserving subgroup `S_{i₁, ..., i_{ℓ+1}} ≤ S_m` (`main.tex:870-875`). -/
def blockPreservingSubgroup {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ) :
    Subgroup (Equiv.Perm (Fin m)) where
  carrier := {σ | ∀ j : Fin ℓ, (σ : Fin m → Fin m) '' blockSet sb j = blockSet sb j}
  one_mem' := by intro j; simp
  mul_mem' := by
    intro σ τ hσ hτ j
    change ((σ : Fin m → Fin m) ∘ (τ : Fin m → Fin m)) '' blockSet sb j = blockSet sb j
    rw [Set.image_comp, hτ j, hσ j]
  inv_mem' := by
    intro σ hσ j
    have := congrArg (fun S ↦ ((σ⁻¹ : Equiv.Perm (Fin m)) : Fin m → Fin m) '' S) (hσ j)
    simpa [Set.image_image] using this.symm

/-- Exact characterization (`main.tex:876-878`): `σ ∈ S_{i₁, ..., i_{ℓ+1}} ↔ ∀ a, s (σ a) = s a`. -/
theorem mem_blockPreservingSubgroup_iff {m ℓ : ℕ} {s : Fin m → ℝ}
    (sb : SizeBoundaries s ℓ) (σ : Equiv.Perm (Fin m)) :
    σ ∈ blockPreservingSubgroup sb ↔ ∀ a : Fin m, s (σ a) = s a := by
  constructor
  · intro hσ a
    obtain ⟨j, hj, _⟩ := sb.existsUnique_block a
    have hmem : σ a ∈ blockSet sb j := by
      rw [← hσ j]
      exact Set.mem_image_of_mem σ hj
    exact (sb.sizes_eq_iff_same_block hmem hj).mpr rfl
  · intro hpres j
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨j', hj', _⟩ := sb.existsUnique_block (σ a)
      have hjeq : j' = j := (sb.sizes_eq_iff_same_block hj' ha).mp (hpres a)
      exact hjeq ▸ hj'
    · intro hb
      refine ⟨σ⁻¹ b, ?_, Equiv.apply_symm_apply σ b⟩
      obtain ⟨j', hj', _⟩ := sb.existsUnique_block (σ⁻¹ b)
      have hseq : s (σ⁻¹ b) = s b := by
        simpa using (hpres (σ⁻¹ b)).symm
      have hjeq : j' = j := (sb.sizes_eq_iff_same_block hj' hb).mp hseq
      exact hjeq ▸ hj'

/-- Map a local block index `t : Fin (i_{j+1} - i_j)` into `Fin m`. -/
def blockIndex {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ) (j : Fin ℓ)
    (t : Fin (sb.bounds j.succ - sb.bounds j.castSucc)) : Fin m :=
  ⟨sb.bounds j.castSucc + t.val, by
    have hle := sb.bounds_le j.succ
    have hlt := sb.bounds_castSucc_lt_succ j
    omega⟩

/-- Value of `blockIndex`. -/
@[simp]
theorem blockIndex_val {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ) (j : Fin ℓ)
    (t : Fin (sb.bounds j.succ - sb.bounds j.castSucc)) :
    (blockIndex sb j t).val = sb.bounds j.castSucc + t.val := by
  rfl

/-- `blockIndex sb j t` lies in `blockSet sb j`. -/
theorem blockIndex_mem {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ) (j : Fin ℓ)
    (t : Fin (sb.bounds j.succ - sb.bounds j.castSucc)) :
    blockIndex sb j t ∈ blockSet sb j := by
  have hlt := sb.bounds_castSucc_lt_succ j
  exact ⟨by dsimp [blockIndex]; omega, by dsimp [blockIndex]; omega⟩

/-- The unique block containing `a : Fin m`. -/
private noncomputable def blockOf {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ)
    (a : Fin m) : Fin ℓ :=
  (sb.existsUnique_block a).choose

private theorem blockOf_mem {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ) (a : Fin m) :
    a ∈ blockSet sb (blockOf sb a) :=
  (sb.existsUnique_block a).choose_spec.1

private theorem blockOf_eq_of_mem {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ)
    {a : Fin m} {j : Fin ℓ} (ha : a ∈ blockSet sb j) :
    blockOf sb a = j :=
  ((sb.existsUnique_block a).choose_spec.2 j ha).symm

/-- Apply a family of per-block permutations to `a : Fin m`. -/
private noncomputable def blockApply {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ)
    (f : ∀ j : Fin ℓ, Equiv.Perm (Fin (sb.bounds j.succ - sb.bounds j.castSucc)))
    (a : Fin m) : Fin m :=
  let j := blockOf sb a
  have hj : a ∈ blockSet sb j := blockOf_mem sb a
  blockIndex sb j (f j ⟨a.val - sb.bounds j.castSucc, by have := hj.1; have := hj.2; omega⟩)

private theorem blockApply_eq_of_mem {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ)
    (f : ∀ j : Fin ℓ, Equiv.Perm (Fin (sb.bounds j.succ - sb.bounds j.castSucc)))
    {a : Fin m} {j : Fin ℓ} (ha : a ∈ blockSet sb j) :
    blockApply sb f a =
      blockIndex sb j
        (f j ⟨a.val - sb.bounds j.castSucc, by have := ha.1; have := ha.2; omega⟩) := by
  have hEq : blockOf sb a = j := blockOf_eq_of_mem sb ha
  dsimp only [blockApply]
  generalize_proofs hpf
  revert hpf
  rw [hEq]
  intro hpf
  rfl

private theorem blockApply_blockIndex {m ℓ : ℕ} {s : Fin m → ℝ} (sb : SizeBoundaries s ℓ)
    (f : ∀ j : Fin ℓ, Equiv.Perm (Fin (sb.bounds j.succ - sb.bounds j.castSucc)))
    (j : Fin ℓ) (t : Fin (sb.bounds j.succ - sb.bounds j.castSucc)) :
    blockApply sb f (blockIndex sb j t) = blockIndex sb j (f j t) := by
  rw [blockApply_eq_of_mem sb f (blockIndex_mem sb j t)]
  congr 2
  apply Fin.ext
  simp

/-- Product isomorphism `S_{i₁, ..., i_{ℓ+1}} ≃* ∏ⱼ S_{i_{j+1} - i_j}` (`main.tex:1038-1040`). -/
noncomputable def blockPreservingSubgroupEquiv {m ℓ : ℕ} {s : Fin m → ℝ}
    (sb : SizeBoundaries s ℓ) :
    blockPreservingSubgroup sb ≃*
      ∀ j : Fin ℓ, Equiv.Perm (Fin (sb.bounds j.succ - sb.bounds j.castSucc)) := by
  classical
  let restrictBlock : blockPreservingSubgroup sb → ∀ j : Fin ℓ,
      Equiv.Perm (Fin (sb.bounds j.succ - sb.bounds j.castSucc)) := fun σ j ↦
    { toFun := fun t ↦
        ⟨(σ.1 (blockIndex sb j t)).val - sb.bounds j.castSucc, by
          have hmem : σ.1 (blockIndex sb j t) ∈ blockSet sb j := by
            rw [← σ.2 j]; exact Set.mem_image_of_mem σ.1 (blockIndex_mem sb j t)
          have h1 := hmem.1; have h2 := hmem.2; omega⟩
      invFun := fun t ↦
        ⟨((σ.1⁻¹ : Equiv.Perm (Fin m)) (blockIndex sb j t)).val - sb.bounds j.castSucc, by
          have hinv := (blockPreservingSubgroup sb).inv_mem σ.2
          have hmem : (σ.1⁻¹ : Equiv.Perm (Fin m)) (blockIndex sb j t) ∈ blockSet sb j := by
            rw [← hinv j]
            exact Set.mem_image_of_mem (σ.1⁻¹ : Equiv.Perm (Fin m)) (blockIndex_mem sb j t)
          have h1 := hmem.1; have h2 := hmem.2; omega⟩
      left_inv := fun t ↦ by
        apply Fin.ext
        have hmem : σ.1 (blockIndex sb j t) ∈ blockSet sb j := by
          rw [← σ.2 j]; exact Set.mem_image_of_mem σ.1 (blockIndex_mem sb j t)
        have hblk : blockIndex sb j ⟨(σ.1 (blockIndex sb j t)).val - sb.bounds j.castSucc, by
            have := hmem.1; have := hmem.2; omega⟩ = σ.1 (blockIndex sb j t) := by
          apply Fin.ext; rw [blockIndex_val]; dsimp only; have := hmem.1; omega
        change ((σ.1⁻¹ : Equiv.Perm (Fin m))
          (blockIndex sb j ⟨(σ.1 (blockIndex sb j t)).val - sb.bounds j.castSucc, _⟩)).val -
          sb.bounds j.castSucc = t.val
        rw [hblk]
        have hinv : (σ.1⁻¹ : Equiv.Perm (Fin m)) (σ.1 (blockIndex sb j t)) =
            blockIndex sb j t := by simp
        rw [hinv, blockIndex_val, Nat.add_sub_cancel_left]
      right_inv := fun t ↦ by
        apply Fin.ext
        have hinv := (blockPreservingSubgroup sb).inv_mem σ.2
        have hmem : (σ.1⁻¹ : Equiv.Perm (Fin m)) (blockIndex sb j t) ∈ blockSet sb j := by
          rw [← hinv j]
          exact Set.mem_image_of_mem (σ.1⁻¹ : Equiv.Perm (Fin m)) (blockIndex_mem sb j t)
        have hblk : blockIndex sb j
            ⟨((σ.1⁻¹ : Equiv.Perm (Fin m)) (blockIndex sb j t)).val - sb.bounds j.castSucc, by
              have := hmem.1; have := hmem.2; omega⟩ =
            (σ.1⁻¹ : Equiv.Perm (Fin m)) (blockIndex sb j t) := by
          apply Fin.ext; rw [blockIndex_val]; dsimp only; have := hmem.1; omega
        change (σ.1 (blockIndex sb j
          ⟨((σ.1⁻¹ : Equiv.Perm (Fin m)) (blockIndex sb j t)).val - sb.bounds j.castSucc, _⟩)).val -
          sb.bounds j.castSucc = t.val
        rw [hblk]
        have happ : σ.1 ((σ.1⁻¹ : Equiv.Perm (Fin m)) (blockIndex sb j t)) =
            blockIndex sb j t := by simp
        rw [happ, blockIndex_val, Nat.add_sub_cancel_left] }
  let assemble : (∀ j : Fin ℓ, Equiv.Perm (Fin (sb.bounds j.succ - sb.bounds j.castSucc))) →
      blockPreservingSubgroup sb := fun f ↦
    let e : Equiv.Perm (Fin m) :=
      { toFun := blockApply sb f
        invFun := blockApply sb (fun j ↦ (f j)⁻¹)
        left_inv := fun a ↦ by
          let j := blockOf sb a
          have hj : a ∈ blockSet sb j := blockOf_mem sb a
          let t : Fin (sb.bounds j.succ - sb.bounds j.castSucc) :=
            ⟨a.val - sb.bounds j.castSucc, by have := hj.1; have := hj.2; omega⟩
          have ha : a = blockIndex sb j t := by
            apply Fin.ext; rw [blockIndex_val]; dsimp only [t]; have := hj.1; omega
          rw [ha, blockApply_blockIndex, blockApply_blockIndex]
          have hcancel : (f j)⁻¹ (f j t) = t := by simp
          rw [hcancel]
        right_inv := fun a ↦ by
          let j := blockOf sb a
          have hj : a ∈ blockSet sb j := blockOf_mem sb a
          let t : Fin (sb.bounds j.succ - sb.bounds j.castSucc) :=
            ⟨a.val - sb.bounds j.castSucc, by have := hj.1; have := hj.2; omega⟩
          have ha : a = blockIndex sb j t := by
            apply Fin.ext; rw [blockIndex_val]; dsimp only [t]; have := hj.1; omega
          rw [ha, blockApply_blockIndex, blockApply_blockIndex]
          have hcancel : f j ((f j)⁻¹ t) = t := by simp
          rw [hcancel] }
    ⟨e, by
      rw [mem_blockPreservingSubgroup_iff]
      intro a
      let j := blockOf sb a
      have hj : a ∈ blockSet sb j := blockOf_mem sb a
      have hmem : e a ∈ blockSet sb j := by
        change blockApply sb f a ∈ blockSet sb j
        rw [blockApply_eq_of_mem sb f hj]
        exact blockIndex_mem sb j _
      exact (sb.sizes_eq_iff_same_block hmem hj).mpr rfl⟩
  refine
    { toFun := restrictBlock
      invFun := assemble
      left_inv := fun σ ↦ by
        apply Subtype.ext
        refine Equiv.ext fun a ↦ ?_
        let j := blockOf sb a
        have hj : a ∈ blockSet sb j := blockOf_mem sb a
        let t : Fin (sb.bounds j.succ - sb.bounds j.castSucc) :=
          ⟨a.val - sb.bounds j.castSucc, by have := hj.1; have := hj.2; omega⟩
        have ha : a = blockIndex sb j t := by
          apply Fin.ext; rw [blockIndex_val]; dsimp only [t]; have := hj.1; omega
        change blockApply sb (restrictBlock σ) a = σ.1 a
        rw [ha, blockApply_blockIndex]
        have hmem : σ.1 (blockIndex sb j t) ∈ blockSet sb j := by
          rw [← σ.2 j]; exact Set.mem_image_of_mem σ.1 (blockIndex_mem sb j t)
        apply Fin.ext
        change sb.bounds j.castSucc + ((σ.1 (blockIndex sb j t)).val - sb.bounds j.castSucc) =
          (σ.1 (blockIndex sb j t)).val
        have := hmem.1
        omega
      right_inv := fun f ↦ by
        funext j
        refine Equiv.ext fun t ↦ ?_
        apply Fin.ext
        change (blockApply sb f (blockIndex sb j t)).val - sb.bounds j.castSucc = (f j t).val
        rw [blockApply_blockIndex, blockIndex_val, Nat.add_sub_cancel_left]
      map_mul' := fun σ τ ↦ by
        funext j
        refine Equiv.ext fun t ↦ ?_
        apply Fin.ext
        have hmem : τ.1 (blockIndex sb j t) ∈ blockSet sb j := by
          rw [← τ.2 j]; exact Set.mem_image_of_mem τ.1 (blockIndex_mem sb j t)
        have hblk : blockIndex sb j ⟨(τ.1 (blockIndex sb j t)).val - sb.bounds j.castSucc, by
            have := hmem.1; have := hmem.2; omega⟩ = τ.1 (blockIndex sb j t) := by
          apply Fin.ext; rw [blockIndex_val]; dsimp only; have := hmem.1; omega
        change ((σ.1 (τ.1 (blockIndex sb j t))).val - sb.bounds j.castSucc) =
          (σ.1 (blockIndex sb j ⟨(τ.1 (blockIndex sb j t)).val - sb.bounds j.castSucc, _⟩)).val -
            sb.bounds j.castSucc
        rw [hblk] }

/-- Evaluation formula for `blockPreservingSubgroupEquiv`. -/
theorem blockPreservingSubgroupEquiv_apply_val {m ℓ : ℕ} {s : Fin m → ℝ}
    (sb : SizeBoundaries s ℓ) (σ : blockPreservingSubgroup sb) (j : Fin ℓ)
    (t : Fin (sb.bounds j.succ - sb.bounds j.castSucc)) :
    (blockPreservingSubgroupEquiv sb σ j t).val =
      (σ.1 (blockIndex sb j t)).val - sb.bounds j.castSucc := by
  rfl

/-- Exact cardinality of `S_{i₁, ..., i_{ℓ+1}}`: `∏_{j=1}^ℓ (i_{j+1} - i_j)!`
(repaired factorial formula for `main.tex:1034-1039`). -/
theorem card_blockPreservingSubgroup {m ℓ : ℕ} {s : Fin m → ℝ}
    (sb : SizeBoundaries s ℓ) [Fintype (blockPreservingSubgroup sb)] :
    Fintype.card (blockPreservingSubgroup sb) =
      ∏ j : Fin ℓ, (sb.bounds j.succ - sb.bounds j.castSucc).factorial := by
  classical
  rw [Fintype.card_congr (blockPreservingSubgroupEquiv sb).toEquiv, Fintype.card_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_perm, Fintype.card_fin]

end Papers.arxiv_2602_08297

end
