module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bachmayr, Sebastian Krämer, Max
   Pfeffer, "Low-rank eigenvalue solvers for block-sparse matrix product states",
   arXiv:2604.16118v1, https://arxiv.org/abs/2604.16118. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Truncation
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Second Quantization, Fermionic Operators, and Block-Sparse Fock Sectors

Formalization of the second-quantized fermionic Fock space, Jordan–Wigner annihilation and creation
operators, canonical anticommutation relations (CAR), the particle number operator, the
`N`-particle sector subspace `F_N^K`, particle-number-preserving one- and two-particle Hamiltonian
operators, and the block-sparse matrix product state (MPS) sector-range structure from
`arXiv:2604.16118v1`.

## Main declarations

- `fermionWeight`, `occCount`, `occCount_le`, `occCount_eq_card_filter`.
- `jordanS`, `jordanA`, `jordanI`, and their elementary algebraic relations.
- `kronProdMatrix`, `kronProdMatrix_mul`, `kronProdMatrix_transpose`, `kronProdMatrix_one`,
  `kronProdMatrix_diagonal`.
- `jordanFactor`, `annihOp`, `creatOp`, `annihOp_mul_creatOp_add`, `creatOp_mul_creatOp_add`,
  `annihOp_mul_annihOp_add`, `annihOp_mul_self`, `creatOp_mul_self`,
  `creatOp_mul_annihOp_eq_diagonal`.
- `particleNumOp`, `particleNumOp_eq_diagonal`, `fockSectorSubmodule`,
  `mem_fockSectorSubmodule_iff`, `mem_fockSectorSubmodule_iff_eigen`,
  `finrank_fockSectorSubmodule`, `fockSectorSubmodule_nontrivial`,
  `two_le_finrank_fockSectorSubmodule`.
- `oneParticleOp`, `twoParticleOp`, `hamiltonianOp`, `oneParticleOp_diag_eq_diagonal`,
  `oneParticleOp_mapsTo_sector`, `twoParticleOp_mapsTo_sector`, `hamiltonianOp_mapsTo_sector`,
  `isHermitian_oneParticleOp`, `isHermitian_twoParticleOp`, `isHermitian_hamiltonianOp`.
- `sectorRange`, `mem_sectorRange_iff`, `sectorRange_generic`, `prefix_occCount_mem_sectorRange`,
  `bond_eq_of_core_unocc_ne_zero`, `bond_eq_of_core_occ_ne_zero`, `core_unocc_or_occ_eq_zero`,
  `eval_mem_fockSectorSubmodule_of_isSectorGradedTT`,
  `eval_mem_fockSectorSubmodule_of_bond_mem_sectorRange`.
- `sectorRange_five_two`, `example52TT`, `example52Bond`, `isSectorGradedTT_example52TT`,
  `example52TT_eval`, `example52TT_eval_mem_fockSectorSubmodule`, `example52TT_eval_ne_zero`.

## Source correspondence

Corresponds to `BKPsqpinvit.tex` (`arXiv:2604.16118v1`):
- Section 1.1 (`eq:hamil`, `def:anniloperator`, `eq:elementarycomponents`, `eq:anticomm`,
  L435–486): `fermionWeight`, `occCount`, `jordanS`, `jordanA`, `jordanI`, `jordanFactor`,
  `annihOp`, `creatOp`, `annihOp_mul_creatOp_add`, `creatOp_mul_creatOp_add`,
  `annihOp_mul_annihOp_add`, `particleNumOp`, `particleNumOp_eq_diagonal`, `fockSectorSubmodule`,
  `mem_fockSectorSubmodule_iff`, `oneParticleOp`, `twoParticleOp`, `hamiltonianOp`.
- Section `\label{sec:blockstructure}` (`eq:blockstructure`, L632–720): `sectorRange`,
  `mem_sectorRange_iff`, `sectorRange_generic`, `bond_eq_of_core_unocc_ne_zero`,
  `bond_eq_of_core_occ_ne_zero`, `core_unocc_or_occ_eq_zero`,
  `eval_mem_fockSectorSubmodule_of_isSectorGradedTT`,
  `eval_mem_fockSectorSubmodule_of_bond_mem_sectorRange`, `sectorRange_five_two`, `example52TT`,
  `oneParticleOp_mapsTo_sector`, `twoParticleOp_mapsTo_sector`, `hamiltonianOp_mapsTo_sector`.

## Formalization Notes

None in the sections formalized here.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2604_16118

/-! ### 1. Fermion Weight and Occupation Numbers -/

section Occupation

/-- Additive fermion occupation weight mapping `0` to `0` and `1` to `1`. -/
def fermionWeight : Fin 2 → ℕ := fun b ↦ b.1
/-- Definitional expansion of `fermionWeight`. -/
theorem fermionWeight_def : fermionWeight = fun b : Fin 2 ↦ b.1 := by rfl
/-- Pointwise evaluation of `fermionWeight`. -/
theorem fermionWeight_apply (b : Fin 2) : fermionWeight b = b.1 := by rfl
@[simp] theorem fermionWeight_zero : fermionWeight 0 = 0 := by rfl
@[simp] theorem fermionWeight_one : fermionWeight 1 = 1 := by rfl
/-- Every orbital occupation weight is at most `1`. -/
theorem fermionWeight_le_one (b : Fin 2) : fermionWeight b ≤ 1 := by fin_cases b <;> decide

/-- Total particle occupation number `∑ i, (α i).1` of a binary configuration `α : Fin K → Fin 2`.
-/
def occCount {K : ℕ} (α : Fin K → Fin 2) : ℕ := ∑ i : Fin K, (α i).1
/-- Definitional expansion of `occCount`. -/
theorem occCount_def {K : ℕ} (α : Fin K → Fin 2) : occCount α = ∑ i : Fin K, (α i).1 := by rfl
/-- `occCount α` coincides with the additive `fermionWeight` sum over `Fin K`. -/
theorem occCount_eq_sum_fermionWeight {K : ℕ} (α : Fin K → Fin 2) :
    occCount α = ∑ i : Fin K, fermionWeight (α i) := by rfl
/-- The occupation count of any configuration on `K` orbitals is at most `K`. -/
theorem occCount_le {K : ℕ} (α : Fin K → Fin 2) : occCount α ≤ K := by
  rw [occCount_eq_sum_fermionWeight]
  exact (Finset.sum_le_sum fun i _ ↦ fermionWeight_le_one (α i)).trans_eq (by simp)
/-- The occupation count equals the cardinality of the set of occupied orbitals. -/
theorem occCount_eq_card_filter {K : ℕ} (α : Fin K → Fin 2) :
    occCount α = (Finset.univ.filter fun i : Fin K ↦ α i = 1).card := by
  rw [occCount_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : α i = 0 ∨ α i = 1 := by omega
  rcases hb with h | h <;> simp [h]

end Occupation

/-! ### 2. Elementary 2×2 Jordan–Wigner Matrices -/

section ElementaryMatrices

/-- Elementary Jordan–Wigner sign matrix `S = diag(1, -1)`. -/
noncomputable def jordanS : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
/-- Definitional expansion of `jordanS`. -/
theorem jordanS_def :
    jordanS = Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 else -1) else 0 := by rfl
@[simp] theorem jordanS_apply (i j : Fin 2) :
    jordanS i j = if i = j then (if i = 0 then 1 else -1) else 0 := by rfl

/-- Elementary single-orbital annihilation matrix `A` with unique nonzero entry `A 0 1 = 1`. -/
def jordanA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
/-- Definitional expansion of `jordanA`. -/
theorem jordanA_def :
    jordanA = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0 := by rfl
@[simp] theorem jordanA_apply (i j : Fin 2) :
    jordanA i j = if i = 0 ∧ j = 1 then 1 else 0 := by rfl

/-- Elementary `2 × 2` identity matrix `I`. -/
def jordanI : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Definitional expansion of `jordanI`. -/
theorem jordanI_def : jordanI = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
@[simp] theorem jordanI_apply (i j : Fin 2) : jordanI i j = if i = j then 1 else 0 := by
  rw [jordanI_def, Matrix.one_apply]

/-- `jordanS` is symmetric. -/
theorem jordanS_transpose : jordanSᵀ = jordanS := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- `jordanI` is symmetric. -/
theorem jordanI_transpose : jordanIᵀ = jordanI := by rw [jordanI_def, Matrix.transpose_one]
/-- `jordanS` is an involution: `S * S = 1`. -/
theorem jordanS_mul_jordanS : jordanS * jordanS = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
/-- `jordanA` is nilpotent of index two: `A * A = 0`. -/
theorem jordanA_mul_jordanA : jordanA * jordanA = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
/-- The transpose `Aᵀ` is nilpotent of index two: `Aᵀ * Aᵀ = 0`. -/
theorem jordanA_transpose_mul_jordanA_transpose : jordanAᵀ * jordanAᵀ = 0 := by
  rw [← Matrix.transpose_mul, jordanA_mul_jordanA, Matrix.transpose_zero]
/-- Sign-annihilation relation `S * A = A`. -/
theorem jordanS_mul_jordanA : jordanS * jordanA = jordanA := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
/-- Anticommutation sign relation `A * S = -A`. -/
theorem jordanA_mul_jordanS : jordanA * jordanS = -jordanA := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
/-- Sign-creation relation `S * Aᵀ = -Aᵀ`. -/
theorem jordanS_mul_jordanA_transpose : jordanS * jordanAᵀ = -jordanAᵀ := by
  have h := congrArg Matrix.transpose jordanA_mul_jordanS
  rwa [Matrix.transpose_mul, jordanS_transpose, Matrix.transpose_neg] at h
/-- Creation-sign relation `Aᵀ * S = Aᵀ`. -/
theorem jordanA_transpose_mul_jordanS : jordanAᵀ * jordanS = jordanAᵀ := by
  have h := congrArg Matrix.transpose jordanS_mul_jordanA
  rwa [Matrix.transpose_mul, jordanS_transpose] at h
/-- Elementary single-site canonical anticommutation identity `A * Aᵀ + Aᵀ * A = 1`. -/
theorem jordanA_mul_jordanA_transpose_add : jordanA * jordanAᵀ + jordanAᵀ * jordanA = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
/-- Entrywise formula for the single-site number matrix `Aᵀ * A = diag(0, 1)`. -/
theorem jordanA_transpose_mul_jordanA_apply (i j : Fin 2) :
    (jordanAᵀ * jordanA) i j = if i = j then (if i = 1 then 1 else 0) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

end ElementaryMatrices

/-! ### 3. Kronecker-Product Matrices, Annihilation & Creation Operators, and CAR -/

section JordanWigner

/-- `K`-fold Kronecker product matrix of a family `F : Fin K → Matrix (Fin 2) (Fin 2) ℝ`. -/
noncomputable def kronProdMatrix {K : ℕ} (F : Fin K → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
  Matrix.of fun α β ↦ ∏ k : Fin K, F k (α k) (β k)
/-- Definitional expansion of `kronProdMatrix`. -/
theorem kronProdMatrix_def {K : ℕ} (F : Fin K → Matrix (Fin 2) (Fin 2) ℝ) :
    kronProdMatrix F = Matrix.of fun α β ↦ ∏ k : Fin K, F k (α k) (β k) := by rfl
@[simp] theorem kronProdMatrix_apply {K : ℕ} (F : Fin K → Matrix (Fin 2) (Fin 2) ℝ)
    (α β : Fin K → Fin 2) : kronProdMatrix F α β = ∏ k : Fin K, F k (α k) (β k) := by rfl

/-- Kronecker-factor multiplication law `(⊗_k F_k) * (⊗_k G_k) = ⊗_k (F_k * G_k)`. -/
theorem kronProdMatrix_mul {K : ℕ} (F G : Fin K → Matrix (Fin 2) (Fin 2) ℝ) :
    kronProdMatrix F * kronProdMatrix G = kronProdMatrix (fun k ↦ F k * G k) := by
  ext α β; rw [Matrix.mul_apply, kronProdMatrix_apply]
  calc ∑ γ : Fin K → Fin 2, kronProdMatrix F α γ * kronProdMatrix G γ β
      = ∑ γ : Fin K → Fin 2, ∏ k : Fin K, F k (α k) (γ k) * G k (γ k) (β k) :=
        Finset.sum_congr rfl fun γ _ ↦ by
          rw [kronProdMatrix_apply, kronProdMatrix_apply, ← Finset.prod_mul_distrib]
    _ = ∏ k : Fin K, ∑ c : Fin 2, F k (α k) c * G k c (β k) :=
        (Fintype.prod_sum fun k c ↦ F k (α k) c * G k c (β k)).symm
    _ = ∏ k : Fin K, (F k * G k) (α k) (β k) :=
        Finset.prod_congr rfl fun k _ ↦ (Matrix.mul_apply ..).symm

/-- Transposing a Kronecker product matrix transposes each site factor. -/
theorem kronProdMatrix_transpose {K : ℕ} (F : Fin K → Matrix (Fin 2) (Fin 2) ℝ) :
    (kronProdMatrix F)ᵀ = kronProdMatrix (fun k ↦ (F k)ᵀ) := by
  ext α β; simp only [Matrix.transpose_apply, kronProdMatrix_apply]

/-- The Kronecker product of diagonal `2 × 2` matrices is diagonal with product entries. -/
theorem kronProdMatrix_diagonal {K : ℕ} (d : Fin K → Fin 2 → ℝ) :
    kronProdMatrix (fun k ↦ Matrix.diagonal (d k)) =
      Matrix.diagonal (fun α ↦ ∏ k : Fin K, d k (α k)) := by
  ext α β; rw [kronProdMatrix_apply, Matrix.diagonal_apply]
  by_cases h : α = β
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨k, hk⟩ : ∃ k : Fin K, α k ≠ β k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- The Kronecker product of identity matrices is the identity matrix. -/
theorem kronProdMatrix_one (K : ℕ) :
    kronProdMatrix (fun _ : Fin K ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  have h1 : (fun _ : Fin K ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      fun _ ↦ Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by ext; simp [Matrix.diagonal_one]
  rw [h1, kronProdMatrix_diagonal]; simp [Matrix.diagonal_one]

/-- A Kronecker product vanishes if any site factor is zero. -/
theorem kronProdMatrix_eq_zero_of_exists_zero {K : ℕ} {F : Fin K → Matrix (Fin 2) (Fin 2) ℝ}
    {k : Fin K} (hk : F k = 0) : kronProdMatrix F = 0 := by
  ext α β; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private lemma kronProdMatrix_neg_of_eq_except {K : ℕ} {F G : Fin K → Matrix (Fin 2) (Fin 2) ℝ}
    (k₀ : Fin K) (h₀ : F k₀ = -G k₀) (h : ∀ k ≠ k₀, F k = G k) :
    kronProdMatrix F = -kronProdMatrix G := by
  ext α β
  rw [Matrix.neg_apply, kronProdMatrix_apply, kronProdMatrix_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
  have hrest : ∏ k ∈ Finset.univ.erase k₀, F k (α k) (β k) =
      ∏ k ∈ Finset.univ.erase k₀, G k (α k) (β k) :=
    Finset.prod_congr rfl fun k hk ↦ by rw [h k (Finset.ne_of_mem_erase hk)]
  rw [h₀, Matrix.neg_apply, hrest, neg_mul]

private lemma kronProdMatrix_add_of_eq_except {K : ℕ} {F G H : Fin K → Matrix (Fin 2) (Fin 2) ℝ}
    (k₀ : Fin K) (h₀ : F k₀ + G k₀ = H k₀) (hF : ∀ k ≠ k₀, F k = H k)
    (hG : ∀ k ≠ k₀, G k = H k) : kronProdMatrix F + kronProdMatrix G = kronProdMatrix H := by
  ext α β
  rw [Matrix.add_apply, kronProdMatrix_apply, kronProdMatrix_apply, kronProdMatrix_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
  have hFr : ∏ k ∈ Finset.univ.erase k₀, F k (α k) (β k) =
      ∏ k ∈ Finset.univ.erase k₀, H k (α k) (β k) :=
    Finset.prod_congr rfl fun k hk ↦ by rw [hF k (Finset.ne_of_mem_erase hk)]
  have hGr : ∏ k ∈ Finset.univ.erase k₀, G k (α k) (β k) =
      ∏ k ∈ Finset.univ.erase k₀, H k (α k) (β k) :=
    Finset.prod_congr rfl fun k hk ↦ by rw [hG k (Finset.ne_of_mem_erase hk)]
  rw [hFr, hGr, ← add_mul, ← Matrix.add_apply, h₀]

/-- The `k`-th `2 × 2` Jordan–Wigner factor of the orbital-`i` annihilation operator:
`S` for `k < i`, `A` for `k = i`, and `I` for `k > i`. -/
noncomputable def jordanFactor {K : ℕ} (i k : Fin K) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k < i then jordanS else if k = i then jordanA else jordanI
/-- Definitional expansion of `jordanFactor`. -/
theorem jordanFactor_def {K : ℕ} (i k : Fin K) :
    jordanFactor i k = if k < i then jordanS else if k = i then jordanA else jordanI := by rfl
@[simp] theorem jordanFactor_of_lt {K : ℕ} {i k : Fin K} (h : k < i) :
    jordanFactor i k = jordanS := by rw [jordanFactor_def, ite_eq_left h]
@[simp] theorem jordanFactor_self {K : ℕ} (i : Fin K) : jordanFactor i i = jordanA := by
  rw [jordanFactor_def, ite_eq_right (lt_irrefl i), ite_eq_left rfl]
@[simp] theorem jordanFactor_of_gt {K : ℕ} {i k : Fin K} (h : i < k) :
    jordanFactor i k = jordanI := by
  rw [jordanFactor_def, ite_eq_right (not_lt_of_gt h), ite_eq_right (ne_of_gt h)]

/-- Fermionic annihilation operator `a_i` on `K` orbitals in the Jordan–Wigner representation. -/
noncomputable def annihOp (K : ℕ) (i : Fin K) : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
  kronProdMatrix (jordanFactor i)
/-- Definitional expansion of `annihOp`. -/
theorem annihOp_def (K : ℕ) (i : Fin K) : annihOp K i = kronProdMatrix (jordanFactor i) := by rfl
@[simp] theorem annihOp_apply (K : ℕ) (i : Fin K) (α β : Fin K → Fin 2) :
    annihOp K i α β = ∏ k : Fin K, jordanFactor i k (α k) (β k) := by rfl

/-- Fermionic creation operator `a_i^* = a_iᵀ` on `K` orbitals. -/
noncomputable def creatOp (K : ℕ) (i : Fin K) : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
  (annihOp K i)ᵀ
/-- Definitional expansion of `creatOp`. -/
theorem creatOp_def (K : ℕ) (i : Fin K) : creatOp K i = (annihOp K i)ᵀ := by rfl
/-- Kronecker-product expansion of the creation operator `a_i^*`. -/
theorem creatOp_eq_kronProdMatrix (K : ℕ) (i : Fin K) :
    creatOp K i = kronProdMatrix (fun k ↦ (jordanFactor i k)ᵀ) := by
  rw [creatOp_def, annihOp_def, kronProdMatrix_transpose]
@[simp] theorem creatOp_apply (K : ℕ) (i : Fin K) (α β : Fin K → Fin 2) :
    creatOp K i α β = ∏ k : Fin K, (jordanFactor i k)ᵀ (α k) (β k) := by
  rw [creatOp_eq_kronProdMatrix, kronProdMatrix_apply]
@[simp] theorem creatOp_transpose (K : ℕ) (i : Fin K) : (creatOp K i)ᵀ = annihOp K i := by
  rw [creatOp_def, Matrix.transpose_transpose]
@[simp] theorem annihOp_transpose (K : ℕ) (i : Fin K) : (annihOp K i)ᵀ = creatOp K i := by rfl

/-- Nilpotency of each annihilation operator: `a_i * a_i = 0`. -/
theorem annihOp_mul_self (K : ℕ) (i : Fin K) : annihOp K i * annihOp K i = 0 := by
  rw [annihOp_def, kronProdMatrix_mul]
  exact kronProdMatrix_eq_zero_of_exists_zero (k := i)
    (by rw [jordanFactor_self, jordanA_mul_jordanA])

/-- Nilpotency of each creation operator: `a_i^* * a_i^* = 0`. -/
theorem creatOp_mul_self (K : ℕ) (i : Fin K) : creatOp K i * creatOp K i = 0 := by
  have h := congrArg Matrix.transpose (annihOp_mul_self K i)
  rwa [Matrix.transpose_mul, annihOp_transpose, Matrix.transpose_zero] at h

private lemma annihOp_mul_annihOp_add_of_lt {K : ℕ} {i j : Fin K} (hij : i < j) :
    annihOp K i * annihOp K j + annihOp K j * annihOp K i = 0 := by
  rw [annihOp_def, annihOp_def, kronProdMatrix_mul, kronProdMatrix_mul]
  have hneg : kronProdMatrix (fun k ↦ jordanFactor i k * jordanFactor j k) =
      -kronProdMatrix (fun k ↦ jordanFactor j k * jordanFactor i k) := by
    refine kronProdMatrix_neg_of_eq_except i ?_ fun k hk ↦ ?_
    · rw [jordanFactor_self, jordanFactor_of_lt hij, jordanA_mul_jordanS, jordanS_mul_jordanA]
    · rcases lt_or_gt_of_ne hk with hki | hik
      · rw [jordanFactor_of_lt hki, jordanFactor_of_lt (lt_trans hki hij)]
      · rw [jordanFactor_of_gt hik, jordanI_def, Matrix.one_mul, Matrix.mul_one]
  rw [hneg, neg_add_cancel]

/-- Canonical anticommutation relation `a_i a_j + a_j a_i = 0` for annihilation operators. -/
theorem annihOp_mul_annihOp_add (K : ℕ) (i j : Fin K) :
    annihOp K i * annihOp K j + annihOp K j * annihOp K i = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact annihOp_mul_annihOp_add_of_lt hij
  · rw [annihOp_mul_self, add_zero]
  · rw [add_comm]; exact annihOp_mul_annihOp_add_of_lt hji

/-- Canonical anticommutation relation `a_i^* a_j^* + a_j^* a_i^* = 0` for creation operators. -/
theorem creatOp_mul_creatOp_add (K : ℕ) (i j : Fin K) :
    creatOp K i * creatOp K j + creatOp K j * creatOp K i = 0 := by
  have h := congrArg Matrix.transpose (annihOp_mul_annihOp_add K j i)
  rwa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, annihOp_transpose,
    annihOp_transpose, Matrix.transpose_zero] at h

private lemma annihOp_mul_creatOp_add_of_lt {K : ℕ} {i j : Fin K} (hij : i < j) :
    annihOp K i * creatOp K j + creatOp K j * annihOp K i = 0 := by
  rw [annihOp_def, creatOp_eq_kronProdMatrix, kronProdMatrix_mul, kronProdMatrix_mul]
  have hneg : kronProdMatrix (fun k ↦ jordanFactor i k * (jordanFactor j k)ᵀ) =
      -kronProdMatrix (fun k ↦ (jordanFactor j k)ᵀ * jordanFactor i k) := by
    refine kronProdMatrix_neg_of_eq_except i ?_ fun k hk ↦ ?_
    · rw [jordanFactor_self, jordanFactor_of_lt hij, jordanS_transpose, jordanA_mul_jordanS,
        jordanS_mul_jordanA]
    · rcases lt_or_gt_of_ne hk with hki | hik
      · rw [jordanFactor_of_lt hki, jordanFactor_of_lt (lt_trans hki hij), jordanS_transpose]
      · rw [jordanFactor_of_gt hik, jordanI_def, Matrix.one_mul, Matrix.mul_one]
  rw [hneg, neg_add_cancel]

/-- Canonical anticommutation relation `a_i a_j^* + a_j^* a_i = δ_{ij} I`. -/
theorem annihOp_mul_creatOp_add (K : ℕ) (i j : Fin K) :
    annihOp K i * creatOp K j + creatOp K j * annihOp K i = if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_right (ne_of_lt hij)]; exact annihOp_mul_creatOp_add_of_lt hij
  · rw [ite_eq_left rfl, annihOp_def, creatOp_eq_kronProdMatrix, kronProdMatrix_mul,
      kronProdMatrix_mul, ← kronProdMatrix_one K]
    refine kronProdMatrix_add_of_eq_except i ?_ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [jordanFactor_self, jordanA_mul_jordanA_transpose_add]
    · rcases lt_or_gt_of_ne hk with hki | hik
      · rw [jordanFactor_of_lt hki, jordanS_transpose, jordanS_mul_jordanS]
      · rw [jordanFactor_of_gt hik, jordanI_transpose, jordanI_def, Matrix.mul_one]
    · rcases lt_or_gt_of_ne hk with hki | hik
      · rw [jordanFactor_of_lt hki, jordanS_transpose, jordanS_mul_jordanS]
      · rw [jordanFactor_of_gt hik, jordanI_transpose, jordanI_def, Matrix.mul_one]
  · rw [ite_eq_right (ne_of_gt hji)]
    have h := congrArg Matrix.transpose (annihOp_mul_creatOp_add_of_lt hji)
    rwa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, creatOp_transpose,
      annihOp_transpose, Matrix.transpose_zero] at h

/-- Single-orbital number operator `a_i^* a_i` is diagonal with entries `1` when `α i = 1` and `0`
otherwise. -/
theorem creatOp_mul_annihOp_eq_diagonal (K : ℕ) (i : Fin K) :
    creatOp K i * annihOp K i = Matrix.diagonal (fun α ↦ if α i = 1 then 1 else 0) := by
  rw [creatOp_eq_kronProdMatrix, annihOp_def, kronProdMatrix_mul]
  let d : Fin K → Fin 2 → ℝ := fun k b ↦ if k = i then (if b = 1 then 1 else 0) else 1
  have hfac :
      (fun k ↦ (jordanFactor i k)ᵀ * jordanFactor i k) = fun k ↦ Matrix.diagonal (d k) := by
    funext k
    rcases lt_trichotomy k i with hki | rfl | hik
    · rw [jordanFactor_of_lt hki, jordanS_transpose, jordanS_mul_jordanS]
      ext a b; simp [d, ne_of_lt hki, Matrix.one_apply, Matrix.diagonal_apply]
    · rw [jordanFactor_self]
      ext a b
      rw [jordanA_transpose_mul_jordanA_apply, Matrix.diagonal_apply]
      simp only [d, ↓reduceIte]
    · rw [jordanFactor_of_gt hik, jordanI_transpose, jordanI_def, Matrix.mul_one]
      ext a b; simp [d, ne_of_gt hik, Matrix.one_apply, Matrix.diagonal_apply]
  rw [hfac, kronProdMatrix_diagonal]; congr 1; funext α; simp [d]

end JordanWigner

/-! ### 4. Particle Number Operator and `N`-Particle Fock Subspace -/

section ParticleNumber

/-- Total particle number operator `P = ∑ i, a_i^* a_i` on `K`-orbital Fock space. -/
noncomputable def particleNumOp (K : ℕ) : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
  ∑ i : Fin K, creatOp K i * annihOp K i
/-- Definitional expansion of `particleNumOp`. -/
theorem particleNumOp_def (K : ℕ) :
    particleNumOp K = ∑ i : Fin K, creatOp K i * annihOp K i := by rfl

/-- The particle number operator `P` is diagonal with eigenvalue `occCount α` on configuration `α`.
-/
theorem particleNumOp_eq_diagonal (K : ℕ) :
    particleNumOp K = Matrix.diagonal (fun α ↦ (occCount α : ℝ)) := by
  rw [particleNumOp_def]; ext α β; rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases h : α = β
  · subst h; rw [ite_eq_left rfl, occCount_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [creatOp_mul_annihOp_eq_diagonal, Matrix.diagonal_apply_eq]
    have hb : α i = 0 ∨ α i = 1 := by omega
    rcases hb with h0 | h1
    · simp [h0]
    · simp [h1]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [creatOp_mul_annihOp_eq_diagonal, Matrix.diagonal_apply_ne _ h]

/-- The particle number operator is Hermitian (real symmetric). -/
theorem isHermitian_particleNumOp (K : ℕ) : (particleNumOp K).IsHermitian := by
  rw [particleNumOp_eq_diagonal]; ext α β
  rw [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : α = β <;> simp [h, eq_comm]

/-- Coordinatewise action of `particleNumOp K` on `EuclideanSpace ℝ (Fin K → Fin 2)`. -/
theorem particleNumOp_toEuclideanLin_apply (K : ℕ) (x : EuclideanSpace ℝ (Fin K → Fin 2))
    (α : Fin K → Fin 2) :
    ((particleNumOp K).toEuclideanLin x).ofLp α = (occCount α : ℝ) * x.ofLp α := by
  change ((particleNumOp K) *ᵥ x.ofLp) α = _
  rw [particleNumOp_eq_diagonal, Matrix.mulVec_diagonal]

/-- The `N`-particle Fock sector subspace `F_N^K = ker (P - N I)`. -/
noncomputable def fockSectorSubmodule (K N : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin K → Fin 2)) :=
  LinearMap.ker ((particleNumOp K).toEuclideanLin - (N : ℝ) • LinearMap.id)
/-- Definitional expansion of `fockSectorSubmodule`. -/
theorem fockSectorSubmodule_def (K N : ℕ) :
    fockSectorSubmodule K N =
      LinearMap.ker ((particleNumOp K).toEuclideanLin - (N : ℝ) • LinearMap.id) := by rfl

/-- Eigenvector characterization of the `N`-particle Fock sector `F_N^K`. -/
theorem mem_fockSectorSubmodule_iff_eigen (K N : ℕ) (x : EuclideanSpace ℝ (Fin K → Fin 2)) :
    x ∈ fockSectorSubmodule K N ↔ (particleNumOp K).toEuclideanLin x = (N : ℝ) • x := by
  rw [fockSectorSubmodule_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- Equivalence between `fockSectorSubmodule K N` and `TensorTrain.InQuantumSector fermionWeight N`.
-/
theorem mem_fockSectorSubmodule_iff (K N : ℕ) (x : EuclideanSpace ℝ (Fin K → Fin 2)) :
    x ∈ fockSectorSubmodule K N ↔ TensorTrain.InQuantumSector fermionWeight N x.ofLp := by
  rw [mem_fockSectorSubmodule_iff_eigen, TensorTrain.inQuantumSector_iff]
  constructor
  · intro hx α hne
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin K → Fin 2) ↦ z.ofLp α) hx
    rw [particleNumOp_toEuclideanLin_apply] at hcoord
    change (occCount α : ℝ) * x.ofLp α = (N : ℝ) * x.ofLp α at hcoord
    have hcast : (occCount α : ℝ) ≠ (N : ℝ) := by
      rw [occCount_eq_sum_fermionWeight]; exact_mod_cast hne
    exact (mul_eq_zero.mp (by linarith : ((occCount α : ℝ) - (N : ℝ)) * x.ofLp α = 0)).resolve_left
      (sub_ne_zero.mpr hcast)
  · intro hx; ext α; rw [particleNumOp_toEuclideanLin_apply]
    change (occCount α : ℝ) * x.ofLp α = (N : ℝ) * x.ofLp α
    by_cases hα : occCount α = N
    · rw [hα]
    · rw [hx α (by rwa [← occCount_eq_sum_fermionWeight]), mul_zero, mul_zero]

/-- Sector membership of a raw tensor mapped via `TensorTrain.tensorEuclideanEquiv`. -/
theorem tensorEuclideanEquiv_mem_fockSectorSubmodule_iff (K N : ℕ) (X : (Fin K → Fin 2) → ℝ) :
    TensorTrain.tensorEuclideanEquiv K 2 X ∈ fockSectorSubmodule K N ↔
      TensorTrain.InQuantumSector fermionWeight N X := by
  rw [mem_fockSectorSubmodule_iff, TensorTrain.inQuantumSector_iff, TensorTrain.inQuantumSector_iff]
  simp only [TensorTrain.ofLp_tensorEuclideanEquiv]

/-- Exact dimension `dim F_N^K = K.choose N` of the `N`-particle Fock sector. -/
theorem finrank_fockSectorSubmodule (K N : ℕ) :
    Module.finrank ℝ (fockSectorSubmodule K N) = Nat.choose K N := by
  let eLin : fockSectorSubmodule K N ≃ₗ[ℝ] ({α : Fin K → Fin 2 // occCount α = N} → ℝ) :=
    { toFun := fun x α ↦ x.1.ofLp α.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨WithLp.toLp 2 fun α ↦ if h : occCount α = N then f ⟨α, h⟩ else 0, by
          rw [mem_fockSectorSubmodule_iff, TensorTrain.inQuantumSector_iff]
          intro α hne; have hne' : occCount α ≠ N := by rwa [occCount_eq_sum_fermionWeight]
          simp [hne']⟩
      left_inv := fun x ↦ by
        ext α; by_cases h : occCount α = N
        · simp [h]
        · have hx := (TensorTrain.inQuantumSector_iff.mp
            ((mem_fockSectorSubmodule_iff K N x.1).mp x.2)) α
            (by rwa [← occCount_eq_sum_fermionWeight])
          simp [h, hx]
      right_inv := fun f ↦ funext fun α ↦ by simp [α.2] }
  let eIdx : {α : Fin K → Fin 2 // occCount α = N} ≃
      {s : Finset (Fin K) // s ∈ Finset.powersetCard N (Finset.univ : Finset (Fin K))} :=
    { toFun := fun α ↦ ⟨Finset.univ.filter fun i : Fin K ↦ α.1 i = 1,
        Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (occCount_eq_card_filter α.1).symm.trans α.2⟩⟩
      invFun := fun s ↦ ⟨fun i ↦ if i ∈ s.1 then 1 else 0, by
        rw [occCount_eq_card_filter]
        have hfilt : (Finset.univ.filter fun i : Fin K ↦
            (if i ∈ s.1 then (1 : Fin 2) else 0) = 1) = s.1 := by
          ext i; by_cases hi : i ∈ s.1 <;> simp [hi]
        rw [hfilt]; exact (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun α ↦ Subtype.ext <| funext fun i ↦ by
        have hb : α.1 i = 0 ∨ α.1 i = 1 := by omega
        rcases hb with h | h <;> simp [h]
      right_inv := fun s ↦ Subtype.ext <| by ext i; by_cases hi : i ∈ s.1 <;> simp [hi] }
  rw [eLin.finrank_eq, Module.finrank_pi, Fintype.card_congr eIdx, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For `N ≤ K`, the `N`-particle Fock sector `F_N^K` is nontrivial. -/
theorem fockSectorSubmodule_nontrivial {K N : ℕ} (hN : N ≤ K) :
    Nontrivial (fockSectorSubmodule K N) :=
  (Module.finrank_pos_iff (R := ℝ)).mp
    (by rw [finrank_fockSectorSubmodule]; exact Nat.choose_pos hN)

/-- For `1 ≤ N < K`, the `N`-particle Fock sector `F_N^K` has dimension at least `2`. -/
theorem two_le_finrank_fockSectorSubmodule {K N : ℕ} (h1 : 1 ≤ N) (h2 : N < K) :
    2 ≤ Module.finrank ℝ (fockSectorSubmodule K N) := by
  rw [finrank_fockSectorSubmodule]
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
  have hpos1 : 1 ≤ Nat.choose K' N' := Nat.choose_pos (by omega)
  have hpos2 : 1 ≤ Nat.choose K' (N' + 1) := Nat.choose_pos (by omega)
  omega

end ParticleNumber

/-! ### 5. One-Particle, Two-Particle, and Hamiltonian Operators -/

section Hamiltonian

/-- Second-quantized one-particle operator `T = ∑_{i, j} t_{ij} a_i^* a_j`. -/
noncomputable def oneParticleOp {K : ℕ} (t : Fin K → Fin K → ℝ) :
    Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
  ∑ i : Fin K, ∑ j : Fin K, t i j • (creatOp K i * annihOp K j)
/-- Definitional expansion of `oneParticleOp`. -/
theorem oneParticleOp_def {K : ℕ} (t : Fin K → Fin K → ℝ) :
    oneParticleOp t = ∑ i : Fin K, ∑ j : Fin K, t i j • (creatOp K i * annihOp K j) := by rfl

/-- A diagonal one-particle coefficient matrix produces a diagonal operator on Fock space. -/
theorem oneParticleOp_diag_eq_diagonal {K : ℕ} (d : Fin K → ℝ) :
    oneParticleOp (fun i j ↦ if i = j then d i else 0) =
      Matrix.diagonal (fun α ↦ ∑ i : Fin K, if α i = 1 then d i else 0) := by
  rw [oneParticleOp_def]; ext α β; rw [Matrix.sum_apply, Matrix.diagonal_apply]
  have hrow : ∀ i : Fin K,
      (∑ j : Fin K, ((if i = j then d i else 0) • (creatOp K i * annihOp K j))) α β =
        d i * (Matrix.diagonal (fun γ ↦ if γ i = 1 then (1 : ℝ) else 0)) α β := fun i ↦ by
    rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · simp [creatOp_mul_annihOp_eq_diagonal]
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  simp_rw [hrow]
  by_cases h : α = β
  · subst h; rw [ite_eq_left rfl]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : α i = 1 <;> simp [hi]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [Matrix.diagonal_apply_ne _ h, mul_zero]

/-- Second-quantized two-particle operator `V = ∑_{i, j, k, l} v_{ijkl} a_i^* a_j^* a_k a_l`. -/
noncomputable def twoParticleOp {K : ℕ} (v : Fin K → Fin K → Fin K → Fin K → ℝ) :
    Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
  ∑ i : Fin K, ∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K,
    v i j k l • (creatOp K i * creatOp K j * annihOp K k * annihOp K l)
/-- Definitional expansion of `twoParticleOp`. -/
theorem twoParticleOp_def {K : ℕ} (v : Fin K → Fin K → Fin K → Fin K → ℝ) :
    twoParticleOp v =
      ∑ i : Fin K, ∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K,
        v i j k l • (creatOp K i * creatOp K j * annihOp K k * annihOp K l) := by rfl

/-- Second-quantized electronic Hamiltonian `H = T + V`. -/
noncomputable def hamiltonianOp {K : ℕ} (t : Fin K → Fin K → ℝ)
    (v : Fin K → Fin K → Fin K → Fin K → ℝ) :
    Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
  oneParticleOp t + twoParticleOp v
/-- Definitional expansion of `hamiltonianOp`. -/
theorem hamiltonianOp_def {K : ℕ} (t : Fin K → Fin K → ℝ)
    (v : Fin K → Fin K → Fin K → Fin K → ℝ) :
    hamiltonianOp t v = oneParticleOp t + twoParticleOp v := by rfl

/-- Any nonzero matrix entry of `annihOp K j` decreases the particle occupation count by `1`. -/
theorem occCount_of_annihOp_ne_zero {K : ℕ} {j : Fin K} {α β : Fin K → Fin 2}
    (h : annihOp K j α β ≠ 0) : occCount α + 1 = occCount β := by
  rw [annihOp_apply] at h
  have hfac : ∀ k : Fin K, jordanFactor j k (α k) (β k) ≠ 0 := fun k hk ↦
    h (Finset.prod_eq_zero (Finset.mem_univ k) hk)
  have hj : α j = 0 ∧ β j = 1 := by
    have hjj := hfac j; rw [jordanFactor_self, jordanA_apply] at hjj
    by_contra hnot; exact hjj (ite_eq_right hnot)
  have hother : ∀ k ≠ j, α k = β k := fun k hk ↦ by
    have hjk := hfac k
    rcases lt_or_gt_of_ne hk with hkj | hjk_lt
    · rw [jordanFactor_of_lt hkj, jordanS_apply] at hjk; by_contra hne; exact hjk (ite_eq_right hne)
    · rw [jordanFactor_of_gt hjk_lt, jordanI_apply] at hjk
      by_contra hne; exact hjk (ite_eq_right hne)
  rw [occCount_def, occCount_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hsum : ∑ k ∈ Finset.univ.erase j, (α k).1 = ∑ k ∈ Finset.univ.erase j, (β k).1 :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hother k (Finset.ne_of_mem_erase hk)]
  rw [hj.1, hj.2, hsum]; omega

/-- Any nonzero matrix entry of `creatOp K i` increases the particle occupation count by `1`. -/
theorem occCount_of_creatOp_ne_zero {K : ℕ} {i : Fin K} {α β : Fin K → Fin 2}
    (h : creatOp K i α β ≠ 0) : occCount α = occCount β + 1 :=
  (occCount_of_annihOp_ne_zero (by simpa [creatOp_def] using h)).symm

/-- Every nonzero entry of `a_i^* a_j` preserves `occCount`. -/
theorem occCount_eq_of_creatOp_mul_annihOp_ne_zero {K : ℕ} {i j : Fin K} {α β : Fin K → Fin 2}
    (h : (creatOp K i * annihOp K j) α β ≠ 0) : occCount α = occCount β := by
  rw [Matrix.mul_apply] at h; obtain ⟨γ, _, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := occCount_of_creatOp_ne_zero (left_ne_zero_of_mul hγ)
  have h2 := occCount_of_annihOp_ne_zero (right_ne_zero_of_mul hγ)
  omega

/-- Every nonzero entry of `a_i^* a_j^* a_k a_l` preserves `occCount`. -/
theorem occCount_eq_of_twoParticleTerm_ne_zero {K : ℕ} {i j k l : Fin K} {α β : Fin K → Fin 2}
    (h : (creatOp K i * creatOp K j * annihOp K k * annihOp K l) α β ≠ 0) :
    occCount α = occCount β := by
  rw [Matrix.mul_apply] at h; obtain ⟨γ₃, _, h₃⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hl := occCount_of_annihOp_ne_zero (right_ne_zero_of_mul h₃)
  have hL₃ := left_ne_zero_of_mul h₃; rw [Matrix.mul_apply] at hL₃
  obtain ⟨γ₂, _, h₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hL₃
  have hk := occCount_of_annihOp_ne_zero (right_ne_zero_of_mul h₂)
  have hL₂ := left_ne_zero_of_mul h₂; rw [Matrix.mul_apply] at hL₂
  obtain ⟨γ₁, _, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hL₂
  have hi := occCount_of_creatOp_ne_zero (left_ne_zero_of_mul h₁)
  have hj := occCount_of_creatOp_ne_zero (right_ne_zero_of_mul h₁)
  omega

/-- Any operator supported on occupation-preserving pairs commutes with `particleNumOp K`. -/
theorem commute_particleNumOp_of_occCount_eq {K : ℕ}
    {M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ}
    (hM : ∀ α β, M α β ≠ 0 → occCount α = occCount β) : Commute M (particleNumOp K) := by
  rw [commute_iff_eq, particleNumOp_eq_diagonal]; ext α β
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h0 : M α β = 0
  · rw [h0, zero_mul, mul_zero]
  · rw [hM α β h0, mul_comm]

/-- Any operator commuting with `particleNumOp K` preserves every `N`-particle Fock sector. -/
theorem mapsTo_fockSectorSubmodule_of_commute {K N : ℕ}
    {M : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ} (hM : Commute M (particleNumOp K))
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    M.toEuclideanLin x ∈ fockSectorSubmodule K N := by
  rw [mem_fockSectorSubmodule_iff_eigen] at hx ⊢
  have hcomp : (particleNumOp K).toEuclideanLin (M.toEuclideanLin x) =
      M.toEuclideanLin ((particleNumOp K).toEuclideanLin x) := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hM.eq]
  rw [hcomp, hx, map_smul]

/-- Elementary one-particle terms `a_i^* a_j` preserve every `N`-particle Fock sector. -/
theorem creatOp_mul_annihOp_mapsTo_sector {K N : ℕ} (i j : Fin K)
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    (creatOp K i * annihOp K j).toEuclideanLin x ∈ fockSectorSubmodule K N :=
  mapsTo_fockSectorSubmodule_of_commute
    (commute_particleNumOp_of_occCount_eq fun _ _ h ↦
      occCount_eq_of_creatOp_mul_annihOp_ne_zero h) hx

/-- Elementary two-particle terms `a_i^* a_j^* a_k a_l` preserve every `N`-particle Fock sector.
-/
theorem twoParticleTerm_mapsTo_sector {K N : ℕ} (i j k l : Fin K)
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    (creatOp K i * creatOp K j * annihOp K k * annihOp K l).toEuclideanLin x ∈
      fockSectorSubmodule K N :=
  mapsTo_fockSectorSubmodule_of_commute
    (commute_particleNumOp_of_occCount_eq fun _ _ h ↦
      occCount_eq_of_twoParticleTerm_ne_zero h) hx

/-- Every one-particle operator commutes with `particleNumOp K`. -/
theorem commute_oneParticleOp_particleNumOp {K : ℕ} (t : Fin K → Fin K → ℝ) :
    Commute (oneParticleOp t) (particleNumOp K) := by
  rw [oneParticleOp_def]
  exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_left _ _ _ fun j _ ↦
    Commute.smul_left (commute_particleNumOp_of_occCount_eq fun _ _ h ↦
      occCount_eq_of_creatOp_mul_annihOp_ne_zero h) _

/-- Every two-particle operator commutes with `particleNumOp K`. -/
theorem commute_twoParticleOp_particleNumOp {K : ℕ} (v : Fin K → Fin K → Fin K → Fin K → ℝ) :
    Commute (twoParticleOp v) (particleNumOp K) := by
  rw [twoParticleOp_def]
  exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_left _ _ _ fun j _ ↦
    Commute.sum_left _ _ _ fun k _ ↦ Commute.sum_left _ _ _ fun l _ ↦
      Commute.smul_left (commute_particleNumOp_of_occCount_eq fun _ _ h ↦
        occCount_eq_of_twoParticleTerm_ne_zero h) _

/-- Every second-quantized Hamiltonian `H = T + V` commutes with `particleNumOp K`. -/
theorem commute_hamiltonianOp_particleNumOp {K : ℕ} (t : Fin K → Fin K → ℝ)
    (v : Fin K → Fin K → Fin K → Fin K → ℝ) : Commute (hamiltonianOp t v) (particleNumOp K) := by
  rw [hamiltonianOp_def]
  exact (commute_oneParticleOp_particleNumOp t).add_left (commute_twoParticleOp_particleNumOp v)

/-- Every one-particle operator maps `fockSectorSubmodule K N` into itself. -/
theorem oneParticleOp_mapsTo_sector {K N : ℕ} (t : Fin K → Fin K → ℝ)
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    (oneParticleOp t).toEuclideanLin x ∈ fockSectorSubmodule K N :=
  mapsTo_fockSectorSubmodule_of_commute (commute_oneParticleOp_particleNumOp t) hx

/-- Every two-particle operator maps `fockSectorSubmodule K N` into itself. -/
theorem twoParticleOp_mapsTo_sector {K N : ℕ} (v : Fin K → Fin K → Fin K → Fin K → ℝ)
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    (twoParticleOp v).toEuclideanLin x ∈ fockSectorSubmodule K N :=
  mapsTo_fockSectorSubmodule_of_commute (commute_twoParticleOp_particleNumOp v) hx

/-- Every second-quantized Hamiltonian `H = T + V` maps `fockSectorSubmodule K N` into itself. -/
theorem hamiltonianOp_mapsTo_sector {K N : ℕ} (t : Fin K → Fin K → ℝ)
    (v : Fin K → Fin K → Fin K → Fin K → ℝ)
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    (hamiltonianOp t v).toEuclideanLin x ∈ fockSectorSubmodule K N :=
  mapsTo_fockSectorSubmodule_of_commute (commute_hamiltonianOp_particleNumOp t v) hx

/-- Symmetry criterion for `oneParticleOp`: if `t i j = t j i`, then `oneParticleOp t` is
Hermitian (real symmetric). -/
theorem isHermitian_oneParticleOp {K : ℕ} {t : Fin K → Fin K → ℝ}
    (ht : ∀ i j, t i j = t j i) : (oneParticleOp t).IsHermitian := by
  change (oneParticleOp t)ᴴ = oneParticleOp t
  have htr : (oneParticleOp t)ᴴ = (oneParticleOp t)ᵀ := by
    ext α β; simp [Matrix.conjTranspose_apply]
  rw [htr, oneParticleOp_def, Matrix.transpose_sum]
  simp_rw [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul, annihOp_transpose,
    creatOp_transpose]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [ht i j]

/-- Symmetry criterion for `twoParticleOp`: if `v i j k l = v l k j i`, then `twoParticleOp v` is
Hermitian (real symmetric). -/
theorem isHermitian_twoParticleOp {K : ℕ} {v : Fin K → Fin K → Fin K → Fin K → ℝ}
    (hv : ∀ i j k l, v i j k l = v l k j i) : (twoParticleOp v).IsHermitian := by
  change (twoParticleOp v)ᴴ = twoParticleOp v
  have htr : (twoParticleOp v)ᴴ = (twoParticleOp v)ᵀ := by
    ext α β; simp [Matrix.conjTranspose_apply]
  rw [htr, twoParticleOp_def, Matrix.transpose_sum]
  simp_rw [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul, annihOp_transpose,
    creatOp_transpose, Matrix.mul_assoc]
  let f : (Fin K × Fin K × Fin K × Fin K) → Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
    fun p ↦ v p.1 p.2.1 p.2.2.1 p.2.2.2 •
      (creatOp K p.1 * (creatOp K p.2.1 * (annihOp K p.2.2.1 * annihOp K p.2.2.2)))
  let rev : (Fin K × Fin K × Fin K × Fin K) ≃ (Fin K × Fin K × Fin K × Fin K) :=
    { toFun := fun p ↦ (p.2.2.2, p.2.2.1, p.2.1, p.1)
      invFun := fun p ↦ (p.2.2.2, p.2.2.1, p.2.1, p.1)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  have hsum :
      (∑ i : Fin K, ∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K,
          v i j k l • (creatOp K l * (creatOp K k * (annihOp K j * annihOp K i)))) =
        ∑ p : Fin K × Fin K × Fin K × Fin K, f (rev p) := by
    simp only [Fintype.sum_prod_type, f, rev, Equiv.coe_fn_mk]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hv i j k l]
  rw [hsum, rev.sum_comp]
  simp only [Fintype.sum_prod_type, f]

/-- Symmetry criterion for `hamiltonianOp`: if `t i j = t j i` and `v i j k l = v l k j i`, then
`hamiltonianOp t v` is Hermitian (real symmetric). -/
theorem isHermitian_hamiltonianOp {K : ℕ} {t : Fin K → Fin K → ℝ}
    {v : Fin K → Fin K → Fin K → Fin K → ℝ}
    (ht : ∀ i j, t i j = t j i) (hv : ∀ i j k l, v i j k l = v l k j i) :
    (hamiltonianOp t v).IsHermitian := by
  rw [hamiltonianOp_def]
  exact (isHermitian_oneParticleOp ht).add (isHermitian_twoParticleOp hv)

end Hamiltonian

/-! ### 6. Block-Sparse MPS Structure and `K = 5, N = 2` Example -/

section BlockStructure

/-- Active particle-number sector range `K_k = {max(0, N - K + k), ..., min(N, k)}` at bond `k`
for `K` orbitals and `N` total particles. -/
def sectorRange (K N k : ℕ) : Finset ℕ := Finset.Icc (N + k - K) (min N k)
/-- Definitional expansion of `sectorRange`. -/
theorem sectorRange_def (K N k : ℕ) :
    sectorRange K N k = Finset.Icc (N + k - K) (min N k) := by rfl
@[simp] theorem mem_sectorRange_iff (K N k n : ℕ) :
    n ∈ sectorRange K N k ↔ N + k ≤ K + n ∧ n ≤ N ∧ n ≤ k := by
  rw [sectorRange_def, Finset.mem_Icc, Nat.sub_le_iff_le_add', le_min_iff]

/-- At the left boundary `k = 0` (with `N ≤ K`), the only active sector is `{0}`. -/
theorem sectorRange_zero {K N : ℕ} (hN : N ≤ K) : sectorRange K N 0 = {0} := by
  ext n; simp only [mem_sectorRange_iff, Finset.mem_singleton]; omega

/-- At the right boundary `k = K` (with `N ≤ K`), the only active sector is `{N}`. -/
theorem sectorRange_self {K N : ℕ} (hN : N ≤ K) : sectorRange K N K = {N} := by
  ext n; simp only [mem_sectorRange_iff, Finset.mem_singleton]; omega

/-- Whenever `N ≤ k` and `N + k ≤ K`, the bond sector range equals `{0, ..., N}`. -/
theorem sectorRange_eq_range {K N k : ℕ} (h1 : N ≤ k) (h2 : N + k ≤ K) :
    sectorRange K N k = Finset.range (N + 1) := by
  ext n; simp only [mem_sectorRange_iff, Finset.mem_range]; omega

/-- In the generic interior regime `N < k` and `k + N < K + 1`, both adjacent bond sector ranges
`sectorRange K N (k - 1)` and `sectorRange K N k` equal `{0, ..., N}`. -/
theorem sectorRange_generic {K N k : ℕ} (h1 : N < k) (h2 : k + N < K + 1) :
    sectorRange K N (k - 1) = Finset.range (N + 1) ∧
      sectorRange K N k = Finset.range (N + 1) :=
  ⟨sectorRange_eq_range (by omega) (by omega), sectorRange_eq_range (by omega) (by omega)⟩

/-- Every prefix particle count of a configuration `α` in the `N`-particle sector lies in
`sectorRange K N k`. -/
theorem prefix_occCount_mem_sectorRange {K N : ℕ} {α : Fin K → Fin 2} (hα : occCount α = N)
    (k : ℕ) (hk : k ≤ K) :
    (∑ t : Fin k, (α ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩).1) ∈ sectorRange K N k := by
  let p : ℕ := ∑ t : Fin k, (α ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩).1
  let s : ℕ := ∑ t : Fin (K - k), (α ⟨k + t.1, by omega⟩).1
  have hps : p + s = occCount α := by
    rw [occCount_def]
    let e : Fin k ⊕ Fin (K - k) ≃ Fin K :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
    have hsplit : (∑ i : Fin K, (α i).1) = ∑ u : Fin k ⊕ Fin (K - k), (α (e u)).1 :=
      (Fintype.sum_equiv e (fun u ↦ (α (e u)).1) (fun i ↦ (α i).1) fun _ ↦ rfl).symm
    rw [hsplit, Fintype.sum_sum_type]; congr 1
  have hp_le : p ≤ k := (Finset.sum_le_sum fun t _ ↦ fermionWeight_le_one _).trans_eq (by simp)
  have hs_le : s ≤ K - k := (Finset.sum_le_sum fun t _ ↦ fermionWeight_le_one _).trans_eq (by simp)
  rw [mem_sectorRange_iff]; change N + k ≤ K + p ∧ p ≤ N ∧ p ≤ k; omega

/-- Unoccupied diagonal-block rule: in a sector-graded fermionic MPS, any nonzero core entry
with physical index `0` preserves the bond quantum number. -/
theorem bond_eq_of_core_unocc_ne_zero {K N : ℕ} {T : TensorTrain K 2}
    {qBond : (k : Fin (K + 1)) → Fin (T.rank k) → ℕ}
    (hT : TensorTrain.IsSectorGradedTT fermionWeight N T qBond)
    (k : Fin K) (jL : Fin (T.rank k.castSucc)) (jR : Fin (T.rank k.succ))
    (hne : T.core k (jL, 0) jR ≠ 0) : qBond k.succ jR = qBond k.castSucc jL := by
  have h := ((TensorTrain.isSectorGradedTT_iff.mp hT).2.2 k jL 0 jR hne).symm
  rwa [fermionWeight_zero, add_zero] at h

/-- Occupied superdiagonal-block rule: in a sector-graded fermionic MPS, any nonzero core entry
with physical index `1` increments the bond quantum number by `1`. -/
theorem bond_eq_of_core_occ_ne_zero {K N : ℕ} {T : TensorTrain K 2}
    {qBond : (k : Fin (K + 1)) → Fin (T.rank k) → ℕ}
    (hT : TensorTrain.IsSectorGradedTT fermionWeight N T qBond)
    (k : Fin K) (jL : Fin (T.rank k.castSucc)) (jR : Fin (T.rank k.succ))
    (hne : T.core k (jL, 1) jR ≠ 0) : qBond k.succ jR = qBond k.castSucc jL + 1 := by
  have h := ((TensorTrain.isSectorGradedTT_iff.mp hT).2.2 k jL 1 jR hne).symm
  rwa [fermionWeight_one] at h

/-- Nonzero unoccupied and occupied blocks never overlap at the same `(jL, jR)` bond position. -/
theorem core_unocc_or_occ_eq_zero {K N : ℕ} {T : TensorTrain K 2}
    {qBond : (k : Fin (K + 1)) → Fin (T.rank k) → ℕ}
    (hT : TensorTrain.IsSectorGradedTT fermionWeight N T qBond)
    (k : Fin K) (jL : Fin (T.rank k.castSucc)) (jR : Fin (T.rank k.succ)) :
    T.core k (jL, 0) jR = 0 ∨ T.core k (jL, 1) jR = 0 := by
  by_contra hboth; push Not at hboth
  have h0 := bond_eq_of_core_unocc_ne_zero hT k jL jR hboth.1
  have h1 := bond_eq_of_core_occ_ne_zero hT k jL jR hboth.2
  omega

/-- If every bond label lies in `sectorRange K N k` (`N ≤ K`) and every nonzero core entry obeys
the additive particle-conservation law, then `(T, qBond)` is sector-graded. -/
theorem isSectorGradedTT_of_bond_mem_sectorRange {K N : ℕ} (hN : N ≤ K)
    {T : TensorTrain K 2} {qBond : (k : Fin (K + 1)) → Fin (T.rank k) → ℕ}
    (hrange : ∀ (k : Fin (K + 1)) (j : Fin (T.rank k)), qBond k j ∈ sectorRange K N k.1)
    (hcore : ∀ (k : Fin K) (jL : Fin (T.rank k.castSucc)) (x : Fin 2)
      (jR : Fin (T.rank k.succ)),
      T.core k (jL, x) jR ≠ 0 → qBond k.castSucc jL + fermionWeight x = qBond k.succ jR) :
    TensorTrain.IsSectorGradedTT fermionWeight N T qBond := by
  rw [TensorTrain.isSectorGradedTT_iff]
  refine ⟨?_, ?_, hcore⟩
  · have h0 := hrange 0 ⟨0, by rw [T.rank_zero]; exact Nat.zero_lt_one⟩
    rwa [Fin.val_zero, sectorRange_zero hN, Finset.mem_singleton] at h0
  · have hK := hrange (Fin.last K) T.lastRankIdx
    rwa [Fin.val_last, sectorRange_self hN, Finset.mem_singleton] at hK

/-- Any sector-graded fermionic MPS evaluates into the `N`-particle Fock subspace `F_N^K`. -/
theorem eval_mem_fockSectorSubmodule_of_isSectorGradedTT {K N : ℕ} {T : TensorTrain K 2}
    {qBond : (k : Fin (K + 1)) → Fin (T.rank k) → ℕ}
    (hT : TensorTrain.IsSectorGradedTT fermionWeight N T qBond) :
    TensorTrain.tensorEuclideanEquiv K 2 T.eval ∈ fockSectorSubmodule K N :=
  (tensorEuclideanEquiv_mem_fockSectorSubmodule_iff K N T.eval).mpr
    (TensorTrain.inQuantumSector_eval_of_isSectorGradedTT hT)

/-- Any block-sparse fermionic MPS whose bond labels lie in `sectorRange K N k` (`N ≤ K`)
evaluates into `fockSectorSubmodule K N`. -/
theorem eval_mem_fockSectorSubmodule_of_bond_mem_sectorRange {K N : ℕ} (hN : N ≤ K)
    {T : TensorTrain K 2} {qBond : (k : Fin (K + 1)) → Fin (T.rank k) → ℕ}
    (hrange : ∀ (k : Fin (K + 1)) (j : Fin (T.rank k)), qBond k j ∈ sectorRange K N k.1)
    (hcore : ∀ (k : Fin K) (jL : Fin (T.rank k.castSucc)) (x : Fin 2)
      (jR : Fin (T.rank k.succ)),
      T.core k (jL, x) jR ≠ 0 → qBond k.castSucc jL + fermionWeight x = qBond k.succ jR) :
    TensorTrain.tensorEuclideanEquiv K 2 T.eval ∈ fockSectorSubmodule K N :=
  eval_mem_fockSectorSubmodule_of_isSectorGradedTT
    (isSectorGradedTT_of_bond_mem_sectorRange hN hrange hcore)

/-- Exact bond sector ranges for the `K = 5, N = 2` example. -/
theorem sectorRange_five_two :
    sectorRange 5 2 0 = {0} ∧ sectorRange 5 2 1 = {0, 1} ∧
      sectorRange 5 2 2 = {0, 1, 2} ∧ sectorRange 5 2 3 = {0, 1, 2} ∧
      sectorRange 5 2 4 = {1, 2} ∧ sectorRange 5 2 5 = {2} := by decide

/-- Concrete nontrivial block-sparse MPS in `F_2^5` (`K = 5` orbitals, `N = 2` particles) with
bond ranks `![1, 2, 3, 3, 2, 1]` and unit block entries along every allowed sector transition. -/
def example52TT : TensorTrain 5 2 where
  rank k := (min 2 k.1 + 1) - (2 + k.1 - 5)
  rank_zero := rfl
  rank_last := rfl
  core k := Matrix.of fun p jR ↦
    if (2 + k.castSucc.1 - 5) + p.1.1 + fermionWeight p.2 = (2 + k.succ.1 - 5) + jR.1 then
      1
    else 0

/-- Bond rank profile of `example52TT`. -/
theorem example52TT_rank : example52TT.rank = ![1, 2, 3, 3, 2, 1] := by
  ext k; fin_cases k <;> rfl

/-- Bond quantum-number labeling of `example52TT`, enumerating `sectorRange 5 2 k`. -/
def example52Bond (k : Fin 6) (j : Fin (example52TT.rank k)) : ℕ := (2 + k.1 - 5) + j.1
/-- Definitional expansion of `example52Bond`. -/
theorem example52Bond_def (k : Fin 6) (j : Fin (example52TT.rank k)) :
    example52Bond k j = (2 + k.1 - 5) + j.1 := by rfl

/-- Every bond label of `example52TT` belongs to `sectorRange 5 2 k`. -/
theorem example52Bond_mem_sectorRange (k : Fin 6) (j : Fin (example52TT.rank k)) :
    example52Bond k j ∈ sectorRange 5 2 k.1 := by
  rw [example52Bond_def, mem_sectorRange_iff]
  have hj : j.1 < (min 2 k.1 + 1) - (2 + k.1 - 5) := j.2
  have hk : k.1 < 6 := k.2
  omega

/-- `example52TT` is `(fermionWeight, 2)`-sector graded with bond labels `example52Bond`. -/
theorem isSectorGradedTT_example52TT :
    TensorTrain.IsSectorGradedTT fermionWeight 2 example52TT example52Bond := by
  refine isSectorGradedTT_of_bond_mem_sectorRange (by decide : 2 ≤ 5)
    example52Bond_mem_sectorRange fun k jL x jR hne ↦ ?_
  by_contra hne'; apply hne
  change (if (2 + k.castSucc.1 - 5) + jL.1 + fermionWeight x = (2 + k.succ.1 - 5) + jR.1 then
    (1 : ℝ) else 0) = 0
  exact ite_eq_right hne'

/-- Exact evaluation of `example52TT`: it equals `1` on every `2`-particle state in `F_2^5` and
`0` outside the sector. -/
theorem example52TT_eval (α : Fin 5 → Fin 2) :
    example52TT.eval α = if occCount α = 2 then 1 else 0 := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ 5) (β : Fin (example52TT.rank ⟨k, Nat.lt_succ_of_le hk⟩)),
      example52TT.contractPrefix α k hk β =
        if (∑ t : Fin k, (α ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩).1) =
            example52Bond ⟨k, Nat.lt_succ_of_le hk⟩ β then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro hk β
      have hβ0 : β.1 = 0 := by have h : β.1 < (min 2 0 + 1) - (2 + 0 - 5) := β.2; omega
      simp [example52Bond_def, hβ0]
    | succ k ih =>
      intro hk β; rw [TensorTrain.contractPrefix_succ]
      let p : ℕ := ∑ t : Fin k, (α ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩).1
      rw [show (∑ t : Fin (k + 1), (α ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩).1) =
        p + (α ⟨k, hk⟩).1 from Fin.sum_univ_castSucc _]
      by_cases hmatch : p + (α ⟨k, hk⟩).1 = example52Bond ⟨k + 1, Nat.lt_succ_of_le hk⟩ β
      · rw [ite_eq_left hmatch]
        have hqR := example52Bond_mem_sectorRange ⟨k + 1, Nat.lt_succ_of_le hk⟩ β
        rw [mem_sectorRange_iff] at hqR; dsimp only at hqR
        have hp_le_k : p ≤ k :=
          (Finset.sum_le_sum fun t _ ↦ fermionWeight_le_one _).trans_eq (by simp)
        have hstep_le : (α ⟨k, hk⟩).1 ≤ 1 := fermionWeight_le_one _
        let j₀ : Fin (example52TT.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) :=
          ⟨p - (2 + k - 5), by change p - (2 + k - 5) < (min 2 k + 1) - (2 + k - 5); omega⟩
        have hj₀_eq : example52Bond ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ j₀ = p := by
          rw [example52Bond_def]; dsimp only [j₀]; omega
        rw [Finset.sum_eq_single j₀]
        · rw [ih (Nat.le_of_succ_le hk) j₀, ite_eq_left hj₀_eq.symm, one_mul]
          change (if example52Bond ⟨k, _⟩ j₀ + fermionWeight (α ⟨k, hk⟩) =
              example52Bond ⟨k + 1, _⟩ β then (1 : ℝ) else 0) = 1
          rw [hj₀_eq, fermionWeight_apply, ite_eq_left hmatch]
        · intro j _ hjne; rw [ih (Nat.le_of_succ_le hk) j]
          have hneq : p ≠ example52Bond ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ j := by
            intro heq; apply hjne; apply Fin.ext
            rw [example52Bond_def] at heq hj₀_eq; dsimp only at heq hj₀_eq; omega
          rw [ite_eq_right hneq, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [ite_eq_right hmatch]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ih (Nat.le_of_succ_le hk) j]
        by_cases hj : p = example52Bond ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ j
        · rw [ite_eq_left hj, one_mul]
          change (if example52Bond ⟨k, _⟩ j + fermionWeight (α ⟨k, hk⟩) =
              example52Bond ⟨k + 1, _⟩ β then (1 : ℝ) else 0) = 0
          rw [← hj, fermionWeight_apply, ite_eq_right hmatch]
        · rw [ite_eq_right hj, zero_mul]
  rw [TensorTrain.eval_def, hpref 5 le_rfl example52TT.lastRankIdx]
  have hlast : example52Bond (Fin.last 5) example52TT.lastRankIdx = 2 :=
    (TensorTrain.isSectorGradedTT_iff.mp isSectorGradedTT_example52TT).2.1
  rw [show example52Bond ⟨5, Nat.lt_succ_of_le le_rfl⟩ example52TT.lastRankIdx = 2 from hlast,
    occCount_def]

/-- The tensor evaluated from `example52TT` belongs to the `N = 2` Fock sector `F_2^5`. -/
theorem example52TT_eval_mem_fockSectorSubmodule :
    TensorTrain.tensorEuclideanEquiv 5 2 example52TT.eval ∈ fockSectorSubmodule 5 2 :=
  eval_mem_fockSectorSubmodule_of_isSectorGradedTT isSectorGradedTT_example52TT

/-- Explicit nonzero entry of `example52TT.eval` at the two-particle state `![1, 1, 0, 0, 0]`. -/
theorem example52TT_eval_witness : example52TT.eval ![1, 1, 0, 0, 0] = 1 := by
  rw [example52TT_eval, occCount_def, Fin.sum_univ_five]; norm_num

/-- `example52TT` defines a nonzero state in `F_2^5`. -/
theorem example52TT_eval_ne_zero :
    TensorTrain.tensorEuclideanEquiv 5 2 example52TT.eval ≠ 0 := by
  intro hzero
  have h0 : example52TT.eval ![1, 1, 0, 0, 0] = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 5 → Fin 2) ↦ z.ofLp ![1, 1, 0, 0, 0]) hzero
    simpa [TensorTrain.ofLp_tensorEuclideanEquiv] using this
  linarith [example52TT_eval_witness]

end BlockStructure

end Papers.arxiv_2604_16118
