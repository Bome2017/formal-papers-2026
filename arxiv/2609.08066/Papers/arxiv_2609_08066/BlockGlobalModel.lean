module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_08066.BlockGlobalNorms

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enlarged Exact Variable-Block Lanczos Model and Boundary Factorization

Formalizes `C = (I + U)⁻¹`, `K = I - C`, exchange identity `T K = K T + S H E_kᵀ + L`,
Theorem `\label{thm:block-global}` (`block_global_enlarged_lanczos`), Corollary
`\label{cor:block-boundary-factorization}` (`block_boundary_factorization`,
`block_boundary_exact_variable_lanczos`), and a multi-block variable-width non-vacuity witness
from `arXiv:2609.08066`.

## Main declarations
- `blockNeumannC`..`blockNeumannL`, `blockNeumann_gram_triple`,
  `spectralNorm_blockNeumannK_le_one`, `spectralNorm_blockNeumannC_le_two`,
  `blockNeumann_exchange`, `spectralNorm_blockNeumannL_le`.
- `blockDilatedV`..`blockSymmCompletion`, `blockDilated_gram`, `blockDilatedV_first_block`,
  `blockDilated_recurrence`, `spectralNorm_blockDilatedF_le`, `block_global_enlarged_lanczos`.
- `block_boundary_factorization`, `block_boundary_exact_variable_lanczos`,
  `block_global_variable_width_witness`.

## Source correspondence
- `main.tex` (`\label{sec:orthonormalized}`):
  `\label{eq:gram-triple}`, `\label{eq:exchange}`, `\label{thm:block-global}`,
  `\label{cor:block-boundary-factorization}`.
-/

public section

namespace Papers.arxiv_2609_08066

open scoped InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator

/-! ### Neumann inverse `C`, contraction `K`, Gram triple, and exchange identity -/

section NeumannAndExchange
variable {n k s : ℕ} {r : Fin k → ℕ}

/-- Finite Neumann polynomial `C = ∑_{j=0}^{k-1} (-U)^j = (I + U)⁻¹`. -/
def blockNeumannC (V : Matrix (Fin n) (BlockIdx r) ℝ) : Matrix (BlockIdx r) (BlockIdx r) ℝ :=
  ∑ j ∈ Finset.range k, (-blockStrictUpperGram V) ^ j

theorem blockNeumannC_def (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    blockNeumannC V = ∑ j ∈ Finset.range k, (-blockStrictUpperGram V) ^ j := by rfl

/-- Nilpotent contraction `K = I - C = U C = C U`. -/
def blockNeumannK (V : Matrix (Fin n) (BlockIdx r) ℝ) : Matrix (BlockIdx r) (BlockIdx r) ℝ :=
  1 - blockNeumannC V
theorem blockNeumannK_def (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    blockNeumannK V = 1 - blockNeumannC V := by rfl

/-- Boundary coupling `S = C (Vᵀ W)`. -/
def blockNeumannS (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ) :
    Matrix (BlockIdx r) (Fin s) ℝ := blockNeumannC V * (Vᵀ * W)
theorem blockNeumannS_def (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ) :
    blockNeumannS V W = blockNeumannC V * (Vᵀ * W) := by rfl

/-- Residual boundary complement `Y = W - V S`. -/
def blockNeumannY (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ) :
    Matrix (Fin n) (Fin s) ℝ := W - V * blockNeumannS V W
theorem blockNeumannY_def (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ) :
    blockNeumannY V W = W - V * blockNeumannS V W := by rfl

/-- Sandwiched commutator `L = C M C`. -/
def blockNeumannL (hk : 0 < k) (T : Matrix (BlockIdx r) (BlockIdx r) ℝ)
    (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ) :
    Matrix (BlockIdx r) (BlockIdx r) ℝ :=
  blockNeumannC V * blockGlobalM hk T V W H * blockNeumannC V
theorem blockNeumannL_def (hk : 0 < k) (T : Matrix (BlockIdx r) (BlockIdx r) ℝ)
    (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ) :
    blockNeumannL hk T V W H =
      blockNeumannC V * blockGlobalM hk T V W H * blockNeumannC V := by rfl

private lemma neg_blockStrictUpperGram_pow_eq_zero (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    (-blockStrictUpperGram V) ^ k = 0 := by rw [neg_pow, blockStrictUpperGram_pow_eq_zero, mul_zero]

private lemma neumann_tel {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ) (m : ℕ) :
    (1 + U) * ∑ j ∈ Finset.range m, (-U) ^ j = 1 - (-U) ^ m ∧
      (∑ j ∈ Finset.range m, (-U) ^ j) * (1 + U) = 1 - (-U) ^ m := by
  induction m with | zero => simp | succ m ih =>
    rw [Finset.sum_range_succ]; exact ⟨by
      rw [Matrix.mul_add, ih.1, Matrix.add_mul, Matrix.one_mul, pow_succ', Matrix.neg_mul]; abel,
      by rw [Matrix.add_mul, ih.2, Matrix.mul_add, Matrix.mul_one, pow_succ, Matrix.mul_neg]; abel⟩

theorem one_add_mul_blockNeumannC (_hk : 0 < k) (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    (1 + blockStrictUpperGram V) * blockNeumannC V = 1 := by
  rw [blockNeumannC_def, (neumann_tel _ k).1, neg_blockStrictUpperGram_pow_eq_zero, sub_zero]

theorem blockNeumannC_mul_one_add (_hk : 0 < k) (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    blockNeumannC V * (1 + blockStrictUpperGram V) = 1 := by
  rw [blockNeumannC_def, (neumann_tel _ k).2, neg_blockStrictUpperGram_pow_eq_zero, sub_zero]

theorem blockNeumannK_eq_mul (hk : 0 < k) (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    blockNeumannK V = blockStrictUpperGram V * blockNeumannC V ∧
      blockNeumannK V = blockNeumannC V * blockStrictUpperGram V := by
  have h1 := one_add_mul_blockNeumannC hk V; have h2 := blockNeumannC_mul_one_add hk V
  rw [Matrix.add_mul, Matrix.one_mul] at h1; rw [Matrix.mul_add, Matrix.mul_one] at h2
  rw [blockNeumannK_def]; exact ⟨by rw [← h1]; abel, by rw [← h2]; abel⟩

theorem blockNeumannC_mul_blockInj_zero (hk : 0 < k) (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    blockNeumannC V * blockInj r ⟨0, hk⟩ = blockInj r ⟨0, hk⟩ := by
  have h := congrArg (· * blockInj r ⟨0, hk⟩) (blockNeumannC_mul_one_add hk V)
  rwa [Matrix.one_mul, Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul,
    blockStrictUpperGram_mul_blockInj_zero, add_zero] at h

theorem blockNeumannK_mul_blockInj_zero (hk : 0 < k) (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    blockNeumannK V * blockInj r ⟨0, hk⟩ = 0 := by
  rw [blockNeumannK_def, Matrix.sub_mul, Matrix.one_mul, blockNeumannC_mul_blockInj_zero, sub_self]

theorem blockInj_last_transpose_mul_blockNeumannC (hk : 0 < k) (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ * blockNeumannC V =
      (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ := by
  have h := congrArg ((blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ * ·)
    (one_add_mul_blockNeumannC hk V)
  rwa [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one,
    blockInj_last_transpose_mul_blockStrictUpperGram hk, add_zero] at h

theorem blockInj_last_transpose_mul_blockNeumannK (hk : 0 < k) (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ * blockNeumannK V = 0 := by
  rw [blockNeumannK_def, Matrix.mul_sub, Matrix.mul_one,
    blockInj_last_transpose_mul_blockNeumannC hk, sub_self]

theorem blockNeumann_gram_triple (hk : 0 < k)
    {V : Matrix (Fin n) (BlockIdx r) ℝ} (hV : ∀ i : Fin k, (V * blockInj r i).IsOrthonormalCols)
    {W : Matrix (Fin n) (Fin s) ℝ} (hW : W.IsOrthonormalCols) :
    let C := blockNeumannC V; let K := blockNeumannK V
    let S := blockNeumannS V W; let Y := blockNeumannY V W
    (V * C)ᵀ * (V * C) = 1 - Kᵀ * K ∧ (V * C)ᵀ * Y = -Kᵀ * S ∧ Sᵀ * S + Yᵀ * Y = 1 := by
  dsimp only; let U := blockStrictUpperGram V; let C := blockNeumannC V
  have hUC : (1 + U) * C = 1 := one_add_mul_blockNeumannC hk V
  have hGramC : Cᵀ * (Vᵀ * V) * C = C + Cᵀ - Cᵀ * C := by
    rw [transpose_mul_self_eq_one_add_blockStrictUpperGram V hV,
      show 1 + U + Uᵀ = (1 + U) + (1 + U)ᵀ - 1 by simp; abel]
    calc Cᵀ * ((1 + U) + (1 + U)ᵀ - 1) * C
        = Cᵀ * ((1 + U) * C) + (Cᵀ * (1 + U)ᵀ) * C - Cᵀ * C := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.one_mul, Matrix.mul_assoc]
      _ = C + Cᵀ - Cᵀ * C := by
          rw [hUC, show Cᵀ * (1 + U)ᵀ = 1 by rw [← Matrix.transpose_mul, hUC, Matrix.transpose_one],
            Matrix.mul_one, Matrix.one_mul]; abel
  refine ⟨?_, ?_, ?_⟩
  · rw [show (V * C)ᵀ * (V * C) = Cᵀ * (Vᵀ * V) * C by simp [Matrix.mul_assoc], hGramC,
      blockNeumannK_def]
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one]; abel
  · rw [blockNeumannY_def, blockNeumannS_def, blockNeumannK_def, Matrix.mul_sub,
      Matrix.transpose_mul, show Cᵀ * Vᵀ * (V * (C * (Vᵀ * W))) = (Cᵀ * (Vᵀ * V) * C) * (Vᵀ * W)
        by simp only [Matrix.mul_assoc], hGramC]
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.add_mul,
      Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc]; abel
  · rw [show (blockNeumannS V W)ᵀ * blockNeumannS V W + (blockNeumannY V W)ᵀ * blockNeumannY V W =
        Wᵀ * W + (Wᵀ * V) * (Cᵀ * (Vᵀ * V) * C - C - Cᵀ + Cᵀ * C) * (Vᵀ * W) by
      rw [blockNeumannY_def, blockNeumannS_def]
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel,
      show Cᵀ * (Vᵀ * V) * C - C - Cᵀ + Cᵀ * C = 0 by rw [hGramC]; abel,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.isOrthonormalCols_iff.mp hW]

private lemma norm_sq_eq_dot {l : Type*} [Fintype l] (w : EuclideanSpace ℝ l) :
    ‖w‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

private lemma mulVec_dot_mulVec {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (x : ι₂ → ℝ) : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ ((Mᵀ * M) *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma spectralNorm_le_one_of_gram_eq_one_sub {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq ι₂]
    (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₃ ι₂ ℝ) (hGram : Aᵀ * A = 1 - Bᵀ * B) :
    Matrix.spectralNorm A ≤ 1 := by
  rw [Matrix.spectralNorm_le_iff zero_le_one]; intro x
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [one_mul, norm_sq_eq_dot (A.toEuclideanLin x), norm_sq_eq_dot x]
  have hBx : 0 ≤ (B *ᵥ x.ofLp) ⬝ᵥ (B *ᵥ x.ofLp) := by
    rw [← norm_sq_eq_dot (WithLp.toLp 2 (B *ᵥ x.ofLp))]; exact sq_nonneg _
  change (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) ≤ x.ofLp ⬝ᵥ x.ofLp
  rw [mulVec_dot_mulVec A x.ofLp, hGram, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    ← mulVec_dot_mulVec B x.ofLp]; linarith

theorem spectralNorm_mul_blockNeumannC_le_one (hk : 0 < k)
    {V : Matrix (Fin n) (BlockIdx r) ℝ} (hV : ∀ i : Fin k, (V * blockInj r i).IsOrthonormalCols) :
    Matrix.spectralNorm (V * blockNeumannC V) ≤ 1 :=
  spectralNorm_le_one_of_gram_eq_one_sub _ _ (blockNeumann_gram_triple hk hV
    (W := (0 : Matrix (Fin n) (Fin 0) ℝ))
    (Matrix.isOrthonormalCols_iff.mpr (Subsingleton.elim _ _))).1

theorem spectralNorm_blockNeumannK_le_one (hk : 0 < k)
    {V : Matrix (Fin n) (BlockIdx r) ℝ} (hV : ∀ i : Fin k, (V * blockInj r i).IsOrthonormalCols) :
    Matrix.spectralNorm (blockNeumannK V) ≤ 1 :=
  spectralNorm_le_one_of_gram_eq_one_sub _ (V * blockNeumannC V) <| by
    rw [(blockNeumann_gram_triple hk hV (W := (0 : Matrix (Fin n) (Fin 0) ℝ))
      (Matrix.isOrthonormalCols_iff.mpr (Subsingleton.elim _ _))).1]; abel

theorem spectralNorm_blockNeumannC_le_two (hk : 0 < k)
    {V : Matrix (Fin n) (BlockIdx r) ℝ} (hV : ∀ i : Fin k, (V * blockInj r i).IsOrthonormalCols) :
    Matrix.spectralNorm (blockNeumannC V) ≤ 2 := by
  have h1 : Matrix.spectralNorm (1 : Matrix (BlockIdx r) (BlockIdx r) ℝ) ≤ 1 :=
    (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ by simp
  rw [show blockNeumannC V = 1 - blockNeumannK V by rw [blockNeumannK_def]; abel]
  linarith [Matrix.spectralNorm_sub_le (1 : Matrix (BlockIdx r) (BlockIdx r) ℝ) (blockNeumannK V),
    spectralNorm_blockNeumannK_le_one hk hV]

theorem blockNeumann_exchange (hk : 0 < k) (T : Matrix (BlockIdx r) (BlockIdx r) ℝ)
    (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ) :
    let K := blockNeumannK V; let S := blockNeumannS V W
    let Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩; let L := blockNeumannL hk T V W H
    T * K = K * T + S * H * Ekᵀ + L := by
  dsimp only; let U := blockStrictUpperGram V; let C := blockNeumannC V
  let Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  obtain ⟨hK_UC, hK_CU⟩ := blockNeumannK_eq_mul hk V
  rw [show blockNeumannL hk T V W H = (C * (1 + U)) * T * (U * C) - (C * U) * T * ((1 + U) * C) -
      blockNeumannS V W * H * (Ekᵀ * C) by
    rw [blockNeumannL_def, blockGlobalM_def, blockNeumannS_def]
    change C * (T * U - U * T - Vᵀ * W * H * Ekᵀ) * C = _
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc]; abel,
    blockNeumannC_mul_one_add hk V, Matrix.one_mul, one_add_mul_blockNeumannC hk V,
    Matrix.mul_one, blockInj_last_transpose_mul_blockNeumannC hk V, ← hK_UC, ← hK_CU]; abel

theorem spectralNorm_blockNeumannL_le (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {T : Matrix (BlockIdx r) (BlockIdx r) ℝ}
    (hT : T.IsSymm) (hTri : IsBlockTridiag T) {V : Matrix (Fin n) (BlockIdx r) ℝ}
    (hV : ∀ l : Fin k, (V * blockInj r l).IsOrthonormalCols) {W : Matrix (Fin n) (Fin s) ℝ}
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    {F : Matrix (Fin n) (BlockIdx r) ℝ}
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F) :
    Matrix.spectralNorm (blockNeumannL hk T V W H) ≤
      4 * blockGlobalMu k (Matrix.spectralNorm F) (blockDiagMax (blockGlobalM hk T V W H)) := by
  have hC := spectralNorm_blockNeumannC_le_two hk hV; rw [blockNeumannL_def]
  exact ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul ((Matrix.spectralNorm_mul_le _ _).trans
    (mul_le_mul hC (spectralNorm_blockGlobalM_le hk hA hT hTri hV hRec)
      (Matrix.spectralNorm_nonneg _) zero_le_two)) hC (Matrix.spectralNorm_nonneg _)
    (mul_nonneg zero_le_two (blockGlobalMu_nonneg k (blockDiagMax_nonneg _))))).trans_eq (by ring)
end NeumannAndExchange

/-! ### Dilated basis `VHat`, `WHat`, symmetric completion `Δ`, and Theorem `thm:block-global` -/
section GlobalModel
variable {n k s : ℕ} {r : Fin k → ℕ}

/-- Enlarged orthonormal basis `VHat = col(V C, V C K, ..., V C K^{k-1})`
(`\label{eq:dilation}`). -/
def blockDilatedV (V : Matrix (Fin n) (BlockIdx r) ℝ) : Matrix (Fin k × Fin n) (BlockIdx r) ℝ :=
  blockVertConcat fun j : Fin k ↦ V * blockNeumannC V * blockNeumannK V ^ (j : ℕ)

theorem blockDilatedV_def (V : Matrix (Fin n) (BlockIdx r) ℝ) : blockDilatedV V =
    blockVertConcat fun j : Fin k ↦ V * blockNeumannC V * blockNeumannK V ^ (j : ℕ) := by rfl

/-- Enlarged boundary block `WHat = col(Y, V C S, ..., V C K^{k-2} S)` (`\label{eq:dilation}`). -/
def blockDilatedW (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ) :
    Matrix (Fin k × Fin n) (Fin s) ℝ :=
  blockVertConcat fun j : Fin k ↦ if (j : ℕ) = 0 then blockNeumannY V W
    else V * blockNeumannC V * blockNeumannK V ^ ((j : ℕ) - 1) * blockNeumannS V W

theorem blockDilatedW_def (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ) :
    blockDilatedW V W = blockVertConcat fun j : Fin k ↦ if (j : ℕ) = 0 then blockNeumannY V W
      else V * blockNeumannC V * blockNeumannK V ^ ((j : ℕ) - 1) * blockNeumannS V W := by rfl

/-- Dilated residual `FHat = (I_k ⊗ A) VHat - VHat T - WHat H E_kᵀ`
(`\label{eq:dilated-recurrence}`). -/
def blockDilatedF (hk : 0 < k) (A : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (BlockIdx r) (BlockIdx r) ℝ) (V : Matrix (Fin n) (BlockIdx r) ℝ)
    (W : Matrix (Fin n) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ) :
    Matrix (Fin k × Fin n) (BlockIdx r) ℝ :=
  ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A) * blockDilatedV V - blockDilatedV V * T -
    blockDilatedW V W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ

theorem blockDilatedF_def (hk : 0 < k) (A : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (BlockIdx r) (BlockIdx r) ℝ) (V : Matrix (Fin n) (BlockIdx r) ℝ)
    (W : Matrix (Fin n) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ) :
    blockDilatedF hk A T V W H = ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A) * blockDilatedV V -
      blockDilatedV V * T - blockDilatedW V W * H *
        (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ := by rfl

/-- Symmetric completion `Δ = R VHatᵀ + VHat Rᵀ - VHat (VHatᵀ R) VHatᵀ`
(`\label{eq:symmetric-completion}`). -/
def blockSymmCompletion {m ι : Type*} [Fintype m] [Fintype ι] (VHat R : Matrix m ι ℝ) :
    Matrix m m ℝ := R * VHatᵀ + VHat * Rᵀ - VHat * (VHatᵀ * R) * VHatᵀ

theorem blockSymmCompletion_def {m ι : Type*} [Fintype m] [Fintype ι] (VHat R : Matrix m ι ℝ) :
    blockSymmCompletion VHat R = R * VHatᵀ + VHat * Rᵀ - VHat * (VHatᵀ * R) * VHatᵀ := by rfl

private lemma blockNeumannK_pow_eq_zero (hk : 0 < k) (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    blockNeumannK V ^ k = 0 := by
  obtain ⟨hUC, hCU⟩ := blockNeumannK_eq_mul hk V
  rw [hUC, Commute.mul_pow (hUC.symm.trans hCU) k, blockStrictUpperGram_pow_eq_zero,
    Matrix.zero_mul]

private lemma gram_telescope_step {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {X : Matrix ι₁ ι₂ ℝ} {K : Matrix ι₂ ι₂ ℝ} (hG : Xᵀ * X = 1 - Kᵀ * K) (j : ℕ) :
    (X * K ^ j)ᵀ * (X * K ^ j) = Kᵀ ^ j * K ^ j - Kᵀ ^ (j + 1) * K ^ (j + 1) := by
  rw [show (X * K ^ j)ᵀ * (X * K ^ j) = Kᵀ ^ j * (Xᵀ * X) * K ^ j by
      simp only [Matrix.transpose_mul, Matrix.transpose_pow, Matrix.mul_assoc], hG, Matrix.mul_sub,
    Matrix.mul_one, Matrix.sub_mul, show Kᵀ ^ (j + 1) = Kᵀ ^ j * Kᵀ from pow_succ _ j,
    show K ^ (j + 1) = K * K ^ j from pow_succ' K j]; simp only [Matrix.mul_assoc]

private lemma range_sum_sub_telescope {M : Type*} [AddCommGroup M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range m, (f j - f (j + 1)) = f 0 - f m := by
  induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; abel

private lemma gram_split_add {M : Type*} [AddCommMonoid M] (hk : 0 < k) (f : ℕ → M) :
    ∑ j ∈ Finset.range k, f j = f 0 + ∑ j ∈ Finset.range (k - 1), f (1 + j) := by
  have hk1 : k = 1 + (k - 1) := by omega
  rw [show ∑ j ∈ Finset.range k, f j = ∑ j ∈ Finset.range (1 + (k - 1)), f j by rw [← hk1],
    Finset.sum_range_add, Finset.sum_range_one]

theorem blockDilated_gram (hk : 0 < k)
    {V : Matrix (Fin n) (BlockIdx r) ℝ} (hV : ∀ i : Fin k, (V * blockInj r i).IsOrthonormalCols)
    {W : Matrix (Fin n) (Fin s) ℝ} (hW : W.IsOrthonormalCols) :
    (blockDilatedV V).IsOrthonormalCols ∧ (blockDilatedV V)ᵀ * blockDilatedW V W = 0 ∧
      Matrix.spectralNorm (blockDilatedW V W) ≤ 1 := by
  obtain ⟨hG1, hG2, hG3⟩ := blockNeumann_gram_triple hk hV hW
  let K := blockNeumannK V; let S := blockNeumannS V W; let Y := blockNeumannY V W
  let X := V * blockNeumannC V; have hG1' : Xᵀ * X = 1 - Kᵀ * K := hG1
  have hKk : K ^ k = 0 := blockNeumannK_pow_eq_zero hk V
  refine ⟨?_, ?_, spectralNorm_le_one_of_gram_eq_one_sub _ (K ^ (k - 1) * S) ?_⟩
  · rw [Matrix.isOrthonormalCols_iff, blockDilatedV_def,
      blockVertConcat_transpose_mul_blockVertConcat,
      Fin.sum_univ_eq_sum_range (fun j ↦ (X * K ^ j)ᵀ * (X * K ^ j)) k,
      Finset.sum_congr rfl fun j _ ↦ gram_telescope_step hG1' j,
      range_sum_sub_telescope (fun j ↦ Kᵀ ^ j * K ^ j) k, pow_zero, pow_zero, Matrix.one_mul,
      hKk, Matrix.mul_zero, sub_zero]
  · rw [blockDilatedV_def, blockDilatedW_def, blockVertConcat_transpose_mul_blockVertConcat,
      Fin.sum_univ_eq_sum_range (fun j ↦ (X * K ^ j)ᵀ *
        (if j = 0 then Y else X * K ^ (j - 1) * S)) k, gram_split_add hk,
      ite_eq_left_iff.mpr (by omega), pow_zero, Matrix.mul_one, hG2, Matrix.neg_mul,
      Finset.sum_congr rfl fun j _ ↦ show (X * K ^ (1 + j))ᵀ *
          (if 1 + j = 0 then Y else X * K ^ (1 + j - 1) * S) =
          Kᵀ ^ (j + 1) * K ^ j * S - Kᵀ ^ (j + 2) * K ^ (j + 1) * S by
        rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel_left, Nat.add_comm 1 j,
          show (X * K ^ (j + 1))ᵀ * (X * K ^ j * S) = Kᵀ ^ (j + 1) * (Xᵀ * X) * (K ^ j * S) by
            simp only [Matrix.transpose_mul, Matrix.transpose_pow, Matrix.mul_assoc], hG1',
          Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
          show Kᵀ ^ (j + 2) = Kᵀ ^ (j + 1) * Kᵀ from pow_succ _ (j + 1),
          show K ^ (j + 1) = K * K ^ j from pow_succ' K j]; simp only [Matrix.mul_assoc],
      range_sum_sub_telescope (fun j ↦ Kᵀ ^ (j + 1) * K ^ j * S) (k - 1), pow_zero, pow_one,
      Matrix.mul_one, show -(Kᵀ * S) + (Kᵀ * S - Kᵀ ^ (k - 1 + 1) * K ^ (k - 1) * S) =
        -(Kᵀ ^ k * K ^ (k - 1) * S) by rw [Nat.sub_add_cancel hk]; abel,
      ← Matrix.transpose_pow, hKk, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul,
      neg_zero]
  · rw [blockDilatedW_def, blockVertConcat_transpose_mul_blockVertConcat,
      Fin.sum_univ_eq_sum_range (fun j ↦ (if j = 0 then Y else X * K ^ (j - 1) * S)ᵀ *
        (if j = 0 then Y else X * K ^ (j - 1) * S)) k, gram_split_add hk,
      ite_eq_left_iff.mpr (by omega), Finset.sum_congr rfl fun j _ ↦ show
          (if 1 + j = 0 then Y else X * K ^ (1 + j - 1) * S)ᵀ *
            (if 1 + j = 0 then Y else X * K ^ (1 + j - 1) * S) =
          Sᵀ * Kᵀ ^ j * K ^ j * S - Sᵀ * Kᵀ ^ (j + 1) * K ^ (j + 1) * S by
        rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel_left,
          show (X * K ^ j * S)ᵀ * (X * K ^ j * S) = Sᵀ * ((X * K ^ j)ᵀ * (X * K ^ j)) * S by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc], gram_telescope_step hG1' j]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc],
      range_sum_sub_telescope (fun j ↦ Sᵀ * Kᵀ ^ j * K ^ j * S) (k - 1), pow_zero, pow_zero,
      Matrix.mul_one, Matrix.mul_one, show Yᵀ * Y + (Sᵀ * S - Sᵀ * Kᵀ ^ (k - 1) * K ^ (k - 1) * S) =
        (Sᵀ * S + Yᵀ * Y) - Sᵀ * Kᵀ ^ (k - 1) * K ^ (k - 1) * S by abel, hG3]
    simp only [Matrix.transpose_mul, Matrix.transpose_pow, Matrix.mul_assoc]

theorem blockDilatedV_first_block (hk : 0 < k) (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    blockDilatedV V * blockInj r ⟨0, hk⟩ =
      blockVertConcat fun j : Fin k ↦ if (j : ℕ) = 0 then V * blockInj r ⟨0, hk⟩ else 0 := by
  rw [blockDilatedV_def, blockVertConcat_mul]; congr 1; funext j
  cases h : (j : ℕ) with
  | zero => simp [pow_zero, Matrix.mul_one, Matrix.mul_assoc, blockNeumannC_mul_blockInj_zero]
  | succ m => simp [pow_succ, Matrix.mul_assoc, blockNeumannK_mul_blockInj_zero]

theorem blockDilated_recurrence (hk : 0 < k) (A : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (BlockIdx r) (BlockIdx r) ℝ) (V : Matrix (Fin n) (BlockIdx r) ℝ)
    (W : Matrix (Fin n) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ) :
    ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A) * blockDilatedV V = blockDilatedV V * T +
      blockDilatedW V W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ +
      blockDilatedF hk A T V W H := by rw [blockDilatedF_def]; abel

private def blockDilatedRowP (hk : 0 < k) (T : Matrix (BlockIdx r) (BlockIdx r) ℝ)
    (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ)
    (F : Matrix (Fin n) (BlockIdx r) ℝ) : ℕ → Matrix (Fin n) (BlockIdx r) ℝ
  | 0 => F * blockNeumannC V - V * blockNeumannL hk T V W H
  | j + 1 => (V * blockNeumannC V) * blockNeumannK V ^ j * blockNeumannL hk T V W H +
      blockDilatedRowP hk T V W H F j * blockNeumannK V

private lemma blockDilatedRowP_closed_eq (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} {T : Matrix (BlockIdx r) (BlockIdx r) ℝ}
    {V : Matrix (Fin n) (BlockIdx r) ℝ} {W : Matrix (Fin n) (Fin s) ℝ}
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    {F : Matrix (Fin n) (BlockIdx r) ℝ}
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F) :
    ∀ j : ℕ, A * (V * blockNeumannC V * blockNeumannK V ^ j) -
      (V * blockNeumannC V * blockNeumannK V ^ j) * T -
      (if j = 0 then blockNeumannY V W
       else V * blockNeumannC V * blockNeumannK V ^ (j - 1) * blockNeumannS V W) * H *
        (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ =
      blockDilatedRowP hk T V W H F j := by
  let C := blockNeumannC V; let K := blockNeumannK V; let S := blockNeumannS V W
  let Y := blockNeumannY V W; let L := blockNeumannL hk T V W H
  set Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  have hex : T * K = K * T + S * H * Ekᵀ + L := blockNeumann_exchange hk T V W H
  intro j; induction j with
  | zero =>
    simp only [↓reduceIte, pow_zero, Matrix.mul_one, blockDilatedRowP]
    have hT_C : T * C = C * T - S * H * Ekᵀ - L := by
      have hsub : T * (1 - C) = (1 - C) * T + S * H * Ekᵀ + L := by
        simpa [K, blockNeumannK_def] using hex
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul] at hsub
      ext p q; have := congrFun (congrFun hsub p) q; simp only [Matrix.sub_apply, Matrix.add_apply]
        at this ⊢; linarith
    rw [show A * (V * C) = V * (T * C) + W * H * Ekᵀ + F * C by
      rw [← Matrix.mul_assoc, hRec]; simp only [Matrix.add_mul, Matrix.mul_assoc]
      rw [blockInj_last_transpose_mul_blockNeumannC hk V], hT_C, blockNeumannY_def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  | succ j ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, blockDilatedRowP]
    have hprev_K : (A * (V * C * K ^ j) - (V * C * K ^ j) * T -
        (if j = 0 then Y else V * C * K ^ (j - 1) * S) * H * Ekᵀ) * K =
        A * (V * C * K ^ (j + 1)) - (V * C * K ^ j) * (T * K) := by
      simp only [Matrix.sub_mul, Matrix.mul_assoc, pow_succ]
      rw [blockInj_last_transpose_mul_blockNeumannK hk V, Matrix.mul_zero, Matrix.mul_zero,
        sub_zero]
    calc A * (V * C * K ^ (j + 1)) - V * C * K ^ (j + 1) * T - V * C * K ^ j * S * H * Ekᵀ
        = (A * (V * C * K ^ (j + 1)) - (V * C * K ^ j) * (T * K)) + (V * C) * K ^ j * L := by
          rw [Matrix.mul_assoc (V * C) (K ^ (j + 1)) T, pow_succ, Matrix.mul_assoc (K ^ j) K T,
            show K * T = T * K - S * H * Ekᵀ - L by rw [hex]; abel]
          simp only [Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = (V * C) * K ^ j * L + blockDilatedRowP hk T V W H F j * K := by rw [← hprev_K, ih]; abel

theorem spectralNorm_blockDilatedF_le (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {T : Matrix (BlockIdx r) (BlockIdx r) ℝ}
    (hT : T.IsSymm) (hTri : IsBlockTridiag T) {V : Matrix (Fin n) (BlockIdx r) ℝ}
    (hV : ∀ l : Fin k, (V * blockInj r l).IsOrthonormalCols) {W : Matrix (Fin n) (Fin s) ℝ}
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    {F : Matrix (Fin n) (BlockIdx r) ℝ}
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F) :
    let e := Matrix.spectralNorm F; let ζ := blockDiagMax (blockGlobalM hk T V W H)
    let μ := blockGlobalMu k e ζ
    Matrix.spectralNorm (blockDilatedF hk A T V W H) ≤
      2 * Real.sqrt k * e + 4 * Real.sqrt k * (Real.sqrt k + (k : ℝ) - 1) * μ := by
  dsimp only; let e := Matrix.spectralNorm F; let ζ := blockDiagMax (blockGlobalM hk T V W H)
  let μ := blockGlobalMu k e ζ; have he_nn : 0 ≤ e := Matrix.spectralNorm_nonneg F
  have hmu_nn : 0 ≤ μ := blockGlobalMu_nonneg k (blockDiagMax_nonneg _)
  have hV_norm : Matrix.spectralNorm V ≤ Real.sqrt k := by
    rw [← blockHorizConcat_blocks_eq V]; exact spectralNorm_blockHorizConcat_le hV
  have hK_norm := spectralNorm_blockNeumannK_le_one hk hV
  have hL_norm := spectralNorm_blockNeumannL_le hk hA hT hTri hV hRec
  have hK_pow_le : ∀ j : ℕ, Matrix.spectralNorm (blockNeumannK V ^ j) ≤ 1 := by
    intro j; induction j with
    | zero => exact (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ by simp
    | succ j ih =>
      rw [pow_succ]; exact (Matrix.spectralNorm_mul_le _ _).trans <|
        (mul_le_mul ih hK_norm (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hPj_le : ∀ j : ℕ, Matrix.spectralNorm (blockDilatedRowP hk T V W H F j) ≤
      2 * e + 4 * (Real.sqrt k + (j : ℝ)) * μ := by
    intro j; induction j with
    | zero =>
      simp only [blockDilatedRowP, Nat.cast_zero, add_zero]
      have hFC := (Matrix.spectralNorm_mul_le F (blockNeumannC V)).trans ((mul_le_mul_of_nonneg_left
        (spectralNorm_blockNeumannC_le_two hk hV) he_nn).trans_eq (mul_comm _ _))
      have hVL : Matrix.spectralNorm (V * blockNeumannL hk T V W H) ≤ 4 * Real.sqrt k * μ :=
        (Matrix.spectralNorm_mul_le _ _).trans ((mul_le_mul hV_norm hL_norm
          (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring))
      exact (Matrix.spectralNorm_sub_le _ _).trans (by linarith)
    | succ j ih =>
      simp only [blockDilatedRowP, Nat.cast_succ]
      have hXKL := (Matrix.spectralNorm_mul_le ((V * blockNeumannC V) * blockNeumannK V ^ j)
        (blockNeumannL hk T V W H)).trans ((mul_le_mul ((Matrix.spectralNorm_mul_le _ _).trans
        ((mul_le_mul (spectralNorm_mul_blockNeumannC_le_one hk hV) (hK_pow_le j)
          (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul 1))) hL_norm
        (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have hPK := (Matrix.spectralNorm_mul_le _ (blockNeumannK V)).trans ((mul_le_mul ih hK_norm
        (Matrix.spectralNorm_nonneg _) (by positivity)).trans_eq (mul_one _))
      exact (Matrix.spectralNorm_add_le _ _).trans (by linarith)
  rw [show blockDilatedF hk A T V W H =
      blockVertConcat fun j : Fin k ↦ blockDilatedRowP hk T V W H F (j : ℕ) by
    rw [blockDilatedF_def, blockDilatedV_def, blockDilatedW_def, kronecker_one_mul_blockVertConcat,
      blockVertConcat_mul, blockVertConcat_mul, blockVertConcat_mul]
    ext ⟨j, a⟩ q; simpa only [Matrix.sub_apply, blockVertConcat_apply] using
      congrFun (congrFun (blockDilatedRowP_closed_eq hk hRec (j : ℕ)) a) q]
  have hB_nn : 0 ≤ 2 * e + 4 * (Real.sqrt k + (k : ℝ) - 1) * μ := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : 0 ≤ Real.sqrt k + (k : ℝ) - 1 := by linarith [Real.sqrt_nonneg k]
    positivity
  refine (spectralNorm_blockVertConcat_le _ hB_nn fun j ↦ (hPj_le (j : ℕ)).trans ?_).trans_eq
    (by ring)
  have hj_le : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.2
  nlinarith

theorem blockSymmCompletion_spec {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] [DecidableEq ι] {VHat R : Matrix m ι ℝ} (hV : VHat.IsOrthonormalCols)
    (hSymR : (VHatᵀ * R).IsSymm) : (blockSymmCompletion VHat R).IsSymm ∧
      blockSymmCompletion VHat R * VHat = R ∧
      Matrix.spectralNorm (blockSymmCompletion VHat R) ≤ 2 * Matrix.spectralNorm R := by
  have htr : Rᵀ * VHat = VHatᵀ * R := by
    rw [← Matrix.transpose_transpose (Rᵀ * VHat), Matrix.transpose_mul, Matrix.transpose_transpose]
    exact hSymR.eq
  have hnorm1 : Matrix.spectralNorm (R * VHatᵀ) ≤ Matrix.spectralNorm R :=
    (Matrix.spectralNorm_mul_le R VHatᵀ).trans <| by
      rw [Matrix.spectralNorm_transpose]
      exact mul_le_of_le_one_right (Matrix.spectralNorm_nonneg R) hV.spectralNorm_le_one
  have hnorm2 := (Matrix.spectralNorm_mul_le (VHat * Rᵀ) (1 - VHat * VHatᵀ)).trans
    ((mul_le_mul ((Matrix.spectralNorm_mul_le _ _).trans
      (mul_le_of_le_one_left (Matrix.spectralNorm_nonneg _) hV.spectralNorm_le_one))
      hV.spectralNorm_one_sub_mul_transpose_self_le_one (Matrix.spectralNorm_nonneg _)
      (Matrix.spectralNorm_nonneg _)).trans_eq (by rw [mul_one, Matrix.spectralNorm_transpose]))
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsSymm, blockSymmCompletion_def]; simp only [Matrix.transpose_sub,
      Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [← Matrix.mul_assoc VHat (Rᵀ * VHat) VHatᵀ, htr]; abel
  · rw [blockSymmCompletion_def]; simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp hV, htr, Matrix.mul_one]; abel
  · rw [show blockSymmCompletion VHat R = R * VHatᵀ + VHat * Rᵀ * (1 - VHat * VHatᵀ) by
      rw [blockSymmCompletion_def, Matrix.mul_sub, Matrix.mul_one,
        show VHat * Rᵀ * (VHat * VHatᵀ) = VHat * (Rᵀ * VHat) * VHatᵀ by simp [Matrix.mul_assoc],
        htr]; abel]
    linarith [Matrix.spectralNorm_add_le (R * VHatᵀ) (VHat * Rᵀ * (1 - VHat * VHatᵀ))]

private lemma blockDilatedV_transpose_mul_neg_F_isSymm (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {T : Matrix (BlockIdx r) (BlockIdx r) ℝ}
    (hT : T.IsSymm) {V : Matrix (Fin n) (BlockIdx r) ℝ}
    (hV : ∀ i : Fin k, (V * blockInj r i).IsOrthonormalCols) {W : Matrix (Fin n) (Fin s) ℝ}
    (hW : W.IsOrthonormalCols)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ) :
    ((blockDilatedV V)ᵀ * (-blockDilatedF hk A T V W H)).IsSymm := by
  obtain ⟨hVHat, hVW_orth, _⟩ := blockDilated_gram hk hV hW
  have hIkA : ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, hA.eq]
  have hmul := congrArg ((blockDilatedV V)ᵀ * ·) (blockDilated_recurrence hk A T V W H)
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hVHat,
    Matrix.one_mul, hVW_orth, Matrix.zero_mul, add_zero] at hmul
  rw [Matrix.IsSymm, Matrix.mul_neg, Matrix.transpose_neg, neg_inj, eq_sub_of_add_eq' hmul.symm]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    hIkA.eq, hT.eq, Matrix.mul_assoc]

/-- **Theorem `\label{thm:block-global}`**: given symmetric `A`, symmetric block-tridiagonal `T`,
blockwise orthonormal `V`, orthonormal `W`, and `A V = V T + W H E_kᵀ + F`, constructs `VHat`,
`WHat`, and symmetric `Δ` with `(I_k ⊗ A + Δ) VHat = VHat T + WHat H E_kᵀ`, initial-block
preservation, and `‖Δ‖_2 ≤ 2 (2 √k e + 4 √k (√k + k - 1) μ)`. -/
theorem block_global_enlarged_lanczos (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {T : Matrix (BlockIdx r) (BlockIdx r) ℝ}
    (hT : T.IsSymm) (hTri : IsBlockTridiag T) {V : Matrix (Fin n) (BlockIdx r) ℝ}
    (hV : ∀ i : Fin k, (V * blockInj r i).IsOrthonormalCols) {W : Matrix (Fin n) (Fin s) ℝ}
    (hW : W.IsOrthonormalCols) (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ)
    {F : Matrix (Fin n) (BlockIdx r) ℝ}
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F) :
    let Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩; let e := Matrix.spectralNorm F
    let ζ := blockDiagMax (blockGlobalM hk T V W H); let μ := blockGlobalMu k e ζ
    ∃ (VHat : Matrix (Fin k × Fin n) (BlockIdx r) ℝ) (WHat : Matrix (Fin k × Fin n) (Fin s) ℝ)
      (Delta : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ), Delta.IsSymm ∧
      VHat.IsOrthonormalCols ∧ VHatᵀ * WHat = 0 ∧ Matrix.spectralNorm WHat ≤ 1 ∧
      ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A + Delta) * VHat = VHat * T + WHat * H * Ekᵀ ∧
      VHat * blockInj r ⟨0, hk⟩ =
        blockVertConcat (fun j : Fin k ↦ if (j : ℕ) = 0 then V * blockInj r ⟨0, hk⟩ else 0) ∧
      Matrix.spectralNorm Delta ≤
        2 * (2 * Real.sqrt k * e + 4 * Real.sqrt k * (Real.sqrt k + (k : ℝ) - 1) * μ) := by
  dsimp only; let VHat := blockDilatedV V; let WHat := blockDilatedW V W
  let Delta := blockSymmCompletion VHat (-blockDilatedF hk A T V W H)
  obtain ⟨hVHat, hVW_orth, hWHat_norm⟩ := blockDilated_gram hk hV hW
  obtain ⟨hDelta_symm, hDelta_VHat, hDelta_norm⟩ :=
    blockSymmCompletion_spec hVHat (blockDilatedV_transpose_mul_neg_F_isSymm hk hA hT hV hW H)
  refine ⟨VHat, WHat, Delta, hDelta_symm, hVHat, hVW_orth, hWHat_norm, ?_,
    blockDilatedV_first_block hk V, ?_⟩
  · rw [Matrix.add_mul, hDelta_VHat, blockDilated_recurrence hk A T V W H]
    change VHat * T + WHat * H * _ + _ + (-_) = _; abel
  · rw [Matrix.spectralNorm_neg] at hDelta_norm; exact hDelta_norm.trans
      (mul_le_mul_of_nonneg_left (spectralNorm_blockDilatedF_le hk hA hT hTri hV hRec) zero_le_two)
end GlobalModel
/-! ### Corollary `cor:block-boundary-factorization` and Variable-Width Non-Vacuity Witness -/
section BoundaryFactorizationAndWitness
variable {n k s : ℕ} {r : Fin k → ℕ}
/-- **Corollary `\label{cor:block-boundary-factorization}`**: given
`(I_k ⊗ A + Δ) VHat = VHat T + WHat H E_kᵀ` and `VHatᵀ WHat = 0`, constructs `WHat H = WBar HBar`
with `t = rank(WHat H)`, `WBarᵀ WBar = I_t`, `VHatᵀ WBar = 0`, `rank(HBar) = t`. -/
theorem block_boundary_factorization (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} {Delta : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ}
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} {VHat : Matrix (Fin k × Fin n) (BlockIdx r) ℝ}
    {WHat : Matrix (Fin k × Fin n) (Fin s) ℝ}
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ)
    (hVW_orth : VHatᵀ * WHat = 0)
    (hModel : ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A + Delta) * VHat =
      VHat * T + WHat * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) :
    let t := (WHat * H).rank
    ∃ (WBar : Matrix (Fin k × Fin n) (Fin t) ℝ)
      (HBar : Matrix (Fin t) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ),
      WHat * H = WBar * HBar ∧ WBar.IsOrthonormalCols ∧ VHatᵀ * WBar = 0 ∧ HBar.rank = t ∧
      ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A + Delta) * VHat =
        VHat * T + WBar * HBar * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ := by
  dsimp only; let B := WHat * H
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin k × Fin n)) := LinearMap.range B.toEuclideanLin
  let b : OrthonormalBasis (Fin B.rank) ℝ S := (stdOrthonormalBasis ℝ S).reindex
    (finCongr (Matrix.rank_eq_finrank_range_toEuclideanLin B).symm)
  let WBar : Matrix (Fin k × Fin n) (Fin B.rank) ℝ :=
    Matrix.of fun p j ↦ (b j : EuclideanSpace ℝ (Fin k × Fin n)).ofLp p
  let HBar : Matrix (Fin B.rank) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ := WBarᵀ * B
  have hWBar_orth : WBar.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j; rw [Matrix.one_apply, Matrix.mul_apply, ← orthonormal_iff_ite.mp b.orthonormal,
      Submodule.coe_inner, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [WBar, Matrix.transpose_apply, Matrix.of_apply, RCLike.inner_apply', conj_trivial]
  have hWBar_col : ∀ j : Fin B.rank, WBar.toEuclideanLin (EuclideanSpace.single j 1) =
      (b j : EuclideanSpace ℝ (Fin k × Fin n)) := fun j ↦ by
    ext p; change (WBar *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) p = _
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [WBar]
  have hrange_eq : LinearMap.range WBar.toEuclideanLin = S := by
    refine le_antisymm (by
      rintro _ ⟨x, rfl⟩; rw [show x = ∑ j, x.ofLp j • EuclideanSpace.single j 1 by
        ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      exact Submodule.sum_mem S fun j _ ↦ by
        rw [map_smul, hWBar_col j]; exact Submodule.smul_mem S _ (b j).2) fun y hy ↦ ?_
    refine ⟨∑ j : Fin B.rank, b.repr ⟨y, hy⟩ j • EuclideanSpace.single j 1, ?_⟩
    have hval := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩).symm; rw [Submodule.coe_sum] at hval
    rw [map_sum]; exact (Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, hWBar_col j, Submodule.coe_smul]).trans hval.symm
  have hfac : WHat * H = WBar * HBar := by
    change B = WBar * (WBarᵀ * B); rw [← Matrix.mul_assoc]; symm
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)
    have hx : (WBar * WBarᵀ * B).toEuclideanLin x =
        (LinearMap.toContinuousLinearMap (WBar * WBarᵀ).toEuclideanLin) (B.toEuclideanLin x) :=
      WithLp.ofLp_injective 2 (by
        change (WBar * WBarᵀ * B) *ᵥ x.ofLp = (WBar * WBarᵀ) *ᵥ (B *ᵥ x.ofLp)
        rw [Matrix.mulVec_mulVec])
    rw [hx, hWBar_orth.toEuclideanLin_mul_transpose_eq_starProjection]
    exact Submodule.starProjection_eq_self_iff.mpr (hrange_eq ▸ ⟨x, rfl⟩)
  have hVWBar : VHatᵀ * WBar = 0 := by
    ext p j; rcases (b j).2 with ⟨z, hz⟩
    rw [show (VHatᵀ * WBar) p j = ((VHatᵀ * (WHat * H)) *ᵥ z.ofLp) p by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [show WBar q j = (B *ᵥ z.ofLp) q from
        congrArg (fun w : EuclideanSpace ℝ (Fin k × Fin n) ↦ w.ofLp q) hz.symm],
      ← Matrix.mul_assoc, hVW_orth, Matrix.zero_mul, Matrix.zero_mulVec]; rfl
  exact ⟨WBar, HBar, hfac, hWBar_orth, hVWBar, by
    have := (congrArg Matrix.rank hfac).symm; rwa [hWBar_orth.rank_mul_left] at this,
    hModel.trans (congrArg (fun M ↦ VHat * T + M * _) hfac)⟩

/-- Blockwise recurrence and orthogonal block-gauge equivariance (`main.tex:3392-3394`):
`VHat' = VHat * blockDiagonal' Q`, `T' = (blockDiagonal' Q)ᵀ * T * blockDiagonal' Q` preserve
orthonormality, block-tridiagonal symmetry, full subdiagonal rank, and the boundary recurrence. -/
theorem block_boundary_exact_variable_lanczos {t : ℕ} (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} {Delta : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ}
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : T.IsSymm) (hTri : IsBlockTridiag T)
    {VHat : Matrix (Fin k × Fin n) (BlockIdx r) ℝ} (hVHat : VHat.IsOrthonormalCols)
    {WBar : Matrix (Fin k × Fin n) (Fin t) ℝ} (_hWBar : WBar.IsOrthonormalCols)
    (hVW : VHatᵀ * WBar = 0)
    {HBar : Matrix (Fin t) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ} (hHBar : HBar.rank = t)
    (hModel : ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A + Delta) * VHat =
      VHat * T + WBar * HBar * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ)
    (hFullRank : ∀ i : Fin k, ∀ _hi : 0 < (i : ℕ),
      (blockSubmatrix T i ⟨(i : ℕ) - 1, by omega⟩).rank = r i)
    (Q : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (hQ_left : ∀ i : Fin k, (Q i)ᵀ * Q i = 1) (hQ_right : ∀ i : Fin k, Q i * (Q i)ᵀ = 1) :
    let QDiag := Matrix.blockDiagonal' Q; let VHat' := VHat * QDiag; let T' := QDiagᵀ * T * QDiag
    let kLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩; let HBar' := HBar * Q kLast
    VHat'.IsOrthonormalCols ∧ T'.IsSymm ∧ IsBlockTridiag T' ∧ VHat'ᵀ * WBar = 0 ∧
      HBar'.rank = t ∧
      (∀ i : Fin k, ∀ _hi : 0 < (i : ℕ),
        (blockSubmatrix T' i ⟨(i : ℕ) - 1, by omega⟩).rank = r i) ∧
      ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A + Delta) * VHat' =
        VHat' * T' + WBar * HBar' * (blockInj r kLast)ᵀ := by
  dsimp only; let QDiag := Matrix.blockDiagonal' Q
  let kLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  have hQD_tr : QDiagᵀ = Matrix.blockDiagonal' (fun i ↦ (Q i)ᵀ) := Matrix.blockDiagonal'_transpose Q
  have hQD_left : QDiagᵀ * QDiag = 1 := by rw [hQD_tr, ← Matrix.blockDiagonal'_mul,
    show (fun i ↦ (Q i)ᵀ * Q i) = 1 from funext hQ_left, Matrix.blockDiagonal'_one]
  have hQD_right : QDiag * QDiagᵀ = 1 := by rw [hQD_tr, ← Matrix.blockDiagonal'_mul,
    show (fun i ↦ Q i * (Q i)ᵀ) = 1 from funext hQ_right, Matrix.blockDiagonal'_one]
  have hT'_blk : ∀ i j : Fin k, blockSubmatrix (QDiagᵀ * T * QDiag) i j =
      (Q i)ᵀ * blockSubmatrix T i j * Q j := fun i j ↦ by
    rw [blockSubmatrix_def, show (blockInj r i)ᵀ * (QDiagᵀ * T * QDiag) * blockInj r j =
      ((blockInj r i)ᵀ * Matrix.blockDiagonal' (fun l ↦ (Q l)ᵀ)) * T *
        (Matrix.blockDiagonal' Q * blockInj r j) by
      rw [hQD_tr]; simp only [QDiag, Matrix.mul_assoc],
      blockInj_transpose_mul_blockDiagonal', blockDiagonal'_mul_blockInj, blockSubmatrix_def]
    simp only [Matrix.mul_assoc]
  have hQt_orth : ∀ i : Fin k, (Q i)ᵀ.IsOrthonormalCols := fun i ↦
    Matrix.isOrthonormalCols_iff.mpr (by rw [Matrix.transpose_transpose, hQ_right])
  refine ⟨Matrix.isOrthonormalCols_iff.mpr (by rw [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc VHatᵀ, Matrix.isOrthonormalCols_iff.mp hVHat, Matrix.one_mul, hQD_left]),
    by rw [Matrix.IsSymm]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hT.eq,
      Matrix.mul_assoc],
    (isBlockTridiag_iff _).mpr fun i j hij ↦ by
      rw [hT'_blk, hTri.blockSubmatrix_eq_zero hij, Matrix.mul_zero, Matrix.zero_mul],
    by rw [Matrix.transpose_mul, Matrix.mul_assoc, hVW, Matrix.mul_zero],
    by rw [← Matrix.rank_transpose (HBar * Q kLast), Matrix.transpose_mul,
      (hQt_orth kLast).rank_mul_left, Matrix.rank_transpose, hHBar],
    fun i hi ↦ ?_, ?_⟩
  · let ip : Fin k := ⟨(i : ℕ) - 1, by omega⟩
    rw [hT'_blk i ip, Matrix.mul_assoc, (hQt_orth i).rank_mul_left,
      ← Matrix.rank_transpose (blockSubmatrix T i ip * Q ip), Matrix.transpose_mul,
      (hQt_orth ip).rank_mul_left, Matrix.rank_transpose]; exact hFullRank i hi
  · rw [← Matrix.mul_assoc, hModel]; change (VHat * T + WBar * HBar * (blockInj r kLast)ᵀ) * QDiag =
      VHat * QDiag * (QDiagᵀ * T * QDiag) + WBar * (HBar * Q kLast) * (blockInj r kLast)ᵀ
    rw [show (VHat * T + WBar * HBar * (blockInj r kLast)ᵀ) * QDiag =
      VHat * (QDiag * QDiagᵀ) * T * QDiag + WBar * HBar * ((blockInj r kLast)ᵀ * QDiag) by
      rw [hQD_right, Matrix.mul_one]; simp only [Matrix.add_mul, Matrix.mul_assoc],
      blockInj_transpose_mul_blockDiagonal']; simp only [Matrix.mul_assoc]

/-- Concrete multi-block (`k = 2`), variable-width (`r 0 = 2`, `r 1 = 1`), `U ≠ 0`, `H ≠ 0`
non-vacuity witness on `n = 4` (`\label{thm:block-global}`,
`\label{cor:block-boundary-factorization}`). -/
theorem block_global_variable_width_witness :
    let r : Fin 2 → ℕ := fun i ↦ if i.val = 0 then 2 else 1
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (V : Matrix (Fin 4) (BlockIdx r) ℝ)
      (W : Matrix (Fin 4) (Fin 1) ℝ)
      (H : Matrix (Fin 1) (Fin (r ⟨2 - 1, Nat.sub_lt (by decide) Nat.one_pos⟩)) ℝ)
      (T : Matrix (BlockIdx r) (BlockIdx r) ℝ) (F : Matrix (Fin 4) (BlockIdx r) ℝ),
      r 0 = 2 ∧ r 1 = 1 ∧ A.IsSymm ∧ T.IsSymm ∧ IsBlockTridiag T ∧
      (∀ i : Fin 2, (V * blockInj r i).IsOrthonormalCols) ∧ W.IsOrthonormalCols ∧
      blockStrictUpperGram V ≠ 0 ∧ H ≠ 0 ∧
      A * V = V * T + W * H * (blockInj r ⟨2 - 1, Nat.sub_lt (by decide) Nat.one_pos⟩)ᵀ + F ∧
      ∃ (VHat : Matrix (Fin 2 × Fin 4) (BlockIdx r) ℝ) (WHat : Matrix (Fin 2 × Fin 4) (Fin 1) ℝ)
        (Delta : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ),
        Delta.IsSymm ∧ VHat.IsOrthonormalCols ∧ VHatᵀ * WHat = 0 ∧
        Matrix.spectralNorm WHat ≤ 1 ∧ (WHat * H).rank = 1 ∧
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ A + Delta) * VHat =
          VHat * T + WHat * H * (blockInj r ⟨2 - 1, Nat.sub_lt (by decide) Nat.one_pos⟩)ᵀ ∧
        VHat * blockInj r ⟨0, by decide⟩ = blockVertConcat
          (fun j : Fin 2 ↦ if (j : ℕ) = 0 then V * blockInj r ⟨0, by decide⟩ else 0) ∧
        (∃ (WBar : Matrix (Fin 2 × Fin 4) (Fin (WHat * H).rank) ℝ) (HBar :
            Matrix (Fin (WHat * H).rank) (Fin (r ⟨2 - 1, Nat.sub_lt (by decide) Nat.one_pos⟩)) ℝ),
          WHat * H = WBar * HBar ∧ WBar.IsOrthonormalCols ∧ VHatᵀ * WBar = 0 ∧
          HBar.rank = (WHat * H).rank ∧ ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ A + Delta) * VHat =
            VHat * T +
              WBar * HBar * (blockInj r ⟨2 - 1, Nat.sub_lt (by decide) Nat.one_pos⟩)ᵀ) := by
  dsimp only; let r : Fin 2 → ℕ := fun i ↦ if i.val = 0 then 2 else 1
  have hk : 0 < 2 := by decide
  let kLast : Fin 2 := ⟨2 - 1, Nat.sub_lt hk Nat.one_pos⟩
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 2, 3, 4]
  let V0 : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0; 0, 0]
  let V1 : Matrix (Fin 4) (Fin 1) ℝ := !![3 / 5; 0; 4 / 5; 0]
  let Vblk : ∀ i : Fin 2, Matrix (Fin 4) (Fin (r i)) ℝ | ⟨0, _⟩ => V0 | ⟨1, _⟩ => V1
  let V : Matrix (Fin 4) (BlockIdx r) ℝ := blockHorizConcat Vblk
  let W : Matrix (Fin 4) (Fin 1) ℝ := !![0; 0; 0; 1]
  let H : Matrix (Fin 1) (Fin (r kLast)) ℝ := Matrix.of fun _ _ ↦ 1
  let T : Matrix (BlockIdx r) (BlockIdx r) ℝ := 0
  let F : Matrix (Fin 4) (BlockIdx r) ℝ := A * V - V * T - W * H * (blockInj r kLast)ᵀ
  have hV : ∀ i : Fin 2, (V * blockInj r i).IsOrthonormalCols := fun i ↦ by
    dsimp only [V]; rw [blockHorizConcat_mul_blockInj, Matrix.isOrthonormalCols_iff]
    fin_cases i <;> (ext a b; fin_cases a <;> fin_cases b <;>
      norm_num [Vblk, V0, V1, Matrix.mul_apply, Fin.sum_univ_four])
  have hW : W.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i; fin_cases j; simp [W, Matrix.mul_apply, Fin.sum_univ_four]
  have hU_ne : blockStrictUpperGram V ≠ 0 := fun h0 ↦ by
    have hent := congrFun (congrFun h0 ⟨0, ⟨0, by decide⟩⟩) ⟨1, ⟨0, by decide⟩⟩
    norm_num [blockStrictUpperGram_apply, show (0 : Fin 2) < 1 by decide,
      Matrix.mul_apply, Fin.sum_univ_four, V, blockHorizConcat_apply, Vblk, V0, V1] at hent
  have hH_ne : H ≠ 0 := fun h0 ↦ by
    have h0' : (1 : ℝ) = H 0 ⟨0, by dsimp [kLast, r]; decide⟩ := rfl
    exact one_ne_zero (h0'.trans (congrFun (congrFun h0 0) ⟨0, by dsimp [kLast, r]; decide⟩))
  let VHat := blockDilatedV V; let WHat := blockDilatedW V W
  let Delta := blockSymmCompletion VHat (-blockDilatedF hk A T V W H)
  obtain ⟨hVH_orth, hVW_orth, hWH_norm⟩ := blockDilated_gram hk hV hW
  obtain ⟨hD_symm, hD_VHat, _⟩ := blockSymmCompletion_spec hVH_orth
    (blockDilatedV_transpose_mul_neg_F_isSymm hk
      (Matrix.isSymm_diagonal ![1, 2, 3, 4]) Matrix.isSymm_zero hV hW H)
  have hModel : ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ A + Delta) * VHat =
      VHat * T + WHat * H * (blockInj r kLast)ᵀ := by
    rw [Matrix.add_mul, hD_VHat, blockDilated_recurrence hk A T V W H]
    change VHat * T + WHat * H * _ + _ + (-_) = _; abel
  have hVtW : Vᵀ * W = 0 := by
    ext ⟨i, a⟩ b; fin_cases b; fin_cases i <;> fin_cases a <;>
      simp [V, Vblk, V0, V1, W, blockHorizConcat_apply, Matrix.mul_apply, Fin.sum_univ_four]
  let e03 : Matrix (Fin (r kLast)) (Fin 2 × Fin 4) ℝ :=
    Matrix.of fun _ p ↦ if p = ((0 : Fin 2), (3 : Fin 4)) then 1 else 0
  have hmul1 : e03 * (WHat * H) = 1 := by
    ext a b; fin_cases a; fin_cases b
    rw [Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_single ((0 : Fin 2), (3 : Fin 4))
      (fun p _ hp ↦ by simp [e03, hp]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [e03, WHat, blockDilatedW_def, blockVertConcat_apply, blockNeumannY_def,
      blockNeumannS_def, hVtW, W, H, Matrix.mul_apply]
  have hWH_rank : (WHat * H).rank = 1 := le_antisymm (WHat * H).rank_le_card_width (by
    have hrk := Matrix.rank_mul_le_right e03 (WHat * H); rwa [hmul1, Matrix.rank_one] at hrk)
  exact ⟨A, V, W, H, T, F, rfl, rfl, Matrix.isSymm_diagonal ![1, 2, 3, 4], Matrix.isSymm_zero,
    IsBlockTridiag.zero, hV, hW, hU_ne, hH_ne, by dsimp only [F]; abel, VHat, WHat, Delta,
    hD_symm, hVH_orth, hVW_orth, hWH_norm, hWH_rank, hModel, blockDilatedV_first_block hk V,
    block_boundary_factorization hk H hVW_orth hModel⟩
end BoundaryFactorizationAndWitness
end Papers.arxiv_2609_08066
