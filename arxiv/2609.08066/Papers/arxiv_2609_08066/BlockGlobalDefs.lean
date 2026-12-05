module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_08066.MatrixNorms
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable-Width Block Carriers, Cross-Gram `U`, and Commutator Matrix `M`

Formalizes the variable-width block carriers, horizontal and vertical block concatenations,
block-tridiagonal structure, strictly block upper triangular cross-Gram matrix `U`, and
commutator matrix `M` from `arXiv:2609.08066` under standard Lean axioms.

## Main declarations

- `BlockIdx`, `blockInj`, `blockHorizConcat`, `blockVertConcat`, `blockSubmatrix`,
  `IsBlockTridiag`, along with `@[simp]` evaluation/product APIs, `inv_blockDiagonal'`,
  `isUnit_blockDiagonal'`, `spectralNorm_blockHorizConcat_le_sqrt_sum_sq`,
  `spectralNorm_blockHorizConcat_le`, `spectralNorm_blockVertConcat_le`, and
  `spectralNorm_blockSubmatrix_le`.
- `blockStrictUpperGram`, `transpose_mul_self_eq_one_add_blockStrictUpperGram`,
  `blockStrictUpperGram_pow_eq_zero`, `blockGlobalM`, `blockGlobalM_sub_transpose`,
  `blockSubmatrix_blockGlobalM_eq_zero_of_lt`, `blockSubmatrix_blockGlobalM_interior`,
  `blockSubmatrix_blockGlobalM_terminal`, and `blockSubmatrix_blockGlobalM_eq_of_lt`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`),
  Section `\label{sec:orthonormalized}`:
  - Block setup and injections (`E_j`, `col`, `I_k ⊗ A`): `BlockIdx`, `blockInj`,
    `blockHorizConcat`, `blockVertConcat`, `kronecker_one_mul_blockVertConcat`, `IsBlockTridiag`,
    `blockSubmatrix`.
  - Cross-Gram `U` (`\label{eq:U-def}`) and commutator `M` (`\label{eq:M-def}`–
    `\label{eq:M-terminal-diag}`, `\label{eq:block-commutator}`): `blockStrictUpperGram`,
    `blockGlobalM`, `blockGlobalM_sub_transpose`.
-/

public section

namespace Papers.arxiv_2609_08066

open scoped InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator

/-! ### Variable-width block indices, canonical injections, and concatenations -/

section BlockCarriers

/-- Dependent index type `Σ i : Fin k, Fin (r i)` for `k` blocks with variable widths `r`. -/
abbrev BlockIdx {k : ℕ} (r : Fin k → ℕ) : Type := Σ i : Fin k, Fin (r i)

theorem card_blockIdx {k : ℕ} (r : Fin k → ℕ) :
    Fintype.card (BlockIdx r) = ∑ i : Fin k, r i := by
  simp [BlockIdx, Fintype.card_sigma, Fintype.card_fin]

/-- Canonical block injection `E_i : Matrix (BlockIdx r) (Fin (r i)) ℝ` into block `i`. -/
def blockInj {k : ℕ} (r : Fin k → ℕ) (i : Fin k) : Matrix (BlockIdx r) (Fin (r i)) ℝ :=
  Matrix.of fun p j ↦ if p = ⟨i, j⟩ then 1 else 0

theorem blockInj_def {k : ℕ} (r : Fin k → ℕ) (i : Fin k) :
    blockInj r i = Matrix.of fun p j ↦ if p = ⟨i, j⟩ then 1 else 0 := by rfl

@[simp, grind =]
theorem blockInj_apply {k : ℕ} (r : Fin k → ℕ) (i : Fin k) (p : BlockIdx r) (j : Fin (r i)) :
    blockInj r i p j = if p = ⟨i, j⟩ then 1 else 0 := by rfl

@[simp, grind =]
theorem blockInj_transpose_mul_self {k : ℕ} (r : Fin k → ℕ) (i : Fin k) :
    (blockInj r i)ᵀ * blockInj r i = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ⟨i, a⟩]
  · simp [Fin.ext_iff]
  · intro p _ hp; simp [hp]
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem blockInj_isOrthonormalCols {k : ℕ} (r : Fin k → ℕ) (i : Fin k) :
    (blockInj r i).IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (blockInj_transpose_mul_self r i)

theorem blockInj_transpose_mul_ne {k : ℕ} {r : Fin k → ℕ} {i j : Fin k} (hij : i ≠ j) :
    (blockInj r i)ᵀ * blockInj r j = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single ⟨i, a⟩]
  · simp [hij]
  · intro p _ hp; simp [hp]
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem sum_blockInj_mul_transpose {k : ℕ} (r : Fin k → ℕ) :
    ∑ i : Fin k, blockInj r i * (blockInj r i)ᵀ = 1 := by
  ext p q
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockInj_apply]
  rw [← Fintype.sum_sigma (fun s : BlockIdx r ↦
    (if p = s then (1 : ℝ) else 0) * if q = s then 1 else 0)]
  rw [Finset.sum_eq_single p]
  · simp [eq_comm]
  · intro s _ hs; simp [Ne.symm hs]
  · intro h; exact False.elim (h (Finset.mem_univ _))

@[simp, grind =]
theorem mul_blockInj_apply {m : Type*} {k : ℕ} {r : Fin k → ℕ}
    (M : Matrix m (BlockIdx r) ℝ) (i : Fin k) (a : m) (b : Fin (r i)) :
    (M * blockInj r i) a b = M a ⟨i, b⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i, b⟩]
  · simp
  · intro p _ hp; simp [hp]
  · intro h; exact False.elim (h (Finset.mem_univ _))

@[simp, grind =]
theorem blockInj_transpose_mul_apply {m : Type*} {k : ℕ} {r : Fin k → ℕ}
    (M : Matrix (BlockIdx r) m ℝ) (i : Fin k) (a : Fin (r i)) (b : m) :
    ((blockInj r i)ᵀ * M) a b = M ⟨i, a⟩ b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i, a⟩]
  · simp
  · intro p _ hp; simp [hp]
  · intro h; exact False.elim (h (Finset.mem_univ _))

@[simp, grind =]
theorem blockInj_transpose_mulVec {k : ℕ} {r : Fin k → ℕ} (v : BlockIdx r → ℝ) (i : Fin k)
    (a : Fin (r i)) : ((blockInj r i)ᵀ *ᵥ v) a = v ⟨i, a⟩ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨i, a⟩]
  · simp
  · intro p _ hp; simp [hp]
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem spectralNorm_blockInj_le_one {k : ℕ} (r : Fin k → ℕ) (i : Fin k) :
    Matrix.spectralNorm (blockInj r i) ≤ 1 :=
  (blockInj_isOrthonormalCols r i).spectralNorm_le_one

@[simp, grind =]
theorem blockInj_transpose_mul_blockDiagonal' {k : ℕ} (r : Fin k → ℕ)
    (D : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ) (i : Fin k) :
    (blockInj r i)ᵀ * Matrix.blockDiagonal' D = D i * (blockInj r i)ᵀ := by
  ext a q
  rw [blockInj_transpose_mul_apply, Matrix.mul_apply]
  by_cases hq : q.1 = i
  · rcases q with ⟨j, b⟩; dsimp only at hq; subst hq
    rw [Matrix.blockDiagonal'_apply_eq, Finset.sum_eq_single b]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hq)]
    refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
    simp [show q ≠ ⟨i, x⟩ from fun h ↦ hq (congrArg Sigma.fst h)]

@[simp, grind =]
theorem blockDiagonal'_mul_blockInj {k : ℕ} (r : Fin k → ℕ)
    (D : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ) (i : Fin k) :
    Matrix.blockDiagonal' D * blockInj r i = blockInj r i * D i := by
  ext p b
  rw [mul_blockInj_apply, Matrix.mul_apply]
  by_cases hp : p.1 = i
  · rcases p with ⟨j, a⟩; dsimp only at hp; subst hp
    rw [Matrix.blockDiagonal'_apply_eq, Finset.sum_eq_single a]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hp]
    refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
    simp [show p ≠ ⟨i, x⟩ from fun h ↦ hp (congrArg Sigma.fst h)]

theorem inv_blockDiagonal' {k : ℕ} {r : Fin k → ℕ}
    {D : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ} (hD : ∀ i, IsUnit (D i)) :
    (Matrix.blockDiagonal' D)⁻¹ = Matrix.blockDiagonal' (fun i ↦ (D i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.blockDiagonal'_mul]
  have h1 : (fun i ↦ D i * (D i)⁻¹) = (1 : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ) := by
    funext i; exact Matrix.mul_nonsing_inv (D i) ((Matrix.isUnit_iff_isUnit_det _).mp (hD i))
  rw [h1, Matrix.blockDiagonal'_one]

theorem isUnit_blockDiagonal' {k : ℕ} {r : Fin k → ℕ}
    {D : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ} (hD : ∀ i, IsUnit (D i)) :
    IsUnit (Matrix.blockDiagonal' D) := by
  refine ⟨⟨Matrix.blockDiagonal' D, Matrix.blockDiagonal' (fun i ↦ (D i)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun i ↦ D i * (D i)⁻¹) = (1 : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ) := by
      funext i; exact Matrix.mul_nonsing_inv (D i) ((Matrix.isUnit_iff_isUnit_det _).mp (hD i))
    rw [h1, Matrix.blockDiagonal'_one]
  · rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun i ↦ (D i)⁻¹ * D i) = (1 : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ) := by
      funext i; exact Matrix.nonsing_inv_mul (D i) ((Matrix.isUnit_iff_isUnit_det _).mp (hD i))
    rw [h1, Matrix.blockDiagonal'_one]

/-- Horizontal concatenation `[V_1 ⋯ V_k] : Matrix (Fin n) (BlockIdx r) ℝ`. -/
def blockHorizConcat {n k : ℕ} {r : Fin k → ℕ}
    (V : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ) : Matrix (Fin n) (BlockIdx r) ℝ :=
  Matrix.of fun a p ↦ V p.1 a p.2

theorem blockHorizConcat_def {n k : ℕ} {r : Fin k → ℕ}
    (V : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ) :
    blockHorizConcat V = Matrix.of fun a p ↦ V p.1 a p.2 := by rfl

@[simp, grind =]
theorem blockHorizConcat_apply {n k : ℕ} {r : Fin k → ℕ}
    (V : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ) (a : Fin n) (p : BlockIdx r) :
    blockHorizConcat V a p = V p.1 a p.2 := by rfl

@[simp, grind =]
theorem blockHorizConcat_mul_blockInj {n k : ℕ} {r : Fin k → ℕ}
    (V : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ) (i : Fin k) :
    blockHorizConcat V * blockInj r i = V i := by
  ext a b; simp

theorem blockHorizConcat_mul_blockDiagonal' {n k : ℕ} {r : Fin k → ℕ}
    (V : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ)
    (D : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ) :
    blockHorizConcat V * Matrix.blockDiagonal' D = blockHorizConcat fun i ↦ V i * D i := by
  ext a ⟨i, b⟩
  rw [← mul_blockInj_apply (blockHorizConcat V * Matrix.blockDiagonal' D) i a b,
    Matrix.mul_assoc, blockDiagonal'_mul_blockInj, ← Matrix.mul_assoc,
    blockHorizConcat_mul_blockInj, blockHorizConcat_apply]

theorem mul_blockHorizConcat {m n k : ℕ} {r : Fin k → ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ) :
    A * blockHorizConcat V = blockHorizConcat fun i ↦ A * V i := by
  ext a ⟨i, b⟩
  rw [← mul_blockInj_apply (A * blockHorizConcat V) i a b,
    Matrix.mul_assoc, blockHorizConcat_mul_blockInj, blockHorizConcat_apply]

theorem blockHorizConcat_eq_sum {n k : ℕ} {r : Fin k → ℕ}
    (V : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ) :
    blockHorizConcat V = ∑ i : Fin k, V i * (blockInj r i)ᵀ := by
  calc blockHorizConcat V
      = blockHorizConcat V * ∑ i : Fin k, blockInj r i * (blockInj r i)ᵀ := by
        rw [sum_blockInj_mul_transpose, Matrix.mul_one]
    _ = ∑ i : Fin k, V i * (blockInj r i)ᵀ := by
        rw [Matrix.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Matrix.mul_assoc, blockHorizConcat_mul_blockInj]

theorem blockHorizConcat_blocks_eq {n k : ℕ} {r : Fin k → ℕ}
    (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    blockHorizConcat (fun i ↦ V * blockInj r i) = V := by
  ext a ⟨i, b⟩; simp

private lemma sigmaSlice_norm_sq {k : ℕ} {r : Fin k → ℕ} (x : EuclideanSpace ℝ (BlockIdx r)) :
    ‖x‖ ^ 2 =
      ∑ i : Fin k, ‖(WithLp.toLp 2 fun j : Fin (r i) ↦ x.ofLp ⟨i, j⟩ :
        EuclideanSpace ℝ (Fin (r i)))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]

private lemma blockHorizConcat_toEuclideanLin_eq_sum {n k : ℕ} {r : Fin k → ℕ}
    (V : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ) (x : EuclideanSpace ℝ (BlockIdx r)) :
    (blockHorizConcat V).toEuclideanLin x =
      ∑ i : Fin k, (V i).toEuclideanLin (WithLp.toLp 2 fun j : Fin (r i) ↦ x.ofLp ⟨i, j⟩) := by
  ext a
  change ((blockHorizConcat V) *ᵥ x.ofLp) a =
    (∑ i : Fin k, (V i).toEuclideanLin (WithLp.toLp 2 fun j : Fin (r i) ↦ x.ofLp ⟨i, j⟩)).ofLp a
  rw [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mulVec, dotProduct]

theorem spectralNorm_blockHorizConcat_le_sqrt_sum_sq {n k : ℕ} {r : Fin k → ℕ}
    (V : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ) :
    Matrix.spectralNorm (blockHorizConcat V) ≤
      Real.sqrt (∑ i : Fin k, Matrix.spectralNorm (V i) ^ 2) := by
  rw [Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)]
  intro x
  let xSlice : ∀ i : Fin k, EuclideanSpace ℝ (Fin (r i)) :=
    fun i ↦ WithLp.toLp 2 fun j : Fin (r i) ↦ x.ofLp ⟨i, j⟩
  have htri : ‖(blockHorizConcat V).toEuclideanLin x‖ ≤
      ∑ i : Fin k, Matrix.spectralNorm (V i) * ‖xSlice i‖ := by
    rw [blockHorizConcat_toEuclideanLin_eq_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (V i).norm_toEuclideanLin_le_spectralNorm (xSlice i))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun i ↦ Matrix.spectralNorm (V i)) (fun i ↦ ‖xSlice i‖)
  rw [← sigmaSlice_norm_sq x] at hcs
  have hsq : ‖(blockHorizConcat V).toEuclideanLin x‖ ^ 2 ≤
      (Real.sqrt (∑ i : Fin k, Matrix.spectralNorm (V i) ^ 2) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

theorem spectralNorm_blockHorizConcat_le {n k : ℕ} {r : Fin k → ℕ}
    {V : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ}
    (hV : ∀ i : Fin k, (V i).IsOrthonormalCols) :
    Matrix.spectralNorm (blockHorizConcat V) ≤ Real.sqrt k := by
  refine (spectralNorm_blockHorizConcat_le_sqrt_sum_sq V).trans (Real.sqrt_le_sqrt ?_)
  have hsum : ∑ i : Fin k, Matrix.spectralNorm (V i) ^ 2 ≤ ∑ _i : Fin k, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ by
      have h1 : Matrix.spectralNorm (V i) ≤ 1 := (hV i).spectralNorm_le_one
      nlinarith [Matrix.spectralNorm_nonneg (V i)]
  simpa using hsum

/-- Vertical concatenation `col(X_0, ..., X_{k-1}) : Matrix (Fin k × Fin n) ι ℝ`. -/
def blockVertConcat {k n : ℕ} {ι : Type*} (X : Fin k → Matrix (Fin n) ι ℝ) :
    Matrix (Fin k × Fin n) ι ℝ :=
  Matrix.of fun p j ↦ X p.1 p.2 j

theorem blockVertConcat_def {k n : ℕ} {ι : Type*} (X : Fin k → Matrix (Fin n) ι ℝ) :
    blockVertConcat X = Matrix.of fun p j ↦ X p.1 p.2 j := by rfl

@[simp, grind =]
theorem blockVertConcat_apply {k n : ℕ} {ι : Type*} (X : Fin k → Matrix (Fin n) ι ℝ)
    (p : Fin k × Fin n) (j : ι) : blockVertConcat X p j = X p.1 p.2 j := by rfl

@[simp, grind =]
theorem blockVertConcat_mul {k n : ℕ} {ι κ : Type*} [Fintype ι]
    (X : Fin k → Matrix (Fin n) ι ℝ) (B : Matrix ι κ ℝ) :
    blockVertConcat X * B = blockVertConcat fun i ↦ X i * B := by
  ext ⟨i, a⟩ b; simp [Matrix.mul_apply]

@[simp, grind =]
theorem kronecker_one_mul_blockVertConcat {k n : ℕ} {ι : Type*} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin k → Matrix (Fin n) ι ℝ) :
    ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A) * blockVertConcat X =
      blockVertConcat fun i ↦ A * X i := by
  ext ⟨i, a⟩ b
  rw [Matrix.mul_apply, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_eq_single i]
  · simp [Matrix.kroneckerMap, Matrix.one_apply, Matrix.mul_apply]
  · intro l _ hli
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp [Matrix.kroneckerMap, Matrix.one_apply, Ne.symm hli]
  · intro h; exact False.elim (h (Finset.mem_univ _))

@[simp, grind =]
theorem blockVertConcat_transpose_mul_blockVertConcat {k n : ℕ} {ι₁ ι₂ : Type*}
    (X : Fin k → Matrix (Fin n) ι₁ ℝ) (Y : Fin k → Matrix (Fin n) ι₂ ℝ) :
    (blockVertConcat X)ᵀ * blockVertConcat Y = ∑ i : Fin k, (X i)ᵀ * Y i := by
  ext a b
  rw [Matrix.sum_apply, Matrix.mul_apply, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mul_apply]

theorem spectralNorm_blockVertConcat_le {k n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Fin k → Matrix (Fin n) ι ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ i : Fin k, Matrix.spectralNorm (X i) ≤ B) :
    Matrix.spectralNorm (blockVertConcat X) ≤ Real.sqrt k * B := by
  rw [Matrix.spectralNorm_le_iff (mul_nonneg (Real.sqrt_nonneg _) hB)]
  intro x
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hnorm_sq : ‖(blockVertConcat X).toEuclideanLin x‖ ^ 2 =
      ∑ i : Fin k, ‖(X i).toEuclideanLin x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change ‖((blockVertConcat X) *ᵥ x.ofLp) (i, a)‖ ^ 2 = ‖((X i) *ᵥ x.ofLp) a‖ ^ 2
    simp [Matrix.mulVec, dotProduct]
  rw [hnorm_sq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  calc ∑ i : Fin k, ‖(X i).toEuclideanLin x‖ ^ 2
      ≤ ∑ _i : Fin k, (B * ‖x‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _)
          (((X i).norm_toEuclideanLin_le_spectralNorm x).trans
            (mul_le_mul_of_nonneg_right (hX i) (norm_nonneg _))) 2
    _ = (k : ℝ) * (B * ‖x‖) ^ 2 := by simp
    _ = (k : ℝ) * B ^ 2 * ‖x‖ ^ 2 := by ring

end BlockCarriers

/-! ### Block submatrices, `blockDiagonal'` norms, and block-tridiagonal matrices -/

section BlockSubmatrixAndTridiag

/-- Block `(i, j)` of `T : Matrix (BlockIdx r) (BlockIdx r) ℝ` extracted via canonical injections:
`blockSubmatrix T i j = (blockInj r i)ᵀ * T * blockInj r j`. -/
def blockSubmatrix {k : ℕ} {r : Fin k → ℕ} (T : Matrix (BlockIdx r) (BlockIdx r) ℝ)
    (i j : Fin k) : Matrix (Fin (r i)) (Fin (r j)) ℝ :=
  (blockInj r i)ᵀ * T * blockInj r j

theorem blockSubmatrix_def {k : ℕ} {r : Fin k → ℕ} (T : Matrix (BlockIdx r) (BlockIdx r) ℝ)
    (i j : Fin k) : blockSubmatrix T i j = (blockInj r i)ᵀ * T * blockInj r j := by rfl

@[simp, grind =]
theorem blockSubmatrix_apply {k : ℕ} {r : Fin k → ℕ} (T : Matrix (BlockIdx r) (BlockIdx r) ℝ)
    (i j : Fin k) (a : Fin (r i)) (b : Fin (r j)) :
    blockSubmatrix T i j a b = T ⟨i, a⟩ ⟨j, b⟩ := by
  simp [blockSubmatrix_def]

@[simp, grind =]
theorem blockSubmatrix_zero {k : ℕ} {r : Fin k → ℕ} (i j : Fin k) :
    blockSubmatrix (0 : Matrix (BlockIdx r) (BlockIdx r) ℝ) i j = 0 := by ext a b; simp

@[simp, grind =]
theorem blockSubmatrix_add {k : ℕ} {r : Fin k → ℕ} (A B : Matrix (BlockIdx r) (BlockIdx r) ℝ)
    (i j : Fin k) : blockSubmatrix (A + B) i j = blockSubmatrix A i j + blockSubmatrix B i j := by
  ext a b; simp

@[simp, grind =]
theorem blockSubmatrix_sub {k : ℕ} {r : Fin k → ℕ} (A B : Matrix (BlockIdx r) (BlockIdx r) ℝ)
    (i j : Fin k) : blockSubmatrix (A - B) i j = blockSubmatrix A i j - blockSubmatrix B i j := by
  ext a b; simp

@[simp, grind =]
theorem blockSubmatrix_neg {k : ℕ} {r : Fin k → ℕ} (A : Matrix (BlockIdx r) (BlockIdx r) ℝ)
    (i j : Fin k) : blockSubmatrix (-A) i j = -blockSubmatrix A i j := by ext a b; simp

@[simp, grind =]
theorem blockSubmatrix_smul {k : ℕ} {r : Fin k → ℕ} (c : ℝ)
    (A : Matrix (BlockIdx r) (BlockIdx r) ℝ) (i j : Fin k) :
    blockSubmatrix (c • A) i j = c • blockSubmatrix A i j := by ext a b; simp

@[simp, grind =]
theorem blockSubmatrix_transpose {k : ℕ} {r : Fin k → ℕ} (A : Matrix (BlockIdx r) (BlockIdx r) ℝ)
    (i j : Fin k) : blockSubmatrix Aᵀ i j = (blockSubmatrix A j i)ᵀ := by ext a b; simp

theorem spectralNorm_blockSubmatrix_le {k : ℕ} {r : Fin k → ℕ}
    (T : Matrix (BlockIdx r) (BlockIdx r) ℝ) (i j : Fin k) :
    Matrix.spectralNorm (blockSubmatrix T i j) ≤ Matrix.spectralNorm T := by
  rw [blockSubmatrix_def]
  exact Matrix.spectralNorm_transpose_mul_mul_le (blockInj_isOrthonormalCols r i)
    (blockInj_isOrthonormalCols r j) T

theorem blockSubmatrix_mul_eq_sum {k : ℕ} {r : Fin k → ℕ}
    (A B : Matrix (BlockIdx r) (BlockIdx r) ℝ) (i j : Fin k) :
    blockSubmatrix (A * B) i j = ∑ l : Fin k, blockSubmatrix A i l * blockSubmatrix B l j := by
  ext a b
  simp only [blockSubmatrix_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]

/-- Predicate asserting that `T : Matrix (BlockIdx r) (BlockIdx r) ℝ` is block tridiagonal:
block `(p.1, q.1)` vanishes whenever `|(p.1 : ℤ) - (q.1 : ℤ)| > 1`. -/
def IsBlockTridiag {k : ℕ} {r : Fin k → ℕ} (T : Matrix (BlockIdx r) (BlockIdx r) ℝ) : Prop :=
  ∀ p q : BlockIdx r, (p.1 : ℕ) + 1 < (q.1 : ℕ) ∨ (q.1 : ℕ) + 1 < (p.1 : ℕ) → T p q = 0

theorem isBlockTridiag_def {k : ℕ} {r : Fin k → ℕ} (T : Matrix (BlockIdx r) (BlockIdx r) ℝ) :
    IsBlockTridiag T ↔
      ∀ p q : BlockIdx r, (p.1 : ℕ) + 1 < (q.1 : ℕ) ∨ (q.1 : ℕ) + 1 < (p.1 : ℕ) → T p q = 0 :=
  Iff.rfl

theorem isBlockTridiag_iff {k : ℕ} {r : Fin k → ℕ} (T : Matrix (BlockIdx r) (BlockIdx r) ℝ) :
    IsBlockTridiag T ↔
      ∀ i j : Fin k, (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) →
        blockSubmatrix T i j = 0 := by
  refine ⟨fun h i j hij ↦ by
      ext a b
      rw [blockSubmatrix_apply, Matrix.zero_apply]
      exact h ⟨i, a⟩ ⟨j, b⟩ hij,
    fun h ⟨i, a⟩ ⟨j, b⟩ hij ↦ ?_⟩
  have := congrFun (congrFun (h i j hij) a) b
  simpa only [blockSubmatrix_apply, Matrix.zero_apply] using this

theorem IsBlockTridiag.zero {k : ℕ} {r : Fin k → ℕ} :
    IsBlockTridiag (0 : Matrix (BlockIdx r) (BlockIdx r) ℝ) := fun _ _ _ ↦ rfl

theorem IsBlockTridiag.transpose {k : ℕ} {r : Fin k → ℕ}
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : IsBlockTridiag T) : IsBlockTridiag Tᵀ :=
  fun p q hpq ↦ hT q p hpq.symm

theorem IsBlockTridiag.blockSubmatrix_eq_zero {k : ℕ} {r : Fin k → ℕ}
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : IsBlockTridiag T) {i j : Fin k}
    (hij : (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ)) : blockSubmatrix T i j = 0 :=
  (isBlockTridiag_iff T).mp hT i j hij

end BlockSubmatrixAndTridiag

/-! ### Cross-Gram `U`, commutator matrix `M`, and `‖M‖_2 ≤ μ` -/

section CrossGramAndGlobalM

/-- Strictly block upper triangular part `U` of `Vᵀ * V` with blocks `U_{ij} = V_iᵀ V_j` for
`i < j` and zero elsewhere (`\label{eq:U-def}`). -/
def blockStrictUpperGram {n k : ℕ} {r : Fin k → ℕ} (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    Matrix (BlockIdx r) (BlockIdx r) ℝ :=
  Matrix.of fun p q ↦ if p.1 < q.1 then (Vᵀ * V) p q else 0

theorem blockStrictUpperGram_def {n k : ℕ} {r : Fin k → ℕ}
    (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    blockStrictUpperGram V = Matrix.of fun p q ↦ if p.1 < q.1 then (Vᵀ * V) p q else 0 := by rfl

@[simp, grind =]
theorem blockStrictUpperGram_apply {n k : ℕ} {r : Fin k → ℕ}
    (V : Matrix (Fin n) (BlockIdx r) ℝ) (p q : BlockIdx r) :
    blockStrictUpperGram V p q = if p.1 < q.1 then (Vᵀ * V) p q else 0 := by rfl

@[simp, grind =]
theorem blockSubmatrix_blockStrictUpperGram {n k : ℕ} {r : Fin k → ℕ}
    (V : Matrix (Fin n) (BlockIdx r) ℝ) (i j : Fin k) :
    blockSubmatrix (blockStrictUpperGram V) i j =
      if i < j then (V * blockInj r i)ᵀ * (V * blockInj r j) else 0 := by
  ext a b
  split_ifs with hij
  · rw [blockSubmatrix_apply, blockStrictUpperGram_apply, ite_eq_left_iff.mpr fun h ↦ absurd hij h,
      Matrix.transpose_mul, Matrix.mul_assoc, blockInj_transpose_mul_apply, ← Matrix.mul_assoc,
      mul_blockInj_apply]
  · simp [hij]

theorem blockStrictUpperGram_eq_zero_of_le {n k : ℕ} {r : Fin k → ℕ}
    (V : Matrix (Fin n) (BlockIdx r) ℝ) {p q : BlockIdx r} (hpq : q.1 ≤ p.1) :
    blockStrictUpperGram V p q = 0 := by
  simp [not_lt.mpr hpq]

theorem blockStrictUpperGram_mul_blockInj_zero {n k : ℕ} {r : Fin k → ℕ} (hk : 0 < k)
    (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    blockStrictUpperGram V * blockInj r ⟨0, hk⟩ = 0 := by
  ext p b
  rw [mul_blockInj_apply, Matrix.zero_apply, blockStrictUpperGram_apply]
  exact ite_eq_right_iff.mpr fun h ↦ by exfalso; rw [Fin.lt_def] at h; dsimp at h; omega

theorem blockInj_last_transpose_mul_blockStrictUpperGram {n k : ℕ} {r : Fin k → ℕ} (hk : 0 < k)
    (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ * blockStrictUpperGram V = 0 := by
  ext a q
  rw [blockInj_transpose_mul_apply, Matrix.zero_apply, blockStrictUpperGram_apply]
  exact ite_eq_right_iff.mpr fun h ↦ by
    exfalso; have hq := q.1.2; rw [Fin.lt_def] at h; dsimp at h; omega

theorem transpose_mul_self_eq_one_add_blockStrictUpperGram {n k : ℕ} {r : Fin k → ℕ}
    (V : Matrix (Fin n) (BlockIdx r) ℝ)
    (hV : ∀ i : Fin k, (V * blockInj r i).IsOrthonormalCols) :
    Vᵀ * V = 1 + blockStrictUpperGram V + (blockStrictUpperGram V)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, Matrix.transpose_apply, blockStrictUpperGram_apply, Matrix.one_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnot : ¬ j < i := hij.asymm
    have hne : (⟨i, a⟩ : BlockIdx r) ≠ ⟨j, b⟩ := fun h ↦ hij.ne (congrArg Sigma.fst h)
    simp [hij, hnot, hne]
  · have hdiag : (Vᵀ * V) ⟨i, a⟩ ⟨i, b⟩ = (if a = b then (1 : ℝ) else 0) := by
      have hid := Matrix.isOrthonormalCols_iff.mp (hV i)
      have he := congrFun (congrFun hid a) b
      rw [Matrix.transpose_mul, Matrix.mul_assoc, blockInj_transpose_mul_apply, ← Matrix.mul_assoc,
        mul_blockInj_apply, Matrix.one_apply] at he
      exact he
    have hne_iff : ((⟨i, a⟩ : BlockIdx r) = ⟨i, b⟩) ↔ a = b := by simp
    simp [hdiag, hne_iff]
  · have hnot : ¬ i < j := hji.asymm
    have hne : (⟨i, a⟩ : BlockIdx r) ≠ ⟨j, b⟩ := fun h ↦ hji.ne' (congrArg Sigma.fst h)
    have hsym : (Vᵀ * V) ⟨j, b⟩ ⟨i, a⟩ = (Vᵀ * V) ⟨i, a⟩ ⟨j, b⟩ := by
      simp [Matrix.mul_apply, mul_comm]
    simp [hji, hnot, hne, hsym]

private lemma blockStrictUpperGram_pow_succ_eq_zero {n k : ℕ} {r : Fin k → ℕ}
    (V : Matrix (Fin n) (BlockIdx r) ℝ) :
    ∀ d : ℕ, ∀ p q : BlockIdx r, (q.1 : ℕ) < (p.1 : ℕ) + (d + 1) →
      (blockStrictUpperGram V ^ (d + 1)) p q = 0
  | 0, p, q, hpq => by
    rw [pow_one, blockStrictUpperGram_apply]
    exact ite_eq_right_iff.mpr fun h ↦ by exfalso; rw [Fin.lt_def] at h; omega
  | d + 1, p, q, hpq => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hsq : s.1 < q.1
    · rw [blockStrictUpperGram_pow_succ_eq_zero V d p s (by rw [Fin.lt_def] at hsq; omega),
        zero_mul]
    · simp [blockStrictUpperGram_apply, hsq]

theorem blockStrictUpperGram_pow_eq_zero {n k : ℕ} {r : Fin k → ℕ}
    (V : Matrix (Fin n) (BlockIdx r) ℝ) : blockStrictUpperGram V ^ k = 0 := by
  cases k with
  | zero => ext p; exact p.1.elim0
  | succ k' =>
    ext p q
    exact blockStrictUpperGram_pow_succ_eq_zero V k' p q (by omega)

/-- Commutator matrix `M = T U - U T - (Vᵀ W) H E_kᵀ` (`\label{eq:M-def}`). -/
def blockGlobalM {n k s : ℕ} {r : Fin k → ℕ} (hk : 0 < k)
    (T : Matrix (BlockIdx r) (BlockIdx r) ℝ) (V : Matrix (Fin n) (BlockIdx r) ℝ)
    (W : Matrix (Fin n) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ) :
    Matrix (BlockIdx r) (BlockIdx r) ℝ :=
  let U := blockStrictUpperGram V
  T * U - U * T - (Vᵀ * W) * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ

theorem blockGlobalM_def {n k s : ℕ} {r : Fin k → ℕ} (hk : 0 < k)
    (T : Matrix (BlockIdx r) (BlockIdx r) ℝ) (V : Matrix (Fin n) (BlockIdx r) ℝ)
    (W : Matrix (Fin n) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ) :
    blockGlobalM hk T V W H =
      T * blockStrictUpperGram V - blockStrictUpperGram V * T -
        (Vᵀ * W) * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ := by rfl

theorem blockGlobalM_sub_transpose {n k s : ℕ} {r : Fin k → ℕ} (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : T.IsSymm)
    {V : Matrix (Fin n) (BlockIdx r) ℝ} (hV : ∀ i : Fin k, (V * blockInj r i).IsOrthonormalCols)
    {W : Matrix (Fin n) (Fin s) ℝ}
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    {F : Matrix (Fin n) (BlockIdx r) ℝ}
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F) :
    blockGlobalM hk T V W H - (blockGlobalM hk T V W H)ᵀ = Vᵀ * F - Fᵀ * V := by
  set U := blockStrictUpperGram V
  set Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  have hVtAV : Vᵀ * A * V = T + U * T + Uᵀ * T + (Vᵀ * W) * H * Ekᵀ + Vᵀ * F := by
    calc Vᵀ * A * V
        = Vᵀ * (A * V) := Matrix.mul_assoc _ _ _
      _ = Vᵀ * (V * T + W * H * Ekᵀ + F) := by rw [hRec]
      _ = (Vᵀ * V) * T + (Vᵀ * W) * H * Ekᵀ + Vᵀ * F := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = T + U * T + Uᵀ * T + (Vᵀ * W) * H * Ekᵀ + Vᵀ * F := by
          rw [transpose_mul_self_eq_one_add_blockStrictUpperGram V hV]
          simp only [Matrix.add_mul, Matrix.one_mul, U]
  have hSym : (Vᵀ * A * V)ᵀ = Vᵀ * A * V := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
      Matrix.mul_assoc]
  have hVtAV_T : (Vᵀ * A * V)ᵀ =
      T + T * Uᵀ + T * U + Ek * Hᵀ * (Wᵀ * V) + Fᵀ * V := by
    rw [hVtAV]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      hT.eq, Matrix.mul_assoc]
  have hM_T : (blockGlobalM hk T V W H)ᵀ =
      Uᵀ * T - T * Uᵀ - Ek * Hᵀ * (Wᵀ * V) := by
    rw [blockGlobalM_def]
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      hT.eq, Matrix.mul_assoc, U, Ek]
  have hdiff : (Vᵀ * A * V)ᵀ - Vᵀ * A * V = 0 := by rw [hSym, sub_self]
  rw [hVtAV_T, hVtAV] at hdiff
  rw [← sub_eq_zero]
  ext p q
  have h := congrFun (congrFun hdiff p) q
  rw [hM_T, blockGlobalM_def]
  change (T * U - U * T - Vᵀ * W * H * Ekᵀ - (Uᵀ * T - T * Uᵀ - Ek * Hᵀ * (Wᵀ * V)) -
    (Vᵀ * F - Fᵀ * V)) p q = 0
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] at h ⊢
  linarith

private lemma blockSubmatrix_T_mul_U {n k : ℕ} {r : Fin k → ℕ}
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : IsBlockTridiag T)
    (V : Matrix (Fin n) (BlockIdx r) ℝ) (i j : Fin k) :
    blockSubmatrix (T * blockStrictUpperGram V) i j =
      ∑ l : Fin k, if (l : ℕ) < (j : ℕ) ∧ (i : ℕ) ≤ (l : ℕ) + 1 ∧ (l : ℕ) ≤ (i : ℕ) + 1 then
        blockSubmatrix T i l * ((V * blockInj r l)ᵀ * (V * blockInj r j)) else 0 := by
  rw [blockSubmatrix_mul_eq_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hlj : l < j
  · by_cases htr : (i : ℕ) + 1 < (l : ℕ) ∨ (l : ℕ) + 1 < (i : ℕ)
    · have hc : ¬ ((l : ℕ) < (j : ℕ) ∧ (i : ℕ) ≤ (l : ℕ) + 1 ∧ (l : ℕ) ≤ (i : ℕ) + 1) := by
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, hT.blockSubmatrix_eq_zero htr, Matrix.zero_mul]
    · have hc : (l : ℕ) < (j : ℕ) ∧ (i : ℕ) ≤ (l : ℕ) + 1 ∧ (l : ℕ) ≤ (i : ℕ) + 1 := by
        rw [Fin.lt_def] at hlj; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, blockSubmatrix_blockStrictUpperGram,
        ite_eq_left_iff.mpr fun h ↦ absurd hlj h]
  · have hc : ¬ ((l : ℕ) < (j : ℕ) ∧ (i : ℕ) ≤ (l : ℕ) + 1 ∧ (l : ℕ) ≤ (i : ℕ) + 1) := by
      rw [Fin.lt_def] at hlj; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, blockSubmatrix_blockStrictUpperGram,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlj, Matrix.mul_zero]

private lemma blockSubmatrix_U_mul_T {n k : ℕ} {r : Fin k → ℕ}
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : IsBlockTridiag T)
    (V : Matrix (Fin n) (BlockIdx r) ℝ) (i j : Fin k) :
    blockSubmatrix (blockStrictUpperGram V * T) i j =
      ∑ l : Fin k, if (i : ℕ) < (l : ℕ) ∧ (l : ℕ) ≤ (j : ℕ) + 1 ∧ (j : ℕ) ≤ (l : ℕ) + 1 then
        ((V * blockInj r i)ᵀ * (V * blockInj r l)) * blockSubmatrix T l j else 0 := by
  rw [blockSubmatrix_mul_eq_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hil : i < l
  · by_cases htr : (l : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (l : ℕ)
    · have hc : ¬ ((i : ℕ) < (l : ℕ) ∧ (l : ℕ) ≤ (j : ℕ) + 1 ∧ (j : ℕ) ≤ (l : ℕ) + 1) := by
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, hT.blockSubmatrix_eq_zero htr, Matrix.mul_zero]
    · have hc : (i : ℕ) < (l : ℕ) ∧ (l : ℕ) ≤ (j : ℕ) + 1 ∧ (j : ℕ) ≤ (l : ℕ) + 1 := by
        rw [Fin.lt_def] at hil; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, blockSubmatrix_blockStrictUpperGram,
        ite_eq_left_iff.mpr fun h ↦ absurd hil h]
  · have hc : ¬ ((i : ℕ) < (l : ℕ) ∧ (l : ℕ) ≤ (j : ℕ) + 1 ∧ (j : ℕ) ≤ (l : ℕ) + 1) := by
      rw [Fin.lt_def] at hil; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, blockSubmatrix_blockStrictUpperGram,
      ite_eq_right_iff.mpr fun h ↦ absurd h hil, Matrix.zero_mul]

private lemma blockSubmatrix_boundary_term {n k s : ℕ} {r : Fin k → ℕ} (hk : 0 < k)
    (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ) (i j : Fin k) :
    blockSubmatrix
      ((Vᵀ * W) * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) i j =
      if h : j = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ then
        h ▸ ((V * blockInj r i)ᵀ * W * H) else 0 := by
  by_cases hj : j = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  · subst hj; rw [dite_eq_left_iff.mpr fun h ↦ absurd rfl h, blockSubmatrix_def]
    simp only [Matrix.mul_assoc]
    rw [blockInj_transpose_mul_self, Matrix.mul_one]
    simp only [Matrix.transpose_mul, ← Matrix.mul_assoc]
  · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hj, blockSubmatrix_def]
    rw [Matrix.mul_assoc (blockInj r i)ᵀ, Matrix.mul_assoc ((Vᵀ * W) * H),
      blockInj_transpose_mul_ne (Ne.symm hj), Matrix.mul_zero, Matrix.mul_zero]

theorem blockSubmatrix_blockGlobalM_eq_zero_of_lt {n k s : ℕ} {r : Fin k → ℕ} (hk : 0 < k)
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : IsBlockTridiag T)
    (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ)
    {i j : Fin k} (hji : j < i) :
    blockSubmatrix (blockGlobalM hk T V W H) i j = 0 := by
  rw [blockGlobalM_def, blockSubmatrix_sub, blockSubmatrix_sub,
    blockSubmatrix_T_mul_U hT, blockSubmatrix_U_mul_T hT, blockSubmatrix_boundary_term hk]
  have h1 : ∀ l : Fin k, ¬ ((l : ℕ) < (j : ℕ) ∧ (i : ℕ) ≤ (l : ℕ) + 1 ∧ (l : ℕ) ≤ (i : ℕ) + 1) :=
    fun l ↦ by rw [Fin.lt_def] at hji; omega
  have h2 : ∀ l : Fin k, ¬ ((i : ℕ) < (l : ℕ) ∧ (l : ℕ) ≤ (j : ℕ) + 1 ∧ (j : ℕ) ≤ (l : ℕ) + 1) :=
    fun l ↦ by rw [Fin.lt_def] at hji; omega
  have hjne : j ≠ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
    intro h; subst h; rw [Fin.lt_def] at hji; dsimp at hji; omega
  rw [dite_eq_right_iff.mpr fun h ↦ absurd h hjne, sub_zero]
  rw [Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (h1 l),
    Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (h2 l), sub_zero]

theorem blockSubmatrix_blockGlobalM_interior {n k s : ℕ} {r : Fin k → ℕ} (hk : 0 < k)
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : IsBlockTridiag T)
    (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ)
    {i : Fin k} (hi : (i : ℕ) + 1 < k) :
    blockSubmatrix (blockGlobalM hk T V W H) i i =
      (if h0 : 0 < (i : ℕ) then
        blockSubmatrix T i ⟨(i : ℕ) - 1, by omega⟩ *
          ((V * blockInj r ⟨(i : ℕ) - 1, by omega⟩)ᵀ * (V * blockInj r i))
      else 0) -
        ((V * blockInj r i)ᵀ * (V * blockInj r ⟨(i : ℕ) + 1, hi⟩)) *
          blockSubmatrix T ⟨(i : ℕ) + 1, hi⟩ i := by
  rw [blockGlobalM_def, blockSubmatrix_sub, blockSubmatrix_sub,
    blockSubmatrix_T_mul_U hT, blockSubmatrix_U_mul_T hT, blockSubmatrix_boundary_term hk]
  have hine : i ≠ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [dite_eq_right_iff.mpr fun h ↦ absurd h hine, sub_zero]
  congr 1
  · split_ifs with h0
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h
      · intro l _ hl
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hl
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun l _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ by omega
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h
    · intro l _ hl
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hl
    · intro h; exact False.elim (h (Finset.mem_univ _))

theorem blockSubmatrix_blockGlobalM_terminal {n k s : ℕ} {r : Fin k → ℕ} (hk : 0 < k)
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : IsBlockTridiag T)
    (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ) :
    let kLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    blockSubmatrix (blockGlobalM hk T V W H) kLast kLast =
      (if h1 : 1 < k then
        blockSubmatrix T kLast ⟨k - 2, by omega⟩ *
          ((V * blockInj r ⟨k - 2, by omega⟩)ᵀ * (V * blockInj r kLast))
      else 0) - (V * blockInj r kLast)ᵀ * W * H := by
  intro kLast
  rw [blockGlobalM_def, blockSubmatrix_sub, blockSubmatrix_sub,
    blockSubmatrix_T_mul_U hT, blockSubmatrix_U_mul_T hT, blockSubmatrix_boundary_term hk,
    dite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hU : ∀ l : Fin k, ¬ ((kLast : ℕ) < (l : ℕ) ∧ (l : ℕ) ≤ (kLast : ℕ) + 1 ∧
      (kLast : ℕ) ≤ (l : ℕ) + 1) := fun l ↦ by
    have hl := l.2; change ¬ (k - 1 < (l : ℕ) ∧ _); omega
  rw [Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hU l), sub_zero]
  congr 1
  split_ifs with h1
  · rw [Finset.sum_eq_single ⟨k - 2, by omega⟩]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (show k - 2 < k - 1 ∧
        k - 1 ≤ (k - 2) + 1 ∧ k - 2 ≤ (k - 1) + 1 by omega) h
    · intro l _ hl
      exact ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.ext (by change (l : ℕ) = k - 2; dsimp [kLast] at h; omega)) hl
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun l _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ by dsimp [kLast] at h; omega

theorem blockSubmatrix_blockGlobalM_eq_of_lt {n k s : ℕ} {r : Fin k → ℕ} (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : T.IsSymm) (hTri : IsBlockTridiag T)
    {V : Matrix (Fin n) (BlockIdx r) ℝ} (hV : ∀ l : Fin k, (V * blockInj r l).IsOrthonormalCols)
    {W : Matrix (Fin n) (Fin s) ℝ}
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    {F : Matrix (Fin n) (BlockIdx r) ℝ}
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F)
    {i j : Fin k} (hij : i < j) :
    blockSubmatrix (blockGlobalM hk T V W H) i j =
      (V * blockInj r i)ᵀ * (F * blockInj r j) - (F * blockInj r i)ᵀ * (V * blockInj r j) := by
  have hcomm := congrArg (fun X ↦ blockSubmatrix X i j)
    (blockGlobalM_sub_transpose hk hA hT hV hRec)
  have hMji : blockSubmatrix (blockGlobalM hk T V W H)ᵀ i j = 0 := by
    rw [blockSubmatrix_transpose, blockSubmatrix_blockGlobalM_eq_zero_of_lt hk hTri V W H hij,
      Matrix.transpose_zero]
  rw [blockSubmatrix_sub, hMji, sub_zero, blockSubmatrix_sub] at hcomm
  rw [hcomm, blockSubmatrix_def, blockSubmatrix_def]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

end CrossGramAndGlobalM

end Papers.arxiv_2609_08066
