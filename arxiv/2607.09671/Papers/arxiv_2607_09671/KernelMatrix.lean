module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Horvat, Alen Orbanić, Iztok Kavkler,
   "Completing the rank identity for Hadamard powers of Euclidean distance matrices",
   arXiv:2607.09671v1, https://arxiv.org/abs/2607.09671v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2607_09671.TrinomialExpansion

/-!
# Block Structure and Determinant Formula for the Universal Kernel Matrix `M`

Constructs the Gram summand blocks `pbMatrix d k b`, the scalar coefficients `blockCoeff n k b`,
the degree blocks `blockKernelMatrix d n k` (`M^{(k)}`), and the universal `R_d^n × R_d^n` kernel
matrix `kernelMatrix d n` (`M`). Proves symmetry, the degree-compatibility condition
`\label{eq:M-homogeneity}`, the `3 × 3` block decomposition `\label{eq:M-block}`, and the
determinant identity `\label{eq:det-M}`.

## Main declarations

* **Degree blocks and universal matrix `M`**:
  `Papers.«arxiv-2607.09671».pbMatrix`, `Papers.«arxiv-2607.09671».blockCoeff`,
  `Papers.«arxiv-2607.09671».blockKernelMatrix`, `Papers.«arxiv-2607.09671».kernelMatrix`,
  `Papers.«arxiv-2607.09671».kernelMatrix_transpose`,
  `Papers.«arxiv-2607.09671».kernelMatrix_isSymm`,
  `Papers.«arxiv-2607.09671».kernelMatrix_ne_zero_imp_deg_add`,
  `Papers.«arxiv-2607.09671».kernelMatrix_eq_fromBlocks`,
  `Papers.«arxiv-2607.09671».kernelMatrix_submatrix_swapBlockACEquiv`.
* **Block determinant formula**:
  `Papers.«arxiv-2607.09671».swapBlockACEquiv`,
  `Papers.«arxiv-2607.09671».sign_swapBlockACEquiv`,
  `Papers.«arxiv-2607.09671».det_blockDiagonal_blockKernelMatrix`,
  `Papers.«arxiv-2607.09671».det_kernelMatrix_eq_card`,
  `Papers.«arxiv-2607.09671».det_kernelMatrix`,
  `Papers.«arxiv-2607.09671».det_kernelMatrix_ne_zero_iff`.

## Source correspondence

* `paper.tex`:
  - Section 3.3 (`\label{sec:block-structure}`, `\label{eq:M-homogeneity}`,
    `\label{eq:M-block}`, `\label{eq:det-M}`):
    `Papers.«arxiv-2607.09671».kernelMatrix_ne_zero_imp_deg_add`,
    `Papers.«arxiv-2607.09671».kernelMatrix_eq_fromBlocks`,
    `Papers.«arxiv-2607.09671».swapBlockACEquiv`,
    `Papers.«arxiv-2607.09671».sign_swapBlockACEquiv`,
    `Papers.«arxiv-2607.09671».det_kernelMatrix`,
    `Papers.«arxiv-2607.09671».det_kernelMatrix_ne_zero_iff`.
  - Section 3.4 (`\label{eq:K-k-restriction}`, `\label{eq:Pb}`):
    `Papers.«arxiv-2607.09671».blockCoeff`, `Papers.«arxiv-2607.09671».pbMatrix`,
    `Papers.«arxiv-2607.09671».blockKernelMatrix`.
-/

public section

namespace Papers.arxiv_2607_09671

open scoped Matrix

section KernelMatrix

/-- Degree-`k` Gram block `P_b` of equation `\eqref{eq:Pb}` in `paper.tex`. -/
noncomputable def pbMatrix (d k b : ℕ) : Matrix (HomogIdx d k) (HomogIdx d k) ℝ :=
  if b ≤ k ∧ b % 2 = k % 2 then
    Matrix.of fun α β ↦ ∑ ρ : HomogIdx d b,
      (ρ.1.multinomial : ℝ) *
        (halvesMultinomial d ((k - b) / 2) α.1 ρ.1 : ℝ) *
        (halvesMultinomial d ((k - b) / 2) β.1 ρ.1 : ℝ)
  else 0

theorem pbMatrix_def (d k b : ℕ) :
    pbMatrix d k b =
      if b ≤ k ∧ b % 2 = k % 2 then
        Matrix.of fun α β ↦ ∑ ρ : HomogIdx d b,
          (ρ.1.multinomial : ℝ) *
            (halvesMultinomial d ((k - b) / 2) α.1 ρ.1 : ℝ) *
            (halvesMultinomial d ((k - b) / 2) β.1 ρ.1 : ℝ)
      else 0 :=
  (rfl)

theorem pbMatrix_apply_of_mem {d k b : ℕ} (hb : b ≤ k) (hmod : b % 2 = k % 2)
    (α β : HomogIdx d k) :
    pbMatrix d k b α β = ∑ ρ : HomogIdx d b,
      (ρ.1.multinomial : ℝ) *
        (halvesMultinomial d ((k - b) / 2) α.1 ρ.1 : ℝ) *
        (halvesMultinomial d ((k - b) / 2) β.1 ρ.1 : ℝ) := by
  rw [pbMatrix_def, ite_eq_left ⟨hb, hmod⟩, Matrix.of_apply]

theorem pbMatrix_apply_of_not {d k b : ℕ} (h : ¬ (b ≤ k ∧ b % 2 = k % 2)) :
    pbMatrix d k b = 0 := by
  rw [pbMatrix_def, ite_eq_right h]

theorem pbMatrix_transpose (d k b : ℕ) : (pbMatrix d k b)ᵀ = pbMatrix d k b := by
  by_cases h : b ≤ k ∧ b % 2 = k % 2
  · ext α β
    rw [Matrix.transpose_apply, pbMatrix_apply_of_mem h.1 h.2, pbMatrix_apply_of_mem h.1 h.2]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    ring
  · rw [pbMatrix_apply_of_not h, Matrix.transpose_zero]

theorem pbMatrix_isSymm (d k b : ℕ) : (pbMatrix d k b).IsSymm :=
  pbMatrix_transpose d k b

/-- Weight `d_b` multiplying `P_b` in the degree-`k` block `M^{(k)}`. -/
noncomputable def blockCoeff (n k b : ℕ) : ℝ :=
  if k ≤ n ∧ b ≤ k ∧ b % 2 = k % 2 then
    (trinomialCoeff ((k - b) / 2) b ((2 * n - k - b) / 2) : ℝ) * (-2 : ℝ) ^ b
  else 0

theorem blockCoeff_def (n k b : ℕ) :
    blockCoeff n k b =
      if k ≤ n ∧ b ≤ k ∧ b % 2 = k % 2 then
        (trinomialCoeff ((k - b) / 2) b ((2 * n - k - b) / 2) : ℝ) * (-2 : ℝ) ^ b
      else 0 :=
  (rfl)

theorem blockCoeff_of_mem {n k b : ℕ} (hk : k ≤ n) (hb : b ≤ k) (hmod : b % 2 = k % 2) :
    blockCoeff n k b =
      (trinomialCoeff ((k - b) / 2) b ((2 * n - k - b) / 2) : ℝ) * (-2 : ℝ) ^ b := by
  rw [blockCoeff_def, ite_eq_left ⟨hk, hb, hmod⟩]

theorem blockCoeff_of_not {n k b : ℕ} (h : ¬ (k ≤ n ∧ b ≤ k ∧ b % 2 = k % 2)) :
    blockCoeff n k b = 0 := by
  rw [blockCoeff_def, ite_eq_right h]

theorem blockCoeff_eq_div {n k b : ℕ} (hk : k ≤ n) (hb : b ≤ k) (hmod : b % 2 = k % 2) :
    blockCoeff n k b =
      ((Nat.factorial n : ℝ) * (-2 : ℝ) ^ b) /
        ((Nat.factorial ((k - b) / 2) : ℝ) * (Nat.factorial b : ℝ) *
          (Nat.factorial ((2 * n - k - b) / 2) : ℝ)) := by
  rw [blockCoeff_of_mem hk hb hmod, trinomialCoeff_cast_eq_div]
  have hsum : (k - b) / 2 + b + (2 * n - k - b) / 2 = n := by omega
  rw [hsum, div_mul_eq_mul_div]

/-- The degree-`k` block `M^{(k)}` of the universal kernel matrix `M`. -/
noncomputable def blockKernelMatrix (d n k : ℕ) : Matrix (HomogIdx d k) (HomogIdx d k) ℝ :=
  ∑ b ∈ Finset.range (k + 1), blockCoeff n k b • pbMatrix d k b

theorem blockKernelMatrix_def (d n k : ℕ) :
    blockKernelMatrix d n k = ∑ b ∈ Finset.range (k + 1), blockCoeff n k b • pbMatrix d k b :=
  (rfl)

theorem blockKernelMatrix_apply (d n k : ℕ) (α β : HomogIdx d k) :
    blockKernelMatrix d n k α β =
      ∑ b ∈ Finset.range (k + 1), blockCoeff n k b * pbMatrix d k b α β := by
  rw [blockKernelMatrix_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem blockKernelMatrix_transpose (d n k : ℕ) :
    (blockKernelMatrix d n k)ᵀ = blockKernelMatrix d n k := by
  rw [blockKernelMatrix_def, Matrix.transpose_sum]
  simp_rw [Matrix.transpose_smul, pbMatrix_transpose]

theorem blockKernelMatrix_isSymm (d n k : ℕ) : (blockKernelMatrix d n k).IsSymm :=
  blockKernelMatrix_transpose d n k

/-- The universal `R_d^n × R_d^n` kernel matrix `M` over the three-block index `BasisIdx d n`. -/
noncomputable def kernelMatrix (d n : ℕ) : Matrix (BasisIdx d n) (BasisIdx d n) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | .blockA k₁ α, .blockC k₂ β =>
      if h : k₁ = k₂ then blockKernelMatrix d n k₁.1 α (h ▸ β) else 0
    | .blockB α, .blockB β =>
      blockKernelMatrix d n n α β
    | .blockC k₁ α, .blockA k₂ β =>
      if h : k₁ = k₂ then blockKernelMatrix d n k₁.1 α (h ▸ β) else 0
    | _, _ => 0

theorem kernelMatrix_def (d n : ℕ) :
    kernelMatrix d n = Matrix.of fun i j ↦ match i, j with
      | .blockA k₁ α, .blockC k₂ β =>
        if h : k₁ = k₂ then blockKernelMatrix d n k₁.1 α (h ▸ β) else 0
      | .blockB α, .blockB β =>
        blockKernelMatrix d n n α β
      | .blockC k₁ α, .blockA k₂ β =>
        if h : k₁ = k₂ then blockKernelMatrix d n k₁.1 α (h ▸ β) else 0
      | _, _ => 0 :=
  (rfl)

@[simp]
theorem kernelMatrix_blockA_blockA (d n : ℕ) (k₁ k₂ : Fin n)
    (α : HomogIdx d k₁) (β : HomogIdx d k₂) :
    kernelMatrix d n (.blockA k₁ α) (.blockA k₂ β) = 0 :=
  (rfl)

@[simp]
theorem kernelMatrix_blockA_blockB (d n : ℕ) (k : Fin n) (α : HomogIdx d k) (β : BlockBIdx d n) :
    kernelMatrix d n (.blockA k α) (.blockB β) = 0 :=
  (rfl)

@[simp]
theorem kernelMatrix_blockA_blockC (d n : ℕ) {k₁ k₂ : Fin n} (α : HomogIdx d k₁)
    (β : HomogIdx d k₂) :
    kernelMatrix d n (.blockA k₁ α) (.blockC k₂ β) =
      if h : k₁ = k₂ then blockKernelMatrix d n k₁.1 α (h ▸ β) else 0 :=
  (rfl)

theorem kernelMatrix_blockA_blockC_self (d n : ℕ) {k : Fin n} (α β : HomogIdx d k) :
    kernelMatrix d n (.blockA k α) (.blockC k β) = blockKernelMatrix d n k.1 α β := by
  rw [kernelMatrix_blockA_blockC, dite_eq_left rfl]

theorem kernelMatrix_blockA_blockC_of_ne (d n : ℕ) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂)
    (α : HomogIdx d k₁) (β : HomogIdx d k₂) :
    kernelMatrix d n (.blockA k₁ α) (.blockC k₂ β) = 0 := by
  rw [kernelMatrix_blockA_blockC, dite_eq_right hne]

@[simp]
theorem kernelMatrix_blockB_blockA (d n : ℕ) (α : BlockBIdx d n) (k : Fin n) (β : HomogIdx d k) :
    kernelMatrix d n (.blockB α) (.blockA k β) = 0 :=
  (rfl)

@[simp]
theorem kernelMatrix_blockB_blockB (d n : ℕ) (α β : BlockBIdx d n) :
    kernelMatrix d n (.blockB α) (.blockB β) = blockKernelMatrix d n n α β :=
  (rfl)

@[simp]
theorem kernelMatrix_blockB_blockC (d n : ℕ) (α : BlockBIdx d n) (k : Fin n) (β : HomogIdx d k) :
    kernelMatrix d n (.blockB α) (.blockC k β) = 0 :=
  (rfl)

@[simp]
theorem kernelMatrix_blockC_blockA (d n : ℕ) {k₁ k₂ : Fin n} (α : HomogIdx d k₁)
    (β : HomogIdx d k₂) :
    kernelMatrix d n (.blockC k₁ α) (.blockA k₂ β) =
      if h : k₁ = k₂ then blockKernelMatrix d n k₁.1 α (h ▸ β) else 0 :=
  (rfl)

theorem kernelMatrix_blockC_blockA_self (d n : ℕ) {k : Fin n} (α β : HomogIdx d k) :
    kernelMatrix d n (.blockC k α) (.blockA k β) = blockKernelMatrix d n k.1 α β := by
  rw [kernelMatrix_blockC_blockA, dite_eq_left rfl]

theorem kernelMatrix_blockC_blockA_of_ne (d n : ℕ) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂)
    (α : HomogIdx d k₁) (β : HomogIdx d k₂) :
    kernelMatrix d n (.blockC k₁ α) (.blockA k₂ β) = 0 := by
  rw [kernelMatrix_blockC_blockA, dite_eq_right hne]

@[simp]
theorem kernelMatrix_blockC_blockB (d n : ℕ) (k : Fin n) (α : HomogIdx d k) (β : BlockBIdx d n) :
    kernelMatrix d n (.blockC k α) (.blockB β) = 0 :=
  (rfl)

@[simp]
theorem kernelMatrix_blockC_blockC (d n : ℕ) (k₁ k₂ : Fin n)
    (α : HomogIdx d k₁) (β : HomogIdx d k₂) :
    kernelMatrix d n (.blockC k₁ α) (.blockC k₂ β) = 0 :=
  (rfl)

theorem kernelMatrix_transpose (d n : ℕ) : (kernelMatrix d n)ᵀ = kernelMatrix d n := by
  ext i j
  rw [Matrix.transpose_apply]
  cases i with
  | blockA k₁ α =>
    cases j with
    | blockA k₂ β => simp
    | blockB β => simp
    | blockC k₂ β =>
      by_cases h : k₁ = k₂
      · subst h
        simp only [kernelMatrix_blockC_blockA_self, kernelMatrix_blockA_blockC_self]
        exact congrArg (fun M : Matrix _ _ ℝ ↦ M α β) (blockKernelMatrix_transpose d n k₁.1)
      · simp [kernelMatrix_blockA_blockC_of_ne d n h,
          kernelMatrix_blockC_blockA_of_ne d n (Ne.symm h)]
  | blockB α =>
    cases j with
    | blockA k₂ β => simp
    | blockB β =>
      simp only [kernelMatrix_blockB_blockB]
      exact congrArg (fun M : Matrix _ _ ℝ ↦ M α β) (blockKernelMatrix_transpose d n n)
    | blockC k₂ β => simp
  | blockC k₁ α =>
    cases j with
    | blockA k₂ β =>
      by_cases h : k₁ = k₂
      · subst h
        simp only [kernelMatrix_blockA_blockC_self, kernelMatrix_blockC_blockA_self]
        exact congrArg (fun M : Matrix _ _ ℝ ↦ M α β) (blockKernelMatrix_transpose d n k₁.1)
      · simp [kernelMatrix_blockC_blockA_of_ne d n h,
          kernelMatrix_blockA_blockC_of_ne d n (Ne.symm h)]
    | blockB β => simp
    | blockC k₂ β => simp

theorem kernelMatrix_isSymm (d n : ℕ) : (kernelMatrix d n).IsSymm :=
  kernelMatrix_transpose d n

/-- Degree compatibility `\label{eq:M-homogeneity}`: nonzero entries of `kernelMatrix d n` only
pair basis functions whose degrees sum to `2 * n`. -/
theorem kernelMatrix_ne_zero_imp_deg_add {d n : ℕ} {i j : BasisIdx d n}
    (h : kernelMatrix d n i j ≠ 0) :
    basisDeg d n i + basisDeg d n j = 2 * n := by
  cases i with
  | blockA k₁ α =>
    cases j with
    | blockA k₂ β => exact absurd (kernelMatrix_blockA_blockA d n k₁ k₂ α β) h
    | blockB β => exact absurd (kernelMatrix_blockA_blockB d n k₁ α β) h
    | blockC k₂ β =>
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [basisDeg_blockA, basisDeg_blockC]
        have hlt : k₁.1 < n := k₁.isLt
        omega
      · exact absurd (kernelMatrix_blockA_blockC_of_ne d n hk α β) h
  | blockB α =>
    cases j with
    | blockA k₂ β => exact absurd (kernelMatrix_blockB_blockA d n α k₂ β) h
    | blockB β =>
      simp only [basisDeg_blockB]
      omega
    | blockC k₂ β => exact absurd (kernelMatrix_blockB_blockC d n α k₂ β) h
  | blockC k₁ α =>
    cases j with
    | blockA k₂ β =>
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [basisDeg_blockC, basisDeg_blockA]
        have hlt : k₁.1 < n := k₁.isLt
        omega
      · exact absurd (kernelMatrix_blockC_blockA_of_ne d n hk α β) h
    | blockB β => exact absurd (kernelMatrix_blockC_blockB d n k₁ α β) h
    | blockC k₂ β => exact absurd (kernelMatrix_blockC_blockC d n k₁ k₂ α β) h

/-- Explicit 3-by-3 block decomposition `\label{eq:M-block}` of `kernelMatrix d n`. -/
theorem kernelMatrix_eq_fromBlocks (d n : ℕ) :
    (kernelMatrix d n).reindex (BasisIdx.sumEquiv d n) (BasisIdx.sumEquiv d n) =
      Matrix.fromBlocks 0
        (Matrix.fromCols 0 (Matrix.blockDiagonal' fun k : Fin n ↦ blockKernelMatrix d n k.1))
        (Matrix.fromRows 0 (Matrix.blockDiagonal' fun k : Fin n ↦ blockKernelMatrix d n k.1)ᵀ)
        (Matrix.fromBlocks (blockKernelMatrix d n n) 0 0 0) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases i with ⟨k₁, α⟩ | (α | ⟨k₁, α⟩) <;> rcases j with ⟨k₂, β⟩ | (β | ⟨k₂, β⟩)
  · simp
  · simp
  · simp only [BasisIdx.sumEquiv_symm_inl, BasisIdx.sumEquiv_symm_inr_inr,
      kernelMatrix_blockA_blockC, Matrix.fromBlocks_apply₁₂, Matrix.fromCols_apply_inr,
      Matrix.blockDiagonal'_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  · simp
  · simp
  · simp
  · simp only [BasisIdx.sumEquiv_symm_inr_inr, BasisIdx.sumEquiv_symm_inl,
      kernelMatrix_blockC_blockA, Matrix.fromBlocks_apply₂₁, Matrix.fromRows_apply_inr,
      Matrix.transpose_apply, Matrix.blockDiagonal'_apply]
    split_ifs with h₁ h₂ h₂
    · subst h₁
      exact congrArg (fun M : Matrix _ _ ℝ ↦ M α β) (blockKernelMatrix_transpose d n k₁.1).symm
    · exact absurd h₁.symm h₂
    · exact absurd h₂.symm h₁
    · rfl
  · simp
  · simp

end KernelMatrix

section BlockDeterminant

/-- Permutation of `BasisIdx d n` swapping Block A and Block C and fixing Block B. -/
def swapBlockACEquiv (d n : ℕ) : Equiv.Perm (BasisIdx d n) where
  toFun
    | .blockA k α => .blockC k α
    | .blockB b => .blockB b
    | .blockC k α => .blockA k α
  invFun
    | .blockA k α => .blockC k α
    | .blockB b => .blockB b
    | .blockC k α => .blockA k α
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

@[simp]
theorem swapBlockACEquiv_blockA {d n : ℕ} (k : Fin n) (α : HomogIdx d k) :
    swapBlockACEquiv d n (.blockA k α) = .blockC k α :=
  (rfl)

@[simp]
theorem swapBlockACEquiv_blockB {d n : ℕ} (b : BlockBIdx d n) :
    swapBlockACEquiv d n (.blockB b) = .blockB b :=
  (rfl)

@[simp]
theorem swapBlockACEquiv_blockC {d n : ℕ} (k : Fin n) (α : HomogIdx d k) :
    swapBlockACEquiv d n (.blockC k α) = .blockA k α :=
  (rfl)

private def swapBlockACEquivOn (d n : ℕ) (s : Finset (BlockAIdx d n)) :
    Equiv.Perm (BasisIdx d n) where
  toFun
    | .blockA k α => if (⟨k, α⟩ : BlockAIdx d n) ∈ s then .blockC k α else .blockA k α
    | .blockB b => .blockB b
    | .blockC k α => if (⟨k, α⟩ : BlockCIdx d n) ∈ s then .blockA k α else .blockC k α
  invFun
    | .blockA k α => if (⟨k, α⟩ : BlockAIdx d n) ∈ s then .blockC k α else .blockA k α
    | .blockB b => .blockB b
    | .blockC k α => if (⟨k, α⟩ : BlockCIdx d n) ∈ s then .blockA k α else .blockC k α
  left_inv x := by
    cases x with
    | blockA k α => by_cases ha : (⟨k, α⟩ : BlockAIdx d n) ∈ s <;> simp [ha]
    | blockB b => rfl
    | blockC k α => by_cases hc : (⟨k, α⟩ : BlockCIdx d n) ∈ s <;> simp [hc]
  right_inv x := by
    cases x with
    | blockA k α => by_cases ha : (⟨k, α⟩ : BlockAIdx d n) ∈ s <;> simp [ha]
    | blockB b => rfl
    | blockC k α => by_cases hc : (⟨k, α⟩ : BlockCIdx d n) ∈ s <;> simp [hc]

private lemma swapBlockACEquivOn_empty (d n : ℕ) :
    swapBlockACEquivOn d n ∅ = 1 := by
  ext x
  cases x <;> rfl

private lemma swapBlockACEquivOn_insert (d n : ℕ) {a : BlockAIdx d n}
    {s : Finset (BlockAIdx d n)} (ha : a ∉ s) :
    swapBlockACEquivOn d n (insert a s) =
      Equiv.swap (BasisIdx.blockA a.1 a.2) (BasisIdx.blockC a.1 a.2) *
        swapBlockACEquivOn d n s := by
  ext x
  cases x with
  | blockA k α =>
    by_cases h1 : (⟨k, α⟩ : BlockAIdx d n) = a
    · have h1' : BasisIdx.blockA k α = BasisIdx.blockA a.1 a.2 := by
        cases a; cases h1; rfl
      simp [swapBlockACEquivOn, ha, h1']
    · by_cases h2 : (⟨k, α⟩ : BlockAIdx d n) ∈ s
      · have hne1 : BasisIdx.blockC k α ≠ BasisIdx.blockA a.1 a.2 := fun h ↦ by cases h
        have hne2 : BasisIdx.blockC k α ≠ BasisIdx.blockC a.1 a.2 := fun heq ↦ by
          apply h1
          cases heq
          rfl
        simp [swapBlockACEquivOn, h1, h2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · have hne1 : BasisIdx.blockA k α ≠ BasisIdx.blockA a.1 a.2 := fun heq ↦ by
          apply h1
          cases heq
          rfl
        have hne2 : BasisIdx.blockA k α ≠ BasisIdx.blockC a.1 a.2 := fun h ↦ by cases h
        simp [swapBlockACEquivOn, h1, h2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  | blockB b =>
    have hne1 : BasisIdx.blockB b ≠ BasisIdx.blockA a.1 a.2 := fun h ↦ by cases h
    have hne2 : BasisIdx.blockB b ≠ BasisIdx.blockC a.1 a.2 := fun h ↦ by cases h
    simp [swapBlockACEquivOn, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  | blockC k α =>
    by_cases h1 : (⟨k, α⟩ : BlockCIdx d n) = a
    · have h1' : BasisIdx.blockC k α = BasisIdx.blockC a.1 a.2 := by
        cases a; cases h1; rfl
      simp [swapBlockACEquivOn, ha, h1']
    · by_cases h2 : (⟨k, α⟩ : BlockCIdx d n) ∈ s
      · have hne1 : BasisIdx.blockA k α ≠ BasisIdx.blockA a.1 a.2 := fun heq ↦ by
          apply h1
          cases heq
          rfl
        have hne2 : BasisIdx.blockA k α ≠ BasisIdx.blockC a.1 a.2 := fun h ↦ by cases h
        simp [swapBlockACEquivOn, h1, h2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · have hne1 : BasisIdx.blockC k α ≠ BasisIdx.blockA a.1 a.2 := fun h ↦ by cases h
        have hne2 : BasisIdx.blockC k α ≠ BasisIdx.blockC a.1 a.2 := fun heq ↦ by
          apply h1
          cases heq
          rfl
        simp [swapBlockACEquivOn, h1, h2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Sign of the Block A ↔ Block C transposition permutation. -/
theorem sign_swapBlockACEquiv (d n : ℕ) :
    Equiv.Perm.sign (swapBlockACEquiv d n) = (-1 : ℤˣ) ^ Fintype.card (BlockAIdx d n) := by
  have hsign : ∀ s : Finset (BlockAIdx d n),
      Equiv.Perm.sign (swapBlockACEquivOn d n s) = (-1 : ℤˣ) ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [swapBlockACEquivOn_empty, Equiv.Perm.sign_one, Finset.card_empty, pow_zero]
    | @insert a s ha ih =>
      have hne : BasisIdx.blockA a.1 a.2 ≠ BasisIdx.blockC a.1 a.2 := fun h ↦ by cases h
      rw [swapBlockACEquivOn_insert d n ha, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap hne, ih, Finset.card_insert_of_notMem ha, pow_succ']
  have huniv : swapBlockACEquiv d n = swapBlockACEquivOn d n Finset.univ := by
    ext x
    cases x <;> simp [swapBlockACEquivOn]
  rw [huniv, hsign, Finset.card_univ]

/-- Swapping Block A and Block C rows brings `kernelMatrix d n` to block-diagonal form. -/
theorem kernelMatrix_submatrix_swapBlockACEquiv (d n : ℕ) :
    ((kernelMatrix d n).submatrix (swapBlockACEquiv d n) id).reindex
        (BasisIdx.sumEquiv d n) (BasisIdx.sumEquiv d n) =
      Matrix.fromBlocks (Matrix.blockDiagonal' fun k : Fin n ↦ blockKernelMatrix d n k.1) 0 0
        (Matrix.fromBlocks (blockKernelMatrix d n n) 0 0
          (Matrix.blockDiagonal' fun k : Fin n ↦ blockKernelMatrix d n k.1)) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
  rcases i with ⟨k₁, α⟩ | (α | ⟨k₁, α⟩) <;> rcases j with ⟨k₂, β⟩ | (β | ⟨k₂, β⟩)
  · simp only [BasisIdx.sumEquiv_symm_inl, swapBlockACEquiv_blockA, id_eq,
      kernelMatrix_blockC_blockA, Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal'_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp only [BasisIdx.sumEquiv_symm_inr_inr, swapBlockACEquiv_blockC, id_eq,
      kernelMatrix_blockA_blockC, Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply]
    split_ifs with h
    · subst h; rfl
    · rfl

/-- Determinant of the block-diagonal matrix `⨁_{k < n} M^{(k)}`. -/
theorem det_blockDiagonal_blockKernelMatrix (d n : ℕ) :
    (Matrix.blockDiagonal' (fun k : Fin n ↦ blockKernelMatrix d n k.1)).det =
      ∏ k : Fin n, (blockKernelMatrix d n k.1).det := by
  let D := Matrix.blockDiagonal' (fun k : Fin n ↦ blockKernelMatrix d n k.1)
  have htri : D.BlockTriangular Sigma.fst := Matrix.blockTriangular_blockDiagonal' _
  rw [Matrix.BlockTriangular.det_fintype htri]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let e : {p : BlockAIdx d n // p.1 = k} ≃ HomogIdx d k.1 :=
    { toFun := fun p ↦ p.2 ▸ p.1.2
      invFun := fun α ↦ ⟨⟨k, α⟩, rfl⟩
      left_inv := fun ⟨⟨k', α⟩, h⟩ ↦ by subst h; rfl
      right_inv := fun _ ↦ rfl }
  have hblock : D.toSquareBlock Sigma.fst k = (blockKernelMatrix d n k.1).submatrix e e := by
    ext i j
    rcases i with ⟨⟨k₁, α⟩, h₁⟩
    rcases j with ⟨⟨k₂, β⟩, h₂⟩
    dsimp only at h₁ h₂
    have hk₁ : k₁ = k := h₁
    have hk₂ : k₂ = k := h₂
    subst hk₁
    subst hk₂
    simp [D, e, Matrix.toSquareBlock, Matrix.toSquareBlockProp]
  rw [hblock, Matrix.det_submatrix_equiv_self]

/-- Determinant formula `\label{eq:det-M}` in terms of `Fintype.card (BlockAIdx d n)`. -/
theorem det_kernelMatrix_eq_card (d n : ℕ) :
    (kernelMatrix d n).det =
      (-1 : ℝ) ^ Fintype.card (BlockAIdx d n) * (blockKernelMatrix d n n).det *
        (∏ k : Fin n, (blockKernelMatrix d n k.1).det) ^ 2 := by
  classical
  have hperm := Matrix.det_permute (swapBlockACEquiv d n) (kernelMatrix d n)
  rw [← Matrix.det_reindex_self (BasisIdx.sumEquiv d n)
      ((kernelMatrix d n).submatrix (swapBlockACEquiv d n) id),
    kernelMatrix_submatrix_swapBlockACEquiv, sign_swapBlockACEquiv] at hperm
  have hdet1 :
      (Matrix.fromBlocks (Matrix.blockDiagonal' fun k : Fin n ↦ blockKernelMatrix d n k.1) 0 0
          (Matrix.fromBlocks (blockKernelMatrix d n n) 0 0
            (Matrix.blockDiagonal' fun k : Fin n ↦ blockKernelMatrix d n k.1) :
            Matrix (BlockBIdx d n ⊕ BlockCIdx d n) (BlockBIdx d n ⊕ BlockCIdx d n) ℝ)).det =
        (Matrix.blockDiagonal' fun k : Fin n ↦ blockKernelMatrix d n k.1).det *
          (Matrix.fromBlocks (blockKernelMatrix d n n) 0 0
            (Matrix.blockDiagonal' fun k : Fin n ↦ blockKernelMatrix d n k.1)).det := by
    convert Matrix.det_fromBlocks_zero₂₁
      (Matrix.blockDiagonal' fun k : Fin n ↦ blockKernelMatrix d n k.1) 0
      (Matrix.fromBlocks (blockKernelMatrix d n n) 0 0
        (Matrix.blockDiagonal' fun k : Fin n ↦ blockKernelMatrix d n k.1))
  have hdet2 :
      (Matrix.fromBlocks (blockKernelMatrix d n n) 0 0
          (Matrix.blockDiagonal' fun k : Fin n ↦ blockKernelMatrix d n k.1)).det =
        (blockKernelMatrix d n n).det *
          (Matrix.blockDiagonal' fun k : Fin n ↦ blockKernelMatrix d n k.1).det := by
    convert Matrix.det_fromBlocks_zero₂₁ (blockKernelMatrix d n n) 0
      (Matrix.blockDiagonal' fun k : Fin n ↦ blockKernelMatrix d n k.1)
  rw [hdet1, hdet2, det_blockDiagonal_blockKernelMatrix] at hperm
  have hsign_cast : ((((-1 : ℤˣ) ^ Fintype.card (BlockAIdx d n) : ℤˣ) : ℤ) : ℝ) =
      (-1 : ℝ) ^ Fintype.card (BlockAIdx d n) := by
    push_cast
    rfl
  rw [hsign_cast] at hperm
  have hsq : (-1 : ℝ) ^ Fintype.card (BlockAIdx d n) *
      ((-1 : ℝ) ^ Fintype.card (BlockAIdx d n) * (kernelMatrix d n).det) =
      (kernelMatrix d n).det := by
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  calc
    (kernelMatrix d n).det
      = (-1 : ℝ) ^ Fintype.card (BlockAIdx d n) *
          ((-1 : ℝ) ^ Fintype.card (BlockAIdx d n) * (kernelMatrix d n).det) := hsq.symm
    _ = (-1 : ℝ) ^ Fintype.card (BlockAIdx d n) *
          ((∏ k : Fin n, (blockKernelMatrix d n k.1).det) *
            ((blockKernelMatrix d n n).det * ∏ k : Fin n, (blockKernelMatrix d n k.1).det)) := by
        rw [← hperm]
    _ = (-1 : ℝ) ^ Fintype.card (BlockAIdx d n) * (blockKernelMatrix d n n).det *
          (∏ k : Fin n, (blockKernelMatrix d n k.1).det) ^ 2 := by
        ring

/-- Determinant formula `\label{eq:det-M}` for `d > 0`:
`det M = (-1)^{|A|} det(M_{BB}) (∏_{k < n} det M^{(k)})^2`. -/
theorem det_kernelMatrix (d n : ℕ) (hd : 0 < d) :
    (kernelMatrix d n).det =
      (-1 : ℝ) ^ blockACard d n * (blockKernelMatrix d n n).det *
        (∏ k : Fin n, (blockKernelMatrix d n k.1).det) ^ 2 := by
  rw [det_kernelMatrix_eq_card, card_blockAIdx d n hd]

/-- Nonsingularity of `kernelMatrix d n` is equivalent to nonsingularity of every degree block
`M^{(k)}` (`k ≤ n`). -/
theorem det_kernelMatrix_ne_zero_iff (d n : ℕ) (hd : 0 < d) :
    (kernelMatrix d n).det ≠ 0 ↔
      (blockKernelMatrix d n n).det ≠ 0 ∧ ∀ k : Fin n, (blockKernelMatrix d n k.1).det ≠ 0 := by
  have hsign : (-1 : ℝ) ^ blockACard d n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [det_kernelMatrix d n hd, mul_ne_zero_iff, mul_ne_zero_iff,
    pow_ne_zero_iff (show 2 ≠ 0 by decide), Finset.prod_ne_zero_iff]
  simp [hsign]

end BlockDeterminant

end Papers.arxiv_2607_09671
