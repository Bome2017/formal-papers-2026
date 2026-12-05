module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14157.FactorizationAndInvertibility

/-!
# Multiple Saddle-Point Systems, Red-Black Reordering, and Recursive Schur Complements

Multiple saddle-point matrix forms and Schur-complement properties from Susanne Bradley and Chen
Greif (`arXiv:2605.14157v2`, Sections 3.3 and 4.1.2):

1. **Triple saddle-point systems ($\mathcal{T}_4$ and $\mathcal{K}_4$, Eq. `\label{eq:3sp}`,
   `\label{eq:3sp_our_ordering}`)**: `tripleTridiagMatrix`, `tripleKMatrix`, symmetry lemmas,
   and block-(2,3) reindexing `reindex_tripleTridiagMatrix`.
2. **General $N$-block tridiagonal systems ($\mathcal{T}_N$, Eq. `\label{eq:block-tridiag}`) and
   red-black reordering (`\label{fig:rb_permut}`)**: `evenBlockIdx`, `oddBlockIdx`,
   `predBlockIdx`, `succBlockIdx`, `redBlackEquiv`, `redBlackSigmaEquiv`,
   `multipleTridiagMatrix`, `alternatingDiag`, `multipleBidiagConstraint`,
   `reindex_multipleTridiagMatrix`, and `reindex_multipleTridiagMatrix_alternating`.
3. **Recursive Schur complements (Section 4.1.2)**: `multipleTridiagSchur` and its positive
   definiteness and invertibility preservation (`posDef_multipleTridiagSchur`,
   `isUnit_multipleTridiagSchur`).

## Main declarations

- Triple saddle-point: `tripleTridiagMatrix` (`tripleTridiagMatrix_def`,
  `isSymm_tripleTridiagMatrix`), `tripleKMatrix` (`tripleKMatrix_def`, `isSymm_tripleKMatrix`),
  `reindex_tripleTridiagMatrix`.
- Red-black indexing and $N$-block tridiagonal forms: `evenBlockIdx`, `oddBlockIdx`,
  `predBlockIdx`, `succBlockIdx`, `redBlackEquiv` (`redBlackEquiv_evenBlockIdx`,
  `redBlackEquiv_oddBlockIdx`), `redBlackSigmaEquiv`, `multipleTridiagMatrix`
  (`multipleTridiagMatrix_diag`, `multipleTridiagMatrix_subdiag`,
  `multipleTridiagMatrix_superdiag`, `multipleTridiagMatrix_off_tridiag`,
  `isSymm_multipleTridiagMatrix`), `alternatingDiag` (`alternatingDiag_evenBlockIdx`,
  `alternatingDiag_oddBlockIdx`), `multipleBidiagConstraint` (`multipleBidiagConstraint_diag`,
  `multipleBidiagConstraint_superdiag`, `multipleBidiagConstraint_eq_zero`),
  `reindex_multipleTridiagMatrix`, `reindex_multipleTridiagMatrix_alternating`.
- Recursive Schur complements: `multipleTridiagSchur` (`multipleTridiagSchur_zero`,
  `multipleTridiagSchur_succ`, `multipleTridiagSchur_fin_three_one`,
  `multipleTridiagSchur_fin_three_two`), `posDef_multipleTridiagSchur`,
  `isUnit_multipleTridiagSchur`.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`): Section 3.3
  (`\label{sec:multiple}`, `\label{eq:3sp}`, `\label{eq:3sp_our_ordering}`,
  `\label{eq:block-tridiag}`, `\label{fig:rb_permut}`, lines 754–820) and Section 4.1.2
  (lines 942–946).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix

/-! ### Triple Saddle-Point Matrices ($\mathcal{T}_4$ and $\mathcal{K}_4$) -/

/-- Block-tridiagonal triple saddle-point matrix $\mathcal{T}_4$ on `(n₁ ⊕ n₂) ⊕ (n₃ ⊕ n₄)`
(Equation `\label{eq:3sp}`). -/
def tripleTridiagMatrix {n₁ n₂ n₃ n₄ R : Type*} [Zero R] [Neg R]
    (H₁ : Matrix n₁ n₁ R) (R₁ : Matrix n₂ n₂ R) (H₂ : Matrix n₃ n₃ R) (R₂ : Matrix n₄ n₄ R)
    (J₁ : Matrix n₂ n₁ R) (J₂ : Matrix n₃ n₂ R) (J₃ : Matrix n₄ n₃ R) :
    Matrix ((n₁ ⊕ n₂) ⊕ (n₃ ⊕ n₄)) ((n₁ ⊕ n₂) ⊕ (n₃ ⊕ n₄)) R :=
  Matrix.fromBlocks (Matrix.fromBlocks H₁ J₁ᵀ J₁ (-R₁)) (Matrix.fromBlocks 0 0 J₂ᵀ 0)
    (Matrix.fromBlocks 0 J₂ 0 0) (Matrix.fromBlocks H₂ J₃ᵀ J₃ (-R₂))

theorem tripleTridiagMatrix_def {n₁ n₂ n₃ n₄ R : Type*} [Zero R] [Neg R]
    (H₁ : Matrix n₁ n₁ R) (R₁ : Matrix n₂ n₂ R) (H₂ : Matrix n₃ n₃ R) (R₂ : Matrix n₄ n₄ R)
    (J₁ : Matrix n₂ n₁ R) (J₂ : Matrix n₃ n₂ R) (J₃ : Matrix n₄ n₃ R) :
    tripleTridiagMatrix H₁ R₁ H₂ R₂ J₁ J₂ J₃ =
      Matrix.fromBlocks (Matrix.fromBlocks H₁ J₁ᵀ J₁ (-R₁)) (Matrix.fromBlocks 0 0 J₂ᵀ 0)
        (Matrix.fromBlocks 0 J₂ 0 0) (Matrix.fromBlocks H₂ J₃ᵀ J₃ (-R₂)) := by rfl

/-- Symmetry of $\mathcal{T}_4$ when $H_1, R_1, H_2, R_2$ are symmetric. -/
theorem isSymm_tripleTridiagMatrix {n₁ n₂ n₃ n₄ R : Type*} [AddGroup R]
    {H₁ : Matrix n₁ n₁ R} {R₁ : Matrix n₂ n₂ R} {H₂ : Matrix n₃ n₃ R} {R₂ : Matrix n₄ n₄ R}
    (hH₁ : H₁.IsSymm) (hR₁ : R₁.IsSymm) (hH₂ : H₂.IsSymm) (hR₂ : R₂.IsSymm)
    (J₁ : Matrix n₂ n₁ R) (J₂ : Matrix n₃ n₂ R) (J₃ : Matrix n₄ n₃ R) :
    (tripleTridiagMatrix H₁ R₁ H₂ R₂ J₁ J₂ J₃).IsSymm := by
  rw [tripleTridiagMatrix_def]
  exact IsSymm.fromBlocks (IsSymm.fromBlocks hH₁ (transpose_transpose J₁) hR₁.neg)
    (by simp [fromBlocks_transpose]) (IsSymm.fromBlocks hH₂ (transpose_transpose J₃) hR₂.neg)

/-- Classical $2 \times 2$-partitioned triple saddle-point matrix $\mathcal{K}_4$ on
`(n₁ ⊕ n₃) ⊕ (n₂ ⊕ n₄)` (Equation `\label{eq:3sp_our_ordering}`). -/
def tripleKMatrix {n₁ n₂ n₃ n₄ R : Type*} [Zero R] [Neg R]
    (H₁ : Matrix n₁ n₁ R) (H₂ : Matrix n₃ n₃ R) (R₁ : Matrix n₂ n₂ R) (R₂ : Matrix n₄ n₄ R)
    (J₁ : Matrix n₂ n₁ R) (J₂ : Matrix n₃ n₂ R) (J₃ : Matrix n₄ n₃ R) :
    Matrix ((n₁ ⊕ n₃) ⊕ (n₂ ⊕ n₄)) ((n₁ ⊕ n₃) ⊕ (n₂ ⊕ n₄)) R :=
  Matrix.fromBlocks (Matrix.fromBlocks H₁ 0 0 H₂) (Matrix.fromBlocks J₁ᵀ 0 J₂ J₃ᵀ)
    (Matrix.fromBlocks J₁ J₂ᵀ 0 J₃) (Matrix.fromBlocks (-R₁) 0 0 (-R₂))

theorem tripleKMatrix_def {n₁ n₂ n₃ n₄ R : Type*} [Zero R] [Neg R]
    (H₁ : Matrix n₁ n₁ R) (H₂ : Matrix n₃ n₃ R) (R₁ : Matrix n₂ n₂ R) (R₂ : Matrix n₄ n₄ R)
    (J₁ : Matrix n₂ n₁ R) (J₂ : Matrix n₃ n₂ R) (J₃ : Matrix n₄ n₃ R) :
    tripleKMatrix H₁ H₂ R₁ R₂ J₁ J₂ J₃ =
      Matrix.fromBlocks (Matrix.fromBlocks H₁ 0 0 H₂) (Matrix.fromBlocks J₁ᵀ 0 J₂ J₃ᵀ)
        (Matrix.fromBlocks J₁ J₂ᵀ 0 J₃) (Matrix.fromBlocks (-R₁) 0 0 (-R₂)) := by rfl

/-- Symmetry of $\mathcal{K}_4$ when $H_1, H_2, R_1, R_2$ are symmetric. -/
theorem isSymm_tripleKMatrix {n₁ n₂ n₃ n₄ R : Type*} [AddGroup R]
    {H₁ : Matrix n₁ n₁ R} {H₂ : Matrix n₃ n₃ R} {R₁ : Matrix n₂ n₂ R} {R₂ : Matrix n₄ n₄ R}
    (hH₁ : H₁.IsSymm) (hH₂ : H₂.IsSymm) (hR₁ : R₁.IsSymm) (hR₂ : R₂.IsSymm)
    (J₁ : Matrix n₂ n₁ R) (J₂ : Matrix n₃ n₂ R) (J₃ : Matrix n₄ n₃ R) :
    (tripleKMatrix H₁ H₂ R₁ R₂ J₁ J₂ J₃).IsSymm := by
  rw [tripleKMatrix_def]
  exact IsSymm.fromBlocks (IsSymm.fromBlocks hH₁ transpose_zero hH₂)
    (by simp [fromBlocks_transpose]) (IsSymm.fromBlocks hR₁.neg transpose_zero hR₂.neg)

/-- Reindexing $\mathcal{T}_4$ along `Equiv.sumSumSumComm n₁ n₂ n₃ n₄` yields $\mathcal{K}_4$. -/
theorem reindex_tripleTridiagMatrix {n₁ n₂ n₃ n₄ R : Type*} [Zero R] [Neg R]
    (H₁ : Matrix n₁ n₁ R) (R₁ : Matrix n₂ n₂ R) (H₂ : Matrix n₃ n₃ R) (R₂ : Matrix n₄ n₄ R)
    (J₁ : Matrix n₂ n₁ R) (J₂ : Matrix n₃ n₂ R) (J₃ : Matrix n₄ n₃ R) :
    Matrix.reindex (Equiv.sumSumSumComm n₁ n₂ n₃ n₄) (Equiv.sumSumSumComm n₁ n₂ n₃ n₄)
        (tripleTridiagMatrix H₁ R₁ H₂ R₂ J₁ J₂ J₃) = tripleKMatrix H₁ H₂ R₁ R₂ J₁ J₂ J₃ := by
  rw [tripleTridiagMatrix_def, tripleKMatrix_def]
  ext r c; rcases r with (i₁ | i₃) | (i₂ | i₄) <;> rcases c with (j₁ | j₃) | (j₂ | j₄) <;> rfl

/-! ### General $N$-Block Tridiagonal Matrices and Red-Black Reordering -/

/-- Even block index `2 * p` in `Fin N` corresponding to primal block `p : Fin ((N + 1) / 2)`. -/
@[expose]
def evenBlockIdx {N : ℕ} (p : Fin ((N + 1) / 2)) : Fin N := ⟨2 * p.1, by omega⟩

/-- Odd block index `2 * q + 1` in `Fin N` corresponding to constraint block `q : Fin (N / 2)`. -/
@[expose]
def oddBlockIdx {N : ℕ} (q : Fin (N / 2)) : Fin N := ⟨2 * q.1 + 1, by omega⟩

/-- Lower block index `k` in `Fin N` of coupling block `k : Fin (N - 1)`. -/
abbrev predBlockIdx {N : ℕ} (k : Fin (N - 1)) : Fin N := ⟨k.1, by omega⟩

/-- Upper block index `k + 1` in `Fin N` of coupling block `k : Fin (N - 1)`. -/
abbrev succBlockIdx {N : ℕ} (k : Fin (N - 1)) : Fin N := ⟨k.1 + 1, by omega⟩

/-- Red-black block permutation `Fin N ≃ Fin ((N + 1) / 2) ⊕ Fin (N / 2)` mapping even indices
`2 * p ↦ Sum.inl p` and odd indices `2 * q + 1 ↦ Sum.inr q`. -/
@[expose]
def redBlackEquiv (N : ℕ) : Fin N ≃ Fin ((N + 1) / 2) ⊕ Fin (N / 2) where
  toFun i :=
    if h : i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩ else Sum.inr ⟨i.1 / 2, by omega⟩
  invFun := Sum.elim evenBlockIdx oddBlockIdx
  left_inv i := by
    ext; dsimp only
    split_ifs with h <;> [dsimp [Sum.elim, evenBlockIdx]; dsimp [Sum.elim, oddBlockIdx]] <;> omega
  right_inv s := by
    rcases s with p | q
    · dsimp only [Sum.elim, evenBlockIdx]
      split_ifs with h <;> try omega
      congr 1; ext; dsimp; omega
    · dsimp only [Sum.elim, oddBlockIdx]
      split_ifs with h <;> try omega
      congr 1; ext; dsimp; omega

@[simp]
theorem redBlackEquiv_evenBlockIdx {N : ℕ} (p : Fin ((N + 1) / 2)) :
    redBlackEquiv N (evenBlockIdx p) = Sum.inl p :=
  (redBlackEquiv N).apply_symm_apply (Sum.inl p)

@[simp]
theorem redBlackEquiv_oddBlockIdx {N : ℕ} (q : Fin (N / 2)) :
    redBlackEquiv N (oddBlockIdx q) = Sum.inr q :=
  (redBlackEquiv N).apply_symm_apply (Sum.inr q)

/-- Block-level red-black equivalence reindexing `Σ i : Fin N, d i` into even primal blocks plus
odd constraint blocks. -/
@[expose]
def redBlackSigmaEquiv {N : ℕ} (d : Fin N → Type*) :
    (Σ i : Fin N, d i) ≃
      (Σ p : Fin ((N + 1) / 2), d (evenBlockIdx p)) ⊕ (Σ q : Fin (N / 2), d (oddBlockIdx q)) :=
  (Equiv.sigmaCongrLeft' (redBlackEquiv N)).trans
    (Equiv.sumSigmaDistrib fun s ↦ d ((redBlackEquiv N).symm s))

/-- General $N \times N$ symmetric block-tridiagonal multiple saddle-point matrix
$\mathcal{T}_N$ (Equation `\label{eq:block-tridiag}`). -/
def multipleTridiagMatrix {N : ℕ} {d : Fin N → Type*} {R : Type*} [Zero R]
    (D : ∀ i : Fin N, Matrix (d i) (d i) R)
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R) :
    Matrix (Σ i : Fin N, d i) (Σ i : Fin N, d i) R :=
  Matrix.of fun ⟨i, u⟩ ⟨j, v⟩ ↦
    if h₀ : i = j then D i u (cast (congrArg d h₀.symm) v)
    else if h₁ : i.1 = j.1 + 1 then
      J ⟨j.1, by omega⟩
        (cast (congrArg d (Fin.ext h₁ : i = succBlockIdx ⟨j.1, by omega⟩)) u) v
    else if h₂ : j.1 = i.1 + 1 then
      J ⟨i.1, by omega⟩
        (cast (congrArg d (Fin.ext h₂ : j = succBlockIdx ⟨i.1, by omega⟩)) v) u
    else 0

theorem multipleTridiagMatrix_def {N : ℕ} {d : Fin N → Type*} {R : Type*} [Zero R]
    (D : ∀ i : Fin N, Matrix (d i) (d i) R)
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R) :
    multipleTridiagMatrix D J =
      Matrix.of fun ⟨i, u⟩ ⟨j, v⟩ ↦
        if h₀ : i = j then D i u (cast (congrArg d h₀.symm) v)
        else if h₁ : i.1 = j.1 + 1 then
          J ⟨j.1, by omega⟩
            (cast (congrArg d (Fin.ext h₁ : i = succBlockIdx ⟨j.1, by omega⟩)) u) v
        else if h₂ : j.1 = i.1 + 1 then
          J ⟨i.1, by omega⟩
            (cast (congrArg d (Fin.ext h₂ : j = succBlockIdx ⟨i.1, by omega⟩)) v) u
        else 0 := by rfl

@[simp]
theorem multipleTridiagMatrix_diag {N : ℕ} {d : Fin N → Type*} {R : Type*} [Zero R]
    (D : ∀ i : Fin N, Matrix (d i) (d i) R)
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R)
    (i : Fin N) (u v : d i) : multipleTridiagMatrix D J ⟨i, u⟩ ⟨i, v⟩ = D i u v := by
  rw [multipleTridiagMatrix_def]; simp

@[simp]
theorem multipleTridiagMatrix_subdiag {N : ℕ} {d : Fin N → Type*} {R : Type*} [Zero R]
    (D : ∀ i : Fin N, Matrix (d i) (d i) R)
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R)
    (k : Fin (N - 1)) (u : d (succBlockIdx k)) (v : d (predBlockIdx k)) :
    multipleTridiagMatrix D J ⟨succBlockIdx k, u⟩ ⟨predBlockIdx k, v⟩ = J k u v := by
  rw [multipleTridiagMatrix_def]; simp [succBlockIdx, predBlockIdx]

@[simp]
theorem multipleTridiagMatrix_superdiag {N : ℕ} {d : Fin N → Type*} {R : Type*} [Zero R]
    (D : ∀ i : Fin N, Matrix (d i) (d i) R)
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R)
    (k : Fin (N - 1)) (u : d (predBlockIdx k)) (v : d (succBlockIdx k)) :
    multipleTridiagMatrix D J ⟨predBlockIdx k, u⟩ ⟨succBlockIdx k, v⟩ = (J k)ᵀ u v := by
  rw [multipleTridiagMatrix_def]
  have hnot : ¬ k.1 = k.1 + 1 + 1 := by omega
  simp [hnot, succBlockIdx, predBlockIdx]

/-- Entries of `multipleTridiagMatrix D J` outside the main, sub-, and superdiagonals vanish. -/
theorem multipleTridiagMatrix_off_tridiag {N : ℕ} {d : Fin N → Type*} {R : Type*} [Zero R]
    (D : ∀ i : Fin N, Matrix (d i) (d i) R)
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R)
    {i j : Fin N} (h₀ : i ≠ j) (h₁ : i.1 ≠ j.1 + 1) (h₂ : j.1 ≠ i.1 + 1) (u : d i) (v : d j) :
    multipleTridiagMatrix D J ⟨i, u⟩ ⟨j, v⟩ = 0 := by
  rw [multipleTridiagMatrix_def]; dsimp only [of_apply]
  split_ifs <;> first | contradiction | rfl

private lemma multipleTridiagMatrix_symm_of_ne {N : ℕ} {d : Fin N → Type*} {R : Type*} [Zero R]
    (D : ∀ i : Fin N, Matrix (d i) (d i) R)
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R)
    {i j : Fin N} (hne : i ≠ j) (u : d i) (v : d j) :
    multipleTridiagMatrix D J ⟨i, u⟩ ⟨j, v⟩ = multipleTridiagMatrix D J ⟨j, v⟩ ⟨i, u⟩ := by
  rw [multipleTridiagMatrix_def]; dsimp only [of_apply]
  split_ifs <;> first | contradiction | omega | rfl

/-- If every diagonal block `D i` is symmetric, then `multipleTridiagMatrix D J` is symmetric. -/
theorem isSymm_multipleTridiagMatrix {N : ℕ} {d : Fin N → Type*} {R : Type*} [Zero R]
    {D : ∀ i : Fin N, Matrix (d i) (d i) R} (hD : ∀ i, (D i).IsSymm)
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R) :
    (multipleTridiagMatrix D J).IsSymm := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases h₀ : i = j
  · subst h₀; simpa using congr_fun (congr_fun (hD i) u) v
  · exact multipleTridiagMatrix_symm_of_ne D J (Ne.symm h₀) v u

/-- Alternating diagonal block family assembling `+H p` on even indices and `-R_reg q` on odd
indices, uniformly for even and odd $N$. -/
def alternatingDiag {N : ℕ} {d : Fin N → Type*} {R : Type*} [Neg R]
    (H : ∀ p : Fin ((N + 1) / 2), Matrix (d (evenBlockIdx p)) (d (evenBlockIdx p)) R)
    (R_reg : ∀ q : Fin (N / 2), Matrix (d (oddBlockIdx q)) (d (oddBlockIdx q)) R)
    (i : Fin N) : Matrix (d i) (d i) R :=
  match hs : redBlackEquiv N i with
  | Sum.inl p =>
    have hi : evenBlockIdx p = i := by
      change (redBlackEquiv N).symm (Sum.inl p) = i; rw [← hs, Equiv.symm_apply_apply]
    Matrix.reindex (Equiv.cast (congrArg d hi)) (Equiv.cast (congrArg d hi)) (H p)
  | Sum.inr q =>
    have hi : oddBlockIdx q = i := by
      change (redBlackEquiv N).symm (Sum.inr q) = i; rw [← hs, Equiv.symm_apply_apply]
    Matrix.reindex (Equiv.cast (congrArg d hi)) (Equiv.cast (congrArg d hi)) (-R_reg q)

theorem alternatingDiag_def {N : ℕ} {d : Fin N → Type*} {R : Type*} [Neg R]
    (H : ∀ p : Fin ((N + 1) / 2), Matrix (d (evenBlockIdx p)) (d (evenBlockIdx p)) R)
    (R_reg : ∀ q : Fin (N / 2), Matrix (d (oddBlockIdx q)) (d (oddBlockIdx q)) R)
    (i : Fin N) :
    alternatingDiag H R_reg i =
      match hs : redBlackEquiv N i with
      | Sum.inl p =>
        have hi : evenBlockIdx p = i := by
          change (redBlackEquiv N).symm (Sum.inl p) = i; rw [← hs, Equiv.symm_apply_apply]
        Matrix.reindex (Equiv.cast (congrArg d hi)) (Equiv.cast (congrArg d hi)) (H p)
      | Sum.inr q =>
        have hi : oddBlockIdx q = i := by
          change (redBlackEquiv N).symm (Sum.inr q) = i; rw [← hs, Equiv.symm_apply_apply]
        Matrix.reindex (Equiv.cast (congrArg d hi)) (Equiv.cast (congrArg d hi)) (-R_reg q) := by
  rfl

@[simp]
theorem alternatingDiag_evenBlockIdx {N : ℕ} {d : Fin N → Type*} {R : Type*} [Neg R]
    (H : ∀ p : Fin ((N + 1) / 2), Matrix (d (evenBlockIdx p)) (d (evenBlockIdx p)) R)
    (R_reg : ∀ q : Fin (N / 2), Matrix (d (oddBlockIdx q)) (d (oddBlockIdx q)) R)
    (p : Fin ((N + 1) / 2)) : alternatingDiag H R_reg (evenBlockIdx p) = H p := by
  rw [alternatingDiag_def]; split
  · rename_i p' hp'; cases Sum.inl.inj ((redBlackEquiv_evenBlockIdx p).symm.trans hp'); ext; rfl
  · rename_i q hq; exact False.elim (Sum.inl_ne_inr ((redBlackEquiv_evenBlockIdx p).symm.trans hq))

@[simp]
theorem alternatingDiag_oddBlockIdx {N : ℕ} {d : Fin N → Type*} {R : Type*} [Neg R]
    (H : ∀ p : Fin ((N + 1) / 2), Matrix (d (evenBlockIdx p)) (d (evenBlockIdx p)) R)
    (R_reg : ∀ q : Fin (N / 2), Matrix (d (oddBlockIdx q)) (d (oddBlockIdx q)) R)
    (q : Fin (N / 2)) : alternatingDiag H R_reg (oddBlockIdx q) = -R_reg q := by
  rw [alternatingDiag_def]; split
  · rename_i p hp; exact False.elim (Sum.inr_ne_inl ((redBlackEquiv_oddBlockIdx q).symm.trans hp))
  · rename_i q' hq'; cases Sum.inr.inj ((redBlackEquiv_oddBlockIdx q).symm.trans hq'); ext; rfl

/-- Block upper-bidiagonal constraint matrix $J_{\mathrm{rb}}$ appearing as the $(2,1)$ block of
the red-black-permuted multiple saddle-point matrix (Figure `\label{fig:rb_permut}`). -/
def multipleBidiagConstraint {N : ℕ} (d : Fin N → Type*) {R : Type*} [Zero R]
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R) :
    Matrix (Σ q : Fin (N / 2), d (oddBlockIdx q))
      (Σ p : Fin ((N + 1) / 2), d (evenBlockIdx p)) R :=
  Matrix.of fun ⟨q, v⟩ ⟨p, u⟩ ↦
    if h₀ : p.1 = q.1 then
      J ⟨2 * q.1, by omega⟩ v
        (cast (congrArg d (Fin.ext (by dsimp [evenBlockIdx, predBlockIdx]; omega) :
          evenBlockIdx p = predBlockIdx ⟨2 * q.1, by omega⟩)) u)
    else if h₁ : p.1 = q.1 + 1 then
      J ⟨2 * q.1 + 1, by omega⟩
        (cast (congrArg d (Fin.ext (by dsimp [evenBlockIdx, succBlockIdx]; omega) :
          evenBlockIdx p = succBlockIdx ⟨2 * q.1 + 1, by omega⟩)) u) v
    else 0

theorem multipleBidiagConstraint_def {N : ℕ} (d : Fin N → Type*) {R : Type*} [Zero R]
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R) :
    multipleBidiagConstraint d J =
      Matrix.of fun ⟨q, v⟩ ⟨p, u⟩ ↦
        if h₀ : p.1 = q.1 then
          J ⟨2 * q.1, by omega⟩ v
            (cast (congrArg d (Fin.ext (by dsimp [evenBlockIdx, predBlockIdx]; omega) :
              evenBlockIdx p = predBlockIdx ⟨2 * q.1, by omega⟩)) u)
        else if h₁ : p.1 = q.1 + 1 then
          J ⟨2 * q.1 + 1, by omega⟩
            (cast (congrArg d (Fin.ext (by dsimp [evenBlockIdx, succBlockIdx]; omega) :
              evenBlockIdx p = succBlockIdx ⟨2 * q.1 + 1, by omega⟩)) u) v
        else 0 := by rfl

@[simp]
theorem multipleBidiagConstraint_diag {N : ℕ} (d : Fin N → Type*) {R : Type*} [Zero R]
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R)
    (q : Fin (N / 2)) (v : d (oddBlockIdx q)) (u : d (evenBlockIdx ⟨q.1, by omega⟩)) :
    multipleBidiagConstraint d J ⟨q, v⟩ ⟨⟨q.1, by omega⟩, u⟩ =
      J (⟨2 * q.1, by omega⟩ : Fin (N - 1)) v u := by
  rw [multipleBidiagConstraint_def]; simp only [of_apply, ↓reduceDIte]; rfl

@[simp]
theorem multipleBidiagConstraint_superdiag {N : ℕ} (d : Fin N → Type*) {R : Type*} [Zero R]
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R)
    (q : Fin (N / 2)) (hq : q.1 + 1 < (N + 1) / 2)
    (v : d (oddBlockIdx q)) (u : d (evenBlockIdx ⟨q.1 + 1, hq⟩)) :
    multipleBidiagConstraint d J ⟨q, v⟩ ⟨⟨q.1 + 1, hq⟩, u⟩ =
      (J (⟨2 * q.1 + 1, by omega⟩ : Fin (N - 1)))ᵀ v u := by
  rw [multipleBidiagConstraint_def]
  have hne : ¬ q.1 + 1 = q.1 := by omega
  simp only [of_apply, hne, ↓reduceDIte]; rfl

/-- Entries of `multipleBidiagConstraint` strictly below the main block diagonal or above the first
block superdiagonal vanish, confirming its block upper-bidiagonal structure. -/
theorem multipleBidiagConstraint_eq_zero {N : ℕ} (d : Fin N → Type*) {R : Type*} [Zero R]
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R)
    (q : Fin (N / 2)) (p : Fin ((N + 1) / 2)) (h₀ : p.1 ≠ q.1) (h₁ : p.1 ≠ q.1 + 1)
    (v : d (oddBlockIdx q)) (u : d (evenBlockIdx p)) :
    multipleBidiagConstraint d J ⟨q, v⟩ ⟨p, u⟩ = 0 := by
  rw [multipleBidiagConstraint_def]; dsimp only [of_apply]
  split_ifs <;> first | contradiction | rfl

private lemma multipleTridiagMatrix_odd_even {N : ℕ} {d : Fin N → Type*} {R : Type*} [Zero R]
    (D : ∀ i : Fin N, Matrix (d i) (d i) R)
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R)
    (q : Fin (N / 2)) (p : Fin ((N + 1) / 2)) (v : d (oddBlockIdx q)) (u : d (evenBlockIdx p)) :
    multipleTridiagMatrix D J ⟨oddBlockIdx q, v⟩ ⟨evenBlockIdx p, u⟩ =
      multipleBidiagConstraint d J ⟨q, v⟩ ⟨p, u⟩ := by
  rcases p with ⟨pval, hpval⟩
  by_cases h₀ : pval = q.1
  · subst h₀
    exact (multipleTridiagMatrix_subdiag D J ⟨2 * q.1, by omega⟩ v u).trans
      (multipleBidiagConstraint_diag d J q v u).symm
  · by_cases h₁ : pval = q.1 + 1
    · subst h₁
      exact (multipleTridiagMatrix_superdiag D J ⟨2 * q.1 + 1, by omega⟩ v u).trans
        (multipleBidiagConstraint_superdiag d J q hpval v u).symm
    · rw [multipleTridiagMatrix_off_tridiag D J _ _ _,
        multipleBidiagConstraint_eq_zero d J q ⟨pval, hpval⟩ h₀ h₁]
      · intro h; have := congr_arg Fin.val h; dsimp [evenBlockIdx, oddBlockIdx] at this; omega
      all_goals dsimp [evenBlockIdx, oddBlockIdx]; omega

/-- Reindexing `multipleTridiagMatrix D J` along `redBlackSigmaEquiv` yields a classical $2 \times
2$ block matrix with block-diagonal $(1,1)$ and $(2,2)$ blocks and block upper-bidiagonal $(2,1)$
block `multipleBidiagConstraint d J`. -/
theorem reindex_multipleTridiagMatrix {N : ℕ} {d : Fin N → Type*} {R : Type*} [Zero R]
    (D : ∀ i : Fin N, Matrix (d i) (d i) R)
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R) :
    Matrix.reindex (redBlackSigmaEquiv d) (redBlackSigmaEquiv d) (multipleTridiagMatrix D J) =
      Matrix.fromBlocks (Matrix.blockDiagonal' fun p ↦ D (evenBlockIdx p))
        (multipleBidiagConstraint d J)ᵀ (multipleBidiagConstraint d J)
        (Matrix.blockDiagonal' fun q ↦ D (oddBlockIdx q)) := by
  ext r c
  rcases r with ⟨p, u⟩ | ⟨q, v⟩ <;> rcases c with ⟨p', u'⟩ | ⟨q', v'⟩
  · change multipleTridiagMatrix D J ⟨evenBlockIdx p, u⟩ ⟨evenBlockIdx p', u'⟩ =
      Matrix.blockDiagonal' (fun p₀ ↦ D (evenBlockIdx p₀)) ⟨p, u⟩ ⟨p', u'⟩
    by_cases hp : p = p'
    · subst hp; simp
    · rw [multipleTridiagMatrix_off_tridiag D J _ _ _, Matrix.blockDiagonal'_apply_ne _ _ _ hp]
      · intro h; apply hp; ext; have := congr_arg Fin.val h; dsimp [evenBlockIdx] at this; omega
      all_goals dsimp [evenBlockIdx]; omega
  · change multipleTridiagMatrix D J ⟨evenBlockIdx p, u⟩ ⟨oddBlockIdx q', v'⟩ =
      multipleBidiagConstraint d J ⟨q', v'⟩ ⟨p, u⟩
    have hne : evenBlockIdx p ≠ oddBlockIdx q' := fun h ↦ by
      have := congr_arg Fin.val h; dsimp [evenBlockIdx, oddBlockIdx] at this; omega
    rw [multipleTridiagMatrix_symm_of_ne D J hne, multipleTridiagMatrix_odd_even]
  · exact multipleTridiagMatrix_odd_even D J q p' v u'
  · change multipleTridiagMatrix D J ⟨oddBlockIdx q, v⟩ ⟨oddBlockIdx q', v'⟩ =
      Matrix.blockDiagonal' (fun q₀ ↦ D (oddBlockIdx q₀)) ⟨q, v⟩ ⟨q', v'⟩
    by_cases hq : q = q'
    · subst hq; simp
    · rw [multipleTridiagMatrix_off_tridiag D J _ _ _, Matrix.blockDiagonal'_apply_ne _ _ _ hq]
      · intro h; apply hq; ext; have := congr_arg Fin.val h; dsimp [oddBlockIdx] at this; omega
      all_goals dsimp [oddBlockIdx]; omega

/-- Red-black reordering of $\mathcal{T}_N$ with primal blocks `H` on even indices and `-R_reg` on
odd indices produces a classical $2 \times 2$ saddle-point matrix with `(1,1)` block `blkdiag(H)`,
`(2,2)` block `-blkdiag(R_reg)`, and block upper-bidiagonal `(2,1)` block
`multipleBidiagConstraint d J`. -/
theorem reindex_multipleTridiagMatrix_alternating {N : ℕ} {d : Fin N → Type*} {R : Type*}
    [AddGroup R] (H : ∀ p : Fin ((N + 1) / 2), Matrix (d (evenBlockIdx p)) (d (evenBlockIdx p)) R)
    (R_reg : ∀ q : Fin (N / 2), Matrix (d (oddBlockIdx q)) (d (oddBlockIdx q)) R)
    (J : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) R) :
    Matrix.reindex (redBlackSigmaEquiv d) (redBlackSigmaEquiv d)
        (multipleTridiagMatrix (alternatingDiag H R_reg) J) =
      Matrix.fromBlocks (Matrix.blockDiagonal' H) (multipleBidiagConstraint d J)ᵀ
        (multipleBidiagConstraint d J) (-Matrix.blockDiagonal' R_reg) := by
  rw [reindex_multipleTridiagMatrix]; simp [← Matrix.blockDiagonal'_neg]; rfl

/-! ### Recursive Schur Complements for $N$-Block Tridiagonal Systems (Section 4.1.2) -/

private noncomputable def multipleTridiagSchurAux {N : ℕ} {d : Fin N → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] (A : ∀ i : Fin N, Matrix (d i) (d i) ℝ)
    (B : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) ℝ) :
    (m : ℕ) → (hm : m < N) → Matrix (d ⟨m, hm⟩) (d ⟨m, hm⟩) ℝ
  | 0, hm => A ⟨0, hm⟩
  | m + 1, hm =>
    let k : Fin (N - 1) := ⟨m, Nat.lt_sub_of_add_lt hm⟩
    A (succBlockIdx k) + B k * (multipleTridiagSchurAux A B m (Nat.lt_of_succ_lt hm))⁻¹ * (B k)ᵀ

/-- Recursive Schur complements $S_0 = A_0$ and $S_{k+1} = A_{k+1} + B_k S_k^{-1} B_k^T$ of a
sign-normalized $N$-block tridiagonal saddle-point matrix (Section 4.1.2, lines 942–946). -/
noncomputable def multipleTridiagSchur {N : ℕ} {d : Fin N → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] (A : ∀ i : Fin N, Matrix (d i) (d i) ℝ)
    (B : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) ℝ)
    (i : Fin N) : Matrix (d i) (d i) ℝ :=
  multipleTridiagSchurAux A B i.1 i.2

@[simp]
theorem multipleTridiagSchur_zero {N : ℕ} {d : Fin N → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] (A : ∀ i : Fin N, Matrix (d i) (d i) ℝ)
    (B : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) ℝ) (h0 : 0 < N) :
    multipleTridiagSchur A B ⟨0, h0⟩ = A ⟨0, h0⟩ := by rfl

@[simp]
theorem multipleTridiagSchur_succ {N : ℕ} {d : Fin N → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] (A : ∀ i : Fin N, Matrix (d i) (d i) ℝ)
    (B : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) ℝ)
    (k : Fin (N - 1)) :
    multipleTridiagSchur A B (succBlockIdx k) =
      A (succBlockIdx k) + B k * (multipleTridiagSchur A B (predBlockIdx k))⁻¹ * (B k)ᵀ := by
  simp [multipleTridiagSchur, multipleTridiagSchurAux, succBlockIdx, predBlockIdx]

/-- First recursive Schur complement for $N = 3$ agrees with `tridiagSchur₁`. -/
theorem multipleTridiagSchur_fin_three_one {d : Fin 3 → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] (A : ∀ i : Fin 3, Matrix (d i) (d i) ℝ)
    (B : ∀ k : Fin 2, Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) ℝ) :
    multipleTridiagSchur A B 1 = tridiagSchur₁ (A 0) (A 1) (B 0) := by
  rw [tridiagSchur₁_def]
  exact (multipleTridiagSchur_succ A B 0).trans rfl

/-- Second recursive Schur complement for $N = 3$ agrees with `tridiagSchur₂`. -/
theorem multipleTridiagSchur_fin_three_two {d : Fin 3 → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] (A : ∀ i : Fin 3, Matrix (d i) (d i) ℝ)
    (B : ∀ k : Fin 2, Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) ℝ) :
    multipleTridiagSchur A B 2 = tridiagSchur₂ (A 0) (A 1) (A 2) (B 0) (B 1) := by
  rw [tridiagSchur₂_def, ← multipleTridiagSchur_fin_three_one]
  exact multipleTridiagSchur_succ A B 1

/-- If $A_0$ is symmetric positive definite, every subsequent $A_{k+1}$ is symmetric positive
semidefinite, and every coupling block $B_k$ has full row rank, then every recursive Schur
complement `multipleTridiagSchur A B i` is symmetric positive definite. -/
theorem posDef_multipleTridiagSchur {N : ℕ} [NeZero N] {d : Fin N → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {A : ∀ i : Fin N, Matrix (d i) (d i) ℝ}
    {B : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) ℝ}
    (hA₀ : (A 0).PosDef) (hA : ∀ k : Fin (N - 1), (A (succBlockIdx k)).PosSemidef)
    (hB : ∀ k : Fin (N - 1), (B k).HasFullRowRank) (i : Fin N) :
    (multipleTridiagSchur A B i).PosDef := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => exact hA₀
  | succ m ih =>
    let k : Fin (N - 1) := ⟨m, Nat.lt_sub_of_add_lt hm⟩
    change (multipleTridiagSchur A B (succBlockIdx k)).PosDef
    rw [multipleTridiagSchur_succ]
    exact PosDef.posSemidef_add (hA k)
      ((hB k).posDef_mul_inv_mul_transpose (ih (Nat.lt_of_succ_lt hm)))

/-- Under the hypotheses of `posDef_multipleTridiagSchur`, every recursive Schur complement
`multipleTridiagSchur A B i` is nonsingular. -/
theorem isUnit_multipleTridiagSchur {N : ℕ} [NeZero N] {d : Fin N → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {A : ∀ i : Fin N, Matrix (d i) (d i) ℝ}
    {B : ∀ k : Fin (N - 1), Matrix (d (succBlockIdx k)) (d (predBlockIdx k)) ℝ}
    (hA₀ : (A 0).PosDef) (hA : ∀ k : Fin (N - 1), (A (succBlockIdx k)).PosSemidef)
    (hB : ∀ k : Fin (N - 1), (B k).HasFullRowRank) (i : Fin N) :
    IsUnit (multipleTridiagSchur A B i) :=
  (posDef_multipleTridiagSchur hA₀ hA hB i).isUnit

end Papers.arxiv_2605_14157
