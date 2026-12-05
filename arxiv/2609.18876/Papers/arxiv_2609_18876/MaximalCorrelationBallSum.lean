module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson, "Low-Rank Masking for Single-Server
Matrix Multiplication", arXiv:2609.18876 (v1), https://arxiv.org/abs/2609.18876v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_18876.MaximalCorrelationDefs
public import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal
public import PaperLib.LinearAlgebra.RankEnumeration

import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Block Rank Reduction and Rank-Ball Character Sums (`arxiv-2609.18876`)

This module formalizes the Schur-complement block-rank reduction, the inner character sum over
rank-$r$ extensions, the character-sum upper bound $\bigl\|\sum_{M \in \mathrm{Ball}_r(0)}
\chi_H(M)\bigr\| \le q^r C_{n-1,n-1}(r)$, and the volume comparison
$q^{2r} C_{n-1,n-1}(r) \le V_{n,n}(r)$ used in Theorem 4 of Alejandro Cohen,
Rafael G. L. D'Oliveira, and Alex Sprintson,
*"Low-Rank Masking for Single-Server Matrix Multiplication"* (`arXiv:2609.18876v1`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2609_18876.rank_pos_of_ne_zero`, `Papers.arxiv_2609_18876.rank_neg_eq`:
  basic matrix rank utilities over fields.
- `Papers.arxiv_2609_18876.norm_sum_rankBall_matAddChar_le`:
  character sum bound $\bigl\|\sum_{M \in \mathrm{Ball}_r(0)} \chi_H(M)\bigr\| \le
  q^r C_{n-1,n-1}(r)$ for $H \neq 0$ and $r < n$.
- `Papers.arxiv_2609_18876.pow_two_mul_rankBallCount_le_rankBallVolume`:
  rank-ball extension lower bound $q^{2r} C_{n-1,n-1}(r) \le V_{n,n}(r)$ for $r < n$.

## Source correspondence

All labels below refer to `main.tex` (`arXiv:2609.18876v1`):
- Section 2.5, `\label{thm:rho}` (proof lines 253–254):
  `Papers.arxiv_2609_18876.norm_sum_rankBall_matAddChar_le`,
  `Papers.arxiv_2609_18876.pow_two_mul_rankBallCount_le_rankBallVolume`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_18876

@[expose] public section

open scoped BigOperators Matrix

/-! ### Section 1: Matrix Rank Helpers and Schur-Complement Block Reduction -/

section BlockRank

private lemma rank_fromBlocks_diag {m₁ m₂ n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] {F : Type*} [Field F]
    (A : Matrix m₁ n₁ F) (D : Matrix m₂ n₂ F) :
    (Matrix.fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  let M := Matrix.fromBlocks A 0 0 D
  let e : LinearMap.range M.mulVecLin ≃ₗ[F]
      (LinearMap.range A.mulVecLin × LinearMap.range D.mulVecLin) :=
    { toFun := fun w ↦
        (⟨fun i ↦ w.1 (Sum.inl i), by
          obtain ⟨v, hv⟩ := w.2
          refine ⟨v ∘ Sum.inl, ?_⟩
          ext i
          have h := congr_fun hv (Sum.inl i)
          simpa [M, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec] using h⟩,
         ⟨fun i ↦ w.1 (Sum.inr i), by
          obtain ⟨v, hv⟩ := w.2
          refine ⟨v ∘ Sum.inr, ?_⟩
          ext i
          have h := congr_fun hv (Sum.inr i)
          simpa [M, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec] using h⟩)
      invFun := fun p ↦
        ⟨Sum.elim p.1.1 p.2.1, by
          obtain ⟨x₁, hx₁⟩ := p.1.2
          obtain ⟨x₂, hx₂⟩ := p.2.2
          refine ⟨Sum.elim x₁ x₂, ?_⟩
          ext i
          rcases i with i | i
          · have h := congr_fun hx₁ i
            simpa [M, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec] using h
          · have h := congr_fun hx₂ i
            simpa [M, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec] using h⟩
      left_inv := fun w ↦ by
        ext i
        rcases i with i | i <;> rfl
      right_inv := fun p ↦ by
        ext i <;> rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [Matrix.rank, Matrix.rank, Matrix.rank, LinearEquiv.finrank_eq e, Module.finrank_prod]

/-- A matrix over a field with a nonzero entry has strictly positive rank. -/
lemma rank_pos_of_ne_zero {m n : Type*} [Fintype n] {F : Type*} [Field F]
    {M : Matrix m n F} {i₀ : m} {j₀ : n} (h : M i₀ j₀ ≠ 0) :
    0 < M.rank := by
  classical
  by_contra hr
  have hr0 : M.rank = 0 := Nat.eq_zero_of_not_pos hr
  have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
  have hmem : M.mulVec (Pi.single j₀ 1) ∈ LinearMap.range M.mulVecLin :=
    ⟨Pi.single j₀ 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hij := congr_fun hmem i₀
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.zero_apply] at hij
  exact h hij

/-- Negating a matrix over a field preserves its rank. -/
lemma rank_neg_eq {m n : Type*} [Fintype n] {F : Type*} [Field F]
    (M : Matrix m n F) : (-M).rank = M.rank := by
  have hrange : (-M).mulVecLin.range = M.mulVecLin.range := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by rw [Matrix.mulVec_neg, ← Matrix.neg_mulVec, hx]⟩,
      fun ⟨x, hx⟩ ↦ ⟨-x, by rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, hx]⟩⟩
  rw [Matrix.rank, Matrix.rank, hrange]

private def schurCore (k : ℕ) (F : Type*) [Zero F] (s : F) (b₂ c₂ : Fin k → F) :
    Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) F :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ s) (Matrix.of fun _ j ↦ b₂ j)
    (Matrix.of fun i _ ↦ c₂ i) 0

private def augMat (t k : ℕ) (F : Type*) [Zero F] [One F]
    (a : F) (b₁ c₁ : Fin t → F) (b₂ c₂ : Fin k → F) :
    Matrix (Fin 1 ⊕ (Fin t ⊕ Fin k)) (Fin 1 ⊕ (Fin t ⊕ Fin k)) F :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ a)
    (Matrix.fromCols (Matrix.of fun _ j ↦ b₁ j) (Matrix.of fun _ j ↦ b₂ j))
    (Matrix.fromRows (Matrix.of fun i _ ↦ c₁ i) (Matrix.of fun i _ ↦ c₂ i))
    (Matrix.fromBlocks (1 : Matrix (Fin t) (Fin t) F) 0 0 (0 : Matrix (Fin k) (Fin k) F))

private def swapFirstTwoEquiv (t k : ℕ) :
    Fin t ⊕ (Fin 1 ⊕ Fin k) ≃ Fin 1 ⊕ (Fin t ⊕ Fin k) where
  toFun
    | Sum.inl i => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inl j) => Sum.inl j
    | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl j => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inl i) => Sum.inl i
    | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)
  left_inv x := by rcases x with x | (x | x) <;> rfl
  right_inv x := by rcases x with x | (x | x) <;> rfl

private lemma rank_augMat {t k : ℕ} {F : Type*} [Field F]
    (a : F) (b₁ c₁ : Fin t → F) (b₂ c₂ : Fin k → F) :
    (augMat t k F a b₁ c₁ b₂ c₂).rank =
      t + (schurCore k F (a - b₁ ⬝ᵥ c₁) b₂ c₂).rank := by
  let B₁ : Matrix (Fin 1) (Fin t ⊕ Fin k) F :=
    Matrix.fromCols (Matrix.of fun _ j ↦ b₁ j) 0
  let C₁ : Matrix (Fin t ⊕ Fin k) (Fin 1) F :=
    Matrix.fromRows (Matrix.of fun i _ ↦ c₁ i) 0
  let L : Matrix (Fin 1 ⊕ (Fin t ⊕ Fin k)) (Fin 1 ⊕ (Fin t ⊕ Fin k)) F :=
    Matrix.fromBlocks 1 (-B₁) 0 1
  let Linv : Matrix (Fin 1 ⊕ (Fin t ⊕ Fin k)) (Fin 1 ⊕ (Fin t ⊕ Fin k)) F :=
    Matrix.fromBlocks 1 B₁ 0 1
  let R : Matrix (Fin 1 ⊕ (Fin t ⊕ Fin k)) (Fin 1 ⊕ (Fin t ⊕ Fin k)) F :=
    Matrix.fromBlocks 1 0 (-C₁) 1
  let Rinv : Matrix (Fin 1 ⊕ (Fin t ⊕ Fin k)) (Fin 1 ⊕ (Fin t ⊕ Fin k)) F :=
    Matrix.fromBlocks 1 0 C₁ 1
  have hL : IsUnit L := ⟨⟨L, Linv, by
    simp [L, Linv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one], by
    simp [L, Linv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]⟩, rfl⟩
  have hR : IsUnit R := ⟨⟨R, Rinv, by
    simp [R, Rinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one], by
    simp [R, Rinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]⟩, rfl⟩
  have hsub : (L * augMat t k F a b₁ c₁ b₂ c₂ * R).submatrix
      (swapFirstTwoEquiv t k) (swapFirstTwoEquiv t k) =
      Matrix.fromBlocks (1 : Matrix (Fin t) (Fin t) F) 0 0
        (schurCore k F (a - b₁ ⬝ᵥ c₁) b₂ c₂) := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [L, R, B₁, C₁, augMat, schurCore, swapFirstTwoEquiv, Matrix.fromBlocks_multiply,
        Matrix.mul_apply, dotProduct, Matrix.one_apply]
    · ring
  have hrank_eq : (augMat t k F a b₁ c₁ b₂ c₂).rank =
      ((L * augMat t k F a b₁ c₁ b₂ c₂ * R).submatrix
        (swapFirstTwoEquiv t k) (swapFirstTwoEquiv t k)).rank := by
    rw [Matrix.rank_submatrix, Matrix.rank_mul_right_of_isUnit _ hR,
      Matrix.rank_mul_left_of_isUnit hL]
  rw [hrank_eq, hsub, rank_fromBlocks_diag, Matrix.rank_one, Fintype.card_fin]

private lemma rank_schurCore {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (s : F) (b₂ c₂ : Fin k → F) :
    (schurCore k F s b₂ c₂).rank =
      if b₂ = 0 ∧ c₂ = 0 then (if s = 0 then 0 else 1)
      else if b₂ = 0 ∨ c₂ = 0 then 1
      else 2 := by
  by_cases hb : b₂ = 0 <;> by_cases hc : c₂ = 0
  · subst hb hc
    simp only [and_self, ↓reduceIte]
    by_cases hs : s = 0
    · subst hs
      have hzero : schurCore k F 0 0 0 = 0 := by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;> simp [schurCore]
      rw [hzero, Matrix.rank_zero]
      simp
    · rw [ite_eq_right hs]
      have hle : (schurCore k F s 0 0).rank ≤ 1 := by
        have hvv : schurCore k F s 0 0 =
            Matrix.vecMulVec (Sum.elim (fun _ ↦ s) 0) (Sum.elim (fun _ ↦ 1) 0) := by
          ext i j
          rcases i with i | i <;> rcases j with j | j <;>
            simp [schurCore, Matrix.vecMulVec_apply]
        rw [hvv]
        exact Matrix.rank_vecMulVec_le _ _
      have hpos : 0 < (schurCore k F s 0 0).rank :=
        rank_pos_of_ne_zero (i₀ := Sum.inl 0) (j₀ := Sum.inl 0) (by simpa [schurCore] using hs)
      omega
  · subst hb
    have hnot : ¬ (0 = (0 : Fin k → F) ∧ c₂ = 0) := fun h ↦ hc h.2
    have hor : (0 = (0 : Fin k → F) ∨ c₂ = 0) := Or.inl rfl
    rw [ite_eq_right hnot, ite_eq_left hor]
    have hle : (schurCore k F s 0 c₂).rank ≤ 1 := by
      have hvv : schurCore k F s 0 c₂ =
          Matrix.vecMulVec (Sum.elim (fun _ ↦ s) c₂) (Sum.elim (fun _ ↦ 1) 0) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [schurCore, Matrix.vecMulVec_apply]
      rw [hvv]
      exact Matrix.rank_vecMulVec_le _ _
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
    have hpos : 0 < (schurCore k F s 0 c₂).rank :=
      rank_pos_of_ne_zero (i₀ := Sum.inr i₀) (j₀ := Sum.inl 0) (by simpa [schurCore] using hi₀)
    omega
  · subst hc
    have hnot : ¬ (b₂ = 0 ∧ (0 : Fin k → F) = 0) := fun h ↦ hb h.1
    have hor : (b₂ = 0 ∨ (0 : Fin k → F) = 0) := Or.inr rfl
    rw [ite_eq_right hnot, ite_eq_left hor]
    have hle : (schurCore k F s b₂ 0).rank ≤ 1 := by
      have hvv : schurCore k F s b₂ 0 =
          Matrix.vecMulVec (Sum.elim (fun _ ↦ 1) 0) (Sum.elim (fun _ ↦ s) b₂) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [schurCore, Matrix.vecMulVec_apply]
      rw [hvv]
      exact Matrix.rank_vecMulVec_le _ _
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb
    have hpos : 0 < (schurCore k F s b₂ 0).rank :=
      rank_pos_of_ne_zero (i₀ := Sum.inl 0) (j₀ := Sum.inr j₀) (by simpa [schurCore] using hj₀)
    omega
  · have hand : ¬ (b₂ = 0 ∧ c₂ = 0) := fun h ↦ hb h.1
    have hor : ¬ (b₂ = 0 ∨ c₂ = 0) := fun h ↦ h.elim hb hc
    rw [ite_eq_right hand, ite_eq_right hor]
    have hle : (schurCore k F s b₂ c₂).rank ≤ 2 := by
      have hrank_add : ∀ A B : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) F,
          (A + B).rank ≤ A.rank + B.rank := fun A B ↦ by
        rw [Matrix.rank, Matrix.rank, Matrix.rank]
        have hsub : LinearMap.range (A + B).mulVecLin ≤
            LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
          rintro y ⟨x, rfl⟩
          rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
          exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
        exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
      have hsum : schurCore k F s b₂ c₂ =
          Matrix.vecMulVec (Sum.elim (fun _ ↦ 1) 0) (Sum.elim (fun _ ↦ s) b₂) +
            Matrix.vecMulVec (Sum.elim 0 c₂) (Sum.elim (fun _ ↦ 1) 0) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [schurCore, Matrix.vecMulVec_apply]
      rw [hsum]
      exact (hrank_add _ _).trans
        (Nat.add_le_add (Matrix.rank_vecMulVec_le _ _) (Matrix.rank_vecMulVec_le _ _))
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb
    let rIdx : Fin 2 → Fin 1 ⊕ Fin k := ![Sum.inl 0, Sum.inr i₀]
    let cIdx : Fin 2 → Fin 1 ⊕ Fin k := ![Sum.inl 0, Sum.inr j₀]
    have hdet : ((schurCore k F s b₂ c₂).submatrix rIdx cIdx).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [rIdx, cIdx, schurCore, mul_ne_zero hj₀ hi₀]
    have h2 : 2 ≤ (schurCore k F s b₂ c₂).rank := by
      have hr2 := Matrix.rank_of_det_ne_zero hdet
      rw [Fintype.card_fin] at hr2
      rw [← hr2]
      exact Matrix.rank_submatrix_le _ _ _
    omega

private def blockMatrixEquiv (m n : ℕ) (h : 1 + m = n) (F : Type*) :
    Matrix (Fin n) (Fin n) F ≃
      F × Matrix (Fin 1) (Fin m) F × Matrix (Fin m) (Fin 1) F × Matrix (Fin m) (Fin m) F :=
  let e := finSumFinEquiv.trans (finCongr h)
  { toFun := fun M ↦
      (M (e (Sum.inl 0)) (e (Sum.inl 0)),
       Matrix.of fun i j ↦ M (e (Sum.inl i)) (e (Sum.inr j)),
       Matrix.of fun i j ↦ M (e (Sum.inr i)) (e (Sum.inl j)),
       Matrix.of fun i j ↦ M (e (Sum.inr i)) (e (Sum.inr j)))
    invFun := fun p ↦
      (Matrix.fromBlocks (Matrix.of fun _ _ ↦ p.1) p.2.1 p.2.2.1 p.2.2.2).submatrix
        e.symm e.symm
    left_inv := fun M ↦ by
      ext i j
      rw [← e.apply_symm_apply i, ← e.apply_symm_apply j]
      rcases e.symm i with i' | i' <;> rcases e.symm j with j' | j'
      · rw [Fin.eq_zero i', Fin.eq_zero j']
        simp
      · simp
      · simp
      · simp
    right_inv := fun ⟨a, B, C, D⟩ ↦ by
      ext i j <;> simp }

private lemma rank_blockMatrixEquiv_symm {m n : ℕ} (h : 1 + m = n) (F : Type*) [Field F]
    (a : F) (B : Matrix (Fin 1) (Fin m) F) (C : Matrix (Fin m) (Fin 1) F)
    (D : Matrix (Fin m) (Fin m) F) :
    ((blockMatrixEquiv m n h F).symm (a, B, C, D)).rank =
      (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) B C D).rank := by
  exact Matrix.rank_submatrix _ _ _

private lemma matAddChar_rankNormalForm_blockMatrixEquiv {m n k : ℕ} (h : 1 + m = n) (hk : 1 ≤ k)
    {F : Type*} [Field F] (ψ : AddChar F ℂ)
    (a : F) (B : Matrix (Fin 1) (Fin m) F) (C : Matrix (Fin m) (Fin 1) F)
    (D : Matrix (Fin m) (Fin m) F) :
    matAddChar ψ (Matrix.rankNormalForm F n n k)
        ((blockMatrixEquiv m n h F).symm (a, B, C, D)) =
      ψ a * matAddChar ψ (Matrix.rankNormalForm F m m (k - 1)) D := by
  let e := finSumFinEquiv.trans (finCongr h)
  rw [matAddChar_def, matAddChar_def, ← ψ.map_add_eq_mul]
  congr 1
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
      Matrix.rankNormalForm F n n k i j *
        ((blockMatrixEquiv m n h F).symm (a, B, C, D)) i j) =
      ∑ i : Fin 1 ⊕ Fin m, ∑ j : Fin 1 ⊕ Fin m,
        Matrix.rankNormalForm F n n k (e i) (e j) *
          Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) B C D i j := by
    refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
    refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
    simp [blockMatrixEquiv, e]
  have h11 : (∑ i : Fin 1, ∑ j : Fin 1,
      Matrix.rankNormalForm F n n k (e (Sum.inl i)) (e (Sum.inl j)) *
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) B C D (Sum.inl i) (Sum.inl j)) = a := by
    have hlt : (e (Sum.inl 0)).1 < k := Nat.lt_of_lt_of_le (by simp [e]) hk
    simp [Matrix.rankNormalForm_apply, hlt]
  have h12 : (∑ i : Fin 1, ∑ j : Fin m,
      Matrix.rankNormalForm F n n k (e (Sum.inl i)) (e (Sum.inr j)) *
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) B C D (Sum.inl i) (Sum.inr j)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (e (Sum.inl i)).1 ≠ (e (Sum.inr j)).1 := by
      simp [e]
      omega
    simp [Matrix.rankNormalForm_apply, hne]
  have h21 : (∑ i : Fin m, ∑ j : Fin 1,
      Matrix.rankNormalForm F n n k (e (Sum.inr i)) (e (Sum.inl j)) *
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) B C D (Sum.inr i) (Sum.inl j)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (e (Sum.inr i)).1 ≠ (e (Sum.inl j)).1 := by
      simp [e]
    simp [Matrix.rankNormalForm_apply, hne]
  have h22 : (∑ i : Fin m, ∑ j : Fin m,
      Matrix.rankNormalForm F n n k (e (Sum.inr i)) (e (Sum.inr j)) *
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) B C D (Sum.inr i) (Sum.inr j)) =
      ∑ i : Fin m, ∑ j : Fin m, Matrix.rankNormalForm F m m (k - 1) i j * D i j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : ((e (Sum.inr i)).1 = (e (Sum.inr j)).1 ∧ (e (Sum.inr i)).1 < k) ↔
        (i.1 = j.1 ∧ i.1 < k - 1) := by
      simp [e]
      omega
    simp only [Matrix.rankNormalForm_apply, hiff]
    rfl
  rw [hsum, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [h11, h12, h21, h22]
  ring

private lemma rank_fromBlocks_reduce {m t k : ℕ} (htk : t + k = m) {F : Type*} [Field F]
    {D P Q : Matrix (Fin m) (Fin m) F} (hP : IsUnit P) (hQ : IsUnit Q)
    (hPDQ : P * D * Q = Matrix.rankNormalForm F m m t)
    (a : F) (B : Matrix (Fin 1) (Fin m) F) (C : Matrix (Fin m) (Fin 1) F) :
    let e := finSumFinEquiv.trans (finCongr htk)
    let b₁ : Fin t → F := fun j ↦ (B * Q) 0 (e (Sum.inl j))
    let b₂ : Fin k → F := fun j ↦ (B * Q) 0 (e (Sum.inr j))
    let c₁ : Fin t → F := fun i ↦ (P * C) (e (Sum.inl i)) 0
    let c₂ : Fin k → F := fun i ↦ (P * C) (e (Sum.inr i)) 0
    (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) B C D).rank =
      t + (schurCore k F (a - b₁ ⬝ᵥ c₁) b₂ c₂).rank := by
  intro e b₁ b₂ c₁ c₂
  obtain ⟨uP, rfl⟩ := hP
  obtain ⟨uQ, rfl⟩ := hQ
  let Ptilde : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) F := Matrix.fromBlocks 1 0 0 uP.val
  let PtildeInv : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) F := Matrix.fromBlocks 1 0 0 uP⁻¹.val
  let Qtilde : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) F := Matrix.fromBlocks 1 0 0 uQ.val
  let QtildeInv : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) F := Matrix.fromBlocks 1 0 0 uQ⁻¹.val
  have hPtilde : IsUnit Ptilde := ⟨⟨Ptilde, PtildeInv, by
    simp [Ptilde, PtildeInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one], by
    simp [Ptilde, PtildeInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]⟩, rfl⟩
  have hQtilde : IsUnit Qtilde := ⟨⟨Qtilde, QtildeInv, by
    simp [Qtilde, QtildeInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one], by
    simp [Qtilde, QtildeInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]⟩, rfl⟩
  have hmul : Ptilde * Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) B C D * Qtilde =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) (B * uQ.val) (uP.val * C)
        (Matrix.rankNormalForm F m m t) := by
    simp [Ptilde, Qtilde, Matrix.fromBlocks_multiply, hPDQ]
  let eSum : Fin 1 ⊕ (Fin t ⊕ Fin k) ≃ Fin 1 ⊕ Fin m :=
    Equiv.sumCongr (Equiv.refl (Fin 1)) e
  have hsub : (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) (B * uQ.val) (uP.val * C)
      (Matrix.rankNormalForm F m m t)).submatrix eSum eSum =
      augMat t k F a b₁ c₁ b₂ c₂ := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j)
    · simp [eSum, augMat]
    · rw [Fin.eq_zero i]
      simp [eSum, augMat, b₁]
    · rw [Fin.eq_zero i]
      simp [eSum, augMat, b₂]
    · rw [Fin.eq_zero j]
      simp [eSum, augMat, c₁]
    · have hiff : ((e (Sum.inl i)).1 = (e (Sum.inl j)).1 ∧ (e (Sum.inl i)).1 < t) ↔
          i = j := by
        simp [e, Fin.ext_iff, i.isLt]
      simp [eSum, augMat, Matrix.rankNormalForm_apply, Matrix.one_apply, hiff]
    · have hne : (e (Sum.inl i)).1 ≠ (e (Sum.inr j)).1 := by
        simp [e]
        omega
      simp [eSum, augMat, Matrix.rankNormalForm_apply, hne]
    · rw [Fin.eq_zero j]
      simp [eSum, augMat, c₂]
    · have hne : (e (Sum.inr i)).1 ≠ (e (Sum.inl j)).1 := by
        simp [e]
        omega
      simp [eSum, augMat, Matrix.rankNormalForm_apply, hne]
    · have hnot : ¬ ((e (Sum.inr i)).1 < t) := by
        simp [e]
      simp [eSum, augMat, Matrix.rankNormalForm_apply, hnot]
  rw [← Matrix.rank_mul_left_of_isUnit hPtilde, ← Matrix.rank_mul_right_of_isUnit _ hQtilde,
    hmul, ← Matrix.rank_submatrix _ eSum eSum, hsub, rank_augMat]

private lemma innerBallCharSum_eq (m r : ℕ) {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (D : Matrix (Fin m) (Fin m) F) :
    (∑ B : Matrix (Fin 1) (Fin m) F, ∑ C : Matrix (Fin m) (Fin 1) F, ∑ a : F,
      (by
        classical
        exact if (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) B C D).rank ≤ r then ψ a else 0)) =
      (by
        classical
        exact if D.rank = r then (Fintype.card F : ℂ) ^ r else 0) := by
  classical
  by_cases hDr : D.rank ≤ r
  · obtain ⟨P, Q, hP, hQ, hPDQ⟩ := Matrix.exists_isUnit_mul_mul_eq_rankNormalForm D
    obtain ⟨uP, rfl⟩ := hP
    obtain ⟨uQ, rfl⟩ := hQ
    have htm : D.rank ≤ m := D.rank_le_height
    generalize ht : D.rank = t at hDr hPDQ htm ⊢
    generalize hk : m - t = k
    have htk : t + k = m := by
      rw [← hk]
      exact Nat.add_sub_cancel' htm
    clear hk
    let e := finSumFinEquiv.trans (finCongr htk)
    let bcEquiv : (Matrix (Fin 1) (Fin m) F × Matrix (Fin m) (Fin 1) F) ≃
        ((Fin t → F) × (Fin k → F)) × ((Fin t → F) × (Fin k → F)) :=
      { toFun := fun ⟨B, C⟩ ↦
          ((fun j ↦ (B * uQ.val) 0 (e (Sum.inl j)), fun j ↦ (B * uQ.val) 0 (e (Sum.inr j))),
           (fun i ↦ (uP.val * C) (e (Sum.inl i)) 0, fun i ↦ (uP.val * C) (e (Sum.inr i)) 0))
        invFun := fun ⟨⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩ ↦
          ((Matrix.of fun _ j ↦ Sum.elim b₁ b₂ (e.symm j)) * uQ⁻¹.val,
           uP⁻¹.val * (Matrix.of fun i _ ↦ Sum.elim c₁ c₂ (e.symm i)))
        left_inv := fun ⟨B, C⟩ ↦ by
          have hB_id : (Matrix.of fun (_ : Fin 1) (j : Fin m) ↦
              Sum.elim (fun j' ↦ (B * uQ.val) 0 (e (Sum.inl j')))
                (fun j' ↦ (B * uQ.val) 0 (e (Sum.inr j'))) (e.symm j)) = B * uQ.val := by
            ext i j
            rw [Fin.eq_zero i]
            have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
            conv_rhs => rw [hj]
            rcases hj' : e.symm j with j' | j'
            · simp [hj']
            · simp [hj']
          have hC_id : (Matrix.of fun (i : Fin m) (_ : Fin 1) ↦
              Sum.elim (fun i' ↦ (uP.val * C) (e (Sum.inl i')) 0)
                (fun i' ↦ (uP.val * C) (e (Sum.inr i')) 0) (e.symm i)) = uP.val * C := by
            ext i j
            rw [Fin.eq_zero j]
            have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
            conv_rhs => rw [hi]
            rcases hi' : e.symm i with i' | i'
            · simp [hi']
            · simp [hi']
          ext i j
          · change ((Matrix.of fun (_ : Fin 1) (j : Fin m) ↦
                Sum.elim (fun j' ↦ (B * uQ.val) 0 (e (Sum.inl j')))
                  (fun j' ↦ (B * uQ.val) 0 (e (Sum.inr j'))) (e.symm j)) * uQ⁻¹.val) i j =
              B i j
            rw [hB_id, Matrix.mul_assoc]
            simp
          · change (uP⁻¹.val * (Matrix.of fun (i : Fin m) (_ : Fin 1) ↦
                Sum.elim (fun i' ↦ (uP.val * C) (e (Sum.inl i')) 0)
                  (fun i' ↦ (uP.val * C) (e (Sum.inr i')) 0) (e.symm i))) i j =
              C i j
            rw [hC_id, ← Matrix.mul_assoc]
            simp
        right_inv := fun ⟨⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩ ↦ by
          ext i <;> simp }
    have hsum_bc : (∑ B : Matrix (Fin 1) (Fin m) F, ∑ C : Matrix (Fin m) (Fin 1) F, ∑ a : F,
        if (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) B C D).rank ≤ r then ψ a else 0) =
        ∑ b₁ : Fin t → F, ∑ b₂ : Fin k → F, ∑ c₁ : Fin t → F, ∑ c₂ : Fin k → F, ∑ a : F,
          if t + (schurCore k F (a - b₁ ⬝ᵥ c₁) b₂ c₂).rank ≤ r then ψ a else 0 := by
      rw [← Fintype.sum_prod_type (f := fun p : Matrix (Fin 1) (Fin m) F ×
          Matrix (Fin m) (Fin 1) F ↦ ∑ a : F,
            if (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) p.1 p.2 D).rank ≤ r
              then ψ a else 0)]
      have hterm : ∀ p : Matrix (Fin 1) (Fin m) F × Matrix (Fin m) (Fin 1) F,
          (∑ a : F, if (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) p.1 p.2 D).rank ≤ r
            then ψ a else 0) =
          ∑ a : F, if t + (schurCore k F (a - (bcEquiv p).1.1 ⬝ᵥ (bcEquiv p).2.1)
            (bcEquiv p).1.2 (bcEquiv p).2.2).rank ≤ r then ψ a else 0 := fun ⟨B, C⟩ ↦ by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [rank_fromBlocks_reduce htk uP.isUnit uQ.isUnit hPDQ a B C]
        rfl
      simp_rw [hterm]
      rw [Fintype.sum_equiv bcEquiv _
        (fun q : ((Fin t → F) × (Fin k → F)) × ((Fin t → F) × (Fin k → F)) ↦
          ∑ a : F, if t + (schurCore k F (a - q.1.1 ⬝ᵥ q.2.1) q.1.2 q.2.2).rank ≤ r
            then ψ a else 0)
        (fun _ ↦ rfl)]
      simp only [Fintype.sum_prod_type]
    rw [hsum_bc]
    by_cases htr : t = r
    · subst htr
      simp only [↓reduceIte]
      have hiff : ∀ (b₁ : Fin t → F) (b₂ : Fin k → F) (c₁ : Fin t → F) (c₂ : Fin k → F) (a : F),
          (t + (schurCore k F (a - b₁ ⬝ᵥ c₁) b₂ c₂).rank ≤ t) ↔
            (b₂ = 0 ∧ c₂ = 0 ∧ a = b₁ ⬝ᵥ c₁) := fun b₁ b₂ c₁ c₂ a ↦ by
        have hle0 : (t + (schurCore k F (a - b₁ ⬝ᵥ c₁) b₂ c₂).rank ≤ t) ↔
            (schurCore k F (a - b₁ ⬝ᵥ c₁) b₂ c₂).rank = 0 := by omega
        rw [hle0, rank_schurCore]
        by_cases hb : b₂ = 0 <;> by_cases hc : c₂ = 0 <;> by_cases ha : a = b₁ ⬝ᵥ c₁ <;>
          simp [hb, hc, ha, sub_eq_zero]
      simp_rw [hiff]
      have hcollapse : ∀ (b₁ : Fin t → F) (b₂ : Fin k → F) (c₁ : Fin t → F) (c₂ : Fin k → F),
          (∑ a : F, if b₂ = 0 ∧ c₂ = 0 ∧ a = b₁ ⬝ᵥ c₁ then ψ a else 0) =
            if b₂ = 0 ∧ c₂ = 0 then ψ (b₁ ⬝ᵥ c₁) else 0 := fun b₁ b₂ c₁ c₂ ↦ by
        by_cases hbc : b₂ = 0 ∧ c₂ = 0
        · simp [hbc]
        · have hfalse : ∀ a : F, ¬ (b₂ = 0 ∧ c₂ = 0 ∧ a = b₁ ⬝ᵥ c₁) :=
            fun a h ↦ hbc ⟨h.1, h.2.1⟩
          simp [hfalse, hbc]
      simp_rw [hcollapse]
      have hinner_zero : ∀ z : ℂ,
          (∑ b₂ : Fin k → F, ∑ c₂ : Fin k → F, if b₂ = 0 ∧ c₂ = 0 then z else 0) = z := by
        intro z
        simp only [ite_and]
        rw [Finset.sum_eq_single (0 : Fin k → F) (fun b _ hb ↦ by simp [hb])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        rw [Finset.sum_eq_single (0 : Fin k → F) (fun c _ hc ↦ by simp [hc])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp
      have hsum_c : (∑ b₁ : Fin t → F, ∑ b₂ : Fin k → F, ∑ c₁ : Fin t → F, ∑ c₂ : Fin k → F,
          if b₂ = 0 ∧ c₂ = 0 then ψ (b₁ ⬝ᵥ c₁) else 0) =
          ∑ b₁ : Fin t → F, ∑ c₁ : Fin t → F, ψ (b₁ ⬝ᵥ c₁) := by
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
        exact hinner_zero (ψ (b₁ ⬝ᵥ c₁))
      rw [hsum_c]
      have hdot_sum : ∀ b₁ : Fin t → F,
          (∑ c₁ : Fin t → F, ψ (b₁ ⬝ᵥ c₁)) =
            if b₁ = 0 then (Fintype.card F : ℂ) ^ t else 0 := fun b₁ ↦ by
        simpa [Fintype.card_fin] using
          AddChar.sum_apply_dotProduct (AddChar.IsPrimitive.of_ne_one hψ) b₁
      simp_rw [hdot_sum]
      simp
    · rw [ite_eq_right htr]
      have hlt : t + 1 ≤ r := Nat.lt_of_le_of_ne hDr htr
      have hpsi_sum : ∑ a : F, ψ a = 0 := by
        have hne0 : ψ ≠ 0 := by rwa [← AddChar.one_eq_zero]
        exact AddChar.sum_eq_zero_iff_ne_zero.mpr hne0
      refine Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦
        Finset.sum_eq_zero fun c₁ _ ↦ Finset.sum_eq_zero fun c₂ _ ↦ ?_
      by_cases hb : b₂ = 0 <;> by_cases hc : c₂ = 0
      · have htrue : ∀ a : F, t + (schurCore k F (a - b₁ ⬝ᵥ c₁) b₂ c₂).rank ≤ r := fun a ↦ by
          rw [rank_schurCore]
          by_cases hs : a - b₁ ⬝ᵥ c₁ = 0
          · simp [hb, hc, hs]; omega
          · simp [hb, hc, hs]; omega
        simp [htrue, hpsi_sum]
      · have htrue : ∀ a : F, t + (schurCore k F (a - b₁ ⬝ᵥ c₁) b₂ c₂).rank ≤ r := fun a ↦ by
          rw [rank_schurCore]
          simp [hb, hc]
          omega
        simp [htrue, hpsi_sum]
      · have htrue : ∀ a : F, t + (schurCore k F (a - b₁ ⬝ᵥ c₁) b₂ c₂).rank ≤ r := fun a ↦ by
          rw [rank_schurCore]
          simp [hb, hc]
          omega
        simp [htrue, hpsi_sum]
      · by_cases ht2 : t + 2 ≤ r
        · have htrue : ∀ a : F, t + (schurCore k F (a - b₁ ⬝ᵥ c₁) b₂ c₂).rank ≤ r := fun a ↦ by
            rw [rank_schurCore]
            simp [hb, hc]
            omega
          simp [htrue, hpsi_sum]
        · have hfalse : ∀ a : F, ¬ (t + (schurCore k F (a - b₁ ⬝ᵥ c₁) b₂ c₂).rank ≤ r) :=
            fun a ↦ by
              rw [rank_schurCore]
              simp [hb, hc]
              omega
          simp [hfalse]
  · have hne : D.rank ≠ r := fun h ↦ hDr (le_of_eq h)
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun B _ ↦ Finset.sum_eq_zero fun C _ ↦
      Finset.sum_eq_zero fun a _ ↦ ?_
    have hle : D.rank ≤ (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) B C D).rank := by
      have hsub : D = (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) B C D).submatrix
          Sum.inr Sum.inr := by
        ext i j
        rfl
      rw [hsub]
      exact Matrix.rank_submatrix_le _ _ _
    have hnot : ¬ ((Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) B C D).rank ≤ r) :=
      fun h ↦ hDr (hle.trans h)
    simp [hnot]

/-- Rank-ball character sum bound: for $H \neq 0$ and $r < n$,
$\bigl\|\sum_{M \in \mathrm{Ball}_r(0)} \chi_H(M)\bigr\| \le q^r C_{n-1, n-1}(r)$. -/
lemma norm_sum_rankBall_matAddChar_le {n r : ℕ} (hrn : r < n)
    {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    {H : Matrix (Fin n) (Fin n) F} (hH : H ≠ 0) :
    ‖∑ M ∈ rankBall n n F r 0, matAddChar ψ H M‖ ≤
      (Fintype.card F : ℝ) ^ r * (rankBallCount (n - 1) (n - 1) F r : ℝ) := by
  classical
  let k := H.rank
  have hk_pos : 1 ≤ k := by
    obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀, H i₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hH (Matrix.ext h)
    exact rank_pos_of_ne_zero hij
  obtain ⟨X, Y, hX, hY, hXHY⟩ := Matrix.exists_isUnit_mul_mul_eq_rankNormalForm H
  obtain ⟨uX, rfl⟩ := hX
  obtain ⟨uY, rfl⟩ := hY
  have hH_eq : H = uX⁻¹.val * Matrix.rankNormalForm F n n k * uY⁻¹.val := by
    calc H = uX⁻¹.val * (uX.val * H * uY.val) * uY⁻¹.val := by
          simp [Matrix.mul_assoc]
      _ = uX⁻¹.val * Matrix.rankNormalForm F n n k * uY⁻¹.val := by
          rw [hXHY]
  let φ : Matrix (Fin n) (Fin n) F ≃ Matrix (Fin n) (Fin n) F :=
    { toFun := fun M ↦ uX⁻¹.valᵀ * M * uY⁻¹.valᵀ
      invFun := fun M ↦ uX.valᵀ * M * uY.valᵀ
      left_inv := fun M ↦ by
        calc uX.valᵀ * (uX⁻¹.valᵀ * M * uY⁻¹.valᵀ) * uY.valᵀ
            = (uX⁻¹.val * uX.val)ᵀ * M * (uY.val * uY⁻¹.val)ᵀ := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = M := by simp
      right_inv := fun M ↦ by
        calc uX⁻¹.valᵀ * (uX.valᵀ * M * uY.valᵀ) * uY⁻¹.valᵀ
            = (uX.val * uX⁻¹.val)ᵀ * M * (uY⁻¹.val * uY.val)ᵀ := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = M := by simp }
  have hφ_rank : ∀ M, (φ M).rank = M.rank := fun M ↦ by
    have huX' : IsUnit uX⁻¹.valᵀ := ⟨⟨uX⁻¹.valᵀ, uX.valᵀ, by
      rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one], by
      rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩, rfl⟩
    have huY' : IsUnit uY⁻¹.valᵀ := ⟨⟨uY⁻¹.valᵀ, uY.valᵀ, by
      rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one], by
      rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩, rfl⟩
    change (uX⁻¹.valᵀ * M * uY⁻¹.valᵀ).rank = M.rank
    rw [Matrix.rank_mul_right_of_isUnit _ huY', Matrix.rank_mul_left_of_isUnit huX']
  have hchar_φ : ∀ M, matAddChar ψ H M = matAddChar ψ (Matrix.rankNormalForm F n n k) (φ M) :=
    fun M ↦ by
      change matAddChar ψ H M =
        matAddChar ψ (Matrix.rankNormalForm F n n k) (uX⁻¹.valᵀ * M * uY⁻¹.valᵀ)
      rw [hH_eq, matAddChar_comm, Matrix.mul_assoc, matAddChar_mul_left, matAddChar_mul_right,
        matAddChar_comm]
  have hsum_nf : (∑ M ∈ rankBall n n F r 0, matAddChar ψ H M) =
      ∑ M ∈ rankBall n n F r 0, matAddChar ψ (Matrix.rankNormalForm F n n k) M := by
    simp_rw [rankBall_def, Finset.sum_filter]
    refine Fintype.sum_equiv φ _ _ fun M ↦ ?_
    have hrk : (0 - M).rank = (0 - φ M).rank := by
      rw [zero_sub, zero_sub, rank_neg_eq, rank_neg_eq, hφ_rank M]
    simp only [hrk, hchar_φ M]
  let m := n - 1
  have h1m : 1 + m = n := by omega
  let eBlk := blockMatrixEquiv m n h1m F
  let e4 : (F × Matrix (Fin 1) (Fin m) F × Matrix (Fin m) (Fin 1) F × Matrix (Fin m) (Fin m) F) ≃
      (Matrix (Fin m) (Fin m) F × Matrix (Fin 1) (Fin m) F × Matrix (Fin m) (Fin 1) F × F) :=
    { toFun := fun q ↦ (q.2.2.2, q.2.1, q.2.2.1, q.1)
      invFun := fun q ↦ (q.2.2.2, q.2.1, q.2.2.1, q.1)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  have hsum_blk : (∑ M ∈ rankBall n n F r 0, matAddChar ψ (Matrix.rankNormalForm F n n k) M) =
      ∑ D : Matrix (Fin m) (Fin m) F,
        matAddChar ψ (Matrix.rankNormalForm F m m (k - 1)) D *
          ∑ B : Matrix (Fin 1) (Fin m) F, ∑ C : Matrix (Fin m) (Fin 1) F, ∑ a : F,
            if (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) B C D).rank ≤ r then ψ a else 0 := by
    rw [rankBall_def, Finset.sum_filter]
    rw [Fintype.sum_equiv (eBlk.trans e4) _
      (fun q : Matrix (Fin m) (Fin m) F × Matrix (Fin 1) (Fin m) F ×
          Matrix (Fin m) (Fin 1) F × F ↦
        if (Matrix.fromBlocks (Matrix.of fun _ _ ↦ q.2.2.2) q.2.1 q.2.2.1 q.1).rank ≤ r
        then matAddChar ψ (Matrix.rankNormalForm F m m (k - 1)) q.1 * ψ q.2.2.2
        else 0)
      (fun M ↦ ?_)]
    · have hite_mul : ∀ (P : Prop) [Decidable P] (x y : ℂ),
          (if P then y * x else 0) = y * (if P then x else 0) := fun P _ x y ↦ by
        split_ifs <;> ring
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact hite_mul _ _ _
    · rcases hblk : eBlk M with ⟨a, B, C, D⟩
      have hM : M = eBlk.symm (a, B, C, D) := by
        rw [← hblk, eBlk.symm_apply_apply]
      have hcomp : (eBlk.trans e4) M = (D, B, C, a) := by
        simp [e4, hblk]
      rw [hcomp, hM, zero_sub, rank_neg_eq, rank_blockMatrixEquiv_symm,
        matAddChar_rankNormalForm_blockMatrixEquiv h1m hk_pos, mul_comm]
  have hinner : ∀ D : Matrix (Fin m) (Fin m) F,
      (∑ B : Matrix (Fin 1) (Fin m) F, ∑ C : Matrix (Fin m) (Fin 1) F, ∑ a : F,
        if (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) B C D).rank ≤ r then ψ a else 0) =
        if D.rank = r then (Fintype.card F : ℂ) ^ r else 0 :=
    fun D ↦ innerBallCharSum_eq m r ψ hψ D
  rw [hsum_nf, hsum_blk]
  simp_rw [hinner]
  have hfactor : (∑ D : Matrix (Fin m) (Fin m) F,
      matAddChar ψ (Matrix.rankNormalForm F m m (k - 1)) D *
        if D.rank = r then (Fintype.card F : ℂ) ^ r else 0) =
      (Fintype.card F : ℂ) ^ r *
        ∑ D ∈ Matrix.rankFinset (Fin m) (Fin m) F r,
          matAddChar ψ (Matrix.rankNormalForm F m m (k - 1)) D := by
    rw [Matrix.rankFinset_def, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    split_ifs <;> ring
  rw [hfactor, norm_mul, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∑ D ∈ Matrix.rankFinset (Fin m) (Fin m) F r,
          matAddChar ψ (Matrix.rankNormalForm F m m (k - 1)) D‖
      ≤ ∑ D ∈ Matrix.rankFinset (Fin m) (Fin m) F r,
          ‖matAddChar ψ (Matrix.rankNormalForm F m m (k - 1)) D‖ := norm_sum_le _ _
    _ = ∑ _ ∈ Matrix.rankFinset (Fin m) (Fin m) F r, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun D _ ↦ norm_matAddChar ψ _ D
    _ = (rankBallCount m m F r : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, rankBallCount_def]

/-- Extension counting lower bound: for $r < n$, each rank-$r$ $(n-1) \times (n-1)$ block admits
$q^{2r}$ distinct rank-$r$ extensions in $F^{n \times n}$, giving $q^{2r} C_{n-1,n-1}(r) \le
V_{n,n}(r)$. -/
lemma pow_two_mul_rankBallCount_le_rankBallVolume {n r : ℕ} (hrn : r < n)
    (F : Type*) [Field F] [Fintype F] :
    (Fintype.card F) ^ (2 * r) * rankBallCount (n - 1) (n - 1) F r ≤ rankBallVolume n n F r := by
  classical
  let m := n - 1
  have h1m : 1 + m = n := by omega
  have hrm : r ≤ m := by omega
  let k := m - r
  have hrk : r + k = m := Nat.add_sub_cancel' hrm
  let e := finSumFinEquiv.trans (finCongr hrk)
  let eBlk := blockMatrixEquiv m n h1m F
  let Pof : Matrix (Fin m) (Fin m) F → Matrix (Fin m) (Fin m) F := fun D ↦
    (Matrix.exists_isUnit_mul_mul_eq_rankNormalForm D).choose
  let Qof : Matrix (Fin m) (Fin m) F → Matrix (Fin m) (Fin m) F := fun D ↦
    (Matrix.exists_isUnit_mul_mul_eq_rankNormalForm D).choose_spec.choose
  have hPof : ∀ D, IsUnit (Pof D) := fun D ↦
    (Matrix.exists_isUnit_mul_mul_eq_rankNormalForm D).choose_spec.choose_spec.1
  have hQof : ∀ D, IsUnit (Qof D) := fun D ↦
    (Matrix.exists_isUnit_mul_mul_eq_rankNormalForm D).choose_spec.choose_spec.2.1
  have hPQof : ∀ D, Pof D * D * Qof D = Matrix.rankNormalForm F m m D.rank := fun D ↦
    (Matrix.exists_isUnit_mul_mul_eq_rankNormalForm D).choose_spec.choose_spec.2.2
  let mkMat : Matrix (Fin m) (Fin m) F → (Fin r → F) → (Fin r → F) →
      Matrix (Fin n) (Fin n) F := fun D b₁ c₁ ↦
    let uP := (hPof D).unit
    let uQ := (hQof D).unit
    let B : Matrix (Fin 1) (Fin m) F :=
      (Matrix.of fun _ j ↦ Sum.elim b₁ (0 : Fin k → F) (e.symm j)) * uQ⁻¹.val
    let C : Matrix (Fin m) (Fin 1) F :=
      uP⁻¹.val * (Matrix.of fun i _ ↦ Sum.elim c₁ (0 : Fin k → F) (e.symm i))
    eBlk.symm (b₁ ⬝ᵥ c₁, B, C, D)
  have hmul_uQ : ∀ (D : Matrix (Fin m) (Fin m) F) (A : Matrix (Fin 1) (Fin m) F),
      (A * (hQof D).unit⁻¹.val) * (hQof D).unit.val = A := fun D A ↦ by
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hmul_uP : ∀ (D : Matrix (Fin m) (Fin m) F) (A : Matrix (Fin m) (Fin 1) F),
      (hPof D).unit.val * ((hPof D).unit⁻¹.val * A) = A := fun D A ↦ by
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have hmkMat_mem : ∀ (D : Matrix (Fin m) (Fin m) F) (hD : D.rank = r)
      (b₁ c₁ : Fin r → F), mkMat D b₁ c₁ ∈ rankBall n n F r 0 := fun D hD b₁ c₁ ↦ by
    rw [mem_rankBall, zero_sub, rank_neg_eq]
    dsimp only [mkMat]
    rw [rank_blockMatrixEquiv_symm]
    have hPDQ : (hPof D).unit.val * D * (hQof D).unit.val = Matrix.rankNormalForm F m m r := by
      simpa [hD] using hPQof D
    let B₀ : Matrix (Fin 1) (Fin m) F :=
      Matrix.of fun _ j ↦ Sum.elim b₁ (0 : Fin k → F) (e.symm j)
    let C₀ : Matrix (Fin m) (Fin 1) F :=
      Matrix.of fun i _ ↦ Sum.elim c₁ (0 : Fin k → F) (e.symm i)
    have hred := rank_fromBlocks_reduce hrk (hPof D).unit.isUnit (hQof D).unit.isUnit hPDQ
      (b₁ ⬝ᵥ c₁) (B₀ * (hQof D).unit⁻¹.val) ((hPof D).unit⁻¹.val * C₀)
    rw [hmul_uQ D B₀, hmul_uP D C₀] at hred
    have hred' : (Matrix.fromBlocks (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ b₁ ⬝ᵥ c₁)
        (B₀ * (hQof D).unit⁻¹.val) ((hPof D).unit⁻¹.val * C₀) D).rank =
        r + (schurCore k F (b₁ ⬝ᵥ c₁ - b₁ ⬝ᵥ c₁) 0 0).rank := by
      rw [hred]
      congr 2
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [schurCore, B₀, C₀, e]
    rw [sub_self, rank_schurCore] at hred'
    change (Matrix.fromBlocks (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ b₁ ⬝ᵥ c₁)
      (B₀ * (hQof D).unit⁻¹.val) ((hPof D).unit⁻¹.val * C₀) D).rank ≤ r
    rw [hred']
    simp
  let Dom := {D : Matrix (Fin m) (Fin m) F // D ∈ Matrix.rankFinset (Fin m) (Fin m) F r} ×
    (Fin r → F) × (Fin r → F)
  let Cod := {M : Matrix (Fin n) (Fin n) F // M ∈ rankBall n n F r 0}
  let fMap : Dom → Cod := fun ⟨⟨D, hD⟩, b₁, c₁⟩ ↦
    ⟨mkMat D b₁ c₁, hmkMat_mem D ((Matrix.mem_rankFinset r D).mp hD) b₁ c₁⟩
  have hinj : Function.Injective fMap := by
    rintro ⟨⟨D, hD⟩, b₁, c₁⟩ ⟨⟨D', hD'⟩, b₁', c₁'⟩ hEq
    have hM : mkMat D b₁ c₁ = mkMat D' b₁' c₁' := congrArg Subtype.val hEq
    have hBlk := congrArg eBlk hM
    dsimp only [mkMat] at hBlk
    rw [eBlk.apply_symm_apply, eBlk.apply_symm_apply] at hBlk
    have hD_eq : D = D' := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hBlk).2).2).2
    subst hD_eq
    have hB_eq : ((Matrix.of fun _ j ↦ Sum.elim b₁ (0 : Fin k → F) (e.symm j)) *
        (hQof D).unit⁻¹.val) =
        ((Matrix.of fun _ j ↦ Sum.elim b₁' (0 : Fin k → F) (e.symm j)) *
          (hQof D).unit⁻¹.val) :=
      (Prod.mk.inj (Prod.mk.inj hBlk).2).1
    have hC_eq : ((hPof D).unit⁻¹.val *
        (Matrix.of fun i _ ↦ Sum.elim c₁ (0 : Fin k → F) (e.symm i))) =
        ((hPof D).unit⁻¹.val *
          (Matrix.of fun i _ ↦ Sum.elim c₁' (0 : Fin k → F) (e.symm i))) :=
      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hBlk).2).2).1
    have hb_eq : b₁ = b₁' := by
      ext j
      have hB' := congrArg (· * (hQof D).unit.val) hB_eq
      rw [hmul_uQ, hmul_uQ] at hB'
      have h0 := congr_fun (congr_fun hB' 0) (e (Sum.inl j))
      simpa using h0
    have hc_eq : c₁ = c₁' := by
      ext i
      have hC' := congrArg ((hPof D).unit.val * ·) hC_eq
      rw [hmul_uP, hmul_uP] at hC'
      have h0 := congr_fun (congr_fun hC' (e (Sum.inl i))) 0
      simpa using h0
    subst hb_eq hc_eq
    rfl
  have hcard := Fintype.card_le_of_injective fMap hinj
  simp only [Dom, Cod, Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ← rankBallCount_def, ← rankBallVolume_def] at hcard
  calc (Fintype.card F) ^ (2 * r) * rankBallCount m m F r
      = rankBallCount m m F r * ((Fintype.card F) ^ r * (Fintype.card F) ^ r) := by
          rw [← pow_add, two_mul, mul_comm]
    _ ≤ rankBallVolume n n F r := by
          simpa [mul_assoc] using hcard

end BlockRank

end

end Papers.arxiv_2609_18876
