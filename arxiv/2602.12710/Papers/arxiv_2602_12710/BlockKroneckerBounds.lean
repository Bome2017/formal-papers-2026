module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurtulus Kidik and Dietmar Bauer, "On the
   relation between Global VAR Models and Matrix Time Series Models with Multiple Terms",
   arXiv:2602.12710 (v1), https://arxiv.org/abs/2602.12710. Original paper copyright (c) 2026
   Kurtulus Kidik and Dietmar Bauer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.KroneckerRearrangement
public import Papers.arxiv_2602_12710.GlobalVAR
public import Papers.arxiv_2602_12710.Rearrangement
public import Papers.arxiv_2602_12710.TriangularGVAR

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Blockwise Kronecker Decompositions and Sharp Term Bounds

This module formalizes Section 3 Tool 2 of `arXiv:2602.12710v1`: blockwise Kronecker-product
decompositions and rearranged-rank upper bounds of $N(N+1)/2$ for block lower-triangular matrices,
$N(N-1)/2 + 1$ for unit-diagonal block lower-triangular matrices (including $\mathcal{G}_0$ and
$\mathcal{G}_0^{-1}$ in the triangular case), $N$ for
$\mathcal{B}_{0,\varobslash}(\tilde{W} \otimes \tilde{I}_M)$, and $N+1$ for homogeneous-link
$\mathcal{G}_0$, together with concrete sharpness witnesses under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_12710.kroneckerRearrange_kronecker_col_eq`,
  `Papers.arxiv_2602_12710.eq_sum_lowerTriangular_kroneckerBlock`,
  `Papers.arxiv_2602_12710.exists_fin_sum_kronecker_of_isBlockLowerTriangular`,
  `Papers.arxiv_2602_12710.rank_kroneckerRearrange_le_of_isBlockLowerTriangular`: $N(N+1)/2$
  Kronecker term bound for arbitrary block lower-triangular matrices.
- `Papers.arxiv_2602_12710.eq_one_kronecker_add_sum_strictlyLower_kroneckerBlock`,
  `Papers.arxiv_2602_12710.exists_fin_sum_kronecker_of_isUnitBlockLowerTriangular`,
  `Papers.arxiv_2602_12710.exists_fin_sum_kronecker_structuralG0_of_isTriangularWeight`,
  `Papers.arxiv_2602_12710.exists_fin_sum_kronecker_structuralG0_inv_of_isTriangularWeight`,
  `Papers.arxiv_2602_12710.exists_fin_sum_kronecker_reducedFormLagMatrix_of_isTriangularWeight`:
  $N(N-1)/2 + 1$ Kronecker term bounds for unit-diagonal block lower-triangular matrices and
  triangular GVAR system matrices.
- `Papers.arxiv_2602_12710.blockDiagRect_mul_gvarLinkMatrix_kroneckerBlock`,
  `Papers.arxiv_2602_12710.blockDiagRect_mul_gvarLinkMatrix_eq_sum_kronecker`,
  `Papers.arxiv_2602_12710.exists_fin_sum_kronecker_blockDiagRect_mul_gvarLinkMatrix`,
  `Papers.arxiv_2602_12710.structuralG0_gvarLinkMatrix_eq_one_add_sum_kronecker`,
  `Papers.arxiv_2602_12710.exists_fin_sum_kronecker_structuralG0_gvarLinkMatrix`: homogeneous-link
  $N$-term and $(N+1)$-term Kronecker decompositions.
- `Papers.arxiv_2602_12710.exists_isBlockLowerTriangular_rank_three_fin_two`,
  `exists_isUnitBlockLowerTriangular_structuralG0_inv_rank_four_fin_three`,
  `Papers.arxiv_2602_12710.exists_gvar_homLink_sharp_fin_two`: concrete sharpness witnesses
  achieving exact Kronecker rank $3$, $4$, and $2$/$3$.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{sec:MArJP}`, Tool 2,
lines 358–395).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix hiding IsBlockLowerTriangular isBlockLowerTriangular_def isBlockLowerTriangular_iff
  isBlockLowerTriangular_zero isBlockLowerTriangular_one
open scoped Kronecker

namespace Papers.arxiv_2602_12710

/-! ### 1. Blockwise Decomposition and Kronecker Term Bounds -/

section BlockwiseDecomposition

private lemma card_fin_le_pairs (N : ℕ) :
    Fintype.card {q : Fin N × Fin N // q.2 ≤ q.1} = N * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      let S := {q : Fin (N + 1) × Fin (N + 1) // q.2 ≤ q.1}
      let S_lt := {q : Fin N × Fin N // q.2 ≤ q.1}
      let e : S ≃ S_lt ⊕ Fin (N + 1) :=
        { toFun := fun q ↦
            if h : q.1.1 = Fin.last N then Sum.inr q.1.2
            else
              let i : Fin N := ⟨q.1.1.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp q.1.1.isLt)
                (fun he ↦ h (Fin.ext he))⟩
              Sum.inl ⟨(i, ⟨q.1.2.1, lt_of_le_of_lt q.2 i.isLt⟩), q.2⟩
          invFun := fun x ↦ match x with
            | Sum.inl p => ⟨(p.1.1.castSucc, p.1.2.castSucc), p.2⟩
            | Sum.inr j => ⟨(Fin.last N, j), Fin.le_last j⟩
          left_inv := fun q ↦ by
            by_cases h : q.1.1 = Fin.last N
            · simp only [h, ↓reduceDIte]; exact Subtype.ext (Prod.ext h.symm rfl)
            · simp only [h, ↓reduceDIte]; rfl
          right_inv := fun x ↦ by
            cases x with
            | inl p => simp only [(Fin.castSucc_lt_last p.1.1).ne, ↓reduceDIte]; rfl
            | inr j => simp }
      rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin]
      obtain ⟨a, ha⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self N)
      have ha' : N * (N + 1) / 2 = a := by rw [ha, Nat.mul_div_right _ (by decide)]
      have hsucc : (N + 1) * (N + 1 + 1) = 2 * (a + (N + 1)) := by linarith
      rw [ha', hsucc, Nat.mul_div_right _ (by decide)]

private lemma card_fin_lt_pairs (N : ℕ) :
    Fintype.card {q : Fin N × Fin N // q.2 < q.1} = N * (N - 1) / 2 := by
  cases N with
  | zero => simp
  | succ N =>
      let e : {q : Fin (N + 1) × Fin (N + 1) // q.2 < q.1} ≃
          {q : Fin N × Fin N // q.2 ≤ q.1} :=
        { toFun := fun q ↦ ⟨(⟨q.1.1.1 - 1, by have := q.1.1.isLt; have := q.2; omega⟩,
            ⟨q.1.2.1, by have := q.1.1.isLt; have := q.2; omega⟩), by
            change q.1.2.1 ≤ q.1.1.1 - 1; have := q.2; omega⟩
          invFun := fun p ↦ ⟨(p.1.1.succ, p.1.2.castSucc), by
            change p.1.2.1 < p.1.1.1 + 1; exact Nat.lt_succ_of_le p.2⟩
          left_inv := fun q ↦ by
            ext; · exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (by have := q.2; omega))
            · rfl
          right_inv := fun p ↦ by ext <;> simp }
      rw [Fintype.card_congr e, card_fin_le_pairs, Nat.add_sub_cancel, mul_comm]

private lemma card_le_pairs {n : Type*} [Fintype n] [LinearOrder n] :
    Fintype.card {q : n × n // q.2 ≤ q.1} = Fintype.card n * (Fintype.card n + 1) / 2 := by
  let e : n ≃o Fin (Fintype.card n) := (Fintype.orderIsoFinOfCardEq n rfl).symm
  rw [← card_fin_le_pairs (Fintype.card n)]
  exact Fintype.card_congr
    { toFun := fun q ↦ ⟨(e q.1.1, e q.1.2), e.le_iff_le.mpr q.2⟩
      invFun := fun q ↦ ⟨(e.symm q.1.1, e.symm q.1.2), e.symm.le_iff_le.mpr q.2⟩
      left_inv := fun q ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp }

private lemma card_lt_pairs {n : Type*} [Fintype n] [LinearOrder n] :
    Fintype.card {q : n × n // q.2 < q.1} = Fintype.card n * (Fintype.card n - 1) / 2 := by
  let e : n ≃o Fin (Fintype.card n) := (Fintype.orderIsoFinOfCardEq n rfl).symm
  rw [← card_fin_lt_pairs (Fintype.card n)]
  exact Fintype.card_congr
    { toFun := fun q ↦ ⟨(e q.1.1, e q.1.2), e.lt_iff_lt.mpr q.2⟩
      invFun := fun q ↦ ⟨(e.symm q.1.1, e.symm q.1.2), e.symm.lt_iff_lt.mpr q.2⟩
      left_inv := fun q ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp }

/-- Blockwise column identity for the rearrangement of a Kronecker product: column `(j, i)` of
`Matrix.kroneckerRearrange R n₁ m₁ n₂ m₂ (B ⊗ₖ A)` equals `B i j • A.vec`. -/
theorem kroneckerRearrange_kronecker_col_eq {m₁ m₂ n₁ n₂ R : Type*} [Semiring R]
    (B : Matrix n₁ n₂ R) (A : Matrix m₁ m₂ R) (i : n₁) (j : n₂) :
    (fun p ↦ Matrix.kroneckerRearrange R n₁ m₁ n₂ m₂ (B ⊗ₖ A) p (j, i)) = B i j • A.vec :=
  (kroneckerRearrange_col_eq_vec_kroneckerBlock (B ⊗ₖ A) i j).trans
    (by rw [kroneckerBlock_kronecker]; rfl)

/-- Canonical block lower-triangular Kronecker decomposition over `{q : n × n // q.2 ≤ q.1}`. -/
theorem eq_sum_lowerTriangular_kroneckerBlock {m n R : Type*}
    [Fintype n] [LinearOrder n] [Semiring R]
    {C : Matrix (n × m) (n × m) R} (hC : IsBlockLowerTriangular C) :
    C = ∑ q : {q : n × n // q.2 ≤ q.1},
      Matrix.single q.1.1 q.1.2 (1 : R) ⊗ₖ kroneckerBlock C q.1.1 q.1.2 := by
  classical
  have hfull := eq_sum_single_kronecker_kroneckerBlock C
  have hprod :
      (∑ i₁ : n, ∑ j₁ : n, Matrix.single i₁ j₁ (1 : R) ⊗ₖ kroneckerBlock C i₁ j₁) =
        ∑ q : n × n, Matrix.single q.1 q.2 (1 : R) ⊗ₖ kroneckerBlock C q.1 q.2 :=
    (Fintype.sum_prod_type (fun q : n × n ↦
      Matrix.single q.1 q.2 (1 : R) ⊗ₖ kroneckerBlock C q.1 q.2)).symm
  have hzero_all :
      (∑ q : n × n, Matrix.single q.1 q.2 (1 : R) ⊗ₖ kroneckerBlock C q.1 q.2) =
        ∑ q ∈ Finset.univ.filter fun q : n × n ↦ q.2 ≤ q.1,
          Matrix.single q.1 q.2 (1 : R) ⊗ₖ kroneckerBlock C q.1 q.2 := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq ↦ ?_
    have hlt : q.1 < q.2 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq; exact hq
    have hzero : kroneckerBlock C q.1 q.2 = 0 := by ext v₁ v₂; exact hC q.1 q.2 v₁ v₂ hlt
    rw [hzero, Matrix.kronecker_zero]
  have hsub :
      (∑ q ∈ Finset.univ.filter fun q : n × n ↦ q.2 ≤ q.1,
          Matrix.single q.1 q.2 (1 : R) ⊗ₖ kroneckerBlock C q.1 q.2) =
        ∑ q : {q : n × n // q.2 ≤ q.1},
          Matrix.single q.1.1 q.1.2 (1 : R) ⊗ₖ kroneckerBlock C q.1.1 q.1.2 :=
    Finset.sum_subtype (Finset.univ.filter fun q : n × n ↦ q.2 ≤ q.1) (fun _ ↦ by simp) _
  exact hfull.trans (hprod.trans (hzero_all.trans hsub))

/-- **Block lower-triangular Kronecker term bound (`N(N+1)/2`)**: every `IsBlockLowerTriangular`
matrix `C : Matrix (n × m) (n × m) R` is a sum of at most
`Fintype.card n * (Fintype.card n + 1) / 2` Kronecker products. -/
theorem exists_fin_sum_kronecker_of_isBlockLowerTriangular {m n R : Type*}
    [Fintype n] [LinearOrder n] [Semiring R]
    {C : Matrix (n × m) (n × m) R} (hC : IsBlockLowerTriangular C) :
    ∃ (A : Fin (Fintype.card n * (Fintype.card n + 1) / 2) → Matrix m m R)
      (B : Fin (Fintype.card n * (Fintype.card n + 1) / 2) → Matrix n n R),
      C = ∑ k, B k ⊗ₖ A k := by
  classical
  let e := (Fintype.equivFinOfCardEq (card_le_pairs (n := n))).symm
  refine ⟨fun k ↦ kroneckerBlock C (e k).1.1 (e k).1.2,
    fun k ↦ Matrix.single (e k).1.1 (e k).1.2 (1 : R), ?_⟩
  conv_lhs => rw [eq_sum_lowerTriangular_kroneckerBlock hC]
  exact (Equiv.sum_comp e fun q ↦
    Matrix.single q.1.1 q.1.2 (1 : R) ⊗ₖ kroneckerBlock C q.1.1 q.1.2).symm

/-- Over a field `K`, the rearranged rank of any `IsBlockLowerTriangular` matrix is at most
`Fintype.card n * (Fintype.card n + 1) / 2`. -/
theorem rank_kroneckerRearrange_le_of_isBlockLowerTriangular {m n K : Type*}
    [Fintype n] [LinearOrder n] [Field K]
    {C : Matrix (n × m) (n × m) K} (hC : IsBlockLowerTriangular C) :
    (Matrix.kroneckerRearrange K n m n m C).rank ≤ Fintype.card n * (Fintype.card n + 1) / 2 := by
  obtain ⟨A, B, hCeq⟩ := exists_fin_sum_kronecker_of_isBlockLowerTriangular hC
  rw [hCeq]; exact rank_kroneckerRearrange_sum_kronecker_le B A

/-- Canonical unit-diagonal block lower-triangular Kronecker decomposition into `1 ⊗ₖ 1` plus the
strictly lower-triangular blocks `{q : n × n // q.2 < q.1}`. -/
theorem eq_one_kronecker_add_sum_strictlyLower_kroneckerBlock {m n R : Type*}
    [Fintype n] [LinearOrder n] [DecidableEq m] [Semiring R]
    {G : Matrix (n × m) (n × m) R} (hG : IsUnitBlockLowerTriangular G) :
    G = (1 : Matrix n n R) ⊗ₖ (1 : Matrix m m R) +
      ∑ q : {q : n × n // q.2 < q.1},
        Matrix.single q.1.1 q.1.2 (1 : R) ⊗ₖ kroneckerBlock G q.1.1 q.1.2 := by
  classical
  let f (q : n × n) : Matrix (n × m) (n × m) R :=
    Matrix.single q.1 q.2 (1 : R) ⊗ₖ kroneckerBlock G q.1 q.2
  have hle : G = ∑ q ∈ Finset.univ.filter fun q : n × n ↦ q.2 ≤ q.1, f q := by
    rw [eq_sum_lowerTriangular_kroneckerBlock hG.1]
    exact (Finset.sum_subtype (Finset.univ.filter fun q : n × n ↦ q.2 ≤ q.1)
      (fun _ ↦ by simp) f).symm
  have hpart :
      (∑ q ∈ Finset.univ.filter fun q : n × n ↦ q.2 ≤ q.1, f q) =
        (∑ q ∈ Finset.univ.filter fun q : n × n ↦ q.2 = q.1, f q) +
          ∑ q ∈ Finset.univ.filter fun q : n × n ↦ q.2 < q.1, f q := by
    rw [← Finset.sum_union]
    · congr 1; ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_iff_eq_or_lt
    · exact Finset.disjoint_left.mpr fun q h1 h2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h2.ne h1
  have hdiag : (∑ q ∈ Finset.univ.filter fun q : n × n ↦ q.2 = q.1, f q) =
      (1 : Matrix n n R) ⊗ₖ (1 : Matrix m m R) := by
    have hbij : (∑ q ∈ Finset.univ.filter fun q : n × n ↦ q.2 = q.1, f q) =
        ∑ i : n, Matrix.single i i (1 : R) ⊗ₖ (1 : Matrix m m R) :=
      Finset.sum_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun q₁ hq₁ q₂ hq₂ heq ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
          exact Prod.ext heq (hq₁.trans (heq.trans hq₂.symm)))
        (fun i _ ↦ ⟨(i, i), by simp, rfl⟩)
        (fun q hq ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          have hblk : kroneckerBlock G q.1 q.1 = (1 : Matrix m m R) := by
            ext v₁ v₂; exact hG.2 q.1 v₁ v₂
          simp [f, hq, hblk])
    rw [hbij]; ext ⟨r₁, v₁⟩ ⟨r₂, v₂⟩
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single r₁]
    · simp
    · intro i _ hir; simp [hir]
    · intro hr; exact absurd (Finset.mem_univ r₁) hr
  have hsub_lt : (∑ q ∈ Finset.univ.filter fun q : n × n ↦ q.2 < q.1, f q) =
      ∑ q : {q : n × n // q.2 < q.1}, f q.1 :=
    Finset.sum_subtype (Finset.univ.filter fun q : n × n ↦ q.2 < q.1) (fun _ ↦ by simp) f
  exact hle.trans (hpart.trans (congrArg₂ (· + ·) hdiag hsub_lt))

/-- **Unit-diagonal block lower-triangular Kronecker term bound (`N(N-1)/2 + 1`)**: every
`IsUnitBlockLowerTriangular` matrix `G : Matrix (n × m) (n × m) R` is a sum of at most
`Fintype.card n * (Fintype.card n - 1) / 2 + 1` Kronecker products. -/
theorem exists_fin_sum_kronecker_of_isUnitBlockLowerTriangular {m n R : Type*}
    [Fintype n] [LinearOrder n] [DecidableEq m] [Semiring R]
    {G : Matrix (n × m) (n × m) R} (hG : IsUnitBlockLowerTriangular G) :
    ∃ (A : Fin (Fintype.card n * (Fintype.card n - 1) / 2 + 1) → Matrix m m R)
      (B : Fin (Fintype.card n * (Fintype.card n - 1) / 2 + 1) → Matrix n n R),
      G = ∑ k, B k ⊗ₖ A k := by
  classical
  let e := (Fintype.equivFinOfCardEq (card_lt_pairs (n := n))).symm
  refine ⟨Fin.cases (1 : Matrix m m R) fun k ↦ kroneckerBlock G (e k).1.1 (e k).1.2,
    Fin.cases (1 : Matrix n n R) fun k ↦ Matrix.single (e k).1.1 (e k).1.2 (1 : R), ?_⟩
  conv_lhs => rw [eq_one_kronecker_add_sum_strictlyLower_kroneckerBlock hG]
  rw [Fin.sum_univ_succ]; congr 1
  exact (Equiv.sum_comp e fun q ↦
    Matrix.single q.1.1 q.1.2 (1 : R) ⊗ₖ kroneckerBlock G q.1.1 q.1.2).symm

/-- Over a field `K`, the rearranged rank of any `IsUnitBlockLowerTriangular` matrix is at most
`Fintype.card n * (Fintype.card n - 1) / 2 + 1`. -/
theorem rank_kroneckerRearrange_le_of_isUnitBlockLowerTriangular {m n K : Type*}
    [Fintype n] [LinearOrder n] [DecidableEq m] [Field K]
    {G : Matrix (n × m) (n × m) K} (hG : IsUnitBlockLowerTriangular G) :
    (Matrix.kroneckerRearrange K n m n m G).rank ≤
      Fintype.card n * (Fintype.card n - 1) / 2 + 1 := by
  obtain ⟨A, B, hGeq⟩ := exists_fin_sum_kronecker_of_isUnitBlockLowerTriangular hG
  rw [hGeq]; exact rank_kroneckerRearrange_sum_kronecker_le B A

/-- Under triangular regional weights, `structuralG0 B₀ (gvarLinkMatrix ω tildeI)` is a sum of at
most `Fintype.card n * (Fintype.card n - 1) / 2 + 1` Kronecker products. -/
theorem exists_fin_sum_kronecker_structuralG0_of_isTriangularWeight {m s n K : Type*}
    [Fintype n] [LinearOrder n] [DecidableEq m] [Fintype s] [Field K]
    (B₀ : n → Matrix m s K) {ω : n → n → K} (hω : IsTriangularWeight ω)
    (tildeI : Matrix s m K) :
    (∃ (A : Fin (Fintype.card n * (Fintype.card n - 1) / 2 + 1) → Matrix m m K)
      (B : Fin (Fintype.card n * (Fintype.card n - 1) / 2 + 1) → Matrix n n K),
      structuralG0 B₀ (gvarLinkMatrix ω tildeI) = ∑ k, B k ⊗ₖ A k) ∧
      (Matrix.kroneckerRearrange K n m n m (structuralG0 B₀ (gvarLinkMatrix ω tildeI))).rank ≤
        Fintype.card n * (Fintype.card n - 1) / 2 + 1 := by
  have hunit := isUnitBlockLowerTriangular_structuralG0 B₀ hω tildeI
  exact ⟨exists_fin_sum_kronecker_of_isUnitBlockLowerTriangular hunit,
    rank_kroneckerRearrange_le_of_isUnitBlockLowerTriangular hunit⟩

/-- Under triangular regional weights, `(structuralG0 B₀ (gvarLinkMatrix ω tildeI))⁻¹` is a sum
of at most `Fintype.card n * (Fintype.card n - 1) / 2 + 1` Kronecker products. -/
theorem exists_fin_sum_kronecker_structuralG0_inv_of_isTriangularWeight {m s n K : Type*}
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [Fintype s] [Field K]
    (B₀ : n → Matrix m s K) {ω : n → n → K} (hω : IsTriangularWeight ω)
    (tildeI : Matrix s m K) :
    (∃ (A : Fin (Fintype.card n * (Fintype.card n - 1) / 2 + 1) → Matrix m m K)
      (B : Fin (Fintype.card n * (Fintype.card n - 1) / 2 + 1) → Matrix n n K),
      (structuralG0 B₀ (gvarLinkMatrix ω tildeI))⁻¹ = ∑ k, B k ⊗ₖ A k) ∧
      (Matrix.kroneckerRearrange K n m n m
          ((structuralG0 B₀ (gvarLinkMatrix ω tildeI))⁻¹)).rank ≤
        Fintype.card n * (Fintype.card n - 1) / 2 + 1 := by
  have hunit := isUnitBlockLowerTriangular_structuralG0_inv B₀ hω tildeI
  exact ⟨exists_fin_sum_kronecker_of_isUnitBlockLowerTriangular hunit,
    rank_kroneckerRearrange_le_of_isUnitBlockLowerTriangular hunit⟩

/-- Under triangular regional weights, every `reducedFormLagMatrix B₀ A_j B_j (gvarLinkMatrix ω
tildeI)` is a sum of at most `Fintype.card n * (Fintype.card n + 1) / 2` Kronecker products. -/
theorem exists_fin_sum_kronecker_reducedFormLagMatrix_of_isTriangularWeight {m s n K : Type*}
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [Fintype s] [Field K]
    (B₀ : n → Matrix m s K) (A_j : n → Matrix m m K) (B_j : n → Matrix m s K)
    {ω : n → n → K} (hω : IsTriangularWeight ω) (tildeI : Matrix s m K) :
    ∃ (A : Fin (Fintype.card n * (Fintype.card n + 1) / 2) → Matrix m m K)
      (B : Fin (Fintype.card n * (Fintype.card n + 1) / 2) → Matrix n n K),
      reducedFormLagMatrix B₀ A_j B_j (gvarLinkMatrix ω tildeI) = ∑ k, B k ⊗ₖ A k :=
  exists_fin_sum_kronecker_of_isBlockLowerTriangular
    (isBlockLowerTriangular_reducedFormLagMatrix B₀ A_j B_j hω tildeI)

/-- Block extraction formula for $\mathcal{B}_{0,\varobslash} (\tilde{W} \otimes \tilde{I}_M)$:
its `(i, j)` regional block is $\omega_{i,j} B_0^{(i)} \tilde{I}_M$. -/
@[simp, grind =]
theorem blockDiagRect_mul_gvarLinkMatrix_kroneckerBlock {m s n R : Type*}
    [Fintype n] [DecidableEq n] [Fintype s] [CommSemiring R]
    (B₀ : n → Matrix m s R) (ω : n → n → R) (tildeI : Matrix s m R) (i j : n) :
    kroneckerBlock (Matrix.blockDiagRect B₀ * gvarLinkMatrix ω tildeI) i j =
      ω i j • (B₀ i * tildeI) := by
  ext v w
  rw [kroneckerBlock_apply, blockDiagRect_mul_gvarLinkMatrix_apply, Matrix.smul_apply, smul_eq_mul]

/-- Explicit $N$-term Kronecker decomposition of $\mathcal{B}_{0,\varobslash} (\tilde{W} \otimes
\tilde{I}_M)$:
$\mathcal{B}_{0,\varobslash} W = \sum_{i : n} (e_i \omega_i^\top) \otimes (B_0^{(i)} \tilde{I}_M)$.
-/
theorem blockDiagRect_mul_gvarLinkMatrix_eq_sum_kronecker {m s n R : Type*}
    [Fintype n] [DecidableEq n] [Fintype s] [CommSemiring R]
    (B₀ : n → Matrix m s R) (ω : n → n → R) (tildeI : Matrix s m R) :
    Matrix.blockDiagRect B₀ * gvarLinkMatrix ω tildeI =
      ∑ i : n, vecMulVec (Pi.single i (1 : R)) (ω i) ⊗ₖ (B₀ i * tildeI) := by
  ext ⟨r₁, v₁⟩ ⟨r₂, v₂⟩
  rw [blockDiagRect_mul_gvarLinkMatrix_apply, Matrix.sum_apply, Finset.sum_eq_single r₁]
  · simp [Matrix.vecMulVec_apply]
  · intro i _ hir; simp [Matrix.vecMulVec_apply, hir]
  · intro h; exact absurd (Finset.mem_univ r₁) h

/-- **Homogeneous-link `N`-term Kronecker bound**: `Matrix.blockDiagRect B₀ * gvarLinkMatrix ω
tildeI` is a sum of at most `Fintype.card n` Kronecker products and has rearranged rank at most
`Fintype.card n`. -/
theorem exists_fin_sum_kronecker_blockDiagRect_mul_gvarLinkMatrix {m s n K : Type*}
    [Fintype n] [DecidableEq n] [Fintype s] [Field K]
    (B₀ : n → Matrix m s K) (ω : n → n → K) (tildeI : Matrix s m K) :
    (∃ (A : Fin (Fintype.card n) → Matrix m m K)
      (B : Fin (Fintype.card n) → Matrix n n K),
      Matrix.blockDiagRect B₀ * gvarLinkMatrix ω tildeI = ∑ k, B k ⊗ₖ A k) ∧
      (Matrix.kroneckerRearrange K n m n m
          (Matrix.blockDiagRect B₀ * gvarLinkMatrix ω tildeI)).rank ≤ Fintype.card n := by
  let e := (Fintype.equivFin n).symm
  let A : Fin (Fintype.card n) → Matrix m m K := fun k ↦ B₀ (e k) * tildeI
  let B : Fin (Fintype.card n) → Matrix n n K :=
    fun k ↦ vecMulVec (Pi.single (e k) (1 : K)) (ω (e k))
  have hsum : Matrix.blockDiagRect B₀ * gvarLinkMatrix ω tildeI = ∑ k, B k ⊗ₖ A k := by
    rw [blockDiagRect_mul_gvarLinkMatrix_eq_sum_kronecker]
    exact (Equiv.sum_comp e fun i ↦ vecMulVec (Pi.single i (1 : K)) (ω i) ⊗ₖ (B₀ i * tildeI)).symm
  refine ⟨⟨A, B, hsum⟩, ?_⟩
  rw [hsum]; exact rank_kroneckerRearrange_sum_kronecker_le B A

/-- Explicit $(N + 1)$-term Kronecker decomposition of $\mathcal{G}_0 = I_{MN} -
\mathcal{B}_{0,\varobslash}(\tilde{W} \otimes \tilde{I}_M)$:
$\mathcal{G}_0 = (I_N \otimes I_M) + \sum_{i : n} (e_i \omega_i^\top) \otimes
(-B_0^{(i)} \tilde{I}_M)$. -/
theorem structuralG0_gvarLinkMatrix_eq_one_add_sum_kronecker {m s n R : Type*}
    [Fintype n] [DecidableEq n] [DecidableEq m] [Fintype s] [CommRing R]
    (B₀ : n → Matrix m s R) (ω : n → n → R) (tildeI : Matrix s m R) :
    structuralG0 B₀ (gvarLinkMatrix ω tildeI) =
      (1 : Matrix n n R) ⊗ₖ (1 : Matrix m m R) +
        ∑ i : n, vecMulVec (Pi.single i (1 : R)) (ω i) ⊗ₖ (-(B₀ i * tildeI)) := by
  rw [structuralG0_def, sub_eq_add_neg, Matrix.one_kronecker_one,
    blockDiagRect_mul_gvarLinkMatrix_eq_sum_kronecker, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext ⟨r₁, v₁⟩ ⟨r₂, v₂⟩; simp [mul_neg]

/-- **Homogeneous-link `(N + 1)`-term Kronecker bound**: under $W = \tilde{W} \otimes \tilde{I}_M$,
`structuralG0 B₀ (gvarLinkMatrix ω tildeI)` is a sum of at most `Fintype.card n + 1` Kronecker
products and has rearranged rank at most `Fintype.card n + 1`. -/
theorem exists_fin_sum_kronecker_structuralG0_gvarLinkMatrix {m s n K : Type*}
    [Fintype n] [DecidableEq n] [DecidableEq m] [Fintype s] [Field K]
    (B₀ : n → Matrix m s K) (ω : n → n → K) (tildeI : Matrix s m K) :
    (∃ (A : Fin (Fintype.card n + 1) → Matrix m m K)
      (B : Fin (Fintype.card n + 1) → Matrix n n K),
      structuralG0 B₀ (gvarLinkMatrix ω tildeI) = ∑ k, B k ⊗ₖ A k) ∧
      (Matrix.kroneckerRearrange K n m n m
          (structuralG0 B₀ (gvarLinkMatrix ω tildeI))).rank ≤ Fintype.card n + 1 := by
  let e := (Fintype.equivFin n).symm
  let A : Fin (Fintype.card n + 1) → Matrix m m K :=
    Fin.cases (1 : Matrix m m K) fun k ↦ -(B₀ (e k) * tildeI)
  let B : Fin (Fintype.card n + 1) → Matrix n n K :=
    Fin.cases (1 : Matrix n n K) fun k ↦ vecMulVec (Pi.single (e k) (1 : K)) (ω (e k))
  have hsum : structuralG0 B₀ (gvarLinkMatrix ω tildeI) = ∑ k, B k ⊗ₖ A k := by
    rw [structuralG0_gvarLinkMatrix_eq_one_add_sum_kronecker, Fin.sum_univ_succ]; congr 1
    exact (Equiv.sum_comp e fun i ↦
      vecMulVec (Pi.single i (1 : K)) (ω i) ⊗ₖ (-(B₀ i * tildeI))).symm
  refine ⟨⟨A, B, hsum⟩, ?_⟩
  rw [hsum]; exact rank_kroneckerRearrange_sum_kronecker_le B A

end BlockwiseDecomposition

/-! ### 2. Concrete Sharpness Witnesses for Section 3 Bounds -/

section SharpnessWitnesses

/-- Sharpness witness for the $N(N+1)/2$ block lower-triangular Kronecker bound ($N = 2, M = 2$). -/
theorem exists_isBlockLowerTriangular_rank_three_fin_two :
    ∃ C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
      IsBlockLowerTriangular C ∧
      (Matrix.kroneckerRearrange ℝ (Fin 2) (Fin 2) (Fin 2) (Fin 2) C).rank =
        Fintype.card (Fin 2) * (Fintype.card (Fin 2) + 1) / 2 ∧
      ¬ ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
        C = ∑ j, B j ⊗ₖ A j := by
  let C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.single (0 : Fin 2) (0 : Fin 2) 1 ⊗ₖ Matrix.single (0 : Fin 2) (0 : Fin 2) 1 +
      Matrix.single (1 : Fin 2) (0 : Fin 2) 1 ⊗ₖ Matrix.single (1 : Fin 2) (0 : Fin 2) 1 +
      Matrix.single (1 : Fin 2) (1 : Fin 2) 1 ⊗ₖ Matrix.single (0 : Fin 2) (1 : Fin 2) 1
  have hC_tri : IsBlockLowerTriangular C := fun i j v₁ v₂ hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [C]
  let RC := Matrix.kroneckerRearrange ℝ (Fin 2) (Fin 2) (Fin 2) (Fin 2) C
  have hrank_le : RC.rank ≤ 3 :=
    (rank_kroneckerRearrange_le_of_isBlockLowerTriangular hC_tri).trans_eq (by decide)
  have hrank_ge : 3 ≤ RC.rank := by
    let rIdx : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 0)]
    let cIdx : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 1)]
    have hsub : RC.submatrix rIdx cIdx = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [rIdx, cIdx, RC, C, Matrix.vecMulVec_apply]
    exact (by simp : 3 = (1 : Matrix (Fin 3) (Fin 3) ℝ).rank).trans_le
      (hsub ▸ Matrix.rank_submatrix_le RC rIdx cIdx)
  have hrank : RC.rank = 3 := le_antisymm hrank_le hrank_ge
  refine ⟨C, hC_tri, hrank, ?_⟩
  rw [exists_eq_sum_kronecker_iff_rank_kroneckerRearrange_le, hrank]; omega

/-- Sharpness witness for the $N(N-1)/2 + 1$ unit-diagonal block lower-triangular Kronecker
bound ($N = 3, M = 2$). -/
theorem exists_isUnitBlockLowerTriangular_structuralG0_inv_rank_four_fin_three :
    ∃ (ω : Fin 3 → Fin 3 → ℝ) (B₀ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      IsTriangularWeight ω ∧
      IsUnitBlockLowerTriangular
        (structuralG0 B₀ (gvarLinkMatrix ω (1 : Matrix (Fin 2) (Fin 2) ℝ)))⁻¹ ∧
      (Matrix.kroneckerRearrange ℝ (Fin 3) (Fin 2) (Fin 3) (Fin 2)
        (structuralG0 B₀ (gvarLinkMatrix ω (1 : Matrix (Fin 2) (Fin 2) ℝ)))⁻¹).rank =
          Fintype.card (Fin 3) * (Fintype.card (Fin 3) - 1) / 2 + 1 ∧
      ¬ ∃ (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ),
        (structuralG0 B₀ (gvarLinkMatrix ω (1 : Matrix (Fin 2) (Fin 2) ℝ)))⁻¹ =
          ∑ j, B j ⊗ₖ A j := by
  let ω : Fin 3 → Fin 3 → ℝ := fun i j ↦ if j < i then 1 else 0
  let B₀ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![0, Matrix.single (1 : Fin 2) (0 : Fin 2) 1, Matrix.single (0 : Fin 2) (1 : Fin 2) 1]
  have hω : IsTriangularWeight ω := fun i j hij ↦ by simp [ω, not_lt.mpr hij]
  let W := gvarLinkMatrix ω (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let G₀ := structuralG0 B₀ W
  have hG₀_inv : IsUnitBlockLowerTriangular G₀⁻¹ :=
    isUnitBlockLowerTriangular_structuralG0_inv B₀ hω 1
  let M := Matrix.blockDiagRect B₀ * W
  have hinv_eq : G₀⁻¹ = 1 + M + M ^ 2 := by
    rw [inv_structuralG0_of_isTriangularWeight B₀ hω 1, Fintype.card_fin,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  have hM_apply : ∀ (i j : Fin 3) (v w : Fin 2), M (i, v) (j, w) = ω i j * B₀ i v w := by
    intro i j v w; exact (blockDiagRect_mul_gvarLinkMatrix_apply B₀ ω 1 i j v w).trans (by simp)
  have hM2_apply : ∀ (i j : Fin 3) (v w : Fin 2),
      (M ^ 2) (i, v) (j, w) = ∑ k : Fin 3, ∑ u : Fin 2, M (i, v) (k, u) * M (k, u) (j, w) :=
    fun i j v w ↦ by rw [sq, Matrix.mul_apply, Fintype.sum_prod_type]
  let RG := Matrix.kroneckerRearrange ℝ (Fin 3) (Fin 2) (Fin 3) (Fin 2) G₀⁻¹
  have hrank_le : RG.rank ≤ 4 :=
    (rank_kroneckerRearrange_le_of_isUnitBlockLowerTriangular hG₀_inv).trans_eq (by decide)
  have hrank_ge : 4 ≤ RG.rank := by
    let rIdx : Fin 4 → Fin 2 × Fin 2 := ![(0, 0), (1, 0), (0, 1), (1, 1)]
    let cIdx : Fin 4 → Fin 3 × Fin 3 := ![(0, 0), (0, 2), (1, 2), (0, 1)]
    let M4 : Matrix (Fin 4) (Fin 4) ℝ := RG.submatrix rIdx cIdx
    have hM4_entries : M4 = !![1, 1, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0] := by
      ext a b; dsimp only [M4, RG, Matrix.submatrix_apply]
      rw [Matrix.kroneckerRearrange_apply, hinv_eq, Matrix.add_apply, Matrix.add_apply]
      simp only [hM_apply, hM2_apply, Matrix.one_apply]
      fin_cases a <;> fin_cases b <;> simp [ω, B₀, Fin.sum_univ_three, Fin.sum_univ_two]
    have hM4_inj : Function.Injective M4.mulVec := fun x y hxy ↦ by
      have hprod : M4 *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      have h0 := congr_fun hprod 0; have h1 := congr_fun hprod 1
      have h2 := congr_fun hprod 2; have h3 := congr_fun hprod 3
      rw [hM4_entries] at h0 h1 h2 h3
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, Pi.sub_apply,
        zero_mul, one_mul, add_zero, zero_add] at h0 h1 h2 h3
      have hk0 : x 0 = y 0 := by linarith
      have hk1 : x 1 = y 1 := by linarith
      have hk2 : x 2 = y 2 := by linarith
      have hk3 : x 3 = y 3 := by linarith
      ext i; fin_cases i <;> simp [hk0, hk1, hk2, hk3]
    have hM4_rank : M4.rank = 4 :=
      (Matrix.rank_eq_card_iff_mulVec_injective M4).mpr hM4_inj |>.trans (Fintype.card_fin 4)
    exact hM4_rank.symm.trans_le (Matrix.rank_submatrix_le RG rIdx cIdx)
  have hrank : RG.rank = 4 := le_antisymm hrank_le hrank_ge
  refine ⟨ω, B₀, hω, hG₀_inv, hrank, ?_⟩
  rw [exists_eq_sum_kronecker_iff_rank_kroneckerRearrange_le, hrank]; omega

/-- Sharpness witness for the homogeneous-link $N$-term bound on $\mathcal{B}_{0,\varobslash} W$
and $(N + 1)$-term bound on $\mathcal{G}_0$ ($N = 2, M = 2$). -/
theorem exists_gvar_homLink_sharp_fin_two :
    ∃ (ω : Fin 2 → Fin 2 → ℝ) (B₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsZeroDiagWeight ω ∧
      (Matrix.kroneckerRearrange ℝ (Fin 2) (Fin 2) (Fin 2) (Fin 2)
        (Matrix.blockDiagRect B₀ * gvarLinkMatrix ω (1 : Matrix (Fin 2) (Fin 2) ℝ))).rank =
          Fintype.card (Fin 2) ∧
      (Matrix.kroneckerRearrange ℝ (Fin 2) (Fin 2) (Fin 2) (Fin 2)
        (structuralG0 B₀ (gvarLinkMatrix ω (1 : Matrix (Fin 2) (Fin 2) ℝ)))).rank =
          Fintype.card (Fin 2) + 1 ∧
      ¬ ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
        structuralG0 B₀ (gvarLinkMatrix ω (1 : Matrix (Fin 2) (Fin 2) ℝ)) = ∑ j, B j ⊗ₖ A j := by
  let ω : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
  let B₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.single (0 : Fin 2) (1 : Fin 2) 1, Matrix.single (1 : Fin 2) (0 : Fin 2) 1]
  have hω : IsZeroDiagWeight ω := fun i ↦ by simp [ω]
  let W := gvarLinkMatrix ω (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let M := Matrix.blockDiagRect B₀ * W
  let G₀ := structuralG0 B₀ W
  let RM := Matrix.kroneckerRearrange ℝ (Fin 2) (Fin 2) (Fin 2) (Fin 2) M
  let RG := Matrix.kroneckerRearrange ℝ (Fin 2) (Fin 2) (Fin 2) (Fin 2) G₀
  have hM_le : RM.rank ≤ 2 :=
    (exists_fin_sum_kronecker_blockDiagRect_mul_gvarLinkMatrix B₀ ω 1).2.trans_eq (by decide)
  have hM_ge : 2 ≤ RM.rank := by
    let rIdx : Fin 2 → Fin 2 × Fin 2 := ![(1, 0), (0, 1)]
    let cIdx : Fin 2 → Fin 2 × Fin 2 := ![(1, 0), (0, 1)]
    have hsub : RM.submatrix rIdx cIdx = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [RM, M, W, B₀, ω, rIdx, cIdx,
        Matrix.kroneckerRearrange_apply, blockDiagRect_mul_gvarLinkMatrix_apply]
    exact (by simp : 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank).trans_le
      (hsub ▸ Matrix.rank_submatrix_le RM rIdx cIdx)
  have hM_rank : RM.rank = 2 := le_antisymm hM_le hM_ge
  have hG_le : RG.rank ≤ 3 :=
    (exists_fin_sum_kronecker_structuralG0_gvarLinkMatrix B₀ ω 1).2.trans_eq (by decide)
  have hG_ge : 3 ≤ RG.rank := by
    let rIdx : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (1, 0), (0, 1)]
    let cIdx : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (1, 0), (0, 1)]
    let M3 : Matrix (Fin 3) (Fin 3) ℝ := RG.submatrix rIdx cIdx
    have hG_apply (i j v w : Fin 2) :
        G₀ (i, v) (j, w) = (if (i, v) = (j, w) then 1 else 0) - ω i j * B₀ i v w := by
      rw [show G₀ (i, v) (j, w) = structuralG0 B₀ W (i, v) (j, w) from rfl, structuralG0_apply,
        blockDiagRect_mul_gvarLinkMatrix_apply, Matrix.mul_one, Matrix.one_apply]
    have hM3_entries : M3 = Matrix.diagonal ![1, -1, -1] := by
      ext a b; dsimp only [M3, RG, Matrix.submatrix_apply]
      rw [Matrix.kroneckerRearrange_apply, hG_apply]
      fin_cases a <;> fin_cases b <;> simp [ω, B₀]
    have hM3_inj : Function.Injective M3.mulVec := fun x y hxy ↦ by
      have h0 := congr_fun hxy 0; have h1 := congr_fun hxy 1; have h2 := congr_fun hxy 2
      rw [hM3_entries] at h0 h1 h2
      simp only [Matrix.mulVec_diagonal, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_mul, neg_mul, neg_inj] at h0 h1 h2
      ext i; fin_cases i <;> assumption
    have hM3_rank : M3.rank = 3 :=
      (Matrix.rank_eq_card_iff_mulVec_injective M3).mpr hM3_inj |>.trans (Fintype.card_fin 3)
    exact hM3_rank.symm.trans_le (Matrix.rank_submatrix_le RG rIdx cIdx)
  have hG_rank : RG.rank = 3 := le_antisymm hG_le hG_ge
  refine ⟨ω, B₀, hω, hM_rank, hG_rank, ?_⟩
  rw [exists_eq_sum_kronecker_iff_rank_kroneckerRearrange_le, hG_rank]; omega

end SharpnessWitnesses

end Papers.arxiv_2602_12710
