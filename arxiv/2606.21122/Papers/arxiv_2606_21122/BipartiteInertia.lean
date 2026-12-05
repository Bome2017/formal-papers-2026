module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bassam Mourad, Issam Kaddoura, Hassan Issa,
   "Negative index, matchings, and nonnegative eigenvalues of tridiagonal stochastic matrices",
   arXiv:2606.21122, https://arxiv.org/abs/2606.21122. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_21122/README.md.
-/

public import Papers.arxiv_2606_21122.SupportGraphs

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Matching-Based Negative Inertia Bounds on Bipartite Support Graphs

This module formalizes Theorem 1.2 and Subsections 3.1--3.2 (Theorems 3.1 and 3.3, Remark 3.2) of
Bassam Mourad, Issam Kaddoura, and Hassan Issa, *Negative index, matchings, and nonnegative
eigenvalues of tridiagonal stochastic matrices* (`arXiv:2606.21122`):

1. **Hollow bipartite block matrices**: for any finite `X × Y` real matrix `B`, the symmetric
   hollow block matrix `W = fromBlocks 0 B Bᵀ 0` has spectrum symmetric about `0`
   (`eigenvalues₀_fromBlocks_zero_offDiag_rev`), rank `2 * B.rank`
   (`rank_fromBlocks_zero_offDiag`), and negative index `negEigenvalueCount W = B.rank`
   (`negEigenvalueCount_fromBlocks_zero_offDiag`).
2. **Symmetric matrices with nonnegative diagonal on bipartite graphs**: if `G` is bipartite and
   `S` is a real symmetric matrix supported on `G` with nonnegative diagonal entries, then
   `negEigenvalueCount S ≤ G.maxMatchingSize`
   (`negEigenvalueCount_le_maxMatchingSize_of_isBipartite`) and equivalently
   `Fintype.card V - G.maxMatchingSize ≤ nonnegEigenvalueCount S`
   (`card_sub_maxMatchingSize_le_nonnegEigenvalueCount_of_isBipartite`), along with a concrete
   non-stochastic signed witness (`remarkSupportPatternMatrix`) attaining the bound on
   `SimpleGraph.pathGraph 3`.
3. **Reversible Markov chains on bipartite graphs**: if a row-stochastic transition matrix `P` is
   reversible with respect to a positive probability vector `π` and `offDiagSupportGraph P ≤ G`
   for a bipartite graph `G`, then `P` has a completely real spectrum, satisfies
   `negEigenvalueCount P ≤ G.maxMatchingSize`, and has at least `Fintype.card n - G.maxMatchingSize`
   nonnegative eigenvalues counted with multiplicity
   (`reversible_bipartite_negEigenvalueCount_le`).

## Main declarations

In `namespace Papers.arxiv_2606_21122`:
- `maxMatchingSize_le_of_injective`.
- `isSymm_fromBlocks_zero_offDiag`, `isHermitian_fromBlocks_zero_offDiag`,
  `fromBlocks_zero_offDiag_sq`, `eigenvalues₀_fromBlocks_zero_offDiag_rev`,
  `charpoly_neg_fromBlocks_zero_offDiag`, `rank_fromBlocks_zero_offDiag`,
  `negEigenvalueCount_fromBlocks_zero_offDiag`.
- `negEigenvalueCount_le_maxMatchingSize_of_isBipartite`,
  `card_sub_maxMatchingSize_le_nonnegEigenvalueCount_of_isBipartite`,
  `eigenvalues₀_nonneg_of_isBipartite`, `negEigenvalueCount_le_maxMatchingSize_fin`,
  `remarkSupportPatternMatrix`, `negEigenvalueCount_remarkSupportPatternMatrix`.
- `IsReversibleStationaryWith`, `reversible_bipartite_negEigenvalueCount_le`,
  `negEigenvalueCount_le_maxMatchingSize_of_reversible_bipartite`,
  `card_sub_maxMatchingSize_le_nonnegEigenvalueCount_of_reversible_bipartite`,
  `sortedEigenvalues_nonneg_of_reversible_bipartite`,
  `reversible_bipartite_negEigenvalueCount_le_of_isReversibleStationaryWith`,
  `reversible_bipartite_negEigenvalueCount_le_fin`.

## Source correspondence

Corresponds to Theorem 1.2 (Section 1, line 228) and Subsections 3.1--3.2 (lines 518--683) of
`arXiv:2606.21122` (`MKI5.tex`):
- Lines 578--598 (hollow bipartite block matrix `W`):
  `eigenvalues₀_fromBlocks_zero_offDiag_rev`, `rank_fromBlocks_zero_offDiag`,
  `negEigenvalueCount_fromBlocks_zero_offDiag`.
- Theorem 1.2 (line 228) & Theorem 3.1 (`\label{thm:graph-inertia}`, lines 524--638):
  `negEigenvalueCount_le_maxMatchingSize_of_isBipartite`,
  `card_sub_maxMatchingSize_le_nonnegEigenvalueCount_of_isBipartite`,
  `eigenvalues₀_nonneg_of_isBipartite`, `negEigenvalueCount_le_maxMatchingSize_fin`.
- Remark 3.2 (`\label{rem:support-pattern}`, lines 639--645):
  `remarkSupportPatternMatrix`, `remarkSupportPatternMatrix_not_mem_rowStochastic`,
  `negEigenvalueCount_remarkSupportPatternMatrix`.
- Theorem 3.3 (`\label{thm:reversible-bipartite}`, lines 649--682):
  `IsReversibleStationaryWith`, `reversible_bipartite_negEigenvalueCount_le`,
  `negEigenvalueCount_le_maxMatchingSize_of_reversible_bipartite`,
  `card_sub_maxMatchingSize_le_nonnegEigenvalueCount_of_reversible_bipartite`,
  `reversible_bipartite_negEigenvalueCount_le_of_isReversibleStationaryWith`,
  `reversible_bipartite_negEigenvalueCount_le_fin`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2606_21122

/-! ### 1. Matching Monotonicity Along Injective Graph Homomorphisms -/

/-- An injective graph homomorphism `f : H →g G` between finite simple graphs cannot decrease the
maximum matching size: `H.maxMatchingSize ≤ G.maxMatchingSize`. -/
theorem maxMatchingSize_le_of_injective {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G) (hf : Function.Injective f) :
    H.maxMatchingSize ≤ G.maxMatchingSize := by
  refine SimpleGraph.maxMatchingSize_le_iff.mpr fun M hM ↦ ?_
  let eEmb : Sym2 W ↪ Sym2 V := ⟨Sym2.map f, Sym2.map.injective hf⟩
  let N : Finset (Sym2 V) := M.map eEmb
  have hN : G.IsMatchingSet (N : Set (Sym2 V)) := by
    refine ⟨fun e' he' ↦ ?_, fun e₁' he₁' e₂' he₂' hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
      induction e using Sym2.ind with | _ u v =>
      exact G.mem_edgeSet.mpr (f.map_adj (H.mem_edgeSet.mp (hM.1 he)))
    · obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_map.mp he₁'
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_map.mp he₂'
      have he12 : e₁ ≠ e₂ := fun h ↦ hne (congrArg eEmb h)
      obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.mp hw₁
      obtain ⟨u₂, hu₂, hfu⟩ := Sym2.mem_map.mp hw₂
      exact Set.disjoint_left.mp (hM.2 he₁ he₂ he12) hu₁ (hf hfu ▸ hu₂)
  simpa [N] using hN.card_le_maxMatchingSize

/-! ### 2. Spectral Symmetry and Negative Inertia of Hollow Bipartite Block Matrices -/

section BipartiteBlockMatrix

/-- For any real matrix `B : Matrix X Y ℝ`, the hollow off-diagonal block matrix
`fromBlocks 0 B Bᵀ 0` is symmetric. -/
theorem isSymm_fromBlocks_zero_offDiag {X Y : Type*} (B : Matrix X Y ℝ) :
    (Matrix.fromBlocks (0 : Matrix X X ℝ) B Bᵀ (0 : Matrix Y Y ℝ)).IsSymm := by
  ext (x₁ | y₁) (x₂ | y₂) <;> rfl

/-- For any real matrix `B : Matrix X Y ℝ`, the hollow off-diagonal block matrix
`fromBlocks 0 B Bᵀ 0` is Hermitian. -/
theorem isHermitian_fromBlocks_zero_offDiag {X Y : Type*} (B : Matrix X Y ℝ) :
    (Matrix.fromBlocks (0 : Matrix X X ℝ) B Bᵀ (0 : Matrix Y Y ℝ)).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_fromBlocks_zero_offDiag B)

/-- The rank of the hollow bipartite block matrix `fromBlocks 0 B Bᵀ 0` equals `2 * B.rank`. -/
theorem rank_fromBlocks_zero_offDiag {X Y : Type*} [Fintype X] [Fintype Y] (B : Matrix X Y ℝ) :
    (Matrix.fromBlocks (0 : Matrix X X ℝ) B Bᵀ (0 : Matrix Y Y ℝ)).rank = 2 * B.rank := by
  let W := Matrix.fromBlocks (0 : Matrix X X ℝ) B Bᵀ (0 : Matrix Y Y ℝ)
  have hsub : W.submatrix (Equiv.refl (X ⊕ Y)) (Equiv.sumComm Y X) =
      Matrix.fromBlocks B (0 : Matrix X X ℝ) (0 : Matrix Y Y ℝ) Bᵀ := by
    ext (x | y) (y' | x') <;> rfl
  calc
    W.rank = (W.submatrix (Equiv.refl (X ⊕ Y)) (Equiv.sumComm Y X)).rank :=
      (Matrix.rank_submatrix W (Equiv.refl (X ⊕ Y)) (Equiv.sumComm Y X)).symm
    _ = (Matrix.fromBlocks B (0 : Matrix X X ℝ) (0 : Matrix Y Y ℝ) Bᵀ).rank := by rw [hsub]
    _ = B.rank + Bᵀ.rank := Matrix.rank_fromBlocks_zero B Bᵀ
    _ = 2 * B.rank := by rw [Matrix.rank_transpose, two_mul]

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Squaring the hollow bipartite block matrix `fromBlocks 0 B Bᵀ 0` yields the block-diagonal
Gram matrix `fromBlocks (B * Bᵀ) 0 0 (Bᵀ * B)`. -/
theorem fromBlocks_zero_offDiag_sq (B : Matrix X Y ℝ) :
    (Matrix.fromBlocks (0 : Matrix X X ℝ) B Bᵀ (0 : Matrix Y Y ℝ)) ^ 2 =
      Matrix.fromBlocks (B * Bᵀ) 0 0 (Bᵀ * B) := by
  rw [sq, Matrix.fromBlocks_multiply]
  simp

private lemma conj_bipartiteSign_fromBlocks_zero_offDiag (B : Matrix X Y ℝ) :
    Matrix.diagonal (Sum.elim (fun _ : X ↦ (1 : ℝ)) (fun _ : Y ↦ (-1 : ℝ))) *
      Matrix.fromBlocks (0 : Matrix X X ℝ) B Bᵀ (0 : Matrix Y Y ℝ) *
      Matrix.diagonal (Sum.elim (fun _ : X ↦ (1 : ℝ)) (fun _ : Y ↦ (-1 : ℝ))) =
      -Matrix.fromBlocks (0 : Matrix X X ℝ) B Bᵀ (0 : Matrix Y Y ℝ) := by
  ext (x₁ | y₁) (x₂ | y₂) <;> simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Negating the hollow bipartite block matrix `fromBlocks 0 B Bᵀ 0` preserves its characteristic
polynomial via `(1, -1)`-block sign conjugation. -/
theorem charpoly_neg_fromBlocks_zero_offDiag (B : Matrix X Y ℝ) :
    (-Matrix.fromBlocks (0 : Matrix X X ℝ) B Bᵀ (0 : Matrix Y Y ℝ)).charpoly =
      (Matrix.fromBlocks (0 : Matrix X X ℝ) B Bᵀ (0 : Matrix Y Y ℝ)).charpoly := by
  let s : X ⊕ Y → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hDD : Matrix.diagonal s * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext (x | y) <;> simp [s]
  rw [← conj_bipartiteSign_fromBlocks_zero_offDiag B, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    hDD, Matrix.one_mul]

/-- The ordered eigenvalues of `fromBlocks 0 B Bᵀ 0` are symmetric about zero:
`λ_{rev i}(W) = -λ_i(W)`. -/
theorem eigenvalues₀_fromBlocks_zero_offDiag_rev (B : Matrix X Y ℝ)
    (i : Fin (Fintype.card (X ⊕ Y))) :
    (isHermitian_fromBlocks_zero_offDiag B).eigenvalues₀ (Fin.rev i) =
      -(isHermitian_fromBlocks_zero_offDiag B).eigenvalues₀ i := by
  let W := Matrix.fromBlocks (0 : Matrix X X ℝ) B Bᵀ (0 : Matrix Y Y ℝ)
  let hW := isHermitian_fromBlocks_zero_offDiag B
  let s : X ⊕ Y → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hs : ∀ u : X ⊕ Y, s u = 1 ∨ s u = -1 := by rintro (x | y) <;> simp [s]
  have hneg_conj : -(Matrix.diagonal s * W * Matrix.diagonal s) = W := by
    rw [conj_bipartiteSign_fromBlocks_zero_offDiag B, neg_neg]
  have heig : (hW.conj_diagonal s).neg.eigenvalues = hW.eigenvalues :=
    ((hW.conj_diagonal s).neg.eigenvalues_eq_eigenvalues_iff hW).mpr (by rw [hneg_conj])
  have hk : (hW.conj_diagonal s).neg.eigenvalues₀ (Fin.rev i) = hW.eigenvalues₀ (Fin.rev i) := by
    rw [← (hW.conj_diagonal s).neg.eigenvalues_apply_equivOfCardEq,
      ← hW.eigenvalues_apply_equivOfCardEq, heig]
  rw [← hk, hW.eigenvalues₀_neg_conj_diagonal_sign hs (Fin.rev i), Fin.rev_rev]

/-- The negative index `negEigenvalueCount (fromBlocks 0 B Bᵀ 0)` of a hollow bipartite block
matrix equals `B.rank`. -/
theorem negEigenvalueCount_fromBlocks_zero_offDiag (B : Matrix X Y ℝ) :
    negEigenvalueCount (Matrix.fromBlocks (0 : Matrix X X ℝ) B Bᵀ (0 : Matrix Y Y ℝ)) = B.rank := by
  let W := Matrix.fromBlocks (0 : Matrix X X ℝ) B Bᵀ (0 : Matrix Y Y ℝ)
  let hW := isHermitian_fromBlocks_zero_offDiag B
  let S_neg : Finset (Fin (Fintype.card (X ⊕ Y))) :=
    Finset.univ.filter fun i ↦ hW.eigenvalues₀ i < 0
  let S_pos : Finset (Fin (Fintype.card (X ⊕ Y))) :=
    Finset.univ.filter fun i ↦ 0 < hW.eigenvalues₀ i
  have hnz_eq : (Finset.univ.filter fun i ↦ hW.eigenvalues₀ i ≠ 0) = S_neg ∪ S_pos := by
    ext i
    simp only [S_neg, S_pos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_iff_lt_or_gt]
  have hdisj : Disjoint S_neg S_pos :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦
      (lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2).elim
  have hcard_eq : S_pos.card = S_neg.card := by
    refine Finset.card_bij (fun i _ ↦ Fin.rev i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun j hj ↦ ⟨Fin.rev j, ?_, Fin.rev_rev j⟩)
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [eigenvalues₀_fromBlocks_zero_offDiag_rev]
      linarith [hi.2]
    · rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hrev := eigenvalues₀_fromBlocks_zero_offDiag_rev B j
      linarith [hj.2]
  have hrank_two : W.rank = 2 * negEigenvalueCount W := by
    rw [hW.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype, hnz_eq,
      Finset.card_union_of_disjoint hdisj, hcard_eq, ← two_mul,
      negEigenvalueCount_eq_card_eigenvalues₀ hW]
  have hrank_B : W.rank = 2 * B.rank := rank_fromBlocks_zero_offDiag B
  change negEigenvalueCount W = B.rank
  omega

end BipartiteBlockMatrix

/-! ### 3. Symmetric Matrices Supported on Bipartite Graphs with Nonnegative Diagonal -/

section BipartiteGraphInertia

/-- **Matching-based negative inertia bound**: if `G` is a finite bipartite simple graph and `S`
is a real symmetric matrix supported on `G` with nonnegative diagonal entries, then
`negEigenvalueCount S ≤ G.maxMatchingSize`. -/
theorem negEigenvalueCount_le_maxMatchingSize_of_isBipartite {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {S : Matrix V V ℝ} (hG : G.IsBipartite)
    (hS_symm : S.IsSymm) (hS_supp : IsSupportedOnGraph S G) (hS_diag : ∀ i, 0 ≤ S i i) :
    negEigenvalueCount S ≤ G.maxMatchingSize := by
  let D : Matrix V V ℝ := Matrix.diagonal S.diag
  let W : Matrix V V ℝ := S - D
  have hSD : W + D = S := sub_add_cancel S D
  have hW_symm : W.IsSymm := hS_symm.sub (Matrix.isSymm_diagonal S.diag)
  have hD_psd : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ hS_diag i
  have hmono : negEigenvalueCount S ≤ negEigenvalueCount W := by
    rw [← hSD]
    exact negEigenvalueCount_add_le_of_posSemidef hW_symm hD_psd
  have hW_diag : ∀ i, W i i = 0 := fun i ↦ by simp [W, D]
  have hW_off : ∀ {i j}, i ≠ j → W i j = S i j := fun hij ↦ by
    simp [W, D, Matrix.diagonal_apply_ne _ hij]
  obtain ⟨c⟩ := hG
  let e : {v : V // c v = 0} ⊕ {v : V // ¬ c v = 0} ≃ V := Equiv.sumCompl (fun v ↦ c v = 0)
  let B : Matrix {v : V // c v = 0} {v : V // ¬ c v = 0} ℝ := Matrix.of fun x y ↦ W x.1 y.1
  have hblock : W.submatrix e e =
      Matrix.fromBlocks (0 : Matrix {v : V // c v = 0} {v : V // c v = 0} ℝ) B Bᵀ
        (0 : Matrix {v : V // ¬ c v = 0} {v : V // ¬ c v = 0} ℝ) := by
    ext (x₁ | y₁) (x₂ | y₂)
    · simp only [Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inl, Matrix.fromBlocks_apply₁₁,
        Matrix.zero_apply]
      by_cases h12 : x₁.1 = x₂.1
      · rw [h12, hW_diag]
      · rw [hW_off h12]
        exact (isSupportedOnGraph_iff.mp hS_supp) x₁.1 x₂.1 h12 fun hadj ↦
          c.valid hadj (x₁.2.trans x₂.2.symm)
    · rfl
    · simp only [Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inr, Equiv.sumCompl_apply_inl,
        Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, B, Matrix.of_apply]
      exact hW_symm.apply x₂.1 y₁.1
    · simp only [Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inr, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply]
      by_cases h12 : y₁.1 = y₂.1
      · rw [h12, hW_diag]
      · rw [hW_off h12]
        exact (isSupportedOnGraph_iff.mp hS_supp) y₁.1 y₂.1 h12 fun hadj ↦
          c.valid hadj (by
            have h1 : (c y₁.1).val ≠ 0 := fun h ↦ y₁.2 (Fin.ext h)
            have h2 : (c y₂.1).val ≠ 0 := fun h ↦ y₂.2 (Fin.ext h)
            exact Fin.ext (by omega))
  have hW_eq : negEigenvalueCount W = B.rank := by
    rw [← negEigenvalueCount_submatrix_equiv_self e W, hblock,
      negEigenvalueCount_fromBlocks_zero_offDiag]
  have hhom_adj : ∀ {u v : {v : V // c v = 0} ⊕ {v : V // ¬ c v = 0}},
      (bipartiteSupportGraph B).Adj u v → G.Adj (e u) (e v) := by
    rintro (x | y) (x' | y') hadj
    · exact False.elim (bipartiteSupportGraph_adj_inl_inl B x x' hadj)
    · have hBnz : B x y' ≠ 0 := (bipartiteSupportGraph_adj_inl_inr B x y').mp hadj
      have hne : x.1 ≠ y'.1 := fun h ↦ y'.2 (h ▸ x.2)
      have hSnz : S x.1 y'.1 ≠ 0 := by rwa [← hW_off hne]
      exact by_contra fun hnadj ↦ hSnz ((isSupportedOnGraph_iff.mp hS_supp) x.1 y'.1 hne hnadj)
    · have hBnz : B x' y ≠ 0 := (bipartiteSupportGraph_adj_inr_inl B y x').mp hadj
      have hne : x'.1 ≠ y.1 := fun h ↦ y.2 (h ▸ x'.2)
      have hSnz : S x'.1 y.1 ≠ 0 := by rwa [← hW_off hne]
      exact (by_contra fun hnadj ↦
        hSnz ((isSupportedOnGraph_iff.mp hS_supp) x'.1 y.1 hne hnadj)).symm
    · exact False.elim (bipartiteSupportGraph_adj_inr_inr B y y' hadj)
  let hom : bipartiteSupportGraph B →g G := ⟨e, fun hadj ↦ hhom_adj hadj⟩
  calc
    negEigenvalueCount S ≤ negEigenvalueCount W := hmono
    _ = B.rank := hW_eq
    _ ≤ termRank B := rank_le_termRank B
    _ = (bipartiteSupportGraph B).maxMatchingSize :=
          termRank_eq_maxMatchingSize_bipartiteSupportGraph B
    _ ≤ G.maxMatchingSize := maxMatchingSize_le_of_injective hom e.injective

/-- Equivalent nonnegative-eigenvalue formulation: if `G` is bipartite and `S` is a real symmetric
matrix supported on `G` with nonnegative diagonal entries, then `S` has at least
`Fintype.card V - G.maxMatchingSize` nonnegative eigenvalues counted with multiplicity. -/
theorem card_sub_maxMatchingSize_le_nonnegEigenvalueCount_of_isBipartite {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {S : Matrix V V ℝ} (hG : G.IsBipartite)
    (hS_symm : S.IsSymm) (hS_supp : IsSupportedOnGraph S G) (hS_diag : ∀ i, 0 ≤ S i i) :
    Fintype.card V - G.maxMatchingSize ≤ nonnegEigenvalueCount S :=
  sub_le_nonnegEigenvalueCount_of_negEigenvalueCount_le (hasRealSpectrum_of_isSymm hS_symm)
    (negEigenvalueCount_le_maxMatchingSize_of_isBipartite hG hS_symm hS_supp hS_diag)

/-- Sorted eigenvalue consequence: for a real symmetric matrix `S` supported on a bipartite graph
`G` with nonnegative diagonal entries, every index `k` with `(k : ℕ) + G.maxMatchingSize <
Fintype.card V` satisfies `0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hS_symm).eigenvalues₀ k`. -/
theorem eigenvalues₀_nonneg_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Matrix V V ℝ} {k : Fin (Fintype.card V)} (hG : G.IsBipartite)
    (hS_symm : S.IsSymm) (hS_supp : IsSupportedOnGraph S G) (hS_diag : ∀ i, 0 ≤ S i i)
    (hk : (k : ℕ) + G.maxMatchingSize < Fintype.card V) :
    0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hS_symm).eigenvalues₀ k := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hS_symm
  have hle := negEigenvalueCount_le_maxMatchingSize_of_isBipartite hG hS_symm hS_supp hS_diag
  rw [← sortedEigenvalues_eq_eigenvalues₀ hH]
  exact (hasRealSpectrum_of_isHermitian hH).sortedEigenvalues_nonneg_of_add_negEigenvalueCount_lt
    (by omega)

/-- `Fin n`-indexed specialization of the matching-based inertia bound on a bipartite graph. -/
theorem negEigenvalueCount_le_maxMatchingSize_fin {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsBipartite) (hS_symm : S.IsSymm)
    (hS_supp : IsSupportedOnGraph S G) (hS_diag : ∀ i, 0 ≤ S i i) :
    negEigenvalueCount S ≤ G.maxMatchingSize ∧
      n - G.maxMatchingSize ≤ nonnegEigenvalueCount S := by
  refine ⟨negEigenvalueCount_le_maxMatchingSize_of_isBipartite hG hS_symm hS_supp hS_diag, ?_⟩
  simpa only [Fintype.card_fin] using
    card_sub_maxMatchingSize_le_nonnegEigenvalueCount_of_isBipartite hG hS_symm hS_supp hS_diag

end BipartiteGraphInertia

section SupportPatternRemarkWitness

/-- Concrete `3 × 3` symmetric matrix supported on `SimpleGraph.pathGraph 3` with nonnegative
diagonal `(0, 1, 2)`, negative off-diagonal entries `S 0 1 = S 1 0 = -2`, and non-unit row sums,
witnessing that the bipartite inertia bound depends only on the off-diagonal zero pattern and
diagonal nonnegativity rather than stochasticity or entrywise nonnegativity (Remark 3.2). -/
@[expose] def remarkSupportPatternMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => -2 | 1, 0 => -2
    | 1, 1 => 1  | 1, 2 => 3
    | 2, 1 => 3  | 2, 2 => 2
    | _, _ => 0

theorem remarkSupportPatternMatrix_def :
    remarkSupportPatternMatrix = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 1 => -2 | 1, 0 => -2
      | 1, 1 => 1  | 1, 2 => 3
      | 2, 1 => 3  | 2, 2 => 2
      | _, _ => 0 := rfl

/-- `remarkSupportPatternMatrix` has a strictly negative off-diagonal entry and is not
row-stochastic. -/
theorem remarkSupportPatternMatrix_not_mem_rowStochastic :
    remarkSupportPatternMatrix 0 1 < 0 ∧
      remarkSupportPatternMatrix ∉ Matrix.rowStochastic ℝ (Fin 3) := by
  refine ⟨by norm_num [remarkSupportPatternMatrix], fun hmem ↦ ?_⟩
  have hnn : 0 ≤ remarkSupportPatternMatrix 0 1 := Matrix.nonneg_of_mem_rowStochastic hmem
  norm_num [remarkSupportPatternMatrix] at hnn

/-- `remarkSupportPatternMatrix` satisfies all hypotheses of the bipartite inertia theorem on
`SimpleGraph.pathGraph 3` and achieves `negEigenvalueCount = 1 = (pathGraph 3).maxMatchingSize`. -/
theorem negEigenvalueCount_remarkSupportPatternMatrix :
    remarkSupportPatternMatrix.IsSymm ∧
      IsSupportedOnGraph remarkSupportPatternMatrix (SimpleGraph.pathGraph 3) ∧
      (∀ i, 0 ≤ remarkSupportPatternMatrix i i) ∧
      negEigenvalueCount remarkSupportPatternMatrix = 1 := by
  have hsymm : remarkSupportPatternMatrix.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsupp : IsSupportedOnGraph remarkSupportPatternMatrix (SimpleGraph.pathGraph 3) := by
    rw [isSupportedOnGraph_iff]
    intro i j hij hnadj
    fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.pathGraph_adj, remarkSupportPatternMatrix] at hij hnadj ⊢
  have hdiag : ∀ i, 0 ≤ remarkSupportPatternMatrix i i := by
    intro i; fin_cases i <;> norm_num [remarkSupportPatternMatrix]
  refine ⟨hsymm, hsupp, hdiag, le_antisymm ?_ ?_⟩
  · have hle := negEigenvalueCount_le_maxMatchingSize_of_isBipartite
      (isBipartite_pathGraph 3) hsymm hsupp hdiag
    rwa [maxMatchingSize_pathGraph] at hle
  · by_contra! hzero
    have hH : remarkSupportPatternMatrix.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsymm
    have hcard0 : (Finset.univ.filter fun i : Fin 3 ↦ hH.eigenvalues i < 0).card = 0 := by
      rw [← negEigenvalueCount_eq_card_eigenvalues hH]
      omega
    have hnn_eig : ∀ i : Fin 3, 0 ≤ hH.eigenvalues i := by
      intro i
      by_contra! hneg
      have hmem : i ∈ Finset.univ.filter (fun j : Fin 3 ↦ hH.eigenvalues j < 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩
      exact Finset.notMem_empty i (Finset.card_eq_zero.mp hcard0 ▸ hmem)
    have hdet_nn : 0 ≤ remarkSupportPatternMatrix.det := by
      rw [hH.det_eq_prod_eigenvalues]
      exact Finset.prod_nonneg fun i _ ↦ hnn_eig i
    have hdet_val : remarkSupportPatternMatrix.det = -8 := by
      rw [Matrix.det_fin_three]
      norm_num [remarkSupportPatternMatrix]
    linarith

end SupportPatternRemarkWitness

/-! ### 4. Reversible Markov Chains on Bipartite Support Graphs (Subsection 3.2) -/

section ReversibleBipartite

/-- Combined reversible-stationary predicate asserting that `π` is a positive stationary
probability vector with respect to which `P` satisfies detailed balance. -/
def IsReversibleStationaryWith {n : Type*} [Fintype n] (P : Matrix n n ℝ) (π : n → ℝ) : Prop :=
  IsPosProbVec π ∧ IsStationaryVec P π ∧ IsReversibleWith P π

theorem isReversibleStationaryWith_def {n : Type*} [Fintype n] (P : Matrix n n ℝ) (π : n → ℝ) :
    IsReversibleStationaryWith P π ↔
      IsPosProbVec π ∧ IsStationaryVec P π ∧ IsReversibleWith P π := Iff.rfl

@[simp, grind =]
theorem isReversibleStationaryWith_iff {n : Type*} [Fintype n] {P : Matrix n n ℝ} {π : n → ℝ} :
    IsReversibleStationaryWith P π ↔
      IsPosProbVec π ∧ IsStationaryVec P π ∧ IsReversibleWith P π := Iff.rfl

/-- For a row-stochastic matrix `P`, detailed balance with respect to `π` automatically entails
stationarity, so `IsReversibleStationaryWith P π` is equivalent to `IsPosProbVec π ∧
IsReversibleWith P π`. -/
theorem isReversibleStationaryWith_iff_of_mem_rowStochastic {n : Type*} [Fintype n]
    [DecidableEq n] {P : Matrix n n ℝ} {π : n → ℝ} (hP : P ∈ Matrix.rowStochastic ℝ n) :
    IsReversibleStationaryWith P π ↔ IsPosProbVec π ∧ IsReversibleWith P π :=
  ⟨fun ⟨hπ, _, hrev⟩ ↦ ⟨hπ, hrev⟩,
   fun ⟨hπ, hrev⟩ ↦ ⟨hπ, hrev.isStationaryVec_of_mem_rowStochastic hP, hrev⟩⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If a row-stochastic matrix `P` is reversible with respect to a positive probability vector `π`
and its off-diagonal support graph is contained in a bipartite graph `G`, then
`negEigenvalueCount P ≤ G.maxMatchingSize`. -/
theorem negEigenvalueCount_le_maxMatchingSize_of_reversible_bipartite {G : SimpleGraph n}
    {P : Matrix n n ℝ} {π : n → ℝ} (hP : P ∈ Matrix.rowStochastic ℝ n) (hπ : IsPosProbVec π)
    (hrev : IsReversibleWith P π) (hsupp : offDiagSupportGraph P ≤ G) (hG : G.IsBipartite) :
    negEigenvalueCount P ≤ G.maxMatchingSize := by
  let S := reversibleSymmetrize P π
  have hS_symm : S.IsSymm := isSymm_reversibleSymmetrize hrev
  have hS_supp : IsSupportedOnGraph S G := by
    rw [isSupportedOnGraph_iff_offDiagSupportGraph_le_of_isSymm hS_symm,
      offDiagSupportGraph_reversibleSymmetrize P hπ.pos]
    exact hsupp
  have hS_diag : ∀ i, 0 ≤ S i i := fun i ↦ by
    have hdiag_eq : S i i = P i i := congr_fun (reversibleSymmetrize_diag P hπ.pos) i
    rw [hdiag_eq]
    exact Matrix.nonneg_of_mem_rowStochastic hP
  rw [← negEigenvalueCount_reversibleSymmetrize P hπ.pos]
  exact negEigenvalueCount_le_maxMatchingSize_of_isBipartite hG hS_symm hS_supp hS_diag

/-- If a row-stochastic matrix `P` is reversible with respect to a positive probability vector `π`
and its off-diagonal support graph is contained in a bipartite graph `G`, then `P` has at least
`Fintype.card n - G.maxMatchingSize` nonnegative eigenvalues counted with multiplicity. -/
theorem card_sub_maxMatchingSize_le_nonnegEigenvalueCount_of_reversible_bipartite
    {G : SimpleGraph n} {P : Matrix n n ℝ} {π : n → ℝ} (hP : P ∈ Matrix.rowStochastic ℝ n)
    (hπ : IsPosProbVec π) (hrev : IsReversibleWith P π) (hsupp : offDiagSupportGraph P ≤ G)
    (hG : G.IsBipartite) :
    Fintype.card n - G.maxMatchingSize ≤ nonnegEigenvalueCount P :=
  sub_le_nonnegEigenvalueCount_of_negEigenvalueCount_le
    (hasRealSpectrum_of_isReversibleWith hrev hπ.pos)
    (negEigenvalueCount_le_maxMatchingSize_of_reversible_bipartite hP hπ hrev hsupp hG)

/-- **Reversible Markov chain inertia bound on bipartite graphs** (Theorem 3.3): if `P` is
row-stochastic, reversible with respect to a positive probability vector `π`, and
`offDiagSupportGraph P ≤ G` for a bipartite graph `G`, then all eigenvalues of `P` are real,
`negEigenvalueCount P ≤ G.maxMatchingSize`, and `Fintype.card n - G.maxMatchingSize ≤
nonnegEigenvalueCount P`. -/
theorem reversible_bipartite_negEigenvalueCount_le {G : SimpleGraph n} {P : Matrix n n ℝ}
    {π : n → ℝ} (hP : P ∈ Matrix.rowStochastic ℝ n) (hπ : IsPosProbVec π)
    (hrev : IsReversibleWith P π) (hsupp : offDiagSupportGraph P ≤ G) (hG : G.IsBipartite) :
    HasRealSpectrum P ∧ negEigenvalueCount P ≤ G.maxMatchingSize ∧
      Fintype.card n - G.maxMatchingSize ≤ nonnegEigenvalueCount P :=
  ⟨hasRealSpectrum_of_isReversibleWith hrev hπ.pos,
    negEigenvalueCount_le_maxMatchingSize_of_reversible_bipartite hP hπ hrev hsupp hG,
    card_sub_maxMatchingSize_le_nonnegEigenvalueCount_of_reversible_bipartite hP hπ hrev hsupp hG⟩

/-- Sorted eigenvalue consequence for reversible Markov chains on bipartite graphs: every index
`k` with `(k : ℕ) + G.maxMatchingSize < Fintype.card n` satisfies
`0 ≤ (hasRealSpectrum_of_isReversibleWith hrev hπ.pos).sortedEigenvalues k`. -/
theorem sortedEigenvalues_nonneg_of_reversible_bipartite {G : SimpleGraph n} {P : Matrix n n ℝ}
    {π : n → ℝ} {k : Fin (Fintype.card n)} (hP : P ∈ Matrix.rowStochastic ℝ n) (hπ : IsPosProbVec π)
    (hrev : IsReversibleWith P π) (hsupp : offDiagSupportGraph P ≤ G) (hG : G.IsBipartite)
    (hk : (k : ℕ) + G.maxMatchingSize < Fintype.card n) :
    0 ≤ (hasRealSpectrum_of_isReversibleWith hrev hπ.pos).sortedEigenvalues k := by
  have hle := negEigenvalueCount_le_maxMatchingSize_of_reversible_bipartite hP hπ hrev hsupp hG
  exact (hasRealSpectrum_of_isReversibleWith hrev hπ.pos)
    |>.sortedEigenvalues_nonneg_of_add_negEigenvalueCount_lt (by omega)

/-- Formulation of `reversible_bipartite_negEigenvalueCount_le` in terms of the bundled
positive-stationary-reversible predicate `IsReversibleStationaryWith P π`. -/
theorem reversible_bipartite_negEigenvalueCount_le_of_isReversibleStationaryWith
    {G : SimpleGraph n} {P : Matrix n n ℝ} {π : n → ℝ} (hP : P ∈ Matrix.rowStochastic ℝ n)
    (hrev_stat : IsReversibleStationaryWith P π) (hsupp : offDiagSupportGraph P ≤ G)
    (hG : G.IsBipartite) :
    HasRealSpectrum P ∧ negEigenvalueCount P ≤ G.maxMatchingSize ∧
      Fintype.card n - G.maxMatchingSize ≤ nonnegEigenvalueCount P :=
  reversible_bipartite_negEigenvalueCount_le hP hrev_stat.1 hrev_stat.2.2 hsupp hG

/-- `Fin m`-indexed specialization of the reversible Markov chain inertia bound on a bipartite
graph. -/
theorem reversible_bipartite_negEigenvalueCount_le_fin {m : ℕ} {G : SimpleGraph (Fin m)}
    {P : Matrix (Fin m) (Fin m) ℝ} {π : Fin m → ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin m))
    (hπ : IsPosProbVec π) (hrev : IsReversibleWith P π) (hsupp : offDiagSupportGraph P ≤ G)
    (hG : G.IsBipartite) :
    HasRealSpectrum P ∧ negEigenvalueCount P ≤ G.maxMatchingSize ∧
      m - G.maxMatchingSize ≤ nonnegEigenvalueCount P := by
  simpa only [Fintype.card_fin] using
    reversible_bipartite_negEigenvalueCount_le hP hπ hrev hsupp hG

end ReversibleBipartite

end Papers.arxiv_2606_21122
