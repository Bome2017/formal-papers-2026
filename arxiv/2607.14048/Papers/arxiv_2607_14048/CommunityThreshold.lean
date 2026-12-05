module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phi Dung, Nguyen Hong Phuc, "An
   Epidemic Threshold Set for Networks", arXiv:2607.14048 (v1),
   https://arxiv.org/abs/2607.14048v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2607_14048.SISThreshold

/-!
# Community-Level Epidemic Threshold Set and Global Comparison

This module formalizes Section 3 of Hoang Phi Dung and Nguyen Hong Phuc,
*An Epidemic Threshold Set for Networks* (`arXiv:2607.14048v1`), building on
`Papers.arxiv_2607_14048.SISThreshold`:

1. **Community-level epidemic threshold set (`\label{thresholdprofile}`, Section 3.1)**:
   positivity and `[0, 1]` bounds for `localEpidemicThreshold`, partition cardinality and
   nontriviality (`IsCommunityPartition.pos_card`, `IsCommunityPartition.nontrivial_vertex`),
   ascending order and positivity of `sortedEpidemicThresholdSet`, and 1-based ordinal rank
   consistency (`communityRank_mem_Icc`, `communityRank_injective`,
   `sortedEpidemicThresholdSet_communityRank_sub_one`,
   `communityRank_lt_of_localEpidemicThreshold_lt`).
2. **Block-matrix permutation similarity, Rayleigh quotient, and Theorem 1 (`\label{1vsall}`,
   Section 3.2)**:
   the orthogonal permutation matrix `P = communityPermMatrix C`, the `2 × 2` block form
   `Pᵀ * A * P = Matrix.fromBlocks A_g R Rᵀ A_{ḡ}`, invariance of characteristic polynomial,
   spectrum, ordered eigenvalues, and spectral radius, the Rayleigh quotient variational formula
   `adjSpectralRadius_eq_sSup_rayleighQuotient`, zero-padded eigenvector `ũ_g = [u_g, 0]ᵀ`, and
   Theorem 1 (`τ ≤ τ_g` and `τ ≤ τ_{(1)} ≤ ⋯ ≤ τ_{(K)}`).
3. **Epidemic containment and outbreak propagation corollaries**:
   Corollary 1 (global sub-threshold extinction implies local sub-threshold extinction on all
   communities) and Corollary 2 (local outbreak in any community implies global outbreak
   persistence directly from the standing assumption `G.Connected`).

## Main declarations

- **Section 3.1**: `localEpidemicThreshold_eq_inv_adjSpectralRadius`,
  `localEpidemicThreshold_nonneg`, `localEpidemicThreshold_pos_of_connected`,
  `localEpidemicThreshold_le_one`, `IsCommunityPartition.pos_card`,
  `IsCommunityPartition.nontrivial_vertex`, `sortedEpidemicThresholdSet_monotone`,
  `sortedEpidemicThresholdSet_pos`, `sortedEpidemicThresholdSet_zero_le`,
  `sortedEpidemicThresholdSet_perm_apply`, `communityRank_mem_Icc`, `communityRank_injective`,
  `sortedEpidemicThresholdSet_communityRank_sub_one`,
  `monotone_localEpidemicThreshold_of_communityRank_le`,
  `communityRank_lt_of_localEpidemicThreshold_lt`.
- **Section 3.2 block similarity & Theorem 1**: `communityBlockEquiv`,
  `communityBlockEquiv_inl`, `communityBlockEquiv_inr`, `communityPermMatrix`,
  `communityPermMatrix_def`, `communityPermMatrix_apply`,
  `communityPermMatrix_transpose_mul_self`, `communityPermMatrix_mul_transpose_self`,
  `communityCutMatrix`, `communityCutMatrix_def`, `communityCutMatrix_apply`,
  `communityPermutedAdjMatrix_apply`, `communityPermutedAdjMatrix_eq_fromBlocks`,
  `communityPermutedAdjMatrix_isSymm`, `communityPermutedAdjMatrix_isHermitian`,
  `communityPermutedAdjMatrix_nonneg`, `communityPermutedAdjMatrix_eq_reindex`,
  `permutedAdjMatrix_charpoly_eq`, `permutedAdjMatrix_spectrum_eq`,
  `permutedAdjMatrix_eigenvaluesInc_eq`, `adjSpectralRadius_eq_sSup_rayleighQuotient`,
  `zeroPadCommunityVec`, `zeroPadCommunityVec_def`, `zeroPadCommunityVec_inl`,
  `zeroPadCommunityVec_inr`, `zeroPadCommunityVec_ne_zero`,
  `zeroPadCommunityVec_dotProduct_permutedAdjMatrix`, `zeroPadCommunityVec_dotProduct_self`,
  `rayleighQuotient_permutedAdjMatrix_zeroPad`, `permutedAdjMatrix_realSpectralRadius_eq`,
  `adjSpectralRadius_induce_le_via_block`, `localEpidemicThreshold_ge_globalEpidemicThreshold`,
  `Connected.localEpidemicThreshold_ge_globalEpidemicThreshold`,
  `globalEpidemicThreshold_le_sortedEpidemicThresholdSet`,
  `globalEpidemicThreshold_le_sortedEpidemicThresholdSet_and_monotone`.
- **Corollaries 1 & 2**:
  `lt_localEpidemicThreshold_of_lt_globalEpidemicThreshold`,
  `diesOutExponentially_community_of_lt_globalEpidemicThreshold`,
  `diesOutExponentially_all_communities_of_lt_globalEpidemicThreshold`,
  `gt_globalEpidemicThreshold_of_exists_gt_localEpidemicThreshold`,
  `persistsOverTime_global_of_exists_community_outbreak`.

## Source correspondence

Corresponds to `Dung-Phuc-Eidt2026.tex`:
- Section 3.1 and `\label{thresholdprofile}` (Definition 3, lines 270–285):
  `localEpidemicThreshold_*`, `IsCommunityPartition.*`, `sortedEpidemicThresholdSet_*`,
  `communityRank_*`.
- Section 3.2 and `\label{1vsall}` (Theorem 1, lines 287–368): `communityBlockEquiv`,
  `communityPermMatrix`, `communityCutMatrix`, `communityPermutedAdjMatrix_eq_fromBlocks`,
  `permutedAdjMatrix_charpoly_eq`, `permutedAdjMatrix_spectrum_eq`,
  `permutedAdjMatrix_eigenvaluesInc_eq`, `adjSpectralRadius_eq_sSup_rayleighQuotient`,
  `zeroPadCommunityVec`, `rayleighQuotient_permutedAdjMatrix_zeroPad`,
  `permutedAdjMatrix_realSpectralRadius_eq`, `adjSpectralRadius_induce_le_via_block`,
  `localEpidemicThreshold_ge_globalEpidemicThreshold`,
  `Connected.localEpidemicThreshold_ge_globalEpidemicThreshold`,
  `globalEpidemicThreshold_le_sortedEpidemicThresholdSet`.
- `\label{hequa1}` (Corollary 1, lines 369–377):
  `lt_localEpidemicThreshold_of_lt_globalEpidemicThreshold`,
  `diesOutExponentially_community_of_lt_globalEpidemicThreshold`,
  `diesOutExponentially_all_communities_of_lt_globalEpidemicThreshold`.
- `\label{hequa2}` (Corollary 2, lines 380–385):
  `gt_globalEpidemicThreshold_of_exists_gt_localEpidemicThreshold`,
  `persistsOverTime_global_of_exists_community_outbreak`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14048

open SimpleGraph Matrix Filter Function
open scoped Matrix Function

/-! ### 1. Community-Level Epidemic Threshold Set -/

section ThresholdProfile

variable {V : Type*}

/-- Spectral-radius formula `τ_g = (λ₁(A_g))⁻¹` for `localEpidemicThreshold`. -/
theorem localEpidemicThreshold_eq_inv_adjSpectralRadius (G : SimpleGraph V)
    (C : Set V) [Fintype C] [DecidableRel (G.induce C).Adj] :
    localEpidemicThreshold G C = ((G.induce C).adjSpectralRadius)⁻¹ := by
  rw [localEpidemicThreshold_def, globalEpidemicThreshold_def]

/-- Nonnegativity of `localEpidemicThreshold`. -/
theorem localEpidemicThreshold_nonneg (G : SimpleGraph V)
    (C : Set V) [Fintype C] [DecidableRel (G.induce C).Adj] :
    0 ≤ localEpidemicThreshold G C := by
  rw [localEpidemicThreshold_def]
  exact globalEpidemicThreshold_nonneg (G.induce C)

/-- On any nontrivial connected community `C` (`|C| ≥ 2`), `localEpidemicThreshold G C` is
strictly positive. -/
theorem localEpidemicThreshold_pos_of_connected (G : SimpleGraph V)
    (C : Set V) [Fintype C] [DecidableRel (G.induce C).Adj]
    [Nontrivial C] (hC : (G.induce C).Connected) :
    0 < localEpidemicThreshold G C := by
  rw [localEpidemicThreshold_def]
  exact Connected.globalEpidemicThreshold_pos hC

/-- On any nontrivial connected community `C` (`|C| ≥ 2`), `localEpidemicThreshold G C ≤ 1`. -/
theorem localEpidemicThreshold_le_one (G : SimpleGraph V)
    (C : Set V) [Fintype C] [DecidableRel (G.induce C).Adj]
    [Nontrivial C] (hC : (G.induce C).Connected) :
    localEpidemicThreshold G C ≤ 1 := by
  rw [localEpidemicThreshold_def]
  exact Connected.globalEpidemicThreshold_le_one hC

/-- Any community partition of a nonempty vertex type has at least one community (`0 < K`). -/
theorem IsCommunityPartition.pos_card [Nonempty V] {G : SimpleGraph V} {K : ℕ}
    {C : Fin K → Set V} (hC : IsCommunityPartition G C) :
    0 < K := by
  by_contra h0
  have hK : K = 0 := by omega
  subst hK
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : v ∈ (⋃ g : Fin 0, C g) := by
    rw [hC.iUnion_eq_univ]
    trivial
  simp at hv

/-- Any community partition of a nonempty vertex type forces `Nontrivial V` (`|V| ≥ 2`). -/
theorem IsCommunityPartition.nontrivial_vertex [Nonempty V] {G : SimpleGraph V} {K : ℕ}
    {C : Fin K → Set V} (hC : IsCommunityPartition G C) :
    Nontrivial V := by
  let g : Fin K := ⟨0, hC.pos_card⟩
  obtain ⟨a, b, hab⟩ := (hC.nontrivial g).exists_pair_ne
  exact ⟨⟨a.1, b.1, fun h ↦ hab (Subtype.ext h)⟩⟩

/-- Ascending monotonicity `τ_{(1)} ≤ τ_{(2)} ≤ ⋯ ≤ τ_{(K)}` of
`sortedEpidemicThresholdSet`. -/
theorem sortedEpidemicThresholdSet_monotone (G : SimpleGraph V)
    {K : ℕ} (C : Fin K → Set V)
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj] :
    Monotone (sortedEpidemicThresholdSet G C) := by
  have hfun : sortedEpidemicThresholdSet G C =
      fun g ↦ epidemicThresholdTuple G C (Tuple.sort (epidemicThresholdTuple G C) g) :=
    funext (sortedEpidemicThresholdSet_def G C)
  rw [hfun]
  exact Tuple.monotone_sort (epidemicThresholdTuple G C)

/-- Every entry of the sorted epidemic threshold set of a community partition is strictly
positive. -/
theorem sortedEpidemicThresholdSet_pos (G : SimpleGraph V)
    {K : ℕ} {C : Fin K → Set V}
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj]
    (hC : IsCommunityPartition G C) (g : Fin K) :
    0 < sortedEpidemicThresholdSet G C g := by
  rw [sortedEpidemicThresholdSet_def, epidemicThresholdTuple_def]
  let idx := Tuple.sort (epidemicThresholdTuple G C) g
  have := hC.nontrivial idx
  exact localEpidemicThreshold_pos_of_connected G (C idx) (hC.connected idx)

/-- The minimum community threshold `τ_{(1)}` is bounded above by every `τ_{(g)}` in the sorted
epidemic threshold set. -/
theorem sortedEpidemicThresholdSet_zero_le (G : SimpleGraph V)
    {K : ℕ} (C : Fin K → Set V)
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj] (g : Fin K) :
    sortedEpidemicThresholdSet G C (Fin.mk 0 g.pos) ≤ sortedEpidemicThresholdSet G C g :=
  sortedEpidemicThresholdSet_monotone G C (Nat.zero_le _)

/-- Evaluating `sortedEpidemicThresholdSet G C` at the inverse sorting index recovers
`localEpidemicThreshold G (C g)`. -/
theorem sortedEpidemicThresholdSet_perm_apply (G : SimpleGraph V)
    {K : ℕ} (C : Fin K → Set V)
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj] (g : Fin K) :
    sortedEpidemicThresholdSet G C ((Tuple.sort (epidemicThresholdTuple G C)).symm g) =
      localEpidemicThreshold G (C g) := by
  rw [sortedEpidemicThresholdSet_def, Equiv.apply_symm_apply, epidemicThresholdTuple_def]

/-- Every 1-based ordinal rank `communityRank G C g` lies in `[1, K]`. -/
theorem communityRank_mem_Icc (G : SimpleGraph V)
    {K : ℕ} (C : Fin K → Set V)
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj] (g : Fin K) :
    communityRank G C g ∈ Set.Icc 1 K := by
  rw [communityRank_def]
  have hlt := ((Tuple.sort (epidemicThresholdTuple G C)).symm g).isLt
  exact ⟨Nat.succ_le_succ (Nat.zero_le _), hlt⟩

/-- `communityRank G C` is injective on `Fin K`. -/
theorem communityRank_injective (G : SimpleGraph V)
    {K : ℕ} (C : Fin K → Set V)
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj] :
    Function.Injective (communityRank G C) := by
  intro g₁ g₂ h
  rw [communityRank_def, communityRank_def] at h
  exact (Tuple.sort (epidemicThresholdTuple G C)).symm.injective (Fin.ext (by omega))

/-- Indexing `sortedEpidemicThresholdSet G C` at `communityRank G C g - 1` yields
`localEpidemicThreshold G (C g)`. -/
theorem sortedEpidemicThresholdSet_communityRank_sub_one (G : SimpleGraph V)
    {K : ℕ} (C : Fin K → Set V)
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj] (g : Fin K) :
    sortedEpidemicThresholdSet G C
        ⟨communityRank G C g - 1,
          (Nat.sub_lt (communityRank_mem_Icc G C g).1 Nat.one_pos).trans_le
            (communityRank_mem_Icc G C g).2⟩ =
      localEpidemicThreshold G (C g) := by
  have hidx :
      (⟨communityRank G C g - 1,
          (Nat.sub_lt (communityRank_mem_Icc G C g).1 Nat.one_pos).trans_le
            (communityRank_mem_Icc G C g).2⟩ : Fin K) =
        (Tuple.sort (epidemicThresholdTuple G C)).symm g := by
    ext
    dsimp only
    rw [communityRank_def]
    simp
  rw [hidx]
  exact sortedEpidemicThresholdSet_perm_apply G C g

/-- `communityRank G C g₁ ≤ communityRank G C g₂` implies `τ_{g₁} ≤ τ_{g₂}`. -/
theorem monotone_localEpidemicThreshold_of_communityRank_le (G : SimpleGraph V)
    {K : ℕ} (C : Fin K → Set V)
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj]
    {g₁ g₂ : Fin K} (h : communityRank G C g₁ ≤ communityRank G C g₂) :
    localEpidemicThreshold G (C g₁) ≤ localEpidemicThreshold G (C g₂) := by
  rw [← sortedEpidemicThresholdSet_communityRank_sub_one G C g₁,
    ← sortedEpidemicThresholdSet_communityRank_sub_one G C g₂]
  exact sortedEpidemicThresholdSet_monotone G C (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right h 1))

/-- Strict ordering `τ_{g₁} < τ_{g₂}` forces `communityRank G C g₁ < communityRank G C g₂`. -/
theorem communityRank_lt_of_localEpidemicThreshold_lt (G : SimpleGraph V)
    {K : ℕ} (C : Fin K → Set V)
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj]
    {g₁ g₂ : Fin K} (hlt : localEpidemicThreshold G (C g₁) < localEpidemicThreshold G (C g₂)) :
    communityRank G C g₁ < communityRank G C g₂ := by
  by_contra hnot
  have hle : communityRank G C g₂ ≤ communityRank G C g₁ := Nat.le_of_not_lt hnot
  exact absurd (monotone_localEpidemicThreshold_of_communityRank_le G C hle) (not_le_of_gt hlt)

end ThresholdProfile

/-! ### 2. Block-Matrix Permutation Similarity and Theorem 1 -/

section BlockSimilarityAndTheorem1

variable {V : Type*}

/-- Partition equivalence `C ⊕ {v : V // v ∉ C} ≃ V` reindexing vertices so that community `C`
occupies the leading block. -/
def communityBlockEquiv (C : Set V) [DecidablePred (· ∈ C)] :
    C ⊕ {v : V // v ∉ C} ≃ V :=
  Equiv.sumCompl (· ∈ C)

@[simp]
theorem communityBlockEquiv_inl (C : Set V) [DecidablePred (· ∈ C)] (u : C) :
    communityBlockEquiv C (Sum.inl u) = u.1 := by
  rfl

@[simp]
theorem communityBlockEquiv_inr (C : Set V) [DecidablePred (· ∈ C)] (w : {v : V // v ∉ C}) :
    communityBlockEquiv C (Sum.inr w) = w.1 := by
  rfl

/-- Orthogonal permutation matrix `P : Matrix V (C ⊕ {v : V // v ∉ C}) ℝ` grouping the
vertices of `C` into the leading contiguous block. -/
def communityPermMatrix [DecidableEq V] (C : Set V) [DecidablePred (· ∈ C)] :
    Matrix V (C ⊕ {v : V // v ∉ C}) ℝ :=
  Matrix.of fun v x ↦ if v = communityBlockEquiv C x then 1 else 0

/-- Definitional expansion of `communityPermMatrix`. -/
theorem communityPermMatrix_def [DecidableEq V] (C : Set V) [DecidablePred (· ∈ C)] :
    communityPermMatrix C =
      Matrix.of fun v x ↦ if v = communityBlockEquiv C x then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `communityPermMatrix`. -/
@[simp]
theorem communityPermMatrix_apply [DecidableEq V] (C : Set V) [DecidablePred (· ∈ C)]
    (v : V) (x : C ⊕ {v : V // v ∉ C}) :
    communityPermMatrix C v x = if v = communityBlockEquiv C x then 1 else 0 := by
  rfl

/-- Column orthogonality `Pᵀ * P = 1` of the community permutation matrix `P`. -/
theorem communityPermMatrix_transpose_mul_self [Fintype V] [DecidableEq V]
    (C : Set V) [DecidablePred (· ∈ C)] :
    (communityPermMatrix C)ᵀ * communityPermMatrix C = 1 := by
  classical
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, communityPermMatrix_apply, Matrix.one_apply]
  have hsum :
      (∑ v : V, (if v = communityBlockEquiv C x then (1 : ℝ) else 0) *
        (if v = communityBlockEquiv C y then 1 else 0)) =
      if communityBlockEquiv C x = communityBlockEquiv C y then 1 else 0 := by
    rw [Finset.sum_eq_single (communityBlockEquiv C x)]
    · simp
    · intro v _ hv
      simp [hv]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum]
  by_cases hxy : x = y
  · simp [hxy]
  · have hexy : communityBlockEquiv C x ≠ communityBlockEquiv C y :=
      (communityBlockEquiv C).injective.ne hxy
    simp [hxy, hexy]

/-- Row orthogonality `P * Pᵀ = 1` of the community permutation matrix `P`. -/
theorem communityPermMatrix_mul_transpose_self [Fintype V] [DecidableEq V]
    (C : Set V) [Fintype C] [DecidablePred (· ∈ C)] :
    communityPermMatrix C * (communityPermMatrix C)ᵀ = 1 := by
  classical
  ext v w
  simp only [Matrix.mul_apply, Matrix.transpose_apply, communityPermMatrix_apply, Matrix.one_apply]
  have hsum :
      (∑ x : C ⊕ {v : V // v ∉ C},
        (if v = communityBlockEquiv C x then (1 : ℝ) else 0) *
          (if w = communityBlockEquiv C x then 1 else 0)) =
      if v = w then 1 else 0 := by
    rw [Finset.sum_eq_single ((communityBlockEquiv C).symm v)]
    · simp [eq_comm]
    · intro x _ hx
      have hvx : v ≠ communityBlockEquiv C x := fun h ↦
        hx ((communityBlockEquiv C).symm_apply_eq.mpr h).symm
      simp [hvx]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  exact hsum

/-- The bipartite cut matrix `R : Matrix C {v : V // v ∉ C} ℝ` encoding inter-community edges
connecting `C` to `V \ C`. -/
def communityCutMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (C : Set V) :
    Matrix C {v : V // v ∉ C} ℝ :=
  Matrix.of fun u w ↦ G.adjMatrix ℝ u.1 w.1

/-- Definitional expansion of `communityCutMatrix`. -/
theorem communityCutMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (C : Set V) :
    communityCutMatrix G C = Matrix.of fun u w ↦ G.adjMatrix ℝ u.1 w.1 := by
  rfl

/-- Entrywise evaluation of `communityCutMatrix`. -/
@[simp]
theorem communityCutMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (C : Set V)
    (u : C) (w : {v : V // v ∉ C}) :
    communityCutMatrix G C u w = G.adjMatrix ℝ u.1 w.1 := by
  rfl

/-- Entrywise formula `(Pᵀ * A * P) x y = A (e x) (e y)` for the permuted adjacency matrix
`Â = Pᵀ * A * P`. -/
theorem communityPermutedAdjMatrix_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Set V) [DecidablePred (· ∈ C)]
    (x y : C ⊕ {v : V // v ∉ C}) :
    ((communityPermMatrix C)ᵀ * G.adjMatrix ℝ * communityPermMatrix C) x y =
      G.adjMatrix ℝ (communityBlockEquiv C x) (communityBlockEquiv C y) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, communityPermMatrix_apply]
  have houter :
      (∑ k : V,
        (∑ v : V, (if v = communityBlockEquiv C x then (1 : ℝ) else 0) * G.adjMatrix ℝ v k) *
          (if k = communityBlockEquiv C y then 1 else 0)) =
      ∑ v : V,
        (if v = communityBlockEquiv C x then (1 : ℝ) else 0) *
          G.adjMatrix ℝ v (communityBlockEquiv C y) := by
    rw [Finset.sum_eq_single (communityBlockEquiv C y)]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [houter, Finset.sum_eq_single (communityBlockEquiv C x)]
  · simp
  · intro v _ hv
    simp [hv]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Block decomposition of the permuted adjacency matrix `Â = Pᵀ * A * P` into the community
induced adjacency matrix `A_C`, the bipartite cut matrix `R`, `Rᵀ`, and the complement adjacency
matrix `A_{Cᶜ}`. -/
theorem communityPermutedAdjMatrix_eq_fromBlocks [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Set V) [DecidablePred (· ∈ C)]
    [DecidableRel (G.induce C).Adj] [DecidableRel (G.induce Cᶜ).Adj] :
    (communityPermMatrix C)ᵀ * G.adjMatrix ℝ * communityPermMatrix C =
      Matrix.fromBlocks ((G.induce C).adjMatrix ℝ) (communityCutMatrix G C)
        (communityCutMatrix G C)ᵀ ((G.induce Cᶜ).adjMatrix ℝ) := by
  ext x y
  rw [communityPermutedAdjMatrix_apply]
  cases x with
  | inl u₁ =>
    cases y with
    | inl u₂ =>
      simp only [communityBlockEquiv_inl, Matrix.fromBlocks_apply₁₁, SimpleGraph.adjMatrix_apply,
        SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
    | inr w₂ =>
      simp only [communityBlockEquiv_inl, communityBlockEquiv_inr, Matrix.fromBlocks_apply₁₂,
        communityCutMatrix_apply]
  | inr w₁ =>
    cases y with
    | inl u₂ =>
      simp only [communityBlockEquiv_inr, communityBlockEquiv_inl, Matrix.fromBlocks_apply₂₁,
        Matrix.transpose_apply, communityCutMatrix_apply, SimpleGraph.adjMatrix_apply, adj_comm]
    | inr w₂ =>
      simp only [communityBlockEquiv_inr, Matrix.fromBlocks_apply₂₂, SimpleGraph.adjMatrix_apply,
        SimpleGraph.comap_adj, Function.Embedding.coe_subtype]

/-- Symmetry of the permuted adjacency matrix `Â = Pᵀ * A * P`. -/
theorem communityPermutedAdjMatrix_isSymm [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Set V) [DecidablePred (· ∈ C)] :
    ((communityPermMatrix C)ᵀ * G.adjMatrix ℝ * communityPermMatrix C).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, communityPermutedAdjMatrix_apply, SimpleGraph.adjMatrix_apply,
    adj_comm]

/-- Hermiticity of the real symmetric permuted adjacency matrix `Â = Pᵀ * A * P`. -/
theorem communityPermutedAdjMatrix_isHermitian [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Set V) [DecidablePred (· ∈ C)] :
    ((communityPermMatrix C)ᵀ * G.adjMatrix ℝ * communityPermMatrix C).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (communityPermutedAdjMatrix_isSymm G C)

/-- Entrywise nonnegativity of the permuted adjacency matrix `Â = Pᵀ * A * P`. -/
theorem communityPermutedAdjMatrix_nonneg [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Set V) [DecidablePred (· ∈ C)]
    (x y : C ⊕ {v : V // v ∉ C}) :
    0 ≤ ((communityPermMatrix C)ᵀ * G.adjMatrix ℝ * communityPermMatrix C) x y := by
  rw [communityPermutedAdjMatrix_apply]
  simp only [SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

/-- Reindexing identity `Pᵀ * A * P = Matrix.reindex e.symm e.symm A`. -/
theorem communityPermutedAdjMatrix_eq_reindex [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Set V) [DecidablePred (· ∈ C)] :
    (communityPermMatrix C)ᵀ * G.adjMatrix ℝ * communityPermMatrix C =
      Matrix.reindex (communityBlockEquiv C).symm (communityBlockEquiv C).symm
        (G.adjMatrix ℝ) := by
  ext x y
  rw [communityPermutedAdjMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm]

/-- Characteristic polynomial invariance `(Pᵀ * A * P).charpoly = A.charpoly`. -/
theorem permutedAdjMatrix_charpoly_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Set V) [Fintype C] [DecidablePred (· ∈ C)] :
    ((communityPermMatrix C)ᵀ * G.adjMatrix ℝ * communityPermMatrix C).charpoly =
      (G.adjMatrix ℝ).charpoly := by
  classical
  rw [communityPermutedAdjMatrix_eq_reindex, Matrix.charpoly_reindex]

/-- Spectrum invariance `spectrum ℝ (Pᵀ * A * P) = spectrum ℝ A` under orthogonal permutation
similarity. -/
theorem permutedAdjMatrix_spectrum_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Set V) [Fintype C] [DecidablePred (· ∈ C)] :
    spectrum ℝ ((communityPermMatrix C)ᵀ * G.adjMatrix ℝ * communityPermMatrix C) =
      spectrum ℝ (G.adjMatrix ℝ) := by
  classical
  rw [communityPermutedAdjMatrix_eq_reindex,
    ← congrFun (Matrix.coe_reindexAlgEquiv ℝ ℝ (communityBlockEquiv C).symm) (G.adjMatrix ℝ)]
  exact AlgEquiv.spectrum_eq
    (Matrix.reindexAlgEquiv ℝ ℝ (communityBlockEquiv C).symm) (G.adjMatrix ℝ)

/-- Ordered eigenvalue invariance `eigenvaluesInc (Pᵀ * A * P) = eigenvaluesInc A ∘ cast`. -/
theorem permutedAdjMatrix_eigenvaluesInc_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Set V) [Fintype C] [DecidablePred (· ∈ C)]
    (i : Fin (Fintype.card (C ⊕ {v : V // v ∉ C}))) :
    (communityPermutedAdjMatrix_isHermitian G C).eigenvaluesInc i =
      (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvaluesInc
        (Fin.cast (Fintype.card_congr (communityBlockEquiv C)) i) := by
  classical
  let hA : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr
    (communityPermutedAdjMatrix_eq_reindex G C)
    (communityPermutedAdjMatrix_isHermitian G C)
    (hA.reindex (communityBlockEquiv C).symm)
  rw [congrFun hcongr i, hA.eigenvaluesInc_reindex (communityBlockEquiv C).symm i]

/-- Variational Rayleigh-quotient characterization `λ₁(A) = sup_{x ≠ 0} (xᵀ A x) / (xᵀ x)` for
any nonempty finite simple graph `G`. -/
theorem adjSpectralRadius_eq_sSup_rayleighQuotient [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius =
      sSup {r : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ Matrix.rayleighQuotient (G.adjMatrix ℝ) x = r} := by
  classical
  let S : Set ℝ :=
    {r : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ Matrix.rayleighQuotient (G.adjMatrix ℝ) x = r}
  have hsymm : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix (α := ℝ)
  have hherm : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsymm
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hlast :
      hherm.eigenvaluesInc ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
        G.adjSpectralRadius := by
    rw [SimpleGraph.adjSpectralRadius_def,
      hsymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hnn,
      hsymm.maxEigenvalue_eq_eigenvalues₀_zero, Matrix.IsHermitian.eigenvaluesInc_def]
    refine congrArg hherm.eigenvalues₀ (Fin.ext ?_)
    simp only [Fin.val_rev]
    omega
  have hne_S : S.Nonempty := by
    let x : V → ℝ := fun _ ↦ 1
    have hx : x ≠ 0 := by
      intro h0
      obtain ⟨i₀⟩ := ‹Nonempty V›
      simpa [x] using congrFun h0 i₀
    exact ⟨Matrix.rayleighQuotient (G.adjMatrix ℝ) x, x, hx, rfl⟩
  have hub : ∀ r ∈ S, r ≤ G.adjSpectralRadius := by
    rintro r ⟨x, hx, rfl⟩
    exact (hherm.rayleighQuotient_le_eigenvaluesInc_last hx).trans_eq hlast
  have hsSup_le : sSup S ≤ G.adjSpectralRadius := csSup_le hne_S hub
  have hmem : G.adjSpectralRadius ∈ S := by
    obtain ⟨v, -, hv_dot, hv_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_dot
    refine ⟨v, hv_ne, ?_⟩
    rw [Matrix.rayleighQuotient_def, hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one,
      div_one]
  exact le_antisymm (le_csSup ⟨G.adjSpectralRadius, hub⟩ hmem) hsSup_le

/-- Zero-padded extension `ũ = [u, 0]ᵀ : C ⊕ {v : V // v ∉ C} → ℝ` of a community vector
`u : C → ℝ`. -/
def zeroPadCommunityVec (C : Set V) (u : C → ℝ) : C ⊕ {v : V // v ∉ C} → ℝ :=
  Sum.elim u 0

/-- Definitional expansion of `zeroPadCommunityVec`. -/
theorem zeroPadCommunityVec_def (C : Set V) (u : C → ℝ) :
    zeroPadCommunityVec C u = Sum.elim u 0 := by
  rfl

@[simp]
theorem zeroPadCommunityVec_inl (C : Set V) (u : C → ℝ) (i : C) :
    zeroPadCommunityVec C u (Sum.inl i) = u i := by
  rfl

@[simp]
theorem zeroPadCommunityVec_inr (C : Set V) (u : C → ℝ) (w : {v : V // v ∉ C}) :
    zeroPadCommunityVec C u (Sum.inr w) = 0 := by
  rfl

/-- Zero-padding preserves nonvanishing (`u ≠ 0 → zeroPadCommunityVec C u ≠ 0`). -/
theorem zeroPadCommunityVec_ne_zero {C : Set V} {u : C → ℝ} (hu : u ≠ 0) :
    zeroPadCommunityVec C u ≠ 0 := by
  intro h0
  apply hu
  ext i
  simpa only [zeroPadCommunityVec_inl, Pi.zero_apply] using congrFun h0 (Sum.inl i)

/-- Quadratic form identity `ũᵀ Â ũ = uᵀ A_C u` for the zero-padded vector `ũ` and
block-permuted adjacency matrix `Â = Pᵀ * A * P`. -/
theorem zeroPadCommunityVec_dotProduct_permutedAdjMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Set V) [Fintype C]
    [DecidablePred (· ∈ C)] [DecidableRel (G.induce C).Adj]
    (u : C → ℝ) :
    zeroPadCommunityVec C u ⬝ᵥ
      (((communityPermMatrix C)ᵀ * G.adjMatrix ℝ * communityPermMatrix C) *ᵥ
        zeroPadCommunityVec C u) =
      u ⬝ᵥ ((G.induce C).adjMatrix ℝ *ᵥ u) := by
  classical
  rw [communityPermutedAdjMatrix_eq_fromBlocks, Matrix.fromBlocks_mulVec,
    Matrix.dotProduct_block, zeroPadCommunityVec_def]
  have hinl : (Sum.elim u (0 : {v : V // v ∉ C} → ℝ)) ∘ Sum.inl = u := rfl
  have hinr : (Sum.elim u (0 : {v : V // v ∉ C} → ℝ)) ∘ Sum.inr = 0 := rfl
  simp [hinl, hinr]

/-- Euclidean squared-norm identity `ũᵀ ũ = uᵀ u` for the zero-padded vector `ũ`. -/
theorem zeroPadCommunityVec_dotProduct_self (C : Set V) [Fintype C]
    [Fintype {v : V // v ∉ C}] (u : C → ℝ) :
    zeroPadCommunityVec C u ⬝ᵥ zeroPadCommunityVec C u = u ⬝ᵥ u := by
  rw [zeroPadCommunityVec_def, Matrix.dotProduct_block]
  have hinl : (Sum.elim u (0 : {v : V // v ∉ C} → ℝ)) ∘ Sum.inl = u := rfl
  have hinr : (Sum.elim u (0 : {v : V // v ∉ C} → ℝ)) ∘ Sum.inr = 0 := rfl
  simp [hinl, hinr]

/-- Rayleigh quotient invariance `R(Â, ũ) = R(A_C, u)` under zero-padding. -/
theorem rayleighQuotient_permutedAdjMatrix_zeroPad [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Set V) [Fintype C]
    [DecidablePred (· ∈ C)] [DecidableRel (G.induce C).Adj]
    (u : C → ℝ) :
    Matrix.rayleighQuotient
      ((communityPermMatrix C)ᵀ * G.adjMatrix ℝ * communityPermMatrix C)
      (zeroPadCommunityVec C u) =
      Matrix.rayleighQuotient ((G.induce C).adjMatrix ℝ) u := by
  rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def,
    zeroPadCommunityVec_dotProduct_permutedAdjMatrix,
    zeroPadCommunityVec_dotProduct_self]

/-- Spectral radius invariance `ρ(Â) = ρ(A)` under orthogonal permutation similarity
`Â = Pᵀ * A * P`. -/
theorem permutedAdjMatrix_realSpectralRadius_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Set V) [Fintype C]
    [DecidablePred (· ∈ C)] :
    ((communityPermMatrix C)ᵀ * G.adjMatrix ℝ * communityPermMatrix C).realSpectralRadius =
      G.adjSpectralRadius := by
  classical
  let Ghat : SimpleGraph (C ⊕ {v : V // v ∉ C}) := G.comap (communityBlockEquiv C)
  have hAhat_eq :
      (communityPermMatrix C)ᵀ * G.adjMatrix ℝ * communityPermMatrix C = Ghat.adjMatrix ℝ := by
    ext x y
    rw [communityPermutedAdjMatrix_apply]
    simp [Ghat, SimpleGraph.adjMatrix_apply]
  have he : Ghat ≃g G := { toEquiv := communityBlockEquiv C, map_rel_iff' := Iff.rfl }
  rw [hAhat_eq, ← SimpleGraph.adjSpectralRadius_def]
  exact SimpleGraph.Iso.adjSpectralRadius_eq he

/-- Spectral radius monotonicity `λ₁(A_C) ≤ λ₁(A)` proved via the zero-padded eigenvector
`ũ = [u, 0]ᵀ` of `A_C` and the Rayleigh quotient upper bound on `Â = Pᵀ * A * P`. -/
theorem adjSpectralRadius_induce_le_via_block [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Set V) [Fintype C] [DecidableRel (G.induce C).Adj] :
    (G.induce C).adjSpectralRadius ≤ G.adjSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty C with hC | hC
  · rw [SimpleGraph.adjSpectralRadius_isEmpty]
    exact G.adjSpectralRadius_nonneg
  · have : Nonempty (C ⊕ {v : V // v ∉ C}) := inferInstance
    obtain ⟨u, -, hu_dot, hu_eig⟩ :=
      (G.induce C).exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_dot
    have hutilde_ne : zeroPadCommunityVec C u ≠ 0 := zeroPadCommunityVec_ne_zero hu_ne
    have hray_C :
        Matrix.rayleighQuotient ((G.induce C).adjMatrix ℝ) u =
          (G.induce C).adjSpectralRadius := by
      rw [Matrix.rayleighQuotient_def, hu_eig, dotProduct_smul, smul_eq_mul, hu_dot, mul_one,
        div_one]
    let Ahat := (communityPermMatrix C)ᵀ * G.adjMatrix ℝ * communityPermMatrix C
    have hsymm : Ahat.IsSymm := communityPermutedAdjMatrix_isSymm G C
    have hherm : Ahat.IsHermitian := communityPermutedAdjMatrix_isHermitian G C
    have hray_le :
        Matrix.rayleighQuotient Ahat (zeroPadCommunityVec C u) ≤
          hherm.eigenvaluesInc
            ⟨Fintype.card (C ⊕ {v : V // v ∉ C}) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
      hherm.rayleighQuotient_le_eigenvaluesInc_last hutilde_ne
    have hray_eq :
        Matrix.rayleighQuotient Ahat (zeroPadCommunityVec C u) =
          (G.induce C).adjSpectralRadius :=
      (rayleighQuotient_permutedAdjMatrix_zeroPad G C u).trans hray_C
    rw [hray_eq] at hray_le
    have hlast_eq :
        hherm.eigenvaluesInc
          ⟨Fintype.card (C ⊕ {v : V // v ∉ C}) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
        Ahat.realSpectralRadius := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def,
        hsymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg
          (communityPermutedAdjMatrix_nonneg G C),
        hsymm.maxEigenvalue_eq_eigenvalues₀_zero]
      refine congrArg hherm.eigenvalues₀ (Fin.ext ?_)
      simp only [Fin.val_rev]
      omega
    rw [hlast_eq] at hray_le
    exact hray_le.trans_eq (permutedAdjMatrix_realSpectralRadius_eq G C)

/-- Whenever a community `C` has strictly positive induced spectral radius `0 < λ₁(A_C)`, its
local epidemic threshold `τ_C = 1 / λ₁(A_C)` is greater than or equal to the global epidemic
threshold `τ = 1 / λ₁(A)`: `τ ≤ τ_C`. -/
theorem localEpidemicThreshold_ge_globalEpidemicThreshold [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Set V) [Fintype C] [DecidableRel (G.induce C).Adj]
    (hpos : 0 < (G.induce C).adjSpectralRadius) :
    globalEpidemicThreshold G ≤ localEpidemicThreshold G C := by
  rw [localEpidemicThreshold_def, globalEpidemicThreshold_def, globalEpidemicThreshold_def]
  exact inv_anti₀ hpos (adjSpectralRadius_induce_le_via_block G C)

/-- On any nontrivial connected community `C` (`|C| ≥ 2`), the local epidemic threshold
satisfies `τ ≤ τ_C`. -/
theorem Connected.localEpidemicThreshold_ge_globalEpidemicThreshold [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Set V) [Fintype C] [DecidableRel (G.induce C).Adj]
    [Nontrivial C] (hC : (G.induce C).Connected) :
    globalEpidemicThreshold G ≤ localEpidemicThreshold G C :=
  Papers.arxiv_2607_14048.localEpidemicThreshold_ge_globalEpidemicThreshold G C
    (zero_lt_one.trans_le (Connected.one_le_adjSpectralRadius hC))

/-- For every community partition `C : Fin K → Set V`, the global epidemic threshold `τ` bounds
every entry `τ_{(g)}` of the sorted epidemic threshold set from below (`τ ≤ τ_{(g)}`). -/
theorem globalEpidemicThreshold_le_sortedEpidemicThresholdSet [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {K : ℕ} {C : Fin K → Set V}
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj]
    (hC : IsCommunityPartition G C) (g : Fin K) :
    globalEpidemicThreshold G ≤ sortedEpidemicThresholdSet G C g := by
  rw [sortedEpidemicThresholdSet_def, epidemicThresholdTuple_def]
  let idx := Tuple.sort (epidemicThresholdTuple G C) g
  have := hC.nontrivial idx
  exact Connected.localEpidemicThreshold_ge_globalEpidemicThreshold G (C idx) (hC.connected idx)

/-- For every community partition `C : Fin K → Set V`, `τ ≤ τ_{(1)} ≤ ⋯ ≤ τ_{(K)}`. -/
theorem globalEpidemicThreshold_le_sortedEpidemicThresholdSet_and_monotone [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {K : ℕ} {C : Fin K → Set V}
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj]
    (hC : IsCommunityPartition G C) :
    (∀ g : Fin K, globalEpidemicThreshold G ≤ sortedEpidemicThresholdSet G C g) ∧
      Monotone (sortedEpidemicThresholdSet G C) :=
  ⟨globalEpidemicThreshold_le_sortedEpidemicThresholdSet G hC,
    sortedEpidemicThresholdSet_monotone G C⟩

end BlockSimilarityAndTheorem1

/-! ### 3. Epidemic Containment and Outbreak Corollaries -/

section Corollaries

variable {V : Type*}

/-- If the effective spreading rate `β / δ` lies strictly below the global epidemic threshold
`τ`, then it also lies strictly below the local epidemic threshold `τ_C` of every nontrivial
connected community `C`. -/
theorem lt_localEpidemicThreshold_of_lt_globalEpidemicThreshold [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Set V) [Fintype C] [DecidableRel (G.induce C).Adj]
    [Nontrivial C] (hC : (G.induce C).Connected)
    {β δ : ℝ} (hlt : effectiveSpreadingRate β δ < globalEpidemicThreshold G) :
    effectiveSpreadingRate β δ < localEpidemicThreshold G C :=
  hlt.trans_le (Connected.localEpidemicThreshold_ge_globalEpidemicThreshold G C hC)

/-- If an epidemic cannot break out across the entire network (`β / δ < τ`), then the independent
SIS dynamics on any nontrivial connected community `C` dies out exponentially over time
(`DiesOutExponentially (G.induce C) β δ`). -/
theorem diesOutExponentially_community_of_lt_globalEpidemicThreshold [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Set V) [Fintype C] [DecidableRel (G.induce C).Adj]
    [Nontrivial C] (hC : (G.induce C).Connected)
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlt : effectiveSpreadingRate β δ < globalEpidemicThreshold G) :
    DiesOutExponentially (G.induce C) β δ := by
  have hltC : effectiveSpreadingRate β δ < globalEpidemicThreshold (G.induce C) := by
    rw [← localEpidemicThreshold_def]
    exact lt_localEpidemicThreshold_of_lt_globalEpidemicThreshold G C hC hlt
  exact Connected.diesOutExponentially_of_lt_globalEpidemicThreshold hC hβ₀ hβ₁ hδ₀ hδ₁ hltC

/-- If `β / δ < τ`, then the epidemic dies out exponentially on every community `C g` in a
community partition `C : Fin K → Set V`. -/
theorem diesOutExponentially_all_communities_of_lt_globalEpidemicThreshold [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {K : ℕ} {C : Fin K → Set V}
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj]
    (hC : IsCommunityPartition G C)
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlt : effectiveSpreadingRate β δ < globalEpidemicThreshold G) (g : Fin K) :
    DiesOutExponentially (G.induce (C g)) β δ := by
  have := hC.nontrivial g
  exact diesOutExponentially_community_of_lt_globalEpidemicThreshold G (C g) (hC.connected g)
    hβ₀ hβ₁ hδ₀ hδ₁ hlt

/-- If there exists a community `C_g` in a community partition `C : Fin K → Set V` whose local
epidemic threshold is exceeded by the effective spreading rate (`τ_g < β / δ`), then the global
epidemic threshold is also exceeded (`τ < β / δ`). -/
theorem gt_globalEpidemicThreshold_of_exists_gt_localEpidemicThreshold [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {K : ℕ} {C : Fin K → Set V}
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj]
    (hC : IsCommunityPartition G C) {β δ : ℝ}
    (hex : ∃ g : Fin K, localEpidemicThreshold G (C g) < effectiveSpreadingRate β δ) :
    globalEpidemicThreshold G < effectiveSpreadingRate β δ := by
  obtain ⟨g, hg⟩ := hex
  have := hC.nontrivial g
  exact (Connected.localEpidemicThreshold_ge_globalEpidemicThreshold G (C g)
    (hC.connected g)).trans_lt hg

/-- On any connected network `G` with community partition `C : Fin K → Set V`, if there exists a
community `C_g` with `τ_g < β / δ`, then an outbreak persists across the entire global network
(`PersistsOverTime G β δ`). -/
theorem persistsOverTime_global_of_exists_community_outbreak [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {K : ℕ} {C : Fin K → Set V}
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj]
    (hC : IsCommunityPartition G C)
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hex : ∃ g : Fin K, localEpidemicThreshold G (C g) < effectiveSpreadingRate β δ) :
    PersistsOverTime G β δ := by
  have : Nonempty V := hG.nonempty
  have : Nontrivial V := hC.nontrivial_vertex
  exact Connected.persistsOverTime_of_gt_globalEpidemicThreshold hG hβ₀ hβ₁ hδ₀ hδ₁
    (gt_globalEpidemicThreshold_of_exists_gt_localEpidemicThreshold G hC hex)

end Corollaries

end Papers.arxiv_2607_14048
