module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather, "Spectral Properties of
   Zero-Divisor Graphs of Truncated Polynomial Rings", arXiv:2604.03101,
   https://arxiv.org/abs/2604.03101v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather,
"Spectral Properties of Zero-Divisor Graphs of Truncated Polynomial Rings",
arXiv:2604.03101 (v1), https://arxiv.org/abs/2604.03101v1.
Original paper copyright (c) 2026 Bilal Ahmad Rather, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2604_03101/README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.DiameterTwo
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2604_03101.QuotientMatrices

/-!
# Unified Spectral Decomposition for Zero-Divisor Graphs of Truncated Polynomial Rings

This module bridges the combinatorial minimal-degree stratification (`TruncatedPolyRing`) and the
equitable quotient matrices (`QuotientMatrices`) with the shifted block-equitable characteristic
polynomial factorization (`PaperLib.LinearAlgebra.Matrix.EquitablePartition`) and spectral
multiset API (`PaperLib.Combinatorics.DistanceSpectrum.DiameterTwo`) for the zero-divisor graph
$\Gamma(R)$ of $R = \mathbb{Z}_p[X] / \langle X^c \rangle$ (`TruncatedPoly p c`) for every prime
$p$ and exponent $c \ge 2$:

1. **Invariant stratum subspaces ($W_i$ and $U_0$)**: explicit action of $A_\alpha(\Gamma(R))$ on
   the zero-sum stratum subspaces $W_i$ (`TruncatedPoly.stratumZeroSumSubspace`, eigenvalue
   $\lambda_i(\alpha)$) and the block-constant subspace $U_0$ (`TruncatedPoly.stratumConstSubspace`,
   represented by the quotient matrix $B(\alpha)$).
2. **Block-equitable matrix reindexing**: reindexing $A(\Gamma(R))$, $A_\alpha(\Gamma(R))$,
   $Q(\Gamma(R))$, and $L(\Gamma(R))$ along `TruncatedPoly.stratumSizeEquiv` yields explicit
   diagonal-perturbed block-equitable matrices.
3. **Unified $A_\alpha$, adjacency, signless Laplacian, and Laplacian spectra**: exact
   characteristic-polynomial factorizations, real splitting and root-count identities for the
   $(c - 1) \times (c - 1)$ quotient matrices, full spectrum multisets, and Laplacian integrality
   of $\Gamma(\mathbb{Z}_p[X] / \langle X^c \rangle)$ for all primes $p$ and all $c \in \mathbb{N}$.

## Main declarations

* **Stratum subspaces and block-equitable reindexing**
  (`namespace Papers.arxiv_2604_03101.TruncatedPoly`):
  `TruncatedPoly.stratumZeroSumSubspace`, `TruncatedPoly.stratumZeroSumSubspace_def`,
  `TruncatedPoly.mem_stratumZeroSumSubspace_iff`,
  `TruncatedPoly.convexAdjMatrix_mulVec_of_mem_stratumZeroSumSubspace`,
  `TruncatedPoly.stratumConstSubspace`, `TruncatedPoly.stratumConstSubspace_def`,
  `TruncatedPoly.mem_stratumConstSubspace_iff`,
  `TruncatedPoly.convexAdjMatrix_mulVec_of_mem_stratumConstSubspace`,
  `TruncatedPoly.stratumSizeEquiv`, `TruncatedPoly.minDeg_stratumSizeEquiv_symm`,
  `TruncatedPoly.reindex_adjMatrix_stratumSizeEquiv`,
  `TruncatedPoly.reindex_convexAdjMatrix_stratumSizeEquiv`,
  `TruncatedPoly.reindex_signlessLapMatrix_stratumSizeEquiv`,
  `TruncatedPoly.reindex_lapMatrix_stratumSizeEquiv`.
* **Unified spectra and Laplacian integrality** (`namespace Papers.arxiv_2604_03101`):
  `convexAdjCharpoly_zeroDivisorGraph_truncatedPoly`,
  `splits_charpoly_convexAdjQuotientMatrix`,
  `card_roots_charpoly_convexAdjQuotientMatrix`,
  `convexAdjSpectrum_zeroDivisorGraph_truncatedPoly`,
  `charpoly_adjMatrix_zeroDivisorGraph_truncatedPoly`,
  `splits_charpoly_adjQuotientMatrix`,
  `card_roots_charpoly_adjQuotientMatrix`,
  `spectrumMultiset_zeroDivisorGraph_truncatedPoly`,
  `charpoly_signlessLapMatrix_zeroDivisorGraph_truncatedPoly`,
  `splits_charpoly_signlessLapQuotientMatrix`,
  `card_roots_charpoly_signlessLapQuotientMatrix`,
  `signlessLapSpectrum_zeroDivisorGraph_truncatedPoly`,
  `charpoly_lapMatrix_zeroDivisorGraph_truncatedPoly`,
  `charpoly_lapMatrix_zeroDivisorGraph_truncatedPoly_factor`,
  `lapSpectrum_zeroDivisorGraph_truncatedPoly`,
  `isLaplacianIntegral_zeroDivisorGraph_truncatedPoly`.

## Source correspondence

`Adjacency_spectra_of_zero_div_graphs_genral_case.tex`
(`arXiv:2604.03101v1`):
* `\label{spectra thm even}`, `\label{L integral even}` (at $c = 2b$)
  and `\label{spectra thm odd}`, `\label{L integral odd}`
  (at $c = 2b + 1$).

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Polynomial

namespace Papers.arxiv_2604_03101

namespace TruncatedPoly

/-! ### 1. Invariant Stratum Subspaces $W_i$ and $U_0$ -/

/-- The zero-sum stratum subspace
$W_{i+1} = \{x \in \mathbb{R}^{V(\Gamma(R))} \mid \mathrm{supp}(x) \subseteq V_{i+1},\;
\sum_{v \in V_{i+1}} x_v = 0\}$ for `i : Fin (c - 1)`. -/
noncomputable def stratumZeroSumSubspace (p c : ℕ) [Fact p.Prime] (i : Fin (c - 1)) :
    Submodule ℝ (Ring.nonZeroZeroDivisors (TruncatedPoly p c) → ℝ) where
  carrier :=
    {x | (∀ v, v ∉ minDegStratum p c (i.1 + 1) → x v = 0) ∧
      ∑ v ∈ minDegStratum p c (i.1 + 1), x v = 0}
  add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
    ⟨fun v hv ↦ by simp [ha1 v hv, hb1 v hv],
      by simp [Finset.sum_add_distrib, ha2, hb2]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, by simp⟩
  smul_mem' := fun r _ ⟨hx1, hx2⟩ ↦
    ⟨fun v hv ↦ by simp [hx1 v hv],
      by simp [← Finset.mul_sum, hx2]⟩

/-- Definitional unfolding of `TruncatedPoly.stratumZeroSumSubspace`. -/
theorem stratumZeroSumSubspace_def (p c : ℕ) [Fact p.Prime] (i : Fin (c - 1)) :
    (stratumZeroSumSubspace p c i : Set (Ring.nonZeroZeroDivisors (TruncatedPoly p c) → ℝ)) =
      {x | (∀ v, v ∉ minDegStratum p c (i.1 + 1) → x v = 0) ∧
        ∑ v ∈ minDegStratum p c (i.1 + 1), x v = 0} := by rfl

/-- Membership characterization for `TruncatedPoly.stratumZeroSumSubspace`. -/
@[simp, grind =]
theorem mem_stratumZeroSumSubspace_iff {p c : ℕ} [Fact p.Prime] {i : Fin (c - 1)}
    {x : Ring.nonZeroZeroDivisors (TruncatedPoly p c) → ℝ} :
    x ∈ stratumZeroSumSubspace p c i ↔
      (∀ v, v ∉ minDegStratum p c (i.1 + 1) → x v = 0) ∧
      ∑ v ∈ minDegStratum p c (i.1 + 1), x v = 0 := by rfl

private lemma sum_neighborFinset_of_mem_stratumZeroSumSubspace {p c : ℕ} [Fact p.Prime]
    {i : Fin (c - 1)} {x : Ring.nonZeroZeroDivisors (TruncatedPoly p c) → ℝ}
    (hx : x ∈ stratumZeroSumSubspace p c i)
    (v : Ring.nonZeroZeroDivisors (TruncatedPoly p c)) :
    ∑ u ∈ (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v, x u =
      if 2 * (i.1 + 1) < c then 0 else -x v := by
  classical
  rcases hx with ⟨hsupp, hsum⟩
  have hfilter :
      ∑ u ∈ (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v, x u =
        ∑ u ∈ ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v) ∩
            minDegStratum p c (i.1 + 1), x u := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun u _ hu ↦ ?_
    exact hsupp u fun hmem ↦ hu (Finset.mem_inter.mpr ⟨‹_›, hmem⟩)
  rw [hfilter]
  by_cases hv_mem : v ∈ minDegStratum p c (i.1 + 1)
  · have hmv : minDeg v = i.1 + 1 := mem_minDegStratum_iff.mp hv_mem
    split_ifs with hlt
    · have hemp : ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v) ∩
          minDegStratum p c (i.1 + 1) = ∅ := by
        ext u
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_minDegStratum_iff,
          Finset.notMem_empty, iff_false, not_and]
        intro hadj hu
        have hle := (zeroDivisorGraph_adj_iff_minDeg v u).mp hadj |>.2
        omega
      rw [hemp, Finset.sum_empty]
    · have hge : c ≤ 2 * (i.1 + 1) := Nat.not_lt.mp hlt
      have heq : ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v) ∩
          minDegStratum p c (i.1 + 1) = (minDegStratum p c (i.1 + 1)).erase v := by
        ext u
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_minDegStratum_iff,
          Finset.mem_erase, zeroDivisorGraph_adj_iff_minDeg]
        constructor
        · rintro ⟨⟨hne, _⟩, hu⟩; exact ⟨hne.symm, hu⟩
        · rintro ⟨hne, hu⟩; exact ⟨⟨hne.symm, by omega⟩, hu⟩
      rw [heq, Finset.sum_erase_eq_sub hv_mem, hsum, zero_sub]
  · have hxv : x v = 0 := hsupp v hv_mem
    have hmv_ne : minDeg v ≠ i.1 + 1 := fun h ↦ hv_mem (mem_minDegStratum_iff.mpr h)
    by_cases hsum_le : c ≤ minDeg v + (i.1 + 1)
    · have heq : ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v) ∩
          minDegStratum p c (i.1 + 1) = minDegStratum p c (i.1 + 1) := by
        ext u
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_minDegStratum_iff,
          zeroDivisorGraph_adj_iff_minDeg, and_iff_right_iff_imp]
        intro hu
        exact ⟨fun huv ↦ hmv_ne (huv ▸ hu), by omega⟩
      rw [heq, hsum, hxv, neg_zero, ite_self]
    · have hemp : ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v) ∩
          minDegStratum p c (i.1 + 1) = ∅ := by
        ext u
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_minDegStratum_iff,
          Finset.notMem_empty, iff_false, not_and]
        intro hadj hu
        have hle := (zeroDivisorGraph_adj_iff_minDeg v u).mp hadj |>.2
        omega
      rw [hemp, Finset.sum_empty, hxv, neg_zero, ite_self]

/-- Every vector in `stratumZeroSumSubspace p c i` is an $A_\alpha$-eigenvector of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)` with eigenvalue
`zeroSumConvexAdjEig p c α i`. -/
theorem convexAdjMatrix_mulVec_of_mem_stratumZeroSumSubspace {p c : ℕ} [Fact p.Prime]
    (α : ℝ) {i : Fin (c - 1)} {x : Ring.nonZeroZeroDivisors (TruncatedPoly p c) → ℝ}
    (hx : x ∈ stratumZeroSumSubspace p c i) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).convexAdjMatrix α *ᵥ x =
      zeroSumConvexAdjEig p c α i • x := by
  ext v
  rw [SimpleGraph.convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
    sum_neighborFinset_of_mem_stratumZeroSumSubspace hx v]
  by_cases hv : v ∈ minDegStratum p c (i.1 + 1)
  · rw [degree_eq_stratumDeg hv, cast_stratumDeg, zeroSumConvexAdjEig_def]
    split_ifs <;> ring
  · rw [hx.1 v hv]
    split_ifs <;> ring

/-- The subspace $U_0$ of vectors constant on each minimal-degree stratum $V_i$. -/
noncomputable def stratumConstSubspace (p c : ℕ) [Fact p.Prime] :
    Submodule ℝ (Ring.nonZeroZeroDivisors (TruncatedPoly p c) → ℝ) where
  carrier := {x | ∀ u v, minDeg u = minDeg v → x u = x v}
  add_mem' := fun ha hb u v h ↦ by simp [ha u v h, hb u v h]
  zero_mem' := fun _ _ _ ↦ rfl
  smul_mem' := fun r _ hx u v h ↦ by simp [hx u v h]

/-- Definitional unfolding of `TruncatedPoly.stratumConstSubspace`. -/
theorem stratumConstSubspace_def (p c : ℕ) [Fact p.Prime] :
    (stratumConstSubspace p c : Set (Ring.nonZeroZeroDivisors (TruncatedPoly p c) → ℝ)) =
      {x | ∀ u v, minDeg u = minDeg v → x u = x v} := by rfl

/-- Membership characterization for `TruncatedPoly.stratumConstSubspace`. -/
@[simp, grind =]
theorem mem_stratumConstSubspace_iff {p c : ℕ} [Fact p.Prime]
    {x : Ring.nonZeroZeroDivisors (TruncatedPoly p c) → ℝ} :
    x ∈ stratumConstSubspace p c ↔ ∀ u v, minDeg u = minDeg v → x u = x v := by rfl

/-- On a block-constant vector `x` with stratum values `y : Fin (c - 1) → ℝ`, the matrix
$A_\alpha(\Gamma(R))$ acts via the equitable quotient matrix `convexAdjQuotientMatrix p c α`. -/
theorem convexAdjMatrix_mulVec_of_mem_stratumConstSubspace {p c : ℕ} [Fact p.Prime]
    (hc : 2 ≤ c) (α : ℝ) {x : Ring.nonZeroZeroDivisors (TruncatedPoly p c) → ℝ}
    {y : Fin (c - 1) → ℝ}
    (hxy : ∀ v, x v = y ⟨minDeg v - 1, by have := one_le_minDeg v; have := minDeg_lt v; omega⟩)
    (v : Ring.nonZeroZeroDivisors (TruncatedPoly p c)) :
    ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).convexAdjMatrix α *ᵥ x) v =
      (convexAdjQuotientMatrix p c α *ᵥ y)
        ⟨minDeg v - 1, by have := one_le_minDeg v; have := minDeg_lt v; omega⟩ := by
  classical
  let i : Fin (c - 1) := ⟨minDeg v - 1, by have := one_le_minDeg v; have := minDeg_lt v; omega⟩
  have hi1 : i.1 + 1 = minDeg v := by have := one_le_minDeg v; dsimp [i]; omega
  have hv_mem : v ∈ minDegStratum p c (i.1 + 1) := mem_minDegStratum_iff.mpr hi1.symm
  rw [SimpleGraph.convexAdjMatrix_mulVec_apply, hxy v, degree_eq_stratumDeg hv_mem]
  have hpart :
      (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v =
        Finset.univ.biUnion fun j : Fin (c - 1) ↦
          ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v) ∩
            minDegStratum p c (j.1 + 1) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
      mem_minDegStratum_iff]
    refine ⟨fun hu ↦ ⟨⟨minDeg u - 1, by have := one_le_minDeg u; have := minDeg_lt u; omega⟩,
      hu, ?_⟩, fun ⟨_, hu, _⟩ ↦ hu⟩
    have := one_le_minDeg u; dsimp only; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (c - 1)))) fun j : Fin (c - 1) ↦
      ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v) ∩
        minDegStratum p c (j.1 + 1) := by
    intro j₁ _ j₂ _ hne
    refine (disjoint_minDegStratum_of_ne (p := p) (c := c) (by
      intro h; exact hne (Fin.ext (by omega)))).mono Finset.inter_subset_right
      Finset.inter_subset_right
  have hnbr :
      ∑ u ∈ (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v, x u =
        ∑ j : Fin (c - 1), adjQuotientMatrix p c i j * y j := by
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst :
        ∀ u ∈ ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v) ∩
          minDegStratum p c (j.1 + 1), x u = y j := fun u hu ↦ by
      have hmu : minDeg u = j.1 + 1 := mem_minDegStratum_iff.mp (Finset.mem_inter.mp hu).2
      rw [hxy u]
      congr 1
      exact Fin.ext (by dsimp; omega)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [adjQuotientMatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      split_ifs with hlt
      · have hemp : ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v) ∩
            minDegStratum p c (i.1 + 1) = ∅ := by
          ext u
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_minDegStratum_iff,
            Finset.notMem_empty, iff_false, not_and]
          intro hadj hu
          have hle := (zeroDivisorGraph_adj_iff_minDeg v u).mp hadj |>.2
          omega
        simp [hemp]
      · have heq : ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v) ∩
            minDegStratum p c (i.1 + 1) = (minDegStratum p c (i.1 + 1)).erase v := by
          ext u
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_minDegStratum_iff,
            Finset.mem_erase, zeroDivisorGraph_adj_iff_minDeg]
          constructor
          · rintro ⟨⟨hne, _⟩, hu⟩; exact ⟨hne.symm, hu⟩
          · rintro ⟨hne, hu⟩; exact ⟨⟨hne.symm, by omega⟩, hu⟩
        rw [heq, Finset.card_erase_of_mem hv_mem, stratumSize_eq_card_minDegStratum hc i]
    · simp only [hij, ↓reduceIte]
      split_ifs with hle
      · have heq : ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v) ∩
            minDegStratum p c (j.1 + 1) = minDegStratum p c (j.1 + 1) := by
          ext u
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_minDegStratum_iff,
            zeroDivisorGraph_adj_iff_minDeg, and_iff_right_iff_imp]
          intro hu
          exact ⟨fun huv ↦ hij (Fin.ext (by subst huv; omega)), by omega⟩
        rw [heq, stratumSize_eq_card_minDegStratum hc j]
      · have hemp : ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset v) ∩
            minDegStratum p c (j.1 + 1) = ∅ := by
          ext u
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_minDegStratum_iff,
            Finset.notMem_empty, iff_false, not_and]
          intro hadj hu
          have hadd := (zeroDivisorGraph_adj_iff_minDeg v u).mp hadj |>.2
          omega
        simp [hemp]
  rw [hnbr, convexAdjQuotientMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, degQuotientMatrix_def, Matrix.mulVec_diagonal,
    smul_eq_mul, smul_eq_mul, Matrix.mulVec, dotProduct]
  change α * (stratumDeg p c i : ℝ) * y i + (1 - α) * ∑ j, adjQuotientMatrix p c i j * y j =
    α * ((stratumDeg p c i : ℝ) * y i) + (1 - α) * ∑ j, adjQuotientMatrix p c i j * y j
  ring

/-! ### 2. Block-Equitable Reindexing along `stratumSizeEquiv` -/

/-- Stratum sigma decomposition of `Ring.nonZeroZeroDivisors (TruncatedPoly p c)` indexed by
block sizes `stratumSize p c`. -/
noncomputable def stratumSizeEquiv (p c : ℕ) [Fact p.Prime] (hc : 2 ≤ c) :
    Ring.nonZeroZeroDivisors (TruncatedPoly p c) ≃
      Σ i : Fin (c - 1), Fin (stratumSize p c i) :=
  (stratumSigmaEquiv p c hc).trans <|
    Equiv.sigmaCongrRight fun i ↦ finCongr (stratumSize_def p c i).symm

/-- Minimal degree of `(stratumSizeEquiv p c hc).symm u` equals `u.1.1 + 1`. -/
@[simp, grind =]
theorem minDeg_stratumSizeEquiv_symm {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c)
    (u : Σ i : Fin (c - 1), Fin (stratumSize p c i)) :
    minDeg ((stratumSizeEquiv p c hc).symm u) = u.1.1 + 1 := by
  rcases u with ⟨i, k⟩
  exact minDeg_stratumSigmaEquiv_symm hc ⟨i, (finCongr (stratumSize_def p c i).symm).symm k⟩

/-- Reindexing the real adjacency matrix of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)`
along `stratumSizeEquiv p c hc` produces a block-equitable matrix with block sizes
`stratumSize p c`. -/
theorem reindex_adjMatrix_stratumSizeEquiv {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).adjMatrix ℝ).reindex
      (stratumSizeEquiv p c hc) (stratumSizeEquiv p c hc) =
      Matrix.blockEquitableMatrix (stratumSize p c)
        (fun i ↦ if 2 * (i.1 + 1) < c then 0 else 1)
        (Matrix.of fun i j ↦ if c ≤ (i.1 + 1) + (j.1 + 1) then 1 else 0) := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
    Matrix.blockEquitableMatrix_apply]
  simp only [zeroDivisorGraph_adj_iff_minDeg, minDeg_stratumSizeEquiv_symm,
    (stratumSizeEquiv p c hc).symm.injective.ne_iff]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    by_cases h1 : u.1 = v.1
    · rw [h1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      split_ifs <;> [omega; rfl; rfl; omega]
    · simp [h1]

/-- Reindexing the Nikiforov matrix $A_\alpha(\Gamma(R))$ along `stratumSizeEquiv p c hc` yields a
block-scalar diagonal perturbation of a block-equitable matrix. -/
theorem reindex_convexAdjMatrix_stratumSizeEquiv {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) (α : ℝ) :
    ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).convexAdjMatrix α).reindex
      (stratumSizeEquiv p c hc) (stratumSizeEquiv p c hc) =
      Matrix.diagonal (fun u : Σ i : Fin (c - 1), Fin (stratumSize p c i) ↦
          α * (stratumDeg p c u.1 : ℝ)) +
        Matrix.blockEquitableMatrix (stratumSize p c)
          (fun i ↦ (1 - α) * (if 2 * (i.1 + 1) < c then 0 else 1))
          (Matrix.of fun i j ↦ (1 - α) * (if c ≤ (i.1 + 1) + (j.1 + 1) then 1 else 0)) := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.blockEquitableMatrix_apply]
  by_cases huv : u = v
  · subst huv
    have hmem : (stratumSizeEquiv p c hc).symm u ∈ minDegStratum p c (u.1.1 + 1) :=
      mem_minDegStratum_iff.mpr (minDeg_stratumSizeEquiv_symm hc u)
    rw [SimpleGraph.convexAdjMatrix_apply_self, degree_eq_stratumDeg hmem]
    simp
  · rw [SimpleGraph.convexAdjMatrix_apply_ne _ _
      ((stratumSizeEquiv p c hc).symm.injective.ne huv)]
    simp only [zeroDivisorGraph_adj_iff_minDeg, minDeg_stratumSizeEquiv_symm,
      (stratumSizeEquiv p c hc).symm.injective.ne_iff, huv, ↓reduceIte, ne_eq, not_false_eq_true,
      true_and, zero_add]
    by_cases h1 : u.1 = v.1
    · rw [h1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      split_ifs <;> [omega; simp; simp; omega]
    · simp only [h1, ↓reduceIte, Matrix.of_apply]
      split_ifs <;> ring

/-- Reindexing the signless Laplacian $Q(\Gamma(R))$ along `stratumSizeEquiv p c hc`. -/
theorem reindex_signlessLapMatrix_stratumSizeEquiv {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).signlessLapMatrix ℝ).reindex
      (stratumSizeEquiv p c hc) (stratumSizeEquiv p c hc) =
      Matrix.diagonal (fun u : Σ i : Fin (c - 1), Fin (stratumSize p c i) ↦
          (stratumDeg p c u.1 : ℝ)) +
        Matrix.blockEquitableMatrix (stratumSize p c)
          (fun i ↦ if 2 * (i.1 + 1) < c then 0 else 1)
          (Matrix.of fun i j ↦ if c ≤ (i.1 + 1) + (j.1 + 1) then 1 else 0) := by
  have hhalf := reindex_convexAdjMatrix_stratumSizeEquiv (p := p) hc (1 / 2)
  ext u v
  have huv := congrFun (congrFun hhalf u) v
  rw [← (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).two_smul_convexAdjMatrix_half,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.reindex_apply, Matrix.submatrix_apply] at huv
  change (2 : ℝ) * (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).convexAdjMatrix (1 / 2)
      ((stratumSizeEquiv p c hc).symm u) ((stratumSizeEquiv p c hc).symm v) = _
  change (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).convexAdjMatrix (1 / 2)
      ((stratumSizeEquiv p c hc).symm u) ((stratumSizeEquiv p c hc).symm v) = _ at huv
  rw [huv]
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.blockEquitableMatrix_apply,
    Matrix.of_apply]
  split_ifs <;> ring

/-- Reindexing the combinatorial Laplacian $L(\Gamma(R))$ along `stratumSizeEquiv p c hc`. -/
theorem reindex_lapMatrix_stratumSizeEquiv {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).lapMatrix ℝ).reindex
      (stratumSizeEquiv p c hc) (stratumSizeEquiv p c hc) =
      Matrix.diagonal (fun u : Σ i : Fin (c - 1), Fin (stratumSize p c i) ↦
          (stratumDeg p c u.1 : ℝ)) +
        Matrix.blockEquitableMatrix (stratumSize p c)
          (fun i ↦ -(if 2 * (i.1 + 1) < c then (0 : ℝ) else 1))
          (Matrix.of fun i j ↦ -(if c ≤ (i.1 + 1) + (j.1 + 1) then (1 : ℝ) else 0)) := by
  have h1 := reindex_convexAdjMatrix_stratumSizeEquiv (p := p) hc 1
  have h0 := reindex_convexAdjMatrix_stratumSizeEquiv (p := p) hc 0
  ext u v
  have hu1 := congrFun (congrFun h1 u) v
  have hu0 := congrFun (congrFun h0 u) v
  rw [← (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).sub_convexAdjMatrix_div_eq_lapMatrix
      (α := 1) (β := 0) one_ne_zero, sub_zero, inv_one, one_smul,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply]
  rw [Matrix.reindex_apply, Matrix.submatrix_apply] at hu1 hu0
  change (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).convexAdjMatrix 1
      ((stratumSizeEquiv p c hc).symm u) ((stratumSizeEquiv p c hc).symm v) -
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).convexAdjMatrix 0
      ((stratumSizeEquiv p c hc).symm u) ((stratumSizeEquiv p c hc).symm v) = _
  change (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).convexAdjMatrix 1
      ((stratumSizeEquiv p c hc).symm u) ((stratumSizeEquiv p c hc).symm v) = _ at hu1
  change (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).convexAdjMatrix 0
      ((stratumSizeEquiv p c hc).symm u) ((stratumSizeEquiv p c hc).symm v) = _ at hu0
  rw [hu1, hu0]
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.blockEquitableMatrix_apply,
    Matrix.of_apply]
  split_ifs <;> ring

end TruncatedPoly

/-! ### 3. Unified Characteristic Polynomials, Quotient Splitting, and Spectra -/

private lemma roots_prod_X_sub_C_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (m : ι → ℕ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i)) ^ m i).roots =
      ∑ i ∈ s, Multiset.replicate (m i) (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have ha : ((Polynomial.X - Polynomial.C (f a)) ^ m a) ≠ 0 :=
      ((Polynomial.monic_X_sub_C (f a)).pow (m a)).ne_zero
    have ht : (∏ i ∈ t, (Polynomial.X - Polynomial.C (f i)) ^ m i) ≠ 0 :=
      (Polynomial.monic_prod_of_monic t _ fun i _ ↦
        (Polynomial.monic_X_sub_C (f i)).pow (m i)).ne_zero
    rw [Finset.prod_cons, Finset.sum_cons, Polynomial.roots_mul (mul_ne_zero ha ht), ih,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma splits_of_mul_eq_hermitian_charpoly {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} (hA : A.IsHermitian) {B : Matrix m m ℝ}
    {P : ℝ[X]} (h : A.charpoly = B.charpoly * P) : B.charpoly.Splits := by
  have hsplitA : A.charpoly.Splits := by
    rw [hA.charpoly_eq]
    exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  exact hsplitA.of_dvd A.charpoly_monic.ne_zero ⟨P, h⟩

private lemma card_roots_of_splits_charpoly {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.charpoly.Splits) : B.charpoly.roots.card = Fintype.card m := by
  rw [hB.natDegree_eq_card_roots.symm, Matrix.charpoly_natDegree_eq_dim]

/-- **Unified $A_\alpha$-characteristic polynomial factorization**: for every prime `p`,
`2 ≤ c`, and `α : ℝ`, the $A_\alpha$-characteristic polynomial of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)` factors into the quotient characteristic
polynomial `(TruncatedPoly.convexAdjQuotientMatrix p c α).charpoly` and the linear factors
`(X - zeroSumConvexAdjEig p c α i) ^ (stratumSize p c i - 1)`. -/
theorem convexAdjCharpoly_zeroDivisorGraph_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c)
    (α : ℝ) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).convexAdjCharpoly α =
      (TruncatedPoly.convexAdjQuotientMatrix p c α).charpoly *
        ∏ i : Fin (c - 1),
          (Polynomial.X - Polynomial.C (TruncatedPoly.zeroSumConvexAdjEig p c α i)) ^
            (TruncatedPoly.stratumSize p c i - 1) := by
  rw [SimpleGraph.convexAdjCharpoly_def,
    ← Matrix.charpoly_reindex (TruncatedPoly.stratumSizeEquiv p c hc),
    TruncatedPoly.reindex_convexAdjMatrix_stratumSizeEquiv hc α]
  have hS :
      Matrix.diagonal (fun u : Σ i : Fin (c - 1), Fin (TruncatedPoly.stratumSize p c i) ↦
          α * (TruncatedPoly.stratumDeg p c u.1 : ℝ)) +
        Matrix.blockEquitableMatrix (TruncatedPoly.stratumSize p c)
          (fun i ↦ (1 - α) * (if 2 * (i.1 + 1) < c then 0 else 1))
          (Matrix.of fun i j ↦ (1 - α) * (if c ≤ (i.1 + 1) + (j.1 + 1) then 1 else 0)) =
      Matrix.shiftedBlockEquitableMatrix (TruncatedPoly.stratumSize p c)
        (fun i : Fin (c - 1) ↦ α * (TruncatedPoly.stratumDeg p c i : ℝ))
        (fun i ↦ (1 - α) * (if 2 * (i.1 + 1) < c then 0 else 1))
        (Matrix.of fun i j ↦ (1 - α) * (if c ≤ (i.1 + 1) + (j.1 + 1) then 1 else 0)) := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  rw [hS, Matrix.charpoly_shiftedBlockEquitableMatrix (TruncatedPoly.stratumSize p c)
      (TruncatedPoly.one_le_stratumSize p c),
    Matrix.shiftedBlockEquitableQuotient_def]
  have hQ :
      Matrix.diagonal (fun i : Fin (c - 1) ↦ α * (TruncatedPoly.stratumDeg p c i : ℝ)) +
        Matrix.blockEquitableQuotient (TruncatedPoly.stratumSize p c)
          (fun i ↦ (1 - α) * (if 2 * (i.1 + 1) < c then 0 else 1))
          (Matrix.of fun i j ↦ (1 - α) * (if c ≤ (i.1 + 1) + (j.1 + 1) then 1 else 0)) =
      TruncatedPoly.convexAdjQuotientMatrix p c α := by
    ext i j
    rw [Matrix.add_apply, Matrix.diagonal_apply, Matrix.blockEquitableQuotient_apply,
      TruncatedPoly.convexAdjQuotientMatrix_apply, TruncatedPoly.degQuotientMatrix_apply,
      TruncatedPoly.adjQuotientMatrix_apply]
    simp only [Matrix.of_apply]
    split_ifs <;> ring
  rw [hQ]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TruncatedPoly.zeroSumConvexAdjEig_eq_mul_stratumDeg_sub]

/-- The characteristic polynomial of `TruncatedPoly.convexAdjQuotientMatrix p c α` splits
completely over `ℝ`. -/
theorem splits_charpoly_convexAdjQuotientMatrix {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) (α : ℝ) :
    (TruncatedPoly.convexAdjQuotientMatrix p c α).charpoly.Splits :=
  splits_of_mul_eq_hermitian_charpoly
    ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).isHermitian_convexAdjMatrix α)
    (by simpa [SimpleGraph.convexAdjCharpoly_def] using
      convexAdjCharpoly_zeroDivisorGraph_truncatedPoly hc α)

/-- Counting multiplicity, `TruncatedPoly.convexAdjQuotientMatrix p c α` has exactly `c - 1` real
eigenvalues. -/
theorem card_roots_charpoly_convexAdjQuotientMatrix {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) (α : ℝ) :
    (TruncatedPoly.convexAdjQuotientMatrix p c α).charpoly.roots.card = c - 1 := by
  simpa [Fintype.card_fin] using
    card_roots_of_splits_charpoly (splits_charpoly_convexAdjQuotientMatrix (p := p) hc α)

/-- **Unified $A_\alpha$-spectrum multiset**: for every prime `p`, `2 ≤ c`, and `α : ℝ`, the
$A_\alpha$-spectrum of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)` consists of the
eigenvalues of `TruncatedPoly.convexAdjQuotientMatrix p c α` together with
`TruncatedPoly.zeroSumConvexAdjEig p c α i` with multiplicity `stratumSize p c i - 1`. -/
theorem convexAdjSpectrum_zeroDivisorGraph_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c)
    (α : ℝ) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).convexAdjSpectrum α =
      (TruncatedPoly.convexAdjQuotientMatrix p c α).charpoly.roots +
        ∑ i : Fin (c - 1),
          Multiset.replicate (TruncatedPoly.stratumSize p c i - 1)
            (TruncatedPoly.zeroSumConvexAdjEig p c α i) := by
  rw [SimpleGraph.convexAdjSpectrum_def, convexAdjCharpoly_zeroDivisorGraph_truncatedPoly hc α]
  have hQne : (TruncatedPoly.convexAdjQuotientMatrix p c α).charpoly ≠ 0 :=
    (TruncatedPoly.convexAdjQuotientMatrix p c α).charpoly_monic.ne_zero
  have hPne : (∏ i : Fin (c - 1),
      (Polynomial.X - Polynomial.C (TruncatedPoly.zeroSumConvexAdjEig p c α i)) ^
        (TruncatedPoly.stratumSize p c i - 1)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦
      (Polynomial.monic_X_sub_C _).pow _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero hQne hPne), roots_prod_X_sub_C_pow]

/-- **Unified adjacency characteristic polynomial factorization** ($\alpha = 0$). -/
theorem charpoly_adjMatrix_zeroDivisorGraph_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).adjMatrix ℝ).charpoly =
      (TruncatedPoly.adjQuotientMatrix p c).charpoly *
        ∏ i : Fin (c - 1),
          (Polynomial.X - Polynomial.C (if 2 * (i.1 + 1) < c then (0 : ℝ) else -1)) ^
            (TruncatedPoly.stratumSize p c i - 1) := by
  have h := convexAdjCharpoly_zeroDivisorGraph_truncatedPoly (p := p) hc 0
  rw [SimpleGraph.convexAdjCharpoly_def, SimpleGraph.convexAdjMatrix_zero,
    TruncatedPoly.convexAdjQuotientMatrix_zero] at h
  simpa only [TruncatedPoly.zeroSumConvexAdjEig_zero] using h

/-- The characteristic polynomial of `TruncatedPoly.adjQuotientMatrix p c` splits over `ℝ`. -/
theorem splits_charpoly_adjQuotientMatrix {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (TruncatedPoly.adjQuotientMatrix p c).charpoly.Splits := by
  simpa only [TruncatedPoly.convexAdjQuotientMatrix_zero] using
    splits_charpoly_convexAdjQuotientMatrix (p := p) hc 0

/-- Counting multiplicity, `TruncatedPoly.adjQuotientMatrix p c` has `c - 1` real eigenvalues. -/
theorem card_roots_charpoly_adjQuotientMatrix {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (TruncatedPoly.adjQuotientMatrix p c).charpoly.roots.card = c - 1 := by
  simpa [Fintype.card_fin] using
    card_roots_of_splits_charpoly (splits_charpoly_adjQuotientMatrix (p := p) hc)

private lemma sum_replicate_eq_replicate_sum {ι α : Type*} (s : Finset ι) (m : ι → ℕ) (a : α) :
    (∑ i ∈ s, Multiset.replicate (m i) a) = Multiset.replicate (∑ i ∈ s, m i) a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x t hxt ih => rw [Finset.sum_cons, Finset.sum_cons, ih, Multiset.replicate_add]

/-- **Unified adjacency spectrum multiset** ($\alpha = 0$). -/
theorem spectrumMultiset_zeroDivisorGraph_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).spectrumMultiset =
      (TruncatedPoly.adjQuotientMatrix p c).charpoly.roots +
        Multiset.replicate
          (∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ 2 * (i.1 + 1) < c),
            (TruncatedPoly.stratumSize p c i - 1)) 0 +
        Multiset.replicate
          (∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ c ≤ 2 * (i.1 + 1)),
            (TruncatedPoly.stratumSize p c i - 1)) (-1) := by
  rw [← SimpleGraph.convexAdjSpectrum_zero_eq_spectrumMultiset,
    convexAdjSpectrum_zeroDivisorGraph_truncatedPoly hc 0,
    TruncatedPoly.convexAdjQuotientMatrix_zero]
  have hsum :
      (∑ i : Fin (c - 1),
          Multiset.replicate (TruncatedPoly.stratumSize p c i - 1)
            (TruncatedPoly.zeroSumConvexAdjEig p c 0 i)) =
        Multiset.replicate
          (∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ 2 * (i.1 + 1) < c),
            (TruncatedPoly.stratumSize p c i - 1)) 0 +
        Multiset.replicate
          (∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ c ≤ 2 * (i.1 + 1)),
            (TruncatedPoly.stratumSize p c i - 1)) (-1) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (c - 1) ↦ 2 * (i.1 + 1) < c)]
    have hlt :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ 2 * (i.1 + 1) < c),
            Multiset.replicate (TruncatedPoly.stratumSize p c i - 1)
              (TruncatedPoly.zeroSumConvexAdjEig p c 0 i)) =
          Multiset.replicate
            (∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ 2 * (i.1 + 1) < c),
              (TruncatedPoly.stratumSize p c i - 1)) 0 := by
      have hcongr :
          (∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ 2 * (i.1 + 1) < c),
              Multiset.replicate (TruncatedPoly.stratumSize p c i - 1)
                (TruncatedPoly.zeroSumConvexAdjEig p c 0 i)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ 2 * (i.1 + 1) < c),
              Multiset.replicate (TruncatedPoly.stratumSize p c i - 1) (0 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [TruncatedPoly.zeroSumConvexAdjEig_zero,
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hi).2 h]
      rw [hcongr]
      exact sum_replicate_eq_replicate_sum _ _ 0
    have hge :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ ¬ 2 * (i.1 + 1) < c),
            Multiset.replicate (TruncatedPoly.stratumSize p c i - 1)
              (TruncatedPoly.zeroSumConvexAdjEig p c 0 i)) =
          Multiset.replicate
            (∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ c ≤ 2 * (i.1 + 1)),
              (TruncatedPoly.stratumSize p c i - 1)) (-1) := by
      have hflt : Finset.univ.filter (fun i : Fin (c - 1) ↦ ¬ 2 * (i.1 + 1) < c) =
          Finset.univ.filter (fun i : Fin (c - 1) ↦ c ≤ 2 * (i.1 + 1)) := by
        ext i; simp
      rw [hflt]
      have hcongr :
          (∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ c ≤ 2 * (i.1 + 1)),
              Multiset.replicate (TruncatedPoly.stratumSize p c i - 1)
                (TruncatedPoly.zeroSumConvexAdjEig p c 0 i)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ c ≤ 2 * (i.1 + 1)),
              Multiset.replicate (TruncatedPoly.stratumSize p c i - 1) (-1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hnot : ¬ 2 * (i.1 + 1) < c := Nat.not_lt.mpr (Finset.mem_filter.mp hi).2
          rw [TruncatedPoly.zeroSumConvexAdjEig_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      rw [hcongr]
      exact sum_replicate_eq_replicate_sum _ _ (-1)
    rw [hlt, hge]
  rw [hsum, add_assoc]

/-- **Unified signless Laplacian characteristic polynomial factorization** ($Q = 2 A_{1/2}$). -/
theorem charpoly_signlessLapMatrix_zeroDivisorGraph_truncatedPoly {p c : ℕ} [Fact p.Prime]
    (hc : 2 ≤ c) :
    ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).signlessLapMatrix ℝ).charpoly =
      (TruncatedPoly.signlessLapQuotientMatrix p c).charpoly *
        ∏ i : Fin (c - 1),
          (Polynomial.X - Polynomial.C (if 2 * (i.1 + 1) < c then (p : ℝ) ^ (i.1 + 1) - 1
            else (p : ℝ) ^ (i.1 + 1) - 3)) ^ (TruncatedPoly.stratumSize p c i - 1) := by
  rw [← Matrix.charpoly_reindex (TruncatedPoly.stratumSizeEquiv p c hc),
    TruncatedPoly.reindex_signlessLapMatrix_stratumSizeEquiv hc]
  have hS :
      Matrix.diagonal (fun u : Σ i : Fin (c - 1), Fin (TruncatedPoly.stratumSize p c i) ↦
          (TruncatedPoly.stratumDeg p c u.1 : ℝ)) +
        Matrix.blockEquitableMatrix (TruncatedPoly.stratumSize p c)
          (fun i ↦ if 2 * (i.1 + 1) < c then 0 else 1)
          (Matrix.of fun i j ↦ if c ≤ (i.1 + 1) + (j.1 + 1) then 1 else 0) =
      Matrix.shiftedBlockEquitableMatrix (TruncatedPoly.stratumSize p c)
        (fun i : Fin (c - 1) ↦ (TruncatedPoly.stratumDeg p c i : ℝ))
        (fun i ↦ if 2 * (i.1 + 1) < c then 0 else 1)
        (Matrix.of fun i j ↦ if c ≤ (i.1 + 1) + (j.1 + 1) then 1 else 0) := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  rw [hS, Matrix.charpoly_shiftedBlockEquitableMatrix (TruncatedPoly.stratumSize p c)
      (TruncatedPoly.one_le_stratumSize p c),
    Matrix.shiftedBlockEquitableQuotient_def]
  have hQ :
      Matrix.diagonal (fun i : Fin (c - 1) ↦ (TruncatedPoly.stratumDeg p c i : ℝ)) +
        Matrix.blockEquitableQuotient (TruncatedPoly.stratumSize p c)
          (fun i ↦ if 2 * (i.1 + 1) < c then 0 else 1)
          (Matrix.of fun i j ↦ if c ≤ (i.1 + 1) + (j.1 + 1) then 1 else 0) =
      TruncatedPoly.signlessLapQuotientMatrix p c := by
    rw [← TruncatedPoly.adjQuotientMatrix_eq_blockEquitableQuotient,
      TruncatedPoly.signlessLapQuotientMatrix_def, TruncatedPoly.degQuotientMatrix_def]
  rw [hQ]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TruncatedPoly.cast_stratumDeg]
  split_ifs <;> ring_nf

/-- The characteristic polynomial of `TruncatedPoly.signlessLapQuotientMatrix p c` splits over
`ℝ`. -/
theorem splits_charpoly_signlessLapQuotientMatrix {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (TruncatedPoly.signlessLapQuotientMatrix p c).charpoly.Splits :=
  splits_of_mul_eq_hermitian_charpoly
    ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).isHermitian_signlessLapMatrix ℝ)
    (charpoly_signlessLapMatrix_zeroDivisorGraph_truncatedPoly hc)

/-- Counting multiplicity, `TruncatedPoly.signlessLapQuotientMatrix p c` has `c - 1` real
eigenvalues. -/
theorem card_roots_charpoly_signlessLapQuotientMatrix {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (TruncatedPoly.signlessLapQuotientMatrix p c).charpoly.roots.card = c - 1 := by
  simpa [Fintype.card_fin] using
    card_roots_of_splits_charpoly (splits_charpoly_signlessLapQuotientMatrix (p := p) hc)

/-- **Unified signless Laplacian spectrum multiset** ($Q = 2 A_{1/2}$). -/
theorem signlessLapSpectrum_zeroDivisorGraph_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).signlessLapSpectrum =
      (TruncatedPoly.signlessLapQuotientMatrix p c).charpoly.roots +
        ∑ i : Fin (c - 1),
          Multiset.replicate (TruncatedPoly.stratumSize p c i - 1)
            (if 2 * (i.1 + 1) < c then (p : ℝ) ^ (i.1 + 1) - 1
              else (p : ℝ) ^ (i.1 + 1) - 3) := by
  rw [SimpleGraph.signlessLapSpectrum_def,
    charpoly_signlessLapMatrix_zeroDivisorGraph_truncatedPoly hc]
  have hQne : (TruncatedPoly.signlessLapQuotientMatrix p c).charpoly ≠ 0 :=
    (TruncatedPoly.signlessLapQuotientMatrix p c).charpoly_monic.ne_zero
  have hPne : (∏ i : Fin (c - 1),
      (Polynomial.X - Polynomial.C (if 2 * (i.1 + 1) < c then (p : ℝ) ^ (i.1 + 1) - 1
        else (p : ℝ) ^ (i.1 + 1) - 3)) ^ (TruncatedPoly.stratumSize p c i - 1)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦
      (Polynomial.monic_X_sub_C _).pow _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero hQne hPne), roots_prod_X_sub_C_pow]

/-- **Unified Laplacian characteristic polynomial factorization** into the Laplacian quotient factor
and the zero-sum stratum factors. -/
theorem charpoly_lapMatrix_zeroDivisorGraph_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).lapMatrix ℝ).charpoly =
      (TruncatedPoly.lapQuotientMatrix p c).charpoly *
        ∏ i : Fin (c - 1),
          (Polynomial.X - Polynomial.C ((p : ℝ) ^ (i.1 + 1) - 1)) ^
            (TruncatedPoly.stratumSize p c i - 1) := by
  rw [← Matrix.charpoly_reindex (TruncatedPoly.stratumSizeEquiv p c hc),
    TruncatedPoly.reindex_lapMatrix_stratumSizeEquiv hc]
  have hS :
      Matrix.diagonal (fun u : Σ i : Fin (c - 1), Fin (TruncatedPoly.stratumSize p c i) ↦
          (TruncatedPoly.stratumDeg p c u.1 : ℝ)) +
        Matrix.blockEquitableMatrix (TruncatedPoly.stratumSize p c)
          (fun i ↦ -(if 2 * (i.1 + 1) < c then (0 : ℝ) else 1))
          (Matrix.of fun i j ↦ -(if c ≤ (i.1 + 1) + (j.1 + 1) then (1 : ℝ) else 0)) =
      Matrix.shiftedBlockEquitableMatrix (TruncatedPoly.stratumSize p c)
        (fun i : Fin (c - 1) ↦ (TruncatedPoly.stratumDeg p c i : ℝ))
        (fun i ↦ -(if 2 * (i.1 + 1) < c then (0 : ℝ) else 1))
        (Matrix.of fun i j ↦ -(if c ≤ (i.1 + 1) + (j.1 + 1) then (1 : ℝ) else 0)) := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  rw [hS, Matrix.charpoly_shiftedBlockEquitableMatrix (TruncatedPoly.stratumSize p c)
      (TruncatedPoly.one_le_stratumSize p c),
    Matrix.shiftedBlockEquitableQuotient_def]
  have hQ :
      Matrix.diagonal (fun i : Fin (c - 1) ↦ (TruncatedPoly.stratumDeg p c i : ℝ)) +
        Matrix.blockEquitableQuotient (TruncatedPoly.stratumSize p c)
          (fun i ↦ -(if 2 * (i.1 + 1) < c then (0 : ℝ) else 1))
          (Matrix.of fun i j ↦ -(if c ≤ (i.1 + 1) + (j.1 + 1) then (1 : ℝ) else 0)) =
      TruncatedPoly.lapQuotientMatrix p c := by
    ext i j
    rw [Matrix.add_apply, Matrix.diagonal_apply, Matrix.blockEquitableQuotient_apply,
      TruncatedPoly.lapQuotientMatrix_apply, TruncatedPoly.degQuotientMatrix_apply,
      TruncatedPoly.adjQuotientMatrix_apply]
    simp only [Matrix.of_apply]
    split_ifs <;> ring
  rw [hQ]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TruncatedPoly.cast_stratumDeg]
  split_ifs <;> ring_nf

/-- **Complete closed-form factorization of the combinatorial Laplacian characteristic polynomial**
of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)` for every prime `p` and `2 ≤ c`. -/
theorem charpoly_lapMatrix_zeroDivisorGraph_truncatedPoly_factor {p c : ℕ} [Fact p.Prime]
    (hc : 2 ≤ c) :
    ((SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).lapMatrix ℝ).charpoly =
      Polynomial.X *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ i.1 + 1 ≠ c / 2),
          (Polynomial.X - Polynomial.C ((p : ℝ) ^ (i.1 + 1) - 1)) ^
            TruncatedPoly.stratumSize p c i) *
        (Polynomial.X - Polynomial.C ((p : ℝ) ^ (c / 2) - 1)) ^
          (TruncatedPoly.stratumSize p c ⟨c / 2 - 1, by omega⟩ - 1) := by
  rw [charpoly_lapMatrix_zeroDivisorGraph_truncatedPoly hc,
    TruncatedPoly.charpoly_lapQuotientMatrix hc]
  let mid : Fin (c - 1) := ⟨c / 2 - 1, by omega⟩
  have hmid_val : mid.1 + 1 = c / 2 := by dsimp [mid]; omega
  have hflt : Finset.univ.filter (fun i : Fin (c - 1) ↦ i.1 + 1 ≠ c / 2) =
      Finset.univ.erase mid := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
      Fin.ext_iff]
    dsimp only [mid]
    omega
  rw [hflt, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mid), hmid_val]
  have hmul :
      (∏ i ∈ Finset.univ.erase mid, (Polynomial.X - Polynomial.C ((p : ℝ) ^ (i.1 + 1) - 1))) *
        (∏ i ∈ Finset.univ.erase mid,
          (Polynomial.X - Polynomial.C ((p : ℝ) ^ (i.1 + 1) - 1)) ^
            (TruncatedPoly.stratumSize p c i - 1)) =
      ∏ i ∈ Finset.univ.erase mid,
        (Polynomial.X - Polynomial.C ((p : ℝ) ^ (i.1 + 1) - 1)) ^
          TruncatedPoly.stratumSize p c i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : 1 ≤ TruncatedPoly.stratumSize p c i := TruncatedPoly.one_le_stratumSize p c i
    rw [← pow_succ', Nat.sub_add_cancel h1]
  calc Polynomial.X *
          (∏ i ∈ Finset.univ.erase mid, (Polynomial.X - Polynomial.C ((p : ℝ) ^ (i.1 + 1) - 1))) *
          ((Polynomial.X - Polynomial.C ((p : ℝ) ^ (c / 2) - 1)) ^
              (TruncatedPoly.stratumSize p c mid - 1) *
            ∏ i ∈ Finset.univ.erase mid,
              (Polynomial.X - Polynomial.C ((p : ℝ) ^ (i.1 + 1) - 1)) ^
                (TruncatedPoly.stratumSize p c i - 1))
      = Polynomial.X *
          ((∏ i ∈ Finset.univ.erase mid, (Polynomial.X - Polynomial.C ((p : ℝ) ^ (i.1 + 1) - 1))) *
            ∏ i ∈ Finset.univ.erase mid,
              (Polynomial.X - Polynomial.C ((p : ℝ) ^ (i.1 + 1) - 1)) ^
                (TruncatedPoly.stratumSize p c i - 1)) *
          (Polynomial.X - Polynomial.C ((p : ℝ) ^ (c / 2) - 1)) ^
            (TruncatedPoly.stratumSize p c mid - 1) := by ring
    _ = _ := by rw [hmul]

/-- **Unified closed-form combinatorial Laplacian spectrum multiset** for every prime `p` and
`2 ≤ c`. -/
theorem lapSpectrum_zeroDivisorGraph_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).lapSpectrum =
      {0} +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ i.1 + 1 ≠ c / 2),
          Multiset.replicate (TruncatedPoly.stratumSize p c i) ((p : ℝ) ^ (i.1 + 1) - 1)) +
        Multiset.replicate (TruncatedPoly.stratumSize p c ⟨c / 2 - 1, by omega⟩ - 1)
          ((p : ℝ) ^ (c / 2) - 1) := by
  rw [SimpleGraph.lapSpectrum_def, charpoly_lapMatrix_zeroDivisorGraph_truncatedPoly_factor hc]
  have h1ne :
      (∏ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ i.1 + 1 ≠ c / 2),
        (Polynomial.X - Polynomial.C ((p : ℝ) ^ (i.1 + 1) - 1)) ^
          TruncatedPoly.stratumSize p c i) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).pow _).ne_zero
  have h2ne :
      ((Polynomial.X - Polynomial.C ((p : ℝ) ^ (c / 2) - 1)) ^
        (TruncatedPoly.stratumSize p c ⟨c / 2 - 1, by omega⟩ - 1)) ≠ 0 :=
    ((Polynomial.monic_X_sub_C _).pow _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero h1ne) h2ne),
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero h1ne),
    Polynomial.roots_X, roots_prod_X_sub_C_pow, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma mem_finset_sum_replicate_iff {ι α : Type*} (s : Finset ι) (m : ι → ℕ) (f : ι → α)
    (x : α) : x ∈ ∑ i ∈ s, Multiset.replicate (m i) (f i) → ∃ i ∈ s, x = f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.sum_cons]
    intro hx
    rcases Multiset.mem_add.mp hx with ha | ht
    · exact ⟨a, Finset.mem_cons_self a t, Multiset.eq_of_mem_replicate ha⟩
    · obtain ⟨i, hit, rfl⟩ := ih ht
      exact ⟨i, Finset.mem_cons_of_mem hit, rfl⟩

/-- **Unified Laplacian integrality**: for every prime `p` and every `c : ℕ`, the zero-divisor
graph of `TruncatedPoly p c` is Laplacian integral. -/
theorem isLaplacianIntegral_zeroDivisorGraph_truncatedPoly (p c : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).IsLaplacianIntegral := by
  by_cases hc : c ≤ 1
  · have : IsEmpty (Ring.nonZeroZeroDivisors (TruncatedPoly p c)) :=
      isEmpty_nonZeroZeroDivisors_truncatedPoly_of_le_one hc
    exact SimpleGraph.isLaplacianIntegral_of_isEmpty _
  · have hc2 : 2 ≤ c := by omega
    rw [SimpleGraph.isLaplacianIntegral_iff_forall_mem_lapSpectrum,
      lapSpectrum_zeroDivisorGraph_truncatedPoly hc2]
    intro μ hμ
    rcases Multiset.mem_add.mp hμ with h1 | h2
    · rcases Multiset.mem_add.mp h1 with h0 | hsum
      · exact ⟨0, by simp [Multiset.mem_singleton.mp h0]⟩
      · obtain ⟨i, -, rfl⟩ := mem_finset_sum_replicate_iff _ _ _ _ hsum
        exact ⟨(p : ℤ) ^ (i.1 + 1) - 1, by push_cast; rfl⟩
    · exact ⟨(p : ℤ) ^ (c / 2) - 1, by
        push_cast; exact Multiset.eq_of_mem_replicate h2⟩

end Papers.arxiv_2604_03101
