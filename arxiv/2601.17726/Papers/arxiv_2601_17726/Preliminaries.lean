module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhe Wei, Zhenzhen Lou, Changxiang He, "Signless Laplacian spectral conditions: Forbidden 4-cycle
and star embeddings", arXiv:2601.17726 (v1), https://arxiv.org/abs/2601.17726. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_17726/README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.MerrisFengYu
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianPerron
public import Papers.arxiv_2601_17726.Defs

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Preliminaries: Signless Laplacian Monotonicity, Equitable Quotients, and $S^+_{m, k+1}$ Bounds

This module formalizes the preliminary spectral results (Section 2 of `arXiv:2601.17726v1`) for
the signless Laplacian Turán problem for $\{C_4, K_{1, m-k}\}$ inside
`Papers.arxiv_2601_17726`:

1. **Subgraph monotonicity of the signless Laplacian spectral radius**
   (`lem_subgraph_radius_spanning`, `lem_subgraph_radius`): weak and strict monotonicity for both
   spanning subgraphs (`H ≤ G`) and general subgraphs (`H : G.Subgraph`) of a connected finite
   simple graph `G`.
2. **Equitable quotient eigenvalues and spectral radius** (`lem_1_equitable_eigenvalues`,
   `lem_1_equitable_spectralRadius`): eigenvalue inclusion `spectrum ℝ M ⊆ spectrum ℝ A` and
   spectral-radius equality `A.realSpectralRadius = M.realSpectralRadius` for equitable partitions.
3. **Merris–Feng–Yu upper bound and equality characterization** (`lem_bound_merris_feng`): the
   maximum average 2-degree upper bound on `G.signlessLapSpectralRadius` for connected graphs on
   a nontrivial vertex type, with equality iff `G` is regular or semi-regular bipartite.
4. **Equitable quotient matrix and tight spectral bounds for $S^+_{m, k+1}$**
   (`starPlusQuotientMatrix`, `isEquitablePartition_starPlusMatching`,
   `charpoly_starPlusQuotientMatrix`, `lem_2_lower_bound`, `lem_2_upper_bound`, `lem_2`):
   two-sided bounds
   $$m - k + \frac{1}{m^2} < q(S^+_{m, k+1}) < m - k + \frac{2(k + 1)}{m - k - 1}$$
   for `7 * k + 31 ≤ m`, together with the exact evaluation of the quotient characteristic
   polynomial at `m - k + 1 / m^2` (`lem_2_charpoly_eval_true`, `lem_2_line203_mismatch`).
5. **Extremal tightness properties of $S^+_{m, k+1}$** (`remark_extremal_starPlusMatching`).

## Main declarations

- `Papers.arxiv_2601_17726.lem_subgraph_radius_spanning`,
  `Papers.arxiv_2601_17726.lem_subgraph_radius`.
- `Papers.arxiv_2601_17726.lem_1_equitable_eigenvalues`,
  `Papers.arxiv_2601_17726.lem_1_equitable_spectralRadius`.
- `Papers.arxiv_2601_17726.lem_bound_merris_feng`.
- `Papers.arxiv_2601_17726.starPlusQuotientMatrix`,
  `Papers.arxiv_2601_17726.starPlusQuotientMatrix_def`,
  `Papers.arxiv_2601_17726.starPlusQuotientMatrix_00`..`starPlusQuotientMatrix_22`,
  `Papers.arxiv_2601_17726.isEquitablePartition_starPlusMatching`,
  `Papers.arxiv_2601_17726.charpoly_starPlusQuotientMatrix`,
  `Papers.arxiv_2601_17726.lem_2_charpoly_eval_true`,
  `Papers.arxiv_2601_17726.lem_2_line203_mismatch`,
  `Papers.arxiv_2601_17726.lem_2_lower_bound`,
  `Papers.arxiv_2601_17726.lem_2_upper_bound`,
  `Papers.arxiv_2601_17726.lem_2`.
- `Papers.arxiv_2601_17726.remark_extremal_starPlusMatching`.

## Source correspondence

Corresponds to Section 2 of
`The_Q-spectral_existation_of_C4-submittied-5.tex`
(`arXiv:2601.17726v1`): `\label{lem-subgraph-radius}`, and the remark on lines 219–224.

## Formalization Notes

In the proof of `\label{lem-2}` (`arXiv:2601.17726v1`, line 203), the intermediate algebraic
expansion of `f(m - k + 1 / m^2)` omits the `(m - k)(m - k - 6) / m^2`, `2(m - k) / m^4`, and
`1 / m^6` terms (`lem_2_line203_mismatch`). The exact value
`((m - k)(m - k - 3)) / m^2 + (2(m - k) - 3) / m^4 + 1 / m^6 - 4(k + 1)` remains strictly negative
for all `7 * k + 31 ≤ m` (`lem_2_charpoly_eval_true`), so `\label{lem-2}` holds as stated.
-/

public section

namespace Papers.arxiv_2601_17726

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Subgraph Monotonicity of the Signless Laplacian Spectral Radius -/

section SubgraphRadius

/-- For any connected finite simple graph `G` and spanning subgraph `H ≤ G`, the signless Laplacian
spectral radius satisfies `H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius`, with strict
inequality whenever `H < G`. -/
theorem lem_subgraph_radius_spanning {V : Type*} [Fintype V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hG : G.Connected) (hHG : H ≤ G) :
    H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius ∧
      (H < G → H.signlessLapSpectralRadius < G.signlessLapSpectralRadius) :=
  ⟨signlessLapSpectralRadius_mono hHG, hG.signlessLapSpectralRadius_lt_of_lt_right⟩

/-- For any connected finite simple graph `G` and subgraph `H : G.Subgraph` with nonempty vertex
set (excluding the empty subgraph of $K_1$),
`H.coe.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius`, with strict inequality whenever
`H ≠ ⊤`. -/
theorem lem_subgraph_radius {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (H : G.Subgraph) [Fintype H.verts] [DecidableRel H.coe.Adj]
    [Nonempty H.verts] :
    H.coe.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius ∧
      (H ≠ ⊤ → H.coe.signlessLapSpectralRadius < G.signlessLapSpectralRadius) :=
  ⟨H.hom.signlessLapSpectralRadius_le_of_injective Subgraph.hom_injective,
    hG.signlessLapSpectralRadius_coe_lt_of_ne_top⟩

end SubgraphRadius

/-! ### 2. Equitable Quotient Eigenvalues and Spectral Radius -/

section EquitableQuotient

/-- Every real eigenvalue of an equitable quotient matrix `M` corresponding to a surjective
partition `π : n → k` of a finite real matrix `A` is a real eigenvalue of `A`. -/
theorem lem_1_equitable_eigenvalues {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {π : n → k} (hπ : Function.Surjective π)
    {M : Matrix k k ℝ} {A : Matrix n n ℝ} (hEq : Matrix.IsEquitablePartition π M A) :
    spectrum ℝ M ⊆ spectrum ℝ A :=
  hEq.spectrum_subset hπ

/-- If `A` is a real symmetric irreducible (hence entrywise nonnegative) matrix on a nonempty
finite index type `n` with surjective equitable partition `π : n → k` and quotient matrix `M`, then
`A.realSpectralRadius = M.realSpectralRadius`. -/
theorem lem_1_equitable_spectralRadius {n k : Type*} [Fintype n] [Nonempty n]
    [Fintype k] [DecidableEq k] {π : n → k} (hπ : Function.Surjective π)
    {M : Matrix k k ℝ} {A : Matrix n n ℝ} (hEq : Matrix.IsEquitablePartition π M A)
    (hA : A.IsSymm) (hirr : A.IsIrreducible) :
    A.realSpectralRadius = M.realSpectralRadius :=
  hEq.realSpectralRadius_eq hπ (Matrix.isHermitian_iff_isSymm.mpr hA) hirr.nonneg

end EquitableQuotient

/-! ### 3. Merris–Feng–Yu Upper Bound and Equality Characterization -/

section MerrisFengBound

/-- For any connected finite simple graph `G` on a nontrivial vertex type (`|V| ≥ 2`), the signless
Laplacian spectral radius is bounded above by the maximum over `u : V` of `G.merrisVertexBound u`,
with equality if and only if `G` is regular or semi-regular bipartite. -/
theorem lem_bound_merris_feng {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius ≤ Finset.univ.sup' Finset.univ_nonempty G.merrisVertexBound ∧
      (G.signlessLapSpectralRadius = Finset.univ.sup' Finset.univ_nonempty G.merrisVertexBound ↔
        G.IsRegular ∨ G.IsSemiRegularBipartite) :=
  ⟨hG.signlessLapSpectralRadius_le_sup'_merris, hG.signlessLapSpectralRadius_eq_sup'_merris_iff⟩

end MerrisFengBound

/-! ### 4. Quotient Matrix and Tight Spectral Bounds for $S^+_{m, k+1}$ -/

section StarPlusQuotient

/-- The `3 × 3` equitable quotient matrix of the signless Laplacian of `starPlusMatching m k` with
respect to `starPlusPartition m k`:
row `0` is `[m - k - 1, 2 * k + 2, m - 3 * k - 3]`, row `1` is `[1, 3, 0]`, and row `2` is
`[1, 0, 1]`. -/
def starPlusQuotientMatrix (m k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (m : ℝ) - k - 1
    | 0, 1 => 2 * (k : ℝ) + 2
    | 0, 2 => (m : ℝ) - 3 * k - 3
    | 1, 0 => 1
    | 1, 1 => 3
    | 1, 2 => 0
    | 2, 0 => 1
    | 2, 1 => 0
    | 2, 2 => 1

/-- Definitional expansion of `starPlusQuotientMatrix`. -/
theorem starPlusQuotientMatrix_def (m k : ℕ) :
    starPlusQuotientMatrix m k =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (m : ℝ) - k - 1
        | 0, 1 => 2 * (k : ℝ) + 2
        | 0, 2 => (m : ℝ) - 3 * k - 3
        | 1, 0 => 1
        | 1, 1 => 3
        | 1, 2 => 0
        | 2, 0 => 1
        | 2, 1 => 0
        | 2, 2 => 1 := by
  unfold starPlusQuotientMatrix
  rfl

/-- `(0, 0)` entry of `starPlusQuotientMatrix m k`. -/
@[simp, grind =] theorem starPlusQuotientMatrix_00 (m k : ℕ) :
    starPlusQuotientMatrix m k 0 0 = (m : ℝ) - k - 1 := by
  rw [starPlusQuotientMatrix_def]; rfl

/-- `(0, 1)` entry of `starPlusQuotientMatrix m k`. -/
@[simp, grind =] theorem starPlusQuotientMatrix_01 (m k : ℕ) :
    starPlusQuotientMatrix m k 0 1 = 2 * (k : ℝ) + 2 := by
  rw [starPlusQuotientMatrix_def]; rfl

/-- `(0, 2)` entry of `starPlusQuotientMatrix m k`. -/
@[simp, grind =] theorem starPlusQuotientMatrix_02 (m k : ℕ) :
    starPlusQuotientMatrix m k 0 2 = (m : ℝ) - 3 * k - 3 := by
  rw [starPlusQuotientMatrix_def]; rfl

/-- `(1, 0)` entry of `starPlusQuotientMatrix m k`. -/
@[simp, grind =] theorem starPlusQuotientMatrix_10 (m k : ℕ) :
    starPlusQuotientMatrix m k 1 0 = 1 := by
  rw [starPlusQuotientMatrix_def]; rfl

/-- `(1, 1)` entry of `starPlusQuotientMatrix m k`. -/
@[simp, grind =] theorem starPlusQuotientMatrix_11 (m k : ℕ) :
    starPlusQuotientMatrix m k 1 1 = 3 := by
  rw [starPlusQuotientMatrix_def]; rfl

/-- `(1, 2)` entry of `starPlusQuotientMatrix m k`. -/
@[simp, grind =] theorem starPlusQuotientMatrix_12 (m k : ℕ) :
    starPlusQuotientMatrix m k 1 2 = 0 := by
  rw [starPlusQuotientMatrix_def]; rfl

/-- `(2, 0)` entry of `starPlusQuotientMatrix m k`. -/
@[simp, grind =] theorem starPlusQuotientMatrix_20 (m k : ℕ) :
    starPlusQuotientMatrix m k 2 0 = 1 := by
  rw [starPlusQuotientMatrix_def]; rfl

/-- `(2, 1)` entry of `starPlusQuotientMatrix m k`. -/
@[simp, grind =] theorem starPlusQuotientMatrix_21 (m k : ℕ) :
    starPlusQuotientMatrix m k 2 1 = 0 := by
  rw [starPlusQuotientMatrix_def]; rfl

/-- `(2, 2)` entry of `starPlusQuotientMatrix m k`. -/
@[simp, grind =] theorem starPlusQuotientMatrix_22 (m k : ℕ) :
    starPlusQuotientMatrix m k 2 2 = 1 := by
  rw [starPlusQuotientMatrix_def]; rfl

private lemma fin_two_ne_iff_eq_add_one (a b : Fin 2) : a ≠ b ↔ b = a + 1 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma neighborFinset_starPlusMatching_center (m k : ℕ) :
    (starPlusMatching m k).neighborFinset (.inl ()) = Finset.univ.erase (.inl ()) := by
  ext x
  simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun h h0 ↦ (starPlusMatching m k).ne_of_adj h h0.symm,
    fun hne ↦ isUniversal_starPlusMatching_center m k hne.symm⟩

private lemma neighborFinset_starPlusMatching_matching (m k : ℕ) (p : Fin (k + 1) × Fin 2) :
    (starPlusMatching m k).neighborFinset (.inr (.inl p)) =
      {.inl (), .inr (.inl (p.1, p.2 + 1))} := by
  ext (⟨⟩ | ⟨q | j⟩)
  · simp
  · simp only [mem_neighborFinset, starPlusMatching_adj, Finset.mem_insert, Finset.mem_singleton,
      Sum.inr.injEq, Sum.inl.injEq, Prod.ext_iff, reduceCtorEq, false_or]
    exact ⟨fun ⟨hp1, hp2⟩ ↦ ⟨hp1.symm, (fin_two_ne_iff_eq_add_one p.2 q.2).mp hp2⟩,
      fun ⟨hq1, hq2⟩ ↦ ⟨hq1.symm, (fin_two_ne_iff_eq_add_one p.2 q.2).mpr hq2⟩⟩
  · simp

private lemma neighborFinset_starPlusMatching_pendant (m k : ℕ) (j : Fin (m - 3 * k - 3)) :
    (starPlusMatching m k).neighborFinset (.inr (.inr j)) = {.inl ()} := by
  ext (⟨⟩ | ⟨q | l⟩) <;> simp

private lemma sum_neighborFinset_center {m k : ℕ} (f : StarPlusMatchingVert m k → ℝ) :
    ∑ v ∈ (starPlusMatching m k).neighborFinset (.inl ()), f v =
      (∑ q : Fin (k + 1) × Fin 2, f (.inr (.inl q))) +
        ∑ l : Fin (m - 3 * k - 3), f (.inr (.inr l)) := by
  rw [neighborFinset_starPlusMatching_center]
  have htot := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (.inl ()))
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type] at htot
  linarith

private lemma sum_filter_signlessLapMatrix_eq {m k : ℕ}
    (i : StarPlusMatchingVert m k) (b : Fin 3) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ starPlusPartition m k j = b),
        (starPlusMatching m k).signlessLapMatrix ℝ i j =
      ((starPlusMatching m k).degree i : ℝ) * (if starPlusPartition m k i = b then 1 else 0) +
        ∑ j ∈ (starPlusMatching m k).neighborFinset i,
          (if starPlusPartition m k j = b then (1 : ℝ) else 0) := by
  let x : StarPlusMatchingVert m k → ℝ := fun j ↦ if starPlusPartition m k j = b then 1 else 0
  have hmul : ((starPlusMatching m k).signlessLapMatrix ℝ *ᵥ x) i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ starPlusPartition m k j = b),
        (starPlusMatching m k).signlessLapMatrix ℝ i j := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_filter, x]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [← hmul, signlessLapMatrix_mulVec_apply]

/-- For `3 * k + 3 ≤ m`, `starPlusPartition m k` is an equitable partition of the signless Laplacian
matrix of `starPlusMatching m k` with quotient matrix `starPlusQuotientMatrix m k`. -/
theorem isEquitablePartition_starPlusMatching {m k : ℕ} (hmk : 3 * k + 3 ≤ m) :
    Matrix.IsEquitablePartition (starPlusPartition m k) (starPlusQuotientMatrix m k)
      ((starPlusMatching m k).signlessLapMatrix ℝ) := by
  rw [Matrix.isEquitablePartition_iff]
  intro i b
  rw [sum_filter_signlessLapMatrix_eq]
  rcases i with ⟨⟩ | (p | j)
  · rw [degree_starPlusMatching_center hmk, sum_neighborFinset_center, starPlusPartition_inl]
    simp only [starPlusPartition_inr_inl, starPlusPartition_inr_inr]
    have hcast1 : ((m - k - 1 : ℕ) : ℝ) = (m : ℝ) - k - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hcast2 : ((m - 3 * k - 3 : ℕ) : ℝ) = (m : ℝ) - 3 * k - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hcast1]
    fin_cases b
    · simp
    · simp only [Fin.mk_one, (by decide : (0 : Fin 3) ≠ 1), (by decide : (2 : Fin 3) ≠ 1),
        ↓reduceIte, mul_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, mul_one, add_zero, starPlusQuotientMatrix_01]
      push_cast; ring
    · simp [hcast2]
  · rw [degree_starPlusMatching_matching, neighborFinset_starPlusMatching_matching,
      Finset.sum_pair (by simp), starPlusPartition_inr_inl, starPlusPartition_inl,
      starPlusPartition_inr_inl]
    fin_cases b <;>
      norm_num [starPlusQuotientMatrix_10, starPlusQuotientMatrix_11, starPlusQuotientMatrix_12]
  · rw [degree_starPlusMatching_pendant, neighborFinset_starPlusMatching_pendant,
      Finset.sum_singleton, starPlusPartition_inr_inr, starPlusPartition_inl]
    fin_cases b <;>
      norm_num [starPlusQuotientMatrix_20, starPlusQuotientMatrix_21, starPlusQuotientMatrix_22]

/-- Characteristic polynomial of `starPlusQuotientMatrix m k`:
`X ^ 3 - C (m - k + 3) * X ^ 2 + C (3 * (m - k)) * X - C (4 * (k + 1))`. -/
theorem charpoly_starPlusQuotientMatrix (m k : ℕ) :
    (starPlusQuotientMatrix m k).charpoly =
      Polynomial.X ^ 3 - Polynomial.C ((m : ℝ) - k + 3) * Polynomial.X ^ 2 +
        Polynomial.C (3 * ((m : ℝ) - k)) * Polynomial.X -
        Polynomial.C (4 * ((k : ℝ) + 1)) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ 0 1 h01, Matrix.charmatrix_apply_ne _ 0 2 h02,
    Matrix.charmatrix_apply_ne _ 1 0 h10, Matrix.charmatrix_apply_ne _ 1 2 h12,
    Matrix.charmatrix_apply_ne _ 2 0 h20, Matrix.charmatrix_apply_ne _ 2 1 h21,
    starPlusQuotientMatrix_00, starPlusQuotientMatrix_01, starPlusQuotientMatrix_02,
    starPlusQuotientMatrix_10, starPlusQuotientMatrix_11, starPlusQuotientMatrix_12,
    starPlusQuotientMatrix_20, starPlusQuotientMatrix_21, starPlusQuotientMatrix_22,
    map_sub, map_add, map_mul, map_ofNat, map_one, map_zero]
  ring

/-- For `7 * k + 31 ≤ m`, evaluating `(starPlusQuotientMatrix m k).charpoly` at
`m - k + 1 / m ^ 2` yields the exact expansion
`((m - k) * (m - k - 3)) / m ^ 2 + (2 * (m - k) - 3) / m ^ 4 + 1 / m ^ 6 - 4 * (k + 1)`, which is
strictly negative. -/
theorem lem_2_charpoly_eval_true {m k : ℕ} (hm : 7 * k + 31 ≤ m) :
    Polynomial.eval ((m : ℝ) - k + 1 / (m : ℝ) ^ 2)
        (starPlusQuotientMatrix m k).charpoly =
      ((m : ℝ) - k) * ((m : ℝ) - k - 3) / (m : ℝ) ^ 2 +
        (2 * ((m : ℝ) - k) - 3) / (m : ℝ) ^ 4 + 1 / (m : ℝ) ^ 6 - 4 * ((k : ℝ) + 1) ∧
    Polynomial.eval ((m : ℝ) - k + 1 / (m : ℝ) ^ 2)
        (starPlusQuotientMatrix m k).charpoly < 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm31 : (7 : ℝ) * (k : ℝ) + 31 ≤ (m : ℝ) := by exact_mod_cast hm
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have heval : Polynomial.eval ((m : ℝ) - k + 1 / (m : ℝ) ^ 2)
      (starPlusQuotientMatrix m k).charpoly =
      ((m : ℝ) - k + 1 / (m : ℝ) ^ 2) * ((m : ℝ) - k - 3 + 1 / (m : ℝ) ^ 2) / (m : ℝ) ^ 2 -
        4 * ((k : ℝ) + 1) := by
    rw [charpoly_starPlusQuotientMatrix]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [heval]
    field_simp
    ring
  · rw [heval]
    have hinv_le : 1 / (m : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (sq_nonneg _)
    have hprod_lt :
        ((m : ℝ) - k + 1 / (m : ℝ) ^ 2) * ((m : ℝ) - k - 3 + 1 / (m : ℝ) ^ 2) < (m : ℝ) ^ 2 := by
      have hf1 : (m : ℝ) - k + 1 / (m : ℝ) ^ 2 ≤ (m : ℝ) + 1 := by linarith
      have hf2 : (m : ℝ) - k - 3 + 1 / (m : ℝ) ^ 2 ≤ (m : ℝ) - 2 := by linarith
      have hf1_nn : 0 ≤ (m : ℝ) - k + 1 / (m : ℝ) ^ 2 := by
        linarith [div_nonneg zero_le_one (sq_nonneg (m : ℝ))]
      have hf2_nn : 0 ≤ (m : ℝ) - k - 3 + 1 / (m : ℝ) ^ 2 := by
        linarith [div_nonneg zero_le_one (sq_nonneg (m : ℝ))]
      nlinarith
    have hdiv_lt :
        ((m : ℝ) - k + 1 / (m : ℝ) ^ 2) * ((m : ℝ) - k - 3 + 1 / (m : ℝ) ^ 2) / (m : ℝ) ^ 2 <
          1 :=
      (div_lt_one (sq_pos_of_pos hm_pos)).mpr hprod_lt
    linarith

/-- Concrete witness at `(m, k) = (31, 0)` (`7 * 0 + 31 ≤ 31`) showing that evaluating
`(starPlusQuotientMatrix 31 0).charpoly` at `31 + 1 / 31 ^ 2` differs from the truncated expression
`-3 / 31 ^ 4 + 3 * 31 / 31 ^ 2 - 4`. -/
theorem lem_2_line203_mismatch :
    Polynomial.eval ((31 : ℝ) + 1 / (31 : ℝ) ^ 2)
        (starPlusQuotientMatrix 31 0).charpoly ≠
      -3 / (31 : ℝ) ^ 4 + 3 * (31 : ℝ) / (31 : ℝ) ^ 2 - 4 := by
  rw [charpoly_starPlusQuotientMatrix]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Nat.cast_ofNat, Nat.cast_zero]
  norm_num

/-- Lower bound on the signless Laplacian spectral radius of `starPlusMatching m k`: for
`7 * k + 31 ≤ m`, `m - k + 1 / m ^ 2 < (starPlusMatching m k).signlessLapSpectralRadius`. -/
theorem lem_2_lower_bound {m k : ℕ} (hm : 7 * k + 31 ≤ m) :
    (m : ℝ) - k + 1 / (m : ℝ) ^ 2 < (starPlusMatching m k).signlessLapSpectralRadius := by
  let P : ℝ[X] := (starPlusQuotientMatrix m k).charpoly
  let x₀ : ℝ := (m : ℝ) - k + 1 / (m : ℝ) ^ 2
  have hx₀_neg : P.eval x₀ < 0 := (lem_2_charpoly_eval_true hm).2
  have hmonic : P.Monic := Matrix.charpoly_monic (starPlusQuotientMatrix m k)
  have hdeg : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
    decide
  have hlc : 0 ≤ P.leadingCoeff := by rw [hmonic.leadingCoeff]; exact zero_le_one
  obtain ⟨z, hz⟩ := Filter.Eventually.exists_forall_of_atTop
    ((P.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc).eventually_gt_atTop 0)
  let b : ℝ := max x₀ z
  have hb_pos : 0 < P.eval b := hz b (le_max_right x₀ z)
  have hmem : (0 : ℝ) ∈ Set.Icc (P.eval x₀) (P.eval b) := ⟨hx₀_neg.le, hb_pos.le⟩
  obtain ⟨r, ⟨hr_lo, _⟩, hr_eval⟩ :=
    intermediate_value_Icc (le_max_left x₀ z) P.continuous.continuousOn hmem
  have hx₀_lt_r : x₀ < r := hr_lo.lt_of_ne fun heq ↦ hx₀_neg.ne (heq ▸ hr_eval)
  have hnt : Nontrivial (StarPlusMatchingVert m k) :=
    ⟨.inl (), .inr (.inl (0, 0)), by simp⟩
  have hnonempty : Nonempty (StarPlusMatchingVert m k) := ⟨.inl ()⟩
  have hEq : Matrix.IsEquitablePartition (starPlusPartition m k) (starPlusQuotientMatrix m k)
      ((starPlusMatching m k).signlessLapMatrix ℝ) :=
    isEquitablePartition_starPlusMatching (by omega)
  have hπ : Function.Surjective (starPlusPartition m k) :=
    starPlusPartition_surjective (by omega)
  have hrad_eq : ((starPlusMatching m k).signlessLapMatrix ℝ).realSpectralRadius =
      (starPlusQuotientMatrix m k).realSpectralRadius :=
    lem_1_equitable_spectralRadius hπ hEq ((starPlusMatching m k).isSymm_signlessLapMatrix ℝ)
      (connected_starPlusMatching m k).isIrreducible_signlessLapMatrix
  have hdet : ((Matrix.scalar (Fin 3)) r - starPlusQuotientMatrix m k).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hr_eval
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMv : starPlusQuotientMatrix m k *ᵥ v = r • v := by
    ext a
    have ha := congrFun hv_zero a
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
      Pi.zero_apply, sub_eq_zero] at ha
    exact ha.symm
  have hr_le : r ≤ (starPlusMatching m k).signlessLapSpectralRadius := by
    rw [(starPlusMatching m k).signlessLapSpectralRadius_def, hrad_eq]
    exact (le_abs_self r).trans (Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hv_ne hMv)
  exact hx₀_lt_r.trans_le hr_le

private lemma merrisVertexBound_starPlusMatching_center {m k : ℕ} (hm : 3 * k + 3 ≤ m) :
    (starPlusMatching m k).merrisVertexBound (.inl ()) =
      (m : ℝ) - k + 2 * ((k : ℝ) + 1) / ((m : ℝ) - k - 1) := by
  rw [merrisVertexBound_apply, degree_starPlusMatching_center hm, sum_neighborFinset_center]
  simp_rw [degree_starPlusMatching_matching, degree_starPlusMatching_pendant]
  simp only [Nat.cast_ofNat, Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  have hcast1 : ((m - k - 1 : ℕ) : ℝ) = (m : ℝ) - k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hcast2 : ((m - 3 * k - 3 : ℕ) : ℝ) = (m : ℝ) - 3 * k - 3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hpos : (0 : ℝ) < (m : ℝ) - k - 1 := by
    rw [← hcast1]; exact Nat.cast_pos.mpr (by omega)
  rw [hcast1, hcast2]
  field_simp
  push_cast
  ring

private lemma merrisVertexBound_starPlusMatching_matching {m k : ℕ} (hm : 3 * k + 3 ≤ m)
    (p : Fin (k + 1) × Fin 2) :
    (starPlusMatching m k).merrisVertexBound (.inr (.inl p)) = ((m : ℝ) - k + 5) / 2 := by
  rw [merrisVertexBound_apply, degree_starPlusMatching_matching,
    neighborFinset_starPlusMatching_matching, Finset.sum_pair (by simp),
    degree_starPlusMatching_center hm, degree_starPlusMatching_matching]
  have hcast1 : ((m - k - 1 : ℕ) : ℝ) = (m : ℝ) - k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast1]
  push_cast
  ring

private lemma merrisVertexBound_starPlusMatching_pendant {m k : ℕ} (hm : 3 * k + 3 ≤ m)
    (j : Fin (m - 3 * k - 3)) :
    (starPlusMatching m k).merrisVertexBound (.inr (.inr j)) = (m : ℝ) - k := by
  rw [merrisVertexBound_apply, degree_starPlusMatching_pendant,
    neighborFinset_starPlusMatching_pendant, Finset.sum_singleton,
    degree_starPlusMatching_center hm]
  have hcast1 : ((m - k - 1 : ℕ) : ℝ) = (m : ℝ) - k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast1]
  push_cast
  ring

/-- Upper bound on the signless Laplacian spectral radius of `starPlusMatching m k`: for
`7 * k + 31 ≤ m`,
`(starPlusMatching m k).signlessLapSpectralRadius < m - k + 2 * (k + 1) / (m - k - 1)`. -/
theorem lem_2_upper_bound {m k : ℕ} (hm : 7 * k + 31 ≤ m) :
    (starPlusMatching m k).signlessLapSpectralRadius <
      (m : ℝ) - k + 2 * ((k : ℝ) + 1) / ((m : ℝ) - k - 1) := by
  have hnt : Nontrivial (StarPlusMatchingVert m k) :=
    ⟨.inl (), .inr (.inl (0, 0)), by simp⟩
  have hmk : 3 * k + 3 ≤ m := by omega
  obtain ⟨hle, heq_iff⟩ := lem_bound_merris_feng (connected_starPlusMatching m k)
  have hnot_eq : ¬ ((starPlusMatching m k).IsRegular ∨
      (starPlusMatching m k).IsSemiRegularBipartite) := by
    rintro (⟨d, hd⟩ | hsr)
    · have hd0 : m - k - 1 = d :=
        (degree_starPlusMatching_center hmk).symm.trans (hd (.inl ()))
      have hd1 : 2 = d :=
        (degree_starPlusMatching_matching m k (0, 0)).symm.trans (hd (.inr (.inl (0, 0))))
      omega
    · obtain ⟨c⟩ := hsr.isBipartite
      have h01 : c (.inl ()) ≠ c (.inr (.inl (0, 0))) := c.valid (by simp)
      have h02 : c (.inl ()) ≠ c (.inr (.inl (0, 1))) := c.valid (by simp)
      have h12 : c (.inr (.inl (0, 0))) ≠ c (.inr (.inl (0, 1))) := c.valid (by simp)
      omega
  have hlt_sup : (starPlusMatching m k).signlessLapSpectralRadius <
      Finset.univ.sup' Finset.univ_nonempty (starPlusMatching m k).merrisVertexBound :=
    hle.lt_of_ne (mt heq_iff.mp hnot_eq)
  have hmk_pos : (0 : ℝ) < (m : ℝ) - k - 1 := by
    have hm31 : (7 : ℝ) * (k : ℝ) + 31 ≤ (m : ℝ) := by exact_mod_cast hm
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hdiv_nn : 0 ≤ 2 * ((k : ℝ) + 1) / ((m : ℝ) - k - 1) :=
    div_nonneg (by positivity) hmk_pos.le
  refine hlt_sup.trans_le (Finset.sup'_le _ _ fun u _ ↦ ?_)
  rcases u with ⟨⟩ | (p | j)
  · exact (merrisVertexBound_starPlusMatching_center hmk).le
  · rw [merrisVertexBound_starPlusMatching_matching hmk]
    have hm31 : (7 : ℝ) * (k : ℝ) + 31 ≤ (m : ℝ) := by exact_mod_cast hm
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  · rw [merrisVertexBound_starPlusMatching_pendant hmk]
    linarith

/-- Two-sided bounds on the signless Laplacian spectral radius of `starPlusMatching m k` for
`7 * k + 31 ≤ m`:
`m - k + 1 / m ^ 2 < (starPlusMatching m k).signlessLapSpectralRadius` and
`(starPlusMatching m k).signlessLapSpectralRadius < m - k + 2 * (k + 1) / (m - k - 1)`. -/
theorem lem_2 {m k : ℕ} (hm : 7 * k + 31 ≤ m) :
    (m : ℝ) - k + 1 / (m : ℝ) ^ 2 < (starPlusMatching m k).signlessLapSpectralRadius ∧
      (starPlusMatching m k).signlessLapSpectralRadius <
        (m : ℝ) - k + 2 * ((k : ℝ) + 1) / ((m : ℝ) - k - 1) :=
  ⟨lem_2_lower_bound hm, lem_2_upper_bound hm⟩

end StarPlusQuotient

/-! ### 5. Extremal Tightness Properties of $S^+_{m, k+1}$ -/

section ExtremalRemark

/-- For `7 * k + 31 ≤ m`, the extremal graph `starPlusMatching m k` ($S^+_{m, k+1}$) has no
isolated vertices, has `m` edges, is both $C_4$-free and $K_{1, m - k}$-free, and satisfies the
strict lower bound `m - k + 1 / m ^ 2 < (starPlusMatching m k).signlessLapSpectralRadius`. -/
theorem remark_extremal_starPlusMatching {m k : ℕ} (hm : 7 * k + 31 ≤ m) :
    IsIsolatedFree (starPlusMatching m k) ∧
      (starPlusMatching m k).edgeFinset.card = m ∧
      (cycleGraph 4).Free (starPlusMatching m k) ∧
      (starGraph (0 : Fin (m - k + 1))).Free (starPlusMatching m k) ∧
      (m : ℝ) - k + 1 / (m : ℝ) ^ 2 < (starPlusMatching m k).signlessLapSpectralRadius :=
  ⟨isIsolatedFree_starPlusMatching m k,
    card_edgeFinset_starPlusMatching (by omega),
    free_cycleGraph_four_starPlusMatching m k,
    free_starGraph_starPlusMatching (by omega),
    lem_2_lower_bound hm⟩

end ExtremalRemark

end Papers.arxiv_2601_17726
