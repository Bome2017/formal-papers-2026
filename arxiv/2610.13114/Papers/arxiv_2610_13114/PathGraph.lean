module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Celine Prabha S, Dhivviyanandam I, "Degree
   Adjacency Diametrical Matrix of Graphs Spectral Properties and Energy Bounds",
   arXiv:2610.13114, https://arxiv.org/abs/2610.13114. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2610_13114.Defs

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Characteristic Polynomial of the DAD Matrix of Path Graphs

This module derives the trigonometric factorization of the adjacency characteristic polynomial of
`SimpleGraph.pathGraph n` over `ℝ` and proves the explicit recurrence formula for the
characteristic polynomial of the Degree–Adjacency–Diametrical matrix `dadMatrix (pathGraph n) ℝ`
for all `n ≥ 2`, together with a concrete `n = 3` non-vacuity witness.

## Main declarations

- `Papers.arxiv_2610_13114.charpoly_adjMatrix_pathGraph_eq_prod_trig`: trigonometric product
  factorization of `((SimpleGraph.pathGraph n).adjMatrix ℝ).charpoly`.
- `Papers.arxiv_2610_13114.charpoly_adjMatrix_pathGraph_zero`: base case `Φ_0(x) = 1` for the
  adjacency characteristic polynomial of `SimpleGraph.pathGraph 0`.
- `Papers.arxiv_2610_13114.charpoly_dadMatrix_pathGraph_two`: characteristic polynomial of
  `dadMatrix (SimpleGraph.pathGraph 2) ℝ`.
- `Papers.arxiv_2610_13114.charpoly_dadMatrix_pathGraph_of_three_le`: characteristic polynomial
  recurrence for `dadMatrix (SimpleGraph.pathGraph n) ℝ` when `3 ≤ n`.
- `Papers.arxiv_2610_13114.charpoly_dadMatrix_pathGraph`: combined formula for all `n ≥ 2`.
- `Papers.arxiv_2610_13114.charpoly_dadMatrix_pathGraph_three`: explicit polynomial identity at
  `n = 3`.

## Source correspondence

Corresponds to Section 2, Theorem 2.1 (`main.tex:211-343`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_13114

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Trigonometric Factorization of the Path Adjacency Characteristic Polynomial -/

/-- The monic adjacency characteristic polynomial of `SimpleGraph.pathGraph n` over `ℝ` factors
as `∏ k : Fin n, (X - C (2 * Real.cos (π * (k + 1) / (n + 1))))`. -/
theorem charpoly_adjMatrix_pathGraph_eq_prod_trig (n : ℕ) :
    ((SimpleGraph.pathGraph n).adjMatrix ℝ).charpoly =
      ∏ k : Fin n,
        (Polynomial.X -
          Polynomial.C (2 * Real.cos (Real.pi * ((k : ℕ) + 1) / ((n : ℝ) + 1)))) := by
  rw [SimpleGraph.charpoly_adjMatrix_real_eq_prod]
  refine Fintype.prod_equiv (finCongr (Fintype.card_fin n)) _ _ fun i ↦ ?_
  have heig :
      (SimpleGraph.pathGraph n).adjEigenvalues i =
        SimpleGraph.pathAdjEigenvalue n (finCongr (Fintype.card_fin n) i) := by
    have h := SimpleGraph.adjEigenvalues_pathGraph_eq_pathAdjEigenvalue n
      (finCongr (Fintype.card_fin n) i)
    simpa using h
  rw [heig, SimpleGraph.pathAdjEigenvalue_apply]
  congr 3
  simp only [Fin.val_cast, finCongr_apply]
  ring

/-- Base case $\Phi_0(x) = 1$ for the adjacency characteristic polynomial of the empty path
graph `SimpleGraph.pathGraph 0`. -/
theorem charpoly_adjMatrix_pathGraph_zero :
    ((SimpleGraph.pathGraph 0).adjMatrix ℝ).charpoly = 1 := by
  rw [charpoly_adjMatrix_pathGraph_eq_prod_trig 0]
  simp

/-! ### 2. Diameter and Vertex Degrees of `pathGraph n` -/

private lemma diam_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph n).diam = n - 1 := by
  have hle : (SimpleGraph.pathGraph n).ediam ≤ ((n - 1 : ℕ) : ℕ∞) := by
    rw [SimpleGraph.ediam, iSup_le_iff]
    intro i
    rw [SimpleGraph.eccent_pathGraph, Nat.cast_le]
    omega
  have hge : ((n - 1 : ℕ) : ℕ∞) ≤ (SimpleGraph.pathGraph n).ediam := by
    have h0 : (SimpleGraph.pathGraph n).eccent ⟨0, by omega⟩ = ((n - 1 : ℕ) : ℕ∞) := by
      rw [SimpleGraph.eccent_pathGraph]
      simp
    exact h0 ▸ (SimpleGraph.pathGraph n).eccent_le_ediam
  have heq : (SimpleGraph.pathGraph n).ediam = ((n - 1 : ℕ) : ℕ∞) := le_antisymm hle hge
  rw [SimpleGraph.diam, heq, ENat.toNat_natCast]

private lemma degree_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmem : (SimpleGraph.pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, SimpleGraph.pathGraph_adj,
      Fin.ext_iff]
    omega
  rw [hmem, Finset.card_singleton]

private lemma degree_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmem :
      (SimpleGraph.pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, SimpleGraph.pathGraph_adj,
      Fin.ext_iff]
    omega
  rw [hmem, Finset.card_singleton]

private lemma degree_pathGraph_interior {n : ℕ} {v : Fin n} (h0 : 0 < v.val)
    (h1 : v.val + 1 < n) :
    (SimpleGraph.pathGraph n).degree v = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmem :
      (SimpleGraph.pathGraph n).neighborFinset v =
        {⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      SimpleGraph.pathGraph_adj, Fin.ext_iff]
    omega
  have hne : (⟨v.val - 1, by omega⟩ : Fin n) ≠ ⟨v.val + 1, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]
    omega
  rw [hmem, Finset.card_pair hne]

/-! ### 3. Base Case `n = 2` -/

/-- The characteristic polynomial of `dadMatrix (SimpleGraph.pathGraph 2) ℝ` is
`X * (X - C 2)`. -/
theorem charpoly_dadMatrix_pathGraph_two :
    (dadMatrix (SimpleGraph.pathGraph 2) ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 2) := by
  have hdad : ∀ u v : Fin 2, dadMatrix (SimpleGraph.pathGraph 2) ℝ u v = 1 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      rw [dadMatrix_apply_self]
      by_cases hu0 : u = 0
      · subst hu0
        rw [show (0 : Fin 2) = ⟨0, by decide⟩ from rfl, degree_pathGraph_zero (by decide)]
        norm_num
      · have hu0' : u.val ≠ 0 := Fin.val_ne_of_ne hu0
        have hu_lt := u.isLt
        have hu1 : u = ⟨2 - 1, by decide⟩ := Fin.ext (by dsimp only; omega)
        rw [hu1, degree_pathGraph_last (by decide)]
        norm_num
    · have hadj : (SimpleGraph.pathGraph 2).Adj u v := by
        rw [SimpleGraph.pathGraph_adj]
        have huv' : u.val ≠ v.val := Fin.val_ne_of_ne huv
        have hu_lt := u.isLt
        have hv_lt := v.isLt
        omega
      exact dadMatrix_apply_of_adj ℝ hadj
  rw [Matrix.charpoly, Matrix.det_fin_two]
  have hc00 : (dadMatrix (SimpleGraph.pathGraph 2) ℝ).charmatrix 0 0 = Polynomial.X - 1 := by
    rw [Matrix.charmatrix_apply_eq, hdad 0 0, map_one]
  have hc01 : (dadMatrix (SimpleGraph.pathGraph 2) ℝ).charmatrix 0 1 = -1 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1), hdad 0 1, map_one]
  have hc10 : (dadMatrix (SimpleGraph.pathGraph 2) ℝ).charmatrix 1 0 = -1 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), hdad 1 0, map_one]
  have hc11 : (dadMatrix (SimpleGraph.pathGraph 2) ℝ).charmatrix 1 1 = Polynomial.X - 1 := by
    rw [Matrix.charmatrix_apply_eq, hdad 1 1, map_one]
  rw [hc00, hc01, hc10, hc11, Polynomial.C_ofNat]
  ring

/-! ### 4. Adjugate Corner Entries for `pathGraph (m + 1)` -/

private lemma charmatrix_pathGraph_submatrix_succ {R : Type*} [CommRing R] (m : ℕ) :
    ((SimpleGraph.pathGraph (m + 1)).adjMatrix R).charmatrix.submatrix Fin.succ Fin.succ =
      ((SimpleGraph.pathGraph m).adjMatrix R).charmatrix := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq]
  · have hne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
    have hadj : (SimpleGraph.pathGraph (m + 1)).Adj i.succ j.succ ↔
        (SimpleGraph.pathGraph m).Adj i j := by
      simp only [SimpleGraph.pathGraph_adj, Fin.val_succ]; omega
    simp [Matrix.charmatrix_apply_ne, hij, hne, hadj]

private lemma charmatrix_pathGraph_submatrix_castSucc {R : Type*} [CommRing R] (m : ℕ) :
    ((SimpleGraph.pathGraph (m + 1)).adjMatrix R).charmatrix.submatrix
        Fin.castSucc Fin.castSucc =
      ((SimpleGraph.pathGraph m).adjMatrix R).charmatrix := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq]
  · have hne : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_injective _ h)
    have hadj : (SimpleGraph.pathGraph (m + 1)).Adj i.castSucc j.castSucc ↔
        (SimpleGraph.pathGraph m).Adj i j := by
      simp only [SimpleGraph.pathGraph_adj, Fin.val_castSucc]
    simp [Matrix.charmatrix_apply_ne, hij, hne, hadj]

private lemma adjugate_charmatrix_pathGraph_zero_zero (m : ℕ) :
    ((SimpleGraph.pathGraph (m + 1)).adjMatrix ℝ).charmatrix.adjugate 0 0 =
      ((SimpleGraph.pathGraph m).adjMatrix ℝ).charpoly := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsub : (0 : Fin m.succ).succAbove = Fin.succ := funext Fin.zero_succAbove
  rw [hsub, charmatrix_pathGraph_submatrix_succ]
  simp [Matrix.charpoly]

private lemma adjugate_charmatrix_pathGraph_last_last (m : ℕ) :
    ((SimpleGraph.pathGraph (m + 1)).adjMatrix ℝ).charmatrix.adjugate
        (Fin.last m) (Fin.last m) =
      ((SimpleGraph.pathGraph m).adjMatrix ℝ).charpoly := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last,
    charmatrix_pathGraph_submatrix_castSucc, ← Matrix.charpoly]
  have hpow : (-1 : ℝ[X]) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
    rw [← two_mul]
    exact (even_two_mul _).neg_one_pow
  rw [hpow, one_mul]

private lemma adjugate_charmatrix_pathGraph_zero_last (m : ℕ) :
    ((SimpleGraph.pathGraph (m + 1)).adjMatrix ℝ).charmatrix.adjugate 0 (Fin.last m) = 1 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last]
  have hsub2 : (0 : Fin m.succ).succAbove = Fin.succ := funext Fin.zero_succAbove
  rw [hsub2]
  let N :=
    ((SimpleGraph.pathGraph (m + 1)).adjMatrix ℝ).charmatrix.submatrix Fin.castSucc Fin.succ
  have htri : N.IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := hij
    have hne : i.castSucc ≠ j.succ := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      omega
    have hnadj : ¬ (SimpleGraph.pathGraph (m + 1)).Adj i.castSucc j.succ := by
      simp only [SimpleGraph.pathGraph_adj, Fin.val_castSucc, Fin.val_succ]
      omega
    simp [N, Matrix.charmatrix_apply_ne, hne, hnadj]
  have hdiag : ∀ i : Fin m, N i i = -1 := fun i ↦ by
    have hne : i.castSucc ≠ i.succ := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      omega
    have hadj : (SimpleGraph.pathGraph (m + 1)).Adj i.castSucc i.succ := by
      simp [SimpleGraph.pathGraph_adj]
    simp [N, Matrix.charmatrix_apply_ne, hne, hadj]
  have hdet : N.det = (-1 : ℝ[X]) ^ m := by
    rw [Matrix.det_of_isLowerTriangular N htri]
    simp [hdiag]
  rw [hdet]
  simp only [Fin.val_last, Fin.val_zero, add_zero, ← pow_add, ← two_mul]
  exact (even_two_mul m).neg_one_pow

private lemma adjugate_charmatrix_pathGraph_last_zero (m : ℕ) :
    ((SimpleGraph.pathGraph (m + 1)).adjMatrix ℝ).charmatrix.adjugate (Fin.last m) 0 = 1 := by
  have hsym : ((SimpleGraph.pathGraph (m + 1)).adjMatrix ℝ).charmatrix.IsSymm := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.charmatrix_apply_ne, hij, Ne.symm hij, SimpleGraph.adj_comm]
  have hadj_sym :
      ((SimpleGraph.pathGraph (m + 1)).adjMatrix ℝ).charmatrix.adjugateᵀ =
        ((SimpleGraph.pathGraph (m + 1)).adjMatrix ℝ).charmatrix.adjugate := hsym.adjugate
  have hent := congr_fun (congr_fun hadj_sym 0) (Fin.last m)
  simpa [Matrix.transpose_apply] using hent.trans (adjugate_charmatrix_pathGraph_zero_last m)

/-! ### 5. Block Decomposition for `n = m + 3` -/

private def pathEndSplitEquiv (m : ℕ) : Fin 2 ⊕ Fin (m + 1) ≃ Fin (m + 3) where
  toFun
    | .inl 0 => ⟨0, by omega⟩
    | .inl 1 => ⟨m + 2, by omega⟩
    | .inr j => ⟨j.val + 1, by omega⟩
  invFun k :=
    if hk0 : k.val = 0 then .inl 0
    else if hkl : k.val = m + 2 then .inl 1
    else .inr ⟨k.val - 1, by omega⟩
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> simp
    · have h0 : j.val + 1 ≠ 0 := by omega
      have hl : j.val + 1 ≠ m + 2 := by omega
      simp only [h0, hl, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]
      omega
  right_inv k := by
    dsimp only
    split_ifs with hk0 hkl
    · exact Fin.ext hk0.symm
    · exact Fin.ext hkl.symm
    · exact Fin.ext (by dsimp only; omega)

private def pathCornerIdx (m : ℕ) : Fin 2 → Fin (m + 1)
  | 0 => 0
  | 1 => Fin.last m

private noncomputable def dadPathTopLeft (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ[X] :=
  Matrix.of fun i j ↦
    if i = j then Polynomial.X - 1 else Polynomial.C (-((m : ℝ) + 2))

private noncomputable def dadPathOffDiag (m : ℕ) : Matrix (Fin 2) (Fin (m + 1)) ℝ[X] :=
  Matrix.of fun i j ↦ if j = pathCornerIdx m i then (-1 : ℝ[X]) else 0

private noncomputable def dadPathInterior (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ[X] :=
  ((SimpleGraph.pathGraph (m + 1)).adjMatrix ℝ).charmatrix.map
    (Polynomial.compRingHom (Polynomial.X - Polynomial.C 2))

private lemma reindex_charmatrix_dadMatrix_pathGraph (m : ℕ) :
    (dadMatrix (SimpleGraph.pathGraph (m + 3)) ℝ).charmatrix.reindex
        (pathEndSplitEquiv m).symm (pathEndSplitEquiv m).symm =
      Matrix.fromBlocks (dadPathTopLeft m) (dadPathOffDiag m) (dadPathOffDiag m)ᵀ
        (dadPathInterior m) := by
  have hdiam : (SimpleGraph.pathGraph (m + 3)).diam = m + 2 := by
    rw [diam_pathGraph (by omega)]
    omega
  have hsym : ∀ u v : Fin (m + 3),
      (dadMatrix (SimpleGraph.pathGraph (m + 3)) ℝ).charmatrix u v =
        (dadMatrix (SimpleGraph.pathGraph (m + 3)) ℝ).charmatrix v u := by
    intro u v
    by_cases huv : u = v
    · subst huv; rfl
    · rw [Matrix.charmatrix_apply_ne _ _ _ huv, Matrix.charmatrix_apply_ne _ _ _ (Ne.symm huv)]
      have hT := congr_fun (congr_fun (isSymm_dadMatrix (SimpleGraph.pathGraph (m + 3)) ℝ) v) u
      rw [Matrix.transpose_apply] at hT
      rw [hT]
  have htopRight : ∀ (i : Fin 2) (j : Fin (m + 1)),
      (dadMatrix (SimpleGraph.pathGraph (m + 3)) ℝ).charmatrix
          (pathEndSplitEquiv m (.inl i)) (pathEndSplitEquiv m (.inr j)) =
        dadPathOffDiag m i j := by
    intro i j
    by_cases hi0 : i = 0
    · subst hi0
      have hne : (⟨0, by omega⟩ : Fin (m + 3)) ≠ ⟨j.val + 1, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      have hdist :
          (SimpleGraph.pathGraph (m + 3)).dist ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ ≠
            (SimpleGraph.pathGraph (m + 3)).diam := by
        rw [SimpleGraph.dist_pathGraph_eq_natDist, hdiam, Nat.dist]
        dsimp only; omega
      have hadj :
          (SimpleGraph.pathGraph (m + 3)).Adj ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ ↔
            j = pathCornerIdx m 0 := by
        simp only [SimpleGraph.pathGraph_adj, pathCornerIdx, Fin.ext_iff, Fin.val_zero]
        omega
      change (dadMatrix (SimpleGraph.pathGraph (m + 3)) ℝ).charmatrix
          ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ = dadPathOffDiag m 0 j
      rw [Matrix.charmatrix_apply_ne _ _ _ hne]
      by_cases hj : j = pathCornerIdx m 0
      · rw [dadMatrix_apply_of_adj ℝ (hadj.mpr hj)]
        simp [dadPathOffDiag, hj]
      · rw [dadMatrix_apply_of_dist_ne_diam ℝ hne (mt hadj.mp hj) hdist]
        simp [dadPathOffDiag, hj]
    · have hi0' : i.val ≠ 0 := Fin.val_ne_of_ne hi0
      have hi1 : i = 1 := Fin.ext (by omega)
      subst hi1
      have hne : (⟨m + 2, by omega⟩ : Fin (m + 3)) ≠ ⟨j.val + 1, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      have hdist :
          (SimpleGraph.pathGraph (m + 3)).dist ⟨m + 2, by omega⟩ ⟨j.val + 1, by omega⟩ ≠
            (SimpleGraph.pathGraph (m + 3)).diam := by
        rw [SimpleGraph.dist_pathGraph_eq_natDist, hdiam, Nat.dist]
        dsimp only; omega
      have hadj :
          (SimpleGraph.pathGraph (m + 3)).Adj ⟨m + 2, by omega⟩ ⟨j.val + 1, by omega⟩ ↔
            j = pathCornerIdx m 1 := by
        simp only [SimpleGraph.pathGraph_adj, pathCornerIdx, Fin.ext_iff, Fin.val_last]
        omega
      change (dadMatrix (SimpleGraph.pathGraph (m + 3)) ℝ).charmatrix
          ⟨m + 2, by omega⟩ ⟨j.val + 1, by omega⟩ = dadPathOffDiag m 1 j
      rw [Matrix.charmatrix_apply_ne _ _ _ hne]
      by_cases hj : j = pathCornerIdx m 1
      · rw [dadMatrix_apply_of_adj ℝ (hadj.mpr hj)]
        simp [dadPathOffDiag, hj]
      · rw [dadMatrix_apply_of_dist_ne_diam ℝ hne (mt hadj.mp hj) hdist]
        simp [dadPathOffDiag, hj]
  refine Matrix.ext fun x y ↦ ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  rcases x with i | i <;> rcases y with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, dadPathTopLeft, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Matrix.charmatrix_apply_eq, dadMatrix_apply_self]
      have hdeg :
          (SimpleGraph.pathGraph (m + 3)).degree (pathEndSplitEquiv m (.inl i)) = 1 := by
        by_cases hi0 : i = 0
        · subst hi0
          exact degree_pathGraph_zero (by omega)
        · have hi0' : i.val ≠ 0 := Fin.val_ne_of_ne hi0
          have hi1 : i = 1 := Fin.ext (by omega)
          subst hi1
          have hv : pathEndSplitEquiv m (.inl 1) = ⟨(m + 3) - 1, by omega⟩ :=
            Fin.ext (by simp [pathEndSplitEquiv])
          rw [hv]
          exact degree_pathGraph_last (by omega)
      rw [hdeg, Nat.cast_one, map_one]
    · have hne : pathEndSplitEquiv m (.inl i) ≠ pathEndSplitEquiv m (.inl j) :=
        (pathEndSplitEquiv m).injective.ne (Sum.inl_injective.ne hij)
      rw [Matrix.charmatrix_apply_ne _ _ _ hne]
      have hij' : i.val ≠ j.val := Fin.val_ne_of_ne hij
      have hnadj :
          ¬ (SimpleGraph.pathGraph (m + 3)).Adj
              (pathEndSplitEquiv m (.inl i)) (pathEndSplitEquiv m (.inl j)) := by
        by_cases hi0 : i = 0
        · subst hi0
          have hj1 : j = 1 := Fin.ext (by omega)
          subst hj1
          simp [pathEndSplitEquiv, SimpleGraph.pathGraph_adj]
        · have hi0' : i.val ≠ 0 := Fin.val_ne_of_ne hi0
          have hi1 : i = 1 := Fin.ext (by omega)
          have hj0 : j = 0 := Fin.ext (by omega)
          subst hi1; subst hj0
          simp [pathEndSplitEquiv, SimpleGraph.pathGraph_adj]
      have hdist :
          (SimpleGraph.pathGraph (m + 3)).dist
              (pathEndSplitEquiv m (.inl i)) (pathEndSplitEquiv m (.inl j)) =
            (SimpleGraph.pathGraph (m + 3)).diam := by
        rw [SimpleGraph.dist_pathGraph_eq_natDist, hdiam]
        by_cases hi0 : i = 0
        · subst hi0
          have hj1 : j = 1 := Fin.ext (by omega)
          subst hj1
          simp [pathEndSplitEquiv, Nat.dist]
        · have hi0' : i.val ≠ 0 := Fin.val_ne_of_ne hi0
          have hi1 : i = 1 := Fin.ext (by omega)
          have hj0 : j = 0 := Fin.ext (by omega)
          subst hi1; subst hj0
          simp [pathEndSplitEquiv, Nat.dist]
      rw [dadMatrix_apply_of_dist_eq_diam ℝ hne hnadj hdist, hdiam]
      simp only [hij, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat]
      rw [← map_neg Polynomial.C]
  · simp only [Matrix.fromBlocks_apply₁₂]
    exact htopRight i j
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply]
    rw [hsym]
    exact htopRight j i
  · simp only [Matrix.fromBlocks_apply₂₂, dadPathInterior, Matrix.map_apply,
      Polynomial.coe_compRingHom_apply]
    by_cases hij : i = j
    · subst hij
      have hdeg :
          (SimpleGraph.pathGraph (m + 3)).degree ⟨i.val + 1, by omega⟩ = 2 :=
        degree_pathGraph_interior (by dsimp only; omega) (by dsimp only; omega)
      change (dadMatrix (SimpleGraph.pathGraph (m + 3)) ℝ).charmatrix
          ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ =
        (((SimpleGraph.pathGraph (m + 1)).adjMatrix ℝ).charmatrix i i).comp
          (Polynomial.X - Polynomial.C 2)
      rw [Matrix.charmatrix_apply_eq, dadMatrix_apply_self, hdeg, Matrix.charmatrix_apply_eq]
      simp [Polynomial.C_ofNat]
    · have hne : (⟨i.val + 1, by omega⟩ : Fin (m + 3)) ≠ ⟨j.val + 1, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]
        intro h
        exact hij (Fin.ext (by omega))
      have hdist :
          (SimpleGraph.pathGraph (m + 3)).dist
              ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ≠
            (SimpleGraph.pathGraph (m + 3)).diam := by
        rw [SimpleGraph.dist_pathGraph_eq_natDist, hdiam, Nat.dist]
        dsimp only; omega
      have hadj :
          (SimpleGraph.pathGraph (m + 3)).Adj
              ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ↔
            (SimpleGraph.pathGraph (m + 1)).Adj i j := by
        simp only [SimpleGraph.pathGraph_adj]
        omega
      change (dadMatrix (SimpleGraph.pathGraph (m + 3)) ℝ).charmatrix
          ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
        (((SimpleGraph.pathGraph (m + 1)).adjMatrix ℝ).charmatrix i j).comp
          (Polynomial.X - Polynomial.C 2)
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.charmatrix_apply_ne _ _ _ hij]
      by_cases hG : (SimpleGraph.pathGraph (m + 1)).Adj i j
      · rw [dadMatrix_apply_of_adj ℝ (hadj.mpr hG), SimpleGraph.adjMatrix_apply]
        simp [hG]
      · rw [dadMatrix_apply_of_dist_ne_diam ℝ hne (mt hadj.mp hG) hdist,
          SimpleGraph.adjMatrix_apply]
        simp [hG]

/-! ### 6. Schur Complement Reduction and Chebyshev Recurrence -/

private lemma dadPathOffDiag_mul_adjugate_mul_transpose {K : Type*} [CommRing K] (m : ℕ)
    (f : ℝ[X] →+* K) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (a b : Fin 2) :
    ((dadPathOffDiag m).map f * A * (dadPathOffDiag m)ᵀ.map f) a b =
      A (pathCornerIdx m a) (pathCornerIdx m b) := by
  rw [Matrix.mul_apply]
  have hcol : ∀ k : Fin (m + 1),
      ((dadPathOffDiag m).map f * A) a k = -A (pathCornerIdx m a) k := fun k ↦ by
    rw [Matrix.mul_apply]
    simp only [dadPathOffDiag, Matrix.map_apply, Matrix.of_apply, apply_ite f, map_neg, map_one,
      map_zero, ite_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hcol]
  simp only [Matrix.map_apply, Matrix.transpose_apply, dadPathOffDiag, Matrix.of_apply,
    apply_ite f, map_neg, map_one, map_zero, mul_ite, mul_neg, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_neg]

private lemma det_dadPathInterior (m : ℕ) :
    (dadPathInterior m).det =
      (Polynomial.Chebyshev.S ℝ (m + 1 : ℤ)).comp (Polynomial.X - Polynomial.C 2) := by
  rw [dadPathInterior, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  change (Polynomial.compRingHom (Polynomial.X - Polynomial.C 2))
    (((SimpleGraph.pathGraph (m + 1)).adjMatrix ℝ).charpoly) = _
  rw [Polynomial.coe_compRingHom_apply,
    SimpleGraph.charpoly_adjMatrix_pathGraph_eq_chebyshev_S ℝ (m + 1)]
  norm_cast

private lemma det_dadPathInterior_ne_zero (m : ℕ) :
    (dadPathInterior m).det ≠ 0 := by
  intro h
  have hev := congrArg (Polynomial.eval (4 : ℝ)) h
  rw [det_dadPathInterior, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, show (4 : ℝ) - 2 = 2 by norm_num, Polynomial.Chebyshev.S_eval_two,
    Polynomial.eval_zero] at hev
  have hpos : (0 : ℝ) < (((m + 1 : ℤ) : ℝ) + 1) := by positivity
  linarith

private lemma chebyshev_S_sq_sub_one (m : ℤ) :
    Polynomial.Chebyshev.S ℝ m ^ 2 - 1 =
      Polynomial.Chebyshev.S ℝ (m - 1) * Polynomial.Chebyshev.S ℝ (m + 1) := by
  have h1 := Polynomial.Chebyshev.S_sq_add_S_sq ℝ m
  have h2 := Polynomial.Chebyshev.S_add_one ℝ m
  linear_combination h1 - h2 * Polynomial.Chebyshev.S ℝ (m + 1)

/-- For `3 ≤ n`, the characteristic polynomial of `dadMatrix (SimpleGraph.pathGraph n) ℝ` equals
`X * Φ_{n - 1}(X - 2) - (n - 1)^2 * Φ_{n - 2}(X - 2) + 2 * (1 - n)`, where `Φ_k` is the monic
adjacency characteristic polynomial of `SimpleGraph.pathGraph k`. -/
theorem charpoly_dadMatrix_pathGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (dadMatrix (SimpleGraph.pathGraph n) ℝ).charpoly =
      Polynomial.X *
          ((SimpleGraph.pathGraph (n - 1)).adjMatrix ℝ).charpoly.comp
            (Polynomial.X - Polynomial.C 2) -
        Polynomial.C (((n : ℝ) - 1) ^ 2) *
          ((SimpleGraph.pathGraph (n - 2)).adjMatrix ℝ).charpoly.comp
            (Polynomial.X - Polynomial.C 2) +
        Polynomial.C (2 * (1 - (n : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
  let K := FractionRing ℝ[X]
  let ι : ℝ[X] →+* K := algebraMap ℝ[X] K
  have hinj : Function.Injective ι := IsFractionRing.injective ℝ[X] K
  apply hinj
  have hchar :
      (dadMatrix (SimpleGraph.pathGraph (m + 3)) ℝ).charpoly =
        (Matrix.fromBlocks (dadPathTopLeft m) (dadPathOffDiag m) (dadPathOffDiag m)ᵀ
          (dadPathInterior m)).det := by
    rw [Matrix.charpoly, ← Matrix.det_reindex_self (pathEndSplitEquiv m).symm,
      reindex_charmatrix_dadMatrix_pathGraph]
  rw [hchar, RingHom.map_det, RingHom.mapMatrix_apply]
  have hmap_blocks :
      (Matrix.fromBlocks (dadPathTopLeft m) (dadPathOffDiag m) (dadPathOffDiag m)ᵀ
          (dadPathInterior m)).map ι =
        Matrix.fromBlocks ((dadPathTopLeft m).map ι) ((dadPathOffDiag m).map ι)
          ((dadPathOffDiag m)ᵀ.map ι) ((dadPathInterior m).map ι) := by
    ext (i | i) (j | j) <;> rfl
  rw [hmap_blocks]
  have hd_ne : ((dadPathInterior m).map ι).det ≠ 0 := by
    rw [← ι.mapMatrix_apply, ← RingHom.map_det]
    exact mt (fun h0 ↦ (map_eq_zero_iff ι hinj).mp h0) (det_dadPathInterior_ne_zero m)
  let : Invertible ((dadPathInterior m).map ι).det := invertibleOfNonzero hd_ne
  let : Invertible ((dadPathInterior m).map ι) :=
    Matrix.invertibleOfDetInvertible ((dadPathInterior m).map ι)
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq, Matrix.mul_smul, Matrix.smul_mul, invOf_eq_inv]
  let s0 : K := ι ((Polynomial.Chebyshev.S ℝ ((m : ℤ) - 1)).comp (Polynomial.X - Polynomial.C 2))
  let s1 : K := ι ((Polynomial.Chebyshev.S ℝ (m : ℤ)).comp (Polynomial.X - Polynomial.C 2))
  let s2 : K := ι ((Polynomial.Chebyshev.S ℝ ((m : ℤ) + 1)).comp (Polynomial.X - Polynomial.C 2))
  let s3 : K := ι ((Polynomial.Chebyshev.S ℝ ((m : ℤ) + 2)).comp (Polynomial.X - Polynomial.C 2))
  let x : K := ι Polynomial.X
  let d : K := ι (Polynomial.C ((m : ℝ) + 2))
  have hd_eq : ((dadPathInterior m).map ι).det = s2 := by
    rw [← ι.mapMatrix_apply, ← RingHom.map_det, det_dadPathInterior]
  have hadj_entry : ∀ a b : Fin 2,
      ((dadPathOffDiag m).map ι * ((dadPathInterior m).map ι).adjugate *
          (dadPathOffDiag m)ᵀ.map ι) a b =
        if a = b then s1 else 1 := by
    intro a b
    rw [dadPathOffDiag_mul_adjugate_mul_transpose]
    have hadj_map :
        ((dadPathInterior m).map ι).adjugate =
          ((SimpleGraph.pathGraph (m + 1)).adjMatrix ℝ).charmatrix.adjugate.map
            (ι.comp (Polynomial.compRingHom (Polynomial.X - Polynomial.C 2))) := by
      rw [← ι.mapMatrix_apply, ← RingHom.map_adjugate, dadPathInterior,
        ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, Matrix.map_map]
      rfl
    rw [hadj_map, Matrix.map_apply, RingHom.comp_apply, Polynomial.coe_compRingHom_apply]
    fin_cases a <;> fin_cases b
    · simp only [↓reduceIte, pathCornerIdx, adjugate_charmatrix_pathGraph_zero_zero,
        SimpleGraph.charpoly_adjMatrix_pathGraph_eq_chebyshev_S]
      rfl
    · simp [pathCornerIdx, adjugate_charmatrix_pathGraph_zero_last]
    · simp [pathCornerIdx, adjugate_charmatrix_pathGraph_last_zero]
    · simp only [↓reduceIte, pathCornerIdx, adjugate_charmatrix_pathGraph_last_last,
        SimpleGraph.charpoly_adjMatrix_pathGraph_eq_chebyshev_S]
      rfl
  have hS00 :
      ((dadPathTopLeft m).map ι -
          ((dadPathInterior m).map ι).det⁻¹ •
            ((dadPathOffDiag m).map ι * ((dadPathInterior m).map ι).adjugate *
              (dadPathOffDiag m)ᵀ.map ι)) 0 0 =
        x - 1 - s2⁻¹ * s1 := by
    simp [dadPathTopLeft, hadj_entry 0 0, hd_eq, x, smul_eq_mul]
  have hS11 :
      ((dadPathTopLeft m).map ι -
          ((dadPathInterior m).map ι).det⁻¹ •
            ((dadPathOffDiag m).map ι * ((dadPathInterior m).map ι).adjugate *
              (dadPathOffDiag m)ᵀ.map ι)) 1 1 =
        x - 1 - s2⁻¹ * s1 := by
    simp [dadPathTopLeft, hadj_entry 1 1, hd_eq, x, smul_eq_mul]
  have hS01 :
      ((dadPathTopLeft m).map ι -
          ((dadPathInterior m).map ι).det⁻¹ •
            ((dadPathOffDiag m).map ι * ((dadPathInterior m).map ι).adjugate *
              (dadPathOffDiag m)ᵀ.map ι)) 0 1 =
        -d - s2⁻¹ := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [Matrix.sub_apply, Matrix.map_apply, dadPathTopLeft, Matrix.of_apply, h01,
      ↓reduceIte, Matrix.smul_apply, smul_eq_mul, hadj_entry 0 1, mul_one, hd_eq]
    simp [d]
  have hS10 :
      ((dadPathTopLeft m).map ι -
          ((dadPathInterior m).map ι).det⁻¹ •
            ((dadPathOffDiag m).map ι * ((dadPathInterior m).map ι).adjugate *
              (dadPathOffDiag m)ᵀ.map ι)) 1 0 =
        -d - s2⁻¹ := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.sub_apply, Matrix.map_apply, dadPathTopLeft, Matrix.of_apply, h10,
      ↓reduceIte, Matrix.smul_apply, smul_eq_mul, hadj_entry 1 0, mul_one, hd_eq]
    simp [d]
  have hs2_ne : s2 ≠ 0 := hd_eq ▸ hd_ne
  have hinv : s2 * s2⁻¹ = 1 := mul_inv_cancel₀ hs2_ne
  have hinv' : s2⁻¹ * s2 = 1 := inv_mul_cancel₀ hs2_ne
  have hs_sq : s1 ^ 2 - 1 = s0 * s2 := by
    have h := congrArg (fun p : ℝ[X] ↦ ι (p.comp (Polynomial.X - Polynomial.C 2)))
      (chebyshev_S_sq_sub_one m)
    simpa only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp,
      Polynomial.one_comp, map_sub, map_pow, map_mul, map_one] using h
  have h2 : ι (Polynomial.C (2 : ℝ)) = 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, map_natCast, map_natCast, Nat.cast_ofNat]
  have hxc : ι (Polynomial.X - Polynomial.C 2) = x - 2 := by
    rw [map_sub, h2]
  have hs_rec0 : s2 = (x - 2) * s1 - s0 := by
    have h := congrArg (fun p : ℝ[X] ↦ ι (p.comp (Polynomial.X - Polynomial.C 2)))
      (Polynomial.Chebyshev.S_add_one ℝ m)
    simpa only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, map_sub, map_mul,
      hxc] using h
  have hs_rec1 : s3 = (x - 2) * s2 - s1 := by
    have h := congrArg (fun p : ℝ[X] ↦ ι (p.comp (Polynomial.X - Polynomial.C 2)))
      (Polynomial.Chebyshev.S_add_two ℝ m)
    simpa only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, map_sub, map_mul,
      hxc, add_assoc] using h
  have hLHS :
      ((dadPathInterior m).map ι).det *
          ((dadPathTopLeft m).map ι -
            ((dadPathInterior m).map ι).det⁻¹ •
              ((dadPathOffDiag m).map ι * ((dadPathInterior m).map ι).adjugate *
                (dadPathOffDiag m)ᵀ.map ι)).det =
        x * s3 - d ^ 2 * s2 - 2 * d := by
    rw [Matrix.det_fin_two, hS00, hS11, hS01, hS10, hd_eq]
    have hstep1 :
        s2 * ((x - 1 - s2⁻¹ * s1) * (x - 1 - s2⁻¹ * s1) - (-d - s2⁻¹) * (-d - s2⁻¹)) =
          s2 * ((x - 1) ^ 2 - d ^ 2) - 2 * (x - 1) * s1 - 2 * d + s2⁻¹ * (s1 ^ 2 - 1) := by
      linear_combination (-2 * (x - 1) * s1 - 2 * d + s2⁻¹ * (s1 ^ 2 - 1)) * hinv
    have hstep2 : s2⁻¹ * (s0 * s2) = s0 := by
      rw [← mul_assoc, mul_comm s2⁻¹ s0, mul_assoc, hinv', mul_one]
    rw [hstep1, hs_sq, hstep2]
    linear_combination hs_rec0 - x * hs_rec1
  rw [hLHS]
  have hs3_eq :
      ι (((SimpleGraph.pathGraph (m + 2)).adjMatrix ℝ).charpoly.comp
          (Polynomial.X - Polynomial.C 2)) = s3 := by
    rw [SimpleGraph.charpoly_adjMatrix_pathGraph_eq_chebyshev_S ℝ (m + 2)]
    simp [s3, Nat.cast_add]
  have hs2_eq :
      ι (((SimpleGraph.pathGraph (m + 1)).adjMatrix ℝ).charpoly.comp
          (Polynomial.X - Polynomial.C 2)) = s2 := by
    rw [SimpleGraph.charpoly_adjMatrix_pathGraph_eq_chebyshev_S ℝ (m + 1)]
    simp [s2, Nat.cast_add]
  have hc_sq : ι (Polynomial.C ((((m + 3 : ℕ) : ℝ) - 1) ^ 2)) = d ^ 2 := by
    have hnum : ((((m + 3 : ℕ) : ℝ) - 1) ^ 2) = ((m : ℝ) + 2) ^ 2 := by push_cast; ring
    rw [hnum, map_pow, map_pow]
  have hc_lin : ι (Polynomial.C (2 * (1 - ((m + 3 : ℕ) : ℝ)))) = -(2 * d) := by
    have hnum : 2 * (1 - ((m + 3 : ℕ) : ℝ)) = -(2 * ((m : ℝ) + 2)) := by push_cast; ring
    rw [hnum, map_neg, map_mul, map_neg, map_mul, h2]
  rw [map_add, map_sub, map_mul, map_mul, hs3_eq, hs2_eq, hc_sq, hc_lin]
  ring

/-- Combined characteristic polynomial formula for `dadMatrix (SimpleGraph.pathGraph n) ℝ` for
every `n ≥ 2`. -/
theorem charpoly_dadMatrix_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (dadMatrix (SimpleGraph.pathGraph n) ℝ).charpoly =
      if n = 2 then
        Polynomial.X * (Polynomial.X - Polynomial.C 2)
      else
        Polynomial.X *
            ((SimpleGraph.pathGraph (n - 1)).adjMatrix ℝ).charpoly.comp
              (Polynomial.X - Polynomial.C 2) -
          Polynomial.C (((n : ℝ) - 1) ^ 2) *
            ((SimpleGraph.pathGraph (n - 2)).adjMatrix ℝ).charpoly.comp
              (Polynomial.X - Polynomial.C 2) +
          Polynomial.C (2 * (1 - (n : ℝ))) := by
  by_cases hn2 : n = 2
  · subst hn2
    simpa only [↓reduceIte] using charpoly_dadMatrix_pathGraph_two
  · simp only [hn2, ↓reduceIte]
    exact charpoly_dadMatrix_pathGraph_of_three_le (by omega)

/-- Non-vacuity witness at `n = 3`:
`(dadMatrix (SimpleGraph.pathGraph 3) ℝ).charpoly = X^3 - 4*X^2 - X + 4`. -/
theorem charpoly_dadMatrix_pathGraph_three :
    (dadMatrix (SimpleGraph.pathGraph 3) ℝ).charpoly =
      Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 - Polynomial.X + 4 := by
  rw [charpoly_dadMatrix_pathGraph_of_three_le (n := 3) (by decide)]
  rw [show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl,
    SimpleGraph.charpoly_adjMatrix_pathGraph_eq_chebyshev_S ℝ 2,
    SimpleGraph.charpoly_adjMatrix_pathGraph_eq_chebyshev_S ℝ 1]
  norm_num [Polynomial.Chebyshev.S_two, Polynomial.Chebyshev.S_one, Polynomial.C_ofNat]
  ring

end Papers.arxiv_2610_13114
