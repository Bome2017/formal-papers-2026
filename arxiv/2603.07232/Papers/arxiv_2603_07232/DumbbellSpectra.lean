/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Pirzada, Ummer Mushtaq, Leonardo de
   Lima, "On distance integral and distance Laplacian integral graphs", arXiv:2603.07232,
   https://arxiv.org/abs/2603.07232. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_07232/README.md.
-/

public import Papers.arxiv_2603_07232.Spectra

/-!
# Distance and Distance-Laplacian Spectra of Dumbbell Graphs `\mathbf{DB}(W_{m,n})`

This module formalizes the exact characteristic polynomial factorizations and spectrum
integrality equivalences for both the distance matrix `D(\mathbf{DB}(W_{m,n}))` and the
distance Laplacian matrix `D^L(\mathbf{DB}(W_{m,n}))` of the dumbbell graph family from
`arXiv:2603.07232`:

- `charpoly_distanceMatrix_dumbbellWheelGraph`: exact characteristic polynomial of
  `D(\mathbf{DB}(W_{m,n}))` for `1 ≤ m`, `3 ≤ n` (repaired `\ref{121}`).
- `hasIntegralSpectrum_distanceMatrix_dumbbellWheelGraph_iff`: `D(\mathbf{DB}(W_{m,n}))` has
  integral spectrum iff `n ∈ {3, 4, 6}` and both `(m + n + 4)^2 - 16m` and `25m^2 + 25n^2 - 14mn`
  are integer squares.
- `charpoly_distLapMatrix_dumbbellWheelGraph`: exact characteristic polynomial of
  `D^L(\mathbf{DB}(W_{m,n}))` for `1 ≤ m`, `3 ≤ n` (repaired `\ref{l6}`).
- `hasIntegralSpectrum_distLapMatrix_dumbbellWheelGraph_iff`: `D^L(\mathbf{DB}(W_{m,n}))` has
  integral spectrum iff `n ∈ {3, 4, 6}` and `(3m - 3n - 4)^2 + 4mn` is an integer square.

## Source correspondence

Corresponds to Lemma `\ref{121}` (Section 2) and Lemma `\ref{l6}` (Section 3) of
`main_after_referee.tex`.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2603_07232

section DumbbellDistanceSpectrum

private lemma dumbbellWheel_distanceMatrix_symmBlocks {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    (dumbbellWheelGraph m n).distanceMatrix ℝ =
      Matrix.fromBlocks
        ((generalizedWheelGraph m n).distanceMatrix ℝ)
        (Matrix.fromBlocks
          (Matrix.of fun i j : Fin m ↦ if i = j then (1 : ℝ) else 3)
          (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ (2 : ℝ))
          (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ (2 : ℝ))
          (Matrix.of fun (_ _ : Fin n) ↦ (3 : ℝ)))
        (Matrix.fromBlocks
          (Matrix.of fun i j : Fin m ↦ if i = j then (1 : ℝ) else 3)
          (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ (2 : ℝ))
          (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ (2 : ℝ))
          (Matrix.of fun (_ _ : Fin n) ↦ (3 : ℝ)))
        ((generalizedWheelGraph m n).distanceMatrix ℝ) := by
  ext x y
  rcases x with (i | u) | (i | u) <;> rcases y with (j | v) | (j | v)
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₁₁]
    rw [dist_dumbbellWheelGraph hm (by omega), dist_generalizedWheelGraph hm (by omega)]
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₁₁]
    rw [dist_dumbbellWheelGraph hm (by omega), dist_generalizedWheelGraph hm (by omega)]
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
    rw [dist_dumbbellWheelGraph hm (by omega)]
    by_cases hij : i = j <;> simp [hij]
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.of_apply]
    rw [dist_dumbbellWheelGraph hm (by omega)]
    norm_num
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₁₁]
    rw [dist_dumbbellWheelGraph hm (by omega), dist_generalizedWheelGraph hm (by omega)]
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₁₁]
    rw [dist_dumbbellWheelGraph hm (by omega), dist_generalizedWheelGraph hm (by omega)]
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
    rw [dist_dumbbellWheelGraph hm (by omega)]
    norm_num
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    rw [dist_dumbbellWheelGraph hm (by omega)]
    norm_num
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
    rw [dist_dumbbellWheelGraph hm (by omega)]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
    rw [dist_dumbbellWheelGraph hm (by omega)]
    norm_num
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₂₂]
    rw [dist_dumbbellWheelGraph hm (by omega), dist_generalizedWheelGraph hm (by omega)]
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₂₂]
    rw [dist_dumbbellWheelGraph hm (by omega), dist_generalizedWheelGraph hm (by omega)]
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
    rw [dist_dumbbellWheelGraph hm (by omega)]
    norm_num
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    rw [dist_dumbbellWheelGraph hm (by omega)]
    norm_num
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₂₂]
    rw [dist_dumbbellWheelGraph hm (by omega), dist_generalizedWheelGraph hm (by omega)]
  · simp only [SimpleGraph.distanceMatrix_apply, Matrix.fromBlocks_apply₂₂]
    rw [dist_dumbbellWheelGraph hm (by omega), dist_generalizedWheelGraph hm (by omega)]

/-- Repaired Lemma `\ref{121}`: exact characteristic polynomial of `D(\mathbf{DB}(W_{m,n}))`
(`1 ≤ m`, `3 ≤ n`), indexing the cycle eigenvalues by `k = 1, \dots, n - 1` rather than
`k = 2, \dots, n`. -/
theorem charpoly_distanceMatrix_dumbbellWheelGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ((dumbbellWheelGraph m n).distanceMatrix ℝ).charpoly =
      (Polynomial.X ^ 2 + Polynomial.C ((m : ℝ) + (n : ℝ) + 4) * Polynomial.X +
        Polynomial.C (4 * (m : ℝ))) *
        (Polynomial.X ^ 2 - Polynomial.C (5 * (m : ℝ) + 5 * (n : ℝ) - 8) * Polynomial.X +
          Polynomial.C (16 * (m : ℝ) * (n : ℝ) - 20 * (m : ℝ) - 20 * (n : ℝ) + 16)) *
        (Polynomial.X + Polynomial.C 4) ^ (m - 1) *
        Polynomial.X ^ (m - 1) *
        ∏ k ∈ Finset.Ico 1 n,
          (Polynomial.X +
            Polynomial.C (2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))) ^ 2 := by
  let A := (generalizedWheelGraph m n).distanceMatrix ℝ
  let B := Matrix.fromBlocks
    (Matrix.of fun i j : Fin m ↦ if i = j then (1 : ℝ) else 3)
    (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ (2 : ℝ))
    (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ (2 : ℝ))
    (Matrix.of fun (_ _ : Fin n) ↦ (3 : ℝ))
  let e : (Fin m ⊕ Fin n) ≃ ((Σ _ : Unit, Fin m) ⊕ Fin n) :=
    Equiv.sumCongr (sigmaUnitEquiv (Fin m)).symm (Equiv.refl (Fin n))
  have hplus :
      (A + B).reindex e e =
        Matrix.fromBlocks
          (Matrix.shiftedBlockEquitableMatrix (fun _ : Unit ↦ m) (fun _ ↦ 1) (fun _ ↦ 5) 0)
          (Matrix.of fun _ _ ↦ 3)
          (Matrix.of fun _ _ ↦ 3)
          ((-2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
            (5 : ℝ) • (Matrix.of fun _ _ ↦ 1) +
            (-1 : ℝ) • (SimpleGraph.cycleGraph n).adjMatrix ℝ) := by
    ext x y
    rcases x with ⟨⟨⟩, i⟩ | u <;> rcases y with ⟨⟨⟩, j⟩ | v
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, A, B, e,
        Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply, Sum.map_inl,
        sigmaUnitEquiv_apply, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
        SimpleGraph.distanceMatrix_apply, Matrix.shiftedBlockEquitableMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨(), i⟩ : Σ _ : Unit, Fin m) ≠ ⟨(), j⟩ := fun h ↦
          hij (eq_of_heq (Sigma.mk.inj h).2)
        simp [hij, hne]; norm_num
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, A, B, e,
        Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
        Equiv.refl_apply, Sum.map_inl, Sum.map_inr, sigmaUnitEquiv_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply, SimpleGraph.distanceMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      simp; norm_num
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, A, B, e,
        Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
        Equiv.refl_apply, Sum.map_inl, Sum.map_inr, sigmaUnitEquiv_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.of_apply, SimpleGraph.distanceMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      simp; norm_num
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, A, B, e,
        Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
        Equiv.refl_apply, Sum.map_inr, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, SimpleGraph.distanceMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      by_cases huv : u = v
      · subst huv
        simp [SimpleGraph.adjMatrix_apply]; norm_num
      · by_cases hadj : (SimpleGraph.cycleGraph n).Adj u v
        · have hadj' : (generalizedWheelGraph m n).Adj (.inr u) (.inr v) := hadj
          simp [huv, hadj, hadj', SimpleGraph.adjMatrix_apply]; norm_num
        · have hadj' : ¬ (generalizedWheelGraph m n).Adj (.inr u) (.inr v) := hadj
          simp [huv, hadj, hadj', SimpleGraph.adjMatrix_apply]; norm_num
  have hminus :
      (A - B).reindex e e =
        Matrix.fromBlocks
          (Matrix.shiftedBlockEquitableMatrix (fun _ : Unit ↦ m) (fun _ ↦ -1) (fun _ ↦ -1) 0)
          (Matrix.of fun _ _ ↦ -1)
          (Matrix.of fun _ _ ↦ -1)
          ((-2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
            (-1 : ℝ) • (Matrix.of fun _ _ ↦ 1) +
            (-1 : ℝ) • (SimpleGraph.cycleGraph n).adjMatrix ℝ) := by
    ext x y
    rcases x with ⟨⟨⟩, i⟩ | u <;> rcases y with ⟨⟨⟩, j⟩ | v
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, A, B, e,
        Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply, Sum.map_inl,
        sigmaUnitEquiv_apply, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
        SimpleGraph.distanceMatrix_apply, Matrix.shiftedBlockEquitableMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨(), i⟩ : Σ _ : Unit, Fin m) ≠ ⟨(), j⟩ := fun h ↦
          hij (eq_of_heq (Sigma.mk.inj h).2)
        simp [hij, hne]; norm_num
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, A, B, e,
        Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
        Equiv.refl_apply, Sum.map_inl, Sum.map_inr, sigmaUnitEquiv_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply, SimpleGraph.distanceMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      simp; norm_num
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, A, B, e,
        Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
        Equiv.refl_apply, Sum.map_inl, Sum.map_inr, sigmaUnitEquiv_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.of_apply, SimpleGraph.distanceMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      simp; norm_num
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, A, B, e,
        Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
        Equiv.refl_apply, Sum.map_inr, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        SimpleGraph.distanceMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      by_cases huv : u = v
      · subst huv
        simp [SimpleGraph.adjMatrix_apply]; norm_num
      · by_cases hadj : (SimpleGraph.cycleGraph n).Adj u v
        · have hadj' : (generalizedWheelGraph m n).Adj (.inr u) (.inr v) := hadj
          simp [huv, hadj, hadj', SimpleGraph.adjMatrix_apply]; norm_num
        · have hadj' : ¬ (generalizedWheelGraph m n).Adj (.inr u) (.inr v) := hadj
          simp [huv, hadj, hadj', SimpleGraph.adjMatrix_apply]; norm_num
  have hcp_plus :
      (A + B).charpoly =
        (Polynomial.X ^ 2 - Polynomial.C (5 * (m : ℝ) + 5 * (n : ℝ) - 8) * Polynomial.X +
          Polynomial.C (16 * (m : ℝ) * (n : ℝ) - 20 * (m : ℝ) - 20 * (n : ℝ) + 16)) *
          (Polynomial.X + Polynomial.C 4) ^ (m - 1) *
          ∏ k ∈ Finset.Ico 1 n,
            (Polynomial.X + Polynomial.C (2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))) := by
    rw [← Matrix.charpoly_reindex e (A + B), hplus]
    rw [charpoly_fromBlocks_shiftedBlockEquitable_cycle (fun _ : Unit ↦ m) (fun _ ↦ hm) hn
      (fun _ ↦ 1) (fun _ ↦ 5) 0 (fun _ ↦ 3) (fun _ ↦ 3) (-2) 5 (-1)]
    let Qp2 : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 5 * (m : ℝ) - 4
        | 0, 1 => 3 * (n : ℝ)
        | 1, 0 => 3 * (m : ℝ)
        | 1, 1 => 5 * (n : ℝ) - 4
    have hQp_re :
        Matrix.reindex finTwoEquivUnitSum finTwoEquivUnitSum Qp2 =
          Matrix.fromBlocks
            (Matrix.shiftedBlockEquitableQuotient (fun _ : Unit ↦ m) (fun _ ↦ 1) (fun _ ↦ 5) 0)
            (Matrix.of fun _ (_ : Unit) ↦ (n : ℝ) * 3)
            (Matrix.of fun (_ : Unit) _ ↦ (m : ℝ) * 3)
            (Matrix.of fun (_ _ : Unit) ↦ (-2 : ℝ) + (n : ℝ) * 5 + 2 * (-1)) := by
      ext x y
      rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases y with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finTwoEquivUnitSum_symm_inl,
          Qp2, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.shiftedBlockEquitableQuotient_apply, ↓reduceIte]
        rw [Nat.cast_sub hm, Nat.cast_one]; ring
      · simp [Qp2]; ring
      · simp [Qp2]; ring
      · simp [Qp2]; ring
    rw [← hQp_re, Matrix.charpoly_reindex, charpoly_fin_two_eq, Fintype.prod_unique]
    simp only [Qp2, Matrix.of_apply]
    have h0 : Polynomial.X - Polynomial.C ((1 : ℝ) - 5) = Polynomial.X + Polynomial.C 4 := by
      rw [show (1 : ℝ) - 5 = -4 by norm_num, map_neg, sub_neg_eq_add]
    rw [h0]
    have hq_eq :
        Polynomial.X ^ 2 - Polynomial.C (5 * (m : ℝ) - 4 + (5 * (n : ℝ) - 4)) * Polynomial.X +
          Polynomial.C ((5 * (m : ℝ) - 4) * (5 * (n : ℝ) - 4) - 3 * (n : ℝ) * (3 * (m : ℝ))) =
          Polynomial.X ^ 2 - Polynomial.C (5 * (m : ℝ) + 5 * (n : ℝ) - 8) * Polynomial.X +
            Polynomial.C (16 * (m : ℝ) * (n : ℝ) - 20 * (m : ℝ) - 20 * (n : ℝ) + 16) := by
      congr 2 <;> ring_nf
    rw [hq_eq]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [sub_eq_add_neg]; ring
  have hcp_minus :
      (A - B).charpoly =
        (Polynomial.X ^ 2 + Polynomial.C ((m : ℝ) + (n : ℝ) + 4) * Polynomial.X +
          Polynomial.C (4 * (m : ℝ))) *
          Polynomial.X ^ (m - 1) *
          ∏ k ∈ Finset.Ico 1 n,
            (Polynomial.X + Polynomial.C (2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))) := by
    rw [← Matrix.charpoly_reindex e (A - B), hminus]
    rw [charpoly_fromBlocks_shiftedBlockEquitable_cycle (fun _ : Unit ↦ m) (fun _ ↦ hm) hn
      (fun _ ↦ -1) (fun _ ↦ -1) 0 (fun _ ↦ -1) (fun _ ↦ -1) (-2) (-1) (-1)]
    let Qm2 : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -(m : ℝ)
        | 0, 1 => -(n : ℝ)
        | 1, 0 => -(m : ℝ)
        | 1, 1 => -(n : ℝ) - 4
    have hQm_re :
        Matrix.reindex finTwoEquivUnitSum finTwoEquivUnitSum Qm2 =
          Matrix.fromBlocks
            (Matrix.shiftedBlockEquitableQuotient (fun _ : Unit ↦ m) (fun _ ↦ -1) (fun _ ↦ -1) 0)
            (Matrix.of fun _ (_ : Unit) ↦ (n : ℝ) * (-1))
            (Matrix.of fun (_ : Unit) _ ↦ (m : ℝ) * (-1))
            (Matrix.of fun (_ _ : Unit) ↦ (-2 : ℝ) + (n : ℝ) * (-1) + 2 * (-1)) := by
      ext x y
      rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases y with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finTwoEquivUnitSum_symm_inl,
          Qm2, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.shiftedBlockEquitableQuotient_apply, ↓reduceIte]
        rw [Nat.cast_sub hm, Nat.cast_one]; ring
      · simp [Qm2]
      · simp [Qm2]
      · simp [Qm2]; ring
    rw [← hQm_re, Matrix.charpoly_reindex, charpoly_fin_two_eq, Fintype.prod_unique]
    simp only [Qm2, Matrix.of_apply]
    have h0 : Polynomial.X - Polynomial.C ((-1 : ℝ) - -1) = Polynomial.X := by simp
    rw [h0]
    have hq_eq :
        Polynomial.X ^ 2 - Polynomial.C (-(m : ℝ) + (-(n : ℝ) - 4)) * Polynomial.X +
          Polynomial.C (-(m : ℝ) * (-(n : ℝ) - 4) - -(n : ℝ) * -(m : ℝ)) =
          Polynomial.X ^ 2 + Polynomial.C ((m : ℝ) + (n : ℝ) + 4) * Polynomial.X +
            Polynomial.C (4 * (m : ℝ)) := by
      rw [show -(m : ℝ) + (-(n : ℝ) - 4) = -((m : ℝ) + (n : ℝ) + 4) by ring, map_neg, neg_mul,
        sub_neg_eq_add]
      congr 1; ring_nf
    rw [hq_eq]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [sub_eq_add_neg]; ring
  have hprod_sq :
      (∏ k ∈ Finset.Ico 1 n,
        (Polynomial.X + Polynomial.C (2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))))) ^ 2 =
        ∏ k ∈ Finset.Ico 1 n,
          (Polynomial.X +
            Polynomial.C (2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))) ^ 2 := by
    rw [Finset.prod_pow]
  rw [dumbbellWheel_distanceMatrix_symmBlocks hm hn, charpoly_fromBlocks_symm_eq, hcp_plus,
    hcp_minus, ← hprod_sq]
  ring

/-- Necessary and sufficient integrality condition for `D(\mathbf{DB}(W_{m,n}))`
(`1 ≤ m`, `3 ≤ n`). -/
theorem hasIntegralSpectrum_distanceMatrix_dumbbellWheelGraph_iff {m n : ℕ} (hm : 1 ≤ m)
    (hn : 3 ≤ n) :
    ((dumbbellWheelGraph m n).distanceMatrix ℝ).HasIntegralSpectrum ↔
      (n = 3 ∨ n = 4 ∨ n = 6) ∧
        (∃ c₁ : ℤ, ((m : ℝ) + (n : ℝ) + 4) ^ 2 - 16 * (m : ℝ) = (c₁ : ℝ) ^ 2) ∧
        (∃ c₂ : ℤ,
          25 * (m : ℝ) ^ 2 + 25 * (n : ℝ) ^ 2 - 14 * (m : ℝ) * (n : ℝ) = (c₂ : ℝ) ^ 2) := by
  let b₁ : ℝ := -((m : ℝ) + (n : ℝ) + 4)
  let c₁ : ℝ := 4 * (m : ℝ)
  let q₁ : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C b₁ * Polynomial.X + Polynomial.C c₁
  let b₂ : ℝ := 5 * (m : ℝ) + 5 * (n : ℝ) - 8
  let c₂ : ℝ := 16 * (m : ℝ) * (n : ℝ) - 20 * (m : ℝ) - 20 * (n : ℝ) + 16
  let q₂ : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C b₂ * Polynomial.X + Polynomial.C c₂
  have hcp := charpoly_distanceMatrix_dumbbellWheelGraph hm hn
  have hcp_ne : ((dumbbellWheelGraph m n).distanceMatrix ℝ).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd₁_pos : 0 ≤ b₁ ^ 2 - 4 * c₁ := by
    have hid : b₁ ^ 2 - 4 * c₁ = ((m : ℝ) + (n : ℝ) + 4) ^ 2 - 16 * (m : ℝ) := by
      dsimp [b₁, c₁]; ring
    rw [hid]
    nlinarith [sq_nonneg ((m : ℝ) - (n : ℝ))]
  have hd₂_pos : 0 ≤ b₂ ^ 2 - 4 * c₂ := by
    have hid : b₂ ^ 2 - 4 * c₂ = 25 * (m : ℝ) ^ 2 + 25 * (n : ℝ) ^ 2 - 14 * (m : ℝ) * (n : ℝ) := by
      dsimp [b₂, c₂]; ring
    rw [hid]
    nlinarith [sq_nonneg ((m : ℝ) - (n : ℝ))]
  have hq₁_eq : q₁ = Polynomial.X ^ 2 + Polynomial.C ((m : ℝ) + (n : ℝ) + 4) * Polynomial.X +
      Polynomial.C (4 * (m : ℝ)) := by
    dsimp [q₁, b₁, c₁]
    rw [map_neg, neg_mul, sub_neg_eq_add]
  have hroots :
      ∀ r : ℝ, r ∈ ((dumbbellWheelGraph m n).distanceMatrix ℝ).charpoly.roots ↔
        q₁.IsRoot r ∨ q₂.IsRoot r ∨ (1 < m ∧ r = -4) ∨ (1 < m ∧ r = 0) ∨
          ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
            r = -(2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))) := by
    intro r
    rw [Polynomial.mem_roots hcp_ne, Polynomial.IsRoot.def, hcp, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, mul_eq_zero, mul_eq_zero,
      mul_eq_zero, mul_eq_zero]
    have hpow4 :
        ((Polynomial.X + Polynomial.C (4 : ℝ)) ^ (m - 1)).eval r = 0 ↔ r = -4 ∧ 1 < m := by
      rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        pow_eq_zero_iff', add_eq_zero_iff_eq_neg, Nat.sub_ne_zero_iff_lt]
    have hpow0 : (Polynomial.X ^ (m - 1) : ℝ[X]).eval r = 0 ↔ r = 0 ∧ 1 < m := by
      rw [Polynomial.eval_pow, Polynomial.eval_X, pow_eq_zero_iff', Nat.sub_ne_zero_iff_lt]
    have hprod :
        (∏ k ∈ Finset.Ico 1 n,
          (Polynomial.X +
            Polynomial.C (2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))) ^ 2).eval r = 0 ↔
          ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
            r = -(2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))) := by
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      simp only [Finset.mem_Ico, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, sq_eq_zero_iff, add_eq_zero_iff_eq_neg]
      exact ⟨fun ⟨k, ⟨hk1, hkn⟩, hr⟩ ↦ ⟨k, hk1, hkn, hr⟩,
        fun ⟨k, hk1, hkn, hr⟩ ↦ ⟨k, ⟨hk1, hkn⟩, hr⟩⟩
    have hq₂_eval : q₂.eval r =
        (Polynomial.X ^ 2 - Polynomial.C (5 * (m : ℝ) + 5 * (n : ℝ) - 8) * Polynomial.X +
          Polynomial.C (16 * (m : ℝ) * (n : ℝ) - 20 * (m : ℝ) - 20 * (n : ℝ) + 16)).eval r := rfl
    rw [← hq₁_eq, ← hq₂_eval, hpow4, hpow0, hprod]
    constructor
    · rintro ((((h1 | h2) | ⟨hr4, hm4⟩) | ⟨hr0, hm0⟩) | hcyc)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl ⟨hm4, hr4⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hm0, hr0⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hcyc)))
    · rintro (h1 | h2 | ⟨hm4, hr4⟩ | ⟨hm0, hr0⟩ | hcyc)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      · exact Or.inl (Or.inl (Or.inr ⟨hr4, hm4⟩))
      · exact Or.inl (Or.inr ⟨hr0, hm0⟩)
      · exact Or.inr hcyc
  rw [Matrix.hasIntegralSpectrum_iff]
  constructor
  · intro hint
    have hcos : n = 3 ∨ n = 4 ∨ n = 6 := by
      refine (forall_Ico_two_mul_cos_isInt_iff hn).mp fun k hk1 hkn ↦ ?_
      have hmem := (hroots (-(2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))))).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk1, hkn, rfl⟩))))
      obtain ⟨z, hz⟩ := hint _ hmem
      exact ⟨-z - 2, by push_cast; linarith⟩
    refine ⟨hcos, ?_, ?_⟩
    · let r₁ : ℝ := (b₁ + Real.sqrt (b₁ ^ 2 - 4 * c₁)) / 2
      let r₂ : ℝ := (b₁ - Real.sqrt (b₁ ^ 2 - 4 * c₁)) / 2
      obtain ⟨z₁, hz₁⟩ := hint r₁
        ((hroots r₁).mpr (Or.inl ((isRoot_quadratic_iff hd₁_pos).mpr (Or.inl rfl))))
      obtain ⟨z₂, hz₂⟩ := hint r₂
        ((hroots r₂).mpr (Or.inl ((isRoot_quadratic_iff hd₁_pos).mpr (Or.inr rfl))))
      have hdiff : Real.sqrt (b₁ ^ 2 - 4 * c₁) = ((z₁ - z₂ : ℤ) : ℝ) := by
        have : r₁ - r₂ = Real.sqrt (b₁ ^ 2 - 4 * c₁) := by dsimp [r₁, r₂]; ring
        push_cast; linarith
      have hid : b₁ ^ 2 - 4 * c₁ = ((m : ℝ) + (n : ℝ) + 4) ^ 2 - 16 * (m : ℝ) := by
        dsimp [b₁, c₁]; ring
      exact ⟨z₁ - z₂, by rw [← hid, ← Real.sq_sqrt hd₁_pos, hdiff]⟩
    · let r₁ : ℝ := (b₂ + Real.sqrt (b₂ ^ 2 - 4 * c₂)) / 2
      let r₂ : ℝ := (b₂ - Real.sqrt (b₂ ^ 2 - 4 * c₂)) / 2
      obtain ⟨z₁, hz₁⟩ := hint r₁
        ((hroots r₁).mpr (Or.inr (Or.inl ((isRoot_quadratic_iff hd₂_pos).mpr (Or.inl rfl)))))
      obtain ⟨z₂, hz₂⟩ := hint r₂
        ((hroots r₂).mpr (Or.inr (Or.inl ((isRoot_quadratic_iff hd₂_pos).mpr (Or.inr rfl)))))
      have hdiff : Real.sqrt (b₂ ^ 2 - 4 * c₂) = ((z₁ - z₂ : ℤ) : ℝ) := by
        have : r₁ - r₂ = Real.sqrt (b₂ ^ 2 - 4 * c₂) := by dsimp [r₁, r₂]; ring
        push_cast; linarith
      have hid : b₂ ^ 2 - 4 * c₂ =
          25 * (m : ℝ) ^ 2 + 25 * (n : ℝ) ^ 2 - 14 * (m : ℝ) * (n : ℝ) := by
        dsimp [b₂, c₂]; ring
      exact ⟨z₁ - z₂, by rw [← hid, ← Real.sq_sqrt hd₂_pos, hdiff]⟩
  · rintro ⟨hn', ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ r hr
    rcases (hroots r).mp hr with h1 | h2 | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨k, _, _, rfl⟩
    · have hdisc : b₁ ^ 2 - 4 * c₁ = (s₁ : ℝ) ^ 2 := by
        have hid : b₁ ^ 2 - 4 * c₁ = ((m : ℝ) + (n : ℝ) + 4) ^ 2 - 16 * (m : ℝ) := by
          dsimp [b₁, c₁]; ring
        linarith
      rw [isRoot_quadratic_iff hd₁_pos, hdisc, Real.sqrt_sq_eq_abs] at h1
      have hsq : ((-((m : ℤ) + (n : ℤ) + 4)) ^ 2 - s₁ ^ 2 : ℤ) = 4 * (4 * (m : ℤ)) := by
        have hR : ((-((m : ℝ) + (n : ℝ) + 4)) ^ 2 - (s₁ : ℝ) ^ 2) = 4 * (4 * (m : ℝ)) := by
          linarith
        exact_mod_cast hR
      have hpar := even_add_abs_and_sub_abs_of_sq_sub_eq_four_mul
        (-((m : ℤ) + (n : ℤ) + 4)) s₁ _ hsq
      have habs : |(s₁ : ℝ)| = ((|s₁| : ℤ) : ℝ) := Int.cast_abs.symm
      rcases h1 with hr | hr
      · obtain ⟨k, hk⟩ := hpar.1
        refine ⟨k, ?_⟩
        have hkR : (-((m : ℝ) + (n : ℝ) + 4) + ((|s₁| : ℤ) : ℝ)) = 2 * (k : ℝ) := by
          exact_mod_cast show -((m : ℤ) + (n : ℤ) + 4) + |s₁| = 2 * k by omega
        dsimp [b₁] at hr
        rw [habs] at hr
        linarith
      · obtain ⟨k, hk⟩ := hpar.2
        refine ⟨k, ?_⟩
        have hkR : (-((m : ℝ) + (n : ℝ) + 4) - ((|s₁| : ℤ) : ℝ)) = 2 * (k : ℝ) := by
          exact_mod_cast show -((m : ℤ) + (n : ℤ) + 4) - |s₁| = 2 * k by omega
        dsimp [b₁] at hr
        rw [habs] at hr
        linarith
    · have hdisc : b₂ ^ 2 - 4 * c₂ = (s₂ : ℝ) ^ 2 := by
        have hid : b₂ ^ 2 - 4 * c₂ =
            25 * (m : ℝ) ^ 2 + 25 * (n : ℝ) ^ 2 - 14 * (m : ℝ) * (n : ℝ) := by
          dsimp [b₂, c₂]; ring
        linarith
      rw [isRoot_quadratic_iff hd₂_pos, hdisc, Real.sqrt_sq_eq_abs] at h2
      have hsq : ((5 * (m : ℤ) + 5 * (n : ℤ) - 8) ^ 2 - s₂ ^ 2 : ℤ) =
          4 * (16 * (m : ℤ) * (n : ℤ) - 20 * (m : ℤ) - 20 * (n : ℤ) + 16) := by
        have hR : ((5 * (m : ℝ) + 5 * (n : ℝ) - 8) ^ 2 - (s₂ : ℝ) ^ 2) =
            4 * (16 * (m : ℝ) * (n : ℝ) - 20 * (m : ℝ) - 20 * (n : ℝ) + 16) := by
          linarith
        exact_mod_cast hR
      have hpar := even_add_abs_and_sub_abs_of_sq_sub_eq_four_mul
        (5 * (m : ℤ) + 5 * (n : ℤ) - 8) s₂ _ hsq
      have habs : |(s₂ : ℝ)| = ((|s₂| : ℤ) : ℝ) := Int.cast_abs.symm
      rcases h2 with hr | hr
      · obtain ⟨k, hk⟩ := hpar.1
        refine ⟨k, ?_⟩
        have hkR : (5 * (m : ℝ) + 5 * (n : ℝ) - 8 + ((|s₂| : ℤ) : ℝ)) = 2 * (k : ℝ) := by
          exact_mod_cast show 5 * (m : ℤ) + 5 * (n : ℤ) - 8 + |s₂| = 2 * k by omega
        dsimp [b₂] at hr
        rw [habs] at hr
        linarith
      · obtain ⟨k, hk⟩ := hpar.2
        refine ⟨k, ?_⟩
        have hkR : (5 * (m : ℝ) + 5 * (n : ℝ) - 8 - ((|s₂| : ℤ) : ℝ)) = 2 * (k : ℝ) := by
          exact_mod_cast show 5 * (m : ℤ) + 5 * (n : ℤ) - 8 - |s₂| = 2 * k by omega
        dsimp [b₂] at hr
        rw [habs] at hr
        linarith
    · exact ⟨-4, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · obtain ⟨z, hz⟩ := (forall_two_mul_cos_isInt_iff hn).mpr hn' k
      exact ⟨-(2 + z), by push_cast; linarith⟩

end DumbbellDistanceSpectrum

section DumbbellDistLapSpectrum

private lemma dumbbellWheel_distLapMatrix_symmBlocks {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    (dumbbellWheelGraph m n).distLapMatrix ℝ =
      Matrix.fromBlocks
        (Matrix.diagonal (Sum.elim
          (fun _ : Fin m ↦ 5 * (m : ℝ) + 3 * (n : ℝ) - 4)
          (fun _ : Fin n ↦ 3 * (m : ℝ) + 5 * (n : ℝ) - 4)) -
          (generalizedWheelGraph m n).distanceMatrix ℝ)
        (-Matrix.fromBlocks
          (Matrix.of fun i j : Fin m ↦ if i = j then (1 : ℝ) else 3)
          (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ (2 : ℝ))
          (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ (2 : ℝ))
          (Matrix.of fun (_ _ : Fin n) ↦ (3 : ℝ)))
        (-Matrix.fromBlocks
          (Matrix.of fun i j : Fin m ↦ if i = j then (1 : ℝ) else 3)
          (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ (2 : ℝ))
          (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ (2 : ℝ))
          (Matrix.of fun (_ _ : Fin n) ↦ (3 : ℝ)))
        (Matrix.diagonal (Sum.elim
          (fun _ : Fin m ↦ 5 * (m : ℝ) + 3 * (n : ℝ) - 4)
          (fun _ : Fin n ↦ 3 * (m : ℝ) + 5 * (n : ℝ) - 4)) -
          (generalizedWheelGraph m n).distanceMatrix ℝ) := by
  let t1 : ℝ := 5 * (m : ℝ) + 3 * (n : ℝ) - 4
  let t2 : ℝ := 3 * (m : ℝ) + 5 * (n : ℝ) - 4
  have htr :
      (dumbbellWheelGraph m n).transmissionMatrix ℝ =
        Matrix.fromBlocks
          (Matrix.diagonal (Sum.elim (fun _ : Fin m ↦ t1) (fun _ : Fin n ↦ t2)))
          0 0
          (Matrix.diagonal (Sum.elim (fun _ : Fin m ↦ t1) (fun _ : Fin n ↦ t2))) := by
    ext x y
    rcases x with (i | u) | (i | u) <;> rcases y with (j | v) | (j | v)
    · by_cases hij : i = j
      · subst hij
        rw [SimpleGraph.transmissionMatrix_apply_eq,
          transmission_dumbbellWheelGraph_inl_inl hm (by omega), Matrix.fromBlocks_apply₁₁,
          Matrix.diagonal_apply_eq, Sum.elim_inl]
        dsimp [t1]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      · simp [hij, Sum.inl.injEq]
    · simp
    · simp
    · simp
    · simp
    · by_cases huv : u = v
      · subst huv
        rw [SimpleGraph.transmissionMatrix_apply_eq, transmission_dumbbellWheelGraph_inl_inr hm hn,
          Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq, Sum.elim_inr]
        dsimp [t2]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      · simp [huv, Sum.inr.injEq]
    · simp
    · simp
    · simp
    · simp
    · by_cases hij : i = j
      · subst hij
        rw [SimpleGraph.transmissionMatrix_apply_eq,
          transmission_dumbbellWheelGraph_inr_inl hm (by omega), Matrix.fromBlocks_apply₂₂,
          Matrix.diagonal_apply_eq, Sum.elim_inl]
        dsimp [t1]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      · simp [hij, Sum.inl.injEq]
    · simp
    · simp
    · simp
    · simp
    · by_cases huv : u = v
      · subst huv
        rw [SimpleGraph.transmissionMatrix_apply_eq, transmission_dumbbellWheelGraph_inr_inr hm hn,
          Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq, Sum.elim_inr]
        dsimp [t2]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      · simp [huv, Sum.inr.injEq]
  rw [SimpleGraph.distLapMatrix_def, htr, dumbbellWheel_distanceMatrix_symmBlocks hm hn]
  ext x y
  rcases x with (i | u) | (i | u) <;> rcases y with (j | v) | (j | v) <;>
    simp [t1, t2, eq_comm]
  · by_cases hij : i = j <;> simp [hij]
  · by_cases huv : u = v <;> simp [huv]
  · by_cases hij : i = j <;> simp [hij]
  · by_cases huv : u = v <;> simp [huv]

/-- Repaired Lemma `\ref{l6}`: exact characteristic polynomial of `D^L(\mathbf{DB}(W_{m,n}))`
(`1 ≤ m`, `3 ≤ n`), correcting the misplaced multiplicity exponent on the cycle eigenvalues
`3m + 5n - 2 + 2 cos(2kπ/n)` (each having multiplicity `2` for `k = 1, \dots, n - 1`). -/
theorem charpoly_distLapMatrix_dumbbellWheelGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ((dumbbellWheelGraph m n).distLapMatrix ℝ).charpoly =
      Polynomial.X *
        (Polynomial.X - Polynomial.C (3 * (m : ℝ) + 3 * (n : ℝ))) *
        (Polynomial.X ^ 2 - Polynomial.C (9 * (m : ℝ) + 9 * (n : ℝ) - 4) * Polynomial.X +
          Polynomial.C ((6 * (m : ℝ) + 3 * (n : ℝ) - 4) * (3 * (m : ℝ) + 6 * (n : ℝ)) -
            (m : ℝ) * (n : ℝ))) *
        (Polynomial.X - Polynomial.C (5 * (m : ℝ) + 3 * (n : ℝ))) ^ (m - 1) *
        (Polynomial.X - Polynomial.C (5 * (m : ℝ) + 3 * (n : ℝ) - 4)) ^ (m - 1) *
        ∏ k ∈ Finset.Ico 1 n,
          (Polynomial.X - Polynomial.C (3 * (m : ℝ) + 5 * (n : ℝ) - 2 +
            2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))) ^ 2 := by
  let t1 : ℝ := 5 * (m : ℝ) + 3 * (n : ℝ) - 4
  let t2 : ℝ := 3 * (m : ℝ) + 5 * (n : ℝ) - 4
  let A := Matrix.diagonal (Sum.elim (fun _ : Fin m ↦ t1) (fun _ : Fin n ↦ t2)) -
    (generalizedWheelGraph m n).distanceMatrix ℝ
  let B := -Matrix.fromBlocks
    (Matrix.of fun i j : Fin m ↦ if i = j then (1 : ℝ) else 3)
    (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ (2 : ℝ))
    (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ (2 : ℝ))
    (Matrix.of fun (_ _ : Fin n) ↦ (3 : ℝ))
  let e : (Fin m ⊕ Fin n) ≃ ((Σ _ : Unit, Fin m) ⊕ Fin n) :=
    Equiv.sumCongr (sigmaUnitEquiv (Fin m)).symm (Equiv.refl (Fin n))
  have hplus :
      (A + B).reindex e e =
        Matrix.fromBlocks
          (Matrix.shiftedBlockEquitableMatrix (fun _ : Unit ↦ m)
            (fun _ ↦ t1 - 1) (fun _ ↦ -5) 0)
          (Matrix.of fun _ _ ↦ -3)
          (Matrix.of fun _ _ ↦ -3)
          ((t2 + 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
            (-5 : ℝ) • (Matrix.of fun _ _ ↦ 1) +
            (1 : ℝ) • (SimpleGraph.cycleGraph n).adjMatrix ℝ) := by
    ext x y
    rcases x with ⟨⟨⟩, i⟩ | u <;> rcases y with ⟨⟨⟩, j⟩ | v
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.neg_apply, A, B, e, Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply,
        Sum.map_inl, sigmaUnitEquiv_apply, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply,
        Sum.elim_inl, Matrix.of_apply, SimpleGraph.distanceMatrix_apply,
        Matrix.shiftedBlockEquitableMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      by_cases hij : i = j
      · subst hij; simp [t1]; ring
      · have hne : (⟨(), i⟩ : Σ _ : Unit, Fin m) ≠ ⟨(), j⟩ := fun h ↦
          hij (eq_of_heq (Sigma.mk.inj h).2)
        simp [hij, hne]; norm_num
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.neg_apply, A, B, e, Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply,
        Equiv.refl_symm, Equiv.refl_apply, Sum.map_inl, Sum.map_inr, sigmaUnitEquiv_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply, Matrix.of_apply,
        SimpleGraph.distanceMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      simp; norm_num
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.neg_apply, A, B, e, Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply,
        Equiv.refl_symm, Equiv.refl_apply, Sum.map_inl, Sum.map_inr, sigmaUnitEquiv_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.diagonal_apply, Matrix.of_apply,
        SimpleGraph.distanceMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      simp; norm_num
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.neg_apply, A, B, e, Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply,
        Equiv.refl_symm, Equiv.refl_apply, Sum.map_inr, Matrix.fromBlocks_apply₂₂,
        Matrix.diagonal_apply, Sum.elim_inr, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, SimpleGraph.distanceMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      by_cases huv : u = v
      · subst huv
        simp [SimpleGraph.adjMatrix_apply, t2]; ring
      · by_cases hadj : (SimpleGraph.cycleGraph n).Adj u v
        · have hadj' : (generalizedWheelGraph m n).Adj (.inr u) (.inr v) := hadj
          simp [huv, hadj, hadj', SimpleGraph.adjMatrix_apply]; norm_num
        · have hadj' : ¬ (generalizedWheelGraph m n).Adj (.inr u) (.inr v) := hadj
          simp [huv, hadj, hadj', SimpleGraph.adjMatrix_apply]; norm_num
  have hminus :
      (A - B).reindex e e =
        Matrix.fromBlocks
          (Matrix.shiftedBlockEquitableMatrix (fun _ : Unit ↦ m)
            (fun _ ↦ t1 + 1) (fun _ ↦ 1) 0)
          (Matrix.of fun _ _ ↦ 1)
          (Matrix.of fun _ _ ↦ 1)
          ((t2 + 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
            (1 : ℝ) • (Matrix.of fun _ _ ↦ 1) +
            (1 : ℝ) • (SimpleGraph.cycleGraph n).adjMatrix ℝ) := by
    ext x y
    rcases x with ⟨⟨⟩, i⟩ | u <;> rcases y with ⟨⟨⟩, j⟩ | v
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.neg_apply, A, B, e, Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply,
        Sum.map_inl, sigmaUnitEquiv_apply, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply,
        Sum.elim_inl, Matrix.of_apply, SimpleGraph.distanceMatrix_apply,
        Matrix.shiftedBlockEquitableMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      by_cases hij : i = j
      · subst hij; simp [t1]
      · have hne : (⟨(), i⟩ : Σ _ : Unit, Fin m) ≠ ⟨(), j⟩ := fun h ↦
          hij (eq_of_heq (Sigma.mk.inj h).2)
        simp [hij, hne]; norm_num
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.neg_apply, A, B, e, Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply,
        Equiv.refl_symm, Equiv.refl_apply, Sum.map_inl, Sum.map_inr, sigmaUnitEquiv_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply, Matrix.of_apply,
        SimpleGraph.distanceMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      simp; norm_num
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.neg_apply, A, B, e, Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply,
        Equiv.refl_symm, Equiv.refl_apply, Sum.map_inl, Sum.map_inr, sigmaUnitEquiv_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.diagonal_apply, Matrix.of_apply,
        SimpleGraph.distanceMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      simp; norm_num
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.neg_apply, A, B, e, Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply,
        Equiv.refl_symm, Equiv.refl_apply, Sum.map_inr, Matrix.fromBlocks_apply₂₂,
        Matrix.diagonal_apply, Sum.elim_inr, Matrix.of_apply, SimpleGraph.distanceMatrix_apply]
      rw [dist_generalizedWheelGraph hm (by omega)]
      by_cases huv : u = v
      · subst huv
        simp [SimpleGraph.adjMatrix_apply, t2]; ring
      · by_cases hadj : (SimpleGraph.cycleGraph n).Adj u v
        · have hadj' : (generalizedWheelGraph m n).Adj (.inr u) (.inr v) := hadj
          simp [huv, hadj, hadj', SimpleGraph.adjMatrix_apply]; norm_num
        · have hadj' : ¬ (generalizedWheelGraph m n).Adj (.inr u) (.inr v) := hadj
          simp [huv, hadj, hadj', SimpleGraph.adjMatrix_apply]; norm_num
  have hcp_plus :
      (A + B).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C (3 * (m : ℝ) + 3 * (n : ℝ))) *
          (Polynomial.X - Polynomial.C (5 * (m : ℝ) + 3 * (n : ℝ))) ^ (m - 1) *
          ∏ k ∈ Finset.Ico 1 n,
            (Polynomial.X - Polynomial.C (3 * (m : ℝ) + 5 * (n : ℝ) - 2 +
              2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))) := by
    rw [← Matrix.charpoly_reindex e (A + B), hplus]
    rw [charpoly_fromBlocks_shiftedBlockEquitable_cycle (fun _ : Unit ↦ m) (fun _ ↦ hm) hn
      (fun _ ↦ t1 - 1) (fun _ ↦ -5) 0 (fun _ ↦ -3) (fun _ ↦ -3) (t2 + 2) (-5) 1]
    let Qp2 : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 3 * (n : ℝ)
        | 0, 1 => -3 * (n : ℝ)
        | 1, 0 => -3 * (m : ℝ)
        | 1, 1 => 3 * (m : ℝ)
    have hQp_re :
        Matrix.reindex finTwoEquivUnitSum finTwoEquivUnitSum Qp2 =
          Matrix.fromBlocks
            (Matrix.shiftedBlockEquitableQuotient (fun _ : Unit ↦ m)
              (fun _ ↦ t1 - 1) (fun _ ↦ -5) 0)
            (Matrix.of fun _ (_ : Unit) ↦ (n : ℝ) * (-3))
            (Matrix.of fun (_ : Unit) _ ↦ (m : ℝ) * (-3))
            (Matrix.of fun (_ _ : Unit) ↦ (t2 + 2 : ℝ) + (n : ℝ) * (-5) + 2 * 1) := by
      ext x y
      rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases y with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finTwoEquivUnitSum_symm_inl,
          Qp2, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.shiftedBlockEquitableQuotient_apply, ↓reduceIte, t1]
        rw [Nat.cast_sub hm, Nat.cast_one]; ring
      · simp [Qp2]; ring
      · simp [Qp2]; ring
      · simp [Qp2, t2]; ring
    rw [← hQp_re, Matrix.charpoly_reindex, charpoly_fin_two_eq, Fintype.prod_unique]
    simp only [Qp2, Matrix.of_apply]
    have h0 :
        Polynomial.X - Polynomial.C (t1 - 1 - -5) =
          Polynomial.X - Polynomial.C (5 * (m : ℝ) + 3 * (n : ℝ)) := by
      congr 2; dsimp [t1]; ring
    rw [h0]
    have hq_eq :
        Polynomial.X ^ 2 - Polynomial.C (3 * (n : ℝ) + 3 * (m : ℝ)) * Polynomial.X +
          Polynomial.C (3 * (n : ℝ) * (3 * (m : ℝ)) - -3 * (n : ℝ) * (-3 * (m : ℝ))) =
          Polynomial.X * (Polynomial.X - Polynomial.C (3 * (m : ℝ) + 3 * (n : ℝ))) := by
      rw [show 3 * (n : ℝ) * (3 * (m : ℝ)) - -3 * (n : ℝ) * (-3 * (m : ℝ)) = 0 by ring, map_zero,
        add_zero, show 3 * (n : ℝ) + 3 * (m : ℝ) = 3 * (m : ℝ) + 3 * (n : ℝ) by ring]
      ring
    rw [hq_eq]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 2; dsimp [t2]; ring
  have hcp_minus :
      (A - B).charpoly =
        (Polynomial.X ^ 2 - Polynomial.C (9 * (m : ℝ) + 9 * (n : ℝ) - 4) * Polynomial.X +
          Polynomial.C ((6 * (m : ℝ) + 3 * (n : ℝ) - 4) * (3 * (m : ℝ) + 6 * (n : ℝ)) -
            (m : ℝ) * (n : ℝ))) *
          (Polynomial.X - Polynomial.C (5 * (m : ℝ) + 3 * (n : ℝ) - 4)) ^ (m - 1) *
          ∏ k ∈ Finset.Ico 1 n,
            (Polynomial.X - Polynomial.C (3 * (m : ℝ) + 5 * (n : ℝ) - 2 +
              2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))) := by
    rw [← Matrix.charpoly_reindex e (A - B), hminus]
    rw [charpoly_fromBlocks_shiftedBlockEquitable_cycle (fun _ : Unit ↦ m) (fun _ ↦ hm) hn
      (fun _ ↦ t1 + 1) (fun _ ↦ 1) 0 (fun _ ↦ 1) (fun _ ↦ 1) (t2 + 2) 1 1]
    let Qm2 : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 6 * (m : ℝ) + 3 * (n : ℝ) - 4
        | 0, 1 => (n : ℝ)
        | 1, 0 => (m : ℝ)
        | 1, 1 => 3 * (m : ℝ) + 6 * (n : ℝ)
    have hQm_re :
        Matrix.reindex finTwoEquivUnitSum finTwoEquivUnitSum Qm2 =
          Matrix.fromBlocks
            (Matrix.shiftedBlockEquitableQuotient (fun _ : Unit ↦ m)
              (fun _ ↦ t1 + 1) (fun _ ↦ 1) 0)
            (Matrix.of fun _ (_ : Unit) ↦ (n : ℝ) * 1)
            (Matrix.of fun (_ : Unit) _ ↦ (m : ℝ) * 1)
            (Matrix.of fun (_ _ : Unit) ↦ (t2 + 2 : ℝ) + (n : ℝ) * 1 + 2 * 1) := by
      ext x y
      rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases y with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finTwoEquivUnitSum_symm_inl,
          Qm2, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.shiftedBlockEquitableQuotient_apply, ↓reduceIte, t1]
        rw [Nat.cast_sub hm, Nat.cast_one]; ring
      · simp [Qm2]
      · simp [Qm2]
      · simp [Qm2, t2]; ring
    rw [← hQm_re, Matrix.charpoly_reindex, charpoly_fin_two_eq, Fintype.prod_unique]
    simp only [Qm2, Matrix.of_apply]
    have h0 :
        Polynomial.X - Polynomial.C (t1 + 1 - 1) =
          Polynomial.X - Polynomial.C (5 * (m : ℝ) + 3 * (n : ℝ) - 4) := by
      congr 2; dsimp [t1]; ring
    rw [h0]
    have hq_eq :
        Polynomial.X ^ 2 - Polynomial.C (6 * (m : ℝ) + 3 * (n : ℝ) - 4 +
            (3 * (m : ℝ) + 6 * (n : ℝ))) * Polynomial.X +
          Polynomial.C ((6 * (m : ℝ) + 3 * (n : ℝ) - 4) * (3 * (m : ℝ) + 6 * (n : ℝ)) -
            (n : ℝ) * (m : ℝ)) =
          Polynomial.X ^ 2 - Polynomial.C (9 * (m : ℝ) + 9 * (n : ℝ) - 4) * Polynomial.X +
            Polynomial.C ((6 * (m : ℝ) + 3 * (n : ℝ) - 4) * (3 * (m : ℝ) + 6 * (n : ℝ)) -
              (m : ℝ) * (n : ℝ)) := by
      congr 2 <;> ring_nf
    rw [hq_eq]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 2; dsimp [t2]; ring
  have hprod_sq :
      (∏ k ∈ Finset.Ico 1 n,
        (Polynomial.X - Polynomial.C (3 * (m : ℝ) + 5 * (n : ℝ) - 2 +
          2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))))) ^ 2 =
        ∏ k ∈ Finset.Ico 1 n,
          (Polynomial.X - Polynomial.C (3 * (m : ℝ) + 5 * (n : ℝ) - 2 +
            2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))) ^ 2 := by
    rw [Finset.prod_pow]
  rw [dumbbellWheel_distLapMatrix_symmBlocks hm hn, charpoly_fromBlocks_symm_eq, hcp_plus,
    hcp_minus, ← hprod_sq]
  ring

/-- Necessary and sufficient integrality condition for `D^L(\mathbf{DB}(W_{m,n}))`
(`1 ≤ m`, `3 ≤ n`). -/
theorem hasIntegralSpectrum_distLapMatrix_dumbbellWheelGraph_iff {m n : ℕ} (hm : 1 ≤ m)
    (hn : 3 ≤ n) :
    ((dumbbellWheelGraph m n).distLapMatrix ℝ).HasIntegralSpectrum ↔
      (n = 3 ∨ n = 4 ∨ n = 6) ∧
        ∃ c : ℤ, (3 * (m : ℝ) - 3 * (n : ℝ) - 4) ^ 2 + 4 * (m : ℝ) * (n : ℝ) = (c : ℝ) ^ 2 := by
  let b : ℝ := 9 * (m : ℝ) + 9 * (n : ℝ) - 4
  let c : ℝ := (6 * (m : ℝ) + 3 * (n : ℝ) - 4) * (3 * (m : ℝ) + 6 * (n : ℝ)) - (m : ℝ) * (n : ℝ)
  let q : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C c
  have hcp := charpoly_distLapMatrix_dumbbellWheelGraph hm hn
  have hcp_ne : ((dumbbellWheelGraph m n).distLapMatrix ℝ).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hd_pos : 0 ≤ b ^ 2 - 4 * c := by
    have hid : b ^ 2 - 4 * c = (3 * (m : ℝ) - 3 * (n : ℝ) - 4) ^ 2 + 4 * (m : ℝ) * (n : ℝ) := by
      dsimp [b, c]; ring
    rw [hid]
    positivity
  have hroots :
      ∀ r : ℝ, r ∈ ((dumbbellWheelGraph m n).distLapMatrix ℝ).charpoly.roots ↔
        r = 0 ∨ r = 3 * (m : ℝ) + 3 * (n : ℝ) ∨ q.IsRoot r ∨
          (1 < m ∧ r = 5 * (m : ℝ) + 3 * (n : ℝ)) ∨
          (1 < m ∧ r = 5 * (m : ℝ) + 3 * (n : ℝ) - 4) ∨
          ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
            r = 3 * (m : ℝ) + 5 * (n : ℝ) - 2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
    intro r
    rw [Polynomial.mem_roots hcp_ne, Polynomial.IsRoot.def, hcp, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      mul_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    have hpow1 :
        ((Polynomial.X - Polynomial.C (5 * (m : ℝ) + 3 * (n : ℝ))) ^ (m - 1)).eval r = 0 ↔
          r = 5 * (m : ℝ) + 3 * (n : ℝ) ∧ 1 < m := by
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        pow_eq_zero_iff', sub_eq_zero, Nat.sub_ne_zero_iff_lt]
    have hpow2 :
        ((Polynomial.X - Polynomial.C (5 * (m : ℝ) + 3 * (n : ℝ) - 4)) ^ (m - 1)).eval r = 0 ↔
          r = 5 * (m : ℝ) + 3 * (n : ℝ) - 4 ∧ 1 < m := by
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        pow_eq_zero_iff', sub_eq_zero, Nat.sub_ne_zero_iff_lt]
    have hprod :
        (∏ k ∈ Finset.Ico 1 n,
          (Polynomial.X - Polynomial.C (3 * (m : ℝ) + 5 * (n : ℝ) - 2 +
            2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))) ^ 2).eval r = 0 ↔
          ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
            r = 3 * (m : ℝ) + 5 * (n : ℝ) - 2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      simp only [Finset.mem_Ico, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sq_eq_zero_iff, sub_eq_zero]
      exact ⟨fun ⟨k, ⟨hk1, hkn⟩, hr⟩ ↦ ⟨k, hk1, hkn, hr⟩,
        fun ⟨k, hk1, hkn, hr⟩ ↦ ⟨k, ⟨hk1, hkn⟩, hr⟩⟩
    have hq_eval : q.eval r =
        (Polynomial.X ^ 2 - Polynomial.C (9 * (m : ℝ) + 9 * (n : ℝ) - 4) * Polynomial.X +
          Polynomial.C ((6 * (m : ℝ) + 3 * (n : ℝ) - 4) * (3 * (m : ℝ) + 6 * (n : ℝ)) -
            (m : ℝ) * (n : ℝ))).eval r := rfl
    rw [← hq_eval, hpow1, hpow2, hprod]
    constructor
    · rintro (((((hr0 | hr3) | hq) | ⟨hr5, hm5⟩) | ⟨hr4, hm4⟩) | hcyc)
      · exact Or.inl hr0
      · exact Or.inr (Or.inl hr3)
      · exact Or.inr (Or.inr (Or.inl hq))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hm5, hr5⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm4, hr4⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcyc))))
    · rintro (hr0 | hr3 | hq | ⟨hm5, hr5⟩ | ⟨hm4, hr4⟩ | hcyc)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hr0))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr3))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hq)))
      · exact Or.inl (Or.inl (Or.inr ⟨hr5, hm5⟩))
      · exact Or.inl (Or.inr ⟨hr4, hm4⟩)
      · exact Or.inr hcyc
  rw [Matrix.hasIntegralSpectrum_iff]
  constructor
  · intro hint
    have hcos : n = 3 ∨ n = 4 ∨ n = 6 := by
      refine (forall_Ico_two_mul_cos_isInt_iff hn).mp fun k hk1 hkn ↦ ?_
      have hmem := (hroots (3 * (m : ℝ) + 5 * (n : ℝ) - 2 +
          2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk1, hkn, rfl⟩)))))
      obtain ⟨z, hz⟩ := hint _ hmem
      exact ⟨z - (3 * (m : ℤ) + 5 * (n : ℤ) - 2), by push_cast; linarith⟩
    refine ⟨hcos, ?_⟩
    let r₁ : ℝ := (b + Real.sqrt (b ^ 2 - 4 * c)) / 2
    let r₂ : ℝ := (b - Real.sqrt (b ^ 2 - 4 * c)) / 2
    obtain ⟨z₁, hz₁⟩ := hint r₁
      ((hroots r₁).mpr (Or.inr (Or.inr (Or.inl ((isRoot_quadratic_iff hd_pos).mpr (Or.inl rfl))))))
    obtain ⟨z₂, hz₂⟩ := hint r₂
      ((hroots r₂).mpr (Or.inr (Or.inr (Or.inl ((isRoot_quadratic_iff hd_pos).mpr (Or.inr rfl))))))
    have hdiff : Real.sqrt (b ^ 2 - 4 * c) = ((z₁ - z₂ : ℤ) : ℝ) := by
      have : r₁ - r₂ = Real.sqrt (b ^ 2 - 4 * c) := by dsimp [r₁, r₂]; ring
      push_cast; linarith
    have hid : b ^ 2 - 4 * c = (3 * (m : ℝ) - 3 * (n : ℝ) - 4) ^ 2 + 4 * (m : ℝ) * (n : ℝ) := by
      dsimp [b, c]; ring
    exact ⟨z₁ - z₂, by rw [← hid, ← Real.sq_sqrt hd_pos, hdiff]⟩
  · rintro ⟨hn', ⟨s, hs⟩⟩ r hr
    rcases (hroots r).mp hr with rfl | rfl | hq | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨k, _, _, rfl⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨3 * (m : ℤ) + 3 * (n : ℤ), by push_cast; rfl⟩
    · have hdisc : b ^ 2 - 4 * c = (s : ℝ) ^ 2 := by
        have hid : b ^ 2 - 4 * c =
            (3 * (m : ℝ) - 3 * (n : ℝ) - 4) ^ 2 + 4 * (m : ℝ) * (n : ℝ) := by
          dsimp [b, c]; ring
        linarith
      rw [isRoot_quadratic_iff hd_pos, hdisc, Real.sqrt_sq_eq_abs] at hq
      have hsq : ((9 * (m : ℤ) + 9 * (n : ℤ) - 4) ^ 2 - s ^ 2 : ℤ) =
          4 * ((6 * (m : ℤ) + 3 * (n : ℤ) - 4) * (3 * (m : ℤ) + 6 * (n : ℤ)) -
            (m : ℤ) * (n : ℤ)) := by
        have hR : ((9 * (m : ℝ) + 9 * (n : ℝ) - 4) ^ 2 - (s : ℝ) ^ 2) =
            4 * ((6 * (m : ℝ) + 3 * (n : ℝ) - 4) * (3 * (m : ℝ) + 6 * (n : ℝ)) -
              (m : ℝ) * (n : ℝ)) := by
          linarith
        exact_mod_cast hR
      have hpar := even_add_abs_and_sub_abs_of_sq_sub_eq_four_mul
        (9 * (m : ℤ) + 9 * (n : ℤ) - 4) s _ hsq
      have habs : |(s : ℝ)| = ((|s| : ℤ) : ℝ) := Int.cast_abs.symm
      rcases hq with hr | hr
      · obtain ⟨k, hk⟩ := hpar.1
        refine ⟨k, ?_⟩
        have hkR : (9 * (m : ℝ) + 9 * (n : ℝ) - 4 + ((|s| : ℤ) : ℝ)) = 2 * (k : ℝ) := by
          exact_mod_cast show 9 * (m : ℤ) + 9 * (n : ℤ) - 4 + |s| = 2 * k by omega
        dsimp [b] at hr
        rw [habs] at hr
        linarith
      · obtain ⟨k, hk⟩ := hpar.2
        refine ⟨k, ?_⟩
        have hkR : (9 * (m : ℝ) + 9 * (n : ℝ) - 4 - ((|s| : ℤ) : ℝ)) = 2 * (k : ℝ) := by
          exact_mod_cast show 9 * (m : ℤ) + 9 * (n : ℤ) - 4 - |s| = 2 * k by omega
        dsimp [b] at hr
        rw [habs] at hr
        linarith
    · exact ⟨5 * (m : ℤ) + 3 * (n : ℤ), by push_cast; rfl⟩
    · exact ⟨5 * (m : ℤ) + 3 * (n : ℤ) - 4, by push_cast; rfl⟩
    · obtain ⟨z, hz⟩ := (forall_two_mul_cos_isInt_iff hn).mpr hn' k
      exact ⟨3 * (m : ℤ) + 5 * (n : ℤ) - 2 + z, by push_cast; linarith⟩

end DumbbellDistLapSpectrum

end Papers.arxiv_2603_07232
