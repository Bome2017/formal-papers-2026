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

public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Spectral Preliminaries and Reversible Markov Chain Symmetrization

This module formalizes the spectral definitions, Lemma 2.1 (Weyl monotonicity of the negative
inertia index under positive semidefinite perturbations), block upper-triangular additivity of
negative eigenvalue counts, and Subsection 2.2 (diagonal similarity symmetrization of reversible
Markov chains) from Bassam Mourad, Issam Kaddoura, and Hassan Issa, *Negative index, matchings,
and nonnegative eigenvalues of tridiagonal stochastic matrices* (`arXiv:2606.21122`).

## Main declarations

- `Papers.arxiv_2606_21122.HasRealSpectrum`,
  `Papers.arxiv_2606_21122.negEigenvalueCount`,
  `Papers.arxiv_2606_21122.nonnegEigenvalueCount`,
  `Papers.arxiv_2606_21122.HasRealSpectrum.sortedEigenvalues`,
  `Papers.arxiv_2606_21122.HasRealSpectrum.sortedEigenvalues_nonneg_of_add_negEigenvalueCount_lt`,
  `Papers.arxiv_2606_21122.negEigenvalueCount_fromBlocks_zero₂₁`,
  `Papers.arxiv_2606_21122.blockTriangular_negEigenvalueCount_eq_sum`,
  `Papers.arxiv_2606_21122.negEigenvalueCount_add_le_of_posSemidef`.
- `Papers.arxiv_2606_21122.IsPosProbVec`,
  `Papers.arxiv_2606_21122.IsStationaryVec`,
  `Papers.arxiv_2606_21122.IsReversibleWith`,
  `Papers.arxiv_2606_21122.reversibleSymmetrize`,
  `Papers.arxiv_2606_21122.isSymm_reversibleSymmetrize`,
  `Papers.arxiv_2606_21122.charpoly_reversibleSymmetrize`,
  `Papers.arxiv_2606_21122.hasRealSpectrum_of_isReversibleWith`,
  `Papers.arxiv_2606_21122.negEigenvalueCount_reversibleSymmetrize`.

## Source correspondence

Corresponds to Section 2 (`Preliminaries`, lines 245--313 and Subsection 2.2, lines 498--517) of
`arXiv:2606.21122` (`MKI5.tex`):
- Lines 250--313, Lemma 2.1: `HasRealSpectrum`,
  `negEigenvalueCount`, `nonnegEigenvalueCount`, `HasRealSpectrum.sortedEigenvalues`,
  `negEigenvalueCount_add_le_of_posSemidef`.
- Subsection 2.2, lines 498--517, Eq. (2.2): `IsPosProbVec`, `IsStationaryVec`,
  `IsReversibleWith`, `reversibleSymmetrize`, `isSymm_reversibleSymmetrize`,
  `charpoly_reversibleSymmetrize`, `hasRealSpectrum_of_isReversibleWith`,
  `negEigenvalueCount_reversibleSymmetrize`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2606_21122

/-! ### 1. Real-Spectrum Matrices and Negative Inertia Counts -/

section RealSpectrum

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A real square matrix `M` has a completely real spectrum when `M.charpoly` splits over `ℝ`. -/
def HasRealSpectrum (M : Matrix n n ℝ) : Prop := M.charpoly.Splits

theorem hasRealSpectrum_def (M : Matrix n n ℝ) : HasRealSpectrum M ↔ M.charpoly.Splits := Iff.rfl

@[grind =]
theorem hasRealSpectrum_iff {M : Matrix n n ℝ} : HasRealSpectrum M ↔ M.charpoly.Splits := Iff.rfl

/-- `HasRealSpectrum` transfers across equality of characteristic polynomials. -/
theorem HasRealSpectrum.of_charpoly_eq {M : Matrix m m ℝ} {N : Matrix n n ℝ}
    (hM : HasRealSpectrum M) (hchar : N.charpoly = M.charpoly) : HasRealSpectrum N := by
  rwa [hasRealSpectrum_iff, hchar]

private lemma charpoly_conj_of_isUnit {P M : Matrix n n ℝ} (hP : IsUnit P) :
    (P * M * P⁻¹).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.one_mul]

/-- Reindexing via `Matrix.reindex` preserves `HasRealSpectrum`. -/
@[grind =]
theorem hasRealSpectrum_reindex_iff (e : n ≃ m) {M : Matrix n n ℝ} :
    HasRealSpectrum (M.reindex e e) ↔ HasRealSpectrum M := by
  rw [hasRealSpectrum_iff, hasRealSpectrum_iff, Matrix.charpoly_reindex]

/-- Reindexing along an equivalence preserves `HasRealSpectrum`. -/
@[simp, grind =]
theorem hasRealSpectrum_submatrix_equiv_self (e : m ≃ n) {M : Matrix n n ℝ} :
    HasRealSpectrum (M.submatrix e e) ↔ HasRealSpectrum M := by
  simpa only [Matrix.reindex_apply, Equiv.symm_symm] using
    hasRealSpectrum_reindex_iff e.symm (M := M)

@[simp]
theorem hasRealSpectrum_conj_units (U : (Matrix n n ℝ)ˣ) {M : Matrix n n ℝ} :
    HasRealSpectrum (U.val * M * U.val⁻¹) ↔ HasRealSpectrum M := by
  rw [hasRealSpectrum_iff, hasRealSpectrum_iff, Matrix.charpoly_units_conj]

/-- Conjugation by an invertible matrix `P` preserves `HasRealSpectrum`. -/
theorem hasRealSpectrum_conj_isUnit {P M : Matrix n n ℝ} (hP : IsUnit P) :
    HasRealSpectrum (P * M * P⁻¹) ↔ HasRealSpectrum M := by
  rw [hasRealSpectrum_iff, hasRealSpectrum_iff, charpoly_conj_of_isUnit hP]

/-- Every real Hermitian matrix has a completely real spectrum. -/
theorem hasRealSpectrum_of_isHermitian {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    HasRealSpectrum S := hS.splits_charpoly

/-- Every real symmetric matrix has a completely real spectrum. -/
theorem hasRealSpectrum_of_isSymm {S : Matrix n n ℝ} (hS : S.IsSymm) :
    HasRealSpectrum S := hasRealSpectrum_of_isHermitian (Matrix.isHermitian_iff_isSymm.mpr hS)

@[simp]
theorem hasRealSpectrum_diagonal (d : n → ℝ) : HasRealSpectrum (Matrix.diagonal d) := by
  rw [hasRealSpectrum_iff, Matrix.charpoly_diagonal]
  exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C (d i)

@[simp]
theorem hasRealSpectrum_fromBlocks_zero₂₁_iff (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (D : Matrix n n ℝ) :
    HasRealSpectrum (Matrix.fromBlocks A B 0 D) ↔ HasRealSpectrum A ∧ HasRealSpectrum D := by
  rw [hasRealSpectrum_iff, Matrix.charpoly_fromBlocks_zero₂₁,
    Polynomial.splits_mul A.charpoly_monic.ne_zero D.charpoly_monic.ne_zero,
    hasRealSpectrum_iff, hasRealSpectrum_iff]

/-- A block upper-triangular real matrix has a completely real spectrum iff each diagonal block
has a completely real spectrum. -/
theorem blockTriangular_hasRealSpectrum_iff {α : Type*} [LinearOrder α] {M : Matrix n n ℝ}
    {b : n → α} (hM : M.BlockTriangular b) :
    HasRealSpectrum M ↔ ∀ a ∈ Finset.univ.image b, HasRealSpectrum (M.toSquareBlock b a) := by
  rw [hasRealSpectrum_iff, hM.charpoly,
    Polynomial.splits_prod_iff (fun a _ ↦ (M.toSquareBlock b a).charpoly_monic.ne_zero)]
  simp_rw [hasRealSpectrum_iff]

/-- A real-spectrum matrix `M : Matrix n n ℝ` has `Fintype.card n` real characteristic roots. -/
theorem HasRealSpectrum.card_roots_charpoly {M : Matrix n n ℝ} (hM : HasRealSpectrum M) :
    M.charpoly.roots.card = Fintype.card n := by
  rw [← hM.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]

end RealSpectrum

/-- Every real upper-triangular matrix has a completely real spectrum. -/
theorem hasRealSpectrum_of_isUpperTriangular {n : Type*} [Fintype n] [LinearOrder n]
    {M : Matrix n n ℝ} (hM : M.IsUpperTriangular) : HasRealSpectrum M := by
  rw [hasRealSpectrum_iff, Matrix.charpoly_of_isUpperTriangular M hM]
  exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C (M i i)

private lemma card_filter_bind {α β : Type*} (m : Multiset α) (f : α → Multiset β)
    (p : β → Prop) [DecidablePred p] :
    ((m.bind f).filter p).card = (m.map fun a ↦ ((f a).filter p).card).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.filter_add, ih]

section EigenvalueCounts

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The negative index $\nu_-(M)$: number of negative roots of `M.charpoly` with multiplicity. -/
@[expose] noncomputable def negEigenvalueCount (M : Matrix n n ℝ) : ℕ :=
  (M.charpoly.roots.filter (· < 0)).card

theorem negEigenvalueCount_def (M : Matrix n n ℝ) :
    negEigenvalueCount M = (M.charpoly.roots.filter (· < 0)).card := rfl

/-- The number of nonnegative real roots of `M.charpoly` counted with algebraic multiplicity. -/
@[expose] noncomputable def nonnegEigenvalueCount (M : Matrix n n ℝ) : ℕ :=
  (M.charpoly.roots.filter (0 ≤ ·)).card

theorem nonnegEigenvalueCount_def (M : Matrix n n ℝ) :
    nonnegEigenvalueCount M = (M.charpoly.roots.filter (0 ≤ ·)).card := rfl

/-- For a real-spectrum matrix `M : Matrix n n ℝ`, negative and nonnegative eigenvalue counts sum
to `Fintype.card n`. -/
theorem negEigenvalueCount_add_nonnegEigenvalueCount_of_hasRealSpectrum {M : Matrix n n ℝ}
    (hM : HasRealSpectrum M) :
    negEigenvalueCount M + nonnegEigenvalueCount M = Fintype.card n := by
  rw [negEigenvalueCount_def, nonnegEigenvalueCount_def]
  have hnot : M.charpoly.roots.filter (0 ≤ ·) = M.charpoly.roots.filter (fun x ↦ ¬ x < 0) := by
    congr 1; ext x; exact not_lt.symm
  rw [hnot, ← Multiset.card_add, Multiset.filter_add_not, hM.card_roots_charpoly]

/-- `negEigenvalueCount M ≤ k` on a real-spectrum matrix yields
`Fintype.card n - k ≤ nonnegEigenvalueCount M`. -/
theorem sub_le_nonnegEigenvalueCount_of_negEigenvalueCount_le {M : Matrix n n ℝ} {k : ℕ}
    (hM : HasRealSpectrum M) (hk : negEigenvalueCount M ≤ k) :
    Fintype.card n - k ≤ nonnegEigenvalueCount M := by
  have hsum := negEigenvalueCount_add_nonnegEigenvalueCount_of_hasRealSpectrum hM; omega

/-- Matrices with equal characteristic polynomials have equal `negEigenvalueCount`. -/
theorem negEigenvalueCount_eq_of_charpoly_eq {M : Matrix m m ℝ} {N : Matrix n n ℝ}
    (hchar : M.charpoly = N.charpoly) : negEigenvalueCount M = negEigenvalueCount N := by
  rw [negEigenvalueCount_def, negEigenvalueCount_def, hchar]

/-- Matrices with equal characteristic polynomials have equal `nonnegEigenvalueCount`. -/
theorem nonnegEigenvalueCount_eq_of_charpoly_eq {M : Matrix m m ℝ} {N : Matrix n n ℝ}
    (hchar : M.charpoly = N.charpoly) : nonnegEigenvalueCount M = nonnegEigenvalueCount N := by
  rw [nonnegEigenvalueCount_def, nonnegEigenvalueCount_def, hchar]

/-- Reindexing via `Matrix.reindex` preserves `negEigenvalueCount`. -/
theorem negEigenvalueCount_reindex (e : n ≃ m) (M : Matrix n n ℝ) :
    negEigenvalueCount (M.reindex e e) = negEigenvalueCount M :=
  negEigenvalueCount_eq_of_charpoly_eq (Matrix.charpoly_reindex e M)

@[simp]
theorem negEigenvalueCount_submatrix_equiv_self (e : m ≃ n) (M : Matrix n n ℝ) :
    negEigenvalueCount (M.submatrix e e) = negEigenvalueCount M := by
  simpa only [Matrix.reindex_apply, Equiv.symm_symm] using negEigenvalueCount_reindex e.symm M

/-- Reindexing via `Matrix.reindex` preserves `nonnegEigenvalueCount`. -/
theorem nonnegEigenvalueCount_reindex (e : n ≃ m) (M : Matrix n n ℝ) :
    nonnegEigenvalueCount (M.reindex e e) = nonnegEigenvalueCount M :=
  nonnegEigenvalueCount_eq_of_charpoly_eq (Matrix.charpoly_reindex e M)

@[simp]
theorem nonnegEigenvalueCount_submatrix_equiv_self (e : m ≃ n) (M : Matrix n n ℝ) :
    nonnegEigenvalueCount (M.submatrix e e) = nonnegEigenvalueCount M := by
  simpa only [Matrix.reindex_apply, Equiv.symm_symm] using nonnegEigenvalueCount_reindex e.symm M

@[simp]
theorem negEigenvalueCount_conj_units (U : (Matrix n n ℝ)ˣ) (M : Matrix n n ℝ) :
    negEigenvalueCount (U.val * M * U.val⁻¹) = negEigenvalueCount M :=
  negEigenvalueCount_eq_of_charpoly_eq (Matrix.charpoly_units_conj U M)

/-- Conjugation by an invertible matrix preserves `negEigenvalueCount`. -/
theorem negEigenvalueCount_conj_of_isUnit {P : Matrix n n ℝ} (M : Matrix n n ℝ) (hP : IsUnit P) :
    negEigenvalueCount (P * M * P⁻¹) = negEigenvalueCount M :=
  negEigenvalueCount_eq_of_charpoly_eq (charpoly_conj_of_isUnit hP)

@[simp]
theorem negEigenvalueCount_fromBlocks_zero₂₁ (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (D : Matrix n n ℝ) :
    negEigenvalueCount (Matrix.fromBlocks A B 0 D) =
      negEigenvalueCount A + negEigenvalueCount D := by
  rw [negEigenvalueCount_def, negEigenvalueCount_def, negEigenvalueCount_def,
    Matrix.charpoly_fromBlocks_zero₂₁,
    Polynomial.roots_mul (mul_ne_zero A.charpoly_monic.ne_zero D.charpoly_monic.ne_zero),
    Multiset.filter_add, Multiset.card_add]

/-- For a block upper-triangular matrix `M`, `negEigenvalueCount M` sums the negative indices of
its diagonal blocks `M.toSquareBlock b a`. -/
theorem blockTriangular_negEigenvalueCount_eq_sum {α : Type*} [LinearOrder α] {M : Matrix n n ℝ}
    {b : n → α} (hM : M.BlockTriangular b) :
    negEigenvalueCount M =
      ∑ a ∈ Finset.univ.image b, negEigenvalueCount (M.toSquareBlock b a) := by
  rw [negEigenvalueCount_def, hM.charpoly, Polynomial.roots_prod]
  · rw [card_filter_bind]; rfl
  · exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ (M.toSquareBlock b a).charpoly_monic.ne_zero

/-- For Hermitian `S : Matrix n n ℝ`, `negEigenvalueCount S` counts indices `i` with
`hS.eigenvalues₀ i < 0`. -/
theorem negEigenvalueCount_eq_card_eigenvalues₀ {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    negEigenvalueCount S =
      (Finset.univ.filter fun i : Fin (Fintype.card n) ↦ hS.eigenvalues₀ i < 0).card := by
  rw [negEigenvalueCount_def, hS.roots_charpoly_eq_eigenvalues₀]
  have hcomp : (RCLike.ofReal (K := ℝ)) ∘ hS.eigenvalues₀ = hS.eigenvalues₀ := rfl
  rw [hcomp, Multiset.filter_map, Multiset.card_map]; rfl

/-- For Hermitian `S : Matrix n n ℝ`, `negEigenvalueCount S` counts `i : n` with
`hS.eigenvalues i < 0`. -/
theorem negEigenvalueCount_eq_card_eigenvalues {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    negEigenvalueCount S = (Finset.univ.filter fun i : n ↦ hS.eigenvalues i < 0).card := by
  rw [negEigenvalueCount_def, hS.roots_charpoly_eq_eigenvalues]
  have hcomp : (RCLike.ofReal (K := ℝ)) ∘ hS.eigenvalues = hS.eigenvalues := rfl
  rw [hcomp, Multiset.filter_map, Multiset.card_map]; rfl

/-- For Hermitian `S : Matrix n n ℝ`, `nonnegEigenvalueCount S` counts indices `i` with
`0 ≤ hS.eigenvalues₀ i`. -/
theorem nonnegEigenvalueCount_eq_card_eigenvalues₀ {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    nonnegEigenvalueCount S =
      (Finset.univ.filter fun i : Fin (Fintype.card n) ↦ 0 ≤ hS.eigenvalues₀ i).card := by
  rw [nonnegEigenvalueCount_def, hS.roots_charpoly_eq_eigenvalues₀]
  have hcomp : (RCLike.ofReal (K := ℝ)) ∘ hS.eigenvalues₀ = hS.eigenvalues₀ := rfl
  rw [hcomp, Multiset.filter_map, Multiset.card_map]; rfl

end EigenvalueCounts

/-! ### 2. Nonincreasing Sorted Eigenvalues and Weyl Monotonicity (Lemma 2.1) -/

section SortedEigenvalues

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real eigenvalues of `M : Matrix n n ℝ` arranged in nonincreasing order. -/
@[expose] noncomputable def HasRealSpectrum.sortedEigenvalues {M : Matrix n n ℝ}
    (hM : HasRealSpectrum M) : Fin (Fintype.card n) → ℝ :=
  fun k ↦ (M.charpoly.roots.sort (· ≥ ·)).get (k.cast (by simp [hM.card_roots_charpoly]))

theorem HasRealSpectrum.sortedEigenvalues_def {M : Matrix n n ℝ} (hM : HasRealSpectrum M)
    (k : Fin (Fintype.card n)) :
    hM.sortedEigenvalues k =
      (M.charpoly.roots.sort (· ≥ ·)).get (k.cast (by simp [hM.card_roots_charpoly])) := rfl

/-- `List.ofFn` of `hM.sortedEigenvalues` recovers `M.charpoly.roots.sort (· ≥ ·)`. -/
theorem HasRealSpectrum.ofFn_sortedEigenvalues {M : Matrix n n ℝ} (hM : HasRealSpectrum M) :
    List.ofFn hM.sortedEigenvalues = M.charpoly.roots.sort (· ≥ ·) := by
  refine List.ext_get (by simp [hM.card_roots_charpoly]) fun i hi₁ hi₂ ↦ ?_
  simp [HasRealSpectrum.sortedEigenvalues]

/-- The sorted eigenvalues `hM.sortedEigenvalues` are antitone (nonincreasing). -/
theorem HasRealSpectrum.sortedEigenvalues_antitone {M : Matrix n n ℝ} (hM : HasRealSpectrum M) :
    Antitone hM.sortedEigenvalues := by
  intro i j hij
  have hpair : (List.ofFn hM.sortedEigenvalues).Pairwise (· ≥ ·) := by
    rw [hM.ofFn_sortedEigenvalues]; exact Multiset.pairwise_sort _ _
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · simpa using List.pairwise_iff_get.mp hpair
      (i.cast List.length_ofFn.symm) (j.cast List.length_ofFn.symm) (by simpa using hlt)

/-- For a real Hermitian matrix `S`, `sortedEigenvalues` agrees with `hS.eigenvalues₀`. -/
theorem sortedEigenvalues_eq_eigenvalues₀ {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    (hasRealSpectrum_of_isHermitian hS).sortedEigenvalues = hS.eigenvalues₀ := by
  apply List.ofFn_inj.mp
  rw [(hasRealSpectrum_of_isHermitian hS).ofFn_sortedEigenvalues]
  have hsort := hS.sort_roots_charpoly_eq_eigenvalues₀
  have hre : S.charpoly.roots.map (RCLike.re (K := ℝ)) = S.charpoly.roots := by simp
  rwa [hre] at hsort

/-- Equal characteristic polynomials yield identical `sortedEigenvalues`. -/
theorem HasRealSpectrum.sortedEigenvalues_eq_of_charpoly_eq {M N : Matrix n n ℝ}
    (hM : HasRealSpectrum M) (hN : HasRealSpectrum N) (hchar : M.charpoly = N.charpoly) :
    hM.sortedEigenvalues = hN.sortedEigenvalues := by
  apply List.ofFn_inj.mp
  rw [hM.ofFn_sortedEigenvalues, hN.ofFn_sortedEigenvalues, hchar]

private lemma map_univ_sortedEigenvalues {M : Matrix n n ℝ} (hM : HasRealSpectrum M) :
    Multiset.map hM.sortedEigenvalues Finset.univ.val = M.charpoly.roots := by
  rw [Fin.univ_val_map, hM.ofFn_sortedEigenvalues, Multiset.sort_eq]

/-- Every entry of `hM.sortedEigenvalues` is a root of `M.charpoly`. -/
theorem HasRealSpectrum.sortedEigenvalues_mem_roots_charpoly {M : Matrix n n ℝ}
    (hM : HasRealSpectrum M) (k : Fin (Fintype.card n)) :
    hM.sortedEigenvalues k ∈ M.charpoly.roots := by
  rw [← map_univ_sortedEigenvalues hM]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)

/-- `negEigenvalueCount M` equals the number of indices `k` with `hM.sortedEigenvalues k < 0`. -/
theorem HasRealSpectrum.negEigenvalueCount_eq_card_sortedEigenvalues {M : Matrix n n ℝ}
    (hM : HasRealSpectrum M) :
    negEigenvalueCount M =
      (Finset.univ.filter fun k : Fin (Fintype.card n) ↦ hM.sortedEigenvalues k < 0).card := by
  rw [negEigenvalueCount_def, ← map_univ_sortedEigenvalues hM, Multiset.filter_map,
    Multiset.card_map]; rfl

/-- If `(k : ℕ) + negEigenvalueCount M < Fintype.card n`, then `0 ≤ hM.sortedEigenvalues k`. -/
theorem HasRealSpectrum.sortedEigenvalues_nonneg_of_add_negEigenvalueCount_lt {M : Matrix n n ℝ}
    (hM : HasRealSpectrum M) {k : Fin (Fintype.card n)}
    (hk : (k : ℕ) + negEigenvalueCount M < Fintype.card n) :
    0 ≤ hM.sortedEigenvalues k := by
  by_contra! hneg
  have hsub : Finset.Ici k ⊆
      Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ hM.sortedEigenvalues j < 0) :=
    fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      (hM.sortedEigenvalues_antitone (Finset.mem_Ici.mp hj)).trans_lt hneg⟩
  have hcard : (Finset.Ici k).card ≤ negEigenvalueCount M :=
    hM.negEigenvalueCount_eq_card_sortedEigenvalues ▸ Finset.card_le_card hsub
  rw [Fin.card_Ici] at hcard; omega

/-- Monotonicity of the negative index under positive semidefinite perturbations for real
Hermitian matrices: `negEigenvalueCount (A + D) ≤ negEigenvalueCount A`. -/
theorem negEigenvalueCount_add_le_of_isHermitian_posSemidef {A D : Matrix n n ℝ}
    (hA : A.IsHermitian) (hD : D.PosSemidef) :
    negEigenvalueCount (A + D) ≤ negEigenvalueCount A := by
  have hAD : (A + D).IsHermitian := hA.add hD.isHermitian
  rw [negEigenvalueCount_eq_card_eigenvalues₀ hAD, negEigenvalueCount_eq_card_eigenvalues₀ hA]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ i,
    (hA.eigenvalues₀_le_of_posSemidef_sub hAD (by simpa using hD) i).trans_lt hi.2⟩

/-- Monotonicity of the negative index under positive semidefinite perturbations for real
symmetric matrices: `negEigenvalueCount (A + D) ≤ negEigenvalueCount A`. -/
theorem negEigenvalueCount_add_le_of_posSemidef {A D : Matrix n n ℝ}
    (hA : A.IsSymm) (hD : D.PosSemidef) :
    negEigenvalueCount (A + D) ≤ negEigenvalueCount A :=
  negEigenvalueCount_add_le_of_isHermitian_posSemidef (Matrix.isHermitian_iff_isSymm.mpr hA) hD

end SortedEigenvalues

/-! ### 3. Reversible Markov Chains and Diagonal Symmetrization (Subsection 2.2) -/

section ProbAndStationary

variable {n : Type*} [Fintype n]

/-- A vector `π : n → ℝ` is a positive probability vector if `∀ i, 0 < π i` and `∑ i, π i = 1`. -/
def IsPosProbVec (π : n → ℝ) : Prop := (∀ i, 0 < π i) ∧ ∑ i, π i = 1

theorem isPosProbVec_def (π : n → ℝ) :
    IsPosProbVec π ↔ (∀ i, 0 < π i) ∧ ∑ i, π i = 1 := Iff.rfl

@[simp, grind =]
theorem isPosProbVec_iff {π : n → ℝ} :
    IsPosProbVec π ↔ (∀ i, 0 < π i) ∧ ∑ i, π i = 1 := Iff.rfl

/-- Every component of a positive probability vector is strictly positive. -/
theorem IsPosProbVec.pos {π : n → ℝ} (hπ : IsPosProbVec π) (i : n) : 0 < π i := hπ.1 i

/-- The components of a positive probability vector sum to `1`. -/
theorem IsPosProbVec.sum_eq_one {π : n → ℝ} (hπ : IsPosProbVec π) : ∑ i, π i = 1 := hπ.2

/-- A vector `π : n → ℝ` is stationary for `P : Matrix n n ℝ` when `π ᵥ* P = π`. -/
def IsStationaryVec (P : Matrix n n ℝ) (π : n → ℝ) : Prop := π ᵥ* P = π

theorem isStationaryVec_def (P : Matrix n n ℝ) (π : n → ℝ) :
    IsStationaryVec P π ↔ π ᵥ* P = π := Iff.rfl

@[simp, grind =]
theorem isStationaryVec_iff {P : Matrix n n ℝ} {π : n → ℝ} :
    IsStationaryVec P π ↔ π ᵥ* P = π := Iff.rfl

/-- Equivalent transpose-multiplication formulation `Pᵀ *ᵥ π = π` of stationarity. -/
theorem isStationaryVec_iff_transpose_mulVec {P : Matrix n n ℝ} {π : n → ℝ} :
    IsStationaryVec P π ↔ Pᵀ *ᵥ π = π := by
  rw [isStationaryVec_iff, Matrix.mulVec_transpose]

end ProbAndStationary

/-- Detailed-balance reversibility of `P` with respect to `π`: `π i * P i j = π j * P j i`. -/
def IsReversibleWith {n : Type*} (P : Matrix n n ℝ) (π : n → ℝ) : Prop :=
  ∀ i j, π i * P i j = π j * P j i

theorem isReversibleWith_def {n : Type*} (P : Matrix n n ℝ) (π : n → ℝ) :
    IsReversibleWith P π ↔ ∀ i j, π i * P i j = π j * P j i := Iff.rfl

@[simp, grind =]
theorem isReversibleWith_iff {n : Type*} {P : Matrix n n ℝ} {π : n → ℝ} :
    IsReversibleWith P π ↔ ∀ i j, π i * P i j = π j * P j i := Iff.rfl

section ReversibleSymmetrization

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If row-stochastic `P` satisfies detailed balance with respect to `π`, then `π` is stationary. -/
theorem IsReversibleWith.isStationaryVec_of_mem_rowStochastic {P : Matrix n n ℝ} {π : n → ℝ}
    (hrev : IsReversibleWith P π) (hP : P ∈ Matrix.rowStochastic ℝ n) :
    IsStationaryVec P π := by
  rw [isStationaryVec_iff]; ext j; simp only [Matrix.vecMul, dotProduct]
  calc
    ∑ i, π i * P i j = ∑ i, π j * P j i := Finset.sum_congr rfl fun i _ ↦ hrev i j
    _ = π j * ∑ i, P j i := (Finset.mul_sum Finset.univ (fun i ↦ P j i) (π j)).symm
    _ = π j * 1 := by rw [Matrix.sum_row_of_mem_rowStochastic hP j]
    _ = π j := mul_one (π j)

/-- Diagonal similarity symmetrization $\Pi^{1/2} P \Pi^{-1/2}$ of `P` with respect to `π`. -/
@[expose] noncomputable def reversibleSymmetrize (P : Matrix n n ℝ) (π : n → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (π i)) * P *
    Matrix.diagonal (fun i ↦ (Real.sqrt (π i))⁻¹)

theorem reversibleSymmetrize_def (P : Matrix n n ℝ) (π : n → ℝ) :
    reversibleSymmetrize P π =
      Matrix.diagonal (fun i ↦ Real.sqrt (π i)) * P *
        Matrix.diagonal (fun i ↦ (Real.sqrt (π i))⁻¹) := rfl

@[simp, grind =]
theorem reversibleSymmetrize_apply (P : Matrix n n ℝ) (π : n → ℝ) (i j : n) :
    reversibleSymmetrize P π i j = Real.sqrt (π i) * P i j * (Real.sqrt (π j))⁻¹ := by
  rw [reversibleSymmetrize_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

@[simp]
theorem reversibleSymmetrize_diag (P : Matrix n n ℝ) {π : n → ℝ} (hπ : ∀ i, 0 < π i) :
    (reversibleSymmetrize P π).diag = P.diag := by
  ext i
  have hne : Real.sqrt (π i) ≠ 0 := (Real.sqrt_pos.mpr (hπ i)).ne'
  simp only [Matrix.diag_apply, reversibleSymmetrize_apply]
  rw [mul_comm (Real.sqrt (π i)) (P i i), mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- When `∀ i, 0 < π i`, `(reversibleSymmetrize P π) i j = 0` holds iff `P i j = 0`. -/
theorem reversibleSymmetrize_apply_eq_zero_iff (P : Matrix n n ℝ) {π : n → ℝ} (i j : n)
    (hπ : ∀ k, 0 < π k) :
    reversibleSymmetrize P π i j = 0 ↔ P i j = 0 := by
  have hi : Real.sqrt (π i) ≠ 0 := (Real.sqrt_pos.mpr (hπ i)).ne'
  have hj : (Real.sqrt (π j))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hπ j)).ne'
  simp [reversibleSymmetrize_apply, hi, hj]

/-- Detailed balance `IsReversibleWith P π` implies `(reversibleSymmetrize P π).IsSymm`. -/
theorem isSymm_reversibleSymmetrize {P : Matrix n n ℝ} {π : n → ℝ}
    (hrev : IsReversibleWith P π) : (reversibleSymmetrize P π).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [reversibleSymmetrize_apply]
  by_cases hi : 0 < π i
  · by_cases hj : 0 < π j
    · have hai : Real.sqrt (π i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
      have haj : Real.sqrt (π j) ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
      have hbal : Real.sqrt (π i) * Real.sqrt (π i) * P i j =
          Real.sqrt (π j) * Real.sqrt (π j) * P j i := by
        rw [Real.mul_self_sqrt hi.le, Real.mul_self_sqrt hj.le]; exact hrev i j
      calc
        Real.sqrt (π j) * P j i * (Real.sqrt (π i))⁻¹
            = (Real.sqrt (π j) * Real.sqrt (π j) * P j i) *
                ((Real.sqrt (π j))⁻¹ * (Real.sqrt (π i))⁻¹) := by field_simp [hai, haj]
        _ = (Real.sqrt (π i) * Real.sqrt (π i) * P i j) *
              ((Real.sqrt (π j))⁻¹ * (Real.sqrt (π i))⁻¹) := by rw [hbal]
        _ = Real.sqrt (π i) * P i j * (Real.sqrt (π j))⁻¹ := by field_simp [hai, haj]
    · simp [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hj)]
  · simp [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hi)]

/-- When `∀ i, 0 < π i`, `reversibleSymmetrize P π` has the same `charpoly` as `P`. -/
theorem charpoly_reversibleSymmetrize (P : Matrix n n ℝ) {π : n → ℝ} (hπ : ∀ i, 0 < π i) :
    (reversibleSymmetrize P π).charpoly = P.charpoly := by
  rw [reversibleSymmetrize_def, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.diagonal_mul_diagonal]
  have hmul : (fun i ↦ (Real.sqrt (π i))⁻¹ * Real.sqrt (π i)) = fun _ ↦ (1 : ℝ) := by
    ext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hπ i)).ne'
  rw [hmul, Matrix.diagonal_one, Matrix.one_mul]

/-- Every matrix `P` reversible with respect to a strictly positive vector `π` has a completely
real spectrum. -/
theorem hasRealSpectrum_of_isReversibleWith {P : Matrix n n ℝ} {π : n → ℝ}
    (hrev : IsReversibleWith P π) (hπ : ∀ i, 0 < π i) : HasRealSpectrum P :=
  (hasRealSpectrum_of_isSymm (isSymm_reversibleSymmetrize hrev)).of_charpoly_eq
    (charpoly_reversibleSymmetrize P hπ).symm

@[simp]
theorem negEigenvalueCount_reversibleSymmetrize (P : Matrix n n ℝ) {π : n → ℝ}
    (hπ : ∀ i, 0 < π i) :
    negEigenvalueCount (reversibleSymmetrize P π) = negEigenvalueCount P :=
  negEigenvalueCount_eq_of_charpoly_eq (charpoly_reversibleSymmetrize P hπ)

end ReversibleSymmetrization

end Papers.arxiv_2606_21122
