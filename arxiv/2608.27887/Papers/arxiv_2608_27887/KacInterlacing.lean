module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jang Soo Kim, Victor Reiner, and
Laura Schoenzeit, "Note on adjacency spectra for twice punctured hypercubes",
arXiv:2608.27887 (v1), https://arxiv.org/abs/2608.27887v1. Original paper copyright (c) 2026
Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.TridiagonalSpectrum
public import Papers.arxiv_2608_27887.KacMatrixRealizations
public import Papers.arxiv_2608_27887.SignAlternation

/-!
# Kac Polynomial Root Simplicity, Symmetry, Interlacing, and Operator Bridges

This module proves parts (i)–(v) and the radial operator bridges of Theorem 4 (`\label{thm:main}`,
lines 550–583 and 628–656) of Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, *Note on
adjacency spectra for twice punctured hypercubes* (`arXiv:2608.27887v1`):

1. **Splitting, simplicity, symmetry, and zero-root parity of $K(X), L(X), M(X)$**: all three
   Kac polynomials split completely over `ℝ` with simple (`Nodup`, separable) roots symmetric under
   negation; $0$ is a root of $K(X)$ iff $n$ is even, of $L(X)$ iff $n$ is odd, and of $M(X)$
   (for $1 \le n$) iff $n$ is even.
2. **Strict root interlacing**: $(L, K)$ strictly interlace for all $n$; $(M, L)$ strictly
   interlace for $1 \le n$; and by combining IVT sign alternation with `SignAlternation`, the
   strictly positive (resp. strictly negative) roots of $M(X)$ strictly interlace those of $K(X)$,
   with no shared nonzero roots.
3. **Operator-to-matrix bridges**: the characteristic polynomials of `radialAdjEnd n`,
   `puncturedRadialAdjEnd n`, and `twicePuncturedRadialAdjEnd n` equal `kacCharpoly n`,
   `puncturedKacCharpoly n`, and `twicePuncturedKacCharpoly n`, identifying the roots of $K(X)$
   with the adjacency eigenvalues of $Q_n$.

## Main declarations (all in `namespace Papers.arxiv_2608_27887`)
- **Simplicity, symmetry, and zero-root parity**: `splits_kacCharpoly`, `nodup_roots_kacCharpoly`,
  `separable_kacCharpoly`, `neg_mem_roots_kacCharpoly_iff`, `zero_mem_roots_kacCharpoly_iff`,
  `splits_puncturedKacCharpoly`, `nodup_roots_puncturedKacCharpoly`,
  `separable_puncturedKacCharpoly`, `neg_mem_roots_puncturedKacCharpoly_iff`,
  `zero_mem_roots_puncturedKacCharpoly_iff`, `splits_twicePuncturedKacCharpoly`,
  `nodup_roots_twicePuncturedKacCharpoly`, `separable_twicePuncturedKacCharpoly`,
  `neg_mem_roots_twicePuncturedKacCharpoly_iff`, `zero_mem_roots_twicePuncturedKacCharpoly_iff`.
- **Root characterization and strict interlacing**: `kacRoot_strictAnti`, `kacRoot_injective`,
  `mem_roots_kacCharpoly_iff`, `toFinset_roots_kacCharpoly`,
  `hasStrictlyInterlacingRoots_puncturedKacCharpoly_kacCharpoly`,
  `strictlyInterlaces_roots_puncturedKacCharpoly_kacCharpoly`,
  `disjoint_roots_puncturedKacCharpoly_kacCharpoly`,
  `hasStrictlyInterlacingRoots_twicePuncturedKacCharpoly_puncturedKacCharpoly`,
  `strictlyInterlaces_roots_twicePuncturedKacCharpoly_puncturedKacCharpoly`,
  `disjoint_roots_twicePuncturedKacCharpoly_puncturedKacCharpoly`,
  `strictlyInterlaces_pos_roots_twicePuncturedKacCharpoly_kacCharpoly`,
  `strictlyInterlaces_neg_roots_twicePuncturedKacCharpoly_kacCharpoly`,
  `notMem_roots_kacCharpoly_of_mem_roots_twicePunctured_of_ne_zero`.
- **Operator bridges**: `charpoly_radialAdjEnd`, `charpoly_puncturedRadialAdjEnd`,
  `charpoly_twicePuncturedRadialAdjEnd`, `mem_roots_kacCharpoly_iff_mem_spectrumMultiset`,
  `toFinset_roots_kacCharpoly_eq_spectrumMultiset`.

## Source correspondence
Corresponds to `hypercube_spectra.tex` (`arXiv:2608.27887v1`),
Section 3 (`\label{sec:common-eigensapces}`, `\label{thm:main}` parts (i)–(v), lines 555–583 and
628–656).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2608_27887

open Finset Function Matrix Polynomial SimpleGraph

/-! ### 1. Splitting, Simplicity, Symmetry, and Parity of $K(X), L(X), M(X)$ -/

section RootSimplicitySymmetryAndParity

private lemma kac_offDiag_mul_pos {n i : ℕ} (hi : i < n) :
    0 < (((i + 1 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ)) :=
  mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))

private lemma shifted_kac_offDiag_mul_pos {n i : ℕ} (hi : i + 1 < n) :
    0 < (((i + 2 : ℕ) : ℝ) * ((n - (i + 1) : ℕ) : ℝ)) :=
  mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))

private lemma image_neg_eq_self_of_neg_mem_iff {s : Finset ℝ} (h : ∀ r, -r ∈ s ↔ r ∈ s) :
    s.image Neg.neg = s := by
  ext r; simp only [Finset.mem_image]
  exact ⟨fun ⟨x, hx, hxr⟩ ↦ hxr ▸ (h x).mpr hx, fun hr ↦ ⟨-r, (h r).mpr hr, neg_neg r⟩⟩

private lemma image_neg_filter_pos_eq_filter_neg {s : Finset ℝ} (h : ∀ r, -r ∈ s ↔ r ∈ s) :
    (s.filter (0 < ·)).image Neg.neg = s.filter (· < 0) := by
  ext r; simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨x, ⟨hxs, hxpos⟩, hxr⟩ ↦ ⟨hxr ▸ (h x).mpr hxs, by linarith⟩,
    fun ⟨hrs, hrneg⟩ ↦ ⟨-r, ⟨(h r).mpr hrs, neg_pos.mpr hrneg⟩, neg_neg r⟩⟩

private lemma card_eq_two_mul_filter_pos_add_zero {s : Finset ℝ} (h : ∀ r, -r ∈ s ↔ r ∈ s) :
    s.card = 2 * (s.filter (0 < ·)).card + if (0 : ℝ) ∈ s then 1 else 0 := by
  have hdisj₁ : Disjoint (s.filter (0 < ·)) (s.filter (· < 0)) :=
    Finset.disjoint_filter.mpr fun _ _ hp hn ↦ (lt_asymm hp hn).elim
  have hdisj₂ : Disjoint (s.filter (0 < ·) ∪ s.filter (· < 0)) (s.filter (· = 0)) := by
    rw [Finset.disjoint_left]; intro x hx h0
    rcases Finset.mem_union.mp hx with hp | hn
    · exact (Finset.mem_filter.mp hp).2.ne' (Finset.mem_filter.mp h0).2
    · exact (Finset.mem_filter.mp hn).2.ne (Finset.mem_filter.mp h0).2
  have hunion : s = (s.filter (0 < ·) ∪ s.filter (· < 0)) ∪ s.filter (· = 0) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases lt_trichotomy 0 x with hp | rfl | hn
      · exact Or.inl (Or.inl ⟨hx, hp⟩)
      · exact Or.inr ⟨hx, rfl⟩
      · exact Or.inl (Or.inr ⟨hx, hn⟩)
    · rcases hx with (⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩ <;> exact hx
  have hneg_card : (s.filter (· < 0)).card = (s.filter (0 < ·)).card := by
    rw [← image_neg_filter_pos_eq_filter_neg h, Finset.card_image_of_injective _ neg_injective]
  have hzero_card : (s.filter (· = 0)).card = if (0 : ℝ) ∈ s then 1 else 0 := by
    split_ifs with h0
    · rw [show s.filter (· = 0) = {0} by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hx ▸ h0, hx⟩⟩, Finset.card_singleton]
    · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ hxs hx0 ↦ h0 (hx0 ▸ hxs))
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁,
    hneg_card, hzero_card, two_mul]

/-- `kacCharpoly n` splits completely into linear factors over `ℝ`. -/
theorem splits_kacCharpoly (n : ℕ) : (kacCharpoly n).Splits := by
  rw [kacCharpoly_def, kacMatrixTranspose_def]
  exact splits_charpoly_tridiagonalMatrix fun _ hi ↦ kac_offDiag_mul_pos (Nat.lt_of_succ_lt_succ hi)

/-- `kacCharpoly n` has simple real roots (`roots.Nodup`). -/
theorem nodup_roots_kacCharpoly (n : ℕ) : (kacCharpoly n).roots.Nodup := by
  rw [kacCharpoly_def, kacMatrixTranspose_def]
  exact nodup_roots_charpoly_tridiagonalMatrix fun _ hi ↦
    kac_offDiag_mul_pos (Nat.lt_of_succ_lt_succ hi)

/-- `kacCharpoly n` is separable in `ℝ[X]`. -/
theorem separable_kacCharpoly (n : ℕ) : (kacCharpoly n).Separable := by
  rw [kacCharpoly_def, kacMatrixTranspose_def]
  exact separable_charpoly_tridiagonalMatrix fun _ hi ↦
    kac_offDiag_mul_pos (Nat.lt_of_succ_lt_succ hi)

/-- The real roots of `kacCharpoly n` are symmetric about `0` under negation. -/
@[grind =] theorem neg_mem_roots_kacCharpoly_iff (n : ℕ) (r : ℝ) :
    -r ∈ (kacCharpoly n).roots ↔ r ∈ (kacCharpoly n).roots := by
  rw [kacCharpoly_def, kacMatrixTranspose_def]
  exact neg_mem_roots_charpoly_tridiagonalMatrix_zero_diag_iff _ _ (n + 1) r

/-- Negating the root finset of `kacCharpoly n` leaves it invariant. -/
@[simp] theorem image_neg_toFinset_roots_kacCharpoly (n : ℕ) :
    (kacCharpoly n).roots.toFinset.image Neg.neg = (kacCharpoly n).roots.toFinset :=
  image_neg_eq_self_of_neg_mem_iff fun r ↦ by
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset, neg_mem_roots_kacCharpoly_iff]

/-- `0` is a root of `kacCharpoly n` if and only if `n` is even. -/
@[grind =] theorem zero_mem_roots_kacCharpoly_iff (n : ℕ) :
    (0 : ℝ) ∈ (kacCharpoly n).roots ↔ Even n := by
  rw [kacCharpoly_def, kacMatrixTranspose_def,
    zero_mem_roots_charpoly_tridiagonalMatrix_zero_diag_iff_odd
      (fun _ hi ↦ kac_offDiag_mul_pos (Nat.lt_of_succ_lt_succ hi))]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩⟩

/-- `puncturedKacCharpoly n` splits completely into linear factors over `ℝ`. -/
theorem splits_puncturedKacCharpoly (n : ℕ) : (puncturedKacCharpoly n).Splits := by
  rw [puncturedKacCharpoly_def, trailingKacSubmatrix_eq_tridiagonalMatrix]
  exact splits_charpoly_tridiagonalMatrix fun _ hi ↦ shifted_kac_offDiag_mul_pos hi

/-- `puncturedKacCharpoly n` has simple real roots (`roots.Nodup`). -/
theorem nodup_roots_puncturedKacCharpoly (n : ℕ) : (puncturedKacCharpoly n).roots.Nodup := by
  rw [puncturedKacCharpoly_def, trailingKacSubmatrix_eq_tridiagonalMatrix]
  exact nodup_roots_charpoly_tridiagonalMatrix fun _ hi ↦ shifted_kac_offDiag_mul_pos hi

/-- `puncturedKacCharpoly n` is separable in `ℝ[X]`. -/
theorem separable_puncturedKacCharpoly (n : ℕ) : (puncturedKacCharpoly n).Separable := by
  rw [puncturedKacCharpoly_def, trailingKacSubmatrix_eq_tridiagonalMatrix]
  exact separable_charpoly_tridiagonalMatrix fun _ hi ↦ shifted_kac_offDiag_mul_pos hi

/-- The real roots of `puncturedKacCharpoly n` are symmetric about `0` under negation. -/
@[grind =] theorem neg_mem_roots_puncturedKacCharpoly_iff (n : ℕ) (r : ℝ) :
    -r ∈ (puncturedKacCharpoly n).roots ↔ r ∈ (puncturedKacCharpoly n).roots := by
  rw [puncturedKacCharpoly_def, trailingKacSubmatrix_eq_tridiagonalMatrix]
  exact neg_mem_roots_charpoly_tridiagonalMatrix_zero_diag_iff _ _ n r

/-- Negating the root finset of `puncturedKacCharpoly n` leaves it invariant. -/
@[simp] theorem image_neg_toFinset_roots_puncturedKacCharpoly (n : ℕ) :
    (puncturedKacCharpoly n).roots.toFinset.image Neg.neg =
      (puncturedKacCharpoly n).roots.toFinset :=
  image_neg_eq_self_of_neg_mem_iff fun r ↦ by
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset, neg_mem_roots_puncturedKacCharpoly_iff]

/-- `0` is a root of `puncturedKacCharpoly n` if and only if `n` is odd. -/
@[grind =] theorem zero_mem_roots_puncturedKacCharpoly_iff (n : ℕ) :
    (0 : ℝ) ∈ (puncturedKacCharpoly n).roots ↔ Odd n := by
  rw [puncturedKacCharpoly_def, trailingKacSubmatrix_eq_tridiagonalMatrix]
  exact zero_mem_roots_charpoly_tridiagonalMatrix_zero_diag_iff_odd
    fun _ hi ↦ shifted_kac_offDiag_mul_pos hi

/-- `twicePuncturedKacCharpoly n` splits completely into linear factors over `ℝ`. -/
theorem splits_twicePuncturedKacCharpoly (n : ℕ) : (twicePuncturedKacCharpoly n).Splits := by
  rw [twicePuncturedKacCharpoly_def, interiorKacSubmatrix_eq_tridiagonalMatrix]
  exact splits_charpoly_tridiagonalMatrix fun _ hi ↦ shifted_kac_offDiag_mul_pos (by omega)

/-- `twicePuncturedKacCharpoly n` has simple real roots (`roots.Nodup`). -/
theorem nodup_roots_twicePuncturedKacCharpoly (n : ℕ) :
    (twicePuncturedKacCharpoly n).roots.Nodup := by
  rw [twicePuncturedKacCharpoly_def, interiorKacSubmatrix_eq_tridiagonalMatrix]
  exact nodup_roots_charpoly_tridiagonalMatrix fun _ hi ↦ shifted_kac_offDiag_mul_pos (by omega)

/-- `twicePuncturedKacCharpoly n` is separable in `ℝ[X]`. -/
theorem separable_twicePuncturedKacCharpoly (n : ℕ) :
    (twicePuncturedKacCharpoly n).Separable := by
  rw [twicePuncturedKacCharpoly_def, interiorKacSubmatrix_eq_tridiagonalMatrix]
  exact separable_charpoly_tridiagonalMatrix fun _ hi ↦ shifted_kac_offDiag_mul_pos (by omega)

/-- The real roots of `twicePuncturedKacCharpoly n` are symmetric about `0` under negation. -/
@[grind =] theorem neg_mem_roots_twicePuncturedKacCharpoly_iff (n : ℕ) (r : ℝ) :
    -r ∈ (twicePuncturedKacCharpoly n).roots ↔ r ∈ (twicePuncturedKacCharpoly n).roots := by
  rw [twicePuncturedKacCharpoly_def, interiorKacSubmatrix_eq_tridiagonalMatrix]
  exact neg_mem_roots_charpoly_tridiagonalMatrix_zero_diag_iff _ _ (n - 1) r

/-- Negating the root finset of `twicePuncturedKacCharpoly n` leaves it invariant. -/
@[simp] theorem image_neg_toFinset_roots_twicePuncturedKacCharpoly (n : ℕ) :
    (twicePuncturedKacCharpoly n).roots.toFinset.image Neg.neg =
      (twicePuncturedKacCharpoly n).roots.toFinset :=
  image_neg_eq_self_of_neg_mem_iff fun r ↦ by
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset, neg_mem_roots_twicePuncturedKacCharpoly_iff]

/-- For `1 ≤ n`, `0` is a root of `twicePuncturedKacCharpoly n` if and only if `n` is even. -/
theorem zero_mem_roots_twicePuncturedKacCharpoly_iff {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) ∈ (twicePuncturedKacCharpoly n).roots ↔ Even n := by
  rw [twicePuncturedKacCharpoly_def, interiorKacSubmatrix_eq_tridiagonalMatrix,
    zero_mem_roots_charpoly_tridiagonalMatrix_zero_diag_iff_odd
      (fun _ hi ↦ shifted_kac_offDiag_mul_pos (by omega))]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩⟩

end RootSimplicitySymmetryAndParity

/-! ### 2. Kac Roots and Strict Root Interlacing -/

section KacRootsAndInterlacing

/-- The sequence `m ↦ kacRoot n m = n - 2m` is strictly decreasing on `ℕ`. -/
theorem kacRoot_strictAnti (n : ℕ) : StrictAnti (kacRoot n) := fun a b hab ↦ by
  have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab; simp only [kacRoot_eq]; linarith

/-- The sequence `m ↦ kacRoot n m = n - 2m` is injective on `ℕ`. -/
theorem kacRoot_injective (n : ℕ) : Function.Injective (kacRoot n) :=
  (kacRoot_strictAnti n).injective

/-- Membership characterization for the roots of `kacCharpoly n`: `r` is a root if and only if
`r = n - 2k` for some `k ≤ n`. -/
theorem mem_roots_kacCharpoly_iff {n : ℕ} {r : ℝ} :
    r ∈ (kacCharpoly n).roots ↔ ∃ k ≤ n, r = (n : ℝ) - 2 * (k : ℝ) := by
  rw [Polynomial.mem_roots (monic_kacCharpoly n).ne_zero, Polynomial.IsRoot.def,
    kacCharpoly_eq_prod_range, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff, eval_sub, eval_X, eval_C, sub_eq_zero, kacRoot_eq]

/-- The root finset of `kacCharpoly n` is the image of `Finset.range (n + 1)` under
`kacRoot n`. -/
theorem toFinset_roots_kacCharpoly (n : ℕ) :
    (kacCharpoly n).roots.toFinset = (Finset.range (n + 1)).image (kacRoot n) := by
  ext r; simp only [Multiset.mem_toFinset, mem_roots_kacCharpoly_iff, Finset.mem_image,
    Finset.mem_range, Nat.lt_succ_iff, kacRoot_eq]
  exact ⟨fun ⟨k, hk, hr⟩ ↦ ⟨k, hk, hr.symm⟩, fun ⟨k, hk, hr⟩ ↦ ⟨k, hk, hr.symm⟩⟩

@[simp] theorem card_toFinset_roots_kacCharpoly (n : ℕ) :
    (kacCharpoly n).roots.toFinset.card = n + 1 := by
  rw [toFinset_roots_kacCharpoly, Finset.card_image_of_injective _ (kacRoot_injective n),
    Finset.card_range]

/-- **Strict root interlacing of $L(X)$ and $K(X)$.** For every `n : ℕ`,
`puncturedKacCharpoly n` has strictly interlacing roots with `kacCharpoly n`. -/
theorem hasStrictlyInterlacingRoots_puncturedKacCharpoly_kacCharpoly (n : ℕ) :
    (puncturedKacCharpoly n).HasStrictlyInterlacingRoots (kacCharpoly n) := by
  rw [← leadingKacCharpoly_self, leadingKacCharpoly_def, leadingKacSubmatrix_def,
    kacCharpoly_def, kacMatrixTranspose_def]
  exact hasStrictlyInterlacingRoots_charpoly_tridiagonalMatrix_leading fun _ hi ↦
    kac_offDiag_mul_pos hi

/-- Finset-level strict root interlacing of `puncturedKacCharpoly n` with `kacCharpoly n`. -/
theorem strictlyInterlaces_roots_puncturedKacCharpoly_kacCharpoly (n : ℕ) :
    (puncturedKacCharpoly n).roots.toFinset.StrictlyInterlaces (kacCharpoly n).roots.toFinset :=
  (hasStrictlyInterlacingRoots_puncturedKacCharpoly_kacCharpoly n).strictlyInterlaces

/-- `puncturedKacCharpoly n` and `kacCharpoly n` have no common real roots. -/
theorem disjoint_roots_puncturedKacCharpoly_kacCharpoly (n : ℕ) :
    Disjoint (puncturedKacCharpoly n).roots.toFinset (kacCharpoly n).roots.toFinset :=
  (strictlyInterlaces_roots_puncturedKacCharpoly_kacCharpoly n).disjoint

/-- **Strict root interlacing of $M(X)$ and $L(X)$.** For every `1 ≤ n`,
`twicePuncturedKacCharpoly n` has strictly interlacing roots with `puncturedKacCharpoly n`. -/
theorem hasStrictlyInterlacingRoots_twicePuncturedKacCharpoly_puncturedKacCharpoly {n : ℕ}
    (hn : 1 ≤ n) :
    (twicePuncturedKacCharpoly n).HasStrictlyInterlacingRoots (puncturedKacCharpoly n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [twicePuncturedKacCharpoly_def, interiorKacSubmatrix_eq_tridiagonalMatrix,
    Nat.add_sub_cancel, puncturedKacCharpoly_def, trailingKacSubmatrix_eq_tridiagonalMatrix]
  exact hasStrictlyInterlacingRoots_charpoly_tridiagonalMatrix_leading fun _ hi ↦
    shifted_kac_offDiag_mul_pos (Nat.add_lt_add_right hi 1)

/-- Finset-level strict root interlacing of `twicePuncturedKacCharpoly n` with
`puncturedKacCharpoly n` for `1 ≤ n`. -/
theorem strictlyInterlaces_roots_twicePuncturedKacCharpoly_puncturedKacCharpoly {n : ℕ}
    (hn : 1 ≤ n) :
    (twicePuncturedKacCharpoly n).roots.toFinset.StrictlyInterlaces
      (puncturedKacCharpoly n).roots.toFinset :=
  (hasStrictlyInterlacingRoots_twicePuncturedKacCharpoly_puncturedKacCharpoly hn).strictlyInterlaces

/-- For `1 ≤ n`, `twicePuncturedKacCharpoly n` and `puncturedKacCharpoly n` have no common real
roots. -/
theorem disjoint_roots_twicePuncturedKacCharpoly_puncturedKacCharpoly {n : ℕ} (hn : 1 ≤ n) :
    Disjoint (twicePuncturedKacCharpoly n).roots.toFinset
      (puncturedKacCharpoly n).roots.toFinset :=
  (strictlyInterlaces_roots_twicePuncturedKacCharpoly_puncturedKacCharpoly hn).disjoint

/-- The strictly positive roots of `kacCharpoly n` are `kacRoot n m = n - 2m` for
`0 ≤ m < (n + 1) / 2` (equivalently `2 * m < n`). -/
theorem filter_pos_toFinset_roots_kacCharpoly (n : ℕ) :
    (kacCharpoly n).roots.toFinset.filter (0 < ·) =
      (Finset.range ((n + 1) / 2)).image (kacRoot n) := by
  ext r; simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots_kacCharpoly_iff,
    Finset.mem_image, Finset.mem_range, kacRoot_eq]
  refine ⟨fun ⟨⟨k, _, hr⟩, hpos⟩ ↦ ⟨k, ?_, hr.symm⟩, fun ⟨k, hk, hr⟩ ↦ ⟨⟨k, by omega, hr.symm⟩, ?_⟩⟩
  · subst hr
    have hk2 : 2 * k < n := Nat.cast_lt.mp (by push_cast; linarith : ((2 * k : ℕ) : ℝ) < n); omega
  · subst hr
    have hlt : ((2 * k : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
    push_cast at hlt; linarith

@[simp] theorem card_pos_roots_kacCharpoly (n : ℕ) :
    ((kacCharpoly n).roots.toFinset.filter (0 < ·)).card = (n + 1) / 2 := by
  rw [filter_pos_toFinset_roots_kacCharpoly,
    Finset.card_image_of_injective _ (kacRoot_injective n), Finset.card_range]

/-- Descending enumeration of the strictly positive roots of `kacCharpoly n`. -/
theorem sort_ge_pos_roots_kacCharpoly (n : ℕ) :
    ((kacCharpoly n).roots.toFinset.filter (0 < ·)).sort (· ≥ ·) =
      List.ofFn (fun m : Fin ((n + 1) / 2) ↦ kacRoot n m) := by
  set t := (kacCharpoly n).roots.toFinset.filter (0 < ·)
  let f : Fin ((n + 1) / 2) → ℝ := fun m ↦ kacRoot n m
  have hfinj : Function.Injective f := fun _ _ hij ↦ Fin.ext ((kacRoot_injective n) hij)
  have hperm : (t.sort (· ≥ ·)).Perm (List.ofFn f) :=
    (List.perm_ext_iff_of_nodup (t.sort_nodup (· ≥ ·)) (List.nodup_ofFn.mpr hfinj)).mpr fun x ↦ by
      rw [Finset.mem_sort, List.mem_ofFn]
      simp only [t, filter_pos_toFinset_roots_kacCharpoly, Finset.mem_image, Finset.mem_range, f]
      exact ⟨fun ⟨k, hk, hx⟩ ↦ ⟨⟨k, hk⟩, hx⟩, fun ⟨m, hx⟩ ↦ ⟨m.val, m.isLt, hx⟩⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (t.pairwise_sort (· ≥ ·))
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ ((kacRoot_strictAnti n) hij).le)

@[simp] theorem card_pos_roots_puncturedKacCharpoly (n : ℕ) :
    ((puncturedKacCharpoly n).roots.toFinset.filter (0 < ·)).card = n / 2 := by
  have htot : (puncturedKacCharpoly n).roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots_puncturedKacCharpoly n),
      ← (splits_puncturedKacCharpoly n).natDegree_eq_card_roots, natDegree_puncturedKacCharpoly]
  have hsym := card_eq_two_mul_filter_pos_add_zero (s := (puncturedKacCharpoly n).roots.toFinset)
    fun r ↦ by rw [Multiset.mem_toFinset, Multiset.mem_toFinset,
      neg_mem_roots_puncturedKacCharpoly_iff]
  have hite : (if (0 : ℝ) ∈ (puncturedKacCharpoly n).roots.toFinset then 1 else 0) =
      if Odd n then 1 else 0 :=
    if_ctx_congr (Multiset.mem_toFinset.trans (zero_mem_roots_puncturedKacCharpoly_iff n))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [htot, hite] at hsym
  by_cases hodd : Odd n
  · rw [ite_eq_left hodd] at hsym; rcases hodd with ⟨k, rfl⟩; omega
  · rw [ite_eq_right hodd] at hsym; rcases Nat.not_odd_iff_even.mp hodd with ⟨k, rfl⟩; omega

@[simp] theorem card_pos_roots_twicePuncturedKacCharpoly (n : ℕ) :
    ((twicePuncturedKacCharpoly n).roots.toFinset.filter (0 < ·)).card = (n - 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcard := (splits_twicePuncturedKacCharpoly 0).natDegree_eq_card_roots
    rw [natDegree_twicePuncturedKacCharpoly 0, Nat.zero_sub] at hcard
    simp [Multiset.card_eq_zero.mp hcard.symm]
  · have htot : (twicePuncturedKacCharpoly n).roots.toFinset.card = n - 1 := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots_twicePuncturedKacCharpoly n),
        ← (splits_twicePuncturedKacCharpoly n).natDegree_eq_card_roots,
        natDegree_twicePuncturedKacCharpoly]
    have hsym := card_eq_two_mul_filter_pos_add_zero
      (s := (twicePuncturedKacCharpoly n).roots.toFinset) fun r ↦ by
        rw [Multiset.mem_toFinset, Multiset.mem_toFinset,
          neg_mem_roots_twicePuncturedKacCharpoly_iff]
    have hite : (if (0 : ℝ) ∈ (twicePuncturedKacCharpoly n).roots.toFinset then 1 else 0) =
        if Even n then 1 else 0 :=
      if_ctx_congr (Multiset.mem_toFinset.trans (zero_mem_roots_twicePuncturedKacCharpoly_iff hn))
        (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [htot, hite] at hsym
    by_cases heven : Even n
    · rw [ite_eq_left heven] at hsym; rcases heven with ⟨k, rfl⟩; omega
    · rw [ite_eq_right heven] at hsym; rcases Nat.not_even_iff_odd.mp heven with ⟨k, rfl⟩; omega

/-- **Strict interlacing of positive roots of $M(X)$ and $K(X)$.** For every `1 ≤ n`, the strictly
positive roots of `twicePuncturedKacCharpoly n` strictly interlace the strictly positive roots of
`kacCharpoly n`. -/
theorem strictlyInterlaces_pos_roots_twicePuncturedKacCharpoly_kacCharpoly {n : ℕ} (hn : 1 ≤ n) :
    ((twicePuncturedKacCharpoly n).roots.toFinset.filter (0 < ·)).StrictlyInterlaces
      ((kacCharpoly n).roots.toFinset.filter (0 < ·)) := by
  set t := (kacCharpoly n).roots.toFinset.filter (0 < ·)
  have ht_card : 1 ≤ t.card := by rw [card_pos_roots_kacCharpoly]; omega
  have hIoo : ∀ (i : ℕ) (hi : i + 1 < (t.sort (· ≥ ·)).length),
      ∀ r ∈ Set.Ioo ((t.sort (· ≥ ·))[i + 1]) ((t.sort (· ≥ ·))[i]), 0 < r := fun _ hi _ hr ↦
    lt_trans (Finset.mem_filter.mp ((Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))).2 hr.1
  have hcard : ((twicePuncturedKacCharpoly n).roots.toFinset.filter (0 < ·)).card + 1 ≤ t.card := by
    rw [card_pos_roots_twicePuncturedKacCharpoly, card_pos_roots_kacCharpoly]; omega
  have hsign : ∀ (i : ℕ) (hi : i < (t.sort (· ≥ ·)).length),
      0 < (-1 : ℝ) ^ i * (twicePuncturedKacCharpoly n).eval ((t.sort (· ≥ ·))[i]) := fun i hi ↦ by
    have hsort := sort_ge_pos_roots_kacCharpoly n
    have hlen : i < (n + 1) / 2 := by simpa [t, hsort] using hi
    have hget : (t.sort (· ≥ ·))[i] = kacRoot n i := by simp [t, hsort]
    rw [hget]; exact pos_neg_one_pow_mul_eval_twicePuncturedKacCharpoly_kacRoot (by omega)
  exact (Finset.strictlyInterlaces_filter_roots_of_sign_alternation
    (monic_twicePuncturedKacCharpoly n).ne_zero ht_card (0 < ·) hIoo hcard hsign).2

/-- **Strict interlacing of negative roots of $M(X)$ and $K(X)$.** For every `1 ≤ n`, the strictly
negative roots of `twicePuncturedKacCharpoly n` strictly interlace the strictly negative roots of
`kacCharpoly n`. -/
theorem strictlyInterlaces_neg_roots_twicePuncturedKacCharpoly_kacCharpoly {n : ℕ} (hn : 1 ≤ n) :
    ((twicePuncturedKacCharpoly n).roots.toFinset.filter (· < 0)).StrictlyInterlaces
      ((kacCharpoly n).roots.toFinset.filter (· < 0)) := by
  rw [← image_neg_filter_pos_eq_filter_neg (s := (twicePuncturedKacCharpoly n).roots.toFinset)
      (fun r ↦ by rw [Multiset.mem_toFinset, Multiset.mem_toFinset,
        neg_mem_roots_twicePuncturedKacCharpoly_iff]),
    ← image_neg_filter_pos_eq_filter_neg (s := (kacCharpoly n).roots.toFinset)
      (fun r ↦ by rw [Multiset.mem_toFinset, Multiset.mem_toFinset, neg_mem_roots_kacCharpoly_iff])]
  exact (strictlyInterlaces_pos_roots_twicePuncturedKacCharpoly_kacCharpoly hn).image_neg

/-- Every nonzero root of `twicePuncturedKacCharpoly n` is not a root of `kacCharpoly n`. -/
theorem notMem_roots_kacCharpoly_of_mem_roots_twicePunctured_of_ne_zero {n : ℕ} {μ : ℝ}
    (hμ : μ ∈ (twicePuncturedKacCharpoly n).roots) (hμ0 : μ ≠ 0) :
    μ ∉ (kacCharpoly n).roots := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcard := (splits_twicePuncturedKacCharpoly 0).natDegree_eq_card_roots
    rw [natDegree_twicePuncturedKacCharpoly 0, Nat.zero_sub] at hcard
    rw [Multiset.card_eq_zero.mp hcard.symm] at hμ; exact (Multiset.notMem_zero μ hμ).elim
  · intro hkac; rcases lt_or_gt_of_ne hμ0 with hneg | hpos
    · exact Finset.disjoint_left.mp
        (strictlyInterlaces_neg_roots_twicePuncturedKacCharpoly_kacCharpoly hn).disjoint
        (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hμ, hneg⟩)
        (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hkac, hneg⟩)
    · exact Finset.disjoint_left.mp
        (strictlyInterlaces_pos_roots_twicePuncturedKacCharpoly_kacCharpoly hn).disjoint
        (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hμ, hpos⟩)
        (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hkac, hpos⟩)

end KacRootsAndInterlacing

/-! ### 3. Operator Characteristic Polynomials and Hypercube Eigenvalue Bridge -/

section OperatorCharpolyBridges

/-- The characteristic polynomial of `radialAdjEnd n` on $U$ equals `kacCharpoly n`. -/
theorem charpoly_radialAdjEnd (n : ℕ) : (radialAdjEnd n).charpoly = kacCharpoly n := by
  rw [← LinearMap.charpoly_toMatrix (radialAdjEnd n) (radialIndicatorBasis n),
    toMatrix_radialAdjEnd_radialIndicatorBasis, kacCharpoly_def]

/-- The characteristic polynomial of `puncturedRadialAdjEnd n` on $\hat{U}$ equals
`puncturedKacCharpoly n`. -/
theorem charpoly_puncturedRadialAdjEnd (n : ℕ) :
    (puncturedRadialAdjEnd n).charpoly = puncturedKacCharpoly n := by
  rw [← LinearMap.charpoly_toMatrix (puncturedRadialAdjEnd n) (puncturedIndicatorBasis n),
    toMatrix_puncturedRadialAdjEnd_puncturedIndicatorBasis, puncturedKacCharpoly_def]

/-- The characteristic polynomial of `twicePuncturedRadialAdjEnd n` on $\hat{\hat{U}}$ equals
`twicePuncturedKacCharpoly n`. -/
theorem charpoly_twicePuncturedRadialAdjEnd (n : ℕ) :
    (twicePuncturedRadialAdjEnd n).charpoly = twicePuncturedKacCharpoly n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : Subsingleton (twicePuncturedRadialSubspace 0) :=
      ⟨fun a b ↦ Subtype.ext <| Subtype.ext <| funext fun v ↦ by
        rw [Subsingleton.elim v (zeroZModVertex 0), a.1.2.1, b.1.2.1]⟩
    have h0 : twicePuncturedRadialAdjEnd 0 = 0 := Subsingleton.elim _ _
    have hmat : twicePuncturedKacCharpoly 0 = 1 := by
      rw [twicePuncturedKacCharpoly_def, Matrix.interiorKacSubmatrix_eq_tridiagonalMatrix]
      exact Matrix.charpoly_tridiagonalMatrix_zero _ _ _
    rw [h0, LinearMap.charpoly_zero, Module.finrank_zero_of_subsingleton, pow_zero, hmat]
  · rw [← LinearMap.charpoly_toMatrix (twicePuncturedRadialAdjEnd n)
        (twicePuncturedIndicatorBasis n hn),
      toMatrix_twicePuncturedRadialAdjEnd_twicePuncturedIndicatorBasis n hn,
      twicePuncturedKacCharpoly_def]

/-- `r` is a root of `kacCharpoly n` iff `r` is an eigenvalue of `zmodHypercubeGraph n`. -/
theorem mem_roots_kacCharpoly_iff_mem_spectrumMultiset {n : ℕ} {r : ℝ} :
    r ∈ (kacCharpoly n).roots ↔ r ∈ (zmodHypercubeGraph n).spectrumMultiset := by
  rw [mem_roots_kacCharpoly_iff, mem_spectrumMultiset_zmodHypercubeGraph_iff]

/-- **Equality of roots of $K(X)$ and eigenvalues of $A_{Q_n}$.** -/
theorem toFinset_roots_kacCharpoly_eq_spectrumMultiset (n : ℕ) :
    (kacCharpoly n).roots.toFinset = (zmodHypercubeGraph n).spectrumMultiset.toFinset := by
  ext r; simp only [Multiset.mem_toFinset, mem_roots_kacCharpoly_iff_mem_spectrumMultiset]

end OperatorCharpolyBridges

end Papers.arxiv_2608_27887
