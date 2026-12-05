module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grigori, Daniel Kressner, Nian Shao,
   Igor Simunec, "Restoring Similarity in Randomized Krylov Methods with Applications to
   Eigenvalue Problems and Matrix Functions", arXiv:2601.10248,
   https://arxiv.org/abs/2601.10248, DOI: https://doi.org/10.1137/26m1841641. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2601_10248.KrylovDecomposition

import PaperLib.Analysis.Matrix.OrderedSchur

/-!
# Ordered Schur Partitioning and Krylov–Schur Restart Compression (`arXiv:2601.10248`)

This module formalizes Subsection 3.1 and the initialization and restarting steps of Subsection 3.2
(`eigenvalue.tex`, lines 1–95) of *Restoring Similarity in
Randomized Krylov Methods with Applications to Eigenvalue Problems and Matrix Functions*
(`arXiv:2601.10248`):

1. **Ordered Schur partitioning and Ritz eigenpairs (`IsOrderedSchurPartition`)**: block
   upper-triangular unitary Schur factorizations `[V_ℓ, V_⊥]` with disjoint wanted and unwanted
   eigenvalue blocks (`\eqref{eq:schurord}`, `\eqref{eq:Schur}`), existence over `ℂ` via
   predicate-ordered Schur triangularization, characteristic polynomial splitting, and Ritz value /
   Ritz vector Galerkin orthogonality.
2. **Krylov–Schur restart compression**: compression of standard orthonormal Krylov
   decompositions, randomized Krylov decompositions, and orthogonal-residual Krylov
   decompositions (`\eqref{eq:okdold}` to `\eqref{eq:okdnewell}`).

## Main declarations

- `Papers.arxiv_2601_10248.IsOrderedSchurPartition`,
  `Papers.arxiv_2601_10248.IsOrderedSchurPartition.mul_conjTranspose_add_eq_one`,
  `Papers.arxiv_2601_10248.IsOrderedSchurPartition.conjTranspose_mul_eq`,
  `Papers.arxiv_2601_10248.IsOrderedSchurPartition.charpoly_eq_mul`,
  `Papers.arxiv_2601_10248.exists_isOrderedSchurPartition`,
  `Papers.arxiv_2601_10248.IsOrthKrylovDecomp.charpoly_eq_orthonormal_basis`,
  `Papers.arxiv_2601_10248.IsOrthKrylovDecomp.ritzResidual_eq_zero_of_isOrderedSchurPartition`,
  `Papers.arxiv_2601_10248.ritzResidual_eq_zero_of_isOrderedSchurPartition_orthonormal`.
- `Papers.arxiv_2601_10248.IsOrthonormalKrylovDecomp.compress`,
  `Papers.arxiv_2601_10248.compress_sketched`,
  `Papers.arxiv_2601_10248.IsOrthKrylovDecomp.compress`,
  `Papers.arxiv_2601_10248.IsOrthKrylovDecomp.compress_of_isOrderedSchurPartition`.

## Source correspondence

- `eigenvalue.tex`, Section `\label{sec:eigenvalue}`:
  - Subsection `\label{subsec:krylov-schur-method}`, `\eqref{eq:schurord}` (lines 10–48):
    `IsOrderedSchurPartition`, `exists_isOrderedSchurPartition`,
    `IsOrthonormalKrylovDecomp.compress`, `compress_sketched`,
    `ritzResidual_eq_zero_of_isOrderedSchurPartition_orthonormal`.
  - Subsection 3.2, `\eqref{eq:okdold}`, `\eqref{eq:Schur}`, `\eqref{eq:okdnewell}` (lines 50–95):
    `IsOrthKrylovDecomp.charpoly_eq_orthonormal_basis`,
    `IsOrthKrylovDecomp.ritzResidual_eq_zero_of_isOrderedSchurPartition`,
    `IsOrthKrylovDecomp.compress`, `IsOrthKrylovDecomp.compress_of_isOrderedSchurPartition`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder
open Polynomial

namespace Papers.arxiv_2601_10248

/-! ### 1. Ordered Schur partitioning and Ritz eigenpairs -/

section OrderedSchur

/-- An **ordered block Schur partition** of a square matrix `M : Matrix (Fin m) (Fin m) 𝕜`:
`ℓ ≤ m`, `[V_ℓ, V_⊥]` has orthonormal columns (`V_ℓᴴ * V_ℓ = 1`, `V_⊥ᴴ * V_⊥ = 1`,
`V_ℓᴴ * V_⊥ = 0`), `S_ℓ` and `S_⊥` are upper triangular, and
`M * [V_ℓ, V_⊥] = [V_ℓ, V_⊥] * [[S_ℓ, S_ℓ⊥], [0, S_⊥]]`. -/
def IsOrderedSchurPartition {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) 𝕜) {ℓ : ℕ} (V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜)
    (V_perp : Matrix (Fin m) (Fin (m - ℓ)) 𝕜) (S_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜)
    (S_ℓperp : Matrix (Fin ℓ) (Fin (m - ℓ)) 𝕜)
    (S_perp : Matrix (Fin (m - ℓ)) (Fin (m - ℓ)) 𝕜) : Prop :=
  ℓ ≤ m ∧ V_ℓᴴ * V_ℓ = 1 ∧ V_perpᴴ * V_perp = 1 ∧ V_ℓᴴ * V_perp = 0 ∧
    S_ℓ.IsUpperTriangular ∧ S_perp.IsUpperTriangular ∧
    M * V_ℓ = V_ℓ * S_ℓ ∧ M * V_perp = V_ℓ * S_ℓperp + V_perp * S_perp

/-- Definitional expansion of `IsOrderedSchurPartition`. -/
theorem isOrderedSchurPartition_def {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) 𝕜) {ℓ : ℕ} (V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜)
    (V_perp : Matrix (Fin m) (Fin (m - ℓ)) 𝕜) (S_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜)
    (S_ℓperp : Matrix (Fin ℓ) (Fin (m - ℓ)) 𝕜)
    (S_perp : Matrix (Fin (m - ℓ)) (Fin (m - ℓ)) 𝕜) :
    IsOrderedSchurPartition M V_ℓ V_perp S_ℓ S_ℓperp S_perp ↔
      ℓ ≤ m ∧ V_ℓᴴ * V_ℓ = 1 ∧ V_perpᴴ * V_perp = 1 ∧ V_ℓᴴ * V_perp = 0 ∧
        S_ℓ.IsUpperTriangular ∧ S_perp.IsUpperTriangular ∧
        M * V_ℓ = V_ℓ * S_ℓ ∧ M * V_perp = V_ℓ * S_ℓperp + V_perp * S_perp := Iff.rfl

/-- Simplification characterization of `IsOrderedSchurPartition`. -/
@[simp, grind =]
theorem isOrderedSchurPartition_iff {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {m : ℕ}
    {M : Matrix (Fin m) (Fin m) 𝕜} {ℓ : ℕ} {V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜}
    {V_perp : Matrix (Fin m) (Fin (m - ℓ)) 𝕜} {S_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    {S_ℓperp : Matrix (Fin ℓ) (Fin (m - ℓ)) 𝕜}
    {S_perp : Matrix (Fin (m - ℓ)) (Fin (m - ℓ)) 𝕜} :
    IsOrderedSchurPartition M V_ℓ V_perp S_ℓ S_ℓperp S_perp ↔
      ℓ ≤ m ∧ V_ℓᴴ * V_ℓ = 1 ∧ V_perpᴴ * V_perp = 1 ∧ V_ℓᴴ * V_perp = 0 ∧
        S_ℓ.IsUpperTriangular ∧ S_perp.IsUpperTriangular ∧
        M * V_ℓ = V_ℓ * S_ℓ ∧ M * V_perp = V_ℓ * S_ℓperp + V_perp * S_perp := Iff.rfl

section OrderedSchurAPI

variable {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {m ℓ : ℕ}
  {M : Matrix (Fin m) (Fin m) 𝕜} {V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜}
  {V_perp : Matrix (Fin m) (Fin (m - ℓ)) 𝕜} {S_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
  {S_ℓperp : Matrix (Fin ℓ) (Fin (m - ℓ)) 𝕜} {S_perp : Matrix (Fin (m - ℓ)) (Fin (m - ℓ)) 𝕜}

private lemma isOrderedSchurPartition_fromCols_conjTranspose_mul
    (h : IsOrderedSchurPartition M V_ℓ V_perp S_ℓ S_ℓperp S_perp) :
    Matrix.fromRows V_ℓᴴ V_perpᴴ * Matrix.fromCols V_ℓ V_perp = 1 := by
  rcases isOrderedSchurPartition_iff.mp h with ⟨_, hV1, hV2, hV12, -, -, -, -⟩
  have hV21 : V_perpᴴ * V_ℓ = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose V_ℓ, ← Matrix.conjTranspose_mul, hV12,
      Matrix.conjTranspose_zero]
  rw [Matrix.fromRows_mul_fromCols, hV1, hV2, hV12, hV21, Matrix.fromBlocks_one]

/-- Completeness of an ordered Schur basis: `V_ℓ * V_ℓᴴ + V_⊥ * V_⊥ᴴ = 1`. -/
theorem IsOrderedSchurPartition.mul_conjTranspose_add_eq_one
    (h : IsOrderedSchurPartition M V_ℓ V_perp S_ℓ S_ℓperp S_perp) :
    V_ℓ * V_ℓᴴ + V_perp * V_perpᴴ = 1 := by
  let e : Fin m ≃ Fin ℓ ⊕ Fin (m - ℓ) :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h.1))).symm
  rw [← Matrix.fromCols_mul_fromRows]
  exact (Matrix.fromCols_mul_fromRows_eq_one_comm e V_ℓ V_perp V_ℓᴴ V_perpᴴ).mpr
    (isOrderedSchurPartition_fromCols_conjTranspose_mul h)

/-- Block conjugation identity `(fromCols V_ℓ V_⊥)ᴴ * M * (fromCols V_ℓ V_⊥) =
fromBlocks S_ℓ S_ℓ⊥ 0 S_⊥`. -/
theorem IsOrderedSchurPartition.fromRows_mul_fromCols_eq
    (h : IsOrderedSchurPartition M V_ℓ V_perp S_ℓ S_ℓperp S_perp) :
    Matrix.fromRows V_ℓᴴ V_perpᴴ * M * Matrix.fromCols V_ℓ V_perp =
      Matrix.fromBlocks S_ℓ S_ℓperp 0 S_perp := by
  rcases isOrderedSchurPartition_iff.mp h with ⟨_, -, -, -, -, -, hMV1, hMV2⟩
  rw [Matrix.mul_assoc,
    show M * Matrix.fromCols V_ℓ V_perp =
      Matrix.fromCols V_ℓ V_perp * Matrix.fromBlocks S_ℓ S_ℓperp 0 S_perp by
      rw [Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks,
        Matrix.mul_zero, add_zero, hMV1, hMV2],
    ← Matrix.mul_assoc, isOrderedSchurPartition_fromCols_conjTranspose_mul h, Matrix.one_mul]

/-- Left invariant-subspace relation on the unwanted orthogonal complement:
`V_⊥ᴴ * M = S_⊥ * V_⊥ᴴ`. -/
theorem IsOrderedSchurPartition.conjTranspose_mul_eq
    (h : IsOrderedSchurPartition M V_ℓ V_perp S_ℓ S_ℓperp S_perp) :
    V_perpᴴ * M = S_perp * V_perpᴴ := by
  have h1 : Matrix.fromRows V_ℓᴴ V_perpᴴ * M =
      Matrix.fromBlocks S_ℓ S_ℓperp 0 S_perp * Matrix.fromRows V_ℓᴴ V_perpᴴ := by
    rw [← h.fromRows_mul_fromCols_eq, Matrix.mul_assoc, Matrix.fromCols_mul_fromRows,
      h.mul_conjTranspose_add_eq_one, Matrix.mul_one]
  rw [Matrix.fromRows_mul, Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, zero_add] at h1
  exact congrArg Matrix.toRows₂ h1

/-- Characteristic polynomial factorization of an ordered Schur partition:
`M.charpoly = S_ℓ.charpoly * S_⊥.charpoly`. -/
theorem IsOrderedSchurPartition.charpoly_eq_mul
    (h : IsOrderedSchurPartition M V_ℓ V_perp S_ℓ S_ℓperp S_perp) :
    M.charpoly = S_ℓ.charpoly * S_perp.charpoly := by
  let e : Fin ℓ ⊕ Fin (m - ℓ) ≃ Fin m := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h.1))
  let V : Matrix (Fin m) (Fin m) 𝕜 := (Matrix.fromCols V_ℓ V_perp).submatrix id e.symm
  let V_inv : Matrix (Fin m) (Fin m) 𝕜 := (Matrix.fromRows V_ℓᴴ V_perpᴴ).submatrix e.symm id
  have hV_inv_mul : V_inv * V = 1 := by
    rw [← Matrix.submatrix_mul _ _ e.symm id e.symm Function.bijective_id,
      isOrderedSchurPartition_fromCols_conjTranspose_mul h]; ext i j; simp [Matrix.one_apply]
  have hV_mul_inv : V * V_inv = 1 := by
    rw [← Matrix.submatrix_mul _ _ id e.symm id e.symm.bijective,
      Matrix.fromCols_mul_fromRows, h.mul_conjTranspose_add_eq_one]
    ext i j; simp [Matrix.one_apply]
  let u : (Matrix (Fin m) (Fin m) 𝕜)ˣ := ⟨V, V_inv, hV_mul_inv, hV_inv_mul⟩
  calc M.charpoly = (u.val⁻¹ * M * u.val).charpoly := (Matrix.charpoly_units_conj' u M).symm
    _ = ((Matrix.fromBlocks S_ℓ S_ℓperp 0 S_perp).submatrix e.symm e.symm).charpoly := by
        rw [Matrix.inv_eq_right_inv hV_mul_inv]; congr 1; ext i j
        change (Matrix.fromRows V_ℓᴴ V_perpᴴ * M * Matrix.fromCols V_ℓ V_perp)
          (e.symm i) (e.symm j) = Matrix.fromBlocks S_ℓ S_ℓperp 0 S_perp (e.symm i) (e.symm j)
        rw [h.fromRows_mul_fromCols_eq]
    _ = (Matrix.fromBlocks S_ℓ S_ℓperp 0 S_perp).charpoly := Matrix.charpoly_reindex e _
    _ = S_ℓ.charpoly * S_perp.charpoly := Matrix.charpoly_fromBlocks_zero₂₁ _ _ _

/-- Injectivity of column multiplication by the wanted Schur vectors `V_ℓ`. -/
theorem IsOrderedSchurPartition.mulVec_injective
    (h : IsOrderedSchurPartition M V_ℓ V_perp S_ℓ S_ℓperp S_perp) :
    Function.Injective V_ℓ.mulVec := fun x y hxy ↦ by
  simpa only [Matrix.mulVec_mulVec, h.2.1, Matrix.one_mulVec] using congr_arg V_ℓᴴ.mulVec hxy

end OrderedSchurAPI

private lemma orderedSchur_pred_iff {m : ℕ} {T : Matrix (Fin m) (Fin m) ℂ} (P : ℂ → Prop)
    [DecidablePred P] (hord : ∀ i j : Fin m, P (T j j) → ¬ P (T i i) → j < i) :
    let ℓ := (Finset.univ.filter fun j : Fin m ↦ P (T j j)).card
    ∀ i : Fin m, P (T i i) ↔ i.val < ℓ := by
  intro ℓ i
  let s : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ P (T j j); constructor
  · intro hi; by_contra hge
    have hsub : Finset.univ.filter (fun j : Fin m ↦ j.val < ℓ) ⊆ s := fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢; refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hnj; have hij := hord j i hi hnj; omega
    have hcard_lt : (Finset.univ.filter fun j : Fin m ↦ j.val < ℓ).card = ℓ := by
      by_cases hlt : ℓ < m
      · rw [show Finset.univ.filter (fun j : Fin m ↦ j.val < ℓ) = Finset.Iio ⟨ℓ, hlt⟩ by
          ext j; simp [Finset.mem_Iio]; rfl, Fin.card_Iio]
      · have hmℓ : ℓ = m := by
          have := (Finset.card_filter_le Finset.univ fun j : Fin m ↦ P (T j j)).trans_eq
            (Finset.card_fin m); omega
        rw [show Finset.univ.filter (fun j : Fin m ↦ j.val < ℓ) = Finset.univ by
          ext j; simp [show j.val < ℓ by omega], Finset.card_fin, hmℓ]
    have hi_s : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rcases eq_or_ne (Finset.univ.filter fun j : Fin m ↦ j.val < ℓ) s with heq | hne
    · rw [← heq, Finset.mem_filter] at hi_s; omega
    · have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      have : s.card = ℓ := rfl; omega
  · intro hi; by_contra hni
    have hsub : s ⊆ Finset.univ.filter (fun j : Fin m ↦ j.val < i.val) := fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ j, hord i j hj.2 hni⟩
    have hcard_le := Finset.card_le_card hsub
    rw [show Finset.univ.filter (fun j : Fin m ↦ j.val < i.val) = Finset.Iio i by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]; rfl,
      Fin.card_Iio] at hcard_le
    have : s.card = ℓ := rfl; omega

private lemma roots_charpoly_of_isUpperTriangular_eq {k : ℕ}
    (S : Matrix (Fin k) (Fin k) ℂ) (hS : S.IsUpperTriangular) :
    S.charpoly.roots = Finset.univ.val.map fun i : Fin k ↦ S i i := by
  rw [Matrix.charpoly_of_isUpperTriangular S hS]
  have hprod : (∏ i : Fin k, (X - C (S i i))) =
      ((Finset.univ.val.map fun i : Fin k ↦ S i i).map fun a ↦ X - C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

/-- **Existence of predicate-ordered block Schur partitions over `ℂ`**: for every square matrix
`M : Matrix (Fin m) (Fin m) ℂ` and eigenvalue selection predicate `P : ℂ → Prop`, setting
`ℓ := (M.charpoly.roots.filter P).card`, there exists an ordered Schur partition
`IsOrderedSchurPartition M V_ℓ V_⊥ S_ℓ S_ℓ⊥ S_⊥` placing all eigenvalues satisfying `P` on the
diagonal of `S_ℓ` and all remaining eigenvalues on the diagonal of `S_⊥`, so that the two blocks
have multiset spectra `M.charpoly.roots.filter P` and `M.charpoly.roots.filter (fun z ↦ ¬ P z)`
and disjoint eigenvalue sets. -/
theorem exists_isOrderedSchurPartition {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (P : ℂ → Prop)
    [DecidablePred P] :
    let ℓ := (M.charpoly.roots.filter P).card
    ∃ (V_ℓ : Matrix (Fin m) (Fin ℓ) ℂ) (V_perp : Matrix (Fin m) (Fin (m - ℓ)) ℂ)
      (S_ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ) (S_ℓperp : Matrix (Fin ℓ) (Fin (m - ℓ)) ℂ)
      (S_perp : Matrix (Fin (m - ℓ)) (Fin (m - ℓ)) ℂ),
      IsOrderedSchurPartition M V_ℓ V_perp S_ℓ S_ℓperp S_perp ∧
      (∀ i : Fin ℓ, P (S_ℓ i i)) ∧ (∀ i : Fin (m - ℓ), ¬ P (S_perp i i)) ∧
      S_ℓ.charpoly.roots = M.charpoly.roots.filter P ∧
      S_perp.charpoly.roots = M.charpoly.roots.filter (fun z ↦ ¬ P z) ∧
      Disjoint S_ℓ.charpoly.roots.toFinset S_perp.charpoly.roots.toFinset := by
  classical
  dsimp only; set ℓ : ℕ := (M.charpoly.roots.filter P).card
  obtain ⟨U, hU, htri, hord⟩ :=
    Matrix.exists_mem_unitaryGroup_isUpperTriangular_of_pred (IsAlgClosed.splits M.charpoly) P
  let T : Matrix (Fin m) (Fin m) ℂ := star U * M * U
  have hroots : M.charpoly.roots = Finset.univ.val.map fun i : Fin m ↦ T i i :=
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU htri
  have hcard : (Finset.univ.filter fun i : Fin m ↦ P (T i i)).card = ℓ := by
    rw [show ℓ = (M.charpoly.roots.filter P).card from rfl, hroots, Multiset.filter_map,
      Multiset.card_map]; rfl
  have hℓm : ℓ ≤ m := hcard ▸ (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin m)
  have hP_iff : ∀ i : Fin m, P (T i i) ↔ i.val < ℓ := fun i ↦ by
    rw [← hcard]; exact orderedSchur_pred_iff P hord i
  let f1 : Fin ℓ → Fin m := Fin.castLE hℓm
  let f2 : Fin (m - ℓ) → Fin m := fun j ↦ ⟨ℓ + j.val, by omega⟩
  have hf1_strict : StrictMono f1 := fun _ _ hab ↦ hab
  have hf2_strict : StrictMono f2 := fun _ _ hab ↦ Nat.add_lt_add_left hab ℓ
  have hU_orth : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hMU : M * U = U * T := by
    have hU_mul_star : U * Uᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    dsimp [T]; simp only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU_mul_star, Matrix.one_mul]
  have hf_sum : ∀ g : Fin m → ℂ,
      (∑ k : Fin m, g k) = (∑ k : Fin ℓ, g (f1 k)) + ∑ k : Fin (m - ℓ), g (f2 k) := fun g ↦ by
    let e : Fin ℓ ⊕ Fin (m - ℓ) ≃ Fin m := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hℓm))
    rw [← e.sum_comp, Fintype.sum_sum_type]; congr 1
  let S_ℓ := T.submatrix f1 f1; let S_perp := T.submatrix f2 f2
  have hS1_tri : S_ℓ.IsUpperTriangular := fun _ _ hij ↦ htri (hf1_strict hij)
  have hS2_tri : S_perp.IsUpperTriangular := fun _ _ hij ↦ htri (hf2_strict hij)
  have hS1_roots := roots_charpoly_of_isUpperTriangular_eq S_ℓ hS1_tri
  have hS2_roots := roots_charpoly_of_isUpperTriangular_eq S_perp hS2_tri
  refine ⟨U.submatrix id f1, U.submatrix id f2, S_ℓ, T.submatrix f1 f2, S_perp,
    ⟨hℓm, ?_, ?_, ?_, hS1_tri, hS2_tri, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; simpa [Matrix.mul_apply, Matrix.one_apply, f1, Fin.ext_iff] using
      congr_fun (congr_fun hU_orth (f1 i)) (f1 j)
  · ext i j; simpa [Matrix.mul_apply, Matrix.one_apply, f2, Fin.ext_iff] using
      congr_fun (congr_fun hU_orth (f2 i)) (f2 j)
  · ext i j; have hne : f1 i ≠ f2 j := fun h ↦ by
      have := congr_arg Fin.val h; dsimp [f1, f2] at this; omega
    simpa [Matrix.mul_apply, Matrix.one_apply, hne] using
      congr_fun (congr_fun hU_orth (f1 i)) (f2 j)
  · ext r j; have hrj := congr_fun (congr_fun hMU r) (f1 j)
    simp only [Matrix.mul_apply] at hrj ⊢; conv_rhs at hrj => rw [hf_sum]
    have hzero : ∑ k : Fin (m - ℓ), U r (f2 k) * T (f2 k) (f1 j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [show T (f2 k) (f1 j) = 0 from htri (show (f1 j).val < (f2 k).val by
          dsimp [f1, f2]; omega), mul_zero]
    rw [hzero, add_zero] at hrj; exact hrj
  · ext r j; have hrj := congr_fun (congr_fun hMU r) (f2 j)
    simp only [Matrix.add_apply, Matrix.mul_apply] at hrj ⊢; conv_rhs at hrj => rw [hf_sum]
    exact hrj
  · exact fun i ↦ (hP_iff (f1 i)).mpr (by simp [f1])
  · exact fun i ↦ mt (hP_iff (f2 i)).mp (by dsimp [f2]; omega)
  · rw [hS1_roots, hroots, Multiset.filter_map]
    have hfin : (Finset.univ.filter fun i : Fin m ↦ P (T i i)) =
        Finset.univ.map ⟨f1, hf1_strict.injective⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, hP_iff]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [show (Finset.univ.val : Multiset (Fin m)).filter (P ∘ fun i : Fin m ↦ T i i) =
        Finset.univ.val.map f1 from by
      change (Finset.univ.filter fun i : Fin m ↦ P (T i i)).val = _; rw [hfin, Finset.map_val]; rfl,
      Multiset.map_map]; rfl
  · rw [hS2_roots, hroots, Multiset.filter_map]
    have hfin : (Finset.univ.filter fun i : Fin m ↦ ¬ P (T i i)) =
        Finset.univ.map ⟨f2, hf2_strict.injective⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, hP_iff, not_lt]
      exact ⟨fun hi ↦ ⟨⟨i.val - ℓ, by omega⟩, Fin.ext (by dsimp [f2]; omega)⟩,
        fun ⟨j, hj⟩ ↦ by rw [← hj]; dsimp [f2]; omega⟩
    rw [show (Finset.univ.val : Multiset (Fin m)).filter
        ((fun z ↦ ¬ P z) ∘ fun i : Fin m ↦ T i i) = Finset.univ.val.map f2 from by
      change (Finset.univ.filter fun i : Fin m ↦ ¬ P (T i i)).val = _
      rw [hfin, Finset.map_val]; rfl, Multiset.map_map]; rfl
  · rw [Finset.disjoint_left]; intro z hz1 hz2
    rw [Multiset.mem_toFinset, hS1_roots, Multiset.mem_map] at hz1
    rw [Multiset.mem_toFinset, hS2_roots, Multiset.mem_map] at hz2
    rcases hz1 with ⟨i, -, rfl⟩; rcases hz2 with ⟨j, -, hj⟩
    have hPi : P (S_ℓ i i) := (hP_iff (f1 i)).mpr (by simp [f1])
    have hPj : ¬ P (S_perp j j) := mt (hP_iff (f2 j)).mp (by dsimp [f2]; omega)
    exact hPj (hj ▸ hPi)

section RitzValuesAndVectors

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- **Ritz-value similarity**: in any orthogonal-residual Krylov decomposition
`IsOrthKrylovDecomp A U H_hat u_hat c` and any orthonormal basis `Q_hat` of `range(U)`, the
compressed matrices `H_hat` and `Q_hatᴴ * A * Q_hat` are similar and therefore share the same
characteristic polynomial (Ritz values of `A` with respect to `range(U)`). -/
theorem IsOrthKrylovDecomp.charpoly_eq_orthonormal_basis {m : ℕ}
    {A : Matrix n n 𝕜} {U : Matrix n (Fin m) 𝕜} {H_hat : Matrix (Fin m) (Fin m) 𝕜}
    {u_hat : EuclideanSpace 𝕜 n} {c : Fin m → 𝕜} (h : IsOrthKrylovDecomp A U H_hat u_hat c)
    {Q_hat : Matrix n (Fin m) 𝕜} (hQ_orth : Q_hatᴴ * Q_hat = 1)
    (hQ_range : LinearMap.range Q_hat.toEuclideanLin = LinearMap.range U.toEuclideanLin) :
    H_hat.charpoly = (Q_hatᴴ * A * Q_hat).charpoly := by
  classical
  obtain ⟨hR_unit, -, hGH, -⟩ := h.similarity_and_associated_orthonormal_decomp hQ_orth hQ_range
  rw [hGH]; exact (Matrix.charpoly_units_conj hR_unit.unit H_hat).symm

/-- **Ritz vector Galerkin orthogonality (compressed `U` basis)**: if `H_hat` admits an ordered
Schur partition `IsOrderedSchurPartition H_hat V_ℓ V_⊥ S_ℓ S_ℓ⊥ S_⊥` and `w` is an eigenvector of
`S_ℓ` (`S_ℓ *ᵥ w = μ • w`), then `V_ℓ *ᵥ w` is an eigenvector of `H_hat` and the Ritz vector
`r := (U * V_ℓ) *ᵥ w` satisfies the Galerkin residual condition `Uᴴ *ᵥ (A *ᵥ r - μ • r) = 0`. -/
theorem IsOrthKrylovDecomp.ritzResidual_eq_zero_of_isOrderedSchurPartition {m ℓ : ℕ}
    {A : Matrix n n 𝕜} {U : Matrix n (Fin m) 𝕜} {H_hat : Matrix (Fin m) (Fin m) 𝕜}
    {u_hat : EuclideanSpace 𝕜 n} {c : Fin m → 𝕜} (h : IsOrthKrylovDecomp A U H_hat u_hat c)
    {V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜} {V_perp : Matrix (Fin m) (Fin (m - ℓ)) 𝕜}
    {S_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜} {S_ℓperp : Matrix (Fin ℓ) (Fin (m - ℓ)) 𝕜}
    {S_perp : Matrix (Fin (m - ℓ)) (Fin (m - ℓ)) 𝕜}
    (hschur : IsOrderedSchurPartition H_hat V_ℓ V_perp S_ℓ S_ℓperp S_perp)
    {μ : 𝕜} {w : Fin ℓ → 𝕜} (hw : S_ℓ *ᵥ w = μ • w) :
    H_hat *ᵥ (V_ℓ *ᵥ w) = μ • (V_ℓ *ᵥ w) ∧
      Uᴴ *ᵥ (A *ᵥ ((U * V_ℓ) *ᵥ w) - μ • ((U * V_ℓ) *ᵥ w)) = 0 := by
  have hHVw : H_hat *ᵥ (V_ℓ *ᵥ w) = μ • (V_ℓ *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, hschur.2.2.2.2.2.2.1, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  refine ⟨hHVw, ?_⟩
  rcases isOrthKrylovDecomp_iff.mp h with ⟨_, hAU, hUu⟩
  have hAu : A *ᵥ ((U * V_ℓ) *ᵥ w) =
      U *ᵥ (μ • (V_ℓ *ᵥ w)) + ((star c) ⬝ᵥ (V_ℓ *ᵥ w)) • u_hat.ofLp := by
    rw [← Matrix.mulVec_mulVec w U V_ℓ, Matrix.mulVec_mulVec (V_ℓ *ᵥ w) A U, hAU,
      Matrix.add_mulVec, ← Matrix.mulVec_mulVec (V_ℓ *ᵥ w) U H_hat, hHVw,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  rw [hAu, Matrix.mulVec_smul, Matrix.mulVec_mulVec, add_sub_cancel_left, Matrix.mulVec_smul, hUu,
    smul_zero]

/-- **Ritz vector Galerkin orthogonality (orthonormal basis `Q_hat`)**: if `Q_hatᴴ * Q_hat = 1`
and `Q_hatᴴ * A * Q_hat` admits an ordered Schur partition with wanted block `(V_ℓ, S_ℓ)`, then
`(Q_hat * V_ℓ)` has orthonormal columns and for any eigenpair `(μ, w)` of `S_ℓ`, the Ritz vector
`r := (Q_hat * V_ℓ) *ᵥ w` satisfies `Q_hatᴴ *ᵥ (A *ᵥ r - μ • r) = 0`. -/
theorem ritzResidual_eq_zero_of_isOrderedSchurPartition_orthonormal {m ℓ : ℕ}
    {A : Matrix n n 𝕜} {Q_hat : Matrix n (Fin m) 𝕜} (hQ : Q_hatᴴ * Q_hat = 1)
    {V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜} {V_perp : Matrix (Fin m) (Fin (m - ℓ)) 𝕜}
    {S_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜} {S_ℓperp : Matrix (Fin ℓ) (Fin (m - ℓ)) 𝕜}
    {S_perp : Matrix (Fin (m - ℓ)) (Fin (m - ℓ)) 𝕜}
    (hschur : IsOrderedSchurPartition (Q_hatᴴ * A * Q_hat) V_ℓ V_perp S_ℓ S_ℓperp S_perp)
    {μ : 𝕜} {w : Fin ℓ → 𝕜} (hw : S_ℓ *ᵥ w = μ • w) :
    (Q_hat * V_ℓ)ᴴ * (Q_hat * V_ℓ) = 1 ∧
      Q_hatᴴ *ᵥ (A *ᵥ ((Q_hat * V_ℓ) *ᵥ w) - μ • ((Q_hat * V_ℓ) *ᵥ w)) = 0 := by
  refine ⟨?_, ?_⟩
  · calc (Q_hat * V_ℓ)ᴴ * (Q_hat * V_ℓ)
        = V_ℓᴴ * (Q_hatᴴ * Q_hat) * V_ℓ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQ, Matrix.mul_one, hschur.2.1]
  · calc Q_hatᴴ *ᵥ (A *ᵥ ((Q_hat * V_ℓ) *ᵥ w) - μ • ((Q_hat * V_ℓ) *ᵥ w))
        = (Q_hatᴴ * A * Q_hat) *ᵥ (V_ℓ *ᵥ w) - μ • ((Q_hatᴴ * Q_hat) *ᵥ (V_ℓ *ᵥ w)) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul]; simp only [← Matrix.mulVec_mulVec]
      _ = V_ℓ *ᵥ (S_ℓ *ᵥ w) - μ • (V_ℓ *ᵥ w) := by
            rw [Matrix.mulVec_mulVec, hschur.2.2.2.2.2.2.1, ← Matrix.mulVec_mulVec, hQ,
              Matrix.one_mulVec]
      _ = 0 := by rw [hw, Matrix.mulVec_smul, sub_self]

end RitzValuesAndVectors

end OrderedSchur

/-! ### 2. Krylov–Schur restart compression -/

section Compression

private lemma vecMulVec_star_mul_right {𝕜 n k p : Type*} [Fintype k] [CommRing 𝕜] [StarRing 𝕜]
    (u : n → 𝕜) (c : k → 𝕜) (V : Matrix k p 𝕜) :
    Matrix.vecMulVec u (star c) * V = Matrix.vecMulVec u (star (Vᴴ *ᵥ c)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; ring

private lemma mul_compress_eq {𝕜 n : Type*} [Fintype n] [CommRing 𝕜] [StarRing 𝕜] {m ℓ : ℕ}
    {A : Matrix n n 𝕜} {M : Matrix n (Fin m) 𝕜} {H : Matrix (Fin m) (Fin m) 𝕜}
    {u : EuclideanSpace 𝕜 n} {c : Fin m → 𝕜} {V : Matrix (Fin m) (Fin ℓ) 𝕜}
    {S : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    (hAM : A * M = M * H + Matrix.vecMulVec u.ofLp (star c)) (hHV : H * V = V * S) :
    A * (M * V) = (M * V) * S + Matrix.vecMulVec u.ofLp (star (Vᴴ *ᵥ c)) := by
  rw [← Matrix.mul_assoc A M V, hAM, Matrix.add_mul, Matrix.mul_assoc M H V, hHV,
    ← Matrix.mul_assoc, vecMulVec_star_mul_right]

variable {𝕜 d n : Type*} [RCLike 𝕜] [Fintype n]

/-- **Standard Krylov–Schur restart compression**: given an order-`m` orthonormal Krylov
decomposition `A * Q = Q * G + q_next * cᴴ` and a `V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜` with
orthonormal columns spanning an invariant subspace `G * V_ℓ = V_ℓ * S_ℓ`, the compressed
matrices `(Q * V_ℓ, S_ℓ)` form an order-`ℓ` orthonormal Krylov decomposition with trailing
vector `q_next` and coefficient vector `V_ℓᴴ *ᵥ c`. -/
theorem IsOrthonormalKrylovDecomp.compress {m ℓ : ℕ}
    {A : Matrix n n 𝕜} {Q : Matrix n (Fin m) 𝕜} {G : Matrix (Fin m) (Fin m) 𝕜}
    {q_next : EuclideanSpace 𝕜 n} {c : Fin m → 𝕜}
    (h : IsOrthonormalKrylovDecomp A Q G q_next c)
    {V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜} {S_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    (hV_orth : V_ℓᴴ * V_ℓ = 1) (hGV : G * V_ℓ = V_ℓ * S_ℓ) :
    IsOrthonormalKrylovDecomp A (Q * V_ℓ) S_ℓ q_next (V_ℓᴴ *ᵥ c) := by
  rcases isOrthonormalKrylovDecomp_iff.mp h with ⟨hQ_orth, hAQ, hQq⟩
  refine isOrthonormalKrylovDecomp_iff.mpr ⟨?_, mul_compress_eq hAQ hGV, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q, hQ_orth,
      Matrix.one_mul, hV_orth]
  · rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, hQq, Matrix.mulVec_zero]

/-- **Randomized Krylov–Schur restart compression**: given an `Ω`-orthonormal Krylov
decomposition `A * U = U * H + u_next * cᴴ` with `(Ω * U)ᴴ * (Ω * u_next) = 0`, compressing
along `V_ℓ` satisfying `V_ℓᴴ * V_ℓ = 1` and `H * V_ℓ = V_ℓ * S_ℓ` preserves `Ω`-orthonormality,
the Krylov relation, and `Ω`-orthogonality to `u_next`. -/
theorem compress_sketched [Fintype d] [DecidableEq n] [DecidableEq d] {m ℓ : ℕ}
    {Ω : Matrix d n 𝕜} {A : Matrix n n 𝕜} {U : Matrix n (Fin m) 𝕜}
    {H : Matrix (Fin m) (Fin m) 𝕜} {u_next : EuclideanSpace 𝕜 n} {c : Fin m → 𝕜}
    (hU : IsSketchedOrthonormal Ω U)
    (hAU : A * U = U * H + Matrix.vecMulVec u_next.ofLp (star c))
    (hu_orth : (Ω * U)ᴴ.toEuclideanLin (Ω.toEuclideanLin u_next) = 0)
    {V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜} {S_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    (hV_orth : V_ℓᴴ * V_ℓ = 1) (hHV : H * V_ℓ = V_ℓ * S_ℓ) :
    IsSketchedOrthonormal Ω (U * V_ℓ) ∧
      A * (U * V_ℓ) = (U * V_ℓ) * S_ℓ + Matrix.vecMulVec u_next.ofLp (star (V_ℓᴴ *ᵥ c)) ∧
      (Ω * (U * V_ℓ))ᴴ.toEuclideanLin (Ω.toEuclideanLin u_next) = 0 := by
  refine ⟨?_, mul_compress_eq hAU hHV, ?_⟩
  · rw [isSketchedOrthonormal_iff] at hU ⊢
    rw [show (Ω * (U * V_ℓ))ᴴ * (Ω * (U * V_ℓ)) = V_ℓᴴ * ((Ω * U)ᴴ * (Ω * U)) * V_ℓ by
      simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul], hU, Matrix.mul_one, hV_orth]
  · rw [show (Ω * (U * V_ℓ))ᴴ = V_ℓᴴ * (Ω * U)ᴴ by
      rw [← Matrix.mul_assoc, Matrix.conjTranspose_mul]]
    change (Matrix.toLpLin 2 2 (V_ℓᴴ * (Ω * U)ᴴ)) ((Matrix.toLpLin 2 2 Ω) u_next) = 0
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    change V_ℓᴴ.toEuclideanLin ((Ω * U)ᴴ.toEuclideanLin (Ω.toEuclideanLin u_next)) = 0
    rw [hu_orth, map_zero]

/-- **Similarity-restoring Krylov–Schur restart compression**: given an order-`m`
orthogonal-residual Krylov decomposition `IsOrthKrylovDecomp A U H_hat u_hat c`, any injective
`V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜` with `H_hat * V_ℓ = V_ℓ * S_ℓ` produces an order-`ℓ`
orthogonal-residual Krylov decomposition
`IsOrthKrylovDecomp A (U * V_ℓ) S_ℓ u_hat (V_ℓᴴ *ᵥ c)`. -/
theorem IsOrthKrylovDecomp.compress {m ℓ : ℕ}
    {A : Matrix n n 𝕜} {U : Matrix n (Fin m) 𝕜} {H_hat : Matrix (Fin m) (Fin m) 𝕜}
    {u_hat : EuclideanSpace 𝕜 n} {c : Fin m → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c)
    {V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜} {S_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    (hV_inj : Function.Injective V_ℓ.mulVec) (hHV : H_hat * V_ℓ = V_ℓ * S_ℓ) :
    IsOrthKrylovDecomp A (U * V_ℓ) S_ℓ u_hat (V_ℓᴴ *ᵥ c) := by
  rcases isOrthKrylovDecomp_iff.mp h with ⟨hU_inj, hAU, hUu⟩
  refine isOrthKrylovDecomp_iff.mpr ⟨fun x y hxy ↦ hV_inj (hU_inj (by
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec])), mul_compress_eq hAU hHV, ?_⟩
  rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, hUu, Matrix.mulVec_zero]

/-- **Compressed orthogonal-residual decomposition from an ordered Schur partition**:
applying `IsOrderedSchurPartition H_hat V_ℓ V_⊥ S_ℓ S_ℓ⊥ S_⊥` directly to
`IsOrthKrylovDecomp A U H_hat u_hat c` yields
`IsOrthKrylovDecomp A (U * V_ℓ) S_ℓ u_hat (V_ℓᴴ *ᵥ c)`. -/
theorem IsOrthKrylovDecomp.compress_of_isOrderedSchurPartition {m ℓ : ℕ}
    {A : Matrix n n 𝕜} {U : Matrix n (Fin m) 𝕜} {H_hat : Matrix (Fin m) (Fin m) 𝕜}
    {u_hat : EuclideanSpace 𝕜 n} {c : Fin m → 𝕜}
    (h : IsOrthKrylovDecomp A U H_hat u_hat c)
    {V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜} {V_perp : Matrix (Fin m) (Fin (m - ℓ)) 𝕜}
    {S_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜} {S_ℓperp : Matrix (Fin ℓ) (Fin (m - ℓ)) 𝕜}
    {S_perp : Matrix (Fin (m - ℓ)) (Fin (m - ℓ)) 𝕜}
    (hschur : IsOrderedSchurPartition H_hat V_ℓ V_perp S_ℓ S_ℓperp S_perp) :
    IsOrthKrylovDecomp A (U * V_ℓ) S_ℓ u_hat (V_ℓᴴ *ᵥ c) :=
  h.compress hschur.mulVec_injective hschur.2.2.2.2.2.2.1

end Compression

end Papers.arxiv_2601_10248
