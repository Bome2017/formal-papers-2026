module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma, Srdjan Stefanović, "Additive
   preservers of mutual strong Birkhoff-James orthogonality on finite-dimensional
   $C^\ast$-algebras", arXiv:2605.08096, https://arxiv.org/abs/2605.08096. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma and Srdjan Stefanović,
"Additive preservers of mutual strong Birkhoff-James orthogonality on finite-dimensional
C*-algebras", arXiv:2605.08096 (v1), https://arxiv.org/abs/2605.08096.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2605_08096/README.md.
-/

public import Papers.arxiv_2605_08096.Defs

import PaperLib.LinearAlgebra.Matrix.SingularityPreserver.AdditiveRankOne
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Additive Preservers of Singularity on Block-Diagonal Matrix Algebras

This module formalizes the classification of surjective additive maps preserving singularity in one
direction on finite direct products of matrix algebras over fields of characteristic zero
(`arXiv:2605.08096v1`):

* Finiteness of the set of natural-number shifts `p` making a `2 × 2` block matrix
  `fromBlocks ((p : F) • 1 + A₁₁) A₁₂ A₂₁ A₂₂` singular when `A₂₂` is invertible, proved via the
  Schur complement and characteristic polynomial roots.
* Rank-one nonincreasing behavior of surjective additive singularity preservers on
  `∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) F`, established by diagonalizing the image of a
  rank-at-most-one operator, compressing to the complementary block-diagonal algebra, and applying
  Fošner–Šemrl bounded-subset determinant vanishing.
* Block-permutation structure showing that every surjective additive singularity preserver maps
  each matrix block onto a matrix block of the same dimension.
* Full classification of surjective additive singularity preservers on finite products of matrix
  algebras over characteristic-zero fields, together with the coordinatewise surjective
  decomposition used in the classification of mutual strong Birkhoff--James orthogonality
  preservers.

## Main declarations

* `finite_not_isUnit_fromBlocks_natCast_smul_one_add`,
  `finite_one_le_and_not_isUnit_fromBlocks_natCast_smul_one_add`: finiteness of singular
  natural-number shifts in the top-left block when the bottom-right block is invertible.
* `blockRank_le_one_of_mapsTo_not_isUnit`,
  `blockRank_eq_one_or_eq_zero_of_mapsTo_not_isUnit`: surjective additive singularity
  preservers do not increase rank one.
* `exists_perm_image_piSingle_of_mapsTo_not_isUnit`: surjective additive singularity
  preservers permute the minimal matrix blocks.
* `exists_blockPerm_and_coord_surjective_of_mapsTo_not_isUnit`: coordinatewise decomposition
  into a dimension-preserving block permutation followed by surjective block endomorphisms of
  standard semilinear equivalence or transpose-equivalence form on blocks of size at least `2`.
* `mapsTo_not_isUnit_iff_exists_blockPerm_and_mul_map_mul_or_transpose`: characterization
  of surjective additive singularity preservers on block-diagonal matrix algebras over fields of
  characteristic zero.

## Source correspondence

* Source: Bojan Kuzma and Srdjan Stefanović, *Additive preservers of mutual strong Birkhoff-James
  orthogonality on finite-dimensional $C^*$-algebras*, `arXiv:2605.08096v1`.
* Section 2, Lemma 2.1:
  `finite_not_isUnit_fromBlocks_natCast_smul_one_add`,
  `finite_one_le_and_not_isUnit_fromBlocks_natCast_smul_one_add`.
* Section 2, Lemma 2.2:
  `blockRank_le_one_of_mapsTo_not_isUnit`,
  `blockRank_eq_one_or_eq_zero_of_mapsTo_not_isUnit`.
* Section 2, Lemma 2.3:
  `exists_perm_image_piSingle_of_mapsTo_not_isUnit`.
* Section 1, Theorem 1.4:
  `exists_blockPerm_and_coord_surjective_of_mapsTo_not_isUnit`,
  `mapsTo_not_isUnit_iff_exists_blockPerm_and_mul_map_mul_or_transpose`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_08096

open CStarAlgebra Matrix

/-! ### Singular Shifts of Block Matrices -/

section SingularShifts

/-- Over a field `F` of characteristic zero, if `A₂₂ : Matrix (Fin m₂) (Fin m₂) F` is invertible,
then the block matrix `fromBlocks ((p : F) • 1 + A₁₁) A₁₂ A₂₁ A₂₂` fails to be invertible for at
most finitely many `p : ℕ`. -/
theorem finite_not_isUnit_fromBlocks_natCast_smul_one_add
    {F : Type*} [Field F] [CharZero F] {m₁ m₂ : ℕ}
    (A₁₁ : Matrix (Fin m₁) (Fin m₁) F) (A₁₂ : Matrix (Fin m₁) (Fin m₂) F)
    (A₂₁ : Matrix (Fin m₂) (Fin m₁) F) {A₂₂ : Matrix (Fin m₂) (Fin m₂) F}
    (hA₂₂ : IsUnit A₂₂) :
    {p : ℕ |
      ¬ IsUnit
        (fromBlocks ((p : F) • (1 : Matrix (Fin m₁) (Fin m₁) F) + A₁₁) A₁₂ A₂₁ A₂₂)}.Finite := by
  classical
  let _ : Invertible A₂₂ := hA₂₂.invertible
  let B : Matrix (Fin m₁) (Fin m₁) F := A₁₂ * ⅟A₂₂ * A₂₁ - A₁₁
  have hdet₂₂ : A₂₂.det ≠ 0 := ((isUnit_iff_isUnit_det A₂₂).mp hA₂₂).ne_zero
  have hB_ne : B.charpoly ≠ 0 := (charpoly_monic B).ne_zero
  refine (B.charpoly.roots.toFinset.finite_toSet.preimage Nat.cast_injective.injOn).subset ?_
  intro p hp
  have hdet_eq :
      (fromBlocks ((p : F) • (1 : Matrix (Fin m₁) (Fin m₁) F) + A₁₁) A₁₂ A₂₁ A₂₂).det =
        A₂₂.det * B.charpoly.eval (p : F) := by
    have hschur :=
      det_fromBlocks₂₂ ((p : F) • (1 : Matrix (Fin m₁) (Fin m₁) F) + A₁₁) A₁₂ A₂₁ A₂₂
    have hsub :
        (p : F) • (1 : Matrix (Fin m₁) (Fin m₁) F) + A₁₁ - A₁₂ * ⅟A₂₂ * A₂₁ =
          Matrix.scalar (Fin m₁) (p : F) - B := by
      ext r s
      rw [Matrix.scalar_apply]
      obtain rfl | hrs := eq_or_ne r s
      · simp [B, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
      · simp [B, hrs, sub_eq_add_neg, add_comm]
    rw [hschur, hsub, ← eval_charpoly]
  have hdet0 :
      (fromBlocks ((p : F) • (1 : Matrix (Fin m₁) (Fin m₁) F) + A₁₁) A₁₂ A₂₁ A₂₂).det = 0 := by
    by_contra hne
    exact hp ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  rw [hdet_eq, mul_eq_zero] at hdet0
  have heval0 : B.charpoly.eval (p : F) = 0 := hdet0.resolve_left hdet₂₂
  change (p : F) ∈ (B.charpoly.roots.toFinset : Set F)
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hB_ne]
  exact heval0

/-- Over a field `F` of characteristic zero, if `A₂₂ : Matrix (Fin m₂) (Fin m₂) F` is invertible,
then there are at most finitely many positive integers `p ≥ 1` for which
`fromBlocks ((p : F) • 1 + A₁₁) A₁₂ A₂₁ A₂₂` is singular. -/
theorem finite_one_le_and_not_isUnit_fromBlocks_natCast_smul_one_add
    {F : Type*} [Field F] [CharZero F] {m₁ m₂ : ℕ}
    (A₁₁ : Matrix (Fin m₁) (Fin m₁) F) (A₁₂ : Matrix (Fin m₁) (Fin m₂) F)
    (A₂₁ : Matrix (Fin m₂) (Fin m₁) F) {A₂₂ : Matrix (Fin m₂) (Fin m₂) F}
    (hA₂₂ : IsUnit A₂₂) :
    {p : ℕ |
      1 ≤ p ∧
        ¬ IsUnit
          (fromBlocks ((p : F) • (1 : Matrix (Fin m₁) (Fin m₁) F) + A₁₁) A₁₂ A₂₁ A₂₂)}.Finite :=
  (finite_not_isUnit_fromBlocks_natCast_smul_one_add A₁₁ A₁₂ A₂₁ hA₂₂).subset fun _ hp ↦ hp.2

end SingularShifts

/-! ### Rank-One Nonincreasing Property of Singularity Preservers -/

section RankOnePreservation

private lemma rank_eq_zero_iff_eq_zero {F m n : Type*} [Field F] [Fintype n]
    {M : Matrix m n F} : M.rank = 0 ↔ M = 0 := by
  classical
  refine ⟨fun h0 ↦ ?_, fun hM ↦ by subst hM; simp⟩
  have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
  ext i j
  have hmem : M *ᵥ Pi.single j 1 ∈ LinearMap.range M.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  simpa using congrFun hmem i

private lemma one_le_rank_of_ne_zero {F m n : Type*} [Field F] [Fintype n]
    {M : Matrix m n F} (hM : M ≠ 0) : 1 ≤ M.rank := by
  have hne : M.rank ≠ 0 := mt rank_eq_zero_iff_eq_zero.mp hM
  omega

private lemma rank_sum_le {F m n ι : Type*} [Field F] [Fintype n]
    (s : Finset ι) (f : ι → Matrix m n F) :
    (∑ a ∈ s, f a).rank ≤ ∑ a ∈ s, (f a).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma blockRank_eq_zero_iff {F : Type*} [Field F] {k : ℕ} {n : Fin k → ℕ}
    {A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) F} :
    blockRank A = 0 ↔ A = 0 := by
  rw [blockRank_def, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, rank_eq_zero_iff_eq_zero]
  exact ⟨funext, fun h i ↦ congrFun h i⟩

private lemma blockRank_nsmul_le {F : Type*} [Field F] {k : ℕ} {n : Fin k → ℕ}
    (p : ℕ) (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) F) :
    blockRank (p • A) ≤ blockRank A := by
  rw [blockRank_def, blockRank_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change (p • A i).rank ≤ (A i).rank
  have hnsmul : p • A i = (p : F) • A i := by ext r s; simp
  rw [hnsmul]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨(p : F) • v, by simp⟩

private lemma blockRank_sum_le {F : Type*} [Field F] {k : ℕ} {n : Fin k → ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → ∀ i, Matrix (Fin (n i)) (Fin (n i)) F) :
    blockRank (∑ a ∈ s, f a) ≤ ∑ a ∈ s, blockRank (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (blockRank_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma matrix_eq_sum_row_vecMulVec {F : Type*} [Field F] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) F) :
    M = ∑ a : Fin m, vecMulVec (Pi.single a (1 : F)) (M a) := by
  ext r s
  rw [Matrix.sum_apply, Finset.sum_eq_single r]
  · simp [vecMulVec_apply]
  · exact fun a _ har ↦ by simp [vecMulVec_apply, Pi.single_eq_of_ne har.symm]
  · simp

private lemma pi_matrix_eq_sum_piSingle {R : Type*} [AddCommMonoid R] {k : ℕ} {n : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) :
    A = ∑ i : Fin k, Pi.single i (A i) := by
  ext j r s
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · exact fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm]
  · simp

private lemma exists_isUnit_mul_mul_eq_diagonal_rank {F : Type*} [Field F] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) F) :
    ∃ P Q : Matrix (Fin m) (Fin m) F, IsUnit P ∧ IsUnit Q ∧
      P * M * Q = diagonal (fun j : Fin m ↦ if (j : ℕ) < M.rank then (1 : F) else 0) := by
  let r := M.rank
  have hr : r ≤ m := by simpa [r] using M.rank_le_card_width
  let W := LinearMap.range M.mulVecLin
  have hfinW : Module.finrank F W = r := rfl
  let bW : Module.Basis (Fin r) F W := Module.finBasisOfFinrankEq F W hfinW
  choose u hu using fun a : Fin r ↦ LinearMap.mem_range.mp (bW a).2
  let K := LinearMap.ker M.mulVecLin
  have hfinK : Module.finrank F K = m - r := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    change r + Module.finrank F K = Module.finrank F (Fin m → F) at h
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  let bK : Module.Basis (Fin (m - r)) F K := Module.finBasisOfFinrankEq F K hfinK
  obtain ⟨W', hWW'⟩ := Submodule.exists_isCompl W
  have hfinW' : Module.finrank F W' = m - r := by
    have h := Submodule.finrank_add_eq_of_isCompl hWW'
    change r + Module.finrank F W' = Module.finrank F (Fin m → F) at h
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  let bW' : Module.Basis (Fin (m - r)) F W' := Module.finBasisOfFinrankEq F W' hfinW'
  let e : Fin r ⊕ Fin (m - r) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  let qCol : Fin m → Fin m → F := fun j ↦
    Sum.elim u (fun b ↦ (bK b : Fin m → F)) (e.symm j)
  let pCol : Fin m → Fin m → F := fun j ↦
    Sum.elim (fun a ↦ (bW a : Fin m → F)) (fun b ↦ (bW' b : Fin m → F)) (e.symm j)
  let Q : Matrix (Fin m) (Fin m) F := of fun i j ↦ qCol j i
  let P₀ : Matrix (Fin m) (Fin m) F := of fun i j ↦ pCol j i
  have hQcol : Q.col = qCol := by ext j i; rfl
  have hP₀col : P₀.col = pCol := by ext j i; rfl
  have hQ_li : LinearIndependent F Q.col := by
    rw [hQcol, Fintype.linearIndependent_iff]
    intro c hc j
    have hsplit :
        (∑ a : Fin r, c (e (Sum.inl a)) • u a) +
          (∑ b : Fin (m - r), c (e (Sum.inr b)) • (bK b : Fin m → F)) = 0 := by
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type] at hc
      simpa [qCol] using hc
    have himg := congrArg M.mulVecLin hsplit
    rw [map_add, map_zero, map_sum, map_sum] at himg
    have hker0 :
        (∑ b : Fin (m - r), M.mulVecLin (c (e (Sum.inr b)) • (bK b : Fin m → F))) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [map_smul, LinearMap.mem_ker.mp (bK b).2, smul_zero]
    rw [hker0, add_zero] at himg
    have hbW_sum : (∑ a : Fin r, c (e (Sum.inl a)) • bW a) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      simpa [map_smul, hu] using himg
    have hc_inl : ∀ a : Fin r, c (e (Sum.inl a)) = 0 :=
      Fintype.linearIndependent_iff.mp bW.linearIndependent _ hbW_sum
    have hsum_inl0 : (∑ a : Fin r, c (e (Sum.inl a)) • u a) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by rw [hc_inl a, zero_smul]
    rw [hsum_inl0, zero_add] at hsplit
    have hbK_sum : (∑ b : Fin (m - r), c (e (Sum.inr b)) • bK b) = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum] using hsplit
    have hc_inr : ∀ b : Fin (m - r), c (e (Sum.inr b)) = 0 :=
      Fintype.linearIndependent_iff.mp bK.linearIndependent _ hbK_sum
    obtain ⟨s, rfl⟩ := e.surjective j
    rcases s with a | b
    · exact hc_inl a
    · exact hc_inr b
  have hP₀_li : LinearIndependent F P₀.col := by
    rw [hP₀col, Fintype.linearIndependent_iff]
    intro c hc j
    have hsplit :
        (∑ a : Fin r, c (e (Sum.inl a)) • (bW a : Fin m → F)) +
          (∑ b : Fin (m - r), c (e (Sum.inr b)) • (bW' b : Fin m → F)) = 0 := by
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type] at hc
      simpa [pCol] using hc
    have hmemW : (∑ a : Fin r, c (e (Sum.inl a)) • (bW a : Fin m → F)) ∈ W :=
      Submodule.sum_mem W fun a _ ↦ Submodule.smul_mem W _ (bW a).2
    have hmemW' : (∑ a : Fin r, c (e (Sum.inl a)) • (bW a : Fin m → F)) ∈ W' := by
      rw [eq_neg_of_add_eq_zero_left hsplit]
      exact neg_mem (Submodule.sum_mem W' fun b _ ↦ Submodule.smul_mem W' _ (bW' b).2)
    have hW0 : (∑ a : Fin r, c (e (Sum.inl a)) • (bW a : Fin m → F)) = 0 :=
      (Submodule.mem_bot F).mp (hWW'.disjoint.le_bot ⟨hmemW, hmemW'⟩)
    have hW'0 : (∑ b : Fin (m - r), c (e (Sum.inr b)) • (bW' b : Fin m → F)) = 0 := by
      rwa [hW0, zero_add] at hsplit
    have hc_inl : ∀ a : Fin r, c (e (Sum.inl a)) = 0 :=
      Fintype.linearIndependent_iff.mp bW.linearIndependent _
        (Subtype.ext (by simpa [Submodule.coe_sum] using hW0))
    have hc_inr : ∀ b : Fin (m - r), c (e (Sum.inr b)) = 0 :=
      Fintype.linearIndependent_iff.mp bW'.linearIndependent _
        (Subtype.ext (by simpa [Submodule.coe_sum] using hW'0))
    obtain ⟨s, rfl⟩ := e.surjective j
    rcases s with a | b
    · exact hc_inl a
    · exact hc_inr b
  have hQ_unit : IsUnit Q := linearIndependent_col_iff_isUnit.mp hQ_li
  have hP₀_unit : IsUnit P₀ := linearIndependent_col_iff_isUnit.mp hP₀_li
  have hMQ :
      M * Q = P₀ * diagonal (fun j : Fin m ↦ if (j : ℕ) < r then (1 : F) else 0) := by
    ext i j
    rw [mul_diagonal]
    have hcol : (M * Q) i j = (M.mulVecLin (qCol j)) i := by
      simp [Q, Matrix.mul_apply, mulVec, dotProduct]
    rw [hcol]
    obtain ⟨s, hs⟩ := e.surjective j
    subst hs
    rcases s with a | b
    · have hj_lt : (e (Sum.inl a) : ℕ) < r := by simp [e]
      simp only [qCol, pCol, P₀, of_apply, Equiv.symm_apply_apply, Sum.elim_inl, hu a, hj_lt,
        ↓reduceIte, mul_one]
    · have hj_not_lt : ¬ (e (Sum.inr b) : ℕ) < r := by
        simp [e]
      have hk0 : M.mulVecLin (bK b : Fin m → F) = 0 := LinearMap.mem_ker.mp (bK b).2
      simp only [qCol, Equiv.symm_apply_apply, Sum.elim_inr, hk0, Pi.zero_apply, hj_not_lt,
        ↓reduceIte, mul_zero]
  have hP_inv_unit : IsUnit P₀⁻¹ :=
    (isUnit_iff_isUnit_det _).mpr
      (isUnit_nonsing_inv_det P₀ ((isUnit_iff_isUnit_det P₀).mp hP₀_unit))
  refine ⟨P₀⁻¹, Q, hP_inv_unit, hQ_unit, ?_⟩
  rw [Matrix.mul_assoc, hMQ, ← Matrix.mul_assoc,
    nonsing_inv_mul P₀ ((isUnit_iff_isUnit_det P₀).mp hP₀_unit), Matrix.one_mul]

private lemma det_blockDiagonal'_eq_prod {R : Type*} [CommRing R] {k : ℕ} {m : Fin k → ℕ}
    (B : ∀ i : Fin k, Matrix (Fin (m i)) (Fin (m i)) R) :
    (blockDiagonal' B).det = ∏ i : Fin k, (B i).det := by
  rw [(blockTriangular_blockDiagonal' B).det_fintype]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let e : {x : Σ j : Fin k, Fin (m j) // x.1 = i} ≃ Fin (m i) :=
    { toFun := fun ⟨⟨j, r⟩, hj⟩ ↦ hj ▸ r
      invFun := fun r ↦ ⟨⟨i, r⟩, rfl⟩
      left_inv := fun ⟨⟨j, r⟩, hj⟩ ↦ by subst hj; rfl
      right_inv := fun r ↦ rfl }
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext r s
  simp [e, toSquareBlock_def]

private lemma det_blockDiagonal'_eq_zero_iff_not_isUnit {F : Type*} [Field F] {k : ℕ}
    {m : Fin k → ℕ} {B : ∀ i : Fin k, Matrix (Fin (m i)) (Fin (m i)) F} :
    (blockDiagonal' B).det = 0 ↔ ¬ IsUnit B := by
  rw [det_blockDiagonal'_eq_prod, Finset.prod_eq_zero_iff,
    not_isUnit_pi_matrix_iff_exists_det_eq_zero]
  simp

private lemma not_isUnit_compression_of_blockRank_le
    {F : Type*} [Field F] [CharZero F] {k : ℕ} {n r : Fin k → ℕ}
    (hr : ∀ i : Fin k, r i ≤ n i)
    {Ψ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) F) →+ (∀ i, Matrix (Fin (n i)) (Fin (n i)) F)}
    (hsing : ∀ x, ¬ IsUnit x → ¬ IsUnit (Ψ x))
    {R : ∀ i, Matrix (Fin (n i)) (Fin (n i)) F} (hR : blockRank R ≤ 1)
    (hΨR : ∀ i : Fin k,
      Ψ R i = diagonal (fun j : Fin (n i) ↦ if (j : ℕ) < r i then (1 : F) else 0))
    (hN2 : 2 ≤ ∑ i : Fin k, n i)
    {X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) F}
    (hX : blockRank X ≤ (∑ i : Fin k, n i) - 2) :
    let m : Fin k → ℕ := fun i ↦ n i - r i
    let emb : ∀ i : Fin k, Fin (m i) → Fin (n i) :=
      fun i a ↦ finCongr (Nat.add_sub_of_le (hr i)) (finSumFinEquiv (Sum.inr a))
    ¬ IsUnit (fun i : Fin k ↦ (Ψ X i).submatrix (emb i) (emb i)) := by
  intro m emb hU
  have hU_coord : ∀ i : Fin k, IsUnit ((Ψ X i).submatrix (emb i) (emb i)) :=
    isUnit_pi_matrix_iff.mp hU
  let bad : Fin k → Set ℕ := fun i ↦ {p : ℕ | ¬ IsUnit (Ψ (p • R + X) i)}
  have hbad_fin : ∀ i : Fin k, (bad i).Finite := by
    intro i
    let e : Fin (r i) ⊕ Fin (m i) ≃ Fin (n i) :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (hr i)))
    let M' : Matrix (Fin (r i) ⊕ Fin (m i)) (Fin (r i) ⊕ Fin (m i)) F :=
      (Ψ X i).submatrix e e
    have h22 : M'.toBlocks₂₂ = (Ψ X i).submatrix (emb i) (emb i) := by
      ext a b
      rfl
    have hunit22 : IsUnit M'.toBlocks₂₂ := h22 ▸ hU_coord i
    refine (finite_not_isUnit_fromBlocks_natCast_smul_one_add
      M'.toBlocks₁₁ M'.toBlocks₁₂ M'.toBlocks₂₁ hunit22).subset ?_
    intro p hp hfb
    apply hp
    have hreind :
        (Ψ (p • R + X) i).submatrix e e =
          fromBlocks ((p : F) • (1 : Matrix (Fin (r i)) (Fin (r i)) F) + M'.toBlocks₁₁)
            M'.toBlocks₁₂ M'.toBlocks₂₁ M'.toBlocks₂₂ := by
      have hval : Ψ (p • R + X) i = (p : F) • Ψ R i + Ψ X i := by
        have hnsmul : p • Ψ R i = (p : F) • Ψ R i := by ext r₀ s₀; simp
        rw [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, hnsmul]
      have hdiag :
          (Ψ R i).submatrix e e =
            fromBlocks (1 : Matrix (Fin (r i)) (Fin (r i)) F) 0 0
              (0 : Matrix (Fin (m i)) (Fin (m i)) F) := by
        rw [hΨR i]
        ext (a | a) (b | b)
        · obtain rfl | hab := eq_or_ne a b
          · simp [e]
          · have he_ne : e (Sum.inl a) ≠ e (Sum.inl b) := fun h ↦
              hab (Sum.inl.inj (e.injective h))
            simp [hab, he_ne]
        · have he_ne : e (Sum.inl a) ≠ e (Sum.inr b) := fun h ↦
            Sum.inl_ne_inr (e.injective h)
          simp [he_ne]
        · have he_ne : e (Sum.inr a) ≠ e (Sum.inl b) := fun h ↦
            Sum.inr_ne_inl (e.injective h)
          simp [he_ne]
        · have hnot_lt : ¬ (e (Sum.inr a) : ℕ) < r i := by simp [e]
          obtain rfl | hab := eq_or_ne a b
          · simp [hnot_lt]
          · have he_ne : e (Sum.inr a) ≠ e (Sum.inr b) := fun h ↦
              hab (Sum.inr.inj (e.injective h))
            simp [he_ne]
      have hsub_lin :
          ((p : F) • Ψ R i + Ψ X i).submatrix e e =
            (p : F) • (Ψ R i).submatrix e e + M' := by
        ext x y
        rfl
      rw [hval, hsub_lin, hdiag, ← M'.fromBlocks_toBlocks, fromBlocks_smul, smul_zero,
        fromBlocks_add]
      simp
    have hfb_e : IsUnit ((Ψ (p • R + X) i).submatrix e e) := hreind ▸ hfb
    have hback := hfb_e.map (reindexRingEquiv F e)
    simpa [reindexRingEquiv, reindex_apply] using hback
  have hfin_union : (⋃ i : Fin k, bad i).Finite := Set.finite_iUnion hbad_fin
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p ∉ ⋃ i : Fin k, bad i := by
    by_contra! hall
    exact Set.infinite_univ (hfin_union.subset fun p _ ↦ hall p)
  have hp_unit : IsUnit (Ψ (p • R + X)) := by
    rw [isUnit_pi_matrix_iff]
    intro i
    by_contra hni
    exact hp (Set.mem_iUnion.mpr ⟨i, hni⟩)
  have hnot_unit : ¬ IsUnit (p • R + X) := by
    rw [isUnit_pi_matrix_iff_blockRank_eq_sum]
    have hrk : blockRank (p • R + X) ≤ (∑ i : Fin k, n i) - 1 := by
      have h1 := blockRank_add_le (p • R) X
      have h2 := blockRank_nsmul_le p R
      omega
    omega
  exact hsing (p • R + X) hnot_unit hp_unit

/-- Over a field `F` of characteristic zero, every surjective additive homomorphism `Φ` on
`∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) F` that maps singular elements to singular elements
maps elements of `blockRank` at most `1` to elements of `blockRank` at most `1`. -/
theorem blockRank_le_one_of_mapsTo_not_isUnit
    {F : Type*} [Field F] [CharZero F] {k : ℕ} {n : Fin k → ℕ}
    {Φ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) F) →+ (∀ i, Matrix (Fin (n i)) (Fin (n i)) F)}
    (hsurj : Function.Surjective Φ) (hsing : ∀ x, ¬ IsUnit x → ¬ IsUnit (Φ x))
    {R : ∀ i, Matrix (Fin (n i)) (Fin (n i)) F} (hR : blockRank R ≤ 1) :
    blockRank (Φ R) ≤ 1 := by
  by_contra hgt
  let ℓ := blockRank (Φ R)
  let N := ∑ i : Fin k, n i
  have h2ℓ : 2 ≤ ℓ := by omega
  have hr_le : ∀ i : Fin k, ((Φ R) i).rank ≤ n i := fun i ↦ ((Φ R) i).rank_le_width
  have hℓ_le_N : ℓ ≤ N := by
    dsimp only [ℓ, N]
    rw [blockRank_def]
    exact Finset.sum_le_sum fun i _ ↦ hr_le i
  have hN2 : 2 ≤ N := le_trans h2ℓ hℓ_le_N
  have hR_sing : ¬ IsUnit R := by
    rw [isUnit_pi_matrix_iff_blockRank_eq_sum]
    change blockRank R ≠ N
    omega
  have hΦR_sing : ¬ IsUnit (Φ R) := hsing R hR_sing
  have hℓ_ne_N : ℓ ≠ N := by
    rwa [isUnit_pi_matrix_iff_blockRank_eq_sum] at hΦR_sing
  have hℓ_lt_N : ℓ < N := lt_of_le_of_ne hℓ_le_N hℓ_ne_N
  let r : Fin k → ℕ := fun i ↦ ((Φ R) i).rank
  let m : Fin k → ℕ := fun i ↦ n i - r i
  choose P Q hP hQ hPQ using fun i : Fin k ↦ exists_isUnit_mul_mul_eq_diagonal_rank ((Φ R) i)
  let Ψ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) F) →+ (∀ i, Matrix (Fin (n i)) (Fin (n i)) F) :=
    { toFun := fun x i ↦ P i * Φ x i * Q i
      map_zero' := by ext i a b; simp
      map_add' := fun x y ↦ by
        ext i a b
        simp [mul_add, add_mul] }
  have hΨ_surj : Function.Surjective Ψ := by
    intro y
    obtain ⟨x, hx⟩ := hsurj fun i ↦ (P i)⁻¹ * y i * (Q i)⁻¹
    refine ⟨x, funext fun i ↦ ?_⟩
    have hPi := (isUnit_iff_isUnit_det (P i)).mp (hP i)
    have hQi := (isUnit_iff_isUnit_det (Q i)).mp (hQ i)
    change P i * Φ x i * Q i = y i
    rw [congrFun hx i]
    calc P i * ((P i)⁻¹ * y i * (Q i)⁻¹) * Q i
        = (P i * (P i)⁻¹) * y i * ((Q i)⁻¹ * Q i) := by simp only [Matrix.mul_assoc]
      _ = y i := by rw [mul_nonsing_inv _ hPi, nonsing_inv_mul _ hQi, one_mul, mul_one]
  have hΨ_sing : ∀ x, ¬ IsUnit x → ¬ IsUnit (Ψ x) := by
    intro x hx hΨx
    apply hsing x hx
    rw [isUnit_pi_matrix_iff] at hΨx ⊢
    intro i
    have hdetP := (isUnit_iff_isUnit_det (P i)).mp (hP i)
    have hdetQ := (isUnit_iff_isUnit_det (Q i)).mp (hQ i)
    have hdetΨ := (isUnit_iff_isUnit_det (Ψ x i)).mp (hΨx i)
    change IsUnit (P i * Φ x i * Q i).det at hdetΨ
    rw [det_mul, det_mul] at hdetΨ
    have hdetΦ : IsUnit (Φ x i).det := by
      have h1 : IsUnit (P i * Φ x i).det := by
        rw [det_mul]
        exact isUnit_of_mul_isUnit_left hdetΨ
      rw [det_mul] at h1
      exact isUnit_of_mul_isUnit_right h1
    exact (isUnit_iff_isUnit_det _).mpr hdetΦ
  let emb : ∀ i : Fin k, Fin (m i) → Fin (n i) :=
    fun i a ↦ finCongr (Nat.add_sub_of_le (hr_le i)) (finSumFinEquiv (Sum.inr a))
  let comp : (∀ i, Matrix (Fin (n i)) (Fin (n i)) F) →+ (∀ i, Matrix (Fin (m i)) (Fin (m i)) F) :=
    { toFun := fun B i ↦ (B i).submatrix (emb i) (emb i)
      map_zero' := by ext i a b; simp
      map_add' := fun B₁ B₂ ↦ by ext i a b; simp }
  let Idx := Σ i : Fin k, Fin (m i)
  have hcard_Idx : Fintype.card Idx = N - ℓ := by
    have hsum_m : (∑ i : Fin k, m i) + ℓ = N := by
      dsimp only [m, ℓ, N]
      rw [blockRank_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hr_le i)
    have hcard : Fintype.card Idx = ∑ i : Fin k, m i := by
      simp [Idx, m]
    omega
  have hIdx_pos : 0 < Fintype.card Idx := by omega
  have : Nonempty Idx := Fintype.card_pos_iff.mp hIdx_pos
  let H : (∀ i, Matrix (Fin (n i)) (Fin (n i)) F) →+ Matrix Idx Idx F :=
    (blockDiagonal'AddMonoidHom (fun i ↦ Fin (m i)) (fun i ↦ Fin (m i)) F).comp
      (comp.comp Ψ)
  have hH_det_zero : ∀ X, blockRank X ≤ N - 2 → (H X).det = 0 := by
    intro X hX
    change (blockDiagonal' (comp (Ψ X))).det = 0
    rw [det_blockDiagonal'_eq_zero_iff_not_isUnit]
    exact not_isUnit_compression_of_blockRank_le hr_le hΨ_sing hR hPQ hN2 hX
  obtain ⟨T, hΨT⟩ := hΨ_surj 1
  let ι := Σ i : Fin k, Fin (n i)
  let G : ι → ∀ i, Matrix (Fin (n i)) (Fin (n i)) F :=
    fun p ↦ Pi.single p.1 (vecMulVec (Pi.single p.2 (1 : F)) (T p.1 p.2))
  have hG_rank : ∀ p : ι, blockRank (G p) ≤ 1 := fun p ↦ by
    dsimp only [G]
    rw [blockRank_piSingle]
    exact rank_vecMulVec_le _ _
  have hG_sum : (∑ p : ι, G p) = T := by
    have hblock : ∀ i : Fin k,
        (∑ a : Fin (n i), Pi.single i (vecMulVec (Pi.single a (1 : F)) (T i a)) :
          ∀ j, Matrix (Fin (n j)) (Fin (n j)) F) = Pi.single i (T i) := by
      intro i
      conv_rhs => rw [matrix_eq_sum_row_vecMulVec (T i)]
      ext j r₀ s₀
      by_cases hji : j = i
      · subst hji; simp [Matrix.sum_apply]
      · simp [Pi.single_eq_of_ne (M := fun l ↦ Matrix (Fin (n l)) (Fin (n l)) F) hji]
    calc (∑ p : ι, G p)
        = ∑ i : Fin k, ∑ a : Fin (n i), G ⟨i, a⟩ := Fintype.sum_sigma G
      _ = ∑ i : Fin k, Pi.single i (T i) := Finset.sum_congr rfl fun i _ ↦ hblock i
      _ = T := (pi_matrix_eq_sum_piSingle T).symm
  have hdet_T : (H T).det = 0 := by
    rw [← hG_sum, map_sum]
    refine det_sum_subset_eq_zero_of_card_le (fun p ↦ H (G p)) Finset.univ ?_
    intro s _ _ hs_card
    rw [← map_sum]
    apply hH_det_zero
    calc blockRank (∑ p ∈ s, G p)
        ≤ ∑ p ∈ s, blockRank (G p) := blockRank_sum_le s G
      _ ≤ ∑ _p ∈ s, 1 := Finset.sum_le_sum fun p _ ↦ hG_rank p
      _ = s.card := by simp
      _ ≤ Fintype.card Idx := hs_card
      _ ≤ N - 2 := by omega
  have hH_T_one : H T = 1 := by
    change blockDiagonal' (comp (Ψ T)) = 1
    rw [hΨT]
    have hcomp1 : comp 1 = 1 := by
      ext i a b
      have hinj : Function.Injective (emb i) :=
        (finCongr (Nat.add_sub_of_le (hr_le i))).injective.comp
          (finSumFinEquiv.injective.comp Sum.inr_injective)
      change (1 : Matrix (Fin (n i)) (Fin (n i)) F).submatrix (emb i) (emb i) a b =
        (1 : Matrix (Fin (m i)) (Fin (m i)) F) a b
      rw [submatrix_one _ hinj]
    rw [hcomp1, blockDiagonal'_one]
  rw [hH_T_one, det_one] at hdet_T
  exact one_ne_zero hdet_T

/-- Over a field `F` of characteristic zero, every surjective additive homomorphism `Φ` on
`∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) F` that preserves singularity maps each rank-one
element either to a rank-one element or to `0`. -/
theorem blockRank_eq_one_or_eq_zero_of_mapsTo_not_isUnit
    {F : Type*} [Field F] [CharZero F] {k : ℕ} {n : Fin k → ℕ}
    {Φ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) F) →+ (∀ i, Matrix (Fin (n i)) (Fin (n i)) F)}
    (hsurj : Function.Surjective Φ) (hsing : ∀ x, ¬ IsUnit x → ¬ IsUnit (Φ x))
    {R : ∀ i, Matrix (Fin (n i)) (Fin (n i)) F} (hR : blockRank R = 1) :
    blockRank (Φ R) = 1 ∨ Φ R = 0 := by
  have hle := blockRank_le_one_of_mapsTo_not_isUnit hsurj hsing hR.le
  rcases Nat.eq_zero_or_pos (blockRank (Φ R)) with h0 | hpos
  · exact Or.inr (blockRank_eq_zero_iff.mp h0)
  · exact Or.inl (by omega)

end RankOnePreservation

/-! ### Block Permutation Structure -/

section BlockPermutation

private lemma mem_range_piSingle_iff {R : Type*} [Zero R] {k : ℕ} {n : Fin k → ℕ}
    {j : Fin k} {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R} :
    B ∈ Set.range (Pi.single j) ↔ ∀ l ≠ j, B l = 0 := by
  refine ⟨?_, fun h ↦ ⟨B j, ?_⟩⟩
  · rintro ⟨M, rfl⟩ l hlj
    exact Pi.single_eq_of_ne (M := fun i ↦ Matrix (Fin (n i)) (Fin (n i)) R) hlj M
  · ext l r s
    by_cases hlj : l = j
    · subst hlj; simp
    · simp [Pi.single_eq_of_ne (M := fun i ↦ Matrix (Fin (n i)) (Fin (n i)) R) hlj, h l hlj]

private lemma exists_mem_range_piSingle_of_blockRank_eq_one {F : Type*} [Field F] {k : ℕ}
    {n : Fin k → ℕ} {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) F} (hB : blockRank B = 1) :
    ∃ j : Fin k, B ∈ Set.range (Pi.single j) := by
  have hne0 : B ≠ 0 := by
    intro h0
    rw [h0, blockRank_zero] at hB
    exact zero_ne_one hB
  obtain ⟨j, hj⟩ : ∃ j : Fin k, B j ≠ 0 := by
    by_contra! hall
    exact hne0 (funext hall)
  refine ⟨j, mem_range_piSingle_iff.mpr fun l hlj ↦ ?_⟩
  by_contra hBl
  have h1j : 1 ≤ (B j).rank := one_le_rank_of_ne_zero hj
  have h1l : 1 ≤ (B l).rank := one_le_rank_of_ne_zero hBl
  have h2 : 2 ≤ blockRank B := by
    rw [blockRank_def]
    have hadd := Finset.add_le_sum (s := Finset.univ) (f := fun m : Fin k ↦ (B m).rank)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j) (Finset.mem_univ l) hlj.symm
    omega
  omega

private lemma mem_range_piSingle_of_add_blockRank_le_one {F : Type*} [Field F] {k : ℕ}
    {n : Fin k → ℕ} {j : Fin k} {U V : ∀ i, Matrix (Fin (n i)) (Fin (n i)) F}
    (hU : U ∈ Set.range (Pi.single j)) (hU0 : U ≠ 0) (hV : blockRank V ≤ 1)
    (hUV : blockRank (U + V) ≤ 1) :
    V ∈ Set.range (Pi.single j) := by
  by_cases hV0 : V = 0
  · subst hV0
    exact ⟨0, Pi.single_zero j⟩
  · have hV1 : blockRank V = 1 := by
      have hne : blockRank V ≠ 0 := mt blockRank_eq_zero_iff.mp hV0
      omega
    obtain ⟨l, hl⟩ := exists_mem_range_piSingle_of_blockRank_eq_one hV1
    by_cases hlj : l = j
    · rwa [← hlj]
    · exfalso
      have hUj : U j ≠ 0 := by
        intro h0
        apply hU0
        ext m r s
        by_cases hmj : m = j
        · subst hmj; simp [h0]
        · simp [mem_range_piSingle_iff.mp hU m hmj]
      have hVl : V l ≠ 0 := by
        intro h0
        apply hV0
        ext m r s
        by_cases hml : m = l
        · subst hml; simp [h0]
        · simp [mem_range_piSingle_iff.mp hl m hml]
      have hUVj : (U + V) j ≠ 0 := by
        simpa [mem_range_piSingle_iff.mp hl j (Ne.symm hlj)] using hUj
      have hUVl : (U + V) l ≠ 0 := by
        simpa [mem_range_piSingle_iff.mp hU l hlj] using hVl
      have h2 : 2 ≤ blockRank (U + V) := by
        rw [blockRank_def]
        have h1j := one_le_rank_of_ne_zero hUVj
        have h1l := one_le_rank_of_ne_zero hUVl
        have hadd := Finset.add_le_sum (s := Finset.univ)
          (f := fun m : Fin k ↦ ((U + V) m).rank)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j) (Finset.mem_univ l) (Ne.symm hlj)
        omega
      omega

private lemma exists_vecMulVec_map_piSingle_ne_zero
    {F : Type*} [Field F] {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)]
    {Φ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) F) →+ (∀ i, Matrix (Fin (n i)) (Fin (n i)) F)}
    (hsurj : Function.Surjective Φ) (hsing : ∀ x, ¬ IsUnit x → ¬ IsUnit (Φ x)) (i : Fin k) :
    ∃ x y : Fin (n i) → F, Φ (Pi.single i (vecMulVec x y)) ≠ 0 := by
  by_contra! hall0
  have hsingle0 : ∀ M : Matrix (Fin (n i)) (Fin (n i)) F, Φ (Pi.single i M) = 0 := by
    intro M
    rw [matrix_eq_sum_row_vecMulVec M]
    have hsum :
        (Pi.single i (∑ a : Fin (n i), vecMulVec (Pi.single a (1 : F)) (M a)) :
          ∀ j, Matrix (Fin (n j)) (Fin (n j)) F) =
          ∑ a : Fin (n i), Pi.single i (vecMulVec (Pi.single a (1 : F)) (M a)) := by
      ext j r s
      by_cases hji : j = i
      · subst hji; simp [Matrix.sum_apply]
      · simp [Pi.single_eq_of_ne hji]
    rw [hsum, map_sum]
    exact Finset.sum_eq_zero fun a _ ↦ hall0 _ _
  obtain ⟨T, hΦT⟩ := hsurj 1
  let T' : ∀ j, Matrix (Fin (n j)) (Fin (n j)) F := T - Pi.single i (T i)
  have hT'_sing : ¬ IsUnit T' := by
    rw [isUnit_pi_matrix_iff]
    intro hU
    have hUi := hU i
    have hT'i : T' i = 0 := by simp [T']
    rw [hT'i] at hUi
    let r₀ : Fin (n i) := ⟨0, NeZero.pos (n i)⟩
    obtain ⟨u, hu⟩ := hUi
    have h01 : (0 : F) = 1 := by
      have hmul := u.val_inv
      rw [hu] at hmul
      simpa using congrFun (congrFun hmul r₀) r₀
    exact zero_ne_one h01
  have hΦT' : Φ T' = 1 := by
    dsimp only [T']
    rw [map_sub, hΦT, hsingle0 (T i), sub_zero]
  exact hsing T' hT'_sing (hΦT' ▸ isUnit_one)

/-- Over a field `F` of characteristic zero, every surjective additive homomorphism `Φ` on
`∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) F` (with each `n i ≠ 0`) that preserves singularity
permutes the minimal block summands: there exists `f : Equiv.Perm (Fin k)` such that
`Φ '' Set.range (Pi.single i) = Set.range (Pi.single (f i))` for every `i : Fin k`. -/
theorem exists_perm_image_piSingle_of_mapsTo_not_isUnit
    {F : Type*} [Field F] [CharZero F] {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)]
    {Φ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) F) →+ (∀ i, Matrix (Fin (n i)) (Fin (n i)) F)}
    (hsurj : Function.Surjective Φ) (hsing : ∀ x, ¬ IsUnit x → ¬ IsUnit (Φ x)) :
    ∃ f : Equiv.Perm (Fin k), ∀ i : Fin k,
      Φ '' Set.range (Pi.single i) = Set.range (Pi.single (f i)) := by
  have hrank1 : ∀ {R : ∀ i, Matrix (Fin (n i)) (Fin (n i)) F},
      blockRank R ≤ 1 → blockRank (Φ R) ≤ 1 :=
    fun hR ↦ blockRank_le_one_of_mapsTo_not_isUnit hsurj hsing hR
  have hex_block : ∀ i : Fin k, ∃ j : Fin k,
      Φ '' Set.range (Pi.single i) ⊆ Set.range (Pi.single j) := by
    intro i
    obtain ⟨x₀, y₀, hxy₀⟩ := exists_vecMulVec_map_piSingle_ne_zero hsurj hsing i
    let ψ : Matrix (Fin (n i)) (Fin (n i)) F →+ ∀ l, Matrix (Fin (n l)) (Fin (n l)) F :=
      { toFun := fun M ↦ Φ (Pi.single i M)
        map_zero' := by simp
        map_add' := fun M₁ M₂ ↦ by
          rw [Pi.single_add (f := fun l ↦ Matrix (Fin (n l)) (Fin (n l)) F), map_add] }
    have hψ_rk : ∀ u v : Fin (n i) → F, blockRank (ψ (vecMulVec u v)) ≤ 1 := fun u v ↦
      hrank1 (by rw [blockRank_piSingle]; exact rank_vecMulVec_le u v)
    have hψ_xy₀_1 : blockRank (ψ (vecMulVec x₀ y₀)) = 1 := by
      have hle := hψ_rk x₀ y₀
      have hne : blockRank (ψ (vecMulVec x₀ y₀)) ≠ 0 := mt blockRank_eq_zero_iff.mp hxy₀
      omega
    obtain ⟨j, hj₀⟩ := exists_mem_range_piSingle_of_blockRank_eq_one hψ_xy₀_1
    have hxw : ∀ w : Fin (n i) → F, ψ (vecMulVec x₀ w) ∈ Set.range (Pi.single j) := fun w ↦ by
      refine mem_range_piSingle_of_add_blockRank_le_one hj₀ hxy₀ (hψ_rk x₀ w) ?_
      rw [← map_add, ← vecMulVec_add]
      exact hψ_rk x₀ (y₀ + w)
    have hzy : ∀ z : Fin (n i) → F, ψ (vecMulVec z y₀) ∈ Set.range (Pi.single j) := fun z ↦ by
      refine mem_range_piSingle_of_add_blockRank_le_one hj₀ hxy₀ (hψ_rk z y₀) ?_
      rw [← map_add, ← add_vecMulVec]
      exact hψ_rk (x₀ + z) y₀
    have hzw : ∀ z w : Fin (n i) → F, ψ (vecMulVec z w) ∈ Set.range (Pi.single j) := by
      intro z w
      by_cases hxw0 : ψ (vecMulVec x₀ w) ≠ 0
      · refine mem_range_piSingle_of_add_blockRank_le_one (hxw w) hxw0 (hψ_rk z w) ?_
        rw [← map_add, ← add_vecMulVec]
        exact hψ_rk (x₀ + z) w
      · push Not at hxw0
        by_cases hzy0 : ψ (vecMulVec z y₀) ≠ 0
        · refine mem_range_piSingle_of_add_blockRank_le_one (hzy z) hzy0 (hψ_rk z w) ?_
          rw [← map_add, ← vecMulVec_add]
          exact hψ_rk z (y₀ + w)
        · push Not at hzy0
          refine mem_range_piSingle_of_add_blockRank_le_one hj₀ hxy₀ (hψ_rk z w) ?_
          have hsum_eq :
              ψ (vecMulVec (x₀ + z) (y₀ + w)) = ψ (vecMulVec x₀ y₀) + ψ (vecMulVec z w) := by
            have hbilin :
                vecMulVec (x₀ + z) (y₀ + w) =
                  vecMulVec x₀ y₀ + vecMulVec x₀ w + (vecMulVec z y₀ + vecMulVec z w) := by
              rw [add_vecMulVec, vecMulVec_add, vecMulVec_add]
            rw [hbilin, map_add, map_add, map_add, hxw0, hzy0, add_zero, zero_add]
          rw [← hsum_eq]
          exact hψ_rk (x₀ + z) (y₀ + w)
    refine ⟨j, ?_⟩
    rintro _ ⟨_, ⟨M, rfl⟩, rfl⟩
    change ψ M ∈ Set.range (Pi.single j)
    rw [matrix_eq_sum_row_vecMulVec M, map_sum, mem_range_piSingle_iff]
    intro l hlj
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun a _ ↦
      mem_range_piSingle_iff.mp (hzw (Pi.single a 1) (M a)) l hlj
  choose f hf using hex_block
  have hf_zero : ∀ (i l : Fin k) (M : Matrix (Fin (n i)) (Fin (n i)) F),
      l ≠ f i → Φ (Pi.single i M) l = 0 := fun i l M hl ↦
    mem_range_piSingle_iff.mp (hf i ⟨Pi.single i M, ⟨M, rfl⟩, rfl⟩) l hl
  have hf_surj : Function.Surjective f := by
    intro j
    by_contra! hall_ne
    obtain ⟨T, hΦT⟩ := hsurj (Pi.single j 1)
    have hsum : Φ T = ∑ i : Fin k, Φ (Pi.single i (T i)) := by
      conv_lhs => rw [pi_matrix_eq_sum_piSingle T, map_sum]
    have hj := congrFun hΦT j
    rw [hsum, Finset.sum_apply, Pi.single_eq_same] at hj
    have h0 : (∑ i : Fin k, Φ (Pi.single i (T i)) j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hf_zero i j (T i) (hall_ne i).symm
    rw [h0] at hj
    let r₀ : Fin (n j) := ⟨0, NeZero.pos (n j)⟩
    have h01 : (0 : F) = 1 := by simpa using congrFun (congrFun hj r₀) r₀
    exact zero_ne_one h01
  have hf_bij : Function.Bijective f := Finite.surjective_iff_bijective.mp hf_surj
  let e : Equiv.Perm (Fin k) := Equiv.ofBijective f hf_bij
  refine ⟨e, fun i ↦ Set.Subset.antisymm (hf i) ?_⟩
  rintro _ ⟨N, rfl⟩
  obtain ⟨T, hΦT⟩ := hsurj (Pi.single (e i) N)
  refine ⟨Pi.single i (T i), ⟨T i, rfl⟩, ?_⟩
  have hsum : ∑ m : Fin k, Φ (Pi.single m (T m)) = Pi.single (e i) N := by
    rw [← map_sum, ← pi_matrix_eq_sum_piSingle T, hΦT]
  ext l r s
  by_cases hle : l = e i
  · subst hle
    have hl := congrFun hsum (e i)
    rw [Finset.sum_apply, Pi.single_eq_same, Finset.sum_eq_single i] at hl
    · rw [Pi.single_eq_same, hl]
    · intro m _ hmi
      exact hf_zero m (e i) (T m) (fun heq ↦ hmi (e.injective heq.symm))
    · simp
  · have h1 : Φ (Pi.single i (T i)) l = 0 := hf_zero i l (T i) hle
    simp [h1, Pi.single_eq_of_ne hle]

end BlockPermutation

/-! ### Classification of Additive Singularity Preservers -/

section Classification

private lemma blockPermRingEquiv_image_range_piSingle
    {R : Type*} [Semiring R] {k : ℕ} {n : Fin k → ℕ}
    (π : Equiv.Perm (Fin k)) (hπ : ∀ i : Fin k, n (π i) = n i) (i : Fin k) :
    blockPermRingEquiv R π hπ '' Set.range (Pi.single i) =
      Set.range (Pi.single (π.symm i)) := by
  have hsub : ∀ {σ : Equiv.Perm (Fin k)} (hσ : ∀ j : Fin k, n (σ j) = n j) (m : Fin k),
      blockPermRingEquiv R σ hσ '' Set.range (Pi.single m) ⊆
        Set.range (Pi.single (σ.symm m)) := by
    rintro σ hσ m _ ⟨_, ⟨M, rfl⟩, rfl⟩
    rw [mem_range_piSingle_iff]
    intro l hl
    have hσl : σ l ≠ m := fun h ↦ hl (by rw [← h, σ.symm_apply_apply])
    rw [blockPermRingEquiv_apply,
      Pi.single_eq_of_ne (M := fun j ↦ Matrix (Fin (n j)) (Fin (n j)) R) hσl]
    ext r s
    simp
  refine Set.Subset.antisymm (hsub hπ i) ?_
  intro y hy
  let hπ' : ∀ j : Fin k, n (π.symm j) = n j :=
    fun j ↦ (hπ (π.symm j)).symm.trans (congrArg n (π.apply_symm_apply j))
  have hx : (blockPermRingEquiv R π hπ).symm y ∈ Set.range (Pi.single i) := by
    rw [blockPermRingEquiv_symm, mem_range_piSingle_iff]
    intro l hli
    have himg := hsub hπ' (π.symm i) ⟨y, hy, rfl⟩
    have hl' : l ≠ π.symm.symm (π.symm i) := by simpa using hli
    exact mem_range_piSingle_iff.mp himg l hl'
  exact ⟨(blockPermRingEquiv R π hπ).symm y, hx, (blockPermRingEquiv R π hπ).apply_symm_apply y⟩

private lemma block_dim_eq_of_perm_image_piSingle
    {F : Type*} [Field F] [CharZero F] {k : ℕ} {n : Fin k → ℕ}
    {Φ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) F) →+ (∀ i, Matrix (Fin (n i)) (Fin (n i)) F)}
    (hsurj : Function.Surjective Φ) (hsing : ∀ x, ¬ IsUnit x → ¬ IsUnit (Φ x))
    (f : Equiv.Perm (Fin k))
    (hf : ∀ i : Fin k, Φ '' Set.range (Pi.single i) = Set.range (Pi.single (f i))) :
    ∀ i : Fin k, n (f i) = n i := by
  have hrank1 : ∀ {R : ∀ i, Matrix (Fin (n i)) (Fin (n i)) F},
      blockRank R ≤ 1 → blockRank (Φ R) ≤ 1 :=
    fun hR ↦ blockRank_le_one_of_mapsTo_not_isUnit hsurj hsing hR
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin k)), n (f i) ≤ n i := by
    intro i _
    let ψ : Matrix (Fin (n i)) (Fin (n i)) F →+ Matrix (Fin (n (f i))) (Fin (n (f i))) F :=
      { toFun := fun M ↦ Φ (Pi.single i M) (f i)
        map_zero' := by simp
        map_add' := fun M₁ M₂ ↦ by
          rw [Pi.single_add (f := fun l ↦ Matrix (Fin (n l)) (Fin (n l)) F), map_add,
            Pi.add_apply] }
    have hψ_eq : ∀ M : Matrix (Fin (n i)) (Fin (n i)) F,
        Φ (Pi.single i M) = Pi.single (f i) (ψ M) := by
      intro M
      have hmem : Φ (Pi.single i M) ∈ Set.range (Pi.single (f i)) :=
        hf i ▸ ⟨Pi.single i M, ⟨M, rfl⟩, rfl⟩
      ext l r s
      by_cases hlf : l = f i
      · subst hlf; simp [ψ]
      · simp [mem_range_piSingle_iff.mp hmem l hlf, Pi.single_eq_of_ne hlf]
    have hψ_rk : ∀ R : Matrix (Fin (n i)) (Fin (n i)) F, R.rank ≤ 1 → (ψ R).rank ≤ 1 := by
      intro R hR
      rw [← blockRank_piSingle (f i) (ψ R), ← hψ_eq R]
      exact hrank1 (by rwa [blockRank_piSingle])
    have hone_mem :
        (Pi.single (f i) (1 : Matrix (Fin (n (f i))) (Fin (n (f i))) F) :
          ∀ l, Matrix (Fin (n l)) (Fin (n l)) F) ∈ Φ '' Set.range (Pi.single i) := by
      rw [hf i]
      exact ⟨1, rfl⟩
    obtain ⟨_, ⟨A, rfl⟩, hA⟩ := hone_mem
    have hψA : ψ A = 1 := by
      simpa [ψ] using congrFun hA (f i)
    calc n (f i)
        = (1 : Matrix (Fin (n (f i))) (Fin (n (f i))) F).rank := by
          rw [Matrix.rank_one, Fintype.card_fin]
      _ = (ψ A).rank := by rw [hψA]
      _ = (∑ a : Fin (n i), ψ (vecMulVec (Pi.single a 1) (A a))).rank := by
          conv_lhs => rw [matrix_eq_sum_row_vecMulVec A, map_sum]
      _ ≤ ∑ a : Fin (n i), (ψ (vecMulVec (Pi.single a 1) (A a))).rank :=
          rank_sum_le Finset.univ _
      _ ≤ ∑ _a : Fin (n i), 1 :=
          Finset.sum_le_sum fun a _ ↦ hψ_rk _ (rank_vecMulVec_le _ _)
      _ = n i := by simp
  have hsum_eq : ∑ i : Fin k, n (f i) = ∑ i : Fin k, n i := Equiv.sum_comp f n
  exact fun i ↦ (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq i (Finset.mem_univ i)

/-- **Decomposition of surjective additive singularity preservers**: over a field `F` of
characteristic zero, if `Φ` is a surjective additive homomorphism on
`∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) F` (with each `n i ≠ 0`) mapping singular elements to
singular elements, then there exist a dimension-preserving permutation `π : Equiv.Perm (Fin k)` and
surjective additive maps
`Ψ i : Matrix (Fin (n i)) (Fin (n i)) F →+ Matrix (Fin (n i)) (Fin (n i)) F` such that
`Φ x i = Ψ i (blockPermRingEquiv F π hπ x i)` for all `x, i`, and whenever `2 ≤ n i`, `Ψ i` has
the standard form `M ↦ P * M.map σ * Q` or `M ↦ P * Mᵀ.map σ * Q` for a field
automorphism `σ : F ≃+* F` and invertible matrices `P, Q`. -/
theorem exists_blockPerm_and_coord_surjective_of_mapsTo_not_isUnit
    {F : Type*} [Field F] [CharZero F] {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)]
    {Φ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) F) →+ (∀ i, Matrix (Fin (n i)) (Fin (n i)) F)}
    (hsurj : Function.Surjective Φ) (hsing : ∀ x, ¬ IsUnit x → ¬ IsUnit (Φ x)) :
    ∃ (π : Equiv.Perm (Fin k)) (hπ : ∀ i : Fin k, n (π i) = n i)
      (Ψ : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) F →+ Matrix (Fin (n i)) (Fin (n i)) F),
      (∀ x i, Φ x i = Ψ i (blockPermRingEquiv F π hπ x i)) ∧
      (∀ i : Fin k, Function.Surjective (Ψ i)) ∧
      ∀ i : Fin k, 2 ≤ n i →
        ∃ (σ : F ≃+* F) (P Q : Matrix (Fin (n i)) (Fin (n i)) F),
          IsUnit P ∧ IsUnit Q ∧
          ((∀ M, Ψ i M = P * M.map σ * Q) ∨ (∀ M, Ψ i M = P * Mᵀ.map σ * Q)) := by
  obtain ⟨f, hf⟩ := exists_perm_image_piSingle_of_mapsTo_not_isUnit hsurj hsing
  have hfn : ∀ i : Fin k, n (f i) = n i :=
    block_dim_eq_of_perm_image_piSingle hsurj hsing f hf
  let π : Equiv.Perm (Fin k) := f.symm
  have hπ : ∀ i : Fin k, n (π i) = n i := fun i ↦ by
    have h := hfn (f.symm i)
    rw [f.apply_symm_apply] at h
    exact h.symm
  let e := blockPermRingEquiv F π hπ
  let Φ' : (∀ i, Matrix (Fin (n i)) (Fin (n i)) F) →+ (∀ i, Matrix (Fin (n i)) (Fin (n i)) F) :=
    Φ.comp e.symm.toAddMonoidHom
  have hΦ'_surj : Function.Surjective Φ' := hsurj.comp e.symm.surjective
  have hΦ'_sing : ∀ y, ¬ IsUnit y → ¬ IsUnit (Φ' y) := by
    intro y hy
    apply hsing (e.symm y)
    intro hunit
    exact hy (by simpa using hunit.map e)
  have hΦ'_rk1 : ∀ {R}, blockRank R ≤ 1 → blockRank (Φ' R) ≤ 1 :=
    fun hR ↦ blockRank_le_one_of_mapsTo_not_isUnit hΦ'_surj hΦ'_sing hR
  have hΦ'_img : ∀ i : Fin k, Φ' '' Set.range (Pi.single i) = Set.range (Pi.single i) := by
    intro i
    change (Φ ∘ e.symm) '' Set.range (Pi.single i) = Set.range (Pi.single i)
    rw [Set.image_comp]
    have hπ' : ∀ j : Fin k, n (π.symm j) = n j :=
      fun j ↦ (hπ (π.symm j)).symm.trans (congrArg n (π.apply_symm_apply j))
    have he_symm_img : e.symm '' Set.range (Pi.single i) = Set.range (Pi.single (π i)) := by
      dsimp only [e]
      rw [blockPermRingEquiv_symm, blockPermRingEquiv_image_range_piSingle]
      ext z
      simp only [mem_range_piSingle_iff, Equiv.symm_symm]
    rw [he_symm_img, hf (π i)]
    dsimp only [π]
    rw [f.apply_symm_apply]
  let Ψ : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) F →+ Matrix (Fin (n i)) (Fin (n i)) F :=
    fun i ↦
      { toFun := fun M ↦ Φ' (Pi.single i M) i
        map_zero' := by simp
        map_add' := fun M₁ M₂ ↦ by
          rw [Pi.single_add (f := fun l ↦ Matrix (Fin (n l)) (Fin (n l)) F), map_add,
            Pi.add_apply] }
  have hΦ'_single : ∀ (i : Fin k) (M : Matrix (Fin (n i)) (Fin (n i)) F),
      Φ' (Pi.single i M) = Pi.single i (Ψ i M) := by
    intro i M
    have hmem : Φ' (Pi.single i M) ∈ Set.range (Pi.single i) :=
      hΦ'_img i ▸ ⟨Pi.single i M, ⟨M, rfl⟩, rfl⟩
    ext l r s
    by_cases hli : l = i
    · subst hli; simp [Ψ]
    · simp [mem_range_piSingle_iff.mp hmem l hli, Pi.single_eq_of_ne hli]
  have hΦ'_coord : ∀ y i, Φ' y i = Ψ i (y i) := by
    intro y i
    conv_lhs => rw [pi_matrix_eq_sum_piSingle y, map_sum]
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · rw [hΦ'_single i (y i), Pi.single_eq_same]
    · intro m _ hmi
      rw [hΦ'_single m (y m), Pi.single_eq_of_ne hmi.symm]
    · simp
  have hΨ_surj : ∀ i : Fin k, Function.Surjective (Ψ i) := by
    intro i N
    have hmem : (Pi.single i N : ∀ l, Matrix (Fin (n l)) (Fin (n l)) F) ∈
        Φ' '' Set.range (Pi.single i) := by
      rw [hΦ'_img i]
      exact ⟨N, rfl⟩
    obtain ⟨_, ⟨M, rfl⟩, hM⟩ := hmem
    refine ⟨M, ?_⟩
    simpa [Ψ] using congrFun hM i
  have hΨ_rk1 : ∀ (i : Fin k) (R : Matrix (Fin (n i)) (Fin (n i)) F),
      R.rank ≤ 1 → (Ψ i R).rank ≤ 1 := by
    intro i R hR
    rw [← blockRank_piSingle i (Ψ i R), ← hΦ'_single i R]
    exact hΦ'_rk1 (by rwa [blockRank_piSingle])
  refine ⟨π, hπ, Ψ, fun x i ↦ ?_, hΨ_surj, fun i hi ↦ ?_⟩
  · have hx : Φ x = Φ' (e x) := by
      change Φ x = Φ (e.symm (e x))
      rw [e.symm_apply_apply]
    rw [hx, hΦ'_coord]
  · have hcard : 2 ≤ Fintype.card (Fin (n i)) := by simpa using hi
    exact exists_ringEquiv_and_mul_map_mul_or_transpose_of_rank_le_one
      hcard (hΨ_surj i) (hΨ_rk1 i)

private lemma mapsTo_not_isUnit_of_exists_blockPerm
    {F : Type*} [Field F] {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)]
    {Φ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) F) →+ (∀ i, Matrix (Fin (n i)) (Fin (n i)) F)}
    (π : Equiv.Perm (Fin k)) (hπ : ∀ i : Fin k, n (π i) = n i)
    (himg : ∀ i : Fin k,
      Φ '' Set.range (Pi.single i) = blockPermRingEquiv F π hπ '' Set.range (Pi.single i))
    (hform : ∀ i : Fin k, 2 ≤ n i →
      ∃ (σ : F →+* F) (P Q : Matrix (Fin (n i)) (Fin (n i)) F),
        IsUnit P ∧ IsUnit Q ∧
        ((∀ x, Φ x i = P * (blockPermRingEquiv F π hπ x i).map σ * Q) ∨
         (∀ x, Φ x i = P * (blockPermRingEquiv F π hπ x i)ᵀ.map σ * Q)))
    (x : ∀ i, Matrix (Fin (n i)) (Fin (n i)) F) (hx : ¬ IsUnit x) :
    ¬ IsUnit (Φ x) := by
  rw [not_isUnit_pi_matrix_iff_exists_det_eq_zero] at hx ⊢
  obtain ⟨j, hxj⟩ := hx
  let i : Fin k := π.symm j
  have hπi : π i = j := π.apply_symm_apply j
  refine ⟨i, ?_⟩
  have hni_pos : 1 ≤ n i := NeZero.one_le
  rcases eq_or_lt_of_le hni_pos with hni1 | hni2
  · have hnj1 : n j = 1 := by rw [← hπi, hπ i, ← hni1]
    have hxj0 : x j = 0 := by
      let ej : Fin (n j) ≃ Fin 1 := finCongr hnj1
      have hdet1 : ((x j).reindex ej ej).det = 0 := by
        rw [det_reindex_self, hxj]
      rw [det_fin_one] at hdet1
      ext r s
      have hr : ej r = 0 := Subsingleton.elim _ _
      have hs : ej s = 0 := Subsingleton.elim _ _
      have entry0 : ((x j).reindex ej ej) (ej r) (ej s) = 0 := by
        rw [hr, hs, hdet1]
      simpa [reindex_apply] using entry0
    have hΦxi0 : Φ x i = 0 := by
      conv_lhs => rw [pi_matrix_eq_sum_piSingle x, map_sum]
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hmj : m = j
      · subst hmj
        rw [hxj0, Pi.single_zero, map_zero, Pi.zero_apply]
      · have hmem : Φ (Pi.single m (x m)) ∈ Set.range (Pi.single (π.symm m)) := by
          rw [← blockPermRingEquiv_image_range_piSingle (R := F) π hπ m, ← himg m]
          exact ⟨Pi.single m (x m), ⟨x m, rfl⟩, rfl⟩
        have him : i ≠ π.symm m := fun h ↦ hmj (by rw [← hπi, h, π.apply_symm_apply])
        exact mem_range_piSingle_iff.mp hmem i him
    rw [hΦxi0]
    let e1 : Fin (n i) ≃ Fin 1 := finCongr hni1.symm
    rw [← det_reindex_self e1 (0 : Matrix (Fin (n i)) (Fin (n i)) F)]
    simp
  · obtain ⟨σ, P, Q, _, _, hcase⟩ := hform i hni2
    have hdet_perm : (blockPermRingEquiv F π hπ x i).det = 0 := by
      rw [blockPermRingEquiv_apply, det_reindex_self, hπi, hxj]
    rcases hcase with hstd | htr
    · rw [hstd x, det_mul, det_mul]
      have hmap0 : ((blockPermRingEquiv F π hπ x i).map σ).det = 0 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet_perm, map_zero]
      rw [hmap0, mul_zero, zero_mul]
    · rw [htr x, det_mul, det_mul]
      have hmap0 : ((blockPermRingEquiv F π hπ x i)ᵀ.map σ).det = 0 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_transpose, hdet_perm, map_zero]
      rw [hmap0, mul_zero, zero_mul]

/-- **Classification of surjective additive singularity preservers on block-diagonal matrix
algebras**: over a field `F` of characteristic zero, a surjective additive homomorphism `Φ` on
`∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) F` (with each `n i ≠ 0`) maps singular elements to
singular elements if and only if there exists a dimension-preserving permutation
`π : Equiv.Perm (Fin k)` such that `Φ` maps each block summand onto the corresponding `π`-permuted
block summand and, on every block `i` with `2 ≤ n i`, acts via a ring endomorphism `σ : F →+* F`
and invertible matrices `P, Q` as `x ↦ P * (blockPermRingEquiv F π hπ x i).map σ * Q` or
`x ↦ P * (blockPermRingEquiv F π hπ x i)ᵀ.map σ * Q`. -/
theorem mapsTo_not_isUnit_iff_exists_blockPerm_and_mul_map_mul_or_transpose
    {F : Type*} [Field F] [CharZero F] {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)]
    {Φ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) F) →+ (∀ i, Matrix (Fin (n i)) (Fin (n i)) F)}
    (hsurj : Function.Surjective Φ) :
    (∀ x, ¬ IsUnit x → ¬ IsUnit (Φ x)) ↔
      ∃ (π : Equiv.Perm (Fin k)) (hπ : ∀ i : Fin k, n (π i) = n i),
        (∀ i : Fin k,
          Φ '' Set.range (Pi.single i) = blockPermRingEquiv F π hπ '' Set.range (Pi.single i)) ∧
        ∀ i : Fin k, 2 ≤ n i →
          ∃ (σ : F →+* F) (P Q : Matrix (Fin (n i)) (Fin (n i)) F),
            IsUnit P ∧ IsUnit Q ∧
            ((∀ x, Φ x i = P * (blockPermRingEquiv F π hπ x i).map σ * Q) ∨
             (∀ x, Φ x i = P * (blockPermRingEquiv F π hπ x i)ᵀ.map σ * Q)) := by
  refine ⟨fun hsing ↦ ?_, fun ⟨π, hπ, himg, hform⟩ ↦
    mapsTo_not_isUnit_of_exists_blockPerm π hπ himg hform⟩
  obtain ⟨π, hπ, Ψ, hΦΨ, hΨ_surj, hΨ_std⟩ :=
    exists_blockPerm_and_coord_surjective_of_mapsTo_not_isUnit hsurj hsing
  refine ⟨π, hπ, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · rw [blockPermRingEquiv_image_range_piSingle]
    let e := blockPermRingEquiv F π hπ
    have he_img := blockPermRingEquiv_image_range_piSingle (R := F) π hπ i
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨M, rfl⟩, rfl⟩
      have hmem : e (Pi.single i M) ∈ Set.range (Pi.single (π.symm i)) :=
        he_img ▸ ⟨Pi.single i M, ⟨M, rfl⟩, rfl⟩
      rw [mem_range_piSingle_iff]
      intro l hl
      rw [hΦΨ, mem_range_piSingle_iff.mp hmem l hl, map_zero]
    · rintro _ ⟨N, rfl⟩
      obtain ⟨N₀, hN₀⟩ := hΨ_surj (π.symm i) N
      have hmem : (Pi.single (π.symm i) N₀ : ∀ l, Matrix (Fin (n l)) (Fin (n l)) F) ∈
          e '' Set.range (Pi.single i) := by
        rw [he_img]
        exact ⟨N₀, rfl⟩
      obtain ⟨x, hx_range, hx_eq⟩ := hmem
      refine ⟨x, hx_range, ?_⟩
      ext l r s
      rw [hΦΨ, hx_eq]
      by_cases hl : l = π.symm i
      · subst hl
        simp [hN₀]
      · simp [Pi.single_eq_of_ne hl]
  · obtain ⟨σ, P, Q, hP, hQ, hcase⟩ := hΨ_std i hi
    refine ⟨σ.toRingHom, P, Q, hP, hQ, ?_⟩
    rcases hcase with hstd | htr
    · exact Or.inl fun x ↦ (hΦΨ x i).trans (hstd _)
    · exact Or.inr fun x ↦ (hΦΨ x i).trans (htr _)

end Classification

end Papers.arxiv_2605_08096
