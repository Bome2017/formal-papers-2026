module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał P. Karpowicz and Gilbert Strang, "Generalized Inverses of Matrix Products: From Fundamental
Subspaces to Randomized Decompositions", arXiv:2602.00386 (preprint dated 2026-01-30),
https://arxiv.org/abs/2602.00386. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_00386/README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Fundamental Subspaces and the Full-Rank Reverse-Order Law

This module formalizes Section 1 and the first part of Section 2 of Karpowicz and Strang,
*Generalized Inverses of Matrix Products: From Fundamental Subspaces to Randomized Decompositions*
(`arXiv:2602.00386v1`, preprint dated 2026-01-30): the four fundamental subspaces and `pinv` mapping
geometry (Figures 1 and 2), column-space deflation and nullspace inflation (Lemma 1), the
five-step subspace proof of the reverse-order law for full-rank factorizations (Theorem 1), and
concrete examples showing both failure when full-rank orientations are reversed and non-necessity
of full-rank factors.

## Main declarations

- `Papers.arxiv_2602_00386.pinv_eq_of_col_rank_eq_card`,
  `Papers.arxiv_2602_00386.pinv_eq_of_row_rank_eq_card`: full-column-rank and full-row-rank
  Moore–Penrose formulas and one-sided inverses.
- `Papers.arxiv_2602_00386.ker_pinv_mulVecLin`,
  `Papers.arxiv_2602_00386.range_pinv_mulVecLin`,
  `Papers.arxiv_2602_00386.isCompl_range_conjTranspose_ker`,
  `Papers.arxiv_2602_00386.isCompl_range_ker_pinv`,
  `Papers.arxiv_2602_00386.mulVec_eq_iff_sub_mem_ker_of_mem_range`,
  `Papers.arxiv_2602_00386.bijOn_mulVec_range_conjTranspose_range`,
  `Papers.arxiv_2602_00386.bijOn_pinv_mulVec_range_range_conjTranspose`: four fundamental
  subspace decompositions and mutually inverse bijections between row and column spaces.
- `Papers.arxiv_2602_00386.range_mul_eq_range_iff_rank_eq`,
  `Papers.arxiv_2602_00386.ker_mul_eq_ker_iff_rank_eq`: column-space deflation and nullspace
  inflation equivalences.
- `Papers.arxiv_2602_00386.pinv_mul_of_full_rank`: full-rank reverse-order law
  `(C * R₀).pinv = R₀.pinv * C.pinv` together with its five subspace/projector proof steps.
- `Papers.arxiv_2602_00386.rol_counterexample_fin_one_two`,
  `Papers.arxiv_2602_00386.rol_nonfullrank_example`: concrete `1 × 2` / `2 × 1` and `2 × 2`
  reverse-order law witnesses.

## Source correspondence

* Section 1 (lines 179–187) & Section 2 (lines 199–239, Figures 1 and 2, lines 391–405):
  `rol_counterexample_fin_one_two`, `pinv_eq_of_col_rank_eq_card`,
  `pinv_eq_of_col_rank_eq_card_transpose`, `pinv_mul_eq_one_of_rank_eq_card`,
  `pinv_eq_of_row_rank_eq_card`, `pinv_eq_of_row_rank_eq_card_transpose`,
  `mul_pinv_eq_one_of_rank_eq_card`, `ker_pinv_mulVecLin`, `range_pinv_mulVecLin`,
  `isCompl_range_conjTranspose_ker`, `isCompl_range_ker_pinv`,
  `pinv_mulVec_mulVec_of_mem_range_conjTranspose`, `mulVec_pinv_mulVec_of_mem_range`,
  `mulVec_eq_iff_sub_mem_ker_of_mem_range`, `bijOn_mulVec_range_conjTranspose_range`,
  `injOn_pinv_mulVec_range`, `bijOn_pinv_mulVec_range_range_conjTranspose`,
  `rol_nonfullrank_example`.
* Section 2 (Lemma 1): `range_mul_eq_range_iff_rank_eq`, `ker_mul_eq_ker_iff_rank_eq`,
  `mul_pinv_eq_mul_pinv_of_range_eq`, `pinv_mul_eq_pinv_mul_of_ker_eq`,
  `mul_pinv_mul_eq_mul_pinv_of_rank_eq`, `pinv_mul_mul_eq_pinv_mul_of_rank_eq`.
* Section 2 (Theorem 1, Steps 1–5): `rank_mul_of_full_rank`,
  `ker_conjTranspose_mul_le_ker_pinv_mul`, `ker_pinv_mul_le_ker_conjTranspose_mul`,
  `range_conjTranspose_mul_le_range_pinv_mul`, `range_pinv_mul_le_range_conjTranspose_mul`,
  `mul_pinv_mul_of_full_rank`, `pinv_mul_self_of_full_rank`, `pinv_mul_of_full_rank`.
-/

public section

namespace Papers.arxiv_2602_00386

open Matrix

/-! ### Four fundamental subspaces and `pinv` mapping geometry -/

private lemma eq_of_mulVec_eq {R k n : Type*} [Field R] [Fintype n] {M N : Matrix k n R}
    (h : ∀ x : n → R, M *ᵥ x = N *ᵥ x) : M = N := by
  classical
  ext i j
  simpa only [mulVec_single_one, col_apply] using congrFun (h (Pi.single j 1)) i

section FundamentalSubspaces

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

private lemma pinv_mul_self_mul_conjTranspose (A : Matrix m n R) : A.pinv * A * Aᴴ = Aᴴ := by
  calc A.pinv * A * Aᴴ = (A.pinv * A)ᴴ * Aᴴ := by rw [(isHermitian_pinv_mul A).eq]
    _ = (A * A.pinv * A)ᴴ := by rw [← conjTranspose_mul, Matrix.mul_assoc]
    _ = Aᴴ := by rw [mul_pinv_mul_self]

private lemma conjTranspose_mul_mul_pinv (A : Matrix m n R) : Aᴴ * (A * A.pinv) = Aᴴ := by
  calc Aᴴ * (A * A.pinv) = Aᴴ * (A * A.pinv)ᴴ := by rw [(isHermitian_mul_pinv A).eq]
    _ = (A * A.pinv * A)ᴴ := (conjTranspose_mul (A * A.pinv) A).symm
    _ = Aᴴ := by rw [mul_pinv_mul_self]

/-- Over a star-ordered field `R`, if `A : Matrix m n R` has full column rank
`A.rank = Fintype.card n`, then `A.pinv = (Aᴴ * A)⁻¹ * Aᴴ`. -/
theorem pinv_eq_of_col_rank_eq_card [DecidableEq n] {A : Matrix m n R}
    (hA : A.rank = Fintype.card n) : A.pinv = (Aᴴ * A)⁻¹ * Aᴴ :=
  pinv_eq_of_mulVec_injective ((rank_eq_card_iff_mulVec_injective A).mp hA)

/-- Over a star-ordered field `R` with trivial star involution, if `A : Matrix m n R` has full
column rank `A.rank = Fintype.card n`, then `A.pinv = (Aᵀ * A)⁻¹ * Aᵀ`. -/
theorem pinv_eq_of_col_rank_eq_card_transpose [TrivialStar R] [DecidableEq n] {A : Matrix m n R}
    (hA : A.rank = Fintype.card n) : A.pinv = (Aᵀ * A)⁻¹ * Aᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_col_rank_eq_card hA

/-- Over a star-ordered field `R`, if `A : Matrix m n R` has full column rank
`A.rank = Fintype.card n`, then `A.pinv` is a left inverse of `A`: `A.pinv * A = 1`. -/
theorem pinv_mul_eq_one_of_rank_eq_card [DecidableEq n] {A : Matrix m n R}
    (hA : A.rank = Fintype.card n) : A.pinv * A = 1 := by
  rw [pinv_eq_of_col_rank_eq_card hA, Matrix.mul_assoc]
  exact nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).mp ((isUnit_conjTranspose_mul_self_iff_rank_eq_card A).mpr hA))

/-- Over a star-ordered field `R`, if `A : Matrix m n R` has full row rank
`A.rank = Fintype.card m`, then `A.pinv = Aᴴ * (A * Aᴴ)⁻¹`. -/
theorem pinv_eq_of_row_rank_eq_card [DecidableEq m] {A : Matrix m n R}
    (hA : A.rank = Fintype.card m) : A.pinv = Aᴴ * (A * Aᴴ)⁻¹ :=
  pinv_eq_of_vecMul_injective ((rank_eq_card_iff_vecMul_injective A).mp hA)

/-- Over a star-ordered field `R` with trivial star involution, if `A : Matrix m n R` has full
row rank `A.rank = Fintype.card m`, then `A.pinv = Aᵀ * (A * Aᵀ)⁻¹`. -/
theorem pinv_eq_of_row_rank_eq_card_transpose [TrivialStar R] [DecidableEq m] {A : Matrix m n R}
    (hA : A.rank = Fintype.card m) : A.pinv = Aᵀ * (A * Aᵀ)⁻¹ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_row_rank_eq_card hA

/-- Over a star-ordered field `R`, if `A : Matrix m n R` has full row rank
`A.rank = Fintype.card m`, then `A.pinv` is a right inverse of `A`: `A * A.pinv = 1`. -/
theorem mul_pinv_eq_one_of_rank_eq_card [DecidableEq m] {A : Matrix m n R}
    (hA : A.rank = Fintype.card m) : A * A.pinv = 1 := by
  rw [pinv_eq_of_row_rank_eq_card hA, ← Matrix.mul_assoc]
  exact mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp ((isUnit_self_mul_conjTranspose_iff_rank_eq_card A).mpr hA))

/-- The nullspace of the Moore–Penrose pseudoinverse `A.pinv` coincides with the left nullspace
`LinearMap.ker Aᴴ.mulVecLin`. -/
theorem ker_pinv_mulVecLin (A : Matrix m n R) :
    LinearMap.ker A.pinv.mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
  ext b; simp only [LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · have hnorm := conjTranspose_mul_self_mulVec_pinv A b
    rw [hb, mulVec_zero] at hnorm; exact hnorm.symm
  · have hpinv : A.pinv = (A.pinv * A.pinvᴴ) * Aᴴ := by
      calc A.pinv = A.pinv * A * A.pinv := (pinv_mul_self_mul_pinv A).symm
        _ = A.pinv * (A * A.pinv)ᴴ := by rw [Matrix.mul_assoc, (isHermitian_mul_pinv A).eq]
        _ = (A.pinv * A.pinvᴴ) * Aᴴ := by rw [conjTranspose_mul, Matrix.mul_assoc]
    rw [hpinv, ← mulVec_mulVec, hb, mulVec_zero]

/-- The column space of the Moore–Penrose pseudoinverse `A.pinv` coincides with the row space
`LinearMap.range Aᴴ.mulVecLin`. -/
theorem range_pinv_mulVecLin (A : Matrix m n R) :
    LinearMap.range A.pinv.mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
  ext x; simp only [LinearMap.mem_range, mulVecLin_apply]
  refine ⟨?_, fun ⟨y, hy⟩ ↦ ⟨(A * Aᴴ) *ᵥ y, by
    rw [← hy, mulVec_mulVec, ← Matrix.mul_assoc, pinv_mul_self_mul_conjTranspose]⟩⟩
  rintro ⟨b, rfl⟩
  have hpinv : A.pinv = Aᴴ * (A.pinvᴴ * A.pinv) := by
    calc A.pinv = (A.pinv * A) * A.pinv := (pinv_mul_self_mul_pinv A).symm
      _ = (A.pinv * A)ᴴ * A.pinv := by rw [(isHermitian_pinv_mul A).eq]
      _ = Aᴴ * (A.pinvᴴ * A.pinv) := by rw [conjTranspose_mul, Matrix.mul_assoc]
  exact ⟨(A.pinvᴴ * A.pinv) *ᵥ b, by rw [mulVec_mulVec, ← hpinv]⟩

/-- The domain `n → R` splits as the complementary direct sum of the row space
`LinearMap.range Aᴴ.mulVecLin` and the nullspace `LinearMap.ker A.mulVecLin`. -/
theorem isCompl_range_conjTranspose_ker (A : Matrix m n R) :
    IsCompl (LinearMap.range Aᴴ.mulVecLin) (LinearMap.ker A.mulVecLin) :=
  (isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose A).symm

/-- The codomain `m → R` splits as the complementary direct sum of the column space
`LinearMap.range A.mulVecLin` and the pseudoinverse nullspace `LinearMap.ker A.pinv.mulVecLin`. -/
theorem isCompl_range_ker_pinv (A : Matrix m n R) :
    IsCompl (LinearMap.range A.mulVecLin) (LinearMap.ker A.pinv.mulVecLin) := by
  rw [ker_pinv_mulVecLin]; simpa only [conjTranspose_conjTranspose] using
    (isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose Aᴴ).symm

/-- On the row space `LinearMap.range Aᴴ.mulVecLin`, `A.pinv *ᵥ (A *ᵥ x) = x`. -/
theorem pinv_mulVec_mulVec_of_mem_range_conjTranspose {A : Matrix m n R} {x : n → R}
    (hx : x ∈ LinearMap.range Aᴴ.mulVecLin) : A.pinv *ᵥ (A *ᵥ x) = x := by
  obtain ⟨y, rfl⟩ := hx; rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec,
    pinv_mul_self_mul_conjTranspose]

/-- On the column space `LinearMap.range A.mulVecLin`, `A *ᵥ (A.pinv *ᵥ b) = b`. -/
theorem mulVec_pinv_mulVec_of_mem_range {A : Matrix m n R} {b : m → R}
    (hb : b ∈ LinearMap.range A.mulVecLin) : A *ᵥ (A.pinv *ᵥ b) = b := by
  obtain ⟨x, rfl⟩ := hb; rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, mul_pinv_mul_self]

/-- Complete solution to `A *ᵥ x = b` for `b ∈ LinearMap.range A.mulVecLin`: `x` solves
`A *ᵥ x = b` if and only if `x` is the sum of the row-space solution `A.pinv *ᵥ b` and a
nullspace vector `xₙ ∈ LinearMap.ker A.mulVecLin`. -/
theorem mulVec_eq_iff_sub_mem_ker_of_mem_range {A : Matrix m n R} {b : m → R}
    (hb : b ∈ LinearMap.range A.mulVecLin) (x : n → R) :
    A *ᵥ x = b ↔ x - A.pinv *ᵥ b ∈ LinearMap.ker A.mulVecLin := by
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_pinv_mulVec_of_mem_range hb,
    sub_eq_zero]

/-- Multiplication by `A` induces a bijection from the row space `LinearMap.range Aᴴ.mulVecLin`
onto the column space `LinearMap.range A.mulVecLin`. -/
theorem bijOn_mulVec_range_conjTranspose_range (A : Matrix m n R) :
    Set.BijOn A.mulVec (LinearMap.range Aᴴ.mulVecLin) (LinearMap.range A.mulVecLin) := by
  refine ⟨fun x _ ↦ ⟨x, rfl⟩, fun x hx y hy hxy ↦ ?_, fun b hb ↦ ?_⟩
  · calc x = A.pinv *ᵥ (A *ᵥ x) := (pinv_mulVec_mulVec_of_mem_range_conjTranspose hx).symm
      _ = A.pinv *ᵥ (A *ᵥ y) := by rw [hxy]
      _ = y := pinv_mulVec_mulVec_of_mem_range_conjTranspose hy
  · refine ⟨A.pinv *ᵥ b, ?_, mulVec_pinv_mulVec_of_mem_range hb⟩
    rw [SetLike.mem_coe, ← range_pinv_mulVecLin]; exact ⟨b, rfl⟩

/-- Multiplication by `A.pinv` is injective on the column space `LinearMap.range A.mulVecLin`. -/
theorem injOn_pinv_mulVec_range (A : Matrix m n R) :
    Set.InjOn A.pinv.mulVec (LinearMap.range A.mulVecLin) := fun b₁ hb₁ b₂ hb₂ h ↦ by
  calc b₁ = A *ᵥ (A.pinv *ᵥ b₁) := (mulVec_pinv_mulVec_of_mem_range hb₁).symm
    _ = A *ᵥ (A.pinv *ᵥ b₂) := by rw [h]
    _ = b₂ := mulVec_pinv_mulVec_of_mem_range hb₂

/-- Multiplication by `A.pinv` induces a bijection from the column space
`LinearMap.range A.mulVecLin` onto the row space `LinearMap.range Aᴴ.mulVecLin`. -/
theorem bijOn_pinv_mulVec_range_range_conjTranspose (A : Matrix m n R) :
    Set.BijOn A.pinv.mulVec (LinearMap.range A.mulVecLin) (LinearMap.range Aᴴ.mulVecLin) := by
  refine ⟨fun b _ ↦ ?_, injOn_pinv_mulVec_range A, fun x hx ↦ ?_⟩
  · rw [SetLike.mem_coe, ← range_pinv_mulVecLin]; exact ⟨b, rfl⟩
  · exact ⟨A *ᵥ x, ⟨x, rfl⟩, pinv_mulVec_mulVec_of_mem_range_conjTranspose hx⟩

end FundamentalSubspaces

/-! ### Column-space deflation, nullspace inflation, and projector consequences -/

section DeflationInflation

section Field

variable {R l m n : Type*} [Field R] [Fintype m] [Fintype n]

/-- Over a field `R`, `LinearMap.range (A * B).mulVecLin = LinearMap.range A.mulVecLin` if and
only if `(A * B).rank = A.rank`. -/
theorem range_mul_eq_range_iff_rank_eq (A : Matrix l m R) (B : Matrix m n R) :
    LinearMap.range (A * B).mulVecLin = LinearMap.range A.mulVecLin ↔ (A * B).rank = A.rank := by
  refine ⟨fun h ↦ by rw [Matrix.rank, Matrix.rank, h], fun h ↦ ?_⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ h
  rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range B.mulVecLin A.mulVecLin

/-- Over a field `R`, `LinearMap.ker (A * B).mulVecLin = LinearMap.ker B.mulVecLin` if and only
if `(A * B).rank = B.rank`. -/
theorem ker_mul_eq_ker_iff_rank_eq (A : Matrix l m R) (B : Matrix m n R) :
    LinearMap.ker (A * B).mulVecLin = LinearMap.ker B.mulVecLin ↔ (A * B).rank = B.rank := by
  have hAB := (A * B).mulVecLin.finrank_range_add_finrank_ker
  have hB := B.mulVecLin.finrank_range_add_finrank_ker; rw [← Matrix.rank] at hAB hB
  refine ⟨fun h ↦ by rw [h] at hAB; omega, fun h ↦ ?_⟩
  refine (Submodule.eq_of_le_of_finrank_eq ?_ (by omega)).symm
  rw [mulVecLin_mul]; exact LinearMap.ker_le_ker_comp B.mulVecLin A.mulVecLin

end Field

section StarOrderedField

variable {R l m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype l] [Fintype m] [Fintype n]

/-- Two matrices over a star-ordered field with equal column spaces induce the same orthogonal
range projector `A * A.pinv = B * B.pinv`. -/
theorem mul_pinv_eq_mul_pinv_of_range_eq {A : Matrix l m R} {B : Matrix l n R}
    (h : LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin) :
    A * A.pinv = B * B.pinv := by
  have hBA : (B * B.pinv) * A = A := eq_of_mulVec_eq fun x ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact mulVec_pinv_mulVec_of_mem_range (h.le (LinearMap.mem_range_self A.mulVecLin x))
  have hAB : (A * A.pinv) * B = B := eq_of_mulVec_eq fun x ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact mulVec_pinv_mulVec_of_mem_range (h.ge (LinearMap.mem_range_self B.mulVecLin x))
  calc A * A.pinv = ((B * B.pinv) * (A * A.pinv))ᴴ := by
        rw [← Matrix.mul_assoc, hBA, (isHermitian_mul_pinv A).eq]
    _ = (A * A.pinv) * (B * B.pinv) := by
        rw [conjTranspose_mul, (isHermitian_mul_pinv A).eq, (isHermitian_mul_pinv B).eq]
    _ = B * B.pinv := by rw [← Matrix.mul_assoc, hAB]

private lemma pinv_mul_mul_pinv_mul_eq {A : Matrix l n R} {B : Matrix m n R}
    (h : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin) :
    (B.pinv * B) * (A.pinv * A) = B.pinv * B := by
  refine eq_of_mulVec_eq fun x ↦ ?_
  have hkerA : x - (A.pinv * A) *ᵥ x ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
      mul_pinv_mul_self, sub_self]
  have hkerB : B *ᵥ (x - (A.pinv * A) *ᵥ x) = 0 := h hkerA
  have hproj : (B.pinv * B) *ᵥ (x - (A.pinv * A) *ᵥ x) = 0 := by
    rw [← mulVec_mulVec, hkerB, mulVec_zero]
  rw [mulVec_sub, mulVec_mulVec, sub_eq_zero] at hproj; exact hproj.symm

/-- Two matrices over a star-ordered field with equal nullspaces induce the same orthogonal
row-space projector `A.pinv * A = B.pinv * B`. -/
theorem pinv_mul_eq_pinv_mul_of_ker_eq {A : Matrix l n R} {B : Matrix m n R}
    (h : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin) :
    A.pinv * A = B.pinv * B := by
  calc A.pinv * A = ((A.pinv * A) * (B.pinv * B))ᴴ := by
        rw [pinv_mul_mul_pinv_mul_eq h.ge, (isHermitian_pinv_mul A).eq]
    _ = (B.pinv * B) * (A.pinv * A) := by
        rw [conjTranspose_mul, (isHermitian_pinv_mul A).eq, (isHermitian_pinv_mul B).eq]
    _ = B.pinv * B := pinv_mul_mul_pinv_mul_eq h.le

/-- If `(A * B).rank = A.rank` over a star-ordered field, then `(A * B) * (A * B).pinv =
A * A.pinv`. -/
theorem mul_pinv_mul_eq_mul_pinv_of_rank_eq {A : Matrix l m R} {B : Matrix m n R}
    (h : (A * B).rank = A.rank) : (A * B) * (A * B).pinv = A * A.pinv :=
  mul_pinv_eq_mul_pinv_of_range_eq ((range_mul_eq_range_iff_rank_eq A B).mpr h)

/-- If `(A * B).rank = B.rank` over a star-ordered field, then `(A * B).pinv * (A * B) =
B.pinv * B`. -/
theorem pinv_mul_mul_eq_pinv_mul_of_rank_eq {A : Matrix l m R} {B : Matrix m n R}
    (h : (A * B).rank = B.rank) : (A * B).pinv * (A * B) = B.pinv * B :=
  pinv_mul_eq_pinv_mul_of_ker_eq ((ker_mul_eq_ker_iff_rank_eq A B).mpr h)

end StarOrderedField

end DeflationInflation

/-! ### Reverse-order law for full-rank matrix products -/

section FullRankRank

variable {R m r n : Type*} [Field R] [Fintype r] [Fintype n]

/-- When `C : Matrix m r R` has full column rank `Fintype.card r` and `R₀ : Matrix r n R` has full
row rank `Fintype.card r`, the product `C * R₀` also has rank `Fintype.card r`. -/
theorem rank_mul_of_full_rank {C : Matrix m r R} {R₀ : Matrix r n R}
    (hC : C.rank = Fintype.card r) (hR₀ : R₀.rank = Fintype.card r) :
    (C * R₀).rank = Fintype.card r := by
  rw [rank_mul_eq_right_of_rank_eq_card C R₀ hC, hR₀]

end FullRankRank

section ReverseOrderLaw

variable {R m r n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype r] [Fintype n]

/-- Step 1 of the subspace proof of the full-rank reverse-order law: when `R₀` has full row rank
`Fintype.card r`, `LinearMap.ker (C * R₀)ᴴ.mulVecLin ≤ LinearMap.ker (R₀.pinv * C.pinv).mulVecLin`.
-/
theorem ker_conjTranspose_mul_le_ker_pinv_mul {C : Matrix m r R} {R₀ : Matrix r n R}
    (hR₀ : R₀.rank = Fintype.card r) :
    LinearMap.ker (C * R₀)ᴴ.mulVecLin ≤ LinearMap.ker (R₀.pinv * C.pinv).mulVecLin := by
  intro b hb; simp only [LinearMap.mem_ker, mulVecLin_apply, conjTranspose_mul] at hb ⊢
  rw [← mulVec_mulVec] at hb ⊢
  have hR₀H : Function.Injective R₀ᴴ.mulVec := by
    rwa [← rank_eq_card_iff_mulVec_injective, rank_conjTranspose_of_field]
  have hCb : Cᴴ *ᵥ b = 0 := hR₀H (by simpa only [mulVec_zero] using hb)
  have hCpinv : C.pinv *ᵥ b = 0 := (ker_pinv_mulVecLin C).ge
    (by simpa only [LinearMap.mem_ker, mulVecLin_apply] using hCb)
  rw [hCpinv, mulVec_zero]

/-- Step 2 of the subspace proof of the full-rank reverse-order law: when `R₀` has full row rank
`Fintype.card r`, `LinearMap.ker (R₀.pinv * C.pinv).mulVecLin ≤ LinearMap.ker (C * R₀)ᴴ.mulVecLin`.
-/
theorem ker_pinv_mul_le_ker_conjTranspose_mul {C : Matrix m r R} {R₀ : Matrix r n R}
    (hR₀ : R₀.rank = Fintype.card r) :
    LinearMap.ker (R₀.pinv * C.pinv).mulVecLin ≤ LinearMap.ker (C * R₀)ᴴ.mulVecLin := by
  classical
  intro b hb; simp only [LinearMap.mem_ker, mulVecLin_apply, conjTranspose_mul] at hb ⊢
  have hCpinv : C.pinv *ᵥ b = 0 := by
    calc C.pinv *ᵥ b = (R₀ * R₀.pinv) *ᵥ (C.pinv *ᵥ b) := by
          rw [mul_pinv_eq_one_of_rank_eq_card hR₀, one_mulVec]
      _ = R₀ *ᵥ ((R₀.pinv * C.pinv) *ᵥ b) := by rw [← mulVec_mulVec, mulVec_mulVec (v := b)]
      _ = 0 := by rw [hb, mulVec_zero]
  have hCb : Cᴴ *ᵥ b = 0 := (ker_pinv_mulVecLin C).le hCpinv
  rw [← mulVec_mulVec, hCb, mulVec_zero]

/-- Step 3 of the subspace proof of the full-rank reverse-order law: when `C` has full column rank
`Fintype.card r`,
`LinearMap.range (C * R₀)ᴴ.mulVecLin ≤ LinearMap.range (R₀.pinv * C.pinv).mulVecLin`. -/
theorem range_conjTranspose_mul_le_range_pinv_mul {C : Matrix m r R} {R₀ : Matrix r n R}
    (hC : C.rank = Fintype.card r) :
    LinearMap.range (C * R₀)ᴴ.mulVecLin ≤ LinearMap.range (R₀.pinv * C.pinv).mulVecLin := by
  classical
  rintro _ ⟨y, rfl⟩
  have hfact : (C * R₀)ᴴ = (R₀.pinv * C.pinv) * (C * R₀ * R₀ᴴ * Cᴴ) := by
    calc (C * R₀)ᴴ = (R₀.pinv * R₀ * R₀ᴴ) * Cᴴ := by
          rw [conjTranspose_mul C R₀, pinv_mul_self_mul_conjTranspose]
      _ = R₀.pinv * (C.pinv * C) * R₀ * R₀ᴴ * Cᴴ := by
          rw [pinv_mul_eq_one_of_rank_eq_card hC, Matrix.mul_one]
      _ = (R₀.pinv * C.pinv) * (C * R₀ * R₀ᴴ * Cᴴ) := by simp only [Matrix.mul_assoc]
  exact ⟨(C * R₀ * R₀ᴴ * Cᴴ) *ᵥ y,
    by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← hfact]⟩

/-- Step 4 of the subspace proof of the full-rank reverse-order law: when `C` has full column rank
`Fintype.card r`,
`LinearMap.range (R₀.pinv * C.pinv).mulVecLin ≤ LinearMap.range (C * R₀)ᴴ.mulVecLin`. -/
theorem range_pinv_mul_le_range_conjTranspose_mul {C : Matrix m r R} {R₀ : Matrix r n R}
    (hC : C.rank = Fintype.card r) :
    LinearMap.range (R₀.pinv * C.pinv).mulVecLin ≤ LinearMap.range (C * R₀)ᴴ.mulVecLin := by
  classical
  rintro _ ⟨y, rfl⟩
  have hCC : Cᴴ * C.pinvᴴ = 1 := by
    rw [← conjTranspose_mul, pinv_mul_eq_one_of_rank_eq_card hC, conjTranspose_one]
  obtain ⟨z, hz⟩ : R₀.pinv *ᵥ (C.pinv *ᵥ y) ∈ LinearMap.range R₀ᴴ.mulVecLin := by
    rw [← SetLike.mem_coe, ← range_pinv_mulVecLin]; exact ⟨C.pinv *ᵥ y, rfl⟩
  refine ⟨C.pinvᴴ *ᵥ z, ?_⟩
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, conjTranspose_mul, Matrix.mul_assoc,
    hCC, Matrix.mul_one, ← mulVec_mulVec]; exact hz

/-- Range-projector simplification under full row rank of `R₀`:
`(C * R₀) * (R₀.pinv * C.pinv) = C * C.pinv`. -/
theorem mul_pinv_mul_of_full_rank {C : Matrix m r R} {R₀ : Matrix r n R}
    (hR₀ : R₀.rank = Fintype.card r) : (C * R₀) * (R₀.pinv * C.pinv) = C * C.pinv := by
  classical
  rw [Matrix.mul_assoc C R₀ (R₀.pinv * C.pinv), ← Matrix.mul_assoc R₀ R₀.pinv C.pinv,
    mul_pinv_eq_one_of_rank_eq_card hR₀, Matrix.one_mul]

/-- Row-space-projector simplification under full column rank of `C`:
`(R₀.pinv * C.pinv) * (C * R₀) = R₀.pinv * R₀`. -/
theorem pinv_mul_self_of_full_rank {C : Matrix m r R} {R₀ : Matrix r n R}
    (hC : C.rank = Fintype.card r) : (R₀.pinv * C.pinv) * (C * R₀) = R₀.pinv * R₀ := by
  classical
  rw [Matrix.mul_assoc R₀.pinv C.pinv (C * R₀), ← Matrix.mul_assoc C.pinv C R₀,
    pinv_mul_eq_one_of_rank_eq_card hC, Matrix.one_mul]

/-- **Reverse-order law for full-rank matrix products.** Over a star-ordered field `R`, if
`C : Matrix m r R` has full column rank `Fintype.card r` and `R₀ : Matrix r n R` has full row
rank `Fintype.card r`, then `(C * R₀).pinv = R₀.pinv * C.pinv`. -/
theorem pinv_mul_of_full_rank {C : Matrix m r R} {R₀ : Matrix r n R}
    (hC : C.rank = Fintype.card r) (hR₀ : R₀.rank = Fintype.card r) :
    (C * R₀).pinv = R₀.pinv * C.pinv := by
  have hrankC : (C * R₀).rank = C.rank := by
    rw [← rank_conjTranspose_of_field (C * R₀), conjTranspose_mul]
    have hR₀H : R₀ᴴ.rank = Fintype.card r := by rwa [rank_conjTranspose_of_field]
    rw [rank_mul_eq_right_of_rank_eq_card R₀ᴴ Cᴴ hR₀H, rank_conjTranspose_of_field]
  have hleft : (C * R₀) * (R₀.pinv * C.pinv) = (C * R₀) * (C * R₀).pinv := by
    rw [mul_pinv_mul_of_full_rank hR₀, mul_pinv_mul_eq_mul_pinv_of_rank_eq hrankC]
  have habsorb : (C * R₀).pinv * (C * R₀) * (R₀.pinv * C.pinv) = R₀.pinv * C.pinv := by
    refine eq_of_mulVec_eq fun x ↦ ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact pinv_mulVec_mulVec_of_mem_range_conjTranspose
      (range_pinv_mul_le_range_conjTranspose_mul hC (LinearMap.mem_range_self _ x))
  calc (C * R₀).pinv = (C * R₀).pinv * ((C * R₀) * (C * R₀).pinv) := by
        rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
    _ = (C * R₀).pinv * ((C * R₀) * (R₀.pinv * C.pinv)) := by rw [← hleft]
    _ = R₀.pinv * C.pinv := by rw [← Matrix.mul_assoc, habsorb]

end ReverseOrderLaw

/-! ### Concrete reverse-order law counterexample and non-full-rank example -/

section RoleExamples

private lemma finOneTwo_pinv_eq :
    (Matrix.of ![![(1 : ℝ), 0]]).pinv = Matrix.of ![![(1 : ℝ)], ![0]] := by
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
  have hCCt : C * Cᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [C, Matrix.mul_apply, Fin.sum_univ_two]
  have hCrank : C.rank = Fintype.card (Fin 1) := by
    rw [← isUnit_self_mul_conjTranspose_iff_rank_eq_card, conjTranspose_eq_transpose_of_trivial,
      hCCt]; exact isUnit_one
  rw [pinv_eq_of_row_rank_eq_card_transpose hCrank, hCCt, inv_one, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [C]

private lemma finTwoOne_pinv_eq :
    (Matrix.of ![![(1 : ℝ)], ![1]]).pinv = Matrix.of ![![(1 / 2 : ℝ), (1 / 2 : ℝ)]] := by
  let R₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
  have hRtR : R₀ᵀ * R₀ = Matrix.of ![![(2 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j; simp [R₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hRtRinv : (R₀ᵀ * R₀)⁻¹ = Matrix.of ![![(1 / 2 : ℝ)]] := by
    rw [hRtR]
    exact inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
  have hRrank : R₀.rank = Fintype.card (Fin 1) := by
    rw [← isUnit_conjTranspose_mul_self_iff_rank_eq_card, conjTranspose_eq_transpose_of_trivial,
      hRtR, isUnit_iff_isUnit_det]; exact isUnit_iff_ne_zero.mpr (by simp)
  rw [pinv_eq_of_col_rank_eq_card_transpose hRrank, hRtRinv]
  ext i j; fin_cases i; fin_cases j <;> simp [R₀, Matrix.mul_apply]

/-- Concrete `1 × 2` by `2 × 1` real counterexample showing that the reverse-order law
`(C * R₀).pinv = R₀.pinv * C.pinv` fails in general when `C` is full row rank and `R₀` is full
column rank: `(C * R₀).pinv = ![![1]]` whereas `R₀.pinv * C.pinv = ![![1 / 2]]`. -/
theorem rol_counterexample_fin_one_two :
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
    let R₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
    C.rank = 1 ∧ R₀.rank = 1 ∧ (C * R₀).pinv = Matrix.of ![![(1 : ℝ)]] ∧
      R₀.pinv * C.pinv = Matrix.of ![![(1 / 2 : ℝ)]] ∧ (C * R₀).pinv ≠ R₀.pinv * C.pinv := by
  intro C R₀
  have hCR : C * R₀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [C, R₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hCrank : C.rank = 1 := le_antisymm (by simpa using C.rank_le_card_height) <| by
    calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp
      _ ≤ C.rank := by rw [← hCR]; exact rank_mul_le_left C R₀
  have hRrank : R₀.rank = 1 := le_antisymm (by simpa using R₀.rank_le_card_width) <| by
    calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp
      _ ≤ R₀.rank := by rw [← hCR]; exact rank_mul_le_right C R₀
  have hCRpinv : (C * R₀).pinv = Matrix.of ![![(1 : ℝ)]] := by
    rw [hCR, pinv_one]; ext i j; fin_cases i; fin_cases j; simp
  have hprod : R₀.pinv * C.pinv = Matrix.of ![![(1 / 2 : ℝ)]] := by
    rw [finOneTwo_pinv_eq, finTwoOne_pinv_eq]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hCrank, hRrank, hCRpinv, hprod, fun h ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
  rw [hCRpinv, hprod] at h00; norm_num at h00

private lemma isMoorePenroseInverse_fin_two_real (A G : Matrix (Fin 2) (Fin 2) ℝ)
    (h1 : A * G * A = A) (h2 : G * A * G = G)
    (h3 : (A * G).IsSymm) (h4 : (G * A).IsSymm) : A.pinv = G :=
  pinv_eq_iff_isMoorePenroseInverse.mpr ⟨h1, h2, h3, h4⟩

/-- Non-full-rank `2 × 2` real example showing that full column/row rank of the factors is only
sufficient for the reverse-order law: for `C = ![![1, 1], ![1, 1]]` and
`R₀ = ![![1, 0], ![1, 0]]`, both `C.rank < 2` and `R₀.rank < 2`, yet
`(C * R₀).pinv = R₀.pinv * C.pinv = (1 / 4) • ![![1, 1], ![0, 0]]`. -/
theorem rol_nonfullrank_example :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
    let R₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![1, 0]]
    C.rank < 2 ∧ R₀.rank < 2 ∧
      (C * R₀).pinv = R₀.pinv * C.pinv ∧
      (C * R₀).pinv = (1 / 4 : ℝ) • Matrix.of ![![(1 : ℝ), 1], ![0, 0]] := by
  intro C R₀
  have hcol1 : (Matrix.of ![![(1 : ℝ)], ![1]]).rank < 2 := lt_of_le_of_lt
    (by simpa using (Matrix.of ![![(1 : ℝ)], ![1]]).rank_le_card_width) (by decide)
  have hCfact : C = Matrix.of ![![(1 : ℝ)], ![1]] * Matrix.of ![![(1 : ℝ), 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply]
  have hRfact : R₀ = Matrix.of ![![(1 : ℝ)], ![1]] * Matrix.of ![![(1 : ℝ), 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R₀, Matrix.mul_apply]
  have hCrank : C.rank < 2 := hCfact ▸ (rank_mul_le_left _ _).trans_lt hcol1
  have hRrank : R₀.rank < 2 := hRfact ▸ (rank_mul_le_left _ _).trans_lt hcol1
  let G_C : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
  let G_R : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of ![![(1 : ℝ), 1], ![0, 0]]
  let G_CR : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • Matrix.of ![![(1 : ℝ), 1], ![0, 0]]
  have hCpinv : C.pinv = G_C := isMoorePenroseInverse_fin_two_real C G_C
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [C, G_C, Matrix.mul_apply] <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [C, G_C, Matrix.mul_apply] <;> norm_num)
    (IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [C, G_C])
    (IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [C, G_C])
  have hRpinv : R₀.pinv = G_R := isMoorePenroseInverse_fin_two_real R₀ G_R
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [R₀, G_R, Matrix.mul_apply] <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [R₀, G_R, Matrix.mul_apply] <;> norm_num)
    (IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [R₀, G_R])
    (IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [R₀, G_R])
  have hCRpinv : (C * R₀).pinv = G_CR := isMoorePenroseInverse_fin_two_real (C * R₀) G_CR
    (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [C, R₀, G_CR, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [C, R₀, G_CR, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
    (IsHermitian.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [C, R₀, G_CR, Matrix.mul_apply, Fin.sum_univ_two])
    (IsHermitian.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [C, R₀, G_CR, Matrix.mul_apply, Fin.sum_univ_two])
  have hprod : R₀.pinv * C.pinv = G_CR := by
    rw [hRpinv, hCpinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [G_R, G_C, G_CR, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact ⟨hCrank, hRrank, hCRpinv.trans hprod.symm, hCRpinv⟩

end RoleExamples

end Papers.arxiv_2602_00386

end
