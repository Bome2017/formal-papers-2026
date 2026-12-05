module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał P. Karpowicz and Gilbert Strang, "Generalized Inverses of Matrix Products: From Fundamental
Subspaces to Randomized Decompositions", arXiv:2602.00386 (preprint dated 2026-01-30),
https://arxiv.org/abs/2602.00386. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_00386/README.md. -/

public import Papers.arxiv_2602_00386.Basic

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Greville's Reverse-Order Characterizations and the Corrected Product Formula

This module formalizes the second half of Section 2, all of Section 3, and the reverse-order-law
discussion of Section 7.1 of Karpowicz and Strang, *Generalized Inverses of Matrix Products: From
Fundamental Subspaces to Randomized Decompositions* (`arXiv:2602.00386v1`, preprint dated
2026-01-30): Greville's necessary and sufficient conditions for `(C * R₀).pinv = R₀.pinv * C.pinv`
in commutator, projector, range-inclusion, and two-sided projection forms (Section 2, Figure 3,
and Section 7.1), a concrete `2 × 2` real counterexample refuting the normal commutator
reformulation `Aᵀ * A * (B * Bᵀ) = B * Bᵀ * (Aᵀ * A)`, and the universally valid product formula
`A.pinv = (C.pinv * C * R₀).pinv * (C * R₀ * R₀.pinv).pinv` (Theorem 2 and Figure 4) together with
its subspace identities and worked `1 × 2` by `2 × 1` example.

## Main declarations

- `Papers.arxiv_2602_00386.pinv_mul_eq_iff_greville_commute`,
  `Papers.arxiv_2602_00386.pinv_mul_eq_iff_greville_proj`,
  `Papers.arxiv_2602_00386.pinv_mul_eq_iff_greville_range`,
  `Papers.arxiv_2602_00386.pinv_mul_eq_iff_greville_range_transpose`,
  `Papers.arxiv_2602_00386.pinv_mul_eq_iff_two_sided_proj`: equivalent necessary and sufficient
  characterizations of the reverse-order law `(C * R₀).pinv = R₀.pinv * C.pinv`.
- `Papers.arxiv_2602_00386.greville_normal_commute_counterexample`: invertible `2 × 2` real
  matrices `A, B` satisfying `(A * B).pinv = B.pinv * A.pinv` while `Aᵀ * A` and `B * Bᵀ` do not
  commute.
- `Papers.arxiv_2602_00386.range_pinv_mul_mul_pinv_right`,
  `Papers.arxiv_2602_00386.range_pinv_pinv_mul_self_mul`,
  `Papers.arxiv_2602_00386.ker_pinv_mul_mul_pinv_le_ker_pinv_mul`: range equalities and nullspace
  inclusion underlying the corrected product formula.
- `Papers.arxiv_2602_00386.pinv_mul_eq_pinv_proj`,
  `Papers.arxiv_2602_00386.pinv_eq_pinv_proj_of_eq_mul`,
  `Papers.arxiv_2602_00386.corrected_formula_example`: the universal product formula
  `(C * R₀).pinv = (C.pinv * C * R₀).pinv * (C * R₀ * R₀.pinv).pinv`, its factorization form for
  `A = C * R₀`, and the worked `1 × 2` by `2 × 1` verification.

## Source correspondence

* Section 2 (Greville's conditions, lines 407–454, Figure 3) & Section 7.1 (lines 1849–1859):
  `pinv_mul_eq_iff_greville_commute`, `pinv_mul_eq_iff_greville_proj`,
  `pinv_mul_eq_iff_greville_range`, `pinv_mul_eq_iff_greville_range_transpose`,
  `pinv_mul_eq_iff_two_sided_proj`, `greville_normal_commute_counterexample`.
* Section 3 (Theorem 2, Figure 4, lines 457–516):
  `range_pinv_mul_mul_pinv_right`, `range_pinv_pinv_mul_self_mul`,
  `ker_pinv_mul_mul_pinv_le_ker_pinv_mul`, `pinv_mul_eq_pinv_proj`,
  `pinv_eq_pinv_proj_of_eq_mul`, `corrected_formula_example`.

## Formalization notes

* Section 7.1 (line 1858, `arXiv:2602.00386v1`): the remark that Greville's range-inclusion
  conditions for `(A * B).pinv = B.pinv * A.pinv` are equivalent to
  `Aᴴ * A * (B * Bᴴ) = B * Bᴴ * (Aᴴ * A)` does not hold in general; the valid commutator
  characterization is `Commute (C.pinv * C) (R₀ * R₀ᴴ) ∧ Commute (Cᴴ * C) (R₀ * R₀.pinv)`
  (`pinv_mul_eq_iff_greville_commute`), and `greville_normal_commute_counterexample` exhibits
  invertible `2 × 2` real matrices `A, B` with `(A * B).pinv = B.pinv * A.pinv` and
  `Aᵀ * A * (B * Bᵀ) ≠ B * Bᵀ * (Aᵀ * A)`.
-/

public section

namespace Papers.arxiv_2602_00386

open Matrix

/-! ### Internal matrix helpers -/

private lemma eq_of_mulVec_eq {R k n : Type*} [Field R] [Fintype n] {M N : Matrix k n R}
    (h : ∀ x : n → R, M *ᵥ x = N *ᵥ x) : M = N := by
  classical
  ext i j
  simpa only [mulVec_single_one, col_apply] using congrFun (h (Pi.single j 1)) i

private lemma pinv_mul_self_mul_conjTranspose {R m n : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] (A : Matrix m n R) :
    A.pinv * A * Aᴴ = Aᴴ := by
  calc A.pinv * A * Aᴴ = (A.pinv * A)ᴴ * Aᴴ := by rw [(isHermitian_pinv_mul A).eq]
    _ = (A * A.pinv * A)ᴴ := by rw [← conjTranspose_mul, Matrix.mul_assoc]
    _ = Aᴴ := by rw [mul_pinv_mul_self]

private lemma conjTranspose_mul_mul_pinv {R m n : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] (A : Matrix m n R) :
    Aᴴ * (A * A.pinv) = Aᴴ := by
  calc Aᴴ * (A * A.pinv) = Aᴴ * (A * A.pinv)ᴴ := by rw [(isHermitian_mul_pinv A).eq]
    _ = (A * A.pinv * A)ᴴ := (conjTranspose_mul (A * A.pinv) A).symm
    _ = Aᴴ := by rw [mul_pinv_mul_self]

/-! ### Greville's necessary and sufficient conditions -/

section GrevilleConditions

variable {R m k n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype k] [Fintype n]

private lemma range_mul_conjTranspose_le_iff_proj {q : Type*} [Fintype q]
    (C : Matrix m k R) (M : Matrix k q R) :
    LinearMap.range M.mulVecLin ≤ LinearMap.range Cᴴ.mulVecLin ↔ C.pinv * C * M = M := by
  refine ⟨fun h ↦ eq_of_mulVec_eq fun x ↦ ?_, fun h ↦ ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact pinv_mulVec_mulVec_of_mem_range_conjTranspose (h (LinearMap.mem_range_self _ x))
  · rintro _ ⟨x, rfl⟩
    have hmem : (C.pinv * C * M) *ᵥ x ∈ LinearMap.range Cᴴ.mulVecLin := by
      rw [← range_pinv_mulVecLin, Matrix.mul_assoc, ← mulVec_mulVec]; exact ⟨(C * M) *ᵥ x, rfl⟩
    rwa [h] at hmem

private lemma range_le_range_iff_proj {q : Type*} [Fintype q]
    (R₀ : Matrix k n R) (M : Matrix k q R) :
    LinearMap.range M.mulVecLin ≤ LinearMap.range R₀.mulVecLin ↔ R₀ * R₀.pinv * M = M := by
  refine ⟨fun h ↦ eq_of_mulVec_eq fun x ↦ ?_, fun h ↦ ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact mulVec_pinv_mulVec_of_mem_range (h (LinearMap.mem_range_self _ x))
  · rintro _ ⟨x, rfl⟩
    refine ⟨(R₀.pinv * M) *ᵥ x, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, h]

private lemma proj_mul_conjTranspose_iff_commute (C : Matrix m k R) (R₀ : Matrix k n R) :
    C.pinv * C * (R₀ * R₀ᴴ * Cᴴ) = R₀ * R₀ᴴ * Cᴴ ↔ Commute (C.pinv * C) (R₀ * R₀ᴴ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hPXP : (C.pinv * C) * (R₀ * R₀ᴴ) * (C.pinv * C) = (R₀ * R₀ᴴ) * (C.pinv * C) := by
      calc (C.pinv * C) * (R₀ * R₀ᴴ) * (C.pinv * C)
          = (C.pinv * C) * (R₀ * R₀ᴴ) * (C.pinv * C)ᴴ := by rw [(isHermitian_pinv_mul C).eq]
        _ = (C.pinv * C * (R₀ * R₀ᴴ * Cᴴ)) * C.pinvᴴ := by
            rw [conjTranspose_mul C.pinv C]; simp only [Matrix.mul_assoc]
        _ = (R₀ * R₀ᴴ) * (C.pinv * C)ᴴ := by rw [h, Matrix.mul_assoc, ← conjTranspose_mul]
        _ = (R₀ * R₀ᴴ) * (C.pinv * C) := by rw [(isHermitian_pinv_mul C).eq]
    have hPP : (C.pinv * C) * (C.pinv * C) = C.pinv * C := by
      rw [← Matrix.mul_assoc (C.pinv * C), pinv_mul_self_mul_pinv]
    calc (C.pinv * C) * (R₀ * R₀ᴴ) = ((R₀ * R₀ᴴ) * (C.pinv * C))ᴴ := by
          rw [conjTranspose_mul, (isHermitian_pinv_mul C).eq,
            (isHermitian_mul_conjTranspose_self R₀).eq]
      _ = ((C.pinv * C) * (R₀ * R₀ᴴ) * (C.pinv * C))ᴴ := by rw [hPXP]
      _ = (C.pinv * C) * ((R₀ * R₀ᴴ) * (C.pinv * C)) := by
            rw [conjTranspose_mul _ (C.pinv * C), conjTranspose_mul (C.pinv * C) (R₀ * R₀ᴴ),
              (isHermitian_pinv_mul C).eq, (isHermitian_mul_conjTranspose_self R₀).eq]
      _ = (C.pinv * C) * ((C.pinv * C) * (R₀ * R₀ᴴ) * (C.pinv * C)) := by rw [hPXP]
      _ = (R₀ * R₀ᴴ) * (C.pinv * C) := by
            rw [← Matrix.mul_assoc (C.pinv * C), ← Matrix.mul_assoc (C.pinv * C), hPP, hPXP]
  · calc C.pinv * C * (R₀ * R₀ᴴ * Cᴴ) = ((R₀ * R₀ᴴ) * (C.pinv * C)) * Cᴴ := by
          rw [← Matrix.mul_assoc, h.eq]
      _ = R₀ * R₀ᴴ * Cᴴ := by rw [Matrix.mul_assoc, pinv_mul_self_mul_conjTranspose]

private lemma proj_mul_self_iff_commute (C : Matrix m k R) (R₀ : Matrix k n R) :
    R₀ * R₀.pinv * (Cᴴ * C * R₀) = Cᴴ * C * R₀ ↔ Commute (Cᴴ * C) (R₀ * R₀.pinv) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hQYQ : (R₀ * R₀.pinv) * (Cᴴ * C) * (R₀ * R₀.pinv) = (Cᴴ * C) * (R₀ * R₀.pinv) := by
      calc (R₀ * R₀.pinv) * (Cᴴ * C) * (R₀ * R₀.pinv)
          = (R₀ * R₀.pinv * (Cᴴ * C * R₀)) * R₀.pinv := by simp only [Matrix.mul_assoc]
        _ = (Cᴴ * C) * (R₀ * R₀.pinv) := by rw [h]; simp only [Matrix.mul_assoc]
    have hQQ : (R₀ * R₀.pinv) * (R₀ * R₀.pinv) = R₀ * R₀.pinv := by
      rw [← Matrix.mul_assoc (R₀ * R₀.pinv), mul_pinv_mul_self]
    calc (Cᴴ * C) * (R₀ * R₀.pinv)
        = (R₀ * R₀.pinv) * ((R₀ * R₀.pinv) * (Cᴴ * C) * (R₀ * R₀.pinv)) := by
            rw [← Matrix.mul_assoc (R₀ * R₀.pinv), ← Matrix.mul_assoc (R₀ * R₀.pinv), hQQ, hQYQ]
      _ = (R₀ * R₀.pinv) * ((Cᴴ * C) * (R₀ * R₀.pinv)) := by rw [hQYQ]
      _ = ((R₀ * R₀.pinv) * (Cᴴ * C) * (R₀ * R₀.pinv))ᴴ := by
            rw [conjTranspose_mul _ (R₀ * R₀.pinv), conjTranspose_mul (R₀ * R₀.pinv) (Cᴴ * C),
              (isHermitian_mul_pinv R₀).eq, (isHermitian_conjTranspose_mul_self C).eq]
      _ = (R₀ * R₀.pinv) * (Cᴴ * C) := by
            rw [hQYQ, conjTranspose_mul, (isHermitian_mul_pinv R₀).eq,
              (isHermitian_conjTranspose_mul_self C).eq]
  · calc R₀ * R₀.pinv * (Cᴴ * C * R₀) = ((Cᴴ * C) * (R₀ * R₀.pinv)) * R₀ := by
          rw [← Matrix.mul_assoc, h.eq.symm]
      _ = Cᴴ * C * R₀ := by rw [Matrix.mul_assoc, mul_pinv_mul_self]

private lemma commute_proj_of_commute_gram (C : Matrix m k R) (R₀ : Matrix k n R)
    (h : Commute (C.pinv * C) (R₀ * R₀ᴴ)) : Commute (C.pinv * C) (R₀ * R₀.pinv) := by
  have hrank : (R₀ * R₀ᴴ).rank = R₀.rank := by
    have hr := rank_conjTranspose_mul_self R₀ᴴ
    rwa [conjTranspose_conjTranspose, rank_conjTranspose_of_field] at hr
  have hrange : LinearMap.range (R₀ * R₀ᴴ).mulVecLin = LinearMap.range R₀.mulVecLin :=
    (range_mul_eq_range_iff_rank_eq R₀ R₀ᴴ).mpr hrank
  have hQPQ :
      (R₀ * R₀.pinv) * ((C.pinv * C) * (R₀ * R₀.pinv)) = (C.pinv * C) * (R₀ * R₀.pinv) := by
    refine eq_of_mulVec_eq fun w ↦ ?_
    obtain ⟨z, hz⟩ : (R₀ * R₀.pinv) *ᵥ w ∈ LinearMap.range (R₀ * R₀ᴴ).mulVecLin := by
      rw [hrange]; exact ⟨R₀.pinv *ᵥ w, by rw [mulVecLin_apply, mulVec_mulVec]⟩
    have hPQw : (C.pinv * C * (R₀ * R₀.pinv)) *ᵥ w ∈ LinearMap.range R₀.mulVecLin := by
      rw [← hrange, ← mulVec_mulVec]; refine ⟨(C.pinv * C) *ᵥ z, ?_⟩
      rw [mulVecLin_apply, ← hz, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← h.eq]
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact mulVec_pinv_mulVec_of_mem_range hPQw
  have hconj := congrArg conjTranspose hQPQ
  rw [conjTranspose_mul (R₀ * R₀.pinv) _, conjTranspose_mul (C.pinv * C) (R₀ * R₀.pinv),
    (isHermitian_pinv_mul C).eq, (isHermitian_mul_pinv R₀).eq] at hconj
  calc (C.pinv * C) * (R₀ * R₀.pinv) = (R₀ * R₀.pinv) * ((C.pinv * C) * (R₀ * R₀.pinv)) :=
        hQPQ.symm
    _ = (R₀ * R₀.pinv) * (C.pinv * C) * (R₀ * R₀.pinv) := (Matrix.mul_assoc _ _ _).symm
    _ = (R₀ * R₀.pinv) * (C.pinv * C) := hconj

private lemma pinv_mul_eq_of_commute (C : Matrix m k R) (R₀ : Matrix k n R)
    (h1 : Commute (C.pinv * C) (R₀ * R₀ᴴ)) (h2 : Commute (Cᴴ * C) (R₀ * R₀.pinv)) :
    (C * R₀).pinv = R₀.pinv * C.pinv := by
  have hPQ := (commute_proj_of_commute_gram C R₀ h1).eq
  have hGA_eq : R₀.pinv * (C.pinv * C) * R₀ = R₀ᴴ * (C.pinv * C) * R₀.pinvᴴ := by
    calc R₀.pinv * (C.pinv * C) * R₀
        = R₀.pinv * (C.pinv * C) * (R₀ * R₀.pinv * R₀) := by rw [mul_pinv_mul_self]
      _ = R₀.pinv * ((C.pinv * C) * (R₀ * R₀ᴴ)) * R₀.pinvᴴ := by
            rw [Matrix.mul_assoc R₀ R₀.pinv R₀, ← (isHermitian_pinv_mul R₀).eq,
              conjTranspose_mul R₀.pinv R₀]; simp only [Matrix.mul_assoc]
      _ = (R₀.pinv * R₀ * R₀ᴴ) * (C.pinv * C) * R₀.pinvᴴ := by
            rw [h1.eq]; simp only [Matrix.mul_assoc]
      _ = R₀ᴴ * (C.pinv * C) * R₀.pinvᴴ := by rw [pinv_mul_self_mul_conjTranspose]
  have hGA_herm : (R₀.pinv * C.pinv * (C * R₀)).IsHermitian := by
    calc (R₀.pinv * C.pinv * (C * R₀))ᴴ = R₀ᴴ * (C.pinv * C) * R₀.pinvᴴ := by
          rw [Matrix.mul_assoc R₀.pinv C.pinv (C * R₀), ← Matrix.mul_assoc C.pinv C R₀,
            conjTranspose_mul R₀.pinv _, conjTranspose_mul (C.pinv * C) R₀,
            (isHermitian_pinv_mul C).eq, Matrix.mul_assoc]
      _ = R₀.pinv * C.pinv * (C * R₀) := by rw [← hGA_eq]; simp only [Matrix.mul_assoc]
  have hAG_eq : C * (R₀ * R₀.pinv) * C.pinv = C.pinvᴴ * (R₀ * R₀.pinv) * Cᴴ := by
    calc C * (R₀ * R₀.pinv) * C.pinv
        = (C * C.pinv * C) * (R₀ * R₀.pinv) * C.pinv := by rw [mul_pinv_mul_self]
      _ = (C * C.pinv)ᴴ * C * (R₀ * R₀.pinv) * C.pinv := by rw [(isHermitian_mul_pinv C).eq]
      _ = C.pinvᴴ * ((Cᴴ * C) * (R₀ * R₀.pinv)) * C.pinv := by
            rw [conjTranspose_mul C C.pinv]; simp only [Matrix.mul_assoc]
      _ = C.pinvᴴ * (R₀ * R₀.pinv) * (Cᴴ * C * C.pinv) := by
            rw [h2.eq]; simp only [Matrix.mul_assoc]
      _ = C.pinvᴴ * (R₀ * R₀.pinv) * Cᴴ := by rw [conjTranspose_mul_self_mul_pinv]
  have hAG_herm : (C * R₀ * (R₀.pinv * C.pinv)).IsHermitian := by
    calc (C * R₀ * (R₀.pinv * C.pinv))ᴴ = C.pinvᴴ * (R₀ * R₀.pinv) * Cᴴ := by
          rw [Matrix.mul_assoc C R₀ (R₀.pinv * C.pinv), ← Matrix.mul_assoc R₀ R₀.pinv C.pinv,
            conjTranspose_mul C _, conjTranspose_mul (R₀ * R₀.pinv) C.pinv,
            (isHermitian_mul_pinv R₀).eq]
      _ = C * R₀ * (R₀.pinv * C.pinv) := by rw [← hAG_eq]; simp only [Matrix.mul_assoc]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, hAG_herm, hGA_herm⟩
  · calc (C * R₀) * (R₀.pinv * C.pinv) * (C * R₀)
        = C * R₀ * (R₀.pinv * (C.pinv * C) * R₀) := by simp only [Matrix.mul_assoc]
      _ = C * R₀ * (R₀ᴴ * (C.pinv * C) * R₀.pinvᴴ) := by rw [hGA_eq]
      _ = C * ((R₀ * R₀ᴴ) * (C.pinv * C)) * R₀.pinvᴴ := by simp only [Matrix.mul_assoc]
      _ = C * ((C.pinv * C) * (R₀ * R₀ᴴ)) * R₀.pinvᴴ := by rw [h1.eq]
      _ = (C * C.pinv * C) * R₀ * (R₀.pinv * R₀)ᴴ := by
          rw [conjTranspose_mul R₀.pinv R₀]; simp only [Matrix.mul_assoc]
      _ = C * R₀ := by
          rw [mul_pinv_mul_self, (isHermitian_pinv_mul R₀).eq, Matrix.mul_assoc C R₀,
            ← Matrix.mul_assoc R₀ R₀.pinv R₀, mul_pinv_mul_self]
  · calc (R₀.pinv * C.pinv) * (C * R₀) * (R₀.pinv * C.pinv)
        = R₀.pinv * ((C.pinv * C) * (R₀ * R₀.pinv)) * C.pinv := by simp only [Matrix.mul_assoc]
      _ = (R₀.pinv * R₀ * R₀.pinv) * (C.pinv * C * C.pinv) := by
          rw [hPQ]; simp only [Matrix.mul_assoc]
      _ = R₀.pinv * C.pinv := by rw [pinv_mul_self_mul_pinv, pinv_mul_self_mul_pinv]

private lemma proj_mul_conjTranspose_of_pinv_mul_eq (C : Matrix m k R) (R₀ : Matrix k n R)
    (h : (C * R₀).pinv = R₀.pinv * C.pinv) :
    C.pinv * C * (R₀ * (C * R₀)ᴴ) = R₀ * (C * R₀)ᴴ := by
  have hQM : (R₀ * R₀.pinv) * (R₀ * (C * R₀)ᴴ) = R₀ * (C * R₀)ᴴ := by
    rw [← Matrix.mul_assoc (R₀ * R₀.pinv) R₀, mul_pinv_mul_self]
  have hQPM : (R₀ * R₀.pinv) * (C.pinv * C) * (R₀ * (C * R₀)ᴴ) = R₀ * (C * R₀)ᴴ := by
    have hA := pinv_mul_self_mul_conjTranspose (C * R₀); rw [h] at hA
    calc (R₀ * R₀.pinv) * (C.pinv * C) * (R₀ * (C * R₀)ᴴ)
        = R₀ * ((R₀.pinv * C.pinv) * (C * R₀) * (C * R₀)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = R₀ * (C * R₀)ᴴ := by rw [hA]
  have hMPM : (R₀ * (C * R₀)ᴴ)ᴴ * (C.pinv * C) * (R₀ * (C * R₀)ᴴ) =
      (R₀ * (C * R₀)ᴴ)ᴴ * (R₀ * (C * R₀)ᴴ) := by
    calc (R₀ * (C * R₀)ᴴ)ᴴ * (C.pinv * C) * (R₀ * (C * R₀)ᴴ)
        = (R₀ * (C * R₀)ᴴ)ᴴ * ((C.pinv * C) * ((R₀ * R₀.pinv) * (R₀ * (C * R₀)ᴴ))) := by
            rw [hQM, Matrix.mul_assoc]
      _ = (R₀ * (C * R₀)ᴴ)ᴴ * ((C.pinv * C)ᴴ * (R₀ * R₀.pinv)ᴴ) * (R₀ * (C * R₀)ᴴ) := by
            rw [(isHermitian_pinv_mul C).eq, (isHermitian_mul_pinv R₀).eq]
            simp only [Matrix.mul_assoc]
      _ = ((R₀ * R₀.pinv) * (C.pinv * C) * (R₀ * (C * R₀)ᴴ))ᴴ * (R₀ * (C * R₀)ᴴ) := by
            rw [conjTranspose_mul ((R₀ * R₀.pinv) * (C.pinv * C)) _,
              conjTranspose_mul (R₀ * R₀.pinv) (C.pinv * C)]
      _ = (R₀ * (C * R₀)ᴴ)ᴴ * (R₀ * (C * R₀)ᴴ) := by rw [hQPM]
  have hPP : (C.pinv * C) * (C.pinv * C) = C.pinv * C := by
    rw [← Matrix.mul_assoc (C.pinv * C), pinv_mul_self_mul_pinv]
  have hgram : (R₀ * (C * R₀)ᴴ - C.pinv * C * (R₀ * (C * R₀)ᴴ))ᴴ *
      (R₀ * (C * R₀)ᴴ - C.pinv * C * (R₀ * (C * R₀)ᴴ)) = 0 := by
    calc (R₀ * (C * R₀)ᴴ - C.pinv * C * (R₀ * (C * R₀)ᴴ))ᴴ *
          (R₀ * (C * R₀)ᴴ - C.pinv * C * (R₀ * (C * R₀)ᴴ))
        = ((R₀ * (C * R₀)ᴴ)ᴴ - (R₀ * (C * R₀)ᴴ)ᴴ * (C.pinv * C)) *
            (R₀ * (C * R₀)ᴴ - C.pinv * C * (R₀ * (C * R₀)ᴴ)) := by
            rw [conjTranspose_sub, conjTranspose_mul (C.pinv * C) _, (isHermitian_pinv_mul C).eq]
      _ = ((R₀ * (C * R₀)ᴴ)ᴴ * (R₀ * (C * R₀)ᴴ) -
              (R₀ * (C * R₀)ᴴ)ᴴ * (C.pinv * C * (R₀ * (C * R₀)ᴴ))) -
            ((R₀ * (C * R₀)ᴴ)ᴴ * (C.pinv * C) * (R₀ * (C * R₀)ᴴ) -
              (R₀ * (C * R₀)ᴴ)ᴴ * (C.pinv * C) * (C.pinv * C * (R₀ * (C * R₀)ᴴ))) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      _ = 0 := by
            rw [← Matrix.mul_assoc _ (C.pinv * C), hMPM, Matrix.mul_assoc _ (C.pinv * C),
              ← Matrix.mul_assoc (C.pinv * C), hPP, ← Matrix.mul_assoc _ (C.pinv * C), hMPM,
              sub_self]
  exact (sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hgram)).symm

/-- **Greville's reverse-order characterization (commutator form).** Over a star-ordered field
`R`, `(C * R₀).pinv = R₀.pinv * C.pinv` if and only if the orthogonal projectors `C.pinv * C` and
`R₀ * R₀.pinv` commute with `R₀ * R₀ᴴ` and `Cᴴ * C`, respectively. -/
theorem pinv_mul_eq_iff_greville_commute (C : Matrix m k R) (R₀ : Matrix k n R) :
    (C * R₀).pinv = R₀.pinv * C.pinv ↔
      Commute (C.pinv * C) (R₀ * R₀ᴴ) ∧ Commute (Cᴴ * C) (R₀ * R₀.pinv) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ pinv_mul_eq_of_commute C R₀ h1 h2⟩
  · have hproj := proj_mul_conjTranspose_of_pinv_mul_eq C R₀ h
    rw [conjTranspose_mul, ← Matrix.mul_assoc R₀] at hproj
    exact (proj_mul_conjTranspose_iff_commute C R₀).mp hproj
  · have hconj : (R₀ᴴ * Cᴴ).pinv = Cᴴ.pinv * R₀ᴴ.pinv := by
      rw [← conjTranspose_mul, pinv_conjTranspose, pinv_conjTranspose, pinv_conjTranspose,
        ← conjTranspose_mul, h]
    have hproj : R₀ * R₀.pinv * (Cᴴ * C * R₀) = Cᴴ * C * R₀ := by
      simpa only [pinv_conjTranspose, ← conjTranspose_mul, (isHermitian_mul_pinv R₀).eq,
        conjTranspose_conjTranspose, Matrix.mul_assoc] using
        proj_mul_conjTranspose_of_pinv_mul_eq R₀ᴴ Cᴴ hconj
    exact (proj_mul_self_iff_commute C R₀).mp hproj

/-- **Greville's reverse-order characterization (projection form).** Over a star-ordered field
`R`, `(C * R₀).pinv = R₀.pinv * C.pinv` if and only if `C.pinv * C * (R₀ * (C * R₀)ᴴ) =
R₀ * (C * R₀)ᴴ` and `R₀ * R₀.pinv * (Cᴴ * (C * R₀)) = Cᴴ * (C * R₀)`. -/
theorem pinv_mul_eq_iff_greville_proj (C : Matrix m k R) (R₀ : Matrix k n R) :
    (C * R₀).pinv = R₀.pinv * C.pinv ↔
      C.pinv * C * (R₀ * (C * R₀)ᴴ) = R₀ * (C * R₀)ᴴ ∧
        R₀ * R₀.pinv * (Cᴴ * (C * R₀)) = Cᴴ * (C * R₀) := by
  rw [pinv_mul_eq_iff_greville_commute, ← proj_mul_conjTranspose_iff_commute,
    ← proj_mul_self_iff_commute, conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- **Greville's reverse-order characterization (range-inclusion form).** Over a star-ordered
field `R`, `(C * R₀).pinv = R₀.pinv * C.pinv` if and only if
`LinearMap.range (R₀ * R₀ᴴ * Cᴴ).mulVecLin ≤ LinearMap.range Cᴴ.mulVecLin` and
`LinearMap.range (Cᴴ * C * R₀).mulVecLin ≤ LinearMap.range R₀.mulVecLin`. -/
theorem pinv_mul_eq_iff_greville_range (C : Matrix m k R) (R₀ : Matrix k n R) :
    (C * R₀).pinv = R₀.pinv * C.pinv ↔
      LinearMap.range (R₀ * R₀ᴴ * Cᴴ).mulVecLin ≤ LinearMap.range Cᴴ.mulVecLin ∧
        LinearMap.range (Cᴴ * C * R₀).mulVecLin ≤ LinearMap.range R₀.mulVecLin := by
  rw [pinv_mul_eq_iff_greville_commute, ← proj_mul_conjTranspose_iff_commute,
    ← proj_mul_self_iff_commute, range_mul_conjTranspose_le_iff_proj, range_le_range_iff_proj]

/-- **Greville's reverse-order characterization (trivial-star transpose range-inclusion form).**
Over a star-ordered field `R` with trivial star involution, `(C * R₀).pinv = R₀.pinv * C.pinv` if
and only if `LinearMap.range (R₀ * R₀ᵀ * Cᵀ).mulVecLin ≤ LinearMap.range Cᵀ.mulVecLin` and
`LinearMap.range (Cᵀ * C * R₀).mulVecLin ≤ LinearMap.range R₀.mulVecLin`. -/
theorem pinv_mul_eq_iff_greville_range_transpose [TrivialStar R]
    (C : Matrix m k R) (R₀ : Matrix k n R) :
    (C * R₀).pinv = R₀.pinv * C.pinv ↔
      LinearMap.range (R₀ * R₀ᵀ * Cᵀ).mulVecLin ≤ LinearMap.range Cᵀ.mulVecLin ∧
        LinearMap.range (Cᵀ * C * R₀).mulVecLin ≤ LinearMap.range R₀.mulVecLin := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_mul_eq_iff_greville_range C R₀

/-- **Two-sided projection characterization of the reverse-order law.** Over a star-ordered field
`R`, `(C * R₀).pinv = R₀.pinv * C.pinv` if and only if
`C.pinv * C * (R₀ * R₀ᴴ * Cᴴ * C) * (R₀ * R₀.pinv) = R₀ * R₀ᴴ * Cᴴ * C`. -/
theorem pinv_mul_eq_iff_two_sided_proj (C : Matrix m k R) (R₀ : Matrix k n R) :
    (C * R₀).pinv = R₀.pinv * C.pinv ↔
      C.pinv * C * (R₀ * R₀ᴴ * Cᴴ * C) * (R₀ * R₀.pinv) = R₀ * R₀ᴴ * Cᴴ * C := by
  rw [pinv_mul_eq_iff_greville_commute]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · calc C.pinv * C * (R₀ * R₀ᴴ * Cᴴ * C) * (R₀ * R₀.pinv)
        = (C.pinv * C * (R₀ * R₀ᴴ)) * (Cᴴ * C) * (R₀ * R₀.pinv) := by
            simp only [Matrix.mul_assoc]
      _ = ((R₀ * R₀ᴴ) * (C.pinv * C)) * (Cᴴ * C) * (R₀ * R₀.pinv) := by rw [h1.eq]
      _ = (R₀ * R₀ᴴ) * (C.pinv * C * Cᴴ * C) * (R₀ * R₀.pinv) := by
            simp only [Matrix.mul_assoc]
      _ = (R₀ * R₀ᴴ) * ((Cᴴ * C) * (R₀ * R₀.pinv)) := by
            rw [pinv_mul_self_mul_conjTranspose, Matrix.mul_assoc]
      _ = R₀ * (R₀ᴴ * (R₀ * R₀.pinv)) * (Cᴴ * C) := by
            rw [h2.eq]; simp only [Matrix.mul_assoc]
      _ = R₀ * R₀ᴴ * Cᴴ * C := by
            rw [conjTranspose_mul_mul_pinv]; simp only [Matrix.mul_assoc]
  · have hleft : C.pinv * C * (R₀ * R₀ᴴ * Cᴴ * C) = R₀ * R₀ᴴ * Cᴴ * C := by
      calc C.pinv * C * (R₀ * R₀ᴴ * Cᴴ * C)
          = C.pinv * C * (C.pinv * C * (R₀ * R₀ᴴ * Cᴴ * C) * (R₀ * R₀.pinv)) := by rw [h]
        _ = (C.pinv * C * C.pinv) * C * (R₀ * R₀ᴴ * Cᴴ * C) * (R₀ * R₀.pinv) := by
              simp only [Matrix.mul_assoc]
        _ = R₀ * R₀ᴴ * Cᴴ * C := by rw [pinv_mul_self_mul_pinv, h]
    have hproj : C.pinv * C * (R₀ * R₀ᴴ * Cᴴ) = R₀ * R₀ᴴ * Cᴴ := by
      calc C.pinv * C * (R₀ * R₀ᴴ * Cᴴ)
          = C.pinv * C * (R₀ * R₀ᴴ * (Cᴴ * C * C.pinv)) := by
              rw [conjTranspose_mul_self_mul_pinv]
        _ = (C.pinv * C * (R₀ * R₀ᴴ * Cᴴ * C)) * C.pinv := by simp only [Matrix.mul_assoc]
        _ = R₀ * R₀ᴴ * (Cᴴ * C * C.pinv) := by rw [hleft]; simp only [Matrix.mul_assoc]
        _ = R₀ * R₀ᴴ * Cᴴ := by rw [conjTranspose_mul_self_mul_pinv]
    exact (proj_mul_conjTranspose_iff_commute C R₀).mp hproj
  · have hright : (R₀ * R₀ᴴ * Cᴴ * C) * (R₀ * R₀.pinv) = R₀ * R₀ᴴ * Cᴴ * C := by
      calc (R₀ * R₀ᴴ * Cᴴ * C) * (R₀ * R₀.pinv)
          = (C.pinv * C * (R₀ * R₀ᴴ * Cᴴ * C) * (R₀ * R₀.pinv)) * (R₀ * R₀.pinv) := by rw [h]
        _ = C.pinv * C * (R₀ * R₀ᴴ * Cᴴ * C) * (R₀ * (R₀.pinv * R₀ * R₀.pinv)) := by
              simp only [Matrix.mul_assoc]
        _ = R₀ * R₀ᴴ * Cᴴ * C := by rw [pinv_mul_self_mul_pinv, h]
    have hconj : R₀ᴴ * (Cᴴ * C) * (R₀ * R₀.pinv) = R₀ᴴ * (Cᴴ * C) := by
      calc R₀ᴴ * (Cᴴ * C) * (R₀ * R₀.pinv)
          = (R₀.pinv * R₀ * R₀ᴴ) * (Cᴴ * C) * (R₀ * R₀.pinv) := by
              rw [pinv_mul_self_mul_conjTranspose]
        _ = R₀.pinv * ((R₀ * R₀ᴴ * Cᴴ * C) * (R₀ * R₀.pinv)) := by simp only [Matrix.mul_assoc]
        _ = (R₀.pinv * R₀ * R₀ᴴ) * (Cᴴ * C) := by rw [hright]; simp only [Matrix.mul_assoc]
        _ = R₀ᴴ * (Cᴴ * C) := by rw [pinv_mul_self_mul_conjTranspose]
    have hproj : R₀ * R₀.pinv * (Cᴴ * C * R₀) = Cᴴ * C * R₀ := by
      have h2' := congrArg conjTranspose hconj
      simpa only [conjTranspose_mul, (isHermitian_mul_pinv R₀).eq,
        (isHermitian_conjTranspose_mul_self C).eq, conjTranspose_conjTranspose,
        Matrix.mul_assoc] using h2'
    exact (proj_mul_self_iff_commute C R₀).mp hproj

/-- Concrete `2 × 2` real counterexample showing that `(A * B).pinv = B.pinv * A.pinv` does not
imply `Aᵀ * A * (B * Bᵀ) = B * Bᵀ * (Aᵀ * A)`: both `A = ![![1, 1], ![0, 1]]` and
`B = ![![1, 0], ![0, 2]]` are invertible, yet `Aᵀ * A` and `B * Bᵀ` fail to commute. -/
theorem greville_normal_commute_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 2]]
    (A * B).pinv = B.pinv * A.pinv ∧ Aᵀ * A * (B * Bᵀ) ≠ B * Bᵀ * (Aᵀ * A) := by
  intro A B
  have hArank : A.rank = Fintype.card (Fin 2) := (rank_eq_card_iff_mulVec_injective A).mpr
    fun x y hxy ↦ by
      have hx0 := congrFun hxy 0; have hx1 := congrFun hxy 1
      simp [A, mulVec, dotProduct, Fin.sum_univ_two] at hx0 hx1
      ext i; fin_cases i <;> simp <;> linarith
  have hBrank : B.rank = Fintype.card (Fin 2) := (rank_eq_card_iff_vecMul_injective B).mpr
    fun x y hxy ↦ by
      have hx0 := congrFun hxy 0; have hx1 := congrFun hxy 1
      simp [B, vecMul, dotProduct, Fin.sum_univ_two] at hx0 hx1
      ext i; fin_cases i <;> simp <;> linarith
  refine ⟨pinv_mul_of_full_rank hArank hBrank, fun h ↦ ?_⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
  simp only [A, B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_two] at h01; norm_num at h01

end GrevilleConditions

/-! ### The universally valid product formula -/

section CorrectedFormula

variable {R m k n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype k] [Fintype n]

/-- Range identity for the right factor of the corrected product formula:
`LinearMap.range (C * R₀ * R₀.pinv).pinv.mulVecLin =
LinearMap.range (R₀ * R₀.pinv * Cᴴ).mulVecLin`. -/
theorem range_pinv_mul_mul_pinv_right (C : Matrix m k R) (R₀ : Matrix k n R) :
    LinearMap.range (C * R₀ * R₀.pinv).pinv.mulVecLin =
      LinearMap.range (R₀ * R₀.pinv * Cᴴ).mulVecLin := by
  rw [range_pinv_mulVecLin, Matrix.mul_assoc C R₀ R₀.pinv,
    conjTranspose_mul, (isHermitian_mul_pinv R₀).eq]

/-- Range identity for the left factor of the corrected product formula:
`LinearMap.range (C.pinv * C * R₀).pinv.mulVecLin = LinearMap.range (C * R₀)ᴴ.mulVecLin`. -/
theorem range_pinv_pinv_mul_self_mul (C : Matrix m k R) (R₀ : Matrix k n R) :
    LinearMap.range (C.pinv * C * R₀).pinv.mulVecLin =
      LinearMap.range (C * R₀)ᴴ.mulVecLin := by
  rw [range_pinv_mulVecLin, conjTranspose_mul, (isHermitian_pinv_mul C).eq]
  ext x; simp only [LinearMap.mem_range, mulVecLin_apply, conjTranspose_mul]; refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz⟩ : (C.pinv * C) *ᵥ y ∈ LinearMap.range Cᴴ.mulVecLin := by
      rw [← SetLike.mem_coe, ← range_pinv_mulVecLin, ← mulVec_mulVec]; exact ⟨C *ᵥ y, rfl⟩
    exact ⟨z, by rw [← mulVec_mulVec, ← mulVec_mulVec, ← hz, mulVecLin_apply]⟩
  · rintro ⟨y, rfl⟩; refine ⟨Cᴴ *ᵥ y, ?_⟩
    rw [mulVec_mulVec, Matrix.mul_assoc R₀ᴴ (C.pinv * C) Cᴴ, pinv_mul_self_mul_conjTranspose]

/-- Nullspace inclusion for the corrected product formula:
`LinearMap.ker (C * R₀ * R₀.pinv).pinv.mulVecLin ≤ LinearMap.ker (C * R₀).pinv.mulVecLin`. -/
theorem ker_pinv_mul_mul_pinv_le_ker_pinv_mul (C : Matrix m k R) (R₀ : Matrix k n R) :
    LinearMap.ker (C * R₀ * R₀.pinv).pinv.mulVecLin ≤
      LinearMap.ker (C * R₀).pinv.mulVecLin := by
  intro b hb; rw [ker_pinv_mulVecLin] at hb ⊢
  simp only [LinearMap.mem_ker, mulVecLin_apply] at hb ⊢
  rw [Matrix.mul_assoc C R₀ R₀.pinv, conjTranspose_mul, (isHermitian_mul_pinv R₀).eq] at hb
  calc (C * R₀)ᴴ *ᵥ b = (R₀ᴴ * (R₀ * R₀.pinv * Cᴴ)) *ᵥ b := by
        rw [conjTranspose_mul, ← Matrix.mul_assoc R₀ᴴ, conjTranspose_mul_mul_pinv R₀]
    _ = R₀ᴴ *ᵥ ((R₀ * R₀.pinv * Cᴴ) *ᵥ b) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hb, mulVec_zero]

/-- **Universally valid Moore–Penrose pseudoinverse formula for a matrix product.** Over a
star-ordered field `R`, for arbitrary composable matrices `C : Matrix m k R` and
`R₀ : Matrix k n R`, `(C * R₀).pinv = (C.pinv * C * R₀).pinv * (C * R₀ * R₀.pinv).pinv`. -/
theorem pinv_mul_eq_pinv_proj (C : Matrix m k R) (R₀ : Matrix k n R) :
    (C * R₀).pinv = (C.pinv * C * R₀).pinv * (C * R₀ * R₀.pinv).pinv := by
  let A : Matrix m n R := C * R₀
  let B : Matrix k n R := C.pinv * C * R₀
  let D : Matrix m k R := C * R₀ * R₀.pinv
  have hAB : C * B = A := by simp only [B, A, ← Matrix.mul_assoc, mul_pinv_mul_self]
  have hAD : D * R₀ = A := by
    calc D * R₀ = C * (R₀ * R₀.pinv * R₀) := by simp only [D, Matrix.mul_assoc]
      _ = A := by rw [mul_pinv_mul_self]
  have hDrange : LinearMap.range D.mulVecLin = LinearMap.range A.mulVecLin := le_antisymm
    (by rw [show D = A * R₀.pinv from rfl, mulVecLin_mul]
        exact LinearMap.range_comp_le_range R₀.pinv.mulVecLin A.mulVecLin)
    (by rw [← hAD, mulVecLin_mul]; exact LinearMap.range_comp_le_range R₀.mulVecLin D.mulVecLin)
  have hBker : LinearMap.ker B.mulVecLin = LinearMap.ker A.mulVecLin := by
    ext x; simp only [LinearMap.mem_ker, mulVecLin_apply]
    refine ⟨fun hx ↦ by rw [← hAB, ← mulVec_mulVec, hx, mulVec_zero], fun hx ↦ ?_⟩
    calc B *ᵥ x = C.pinv *ᵥ (A *ᵥ x) := by simp only [B, A, Matrix.mul_assoc, mulVec_mulVec]
      _ = 0 := by rw [hx, mulVec_zero]
  have hBBP : B * B.pinv * (C.pinv * C) = B * B.pinv := by
    have hPB : (C.pinv * C) * B = B := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (C.pinv * C), pinv_mul_self_mul_pinv]
    calc B * B.pinv * (C.pinv * C) = ((C.pinv * C) * (B * B.pinv))ᴴ := by
          rw [conjTranspose_mul, (isHermitian_mul_pinv B).eq, (isHermitian_pinv_mul C).eq]
      _ = B * B.pinv := by rw [← Matrix.mul_assoc, hPB, (isHermitian_mul_pinv B).eq]
  have hQD : (R₀ * R₀.pinv) * D.pinv = D.pinv := by
    have hDQ : D * (R₀ * R₀.pinv) = D := by
      dsimp only [D]; rw [Matrix.mul_assoc C R₀ R₀.pinv, Matrix.mul_assoc C,
        ← Matrix.mul_assoc (R₀ * R₀.pinv) R₀ R₀.pinv, mul_pinv_mul_self]
    have hQDD : (R₀ * R₀.pinv) * (D.pinv * D) = D.pinv * D := by
      calc (R₀ * R₀.pinv) * (D.pinv * D) = ((D.pinv * D) * (R₀ * R₀.pinv))ᴴ := by
            rw [conjTranspose_mul, (isHermitian_pinv_mul D).eq, (isHermitian_mul_pinv R₀).eq]
        _ = D.pinv * D := by rw [Matrix.mul_assoc, hDQ, (isHermitian_pinv_mul D).eq]
    calc (R₀ * R₀.pinv) * D.pinv
        = (R₀ * R₀.pinv) * (D.pinv * D * D.pinv) := by rw [pinv_mul_self_mul_pinv]
      _ = ((R₀ * R₀.pinv) * (D.pinv * D)) * D.pinv := by
          rw [← Matrix.mul_assoc (R₀ * R₀.pinv) (D.pinv * D) D.pinv]
      _ = D.pinv := by rw [hQDD, pinv_mul_self_mul_pinv]
  have hAG : A * (B.pinv * D.pinv) = A * A.pinv := by
    calc A * (B.pinv * D.pinv)
        = C * (B * B.pinv) * ((R₀ * R₀.pinv) * D.pinv) := by
          rw [← hAB, hQD]; simp only [Matrix.mul_assoc]
      _ = C * (B * B.pinv * (C.pinv * C)) * R₀ * R₀.pinv * D.pinv := by
          rw [hBBP]; simp only [Matrix.mul_assoc]
      _ = (C * (B * B.pinv * B) * R₀.pinv) * D.pinv := by simp only [B, Matrix.mul_assoc]
      _ = D * D.pinv := by rw [mul_pinv_mul_self, hAB]
      _ = A * A.pinv := mul_pinv_eq_mul_pinv_of_range_eq hDrange
  calc A.pinv = A.pinv * (A * A.pinv) := by rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
    _ = (B.pinv * B) * (B.pinv * D.pinv) := by
        rw [← hAG, ← Matrix.mul_assoc, pinv_mul_eq_pinv_mul_of_ker_eq hBker]
    _ = B.pinv * D.pinv := by rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]

/-- **Moore–Penrose pseudoinverse formula for a factored matrix `A = C * R₀`.** Over a
star-ordered field `R`, if `A = C * R₀` for composable matrices `C : Matrix m k R` and
`R₀ : Matrix k n R`, then `A.pinv = (C.pinv * C * R₀).pinv * (C * R₀ * R₀.pinv).pinv`. -/
theorem pinv_eq_pinv_proj_of_eq_mul {A : Matrix m n R} {C : Matrix m k R} {R₀ : Matrix k n R}
    (hA : A = C * R₀) :
    A.pinv = (C.pinv * C * R₀).pinv * (C * R₀ * R₀.pinv).pinv := by
  subst hA
  exact pinv_mul_eq_pinv_proj C R₀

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

/-- Worked `1 × 2` by `2 × 1` real example verifying the corrected product formula
`(C.pinv * C * R₀).pinv * (C * R₀ * R₀.pinv).pinv = (C * R₀).pinv` on the reverse-order
counterexample `C = ![![1, 0]]`, `R₀ = ![![1], ![1]]`. -/
theorem corrected_formula_example :
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
    let R₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
    C.pinv * C = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] ∧
      R₀ * R₀.pinv = (1 / 2 : ℝ) • Matrix.of ![![(1 : ℝ), 1], ![1, 1]] ∧
      (C.pinv * C * R₀).pinv = Matrix.of ![![(1 : ℝ), 0]] ∧
      (C * R₀ * R₀.pinv).pinv = Matrix.of ![![(1 : ℝ)], ![1]] ∧
      (C.pinv * C * R₀).pinv * (C * R₀ * R₀.pinv).pinv = (C * R₀).pinv ∧
      (C.pinv * C * R₀).pinv * (C * R₀ * R₀.pinv).pinv = Matrix.of ![![(1 : ℝ)]] := by
  intro C R₀
  have hCC : C.pinv * C = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
    rw [finOneTwo_pinv_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply]
  have hRR : R₀ * R₀.pinv = (1 / 2 : ℝ) • Matrix.of ![![(1 : ℝ), 1], ![1, 1]] := by
    rw [finTwoOne_pinv_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [R₀, Matrix.mul_apply]
  have hleft_mat : C.pinv * C * R₀ = Matrix.of ![![(1 : ℝ)], ![0]] := by
    rw [hCC]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hleft_pinv : (C.pinv * C * R₀).pinv = Matrix.of ![![(1 : ℝ), 0]] := by
    rw [hleft_mat, ← finOneTwo_pinv_eq, pinv_pinv]
  have hright_mat : C * R₀ * R₀.pinv = (1 / 2 : ℝ) • Matrix.of ![![(1 : ℝ), 1]] := by
    rw [Matrix.mul_assoc, hRR]
    ext i j; fin_cases i; fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]
  have hright_pinv : (C * R₀ * R₀.pinv).pinv = Matrix.of ![![(1 : ℝ)], ![1]] := by
    rw [hright_mat]
    let M : Matrix (Fin 1) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of ![![(1 : ℝ), 1]]
    have hMMt : M * Mᵀ = Matrix.of ![![(1 / 2 : ℝ)]] := by
      ext i j; fin_cases i; fin_cases j; simp [M, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hMMt_inv : (M * Mᵀ)⁻¹ = Matrix.of ![![(2 : ℝ)]] := by
      rw [hMMt]
      exact inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
    have hMrank : M.rank = Fintype.card (Fin 1) := by
      rw [← isUnit_self_mul_conjTranspose_iff_rank_eq_card, conjTranspose_eq_transpose_of_trivial,
        hMMt, isUnit_iff_isUnit_det]; exact isUnit_iff_ne_zero.mpr (by simp)
    rw [pinv_eq_of_row_rank_eq_card_transpose hMrank, hMMt_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply]
  have hprod : (C.pinv * C * R₀).pinv * (C * R₀ * R₀.pinv).pinv = Matrix.of ![![(1 : ℝ)]] := by
    rw [hleft_pinv, hright_pinv]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hCC, hRR, hleft_pinv, hright_pinv, (pinv_mul_eq_pinv_proj C R₀).symm, hprod⟩

end CorrectedFormula

end Papers.arxiv_2602_00386
