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
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Full-Rank Factorization Pseudoinverses and Marsaglia–Styan Completions

This module formalizes the Section 4 introduction and Section 4.1 of Karpowicz and Strang,
*Generalized Inverses of Matrix Products: From Fundamental Subspaces to Randomized Decompositions*
(`arXiv:2602.00386v1`, dated 2026-01-30): column-row elimination (`A = C * R₀`), MacDuffee's
full-rank factorization pseudoinverse formulas (Section 4.1), solvability and affine solution
parametrization of `A.pinv *ᵥ b = x` together with counterexamples for inconsistent right-hand
sides and the displayed homogeneous term, and Marsaglia–Styan block-completion characterizations
of inner `{1}`-inverses and reflexive `{1,2}`-inverses (Section 4.1).

## Main declarations

- `Papers.arxiv_2602_00386.cr_elimination_example`: worked `2 × 3` full-rank `C * R₀`
  elimination identity and nullspace equality `ker A = ker R₀`.
- `Papers.arxiv_2602_00386.pinv_full_rank_factorization_eq`,
  `Papers.arxiv_2602_00386.pinv_full_rank_factorization_transpose_eq`,
  `Papers.arxiv_2602_00386.pinv_eq_pinv_mul_pinv_of_full_rank`,
  `Papers.arxiv_2602_00386.range_pinv_mul_self_eq_range_pinv`,
  `Papers.arxiv_2602_00386.range_pinv_eq_range_conjTranspose`: full-rank factorization
  pseudoinverse formulas and column-space identities.
- `Papers.arxiv_2602_00386.exists_pinv_mulVec_eq_iff_pinv_mulVec_self`,
  `Papers.arxiv_2602_00386.exists_pinv_mulVec_eq_iff`,
  `Papers.arxiv_2602_00386.exists_pinv_mulVec_eq_iff_transpose`,
  `Papers.arxiv_2602_00386.mem_range_conjTranspose_iff_pinv_mulVec`,
  `Papers.arxiv_2602_00386.pinv_mulVec_eq_iff_exists`,
  `Papers.arxiv_2602_00386.pinv_mulVec_eq_iff_exists_transpose`,
  `Papers.arxiv_2602_00386.pinv_sub_pinv_mul_self_mul_pinv_mulVec`,
  `Papers.arxiv_2602_00386.pinv_mulVec_general_solution_counterexample`,
  `Papers.arxiv_2602_00386.sub_pinv_mul_self_mul_pinv_mulVec_ne_zero_counterexample`:
  consistency criteria, affine solution parametrization, cancellation identity, and real
  counterexamples for `A.pinv *ᵥ b = x`.
- `Papers.arxiv_2602_00386.marsaglia_styan_rank_deficient_example`,
  `Papers.arxiv_2602_00386.marsaglia_styan_factorization`,
  `Papers.arxiv_2602_00386.isInnerInverse_marsaglia_styan`,
  `Papers.arxiv_2602_00386.isInnerInverse_iff_marsaglia_styan`,
  `Papers.arxiv_2602_00386.marsaglia_styan_mul_self_mul`,
  `Papers.arxiv_2602_00386.isReflexiveInverse_marsaglia_styan_iff`,
  `Papers.arxiv_2602_00386.isReflexiveInverse_marsaglia_styan_iff_rank_eq`,
  `Papers.arxiv_2602_00386.marsaglia_styan_example_42_witness`: Marsaglia–Styan
  block completions, `{1}`- / `{1,2}`-inverse characterizations, and concrete Section 4.2 witness.

## Source correspondence

* Section 4 intro (lines 522–528): `cr_elimination_example`.
* Section 4.1 (full-rank pseudoinverse formula, lines 531–537):
  `pinv_full_rank_factorization_eq`, `pinv_full_rank_factorization_transpose_eq`,
  `pinv_eq_pinv_mul_pinv_of_full_rank`, `range_pinv_mul_self_eq_range_pinv`,
  `range_pinv_eq_range_conjTranspose`.
* Section 4.1 (lines 538–547): `exists_pinv_mulVec_eq_iff_pinv_mulVec_self`,
  `exists_pinv_mulVec_eq_iff`, `exists_pinv_mulVec_eq_iff_transpose`,
  `mem_range_conjTranspose_iff_pinv_mulVec`, `pinv_mulVec_eq_iff_exists`,
  `pinv_mulVec_eq_iff_exists_transpose`, `pinv_sub_pinv_mul_self_mul_pinv_mulVec`,
  `pinv_mulVec_general_solution_counterexample`,
  `sub_pinv_mul_self_mul_pinv_mulVec_ne_zero_counterexample`.
* Section 4.1 (Marsaglia–Styan block completion, lines 548–579), Section 4.2 (line 593), &
  Section 7.1 (lines 1860–1868):
  `marsaglia_styan_rank_deficient_example`, `marsaglia_styan_factorization`,
  `isInnerInverse_marsaglia_styan`, `isInnerInverse_iff_marsaglia_styan`,
  `marsaglia_styan_mul_self_mul`, `isReflexiveInverse_marsaglia_styan_iff`,
  `isReflexiveInverse_marsaglia_styan_iff_rank_eq`, `marsaglia_styan_example_42_witness`.

## Formalization notes

* Section 4.1 (lines 542–546, `arXiv:2602.00386v1`): the source states that
  `b = A *ᵥ x + (1 - A * A.pinv) *ᵥ w` solves `A.pinv *ᵥ b = x` for arbitrary `x` and writes the
  homogeneous term in `A.pinv *ᵥ b` as `(A - A.pinv * A * A.pinv) *ᵥ w`. In fact, `A.pinv *ᵥ b = x`
  is consistent if and only if `x ∈ LinearMap.range Aᴴ.mulVecLin` (equivalently
  `A.pinv *ᵥ (A *ᵥ x) = x`), and the vanishing homogeneous term is
  `(A.pinv - A.pinv * A * A.pinv) *ᵥ w = 0`. Witnessed by
  `pinv_mulVec_general_solution_counterexample` and
  `sub_pinv_mul_self_mul_pinv_mulVec_ne_zero_counterexample`; repaired by
  `exists_pinv_mulVec_eq_iff`, `pinv_mulVec_eq_iff_exists`, and
  `pinv_sub_pinv_mul_self_mul_pinv_mulVec`.
-/

public section

namespace Papers.arxiv_2602_00386

open Matrix

/-! ### Column-row elimination example -/

section CRElimination

/-- Explicit `2 × 3` full-rank `C * R₀` elimination identity illustrating column-basis factoring,
full column/row ranks, and equality of nullspaces `ker A = ker R₀`. -/
theorem cr_elimination_example :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 4, 5], ![2, 3, 5]]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 4], ![2, 3]]
    let R₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
    A = C * R₀ ∧ C.rank = 2 ∧ R₀.rank = 2 ∧
      LinearMap.ker A.mulVecLin = LinearMap.ker R₀.mulVecLin := by
  intro A C R₀
  have hACR : A = C * R₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, C, R₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hCdet : C.det ≠ 0 := by rw [det_fin_two]; simp [C]; norm_num
  have hC : C.rank = 2 := by simpa [Fintype.card_fin] using rank_of_det_ne_zero hCdet
  have hR₀ : R₀.rank = 2 := by
    refine le_antisymm (by simpa [Fintype.card_fin] using R₀.rank_le_card_height) ?_
    have hmul : R₀ * Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R₀, Matrix.mul_apply, Fin.sum_univ_three]
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
      _ = (R₀ * Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]]).rank := by rw [hmul]
      _ ≤ R₀.rank := rank_mul_le_left _ _
  have hker : LinearMap.ker A.mulVecLin = LinearMap.ker R₀.mulVecLin := by
    rw [hACR, ker_mul_eq_ker_iff_rank_eq, ← hACR]
    have hA : A.rank = 2 := by rw [hACR, rank_mul_eq_right_of_det_ne_zero C R₀ hCdet, hR₀]
    rw [hA, hR₀]
  exact ⟨hACR, hC, hR₀, hker⟩

end CRElimination

/-! ### Full-rank factorization pseudoinverse formula -/

section FullRankPinv

variable {R m n r : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype r]

/-- **Full-rank factorization pseudoinverse formula.** Over a star-ordered field `R`, if
`A = C * R₀` where `C : Matrix m r R` has full column rank `Fintype.card r` and
`R₀ : Matrix r n R` has full row rank `Fintype.card r`, then `Cᴴ * A * R₀ᴴ` is invertible and
`A.pinv = R₀ᴴ * (Cᴴ * A * R₀ᴴ)⁻¹ * Cᴴ = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Cᴴ * C)⁻¹ * Cᴴ`. -/
theorem pinv_full_rank_factorization_eq [DecidableEq r]
    {A : Matrix m n R} {C : Matrix m r R} {R₀ : Matrix r n R}
    (hA : A = C * R₀) (hC : C.rank = Fintype.card r) (hR₀ : R₀.rank = Fintype.card r) :
    IsUnit (Cᴴ * A * R₀ᴴ) ∧
      A.pinv = R₀ᴴ * (Cᴴ * A * R₀ᴴ)⁻¹ * Cᴴ ∧
      A.pinv = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Cᴴ * C)⁻¹ * Cᴴ := by
  have hMP := isMoorePenroseInverse_of_full_rank_mul hA hC hR₀
  have hpinv : A.pinv = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Cᴴ * C)⁻¹ * Cᴴ := hMP.eq_pinv.symm
  have hCu : IsUnit (Cᴴ * C) := (isUnit_conjTranspose_mul_self_iff_rank_eq_card C).mpr hC
  have hRu : IsUnit (R₀ * R₀ᴴ) := (isUnit_self_mul_conjTranspose_iff_rank_eq_card R₀).mpr hR₀
  have hCdet : IsUnit (Cᴴ * C).det := (isUnit_iff_isUnit_det _).mp hCu
  have hRdet : IsUnit (R₀ * R₀ᴴ).det := (isUnit_iff_isUnit_det _).mp hRu
  have hprod : Cᴴ * A * R₀ᴴ = (Cᴴ * C) * (R₀ * R₀ᴴ) := by rw [hA]; simp only [Matrix.mul_assoc]
  have hinv : ((Cᴴ * C) * (R₀ * R₀ᴴ))⁻¹ = (R₀ * R₀ᴴ)⁻¹ * (Cᴴ * C)⁻¹ := by
    refine inv_eq_right_inv ?_
    calc ((Cᴴ * C) * (R₀ * R₀ᴴ)) * ((R₀ * R₀ᴴ)⁻¹ * (Cᴴ * C)⁻¹)
        = (Cᴴ * C) * ((R₀ * R₀ᴴ) * (R₀ * R₀ᴴ)⁻¹) * (Cᴴ * C)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (Cᴴ * C) * (Cᴴ * C)⁻¹ := by rw [mul_nonsing_inv _ hRdet, Matrix.mul_one]
      _ = 1 := mul_nonsing_inv _ hCdet
  refine ⟨hprod ▸ hCu.mul hRu, ?_, hpinv⟩
  rw [hpinv, hprod, hinv]; simp only [Matrix.mul_assoc]

/-- Over a star-ordered field with trivial star involution, the full-rank factorization
pseudoinverse formula takes the transpose form. -/
theorem pinv_full_rank_factorization_transpose_eq [TrivialStar R] [DecidableEq r]
    {A : Matrix m n R} {C : Matrix m r R} {R₀ : Matrix r n R}
    (hA : A = C * R₀) (hC : C.rank = Fintype.card r) (hR₀ : R₀.rank = Fintype.card r) :
    IsUnit (Cᵀ * A * R₀ᵀ) ∧ A.pinv = R₀ᵀ * (Cᵀ * A * R₀ᵀ)⁻¹ * Cᵀ ∧
      A.pinv = R₀ᵀ * (R₀ * R₀ᵀ)⁻¹ * (Cᵀ * C)⁻¹ * Cᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    pinv_full_rank_factorization_eq hA hC hR₀

/-- **Reverse-order law for full-rank factorizations.** Over a star-ordered field `R`, if
`A = C * R₀` with `C` of full column rank and `R₀` of full row rank, then
`A.pinv = R₀.pinv * C.pinv`. -/
theorem pinv_eq_pinv_mul_pinv_of_full_rank
    {A : Matrix m n R} {C : Matrix m r R} {R₀ : Matrix r n R}
    (hA : A = C * R₀) (hC : C.rank = Fintype.card r) (hR₀ : R₀.rank = Fintype.card r) :
    A.pinv = R₀.pinv * C.pinv := by
  classical
  have hCinj : Function.Injective C.mulVec := (rank_eq_card_iff_mulVec_injective C).mp hC
  have hRinj : Function.Injective R₀.vecMul := (rank_eq_card_iff_vecMul_injective R₀).mp hR₀
  rw [pinv_eq_of_mulVec_injective hCinj, pinv_eq_of_vecMul_injective hRinj,
    (pinv_full_rank_factorization_eq hA hC hR₀).2.2]
  simp only [Matrix.mul_assoc]

/-- For every matrix `A` over a star-ordered field `R`, the column space of `A.pinv * A` equals
the column space of `A.pinv`. -/
theorem range_pinv_mul_self_eq_range_pinv (A : Matrix m n R) :
    LinearMap.range (A.pinv * A).mulVecLin = LinearMap.range A.pinv.mulVecLin := by
  rw [range_mul_eq_range_iff_rank_eq,
    (isMoorePenroseInverse_pinv A).symm.isInnerInverse.rank_mul_left]

/-- For every matrix `A` over a star-ordered field `R`, the column space of `A.pinv` equals
the row space `LinearMap.range Aᴴ.mulVecLin` of `A`. -/
theorem range_pinv_eq_range_conjTranspose (A : Matrix m n R) :
    LinearMap.range A.pinv.mulVecLin = LinearMap.range Aᴴ.mulVecLin :=
  range_pinv_mulVecLin A

end FullRankPinv

/-! ### General solution to `A.pinv *ᵥ b = x` -/

section PinvLinearSystem

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- **Solvability of `A.pinv *ᵥ b = x` via `A.pinv *ᵥ (A *ᵥ x) = x`.** -/
theorem exists_pinv_mulVec_eq_iff_pinv_mulVec_self (A : Matrix m n R) (x : n → R) :
    (∃ b : m → R, A.pinv *ᵥ b = x) ↔ A.pinv *ᵥ (A *ᵥ x) = x :=
  (isMoorePenroseInverse_pinv A).symm.isInnerInverse.exists_mulVec_eq_iff

/-- **Sharp consistency criterion for `A.pinv *ᵥ b = x`.** A right-hand side `x` lies in the
column space of `A.pinv` if and only if `x` lies in the row space `LinearMap.range Aᴴ.mulVecLin`. -/
theorem exists_pinv_mulVec_eq_iff (A : Matrix m n R) (x : n → R) :
    (∃ b : m → R, A.pinv *ᵥ b = x) ↔ x ∈ LinearMap.range Aᴴ.mulVecLin := by
  rw [← range_pinv_eq_range_conjTranspose A]; rfl

/-- Over a star-ordered field with trivial star involution, `A.pinv *ᵥ b = x` is consistent if
and only if `x ∈ LinearMap.range Aᵀ.mulVecLin`. -/
theorem exists_pinv_mulVec_eq_iff_transpose [TrivialStar R] (A : Matrix m n R) (x : n → R) :
    (∃ b : m → R, A.pinv *ᵥ b = x) ↔ x ∈ LinearMap.range Aᵀ.mulVecLin := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using exists_pinv_mulVec_eq_iff A x

/-- **Characterization of the row space by `A.pinv *ᵥ (A *ᵥ x) = x`.** -/
theorem mem_range_conjTranspose_iff_pinv_mulVec (A : Matrix m n R) (x : n → R) :
    x ∈ LinearMap.range Aᴴ.mulVecLin ↔ A.pinv *ᵥ (A *ᵥ x) = x := by
  rw [← exists_pinv_mulVec_eq_iff, exists_pinv_mulVec_eq_iff_pinv_mulVec_self]

/-- **Affine parametrization of solutions to `A.pinv *ᵥ b = x`.** Whenever
`x ∈ LinearMap.range Aᴴ.mulVecLin`, a vector `b` satisfies `A.pinv *ᵥ b = x` if and only if
`b = A *ᵥ x + (1 - A * A.pinv) *ᵥ w` for some `w : m → R`. -/
theorem pinv_mulVec_eq_iff_exists [DecidableEq m] {A : Matrix m n R} {x : n → R}
    (hx : x ∈ LinearMap.range Aᴴ.mulVecLin) (b : m → R) :
    A.pinv *ᵥ b = x ↔ ∃ w : m → R, b = A *ᵥ x + (1 - A * A.pinv) *ᵥ w := by
  have hx' : A.pinv *ᵥ (A *ᵥ x) = x := (mem_range_conjTranspose_iff_pinv_mulVec A x).mp hx
  have hiff := (isMoorePenroseInverse_pinv A).symm.isInnerInverse.mulVec_eq_iff_exists hx' (x := b)
  refine hiff.trans ⟨?_, ?_⟩ <;> rintro ⟨w, hw⟩ <;>
    exact ⟨w, by simpa only [sub_mulVec, one_mulVec, mulVec_mulVec] using hw⟩

/-- Transpose form of `pinv_mulVec_eq_iff_exists` over a trivial-star ordered field. -/
theorem pinv_mulVec_eq_iff_exists_transpose [TrivialStar R] [DecidableEq m]
    {A : Matrix m n R} {x : n → R} (hx : x ∈ LinearMap.range Aᵀ.mulVecLin) (b : m → R) :
    A.pinv *ᵥ b = x ↔ ∃ w : m → R, b = A *ᵥ x + (1 - A * A.pinv) *ᵥ w :=
  pinv_mulVec_eq_iff_exists (by rwa [conjTranspose_eq_transpose_of_trivial]) b

/-- Cancellation identity for the homogeneous term in `A.pinv *ᵥ (A *ᵥ x + (1 - A * A.pinv) *ᵥ w)`:
`(A.pinv - A.pinv * A * A.pinv) *ᵥ w = 0`. -/
theorem pinv_sub_pinv_mul_self_mul_pinv_mulVec (A : Matrix m n R) (w : m → R) :
    (A.pinv - A.pinv * A * A.pinv) *ᵥ w = 0 := by
  rw [pinv_mul_self_mul_pinv, sub_self, zero_mulVec]

/-- Counterexample showing that `A.pinv *ᵥ (A *ᵥ x + (1 - A * A.pinv) *ᵥ w) = x` fails when
`x ∉ LinearMap.range Aᵀ.mulVecLin`: for `A = diag(1, 0)`, `x = (0, 1)`, and `w = 0`, one gets
`A.pinv *ᵥ b = 0 ≠ x`. -/
theorem pinv_mulVec_general_solution_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let x : Fin 2 → ℝ := ![0, 1]
    let w : Fin 2 → ℝ := 0
    let b : Fin 2 → ℝ := A *ᵥ x + (1 - A * A.pinv) *ᵥ w
    A.pinv *ᵥ b ≠ x := by
  intro A x w b h
  have hpinv : A.pinv = A := pinv_fin_two_proj
  have hb : b = 0 := by ext i; fin_cases i <;> simp [b, A, x, w]
  rw [hpinv, hb, mulVec_zero] at h
  have h1 := congrFun h 1; simp [x] at h1

/-- Counterexample showing that `(A - A.pinv * A * A.pinv) *ᵥ w` need not vanish, in contrast to
`(A.pinv - A.pinv * A * A.pinv) *ᵥ w = 0`: for `A = diag(2, 0)` and `w = (1, 0)`, one has
`(A - A.pinv * A * A.pinv) *ᵥ w ≠ 0`. -/
theorem sub_pinv_mul_self_mul_pinv_mulVec_ne_zero_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 0]]
    let w : Fin 2 → ℝ := ![1, 0]
    (A - A.pinv * A * A.pinv) *ᵥ w ≠ 0 := by
  intro A w h
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 0]]
  have hpinv : A.pinv = G := pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, G, Matrix.mul_apply, Fin.sum_univ_two],
     by ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, G, Matrix.mul_apply, Fin.sum_univ_two],
     IsHermitian.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_two],
     IsHermitian.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_two]⟩
  rw [pinv_mul_self_mul_pinv, hpinv] at h
  have h0 := congrFun h 0
  simp [A, G, w, mulVec, dotProduct, Fin.sum_univ_two] at h0
  norm_num at h0

end PinvLinearSystem

/-! ### Marsaglia–Styan completion and `{1}` / `{1,2}`-inverse characterization -/

section MarsagliaStyan

/-- Worked `3 × 2` rank-deficient factorization `A = C₀ * R₀` motivating Marsaglia–Styan
completion. -/
theorem marsaglia_styan_rank_deficient_example :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
    let C₀ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
    let R₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    A = C₀ * R₀ ∧ A.rank = 1 ∧ C₀.rank = 1 ∧ R₀.rank = 1 := by
  intro A C₀ R₀
  have hACR : A = C₀ * R₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, C₀, R₀, Matrix.mul_apply]
  have hC₀ : C₀.rank = 1 := by
    refine le_antisymm (by simpa [Fintype.card_fin] using C₀.rank_le_card_width) ?_
    have hmul : Matrix.of ![![(1 : ℝ), 0, 0]] * C₀ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [C₀, Matrix.mul_apply, Fin.sum_univ_three]
    calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp
      _ = (Matrix.of ![![(1 : ℝ), 0, 0]] * C₀).rank := by rw [hmul]
      _ ≤ C₀.rank := rank_mul_le_right _ _
  have hR₀ : R₀.rank = 1 := by
    refine le_antisymm (by simpa [Fintype.card_fin] using R₀.rank_le_card_height) ?_
    have hmul : R₀ * Matrix.of ![![(1 : ℝ)], ![0]] = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [R₀, Matrix.mul_apply, Fin.sum_univ_two]
    calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp
      _ = (R₀ * Matrix.of ![![(1 : ℝ)], ![0]]).rank := by rw [hmul]
      _ ≤ R₀.rank := rank_mul_le_left _ _
  have hA : A.rank = 1 := by
    refine le_antisymm (hACR ▸ (rank_mul_le_left C₀ R₀).trans hC₀.le) ?_
    have hmul : Matrix.of ![![(1 : ℝ), 0, 0]] * A * Matrix.of ![![(1 : ℝ)], ![0]] = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp
      _ = (Matrix.of ![![(1 : ℝ), 0, 0]] * A * Matrix.of ![![(1 : ℝ)], ![0]]).rank := by rw [hmul]
      _ ≤ (Matrix.of ![![(1 : ℝ), 0, 0]] * A).rank := rank_mul_le_left _ _
      _ ≤ A.rank := rank_mul_le_right _ _
  exact ⟨hACR, hA, hC₀, hR₀⟩

section BlockCompletionSemiring

variable {R r p q : Type*} [Semiring R] [Fintype r] [Fintype p] [Fintype q] [DecidableEq r]

/-- Block normal-form decomposition of `C₀ * R₀` relative to completions `fromCols C₀ C₁` and
`fromRows R₀ R₁`. -/
theorem marsaglia_styan_factorization
    (C₀ : Matrix (r ⊕ p) r R) (C₁ : Matrix (r ⊕ p) p R)
    (R₀ : Matrix r (r ⊕ q) R) (R₁ : Matrix q (r ⊕ q) R) :
    C₀ * R₀ =
      fromCols C₀ C₁ *
        fromBlocks (1 : Matrix r r R) (0 : Matrix r q R) (0 : Matrix p r R) 0 *
        fromRows R₀ R₁ := by
  simp only [fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero,
    fromCols_mul_fromRows, Matrix.zero_mul]

private lemma marsaglia_styan_core_inner
    (Z₁₂ : Matrix r p R) (Z₂₁ : Matrix q r R) (Z₂₂ : Matrix q p R) :
    fromBlocks (1 : Matrix r r R) (0 : Matrix r q R) (0 : Matrix p r R) 0 *
      fromBlocks (1 : Matrix r r R) Z₁₂ Z₂₁ Z₂₂ *
      fromBlocks (1 : Matrix r r R) (0 : Matrix r q R) (0 : Matrix p r R) 0 =
      fromBlocks 1 0 0 0 := by
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]

private lemma marsaglia_styan_core_outer
    (Z₁₂ : Matrix r p R) (Z₂₁ : Matrix q r R) (Z₂₂ : Matrix q p R) :
    fromBlocks (1 : Matrix r r R) Z₁₂ Z₂₁ Z₂₂ *
      fromBlocks (1 : Matrix r r R) (0 : Matrix r q R) (0 : Matrix p r R) 0 *
      fromBlocks (1 : Matrix r r R) Z₁₂ Z₂₁ Z₂₂ =
      fromBlocks 1 Z₁₂ Z₂₁ (Z₂₁ * Z₁₂) := by
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]

end BlockCompletionSemiring

section BlockCompletionCommRing

variable {R r p q : Type*} [CommRing R] [Fintype r] [Fintype p] [Fintype q]
  [DecidableEq r] [DecidableEq p] [DecidableEq q]

private lemma mul_left_right_inv_eq {C : Matrix (r ⊕ p) (r ⊕ p) R}
    {Rmat : Matrix (r ⊕ q) (r ⊕ q) R} (hC : IsUnit C) (hR : IsUnit Rmat)
    (M : Matrix (r ⊕ p) (r ⊕ q) R) :
    C⁻¹ * (C * M * Rmat) * Rmat⁻¹ = M := by
  have hCdet := (isUnit_iff_isUnit_det C).mp hC; have hRdet := (isUnit_iff_isUnit_det Rmat).mp hR
  calc C⁻¹ * (C * M * Rmat) * Rmat⁻¹ = (C⁻¹ * C) * M * (Rmat * Rmat⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = M := by
        rw [nonsing_inv_mul _ hCdet, mul_nonsing_inv _ hRdet, Matrix.one_mul, Matrix.mul_one]

private lemma mul_inv_left_right_eq {C : Matrix (r ⊕ p) (r ⊕ p) R}
    {Rmat : Matrix (r ⊕ q) (r ⊕ q) R} (hC : IsUnit C) (hR : IsUnit Rmat)
    (M : Matrix (r ⊕ q) (r ⊕ p) R) :
    Rmat * (Rmat⁻¹ * M * C⁻¹) * C = M := by
  have hCdet := (isUnit_iff_isUnit_det C).mp hC; have hRdet := (isUnit_iff_isUnit_det Rmat).mp hR
  calc Rmat * (Rmat⁻¹ * M * C⁻¹) * C = (Rmat * Rmat⁻¹) * M * (C⁻¹ * C) := by
          simp only [Matrix.mul_assoc]
    _ = M := by
        rw [mul_nonsing_inv _ hRdet, nonsing_inv_mul _ hCdet, Matrix.one_mul, Matrix.mul_one]

/-- **Marsaglia–Styan `{1}`-inverse formula.** Given invertible completions `C = fromCols C₀ C₁`
and `Rmat = fromRows R₀ R₁` of a factorization `A = C₀ * R₀`, every block matrix
`Rmat⁻¹ * fromBlocks 1 Z₁₂ Z₂₁ Z₂₂ * C⁻¹` is an inner `{1}`-inverse of `A`. -/
theorem isInnerInverse_marsaglia_styan
    {A : Matrix (r ⊕ p) (r ⊕ q) R}
    {C₀ : Matrix (r ⊕ p) r R} {C₁ : Matrix (r ⊕ p) p R}
    {R₀ : Matrix r (r ⊕ q) R} {R₁ : Matrix q (r ⊕ q) R}
    (hC : IsUnit (fromCols C₀ C₁)) (hR : IsUnit (fromRows R₀ R₁))
    (hA : A = C₀ * R₀)
    (Z₁₂ : Matrix r p R) (Z₂₁ : Matrix q r R) (Z₂₂ : Matrix q p R) :
    IsInnerInverse A
      ((fromRows R₀ R₁)⁻¹ * fromBlocks 1 Z₁₂ Z₂₁ Z₂₂ * (fromCols C₀ C₁)⁻¹) := by
  let C := fromCols C₀ C₁; let Rmat := fromRows R₀ R₁
  let I₀ : Matrix (r ⊕ p) (r ⊕ q) R := fromBlocks 1 0 0 0
  let Z : Matrix (r ⊕ q) (r ⊕ p) R := fromBlocks 1 Z₁₂ Z₂₁ Z₂₂
  have hCdet := (isUnit_iff_isUnit_det C).mp hC; have hRdet := (isUnit_iff_isUnit_det Rmat).mp hR
  rw [isInnerInverse_iff, hA.trans (marsaglia_styan_factorization C₀ C₁ R₀ R₁)]
  calc (C * I₀ * Rmat) * (Rmat⁻¹ * Z * C⁻¹) * (C * I₀ * Rmat)
      = C * I₀ * (Rmat * Rmat⁻¹) * Z * (C⁻¹ * C) * I₀ * Rmat := by simp only [Matrix.mul_assoc]
    _ = C * (I₀ * Z * I₀) * Rmat := by
        rw [mul_nonsing_inv _ hRdet, nonsing_inv_mul _ hCdet]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = C * I₀ * Rmat := by rw [marsaglia_styan_core_inner]

/-- **Marsaglia–Styan characterization of all `{1}`-inverses.** Under invertible completions
`C = fromCols C₀ C₁` and `Rmat = fromRows R₀ R₁` of `A = C₀ * R₀`, a matrix `G` is an inner
`{1}`-inverse of `A` if and only if `G = Rmat⁻¹ * fromBlocks 1 Z₁₂ Z₂₁ Z₂₂ * C⁻¹` for some
blocks `Z₁₂`, `Z₂₁`, `Z₂₂`. -/
theorem isInnerInverse_iff_marsaglia_styan
    {A : Matrix (r ⊕ p) (r ⊕ q) R}
    {C₀ : Matrix (r ⊕ p) r R} {C₁ : Matrix (r ⊕ p) p R}
    {R₀ : Matrix r (r ⊕ q) R} {R₁ : Matrix q (r ⊕ q) R}
    (hC : IsUnit (fromCols C₀ C₁)) (hR : IsUnit (fromRows R₀ R₁))
    (hA : A = C₀ * R₀) (G : Matrix (r ⊕ q) (r ⊕ p) R) :
    IsInnerInverse A G ↔
      ∃ (Z₁₂ : Matrix r p R) (Z₂₁ : Matrix q r R) (Z₂₂ : Matrix q p R),
        G = (fromRows R₀ R₁)⁻¹ * fromBlocks 1 Z₁₂ Z₂₁ Z₂₂ * (fromCols C₀ C₁)⁻¹ := by
  refine ⟨fun hG ↦ ?_, fun ⟨Z₁₂, Z₂₁, Z₂₂, h⟩ ↦
    h ▸ isInnerInverse_marsaglia_styan hC hR hA Z₁₂ Z₂₁ Z₂₂⟩
  let C := fromCols C₀ C₁; let Rmat := fromRows R₀ R₁
  let M : Matrix (r ⊕ q) (r ⊕ p) R := Rmat * G * C
  let I₀ : Matrix (r ⊕ p) (r ⊕ q) R := fromBlocks 1 0 0 0
  have hCdet := (isUnit_iff_isUnit_det C).mp hC; have hRdet := (isUnit_iff_isUnit_det Rmat).mp hR
  have hA' : A = C * I₀ * Rmat := hA.trans (marsaglia_styan_factorization C₀ C₁ R₀ R₁)
  have hGeq : G = Rmat⁻¹ * M * C⁻¹ := by
    calc G = (Rmat⁻¹ * Rmat) * G * (C * C⁻¹) := by
            rw [nonsing_inv_mul _ hRdet, mul_nonsing_inv _ hCdet, Matrix.one_mul, Matrix.mul_one]
      _ = Rmat⁻¹ * M * C⁻¹ := by simp only [M, Matrix.mul_assoc]
  have hprod : C * (I₀ * M * I₀) * Rmat = C * I₀ * Rmat := by
    calc C * (I₀ * M * I₀) * Rmat = (C * I₀ * Rmat) * G * (C * I₀ * Rmat) := by
            simp only [M, Matrix.mul_assoc]
      _ = C * I₀ * Rmat := hA' ▸ hG.mul_mul_eq_self
  have hI₀ : I₀ * M * I₀ = I₀ := by
    have hcancel := congrArg (fun X ↦ C⁻¹ * X * Rmat⁻¹) hprod
    rwa [mul_left_right_inv_eq hC hR (I₀ * M * I₀), mul_left_right_inv_eq hC hR I₀] at hcancel
  have hM11 : M.toBlocks₁₁ = 1 := by
    have hblocks : I₀ * M * I₀ = fromBlocks M.toBlocks₁₁ 0 0 0 := by
      dsimp only [I₀]; nth_rw 1 [← fromBlocks_toBlocks M]
      rw [fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [hblocks] at hI₀; exact (fromBlocks_inj.mp hI₀).1
  refine ⟨M.toBlocks₁₂, M.toBlocks₂₁, M.toBlocks₂₂, ?_⟩; rw [hGeq, ← hM11, fromBlocks_toBlocks]

/-- Algebraic expression for `Ag * A * Ag` in the Marsaglia–Styan parametrization: replacing the
bottom-right block `Z₂₂` by `Z₂₁ * Z₁₂`. -/
theorem marsaglia_styan_mul_self_mul
    {A : Matrix (r ⊕ p) (r ⊕ q) R}
    {C₀ : Matrix (r ⊕ p) r R} {C₁ : Matrix (r ⊕ p) p R}
    {R₀ : Matrix r (r ⊕ q) R} {R₁ : Matrix q (r ⊕ q) R}
    (hC : IsUnit (fromCols C₀ C₁)) (hR : IsUnit (fromRows R₀ R₁))
    (hA : A = C₀ * R₀)
    (Z₁₂ : Matrix r p R) (Z₂₁ : Matrix q r R) (Z₂₂ : Matrix q p R) :
    let Ag := (fromRows R₀ R₁)⁻¹ * fromBlocks 1 Z₁₂ Z₂₁ Z₂₂ * (fromCols C₀ C₁)⁻¹
    Ag * A * Ag =
      (fromRows R₀ R₁)⁻¹ * fromBlocks 1 Z₁₂ Z₂₁ (Z₂₁ * Z₁₂) * (fromCols C₀ C₁)⁻¹ := by
  intro Ag
  let C := fromCols C₀ C₁; let Rmat := fromRows R₀ R₁
  let I₀ : Matrix (r ⊕ p) (r ⊕ q) R := fromBlocks 1 0 0 0
  let Z : Matrix (r ⊕ q) (r ⊕ p) R := fromBlocks 1 Z₁₂ Z₂₁ Z₂₂
  have hCdet := (isUnit_iff_isUnit_det C).mp hC; have hRdet := (isUnit_iff_isUnit_det Rmat).mp hR
  calc Ag * A * Ag
      = (Rmat⁻¹ * Z * C⁻¹) * (C * I₀ * Rmat) * (Rmat⁻¹ * Z * C⁻¹) := by
          rw [hA.trans (marsaglia_styan_factorization C₀ C₁ R₀ R₁)]
    _ = Rmat⁻¹ * Z * (C⁻¹ * C) * I₀ * (Rmat * Rmat⁻¹) * Z * C⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Rmat⁻¹ * (Z * I₀ * Z) * C⁻¹ := by
        rw [nonsing_inv_mul _ hCdet, mul_nonsing_inv _ hRdet]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Rmat⁻¹ * fromBlocks 1 Z₁₂ Z₂₁ (Z₂₁ * Z₁₂) * C⁻¹ := by rw [marsaglia_styan_core_outer]

/-- **Marsaglia–Styan `{1,2}`-inverse criterion.** In the Marsaglia–Styan parameterization, `Ag` is
a reflexive `{1,2}`-inverse of `A` if and only if `Z₂₂ = Z₂₁ * Z₁₂`. -/
theorem isReflexiveInverse_marsaglia_styan_iff
    {A : Matrix (r ⊕ p) (r ⊕ q) R}
    {C₀ : Matrix (r ⊕ p) r R} {C₁ : Matrix (r ⊕ p) p R}
    {R₀ : Matrix r (r ⊕ q) R} {R₁ : Matrix q (r ⊕ q) R}
    (hC : IsUnit (fromCols C₀ C₁)) (hR : IsUnit (fromRows R₀ R₁))
    (hA : A = C₀ * R₀)
    (Z₁₂ : Matrix r p R) (Z₂₁ : Matrix q r R) (Z₂₂ : Matrix q p R) :
    IsReflexiveInverse A
      ((fromRows R₀ R₁)⁻¹ * fromBlocks 1 Z₁₂ Z₂₁ Z₂₂ * (fromCols C₀ C₁)⁻¹) ↔
      Z₂₂ = Z₂₁ * Z₁₂ := by
  let C := fromCols C₀ C₁; let Rmat := fromRows R₀ R₁
  let Ag := Rmat⁻¹ * fromBlocks 1 Z₁₂ Z₂₁ Z₂₂ * C⁻¹
  have hIn : IsInnerInverse A Ag := isInnerInverse_marsaglia_styan hC hR hA Z₁₂ Z₂₁ Z₂₂
  rw [isReflexiveInverse_iff_inner_and_outer, and_iff_right hIn, isOuterInverse_iff,
    marsaglia_styan_mul_self_mul hC hR hA Z₁₂ Z₂₁ Z₂₂]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hmul := congrArg (fun M ↦ Rmat * M * C) h
  rw [mul_inv_left_right_eq hC hR, mul_inv_left_right_eq hC hR] at hmul
  exact (fromBlocks_inj.mp hmul).2.2.2.symm

end BlockCompletionCommRing

section BlockCompletionField

variable {R r p q : Type*} [Field R] [Fintype r] [Fintype p] [Fintype q]
  [DecidableEq r] [DecidableEq p] [DecidableEq q]

/-- **Rank criterion for Marsaglia–Styan `{1,2}`-inverses.** Over a field `R`, a Marsaglia–Styan
`{1}`-inverse `Ag` is a reflexive `{1,2}`-inverse if and only if `Ag.rank = A.rank` (equivalently
`Z₂₂ = Z₂₁ * Z₁₂`). -/
theorem isReflexiveInverse_marsaglia_styan_iff_rank_eq
    {A : Matrix (r ⊕ p) (r ⊕ q) R}
    {C₀ : Matrix (r ⊕ p) r R} {C₁ : Matrix (r ⊕ p) p R}
    {R₀ : Matrix r (r ⊕ q) R} {R₁ : Matrix q (r ⊕ q) R}
    (hC : IsUnit (fromCols C₀ C₁)) (hR : IsUnit (fromRows R₀ R₁))
    (hA : A = C₀ * R₀)
    (Z₁₂ : Matrix r p R) (Z₂₁ : Matrix q r R) (Z₂₂ : Matrix q p R) :
    let Ag := (fromRows R₀ R₁)⁻¹ * fromBlocks 1 Z₁₂ Z₂₁ Z₂₂ * (fromCols C₀ C₁)⁻¹
    (IsReflexiveInverse A Ag ↔ Ag.rank = A.rank) ∧ (Ag.rank = A.rank ↔ Z₂₂ = Z₂₁ * Z₁₂) := by
  intro Ag
  have hIn : IsInnerInverse A Ag := isInnerInverse_marsaglia_styan hC hR hA Z₁₂ Z₂₁ Z₂₂
  have h1 := hIn.rank_eq_iff_isReflexiveInverse.symm
  exact ⟨h1, h1.symm.trans (isReflexiveInverse_marsaglia_styan_iff hC hR hA Z₁₂ Z₂₁ Z₂₂)⟩

/-- Concrete witness for the Marsaglia–Styan block-completion theorems on
`(Fin 1 ⊕ Fin 2) × (Fin 1 ⊕ Fin 1)` over `ℝ`, exhibiting both a non-reflexive `{1}`-inverse with
`Ag₁.rank ≠ A.rank` and the corresponding reflexive `{1,2}`-inverse with `Z₂₂' = Z₂₁ * Z₁₂` and
`Ag₂.rank = A.rank`. -/
theorem marsaglia_styan_example_42_witness :
    let C₀ : Matrix (Fin 1 ⊕ Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ match i with | Sum.inl _ => 1 | Sum.inr _ => 0
    let C₁ : Matrix (Fin 1 ⊕ Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i with | Sum.inl _ => 0 | Sum.inr i' => if i' = j then 1 else 0
    let R₀ : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.of fun _ j ↦ match j with | Sum.inl _ => 1 | Sum.inr _ => 0
    let R₁ : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.of fun _ j ↦ match j with | Sum.inl _ => 0 | Sum.inr _ => 1
    let A : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := C₀ * R₀
    let Z₁₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 2]]
    let Z₂₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(3 : ℝ)]]
    let Z₂₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 2]]
    let Z₂₂' : Matrix (Fin 1) (Fin 2) ℝ := Z₂₁ * Z₁₂
    let Ag₁ := (fromRows R₀ R₁)⁻¹ * fromBlocks 1 Z₁₂ Z₂₁ Z₂₂ * (fromCols C₀ C₁)⁻¹
    let Ag₂ := (fromRows R₀ R₁)⁻¹ * fromBlocks 1 Z₁₂ Z₂₁ Z₂₂' * (fromCols C₀ C₁)⁻¹
    IsUnit (fromCols C₀ C₁) ∧ IsUnit (fromRows R₀ R₁) ∧
      (IsInnerInverse A Ag₁ ∧ ¬ IsReflexiveInverse A Ag₁ ∧ Ag₁.rank ≠ A.rank) ∧
      (IsReflexiveInverse A Ag₂ ∧ Ag₂.rank = A.rank) := by
  intro C₀ C₁ R₀ R₁ A Z₁₂ Z₂₁ Z₂₂ Z₂₂' Ag₁ Ag₂
  have hCeq : fromCols C₀ C₁ = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [C₀, C₁]
  have hReq : fromRows R₀ R₁ = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [R₀, R₁]
  have hC : IsUnit (fromCols C₀ C₁) := hCeq ▸ isUnit_one
  have hR : IsUnit (fromRows R₀ R₁) := hReq ▸ isUnit_one
  have hIn₁ : IsInnerInverse A Ag₁ := isInnerInverse_marsaglia_styan hC hR rfl Z₁₂ Z₂₁ Z₂₂
  have hZne : Z₂₂ ≠ Z₂₁ * Z₁₂ := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 0) h
    simp [Z₁₂, Z₂₁, Z₂₂, Matrix.mul_apply] at h00
  have hNotRefl₁ : ¬ IsReflexiveInverse A Ag₁ :=
    mt (isReflexiveInverse_marsaglia_styan_iff hC hR rfl Z₁₂ Z₂₁ Z₂₂).mp hZne
  have hRankNe₁ : Ag₁.rank ≠ A.rank :=
    mt (isReflexiveInverse_marsaglia_styan_iff_rank_eq hC hR rfl Z₁₂ Z₂₁ Z₂₂).2.mp hZne
  have hRefl₂ : IsReflexiveInverse A Ag₂ :=
    (isReflexiveInverse_marsaglia_styan_iff hC hR rfl Z₁₂ Z₂₁ Z₂₂').mpr rfl
  have hRankEq₂ : Ag₂.rank = A.rank :=
    (isReflexiveInverse_marsaglia_styan_iff_rank_eq hC hR rfl Z₁₂ Z₂₁ Z₂₂').2.mpr rfl
  exact ⟨hC, hR, ⟨hIn₁, hNotRefl₁, hRankNe₁⟩, ⟨hRefl₂, hRankEq₂⟩⟩

end BlockCompletionField

end MarsagliaStyan

end Papers.arxiv_2602_00386
