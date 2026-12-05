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
# Randomized Pseudoinverses, Oblique Projectors, and Sketched Generalized Inverses

This module formalizes Sections 5.1, 5.2, and 5.3 of Karpowicz and Strang (`arXiv:2602.00386v1`,
preprint dated 2026-01-30): sketched `{1,2}`-inverses and oblique projectors, rank-preservation
characterizations of the sketched Moore–Penrose pseudoinverse, QR and random sketching recipes,
sketched `{1,2}`-inverses from `{1}`-inverses, and generalized/unitary Nyström formulas.

## Main declarations

- `Papers.arxiv_2602_00386.isReflexiveInverse_sketched_left`,
  `Papers.arxiv_2602_00386.isReflexiveInverse_sketched_right`,
  `Papers.arxiv_2602_00386.oblique_proj_left_idempotent_range`,
  `Papers.arxiv_2602_00386.oblique_proj_right_idempotent_ker`,
  `Papers.arxiv_2602_00386.pinv_eq_pinv_sketch_iff`,
  `Papers.arxiv_2602_00386.pinv_qr_sketch`,
  `Papers.arxiv_2602_00386.isReflexiveInverse_sketched_of_isInnerInverse`,
  `Papers.arxiv_2602_00386.isReflexiveInverse_nystrom_sketch`,
  `Papers.arxiv_2602_00386.nystrom_sketch_not_symm_witness`,
  `Papers.arxiv_2602_00386.pinv_eq_mul_pinv_conjTranspose_mul_of_unitary`.

## Source correspondence

* Section 5.1 (Figure 6, Theorem 4, orthogonal projector equalities):
  `isReflexiveInverse_sketched_left` (+ `_transpose`),
  `isReflexiveInverse_sketched_right`, `oblique_proj_left_idempotent_range`,
  `oblique_proj_left_ker_eq_of_rank_eq_card`, `oblique_proj_right_idempotent_ker`,
  `oblique_proj_right_range_eq_of_rank_eq_card`, `oblique_projection_figure_example`,
  `oblique_proj_right_counterexample`, `sketch_left_subspaces_of_rank_eq` (+ `_transpose`),
  `sketch_left_proj_eq_of_rank_eq` (+ `_transpose`), `sketch_right_subspaces_of_rank_eq` (+
  `_transpose`), `sketch_right_proj_eq_of_rank_eq`, `rank_transpose_mul_mul_eq_iff`,
  `rank_conjTranspose_mul_mul_eq_iff`, `pinv_eq_pinv_sketch_iff` (+ `_transpose`, `_of_mul`).
* Section 5.2 (lines 969–1051): `pinv_qr_sketch` (+ `_transpose`), `qr_sketch_example`,
  `random_sketch_example`.
* Section 5.3 (Theorems 5, 6, and 7, line 1196) & Section 7.2 (line 1886):
  `isReflexiveInverse_sketched_of_isInnerInverse` (+ `_transpose`, `_of_mul`),
  `isReflexiveInverse_nystrom_sketch` (+ `_transpose`), `isReflexiveInverse_nystrom_factorization`
  (+ `_transpose`), `pinv_eq_mul_pinv_conjTranspose_mul_of_unitary` (+ `_transpose`, `_mul`),
  `nystrom_sketch_not_symm_witness`.

## Formalization notes

* Section 5.1 (line 827 of `mpk_gs_pseudoinverse_laa.tex`, `arXiv:2602.00386v1`): on column vectors,
  `F = Q * (Rbar * Q)⁺ * Rbar` has `N(F) = N(Rbar)` and `C(F) ⊆ C(Q)`, while `Fᵀ` projects onto
  `C(Rbarᵀ)` along `N(Qᵀ)` (`oblique_proj_right_counterexample`).
-/

public section

namespace Papers.arxiv_2602_00386

open Matrix

private lemma eq_of_mulVec_eq {R k n : Type*} [Field R] [Fintype n] {M N : Matrix k n R}
    (h : ∀ x : n → R, M *ᵥ x = N *ᵥ x) : M = N := by
  classical ext i j; simpa only [mulVec_single_one, col_apply] using congrFun (h (Pi.single j 1)) i

private lemma rank_eq_card_of_conjTranspose_mul_eq_one {R m r : Type*} [Field R] [StarRing R]
    [Fintype m] [Fintype r] [DecidableEq r] {Qbar : Matrix m r R}
    (hQbar : Qbarᴴ * Qbar = 1) : Qbar.rank = Fintype.card r :=
  le_antisymm (by simpa using Qbar.rank_le_card_width) <| by
    calc Fintype.card r = (Qbarᴴ * Qbar).rank := by rw [hQbar, rank_one]
      _ ≤ Qbar.rank := rank_mul_le_right Qbarᴴ Qbar

private lemma pinv_eq_conjTranspose_of_mul_eq_one {R m r : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [DecidableEq r]
    {Qbar : Matrix m r R} (hQbar : Qbarᴴ * Qbar = 1) : Qbar.pinv = Qbarᴴ := by
  rw [pinv_eq_of_col_rank_eq_card (rank_eq_card_of_conjTranspose_mul_eq_one hQbar), hQbar, inv_one,
    Matrix.one_mul]

private lemma mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one
    {R m : Type*} [CommRing R] [StarRing R] [Fintype m] [DecidableEq m]
    {P : Matrix m m R} (hP : Pᴴ * P = 1) : P * Pᴴ = 1 := by
  have hdet : IsUnit P.det := isUnit_iff_exists_inv'.mpr ⟨Pᴴ.det, by rw [← det_mul, hP, det_one]⟩
  calc P * Pᴴ = P * Pᴴ * (P * P⁻¹) := by rw [mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = P * (Pᴴ * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hP, Matrix.mul_one, mul_nonsing_inv _ hdet]

private lemma isMoorePenroseInverse_fin_two_three_real (M : Matrix (Fin 2) (Fin 3) ℝ)
    (G : Matrix (Fin 3) (Fin 2) ℝ) (h1 : M * G * M = M) (h2 : G * M * G = G)
    (h3 : (M * G).IsSymm) (h4 : (G * M).IsSymm) : M.pinv = G :=
  pinv_eq_iff_isMoorePenroseInverse.mpr ⟨h1, h2, h3, h4⟩

/-! ### Sketched `{1,2}`-inverses and oblique projectors -/

section ObliqueProjectors

variable {R m n p q r : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- **Left sketched reflexive `{1,2}`-inverse.** If `(Pᴴ * Cbar).rank = Cbar.rank`, then
`(Pᴴ * Cbar).pinv * Pᴴ` is a reflexive `{1,2}`-inverse of `Cbar`. -/
theorem isReflexiveInverse_sketched_left [Fintype m] [Fintype p] [Fintype r]
    {Cbar : Matrix m r R} {P : Matrix m p R} (h : (Pᴴ * Cbar).rank = Cbar.rank) :
    IsReflexiveInverse Cbar ((Pᴴ * Cbar).pinv * Pᴴ) := by
  have hker := (ker_mul_eq_ker_iff_rank_eq Pᴴ Cbar).mpr h
  refine isReflexiveInverse_iff.mpr ⟨eq_of_mulVec_eq fun v ↦ ?_, ?_⟩
  · let w : r → R := v - (Pᴴ * Cbar).pinv *ᵥ ((Pᴴ * Cbar) *ᵥ v)
    have hwM : w ∈ LinearMap.ker (Pᴴ * Cbar).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      simp only [w, mulVec_sub, mulVec_mulVec]
      rw [← Matrix.mul_assoc, mul_pinv_mul_self, sub_self]
    have hwC : w ∈ LinearMap.ker Cbar.mulVecLin := hker ▸ hwM
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, mulVec_mulVec,
      sub_eq_zero] at hwC
    simpa only [mulVec_mulVec, Matrix.mul_assoc] using hwC.symm
  · calc ((Pᴴ * Cbar).pinv * Pᴴ) * Cbar * ((Pᴴ * Cbar).pinv * Pᴴ)
        = ((Pᴴ * Cbar).pinv * (Pᴴ * Cbar) * (Pᴴ * Cbar).pinv) * Pᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (Pᴴ * Cbar).pinv * Pᴴ := by rw [pinv_mul_self_mul_pinv]

/-- Transpose version of `isReflexiveInverse_sketched_left` over a trivial-star ordered field. -/
theorem isReflexiveInverse_sketched_left_transpose [TrivialStar R] [Fintype m] [Fintype p]
    [Fintype r] {Cbar : Matrix m r R} {P : Matrix m p R} (h : (Pᵀ * Cbar).rank = Cbar.rank) :
    IsReflexiveInverse Cbar ((Pᵀ * Cbar).pinv * Pᵀ) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isReflexiveInverse_sketched_left
    (R := R) (by simpa only [conjTranspose_eq_transpose_of_trivial] using h)

/-- **Right sketched reflexive `{1,2}`-inverse.** If `(Rbar * Q).rank = Rbar.rank`, then
`Q * (Rbar * Q).pinv` is a reflexive `{1,2}`-inverse of `Rbar`. -/
theorem isReflexiveInverse_sketched_right [Fintype n] [Fintype q] [Fintype r]
    {Rbar : Matrix r n R} {Q : Matrix n q R} (h : (Rbar * Q).rank = Rbar.rank) :
    IsReflexiveInverse Rbar (Q * (Rbar * Q).pinv) := by
  rw [← isReflexiveInverse_conjTranspose_iff, conjTranspose_mul, ← pinv_conjTranspose,
    conjTranspose_mul]
  exact isReflexiveInverse_sketched_left
    (by rw [← conjTranspose_mul, rank_conjTranspose, rank_conjTranspose]; exact h)

/-- **Left oblique projector properties.** When `(Pᴴ * Cbar).rank = Cbar.rank`,
`E := Cbar * ((Pᴴ * Cbar).pinv * Pᴴ)` is idempotent with `range E = range Cbar` and
`ker Pᴴ ≤ ker E`. -/
theorem oblique_proj_left_idempotent_range [Fintype m] [Fintype p] [Fintype r]
    {Cbar : Matrix m r R} {P : Matrix m p R} (h : (Pᴴ * Cbar).rank = Cbar.rank) :
    let E := Cbar * ((Pᴴ * Cbar).pinv * Pᴴ)
    E * E = E ∧ LinearMap.range E.mulVecLin = LinearMap.range Cbar.mulVecLin ∧
      LinearMap.ker Pᴴ.mulVecLin ≤ LinearMap.ker E.mulVecLin := by
  intro E
  have hRefl := isReflexiveInverse_sketched_left h
  have hRange : LinearMap.range E.mulVecLin = LinearMap.range Cbar.mulVecLin := by
    rw [range_mul_eq_range_iff_rank_eq]; exact hRefl.isInnerInverse.rank_mul_left
  have hKer : LinearMap.ker Pᴴ.mulVecLin ≤ LinearMap.ker E.mulVecLin := by
    rw [show E = (Cbar * (Pᴴ * Cbar).pinv) * Pᴴ by simp only [E, Matrix.mul_assoc], mulVecLin_mul]
    exact LinearMap.ker_le_ker_comp _ _
  exact ⟨hRefl.isInnerInverse.isIdempotentElem_mul_left.eq, hRange, hKer⟩

/-- **Exact nullspace of the left oblique projector.** When `(Pᴴ * Cbar).rank = Cbar.rank` and
`(Pᴴ * Cbar).rank = Fintype.card p`, `ker (Cbar * ((Pᴴ * Cbar).pinv * Pᴴ)) = ker Pᴴ`. -/
theorem oblique_proj_left_ker_eq_of_rank_eq_card [Fintype m] [Fintype p] [Fintype r]
    {Cbar : Matrix m r R} {P : Matrix m p R}
    (h : (Pᴴ * Cbar).rank = Cbar.rank) (hp : (Pᴴ * Cbar).rank = Fintype.card p) :
    LinearMap.ker (Cbar * ((Pᴴ * Cbar).pinv * Pᴴ)).mulVecLin = LinearMap.ker Pᴴ.mulVecLin := by
  have hRefl := isReflexiveInverse_sketched_left h
  have hPrank : Pᴴ.rank = Fintype.card p :=
    le_antisymm Pᴴ.rank_le_card_height (hp ▸ rank_mul_le_left Pᴴ Cbar)
  have hErank : (Cbar * ((Pᴴ * Cbar).pinv * Pᴴ)).rank = Pᴴ.rank := by
    rw [hRefl.isInnerInverse.rank_mul_left, ← h, hp, hPrank]
  rw [show Cbar * ((Pᴴ * Cbar).pinv * Pᴴ) = (Cbar * (Pᴴ * Cbar).pinv) * Pᴴ by
    simp only [Matrix.mul_assoc], ker_mul_eq_ker_iff_rank_eq]
  simpa only [Matrix.mul_assoc] using hErank

/-- **Right oblique projector properties.** When `(Rbar * Q).rank = Rbar.rank`,
`F := (Q * (Rbar * Q).pinv) * Rbar` is idempotent with `ker F = ker Rbar`, `range F ≤ range Q`,
`range Fᴴ = range Rbarᴴ`, and `ker Qᴴ ≤ ker Fᴴ`. -/
theorem oblique_proj_right_idempotent_ker [Fintype n] [Fintype q] [Fintype r]
    {Rbar : Matrix r n R} {Q : Matrix n q R} (h : (Rbar * Q).rank = Rbar.rank) :
    let F := (Q * (Rbar * Q).pinv) * Rbar
    F * F = F ∧ LinearMap.ker F.mulVecLin = LinearMap.ker Rbar.mulVecLin ∧
      LinearMap.range F.mulVecLin ≤ LinearMap.range Q.mulVecLin ∧
      LinearMap.range Fᴴ.mulVecLin = LinearMap.range Rbarᴴ.mulVecLin ∧
      LinearMap.ker Qᴴ.mulVecLin ≤ LinearMap.ker Fᴴ.mulVecLin := by
  intro F
  have hRefl := isReflexiveInverse_sketched_right h
  have hKer : LinearMap.ker F.mulVecLin = LinearMap.ker Rbar.mulVecLin := by
    rw [ker_mul_eq_ker_iff_rank_eq]; exact hRefl.isInnerInverse.rank_mul_right
  have hRange : LinearMap.range F.mulVecLin ≤ LinearMap.range Q.mulVecLin := by
    rw [show F = Q * ((Rbar * Q).pinv * Rbar) by simp only [F, Matrix.mul_assoc], mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hdual := oblique_proj_left_idempotent_range (Cbar := Rbarᴴ) (P := Q)
    (by simpa only [← conjTranspose_mul, rank_conjTranspose] using h)
  have hFh : Fᴴ = Rbarᴴ * ((Qᴴ * Rbarᴴ).pinv * Qᴴ) := by
    simp only [F, conjTranspose_mul, ← pinv_conjTranspose, Matrix.mul_assoc]
  rw [← hFh] at hdual
  exact ⟨hRefl.isInnerInverse.isIdempotentElem_mul_right.eq, hKer, hRange, hdual.2.1, hdual.2.2⟩

/-- **Exact column space of the right oblique projector.** When `(Rbar * Q).rank = Rbar.rank` and
`(Rbar * Q).rank = Fintype.card q`, `F := (Q * (Rbar * Q).pinv) * Rbar` satisfies
`range F = range Q` and `ker Fᴴ = ker Qᴴ`. -/
theorem oblique_proj_right_range_eq_of_rank_eq_card [Fintype n] [Fintype q] [Fintype r]
    {Rbar : Matrix r n R} {Q : Matrix n q R}
    (h : (Rbar * Q).rank = Rbar.rank) (hq : (Rbar * Q).rank = Fintype.card q) :
    let F := (Q * (Rbar * Q).pinv) * Rbar
    LinearMap.range F.mulVecLin = LinearMap.range Q.mulVecLin ∧
      LinearMap.ker Fᴴ.mulVecLin = LinearMap.ker Qᴴ.mulVecLin := by
  intro F
  have hRefl := isReflexiveInverse_sketched_right h
  have hQrank : Q.rank = Fintype.card q :=
    le_antisymm Q.rank_le_card_width (hq ▸ rank_mul_le_right Rbar Q)
  have hR : LinearMap.range F.mulVecLin = LinearMap.range Q.mulVecLin := by
    rw [show F = Q * ((Rbar * Q).pinv * Rbar) by simp only [F, Matrix.mul_assoc],
      range_mul_eq_range_iff_rank_eq, ← Matrix.mul_assoc, hRefl.isInnerInverse.rank_mul_right,
      ← h, hq, hQrank]
  have hdual := oblique_proj_left_ker_eq_of_rank_eq_card (Cbar := Rbarᴴ) (P := Q)
    (by simpa only [← conjTranspose_mul, rank_conjTranspose] using h)
    (by simpa only [← conjTranspose_mul, rank_conjTranspose] using hq)
  have hFh : Fᴴ = Rbarᴴ * ((Qᴴ * Rbarᴴ).pinv * Qᴴ) := by
    simp only [F, conjTranspose_mul, ← pinv_conjTranspose, Matrix.mul_assoc]
  rw [← hFh] at hdual; exact ⟨hR, hdual⟩

/-- Worked `2 × 1` oblique versus orthogonal projection example for `Cbar = ![![1], ![2]]`,
`P = ![![1], ![0]]`, and `x = ![3, 2]`. -/
theorem oblique_projection_figure_example :
    let Cbar : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![2]]
    let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let x : Fin 2 → ℝ := ![3, 2]
    (Cbar * (Pᵀ * Cbar).pinv * Pᵀ) *ᵥ x = ![3, 6] ∧
      (1 - Cbar * (Pᵀ * Cbar).pinv * Pᵀ) *ᵥ x = ![0, -4] ∧
      (Cbar * Cbar.pinv) *ᵥ x = ![7 / 5, 14 / 5] := by
  intro Cbar P x
  have hPtC : Pᵀ * Cbar = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [P, Cbar, Matrix.mul_apply, Fin.sum_univ_two]
  have hE : (Cbar * (Pᵀ * Cbar).pinv * Pᵀ) *ᵥ x = ![3, 6] := by
    rw [hPtC, pinv_one, Matrix.mul_one]; ext i; fin_cases i <;>
      simp [Cbar, P, x, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hEn : (1 - Cbar * (Pᵀ * Cbar).pinv * Pᵀ) *ᵥ x = ![0, -4] := by
    rw [sub_mulVec, one_mulVec, hE]; ext i; fin_cases i <;> simp [x]; norm_num
  have hCinj : Function.Injective Cbar.mulVec := fun u v huv ↦ by
    ext i; fin_cases i; simpa [Cbar, mulVec, dotProduct] using congrFun huv 0
  have hCC : Cbarᵀ * Cbar = Matrix.of ![![(5 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j; simp [Cbar, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hCCinv : (Cbarᵀ * Cbar)⁻¹ = Matrix.of ![![(1 / 5 : ℝ)]] := by
    rw [hCC]; exact inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
  have hCpinv : Cbar.pinv = (Cbarᵀ * Cbar)⁻¹ * Cbarᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_mulVec_injective hCinj
  have hCbarT : Cbarᵀ = Matrix.of ![![(1 : ℝ), 2]] := by
    ext i j; rw [Matrix.transpose_apply]; fin_cases i; fin_cases j <;> simp [Cbar]
  have hOrtho : (Cbar * Cbar.pinv) *ᵥ x = ![7 / 5, 14 / 5] := by
    rw [hCpinv, hCCinv, hCbarT]; ext i; fin_cases i <;>
      simp [Cbar, x, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  exact ⟨hE, hEn, hOrtho⟩

/-- Concrete `1 × 2` / `2 × 1` counterexample showing that for `F := Q * (Rbar * Q).pinv * Rbar`,
`(Rbar * Q).rank = Rbar.rank` and `Q.rank = 1` do not imply `range F = range Rbarᵀ`, whereas `Fᵀ`
has `range Fᵀ = range Rbarᵀ` and `ker Fᵀ = ker Qᵀ`. -/
theorem oblique_proj_right_counterexample :
    let Rbar : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2]]
    let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
    let F : Matrix (Fin 2) (Fin 2) ℝ := Q * (Rbar * Q).pinv * Rbar
    (Rbar * Q).rank = Rbar.rank ∧ Q.rank = 1 ∧
      LinearMap.range F.mulVecLin ≠ LinearMap.range Rbarᵀ.mulVecLin ∧
      LinearMap.range Fᵀ.mulVecLin = LinearMap.range Rbarᵀ.mulVecLin ∧
      LinearMap.ker Fᵀ.mulVecLin = LinearMap.ker Qᵀ.mulVecLin := by
  intro Rbar Q F
  have hRQ : Rbar * Q = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Rbar, Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hRrank : Rbar.rank = 1 := le_antisymm (by simpa using Rbar.rank_le_card_height)
    (by simpa [hRQ] using rank_mul_le_left Rbar Q)
  have hQrank : Q.rank = 1 := le_antisymm (by simpa using Q.rank_le_card_width)
    (by simpa [hRQ] using rank_mul_le_right Rbar Q)
  have hRQ_rank : (Rbar * Q).rank = Rbar.rank := by rw [hRQ, rank_one, Fintype.card_fin, hRrank]
  have hF : F = Matrix.of ![![(1 : ℝ), 2], ![0, 0]] := by
    dsimp only [F]; rw [hRQ, pinv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Rbar, Matrix.mul_apply]
  have hne : LinearMap.range F.mulVecLin ≠ LinearMap.range Rbarᵀ.mulVecLin := fun h ↦ by
    have hmem : (![(1 : ℝ), 0] : Fin 2 → ℝ) ∈ LinearMap.range F.mulVecLin :=
      ⟨![1, 0], by rw [hF]; ext i; fin_cases i <;> simp [mulVec, dotProduct]⟩
    obtain ⟨v, hv⟩ := h ▸ hmem
    have hRt : Rbarᵀ = Matrix.of ![![(1 : ℝ)], ![2]] := by
      ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [Rbar]
    rw [hRt] at hv
    have h0 := congrFun hv 0; have h1 := congrFun hv 1
    simp only [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_one] at h0 h1
    simp at h0 h1; linarith
  have hdual := oblique_proj_right_idempotent_ker (Rbar := Rbar) (Q := Q) hRQ_rank
  have hrg := oblique_proj_right_range_eq_of_rank_eq_card (Rbar := Rbar) (Q := Q) hRQ_rank
    (by rw [hRQ, rank_one, Fintype.card_fin])
  exact ⟨hRQ_rank, hQrank, hne,
    by simpa only [F, Matrix.mul_assoc, conjTranspose_eq_transpose_of_trivial] using hdual.2.2.2.1,
    by simpa only [F, Matrix.mul_assoc, conjTranspose_eq_transpose_of_trivial] using hrg.2⟩

end ObliqueProjectors

/-! ### Sketched Moore–Penrose characterization -/

section RankPreservation

variable {R m n p q : Type*} [Field R] [Fintype m] [Fintype n] [Fintype q]

/-- Two-sided transpose sketch rank preservation `(Pᵀ * A * Q).rank = A.rank` holds iff both
one-sided sketches preserve the rank of `A`. -/
theorem rank_transpose_mul_mul_eq_iff (A : Matrix m n R) (P : Matrix m p R) (Q : Matrix n q R) :
    (Pᵀ * A * Q).rank = A.rank ↔ (Pᵀ * A).rank = A.rank ∧ (A * Q).rank = A.rank := by
  refine ⟨fun h ↦ ⟨le_antisymm (rank_mul_le_right Pᵀ A) (h ▸ rank_mul_le_left (Pᵀ * A) Q),
    le_antisymm (rank_mul_le_left A Q)
      (h ▸ by rw [Matrix.mul_assoc]; exact rank_mul_le_right Pᵀ (A * Q))⟩, fun ⟨hP, hQ⟩ ↦ ?_⟩
  have hrange : LinearMap.range (Pᵀ * A * Q).mulVecLin = LinearMap.range (Pᵀ * A).mulVecLin := by
    rw [Matrix.mul_assoc, mulVecLin_mul, LinearMap.range_comp,
      (range_mul_eq_range_iff_rank_eq A Q).mpr hQ, ← LinearMap.range_comp, ← mulVecLin_mul]
  exact ((range_mul_eq_range_iff_rank_eq (Pᵀ * A) Q).mp hrange).trans hP

/-- Two-sided sketch rank preservation `(Pᴴ * A * Q).rank = A.rank` holds iff both one-sided
sketches preserve the rank of `A`. -/
theorem rank_conjTranspose_mul_mul_eq_iff [StarRing R] (A : Matrix m n R)
    (P : Matrix m p R) (Q : Matrix n q R) :
    (Pᴴ * A * Q).rank = A.rank ↔ (Pᴴ * A).rank = A.rank ∧ (A * Q).rank = A.rank := by
  have hPt : (P.map star)ᵀ = Pᴴ := by ext i j; rfl
  simpa only [hPt] using rank_transpose_mul_mul_eq_iff A (P.map star) Q

end RankPreservation

section SketchedMoorePenrose

variable {R m n p q r : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- **Left sketch subspace preservation.** If `(Pᴴ * A).rank = A.rank`, then `Pᴴ * A` shares the
same nullspace, row space, and pseudoinverse column space as `A`. -/
theorem sketch_left_subspaces_of_rank_eq [Fintype p] (A : Matrix m n R) (P : Matrix m p R)
    (hP : (Pᴴ * A).rank = A.rank) :
    LinearMap.ker (Pᴴ * A).mulVecLin = LinearMap.ker A.mulVecLin ∧
      LinearMap.range (Pᴴ * A)ᴴ.mulVecLin = LinearMap.range Aᴴ.mulVecLin ∧
      LinearMap.range (Pᴴ * A).pinv.mulVecLin = LinearMap.range A.pinv.mulVecLin := by
  have hrangeH : LinearMap.range (Pᴴ * A)ᴴ.mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
    rw [conjTranspose_mul, range_mul_eq_range_iff_rank_eq, ← conjTranspose_mul,
      rank_conjTranspose, rank_conjTranspose, hP]
  refine ⟨(ker_mul_eq_ker_iff_rank_eq Pᴴ A).mpr hP, hrangeH, ?_⟩
  rw [range_pinv_mulVecLin, range_pinv_mulVecLin, hrangeH]

/-- Transpose form of `sketch_left_subspaces_of_rank_eq` over a trivial-star ordered field. -/
theorem sketch_left_subspaces_of_rank_eq_transpose [TrivialStar R] [Fintype p]
    (A : Matrix m n R) (P : Matrix m p R) (hP : (Pᵀ * A).rank = A.rank) :
    LinearMap.ker (Pᵀ * A).mulVecLin = LinearMap.ker A.mulVecLin ∧
      LinearMap.range (Pᵀ * A)ᵀ.mulVecLin = LinearMap.range Aᵀ.mulVecLin ∧
      LinearMap.range (Pᵀ * A).pinv.mulVecLin = LinearMap.range A.pinv.mulVecLin := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using sketch_left_subspaces_of_rank_eq A P
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hP)

/-- **Left sketch orthogonal row-space projector equality.** -/
theorem sketch_left_proj_eq_of_rank_eq [Fintype p] {A : Matrix m n R} {P : Matrix m p R}
    (hP : (Pᴴ * A).rank = A.rank) : (Pᴴ * A).pinv * (Pᴴ * A) = A.pinv * A :=
  pinv_mul_mul_eq_pinv_mul_of_rank_eq hP

/-- Transpose form of `sketch_left_proj_eq_of_rank_eq` over a star-ordered field. -/
theorem sketch_left_proj_eq_of_rank_eq_transpose [Fintype p] {A : Matrix m n R} {P : Matrix m p R}
    (hP : (Pᵀ * A).rank = A.rank) : (Pᵀ * A).pinv * (Pᵀ * A) = A.pinv * A :=
  pinv_mul_mul_eq_pinv_mul_of_rank_eq hP

/-- **Right sketch subspace preservation.** If `(A * Q).rank = A.rank`, then `A * Q` shares the
same column space, left nullspace, and pseudoinverse nullspace as `A`. -/
theorem sketch_right_subspaces_of_rank_eq [Fintype q] (A : Matrix m n R) (Q : Matrix n q R)
    (hQ : (A * Q).rank = A.rank) :
    LinearMap.range (A * Q).mulVecLin = LinearMap.range A.mulVecLin ∧
      LinearMap.ker (A * Q)ᴴ.mulVecLin = LinearMap.ker Aᴴ.mulVecLin ∧
      LinearMap.ker (A * Q).pinv.mulVecLin = LinearMap.ker A.pinv.mulVecLin := by
  have hkerH : LinearMap.ker (A * Q)ᴴ.mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
    rw [conjTranspose_mul, ker_mul_eq_ker_iff_rank_eq, ← conjTranspose_mul,
      rank_conjTranspose, rank_conjTranspose, hQ]
  refine ⟨(range_mul_eq_range_iff_rank_eq A Q).mpr hQ, hkerH, ?_⟩
  rw [ker_pinv_mulVecLin, ker_pinv_mulVecLin, hkerH]

/-- Transpose form of `sketch_right_subspaces_of_rank_eq` over a trivial-star ordered field. -/
theorem sketch_right_subspaces_of_rank_eq_transpose [TrivialStar R] [Fintype q]
    (A : Matrix m n R) (Q : Matrix n q R) (hQ : (A * Q).rank = A.rank) :
    LinearMap.range (A * Q).mulVecLin = LinearMap.range A.mulVecLin ∧
      LinearMap.ker (A * Q)ᵀ.mulVecLin = LinearMap.ker Aᵀ.mulVecLin ∧
      LinearMap.ker (A * Q).pinv.mulVecLin = LinearMap.ker A.pinv.mulVecLin := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using sketch_right_subspaces_of_rank_eq A Q hQ

/-- **Right sketch orthogonal column-space projector equality.** -/
theorem sketch_right_proj_eq_of_rank_eq [Fintype q] {A : Matrix m n R} {Q : Matrix n q R}
    (hQ : (A * Q).rank = A.rank) : (A * Q) * (A * Q).pinv = A * A.pinv :=
  mul_pinv_mul_eq_mul_pinv_of_rank_eq hQ

/-- **Sketched Moore–Penrose pseudoinverse formula.** Over a star-ordered field `R`,
`(Pᴴ * A).pinv * (Pᴴ * A * Q) * (A * Q).pinv = A.pinv` iff
`(Pᴴ * A).rank = A.rank ∧ (A * Q).rank = A.rank`. -/
theorem pinv_eq_pinv_sketch_iff [Fintype p] [Fintype q]
    (A : Matrix m n R) (P : Matrix m p R) (Q : Matrix n q R) :
    (Pᴴ * A).pinv * (Pᴴ * A * Q) * (A * Q).pinv = A.pinv ↔
      (Pᴴ * A).rank = A.rank ∧ (A * Q).rank = A.rank := by
  refine ⟨fun h ↦ ⟨le_antisymm (rank_mul_le_right Pᴴ A) ?_,
      le_antisymm (rank_mul_le_left A Q) ?_⟩, fun ⟨hP, hQ⟩ ↦ ?_⟩
  · calc A.rank = ((Pᴴ * A).pinv * ((Pᴴ * A * Q) * (A * Q).pinv)).rank := by
          rw [← Matrix.mul_assoc, h, rank_pinv]
      _ ≤ (Pᴴ * A).rank := (rank_mul_le_left _ _).trans_eq (rank_pinv _)
  · calc A.rank = (((Pᴴ * A).pinv * (Pᴴ * A * Q)) * (A * Q).pinv).rank := by rw [h, rank_pinv]
      _ ≤ (A * Q).rank := (rank_mul_le_right _ _).trans_eq (rank_pinv _)
  · calc (Pᴴ * A).pinv * (Pᴴ * A * Q) * (A * Q).pinv
        = ((Pᴴ * A).pinv * (Pᴴ * A)) * Q * (A * Q).pinv := by simp only [Matrix.mul_assoc]
      _ = A.pinv * ((A * Q) * (A * Q).pinv) := by
          rw [sketch_left_proj_eq_of_rank_eq hP]; simp only [Matrix.mul_assoc]
      _ = A.pinv := by
          rw [sketch_right_proj_eq_of_rank_eq hQ, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]

/-- Transpose form of `pinv_eq_pinv_sketch_iff` over a trivial-star ordered field. -/
theorem pinv_eq_pinv_sketch_transpose_iff [TrivialStar R] [Fintype p] [Fintype q]
    (A : Matrix m n R) (P : Matrix m p R) (Q : Matrix n q R) :
    (Pᵀ * A).pinv * (Pᵀ * A * Q) * (A * Q).pinv = A.pinv ↔
      (Pᵀ * A).rank = A.rank ∧ (A * Q).rank = A.rank := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_pinv_sketch_iff A P Q

/-- Factored form of `pinv_eq_pinv_sketch_iff` for a product `A = C * R₀`. -/
theorem pinv_eq_pinv_sketch_of_mul_iff [Fintype p] [Fintype q] [Fintype r]
    {A : Matrix m n R} {C : Matrix m r R} {R₀ : Matrix r n R}
    (hA : A = C * R₀) (P : Matrix m p R) (Q : Matrix n q R) :
    (Pᴴ * C * R₀).pinv * (Pᴴ * C * R₀ * Q) * (C * R₀ * Q).pinv = A.pinv ↔
      (Pᴴ * A).rank = A.rank ∧ (A * Q).rank = A.rank := by
  subst hA; simpa only [Matrix.mul_assoc] using pinv_eq_pinv_sketch_iff (C * R₀) P Q

/-- Transpose factored form of `pinv_eq_pinv_sketch_iff` for a product `A = C * R₀`. -/
theorem pinv_eq_pinv_sketch_of_mul_transpose_iff [TrivialStar R] [Fintype p] [Fintype q] [Fintype r]
    {A : Matrix m n R} {C : Matrix m r R} {R₀ : Matrix r n R}
    (hA : A = C * R₀) (P : Matrix m p R) (Q : Matrix n q R) :
    (Pᵀ * C * R₀).pinv * (Pᵀ * C * R₀ * Q) * (C * R₀ * Q).pinv = A.pinv ↔
      (Pᵀ * A).rank = A.rank ∧ (A * Q).rank = A.rank := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_pinv_sketch_of_mul_iff hA P Q

end SketchedMoorePenrose

/-! ### QR and random sketching recipes and worked examples -/

section Recipes

variable {R m n r : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype r]

/-- **QR full-rank sketching recipe.** If `A = Qbar * Rbar` with `Qbarᴴ * Qbar = 1` and
`Rbar.rank = Fintype.card r`, sketching with `P = Qbar` and `Q = Rbar.pinv` preserves `A.rank`
and yields `A.pinv = Rbar.pinv * Qbarᴴ`. -/
theorem pinv_qr_sketch [DecidableEq r] {A : Matrix m n R}
    {Qbar : Matrix m r R} {Rbar : Matrix r n R}
    (hA : A = Qbar * Rbar) (hQbar : Qbarᴴ * Qbar = 1) (hRbar : Rbar.rank = Fintype.card r) :
    Qbar.rank = Fintype.card r ∧ (Qbarᴴ * A).rank = A.rank ∧ (A * Rbar.pinv).rank = A.rank ∧
      (Qbarᴴ * A).pinv * (Qbarᴴ * A * Rbar.pinv) * (A * Rbar.pinv).pinv = Rbar.pinv * Qbarᴴ ∧
      A.pinv = Rbar.pinv * Qbarᴴ := by
  have hQr := rank_eq_card_of_conjTranspose_mul_eq_one hQbar
  have hQpinv := pinv_eq_conjTranspose_of_mul_eq_one hQbar
  have hArank : A.rank = Rbar.rank := by rw [hA, rank_mul_eq_right_of_rank_eq_card Qbar Rbar hQr]
  have hQA : Qbarᴴ * A = Rbar := by rw [hA, ← Matrix.mul_assoc, hQbar, Matrix.one_mul]
  have hARp : A * Rbar.pinv = Qbar := by
    rw [hA, Matrix.mul_assoc, mul_pinv_eq_one_of_rank_eq_card hRbar, Matrix.mul_one]
  have hr1 : (Qbarᴴ * A).rank = A.rank := by rw [hQA, hArank]
  have hr2 : (A * Rbar.pinv).rank = A.rank := by rw [hARp, hQr, hArank, hRbar]
  have hsketch :
      (Qbarᴴ * A).pinv * (Qbarᴴ * A * Rbar.pinv) * (A * Rbar.pinv).pinv = Rbar.pinv * Qbarᴴ := by
    rw [hQA, hARp, hQpinv, ← Matrix.mul_assoc Rbar.pinv Rbar Rbar.pinv, pinv_mul_self_mul_pinv]
  exact ⟨hQr, hr1, hr2, hsketch,
    ((pinv_eq_pinv_sketch_iff A Qbar Rbar.pinv).mpr ⟨hr1, hr2⟩).symm.trans hsketch⟩

/-- Transpose form of `pinv_qr_sketch` over a trivial-star ordered field. -/
theorem pinv_qr_sketch_transpose [TrivialStar R] [DecidableEq r] {A : Matrix m n R}
    {Qbar : Matrix m r R} {Rbar : Matrix r n R}
    (hA : A = Qbar * Rbar) (hQbar : Qbarᵀ * Qbar = 1) (hRbar : Rbar.rank = Fintype.card r) :
    Qbar.rank = Fintype.card r ∧ (Qbarᵀ * A).rank = A.rank ∧ (A * Rbar.pinv).rank = A.rank ∧
      (Qbarᵀ * A).pinv * (Qbarᵀ * A * Rbar.pinv) * (A * Rbar.pinv).pinv = Rbar.pinv * Qbarᵀ ∧
      A.pinv = Rbar.pinv * Qbarᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    pinv_qr_sketch hA (by simpa only [conjTranspose_eq_transpose_of_trivial] using hQbar) hRbar

/-- Worked `2 × 3` QR full-rank sketching example: `A = ![![1, 0, 1], ![0, 2, 0]] = 1 * A`
yields `A.pinv = ![![1 / 2, 0], ![0, 1 / 2], ![1 / 2, 0]]`. -/
theorem qr_sketch_example :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 2, 0]]
    let Qbar : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Rbar : Matrix (Fin 2) (Fin 3) ℝ := A
    A = Qbar * Rbar ∧ Qbarᵀ * Qbar = 1 ∧ Rbar.rank = 2 ∧
      (Qbarᵀ * A).pinv * (Qbarᵀ * A * Rbar.pinv) * (A * Rbar.pinv).pinv = Rbar.pinv * Qbarᵀ ∧
      A.pinv = Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 1 / 2], ![1 / 2, 0]] ∧
      A.pinv = Rbar.pinv * Qbarᵀ := by
  intro A Qbar Rbar
  have hA : A = Qbar * Rbar := (Matrix.one_mul A).symm
  have hQbar : Qbarᵀ * Qbar = 1 := by simp [Qbar]
  have hRbar : Rbar.rank = Fintype.card (Fin 2) :=
    le_antisymm (by simpa using Rbar.rank_le_card_height) <| by
      have hmul : Rbar * Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 2], ![0, 0]] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Rbar, A, Matrix.mul_apply, Fin.sum_univ_three]
      calc Fintype.card (Fin 2) = (Rbar * Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 2], ![0, 0]]).rank :=
            by rw [hmul, rank_one]
        _ ≤ Rbar.rank := rank_mul_le_left _ _
  have hqr := pinv_qr_sketch_transpose hA hQbar hRbar
  let G : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 1 / 2], ![1 / 2, 0]]
  have hApinv : A.pinv = G := isMoorePenroseInverse_fin_two_three_real A G
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, G, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, G, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
    (IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A, G])
    (IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A, G])
  exact ⟨hA, hQbar, by simpa using hRbar, hqr.2.2.2.1, hApinv, hqr.2.2.2.2⟩

/-- Worked `2 × 3` random sketching example reconstructing
`A.pinv = (1 / 15) • ![![-8, 9], ![7, -6], ![-1, 3]]` from `A = C * R₀` and sketches `P, Q`. -/
theorem random_sketch_example :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 4, 5], ![2, 3, 5]]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 4], ![2, 3]]
    let R₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
    let P : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![2, 2, 2], ![1, 2, 2]]
    let Q : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 2], ![0, 0]]
    A = C * R₀ ∧ A.rank = 2 ∧ (Pᵀ * A).rank = 2 ∧ (A * Q).rank = 2 ∧
      (Pᵀ * C * R₀).pinv * (Pᵀ * C) = (1 / 3 : ℝ) • Matrix.of ![![2, -1], ![-1, 2], ![1, 1]] ∧
      R₀ * Q * (C * R₀ * Q).pinv = (1 / 5 : ℝ) • Matrix.of ![![-3, 4], ![2, -1]] ∧
      A.pinv = (Pᵀ * A).pinv * (Pᵀ * A * Q) * (A * Q).pinv ∧
      A.pinv = (1 / 15 : ℝ) • Matrix.of ![![-8, 9], ![7, -6], ![-1, 3]] := by
  intro A C R₀ P Q
  have hACR : A = C * R₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, C, R₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hCdet : C.det ≠ 0 := by rw [det_fin_two]; simp [C]; norm_num
  have hCrank : C.rank = Fintype.card (Fin 2) := rank_of_det_ne_zero hCdet
  have hR₀rank : R₀.rank = Fintype.card (Fin 2) :=
    le_antisymm (by simpa using R₀.rank_le_card_height) <| by
      have hmul : R₀ * Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [R₀, Matrix.mul_apply, Fin.sum_univ_three]
      calc Fintype.card (Fin 2) = (R₀ * Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]]).rank := by
            rw [hmul, rank_one]
        _ ≤ R₀.rank := rank_mul_le_left _ _
  have hArank : A.rank = 2 := by
    rw [hACR, rank_mul_eq_right_of_rank_eq_card C R₀ hCrank]; simpa using hR₀rank
  have hPt : Pᵀ = Matrix.of ![![(2 : ℝ), 1], ![2, 2], ![2, 2]] := by
    ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [P]
  have hPtCrank : (Pᵀ * C).rank = Fintype.card (Fin 2) :=
    le_antisymm (by simpa using (Pᵀ * C).rank_le_card_width) <| by
      have hmul : Matrix.of ![![-(7 / 5 : ℝ), 11 / 10, 0], ![3 / 5, -(2 / 5), 0]] * (Pᵀ * C) = 1 :=
        by rw [hPt]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [C, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
      calc Fintype.card (Fin 2) = _ := by rw [hmul, rank_one]
        _ ≤ (Pᵀ * C).rank := rank_mul_le_right _ _
  have hPtArank : (Pᵀ * A).rank = 2 := by
    rw [hACR, ← Matrix.mul_assoc, rank_mul_eq_right_of_rank_eq_card (Pᵀ * C) R₀ hPtCrank]
    simpa using hR₀rank
  have hRQ : R₀ * Q = Matrix.of ![![(1 : ℝ), 1], ![0, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R₀, Q, Matrix.mul_apply, Fin.sum_univ_three]
  have hAQdet : (A * Q).det ≠ 0 := by
    rw [hACR, Matrix.mul_assoc, det_mul]
    exact mul_ne_zero hCdet (by rw [hRQ, det_fin_two]; simp)
  have hAQrank : (A * Q).rank = 2 := by simpa using rank_of_det_ne_zero hAQdet
  have hR₀pinv : R₀.pinv = (1 / 3 : ℝ) • Matrix.of ![![2, -1], ![-1, 2], ![1, 1]] := by
    have hR₀t : R₀ᵀ = Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![1, 1]] := by
      ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [R₀]
    have hRRt : R₀ * R₀ᵀ = Matrix.of ![![(2 : ℝ), 1], ![1, 2]] := by
      rw [hR₀t]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [R₀, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    have hRRt_inv : (R₀ * R₀ᵀ)⁻¹ = (1 / 3 : ℝ) • Matrix.of ![![(2 : ℝ), -1], ![-1, 2]] := by
      rw [hRRt]; exact inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
    rw [pinv_eq_of_row_rank_eq_card_transpose hR₀rank, hRRt_inv, hR₀t]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hleft :
      (Pᵀ * C * R₀).pinv * (Pᵀ * C) = (1 / 3 : ℝ) • Matrix.of ![![2, -1], ![-1, 2], ![1, 1]] := by
    rw [pinv_mul_of_full_rank hPtCrank hR₀rank, Matrix.mul_assoc,
      pinv_mul_eq_one_of_rank_eq_card hPtCrank, Matrix.mul_one, hR₀pinv]
  have hCinv : C⁻¹ = (1 / 5 : ℝ) • Matrix.of ![![-(3 : ℝ), 4], ![2, -1]] :=
    inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hAQunit : IsUnit (C * R₀ * Q) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by simpa [hACR] using hAQdet))
  have hright : R₀ * Q * (C * R₀ * Q).pinv = (1 / 5 : ℝ) • Matrix.of ![![-3, 4], ![2, -1]] := by
    rw [IsUnit.pinv_eq_inv hAQunit, Matrix.mul_assoc C R₀ Q]
    calc R₀ * Q * (C * (R₀ * Q))⁻¹
        = C⁻¹ * (C * (R₀ * Q)) * (C * (R₀ * Q))⁻¹ := by
            rw [← Matrix.mul_assoc C⁻¹ C (R₀ * Q),
              nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hCdet), Matrix.one_mul]
      _ = C⁻¹ := by
            rw [Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
              (by simpa [Matrix.mul_assoc] using hAQunit)), Matrix.mul_one]
      _ = (1 / 5 : ℝ) • Matrix.of ![![-3, 4], ![2, -1]] := hCinv
  have hsketch : A.pinv = (Pᵀ * A).pinv * (Pᵀ * A * Q) * (A * Q).pinv :=
    ((pinv_eq_pinv_sketch_transpose_iff A P Q).mpr
      ⟨hPtArank.trans hArank.symm, hAQrank.trans hArank.symm⟩).symm
  have hApinv : A.pinv = (1 / 15 : ℝ) • Matrix.of ![![-8, 9], ![7, -6], ![-1, 3]] := by
    have hassoc : (Pᵀ * (C * R₀)).pinv * (Pᵀ * (C * R₀) * Q) * (C * R₀ * Q).pinv =
        ((Pᵀ * C * R₀).pinv * (Pᵀ * C)) * (R₀ * Q * (C * R₀ * Q).pinv) := by
      simp only [Matrix.mul_assoc]
    rw [hsketch, hACR, hassoc, hleft, hright]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact ⟨hACR, hArank, hPtArank, hAQrank, hleft, hright, hsketch, hApinv⟩

end Recipes

/-! ### Sketched `{1,2}`-inverses and orthogonal Nyström formulas -/

section SketchedInnerToReflexive

variable {R m n p q r : Type*} [Field R] [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- **Sketched `{1,2}`-inverse from arbitrary `{1}`-inverses (transpose form).** Over any field `R`,
if `(Pᵀ * A).rank = A.rank`, `(A * Q).rank = A.rank`, `IsInnerInverse (Pᵀ * A) Gp`, and
`IsInnerInverse (A * Q) Gq`, then `Gp * (Pᵀ * A * Q) * Gq` is a `{1,2}`-inverse of `A`. -/
theorem isReflexiveInverse_sketched_of_isInnerInverse_transpose
    {A : Matrix m n R} {P : Matrix m p R} {Q : Matrix n q R} {Gp : Matrix n p R} {Gq : Matrix q m R}
    (hP : (Pᵀ * A).rank = A.rank) (hQ : (A * Q).rank = A.rank)
    (hGp : IsInnerInverse (Pᵀ * A) Gp) (hGq : IsInnerInverse (A * Q) Gq) :
    A * Gp * Pᵀ * A = A ∧ A * Q * Gq * A = A ∧
      IsReflexiveInverse A (Gp * (Pᵀ * A * Q) * Gq) := by
  have hker := (ker_mul_eq_ker_iff_rank_eq Pᵀ A).mpr hP
  have hleft : A * Gp * Pᵀ * A = A := eq_of_mulVec_eq fun v ↦ by
    have hvker : v - (Gp * (Pᵀ * A)) *ᵥ v ∈ LinearMap.ker (Pᵀ * A).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
        hGp.mul_mul_eq_self, sub_self]
    rw [hker, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, sub_eq_zero] at hvker
    simpa only [Matrix.mul_assoc] using hvker.symm
  have hrange := (range_mul_eq_range_iff_rank_eq A Q).mpr hQ
  have hright : A * Q * Gq * A = A := eq_of_mulVec_eq fun v ↦ by
    obtain ⟨u, hu⟩ : A *ᵥ v ∈ LinearMap.range (A * Q).mulVecLin :=
      hrange ▸ LinearMap.mem_range_self A.mulVecLin v
    rw [show (A * Q * Gq * A) *ᵥ v = (A * Q * Gq) *ᵥ ((A * Q) *ᵥ u) by
      rw [← mulVec_mulVec, ← hu, mulVecLin_apply], mulVec_mulVec, hGq.mul_mul_eq_self,
      ← mulVecLin_apply, hu]
  refine ⟨hleft, hright, isReflexiveInverse_iff.mpr ⟨?_, ?_⟩⟩
  · rw [show A * (Gp * (Pᵀ * A * Q) * Gq) * A = (A * Gp * Pᵀ * A) * Q * Gq * A by
      simp only [Matrix.mul_assoc], hleft, hright]
  · calc (Gp * (Pᵀ * A * Q) * Gq) * A * (Gp * (Pᵀ * A * Q) * Gq)
        = Gp * Pᵀ * (A * Q * Gq * A) * Gp * (Pᵀ * A * Q) * Gq := by simp only [Matrix.mul_assoc]
      _ = Gp * Pᵀ * (A * Gp * Pᵀ * A) * Q * Gq := by rw [hright]; simp only [Matrix.mul_assoc]
      _ = Gp * (Pᵀ * A * Q) * Gq := by rw [hleft]; simp only [Matrix.mul_assoc]

/-- **Sketched `{1,2}`-inverse from arbitrary `{1}`-inverses.** -/
theorem isReflexiveInverse_sketched_of_isInnerInverse [StarRing R]
    {A : Matrix m n R} {P : Matrix m p R} {Q : Matrix n q R} {Gp : Matrix n p R} {Gq : Matrix q m R}
    (hP : (Pᴴ * A).rank = A.rank) (hQ : (A * Q).rank = A.rank)
    (hGp : IsInnerInverse (Pᴴ * A) Gp) (hGq : IsInnerInverse (A * Q) Gq) :
    A * Gp * Pᴴ * A = A ∧ A * Q * Gq * A = A ∧
      IsReflexiveInverse A (Gp * (Pᴴ * A * Q) * Gq) := by
  have hPt : (P.map star)ᵀ = Pᴴ := by ext i j; rfl
  simpa only [hPt] using isReflexiveInverse_sketched_of_isInnerInverse_transpose
    (P := P.map star) (Q := Q) (Gp := Gp) (Gq := Gq)
    (by simpa only [hPt] using hP) hQ (by simpa only [hPt] using hGp) hGq

/-- Factored transpose form of `isReflexiveInverse_sketched_of_isInnerInverse` for `A = C * R₀`. -/
theorem isReflexiveInverse_sketched_of_mul_of_isInnerInverse_transpose [Fintype r]
    {A : Matrix m n R} {C : Matrix m r R} {R₀ : Matrix r n R} {P : Matrix m p R} {Q : Matrix n q R}
    {Gp : Matrix n p R} {Gq : Matrix q m R} (hA : A = C * R₀) (hP : (Pᵀ * A).rank = A.rank)
    (hQ : (A * Q).rank = A.rank) (hGp : IsInnerInverse (Pᵀ * C * R₀) Gp)
    (hGq : IsInnerInverse (C * R₀ * Q) Gq) : A * Gp * Pᵀ * A = A ∧ A * Q * Gq * A = A ∧
      IsReflexiveInverse A (Gp * (Pᵀ * C * R₀ * Q) * Gq) := by
  subst hA; simpa only [Matrix.mul_assoc] using
    isReflexiveInverse_sketched_of_isInnerInverse_transpose hP hQ
      (by simpa only [Matrix.mul_assoc] using hGp) (by simpa only [Matrix.mul_assoc] using hGq)

/-- Factored form of `isReflexiveInverse_sketched_of_isInnerInverse` for `A = C * R₀`. -/
theorem isReflexiveInverse_sketched_of_mul_of_isInnerInverse [StarRing R] [Fintype r]
    {A : Matrix m n R} {C : Matrix m r R} {R₀ : Matrix r n R} {P : Matrix m p R} {Q : Matrix n q R}
    {Gp : Matrix n p R} {Gq : Matrix q m R} (hA : A = C * R₀) (hP : (Pᴴ * A).rank = A.rank)
    (hQ : (A * Q).rank = A.rank) (hGp : IsInnerInverse (Pᴴ * C * R₀) Gp)
    (hGq : IsInnerInverse (C * R₀ * Q) Gq) : A * Gp * Pᴴ * A = A ∧ A * Q * Gq * A = A ∧
      IsReflexiveInverse A (Gp * (Pᴴ * C * R₀ * Q) * Gq) := by
  subst hA; simpa only [Matrix.mul_assoc] using
    isReflexiveInverse_sketched_of_isInnerInverse hP hQ
      (by simpa only [Matrix.mul_assoc] using hGp) (by simpa only [Matrix.mul_assoc] using hGq)

end SketchedInnerToReflexive

section NystromFormulas

variable {R m n p q r : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- **Generalized Nyström `{1,2}`-inverse formula.** If `(Pᴴ * A).rank = A.rank` and
`(A * Q).rank = A.rank`, then `Q * (Pᴴ * A * Q).pinv * Pᴴ` is a reflexive `{1,2}`-inverse of `A`. -/
theorem isReflexiveInverse_nystrom_sketch [Fintype p] [Fintype q]
    {A : Matrix m n R} {P : Matrix m p R} {Q : Matrix n q R}
    (hP : (Pᴴ * A).rank = A.rank) (hQ : (A * Q).rank = A.rank) :
    IsReflexiveInverse A (Q * (Pᴴ * A * Q).pinv * Pᴴ) := by
  classical
  obtain ⟨CA, RA, hA⟩ := A.exists_eq_mul_fin_rank
  let K : Matrix p (Fin A.rank) R := Pᴴ * CA
  let L : Matrix (Fin A.rank) q R := RA * Q
  have hK : K.rank = Fintype.card (Fin A.rank) := by
    have hPA : Pᴴ * A = K * RA := by rw [congrArg (Pᴴ * ·) hA]; simp only [K, Matrix.mul_assoc]
    exact rank_left_factor_eq (by rw [hP, Fintype.card_fin]) hPA
  have hL : L.rank = Fintype.card (Fin A.rank) :=
    le_antisymm L.rank_le_card_height <| by
      calc Fintype.card (Fin A.rank) = (A * Q).rank := by rw [hQ, Fintype.card_fin]
        _ = (CA * L).rank := by rw [congrArg (· * Q) hA]; simp only [L, Matrix.mul_assoc]
        _ ≤ L.rank := rank_mul_le_right CA L
  have hPAQpinv : (Pᴴ * A * Q).pinv = L.pinv * K.pinv := by
    rw [show Pᴴ * A * Q = K * L by
      rw [congrArg (fun X : Matrix m n R ↦ Pᴴ * X * Q) hA]; simp only [K, L, Matrix.mul_assoc],
      pinv_mul_of_full_rank hK hL]
  have hKK := pinv_mul_eq_one_of_rank_eq_card hK
  have hLL := mul_pinv_eq_one_of_rank_eq_card hL
  rw [isReflexiveInverse_iff, hPAQpinv]
  have h1 := congrArg (fun X : Matrix m n R ↦ X * (Q * (L.pinv * K.pinv) * Pᴴ) * X) hA
  have h2 := congrArg (fun X : Matrix m n R ↦
    (Q * (L.pinv * K.pinv) * Pᴴ) * X * (Q * (L.pinv * K.pinv) * Pᴴ)) hA
  refine ⟨?_, ?_⟩
  · calc A * (Q * (L.pinv * K.pinv) * Pᴴ) * A
        = CA * (L * L.pinv) * (K.pinv * K) * RA := by rw [h1]; simp only [K, L, Matrix.mul_assoc]
      _ = A := by rw [hLL, hKK, Matrix.mul_one, Matrix.mul_one, ← hA]
  · calc (Q * (L.pinv * K.pinv) * Pᴴ) * A * (Q * (L.pinv * K.pinv) * Pᴴ)
        = Q * L.pinv * (K.pinv * K) * (L * L.pinv) * K.pinv * Pᴴ := by
            rw [h2]; simp only [K, L, Matrix.mul_assoc]
      _ = Q * (L.pinv * K.pinv) * Pᴴ := by
            rw [hKK, hLL, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Transpose form of `isReflexiveInverse_nystrom_sketch` over a trivial-star ordered field. -/
theorem isReflexiveInverse_nystrom_sketch_transpose [TrivialStar R] [Fintype p] [Fintype q]
    {A : Matrix m n R} {P : Matrix m p R} {Q : Matrix n q R}
    (hP : (Pᵀ * A).rank = A.rank) (hQ : (A * Q).rank = A.rank) :
    IsReflexiveInverse A (Q * (Pᵀ * A * Q).pinv * Pᵀ) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isReflexiveInverse_nystrom_sketch
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hP) hQ

/-- **Generalized Nyström `{1,2}`-inverse via full-rank factorization.** -/
theorem isReflexiveInverse_nystrom_factorization [Fintype p] [Fintype q] [Fintype r]
    {A : Matrix m n R} {P : Matrix m p R} {Q : Matrix n q R} {C : Matrix p r R} {R₀ : Matrix r q R}
    (hP : (Pᴴ * A).rank = A.rank) (hQ : (A * Q).rank = A.rank) (hCR : Pᴴ * A * Q = C * R₀)
    (hC : C.rank = Fintype.card r) (hR₀ : R₀.rank = Fintype.card r) :
    IsReflexiveInverse A (Q * (C * R₀).pinv * Pᴴ) ∧ (C * R₀).pinv = R₀.pinv * C.pinv :=
  ⟨hCR ▸ isReflexiveInverse_nystrom_sketch hP hQ, pinv_mul_of_full_rank hC hR₀⟩

/-- Transpose form of `isReflexiveInverse_nystrom_factorization` over a trivial-star field. -/
theorem isReflexiveInverse_nystrom_factorization_transpose [TrivialStar R] [Fintype p] [Fintype q]
    [Fintype r] {A : Matrix m n R} {P : Matrix m p R} {Q : Matrix n q R} {C : Matrix p r R}
    {R₀ : Matrix r q R} (hP : (Pᵀ * A).rank = A.rank) (hQ : (A * Q).rank = A.rank)
    (hCR : Pᵀ * A * Q = C * R₀) (hC : C.rank = Fintype.card r) (hR₀ : R₀.rank = Fintype.card r) :
    IsReflexiveInverse A (Q * (C * R₀).pinv * Pᵀ) ∧ (C * R₀).pinv = R₀.pinv * C.pinv := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isReflexiveInverse_nystrom_factorization
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hP) hQ
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hCR) hC hR₀

/-- **Moore–Penrose invariance under square unitary sketches.** If `Pᴴ * P = 1` and `Qᴴ * Q = 1`,
then `(Pᴴ * A * Q).rank = A.rank` and `A.pinv = Q * (Pᴴ * A * Q).pinv * Pᴴ`. -/
theorem pinv_eq_mul_pinv_conjTranspose_mul_of_unitary [DecidableEq m] [DecidableEq n]
    (A : Matrix m n R) {P : Matrix m m R} {Q : Matrix n n R} (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) :
    (Pᴴ * A * Q).rank = A.rank ∧ A.pinv = Q * (Pᴴ * A * Q).pinv * Pᴴ := by
  have hPP := mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one hP
  have hQQ := mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one hQ
  have hPdet : IsUnit Pᴴ.det := (isUnit_iff_isUnit_det Pᴴ).mp ⟨⟨Pᴴ, P, hP, hPP⟩, rfl⟩
  have hQdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp ⟨⟨Q, Qᴴ, hQQ, hQ⟩, rfl⟩
  have hrank : (Pᴴ * A * Q).rank = A.rank := by
    rw [rank_mul_eq_left_of_isUnit_det Q (Pᴴ * A) hQdet,
      rank_mul_eq_right_of_isUnit_det Pᴴ A hPdet]
  let M : Matrix m n R := Pᴴ * A * Q
  have hA : A = P * M * Qᴴ := by
    calc A = (P * Pᴴ) * A * (Q * Qᴴ) := by rw [hPP, hQQ, Matrix.one_mul, Matrix.mul_one]
      _ = P * M * Qᴴ := by simp only [M, Matrix.mul_assoc]
  have hM1 := congrArg (fun X : Matrix m n R ↦ X * (Q * M.pinv * Pᴴ) * X) hA
  have hM2 := congrArg (fun X : Matrix m n R ↦ (Q * M.pinv * Pᴴ) * X * (Q * M.pinv * Pᴴ)) hA
  have hAG : A * (Q * M.pinv * Pᴴ) = P * (M * M.pinv) * Pᴴ := by
    rw [congrArg (fun X : Matrix m n R ↦ X * (Q * M.pinv * Pᴴ)) hA]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q, hQ, Matrix.one_mul]
  have hGA : (Q * M.pinv * Pᴴ) * A = Q * (M.pinv * M) * Qᴴ := by
    rw [congrArg (fun X : Matrix m n R ↦ (Q * M.pinv * Pᴴ) * X) hA]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P, hP, Matrix.one_mul]
  have hMP : IsMoorePenroseInverse A (Q * M.pinv * Pᴴ) := by
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, hAG ▸ isHermitian_mul_mul_conjTranspose P (isHermitian_mul_pinv M),
      hGA ▸ isHermitian_mul_mul_conjTranspose Q (isHermitian_pinv_mul M)⟩
    · calc A * (Q * M.pinv * Pᴴ) * A = P * (M * (Qᴴ * Q) * M.pinv * (Pᴴ * P) * M) * Qᴴ := by
            rw [hM1]; simp only [Matrix.mul_assoc]
        _ = A := by rw [hQ, hP, Matrix.mul_one, Matrix.mul_one, mul_pinv_mul_self, ← hA]
    · calc (Q * M.pinv * Pᴴ) * A * (Q * M.pinv * Pᴴ)
          = Q * (M.pinv * (Pᴴ * P) * M * (Qᴴ * Q) * M.pinv) * Pᴴ := by
              rw [hM2]; simp only [Matrix.mul_assoc]
        _ = Q * M.pinv * Pᴴ := by
              rw [hP, hQ, Matrix.mul_one, Matrix.mul_one, pinv_mul_self_mul_pinv]
  exact ⟨hrank, (eq_pinv_iff_isMoorePenroseInverse.mpr hMP).symm⟩

/-- Transpose form of `pinv_eq_mul_pinv_conjTranspose_mul_of_unitary`. -/
theorem pinv_eq_mul_pinv_transpose_mul_of_orthogonal [TrivialStar R] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n R) {P : Matrix m m R} {Q : Matrix n n R} (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) :
    (Pᵀ * A * Q).rank = A.rank ∧ A.pinv = Q * (Pᵀ * A * Q).pinv * Pᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    pinv_eq_mul_pinv_conjTranspose_mul_of_unitary A
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hP)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ)

/-- Factored unitary Nyström pseudoinverse formula for `Pᴴ * A * Q = C * R₀`. -/
theorem pinv_eq_mul_pinv_conjTranspose_mul_of_unitary_mul [DecidableEq m] [DecidableEq n]
    [Fintype r] (A : Matrix m n R) {P : Matrix m m R} {Q : Matrix n n R} {C : Matrix m r R}
    {R₀ : Matrix r n R} (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) (hCR : Pᴴ * A * Q = C * R₀)
    (hC : C.rank = Fintype.card r) (hR₀ : R₀.rank = Fintype.card r) :
    A.pinv = Q * (C * R₀).pinv * Pᴴ ∧ A.pinv = Q * (R₀.pinv * C.pinv) * Pᴴ := by
  have h := hCR ▸ (pinv_eq_mul_pinv_conjTranspose_mul_of_unitary A hP hQ).2
  exact ⟨h, h.trans (by rw [pinv_mul_of_full_rank hC hR₀])⟩

/-- Transpose form of `pinv_eq_mul_pinv_conjTranspose_mul_of_unitary_mul`. -/
theorem pinv_eq_mul_pinv_transpose_mul_of_orthogonal_mul [TrivialStar R] [DecidableEq m]
    [DecidableEq n] [Fintype r] (A : Matrix m n R) {P : Matrix m m R} {Q : Matrix n n R}
    {C : Matrix m r R} {R₀ : Matrix r n R} (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1)
    (hCR : Pᵀ * A * Q = C * R₀) (hC : C.rank = Fintype.card r) (hR₀ : R₀.rank = Fintype.card r) :
    A.pinv = Q * (C * R₀).pinv * Pᵀ ∧ A.pinv = Q * (R₀.pinv * C.pinv) * Pᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    pinv_eq_mul_pinv_conjTranspose_mul_of_unitary_mul A
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hP)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hCR) hC hR₀

/-- Concrete `2 × 2` witness showing that rank-preserving generalized Nyström sketches
`G := Q * (Pᵀ * A * Q).pinv * Pᵀ` yield reflexive `{1,2}`-inverses for which `A * G` need not be
symmetric and `G` need not equal the Moore–Penrose pseudoinverse `A.pinv`. -/
theorem nystrom_sketch_not_symm_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let G := Q * (Pᵀ * A * Q).pinv * Pᵀ
    (Pᵀ * A).rank = A.rank ∧ (A * Q).rank = A.rank ∧ IsReflexiveInverse A G ∧
      ¬ (A * G).IsSymm ∧ G ≠ A.pinv := by
  intro A P Q G
  have hPt : Pᵀ = Matrix.of ![![(1 : ℝ), 1]] := by
    ext i j; rw [Matrix.transpose_apply]; fin_cases i; fin_cases j <;> simp [P]
  have hPAQ : Pᵀ * A * Q = 1 := by
    rw [hPt]; ext i j; fin_cases i; fin_cases j; simp [A, Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hQPA : Q * (Pᵀ * A) = A := by
    rw [hPt]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Q, Matrix.mul_apply]
  have hAle1 : A.rank ≤ 1 := by
    rw [← hQPA]; exact (rank_mul_le_left Q (Pᵀ * A)).trans (by simpa using Q.rank_le_card_width)
  have hPtA : (Pᵀ * A).rank = A.rank := le_antisymm (rank_mul_le_right Pᵀ A)
    (hAle1.trans (by simpa [hPAQ] using rank_mul_le_left (Pᵀ * A) Q))
  have hAQ : (A * Q).rank = A.rank := le_antisymm (rank_mul_le_left A Q)
    (hAle1.trans (by
      have h := rank_mul_le_right Pᵀ (A * Q)
      rwa [← Matrix.mul_assoc, hPAQ, rank_one, Fintype.card_fin] at h))
  have hAG : A * G = Matrix.of ![![(1 : ℝ), 1], ![0, 0]] := by
    dsimp only [G]; rw [hPAQ, pinv_one, Matrix.mul_one, hPt]
    ext i j; fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [A, Q, Matrix.mul_apply])
  have hnsym : ¬ (A * G).IsSymm := fun hs ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hs.eq
    simp [hAG] at h01
  exact ⟨hPtA, hAQ, isReflexiveInverse_nystrom_sketch_transpose hPtA hAQ, hnsym, fun h ↦ by
    rw [h] at hnsym
    exact hnsym (by simpa only [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      isHermitian_mul_pinv A)⟩

end NystromFormulas

end Papers.arxiv_2602_00386

end
