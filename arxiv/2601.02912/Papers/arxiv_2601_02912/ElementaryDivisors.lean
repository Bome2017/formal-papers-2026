module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Cao, Houshan Fu, "Characteristic
   quasi-polynomials of truncated arrangements", arXiv:2601.02912,
   https://arxiv.org/abs/2601.02912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.IntegerLattice
public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Integer Matrix Smith Normal Form Invariant Factors and Thompson Interlacing

Develops elementary divisor theory for rectangular integer matrices for Section 2.1 of Ying Cao and
Houshan Fu, *Characteristic quasi-polynomials of truncated arrangements* (`arXiv:2601.02912v1`,
`Manuscript.tex`, lines 376--412 and 1057, 1113): `intRank`,
`invFactor`, rectangular Smith normal form uniqueness, the minor-gcd product formula
`prod_invFactor_eq_gcd`, `maxInvFactor`, totally unimodular specialization, and Thompson's
Interlacing Divisibility Theorem (`\label{IDT}`, `thompson_interlacing_row`,
`thompson_interlacing_col`).

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2601_02912

open Matrix

/-! ### 1. Rank of Integer Matrices -/

section IntRank

/-- The rank of an integer matrix `M : Matrix (Fin m) (Fin n) ℤ`, defined as the rank of its
rational cast `M.map (Int.cast : ℤ → ℚ)`. -/
noncomputable def intRank {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  (M.map (Int.cast : ℤ → ℚ)).rank

/-- Definitional equation for `intRank`. -/
theorem intRank_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    intRank M = (M.map (Int.cast : ℤ → ℚ)).rank := by rfl

/-- Over any characteristic-zero field `K`, `(M.map (Int.cast : ℤ → K)).rank = intRank M`. -/
theorem intRank_eq_rank_map (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℤ) : (M.map (Int.cast : ℤ → K)).rank = intRank M := by
  have hcomp : M.map (Int.cast : ℤ → K) = (M.map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ K) := by
    ext i j; simp
  rw [hcomp, Matrix.rank_map, intRank_def]

/-- Transposing an integer matrix preserves `intRank`. -/
@[simp]
theorem intRank_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : intRank Mᵀ = intRank M := by
  rw [intRank_def, Matrix.transpose_map, Matrix.rank_transpose, ← intRank_def]

/-- `intRank M` is at most the row count `m`. -/
theorem intRank_le_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : intRank M ≤ m :=
  (M.map (Int.cast : ℤ → ℚ)).rank_le_height

/-- `intRank M` is at most the column count `n`. -/
theorem intRank_le_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : intRank M ≤ n :=
  (M.map (Int.cast : ℤ → ℚ)).rank_le_width

private lemma isUnit_det_map_rat {k : ℕ} (U : GL (Fin k) ℤ) :
    IsUnit ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℚ)).det := by
  have hdet : ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℚ)).det =
      ((U : Matrix (Fin k) (Fin k) ℤ).det : ℚ) := by
    simpa [RingHom.mapMatrix_apply] using
      (RingHom.map_det (Int.castRingHom ℚ) (U : Matrix (Fin k) (Fin k) ℤ)).symm
  exact hdet ▸ (Matrix.isUnits_det_units U).map (Int.castRingHom ℚ)

/-- Two-sided multiplication by unimodular matrices preserves `intRank`. -/
@[simp]
theorem intRank_unit_mul_unit {m n : ℕ} (U : GL (Fin m) ℤ) (M : Matrix (Fin m) (Fin n) ℤ)
    (V : GL (Fin n) ℤ) :
    intRank ((U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ)) =
      intRank M := by
  change (((U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ)).map
      (Int.castRingHom ℚ)).rank = intRank M
  rw [Matrix.map_mul, Matrix.map_mul,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_map_rat V),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_map_rat U), intRank_def]; rfl

private lemma map_rectDiagonal {k m r : ℕ} {R S : Type*} [Zero R] [Zero S]
    (f : R → S) (hf : f 0 = 0) (d : Fin r → R) :
    (Matrix.rectDiagonal k m d).map f = Matrix.rectDiagonal k m (f ∘ d) := by
  ext i j; simp only [Matrix.map_apply, Matrix.rectDiagonal_def, Matrix.of_apply]
  split_ifs <;> simp [hf]

private lemma rectDiagonal_submatrix_castLE {k m r t : ℕ} {R : Type*} [Zero R]
    (htk : t ≤ k) (htm : t ≤ m) (htr : t ≤ r) (d : Fin r → R) :
    (Matrix.rectDiagonal k m d).submatrix (Fin.castLE htk) (Fin.castLE htm) =
      Matrix.diagonal (fun i : Fin t ↦ d (Fin.castLE htr i)) := by
  ext i j; simp only [Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.rectDiagonal_apply_same k m d _ _ rfl (lt_of_lt_of_le i.isLt htr),
      Matrix.diagonal_apply_eq]; rfl
  · rw [Matrix.rectDiagonal_apply_ne k m d (Fin.val_ne_of_ne hij), Matrix.diagonal_apply_ne _ hij]

/-- A rectangular diagonal matrix with nonzero diagonal entries has `intRank` equal to `r`. -/
theorem intRank_rectDiagonal {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n) {d : Fin r → ℤ}
    (hd : ∀ i : Fin r, d i ≠ 0) : intRank (Matrix.rectDiagonal m n d) = r := by
  rw [intRank_def]
  let D : Matrix (Fin m) (Fin n) ℚ := (Matrix.rectDiagonal m n d).map (Int.cast : ℤ → ℚ)
  have hle : D.rank ≤ r := by
    refine (Matrix.rank_le_card_of_support_subset D (Finset.univ.image (Fin.castLE hrm))
      fun i hi ↦ ?_).trans_eq
      (by simp [Finset.card_image_of_injective _ (Fin.castLE_injective hrm)])
    by_contra hmem; apply hi; ext j
    have hge : r ≤ (i : ℕ) := by
      by_contra hlt
      exact hmem (Finset.mem_image.mpr ⟨⟨i, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [D, Matrix.rectDiagonal_apply_of_ge m n d hge]
  have hge : r ≤ D.rank := by
    have hsub : D.submatrix (Fin.castLE hrm) (Fin.castLE hrn) =
        Matrix.diagonal (fun i : Fin r ↦ (d i : ℚ)) := by
      rw [show D = Matrix.rectDiagonal m n (fun i : Fin r ↦ (d i : ℚ)) from
        map_rectDiagonal (Int.cast : ℤ → ℚ) Int.cast_zero d]
      exact rectDiagonal_submatrix_castLE hrm hrn le_rfl _
    have hdet : (D.submatrix (Fin.castLE hrm) (Fin.castLE hrn)).det ≠ 0 := by
      rw [hsub, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Int.cast_ne_zero.mpr (hd i)
    simpa [Matrix.rank_of_det_ne_zero hdet] using
      Matrix.rank_submatrix_le D (Fin.castLE hrm) (Fin.castLE hrn)
  exact le_antisymm hle hge

end IntRank

/-! ### 2. Rectangular SNF Invariant Factors and Minor-GCD Characterization -/

section InvariantFactors

/-- The `i`-th invariant factor (`0`-indexed) of an integer matrix `M : Matrix (Fin m) (Fin n) ℤ`,
returning the `i`-th positive diagonal entry of its rectangular Smith normal form for
`i < intRank M` and `0` for `intRank M ≤ i`. -/
noncomputable def invFactor {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) : ℤ :=
  let h := Matrix.exists_rect_smith_normal_form M
  if hi : i < h.choose then
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose ⟨i, hi⟩
  else 0

private lemma prod_dvd_det_submatrix_rectDiagonal {m n r : ℕ} {d : Fin r → ℤ}
    (hd_dvd : ∀ ⦃i j : Fin r⦄, i ≤ j → d i ∣ d j) {k : ℕ} (hkr : k ≤ r)
    (f : Fin k → Fin m) (g : Fin k → Fin n) :
    (∏ i : Fin k, d (Fin.castLE hkr i)) ∣ ((Matrix.rectDiagonal m n d).submatrix f g).det := by
  by_cases hf : ∀ i : Fin k, (f i : ℕ) < r
  · by_cases hg : ∀ j : Fin k, (g j : ℕ) < r
    · let f' : Fin k → Fin r := fun i ↦ ⟨f i, hf i⟩; let g' : Fin k → Fin r := fun j ↦ ⟨g j, hg j⟩
      have hsub : (Matrix.rectDiagonal m n d).submatrix f g =
          (Matrix.diagonal d * (1 : Matrix (Fin r) (Fin r) ℤ) *
            Matrix.diagonal (fun _ : Fin r ↦ (1 : ℤ))).submatrix f' g' := by
        ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_one, Matrix.diagonal_one]
        by_cases hij : (f i : ℕ) = (g j : ℕ)
        · have heq : f' i = g' j := Fin.ext hij
          rw [Matrix.rectDiagonal_apply_same m n d _ _ hij (hf i), heq, Matrix.diagonal_apply_eq]
          exact congrArg d heq
        · rw [Matrix.rectDiagonal_apply_ne m n d hij,
            Matrix.diagonal_apply_ne _ fun h ↦ hij (Fin.ext_iff.mp h)]
      rw [hsub]
      simpa [Finset.prod_const_one, mul_one] using
        Matrix.prod_castLE_mul_prod_castLE_dvd_det_submatrix_diagonal_mul_diagonal
          hd_dvd (fun (_ _ : Fin r) _ ↦ (dvd_rfl : (1 : ℤ) ∣ 1))
          (1 : Matrix (Fin r) (Fin r) ℤ) hkr f' g'
    · push Not at hg; obtain ⟨j, _⟩ := hg
      rw [Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ by
        by_cases hi : (f i : ℕ) < r
        · exact Matrix.rectDiagonal_apply_ne m n d (by omega)
        · exact Matrix.rectDiagonal_apply_of_ge m n d (Nat.le_of_not_lt hi)]
      exact dvd_zero _
  · push Not at hf; obtain ⟨i, hi⟩ := hf
    rw [Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ Matrix.rectDiagonal_apply_of_ge m n d hi]
    exact dvd_zero _

/-- For any rectangular Smith normal form `U * M * V = rectDiagonal m n d` with positive
divisibility chain `d : Fin r → ℤ`, we have `r = intRank M`. -/
theorem rank_eq_of_rect_snf {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hrm : r ≤ m) (hrn : r ≤ n) (U : GL (Fin m) ℤ) (V : GL (Fin n) ℤ) {d : Fin r → ℤ}
    (hd_pos : ∀ i : Fin r, 0 < d i)
    (hSNF : (U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ) =
      Matrix.rectDiagonal m n d) : r = intRank M := by
  rw [← intRank_unit_mul_unit U M V, hSNF,
    intRank_rectDiagonal hrm hrn fun i ↦ (hd_pos i).ne']

/-- For any rectangular Smith normal form `U * M * V = rectDiagonal m n d`, the product of the
first `k ≤ r` invariant factors divides every `k × k` minor of `M`. -/
theorem prod_dvd_det_submatrix_of_rect_snf {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (U : GL (Fin m) ℤ) (V : GL (Fin n) ℤ) {d : Fin r → ℤ}
    (hd_dvd : ∀ ⦃i j : Fin r⦄, i ≤ j → d i ∣ d j)
    (hSNF : (U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ) =
      Matrix.rectDiagonal m n d)
    {k : ℕ} (hkr : k ≤ r) (f : Fin k → Fin m) (g : Fin k → Fin n) :
    (∏ i : Fin k, d (Fin.castLE hkr i)) ∣ (M.submatrix f g).det := by
  rw [← (Matrix.GeneralLinearGroup.inv_mul_mul_inv_eq_iff_mul_mul_eq U V).2 hSNF]
  exact Matrix.dvd_det_submatrix_mul_mul (prod_dvd_det_submatrix_rectDiagonal hd_dvd hkr) _ _ f g

/-- Any integer `c` dividing all injective `k × k` minors of `M` divides the product of the first
`k ≤ r` diagonal entries of any rectangular Smith normal form of `M`. -/
theorem dvd_prod_of_forall_dvd_det_submatrix_of_rect_snf {m n r : ℕ}
    (M : Matrix (Fin m) (Fin n) ℤ) (hrm : r ≤ m) (hrn : r ≤ n)
    (U : GL (Fin m) ℤ) (V : GL (Fin n) ℤ) {d : Fin r → ℤ}
    (hSNF : (U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ) =
      Matrix.rectDiagonal m n d) {k : ℕ} (hkr : k ≤ r) {c : ℤ}
    (hc : ∀ (f : Fin k ↪ Fin m) (g : Fin k ↪ Fin n), c ∣ (M.submatrix f g).det) :
    c ∣ ∏ i : Fin k, d (Fin.castLE hkr i) := by
  have hcAll : ∀ (f : Fin k → Fin m) (g : Fin k → Fin n), c ∣ (M.submatrix f g).det := fun f g ↦ by
    by_cases hf : Function.Injective f
    · by_cases hg : Function.Injective g
      · exact hc ⟨f, hf⟩ ⟨g, hg⟩
      · obtain ⟨_, _, hgeq, hne⟩ := Function.not_injective_iff.mp hg
        rw [Matrix.det_zero_of_column_eq hne fun i ↦ by simp [hgeq]]; exact dvd_zero _
    · obtain ⟨_, _, hfeq, hne⟩ := Function.not_injective_iff.mp hf
      rw [Matrix.det_zero_of_row_eq hne (by ext j; simp [hfeq])]; exact dvd_zero _
  have hsub := Matrix.dvd_det_submatrix_mul_mul hcAll (U : Matrix (Fin m) (Fin m) ℤ)
    (V : Matrix (Fin n) (Fin n) ℤ) (Fin.castLE (hkr.trans hrm)) (Fin.castLE (hkr.trans hrn))
  rwa [hSNF, rectDiagonal_submatrix_castLE (hkr.trans hrm) (hkr.trans hrn) hkr,
    Matrix.det_diagonal] at hsub

private lemma invFactor_raw_spec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    let r := (Matrix.exists_rect_smith_normal_form M).choose
    ∃ (_ : r ≤ m) (_ : r ≤ n) (U : GL (Fin m) ℤ) (V : GL (Fin n) ℤ),
      (∀ i : Fin r, 0 < invFactor M i) ∧
      (∀ i j : Fin r, i ≤ j → invFactor M i ∣ invFactor M j) ∧
      (U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ) =
        Matrix.rectDiagonal m n (fun i : Fin r ↦ invFactor M i) := by
  intro r; have h1 := (Matrix.exists_rect_smith_normal_form M).choose_spec
  have h2 := h1.choose_spec; have h3 := h2.choose_spec; have h4 := h3.choose_spec
  have h5 := h4.choose_spec; have h6 := h5.choose_spec
  have hd : h5.choose = fun i : Fin r ↦ invFactor M i := by
    funext i; rw [invFactor, dite_eq_left i.isLt]
  refine ⟨h1.choose, h2.choose, h3.choose, h4.choose, ?_⟩; rwa [hd] at h6

private lemma snf_rank_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    (Matrix.exists_rect_smith_normal_form M).choose = intRank M := by
  obtain ⟨hrm, hrn, U, V, hd_pos, _, hSNF⟩ := invFactor_raw_spec M
  exact rank_eq_of_rect_snf M hrm hrn U V hd_pos hSNF

/-- Any integer matrix `M` admits a rectangular Smith normal form with diagonal entries
`fun i : Fin (intRank M) ↦ invFactor M i`. -/
theorem exists_rect_snf_invFactor {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    ∃ (U : GL (Fin m) ℤ) (V : GL (Fin n) ℤ),
      (U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ) =
        Matrix.rectDiagonal m n (fun i : Fin (intRank M) ↦ invFactor M i) := by
  obtain ⟨_, _, U, V, _, _, hSNF⟩ := invFactor_raw_spec M
  refine ⟨U, V, hSNF.trans ?_⟩; have hr := snf_rank_eq M
  ext i j; simp only [Matrix.rectDiagonal_def, Matrix.of_apply]
  split_ifs with h1 h2 h2 <;> first | rfl | exact False.elim (h2 ⟨h1.1, hr ▸ h1.2⟩) |
    exact False.elim (h1 ⟨h2.1, hr ▸ h2.2⟩)

/-- For `i < intRank M`, `invFactor M i` is strictly positive. -/
theorem invFactor_pos {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) {i : ℕ} (hi : i < intRank M) :
    0 < invFactor M i := by
  obtain ⟨_, _, _, _, hd_pos, _, _⟩ := invFactor_raw_spec M
  exact hd_pos ⟨i, (snf_rank_eq M).symm ▸ hi⟩

/-- For `intRank M ≤ i`, `invFactor M i = 0`. -/
@[simp]
theorem invFactor_eq_zero_of_ge {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) {i : ℕ}
    (hi : intRank M ≤ i) : invFactor M i = 0 := by
  rw [invFactor, dite_eq_right (by rw [snf_rank_eq M]; exact Nat.not_lt.mpr hi)]

/-- Every invariant factor `invFactor M i` is nonnegative. -/
theorem invFactor_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    0 ≤ invFactor M i := by
  by_cases hi : i < intRank M
  · exact (invFactor_pos M hi).le
  · rw [invFactor_eq_zero_of_ge M (Nat.le_of_not_lt hi)]

/-- `invFactor M i = 0` if and only if `intRank M ≤ i`. -/
@[simp]
theorem invFactor_eq_zero_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    invFactor M i = 0 ↔ intRank M ≤ i :=
  ⟨fun h0 ↦ by by_contra hlt; exact (invFactor_pos M (Nat.lt_of_not_le hlt)).ne' h0,
    invFactor_eq_zero_of_ge M⟩

/-- The invariant factors form a divisibility chain: `i ≤ j → invFactor M i ∣ invFactor M j`. -/
theorem invFactor_dvd {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) {i j : ℕ} (hij : i ≤ j) :
    invFactor M i ∣ invFactor M j := by
  by_cases hj : j < intRank M
  · obtain ⟨_, _, _, _, _, hd_dvd, _⟩ := invFactor_raw_spec M
    have hr := snf_rank_eq M
    exact hd_dvd ⟨i, hr ▸ lt_of_le_of_lt hij hj⟩ ⟨j, hr ▸ hj⟩ hij
  · rw [invFactor_eq_zero_of_ge M (Nat.le_of_not_lt hj)]; exact dvd_zero _

/-- **Uniqueness of rectangular Smith normal form**: any positive divisibility chain `d : Fin r → ℤ`
satisfying `U * M * V = rectDiagonal m n d` has `r = intRank M` and `d i = invFactor M i`. -/
theorem invFactor_eq_of_rect_snf {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hrm : r ≤ m) (hrn : r ≤ n) (U : GL (Fin m) ℤ) (V : GL (Fin n) ℤ) {d : Fin r → ℤ}
    (hd_pos : ∀ i : Fin r, 0 < d i) (hd_dvd : ∀ ⦃i j : Fin r⦄, i ≤ j → d i ∣ d j)
    (hSNF : (U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ) =
      Matrix.rectDiagonal m n d) : r = intRank M ∧ ∀ i : Fin r, d i = invFactor M i := by
  have hr : r = intRank M := rank_eq_of_rect_snf M hrm hrn U V hd_pos hSNF
  refine ⟨hr, fun i ↦ ?_⟩; obtain ⟨U₀, V₀, hSNF₀⟩ := exists_rect_snf_invFactor M
  have hprod (k : ℕ) (hkr : k ≤ r) :
      ∏ j : Fin k, d (Fin.castLE hkr j) = ∏ j : Fin k, invFactor M j :=
    Int.dvd_antisymm (Finset.prod_nonneg fun _ _ ↦ (hd_pos _).le)
      (Finset.prod_nonneg fun _ _ ↦ invFactor_nonneg M _)
      (dvd_prod_of_forall_dvd_det_submatrix_of_rect_snf M (intRank_le_left M)
        (intRank_le_right M) U₀ V₀ hSNF₀ (hr ▸ hkr) fun f g ↦
          prod_dvd_det_submatrix_of_rect_snf M U V hd_dvd hSNF hkr f g)
      (dvd_prod_of_forall_dvd_det_submatrix_of_rect_snf M hrm hrn U V hSNF hkr fun f g ↦ by
        simpa using prod_dvd_det_submatrix_of_rect_snf M U₀ V₀
          (fun _ _ hij ↦ invFactor_dvd M hij) hSNF₀ (hr ▸ hkr) f g)
  have hsucc := hprod (i.val + 1) i.isLt; have hprev := hprod i.val i.isLt.le
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc] at hsucc
  change (∏ j : Fin i.val, d (Fin.castLE i.isLt.le j)) * d i =
      (∏ j : Fin i.val, invFactor M j) * invFactor M i at hsucc
  rw [← hprev] at hsucc; exact mul_left_cancel₀ (Finset.prod_pos fun j _ ↦ hd_pos _).ne' hsucc

/-- Two-sided multiplication by unimodular matrices preserves all invariant factors. -/
@[simp]
theorem invFactor_unit_mul_unit {m n : ℕ} (U : GL (Fin m) ℤ) (M : Matrix (Fin m) (Fin n) ℤ)
    (V : GL (Fin n) ℤ) (i : ℕ) :
    invFactor ((U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ)) i =
      invFactor M i := by
  obtain ⟨U₀, V₀, hSNF⟩ := exists_rect_snf_invFactor M
  have hprod : ((U₀ * U⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ) *
      ((U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ)) *
      ((V⁻¹ * V₀ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) =
      Matrix.rectDiagonal m n (fun j : Fin (intRank M) ↦ invFactor M j) := by
    have hU : (↑U⁻¹ : Matrix (Fin m) (Fin m) ℤ) * (U : Matrix (Fin m) (Fin m) ℤ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hV : (V : Matrix (Fin n) (Fin n) ℤ) * (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    simp only [Units.val_mul]
    calc ((U₀ : Matrix (Fin m) (Fin m) ℤ) * ↑U⁻¹) *
          ((U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ)) *
          (↑V⁻¹ * (V₀ : Matrix (Fin n) (Fin n) ℤ))
        = (U₀ : Matrix (Fin m) (Fin m) ℤ) * (((↑U⁻¹ : Matrix (Fin m) (Fin m) ℤ) *
            (U : Matrix (Fin m) (Fin m) ℤ)) * M * ((V : Matrix (Fin n) (Fin n) ℤ) *
            (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ))) * (V₀ : Matrix (Fin n) (Fin n) ℤ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one, hSNF]
  have huniq := invFactor_eq_of_rect_snf _ (intRank_le_left M) (intRank_le_right M)
    (U₀ * U⁻¹) (V⁻¹ * V₀) (fun j ↦ invFactor_pos M j.isLt)
    (fun _ _ hij ↦ invFactor_dvd M hij) hprod
  by_cases hi : i < intRank M
  · exact (huniq.2 ⟨i, hi⟩).symm
  · rw [invFactor_eq_zero_of_ge _ (by rw [intRank_unit_mul_unit]; exact Nat.le_of_not_lt hi),
      invFactor_eq_zero_of_ge _ (Nat.le_of_not_lt hi)]

private def transposeGL {k : ℕ} (U : GL (Fin k) ℤ) : GL (Fin k) ℤ where
  val := (U : Matrix (Fin k) (Fin k) ℤ)ᵀ
  inv := (↑U⁻¹ : Matrix (Fin k) (Fin k) ℤ)ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

/-- Transposing an integer matrix preserves all invariant factors. -/
@[simp]
theorem invFactor_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    invFactor Mᵀ i = invFactor M i := by
  obtain ⟨U, V, hSNF⟩ := exists_rect_snf_invFactor M
  have hSNFT : (transposeGL V : Matrix (Fin n) (Fin n) ℤ) * Mᵀ *
      (transposeGL U : Matrix (Fin m) (Fin m) ℤ) =
      Matrix.rectDiagonal n m (fun j : Fin (intRank M) ↦ invFactor M j) := by
    have ht := congrArg Matrix.transpose hSNF
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.rectDiagonal_transpose] at ht
    simpa [transposeGL, Matrix.mul_assoc] using ht
  have huniq := invFactor_eq_of_rect_snf Mᵀ (intRank_le_right M) (intRank_le_left M)
    (transposeGL V) (transposeGL U)
    (fun j ↦ invFactor_pos M j.isLt) (fun _ _ hij ↦ invFactor_dvd M hij) hSNFT
  by_cases hi : i < intRank M
  · exact (huniq.2 ⟨i, hi⟩).symm
  · rw [invFactor_eq_zero_of_ge Mᵀ (by rw [intRank_transpose]; exact Nat.le_of_not_lt hi),
      invFactor_eq_zero_of_ge M (Nat.le_of_not_lt hi)]

/-- The product of the first `k ≤ intRank M` invariant factors divides every `k × k` minor of
`M`. -/
theorem prod_invFactor_dvd_det_submatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    {k : ℕ} (hk : k ≤ intRank M) (f : Fin k → Fin m) (g : Fin k → Fin n) :
    (∏ i : Fin k, invFactor M i) ∣ (M.submatrix f g).det := by
  obtain ⟨U, V, hSNF⟩ := exists_rect_snf_invFactor M
  exact prod_dvd_det_submatrix_of_rect_snf M U V (fun _ _ hij ↦ invFactor_dvd M hij) hSNF hk f g

/-- Any integer dividing every injective `k × k` minor of `M` (`k ≤ intRank M`) divides the
product of the first `k` invariant factors of `M`. -/
theorem dvd_prod_invFactor_of_forall_dvd_det_submatrix {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℤ) {k : ℕ} (hk : k ≤ intRank M) {c : ℤ}
    (hc : ∀ (f : Fin k ↪ Fin m) (g : Fin k ↪ Fin n), c ∣ (M.submatrix f g).det) :
    c ∣ ∏ i : Fin k, invFactor M i := by
  obtain ⟨U, V, hSNF⟩ := exists_rect_snf_invFactor M
  exact dvd_prod_of_forall_dvd_det_submatrix_of_rect_snf M (intRank_le_left M)
    (intRank_le_right M) U V hSNF hk hc

/-- For every `k ≤ intRank M`, the product of the first `k` invariant factors of `M` equals the
greatest common divisor of all `k × k` minors of `M`. -/
theorem prod_invFactor_eq_gcd {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    {k : ℕ} (hk : k ≤ intRank M) :
    (∏ i : Fin k, invFactor M i) =
      Finset.univ.gcd fun p : (Fin k ↪ Fin m) × (Fin k ↪ Fin n) ↦
        (M.submatrix p.1 p.2).det :=
  Int.dvd_antisymm (Finset.prod_nonneg fun i _ ↦ invFactor_nonneg M i)
    (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)
    (Finset.dvd_gcd fun p _ ↦ prod_invFactor_dvd_det_submatrix M hk p.1 p.2)
    (dvd_prod_invFactor_of_forall_dvd_det_submatrix M hk fun f g ↦
      Finset.gcd_dvd (Finset.mem_univ (f, g)))

/-- The maximal nonzero invariant factor of `M`, defaulting to `1` when `intRank M = 0`. -/
noncomputable def maxInvFactor {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : ℤ :=
  if 0 < intRank M then invFactor M (intRank M - 1) else 1

/-- Definitional equation for `maxInvFactor`. -/
theorem maxInvFactor_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    maxInvFactor M = if 0 < intRank M then invFactor M (intRank M - 1) else 1 := by rfl

/-- `maxInvFactor M` is strictly positive. -/
theorem maxInvFactor_pos {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : 0 < maxInvFactor M := by
  rw [maxInvFactor_def]; split_ifs with h
  · exact invFactor_pos M (Nat.sub_lt h zero_lt_one)
  · exact zero_lt_one

/-- `maxInvFactor M` is nonzero. -/
theorem maxInvFactor_ne_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : maxInvFactor M ≠ 0 :=
  (maxInvFactor_pos M).ne'

/-- Every positive invariant factor `invFactor M i` (`i < intRank M`) divides `maxInvFactor M`. -/
theorem invFactor_dvd_maxInvFactor {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    {i : ℕ} (hi : i < intRank M) : invFactor M i ∣ maxInvFactor M := by
  rw [maxInvFactor_def, ite_eq_left (lt_of_le_of_lt (Nat.zero_le i) hi)]
  exact invFactor_dvd M (Nat.le_sub_one_of_lt hi)

/-- Two-sided multiplication by unimodular matrices preserves `maxInvFactor`. -/
@[simp]
theorem maxInvFactor_unit_mul_unit {m n : ℕ} (U : GL (Fin m) ℤ) (M : Matrix (Fin m) (Fin n) ℤ)
    (V : GL (Fin n) ℤ) :
    maxInvFactor ((U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ)) =
      maxInvFactor M := by simp [maxInvFactor_def]

/-- Transposing an integer matrix preserves `maxInvFactor`. -/
@[simp]
theorem maxInvFactor_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    maxInvFactor Mᵀ = maxInvFactor M := by simp [maxInvFactor_def]

/-- All positive invariant factors (`i < intRank M`) of a totally unimodular integer matrix equal
`1`. -/
theorem invFactor_eq_one_of_isTotallyUnimodular {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    (hM : M.IsTotallyUnimodular) {i : ℕ} (hi : i < intRank M) : invFactor M i = 1 := by
  obtain ⟨f, g, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (hi : i + 1 ≤ intRank M)
  have hdetZ : (M.submatrix f g).det ≠ 0 := fun h0 ↦ hdet (by
    have hmap : ((M.map (Int.cast : ℤ → ℚ)).submatrix f g).det = ((M.submatrix f g).det : ℚ) := by
      simpa [RingHom.mapMatrix_apply, Matrix.submatrix_map] using
        (RingHom.map_det (Int.castRingHom ℚ) (M.submatrix f g)).symm
    rw [hmap, h0, Int.cast_zero])
  obtain ⟨s, hs⟩ := hM (i + 1) f g f.injective g.injective
  have hunit : IsUnit (M.submatrix f g).det := by
    cases s with
    | zero => exact False.elim (hdetZ (by simpa using hs.symm))
    | pos => exact hs ▸ isUnit_one
    | neg => exact hs ▸ isUnit_one.neg
  have hdvd : invFactor M i ∣ ∏ j : Fin (i + 1), invFactor M j := by
    rw [Fin.prod_univ_castSucc]; exact dvd_mul_left _ _
  exact Int.eq_one_of_dvd_one (invFactor_nonneg M i)
    (hdvd.trans ((prod_invFactor_dvd_det_submatrix M hi f g).trans hunit.dvd))

/-- The maximal invariant factor of a totally unimodular integer matrix equals `1`. -/
theorem maxInvFactor_eq_one_of_isTotallyUnimodular {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    (hM : M.IsTotallyUnimodular) : maxInvFactor M = 1 := by
  rw [maxInvFactor_def]; split_ifs with h
  · exact invFactor_eq_one_of_isTotallyUnimodular hM (Nat.sub_lt h zero_lt_one)
  · rfl

end InvariantFactors

/-! ### 3. Row and Column Extensions and Rank Bounds -/

section SnocMatrix

/-- Append a bottom row `c : Fin n → ℤ` to an `m × n` integer matrix `M`. -/
def snocRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ) :
    Matrix (Fin (m + 1)) (Fin n) ℤ := Matrix.of (Fin.snoc M c)

/-- Definitional equation for `snocRow`. -/
theorem snocRow_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ) :
    snocRow M c = Matrix.of (Fin.snoc M c) := by rfl

/-- Evaluation of `snocRow M c` on rows from `M`. -/
@[simp]
theorem snocRow_apply_castSucc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ)
    (i : Fin m) (j : Fin n) : snocRow M c (Fin.castSucc i) j = M i j := by
  rw [snocRow_def, Matrix.of_apply]
  exact congrFun (Fin.snoc_castSucc (α := fun _ : Fin (m + 1) ↦ Fin n → ℤ) c (fun r ↦ M r) i) j

/-- Evaluation of `snocRow M c` on the appended last row. -/
@[simp]
theorem snocRow_apply_last {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ)
    (j : Fin n) : snocRow M c (Fin.last m) j = c j := by
  rw [snocRow_def, Matrix.of_apply]
  exact congrFun (Fin.snoc_last (α := fun _ : Fin (m + 1) ↦ Fin n → ℤ) c (fun r ↦ M r)) j

/-- Append a rightmost column `c : Fin m → ℤ` to an `m × n` integer matrix `M`. -/
def snocCol {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    Matrix (Fin m) (Fin (n + 1)) ℤ := (snocRow Mᵀ c)ᵀ

/-- Definitional equation for `snocCol`. -/
theorem snocCol_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    snocCol M c = (snocRow Mᵀ c)ᵀ := by rfl

/-- Transposing `snocCol M c` recovers `snocRow Mᵀ c`. -/
@[simp]
theorem snocCol_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    (snocCol M c)ᵀ = snocRow Mᵀ c := by rfl

/-- Transposing `snocRow M c` yields `snocCol Mᵀ c`. -/
theorem snocRow_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ) :
    (snocRow M c)ᵀ = snocCol Mᵀ c := by simp [snocCol_def]

/-- Evaluation of `snocCol M c` on columns from `M`. -/
@[simp]
theorem snocCol_apply_castSucc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ)
    (i : Fin m) (j : Fin n) : snocCol M c i (Fin.castSucc j) = M i j := by simp [snocCol_def]

/-- Evaluation of `snocCol M c` on the appended last column. -/
@[simp]
theorem snocCol_apply_last {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ)
    (i : Fin m) : snocCol M c i (Fin.last n) = c i := by simp [snocCol_def]

/-- Appending a row does not decrease `intRank`. -/
theorem intRank_le_snocRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ) :
    intRank M ≤ intRank (snocRow M c) := by
  have hmap : M.map (Int.cast : ℤ → ℚ) =
      ((snocRow M c).map (Int.cast : ℤ → ℚ)).submatrix Fin.castSucc id := by ext i j; simp
  rw [intRank_def, intRank_def, hmap]; exact Matrix.rank_submatrix_le _ _ _

/-- Appending a row increases `intRank` by at most `1`. -/
theorem intRank_snocRow_le_add_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ) :
    intRank (snocRow M c) ≤ intRank M + 1 := by
  rw [intRank_def, intRank_def, Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  let cQ : Fin n → ℚ := fun j ↦ (c j : ℚ)
  have hrange : Set.range ((snocRow M c).map (Int.cast : ℤ → ℚ)).row ⊆
      insert cQ (Set.range (M.map (Int.cast : ℤ → ℚ)).row) := by
    rintro _ ⟨i, rfl⟩
    refine Fin.lastCases (Or.inl (by ext j; simp [cQ])) (fun i₀ ↦ Or.inr ⟨i₀, by ext j; simp⟩) i
  have hfin := Submodule.finrank_mono
    ((Submodule.span_mono (R := ℚ) hrange).trans_eq (Submodule.span_insert cQ _))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (ℚ ∙ cQ) (Submodule.span ℚ (Set.range (M.map (Int.cast : ℤ → ℚ)).row))
  have hline : Module.finrank ℚ (ℚ ∙ cQ) ≤ 1 := by
    by_cases hcQ : cQ = 0
    · rw [hcQ, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · rw [finrank_span_singleton hcQ]
  omega

end SnocMatrix

/-! ### 4. Prime-Power Quotients and Thompson's Interlacing Divisibility Theorem -/

section ThompsonInterlacing

private def mulSubgroup (p k : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  (nsmulAddMonoidHom (p ^ k)).range

private lemma mulSubgroup_succ_le (p k : ℕ) (A : Type*) [AddCommGroup A] :
    mulSubgroup p (k + 1) A ≤ mulSubgroup p k A := by
  rintro _ ⟨x, rfl⟩; refine ⟨p • x, ?_⟩
  change p ^ k • (p • x) = p ^ (k + 1) • x; rw [← mul_nsmul, pow_succ, mul_comm]

private lemma card_mulSubgroup_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p m : ℕ) (e : A ≃+ B) : Nat.card (mulSubgroup p m A) = Nat.card (mulSubgroup p m B) :=
  Nat.card_congr (AddEquiv.toEquiv
    { toFun := fun x ↦ ⟨e x.1, let ⟨y, hy⟩ := x.2; ⟨e y, by
        change p ^ m • e y = e x.1; rw [← map_nsmul]; exact congrArg e hy⟩⟩
      invFun := fun x ↦ ⟨e.symm x.1, let ⟨y, hy⟩ := x.2; ⟨e.symm y, by
        change p ^ m • e.symm y = e.symm x.1; rw [← map_nsmul]; exact congrArg e.symm hy⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
      map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1) })

private lemma card_mulSubgroup_pi {n : ℕ} (p m : ℕ) (A : Fin n → Type*)
    [∀ i, AddCommGroup (A i)] :
    Nat.card (mulSubgroup p m (∀ i, A i)) = ∏ i : Fin n, Nat.card (mulSubgroup p m (A i)) := by
  have heq : mulSubgroup p m (∀ i, A i) ≃+ (∀ i : Fin n, mulSubgroup p m (A i)) :=
    { toFun := fun x i ↦ ⟨x.1 i, let ⟨y, hy⟩ := x.2; ⟨y i, congrFun hy i⟩⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1,
        let ⟨x, hx⟩ := Classical.axiom_of_choice fun i ↦ (f i).2; ⟨x, funext hx⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl,
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr heq.toEquiv, Nat.card_pi]

private lemma card_mulSubgroup_zmod_pow {p : ℕ} (hp : p.Prime) (e m : ℕ) :
    Nat.card (mulSubgroup p m (ZMod (p ^ e))) = p ^ (e - m) := by
  have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  by_cases hme : m ≤ e
  · have : NeZero (p ^ (e - m)) := ⟨(pow_pos hp.pos (e - m)).ne'⟩
    let ψ : ZMod (p ^ e) →+ ZMod (p ^ (e - m)) :=
      (ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le e m)) (ZMod (p ^ (e - m)))).toAddMonoidHom
    have hψ_surj : Function.Surjective ψ := fun y ↦ ⟨(y.val : ZMod (p ^ e)), by
      change (ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le e m)) (ZMod (p ^ (e - m))))
        (y.val : ZMod (p ^ e)) = y
      rw [ZMod.castHom_apply, ZMod.cast_natCast (Nat.pow_dvd_pow p (Nat.sub_le e m)),
        ZMod.natCast_zmod_val]⟩
    have hker : (nsmulAddMonoidHom (p ^ m) : ZMod (p ^ e) →+ ZMod (p ^ e)).ker = ψ.ker := by
      ext x; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
      change p ^ m • x = 0 ↔ (ZMod.cast x : ZMod (p ^ (e - m))) = 0
      have h1 : p ^ m • x = ((p ^ m * x.val : ℕ) : ZMod (p ^ e)) := by
        rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
      have h2 : (ZMod.cast x : ZMod (p ^ (e - m))) = ((x.val : ℕ) : ZMod (p ^ (e - m))) := by
        rw [← ZMod.cast_natCast (Nat.pow_dvd_pow p (Nat.sub_le e m)), ZMod.natCast_zmod_val]
      have hdvd : p ^ e ∣ p ^ m * x.val ↔ p ^ (e - m) ∣ x.val := by
        conv_rhs => rw [← Nat.mul_dvd_mul_iff_left (pow_pos hp.pos m), ← pow_add,
          Nat.add_sub_of_le hme]
      rw [h1, h2, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff, hdvd]
    have heq := (QuotientAddGroup.quotientKerEquivRange
      (nsmulAddMonoidHom (p ^ m) : ZMod (p ^ e) →+ ZMod (p ^ e))).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj))
    rw [← Nat.card_zmod (p ^ (e - m))]; exact Nat.card_congr heq.toEquiv
  · have hbot : mulSubgroup p m (ZMod (p ^ e)) = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩
      have h0 : ((p ^ m : ℕ) : ZMod (p ^ e)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p (Nat.le_of_not_ge hme))
      change p ^ m • x = 0; rw [nsmul_eq_mul, h0, zero_mul]
    rw [hbot, Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hme), pow_zero]; exact Nat.card_unique

private lemma card_mulSubgroup_pi_zmod {n p m : ℕ} (hp : p.Prime) (a : Fin n → ℕ) :
    Nat.card (mulSubgroup p m (∀ i : Fin n, ZMod (p ^ a i))) = p ^ (∑ i : Fin n, (a i - m)) := by
  have : ∀ i : Fin n, NeZero (p ^ a i) := fun i ↦ ⟨(pow_pos hp.pos (a i)).ne'⟩
  rw [card_mulSubgroup_pi p m fun i : Fin n ↦ ZMod (p ^ a i)]
  simp_rw [card_mulSubgroup_zmod_pow hp _ m, Finset.prod_pow_eq_pow_sum]

private lemma card_mulSubgroup_surj_cyclic_ker {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (π : G →+ H) (hsurj : Function.Surjective π)
    (g₀ : G) (hker : π.ker = AddSubgroup.zmultiples g₀) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ t : ℕ, (t = 1 ∨ t = p) ∧
      Nat.card (mulSubgroup p k G) * Nat.card (mulSubgroup p (k + 1) H) =
        Nat.card (mulSubgroup p k H) * Nat.card (mulSubgroup p (k + 1) G) * t := by
  let K (m : ℕ) : AddSubgroup G := mulSubgroup p m G ⊓ π.ker
  have hmul (m : ℕ) : Nat.card (mulSubgroup p m G) =
      Nat.card (mulSubgroup p m H) * Nat.card (K m) := by
    let πm : mulSubgroup p m G →+ mulSubgroup p m H :=
      { toFun := fun x ↦ ⟨π x.1, let ⟨y, hy⟩ := x.2; ⟨π y, by
          change p ^ m • π y = π x.1; rw [← map_nsmul]; exact congrArg π hy⟩⟩
        map_zero' := Subtype.ext (map_zero π)
        map_add' := fun x y ↦ Subtype.ext (π.map_add x.1 y.1) }
    have hπm_surj : Function.Surjective πm := fun ⟨z, y, hy⟩ ↦ by
      obtain ⟨x, rfl⟩ := hsurj y; refine ⟨⟨p ^ m • x, x, rfl⟩, Subtype.ext ?_⟩
      change π (p ^ m • x) = z; rw [map_nsmul]; exact hy
    let ek : πm.ker ≃+ K m :=
      { toFun := fun u ↦ ⟨u.1.1, u.1.2, Subtype.ext_iff.mp u.2⟩
        invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, Subtype.ext v.2.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    have hlag := πm.ker.index_mul_card
    have hidx : πm.ker.index = Nat.card (mulSubgroup p m H) := by
      rw [AddSubgroup.index_eq_card]
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective πm hπm_surj).toEquiv
    rw [hidx, Nat.card_congr ek.toEquiv] at hlag; exact hlag.symm
  let f : ℤ →+ G :=
    { toFun := fun z ↦ z • g₀, map_zero' := zero_zsmul g₀,
      map_add' := fun a b ↦ add_zsmul g₀ a b }
  let S₀ : AddSubgroup ℤ := (K k).comap f
  let f₀ : S₀ →+ K k :=
    { toFun := fun z ↦ ⟨f z.1, z.2⟩, map_zero' := Subtype.ext (map_zero f),
      map_add' := fun a b ↦ Subtype.ext (f.map_add a.1 b.1) }
  have : IsAddCyclic (K k) := isAddCyclic_of_surjective f₀ fun ⟨x, hx⟩ ↦ by
    obtain ⟨z, hz⟩ := hker ▸ hx.2
    exact ⟨⟨z, show f z ∈ K k by simpa [f, hz] using hx⟩, Subtype.ext hz⟩
  let H' : AddSubgroup (K k) := (K (k + 1)).comap (K k).subtype
  let Q := K k ⧸ H'
  have : IsAddCyclic Q :=
    isAddCyclic_of_surjective (QuotientAddGroup.mk' H') QuotientAddGroup.mk_surjective
  obtain ⟨u, hu⟩ := IsAddCyclic.exists_generator (α := Q)
  have hpu : p • u = 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap,
      AddSubgroup.coe_subtype]
    refine ⟨let ⟨y, hy⟩ := x.2.1; ⟨y, by
      change p ^ (k + 1) • y = p • x.1; rw [← hy]
      change p ^ (k + 1) • y = p • (p ^ k • y); rw [← mul_nsmul, pow_succ', mul_comm]⟩, ?_⟩
    change π (p • x.1) = 0; rw [map_nsmul, (x.2.2 : π x.1 = 0), smul_zero]
  have hdvd : Nat.card Q ∣ p := by
    have htop : (⊤ : AddSubgroup Q) = AddSubgroup.zmultiples u :=
      ((AddSubgroup.eq_top_iff' _).mpr hu).symm
    have hq : Nat.card Q = addOrderOf u := by
      rw [← Nat.card_zmultiples u, ← htop]; exact (Nat.card_congr AddSubgroup.topEquiv.toEquiv).symm
    exact hq ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpu
  have hK : Nat.card (K k) = Nat.card (K (k + 1)) * Nat.card Q := by
    let he : K (k + 1) ≃+ H' :=
      { toFun := fun x ↦ ⟨⟨x.1, inf_le_inf_right _ (mulSubgroup_succ_le p k G) x.2⟩, x.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl }
    have hlag := H'.index_mul_card
    rw [AddSubgroup.index_eq_card, ← Nat.card_congr he.toEquiv, mul_comm] at hlag; exact hlag.symm
  refine ⟨Nat.card Q, (Nat.dvd_prime hp).mp hdvd, ?_⟩; rw [hmul k, hmul (k + 1), hK]; ring

private lemma modSubgroup_snocRow_le {m n Q : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin n → ℤ) : Matrix.modSubgroup Q Mᵀ ≤ Matrix.modSubgroup Q (snocRow M c)ᵀ := by
  rintro x ⟨y, rfl⟩; refine ⟨Fin.snoc y 0, ?_⟩; ext i
  simp [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

private lemma ker_quotientMap_snocRow {m n Q : ℕ} [NeZero Q]
    (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ) :
    let π := QuotientAddGroup.map (Matrix.modSubgroup Q Mᵀ)
      (Matrix.modSubgroup Q (snocRow M c)ᵀ) (AddMonoidHom.id _)
      ((modSubgroup_snocRow_le M c).trans_eq (AddSubgroup.comap_id _).symm)
    π.ker = AddSubgroup.zmultiples (QuotientAddGroup.mk (Matrix.intCastVecHom (Fin n) Q c)) := by
  intro π; ext g; obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective g; dsimp only [π]
  rw [AddMonoidHom.mem_ker, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff,
    AddMonoidHom.id_apply, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨y, hy⟩; refine ⟨((y (Fin.last m)).val : ℤ), ?_⟩
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq, Matrix.mem_modSubgroup_iff]
    refine ⟨fun j : Fin m ↦ y (Fin.castSucc j), ?_⟩
    rw [← hy]; ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Matrix.modMulVec_apply, Matrix.mulVec,
      dotProduct, Matrix.map_apply, Matrix.transpose_apply, Matrix.intCastVecHom_apply,
      Int.coe_castRingHom, Fin.sum_univ_castSucc, snocRow_apply_castSucc, snocRow_apply_last]
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
  · rintro ⟨k, hk⟩
    have hcmem : Matrix.intCastVecHom (Fin n) Q c ∈ Matrix.modSubgroup Q (snocRow M c)ᵀ :=
      ⟨Pi.single (Fin.last m) 1, by
        ext i; simp [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]⟩
    have h0 : (QuotientAddGroup.mk (Matrix.intCastVecHom (Fin n) Q c) :
        (Fin n → ZMod Q) ⧸ Matrix.modSubgroup Q (snocRow M c)ᵀ) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hcmem
    have hmem : k • QuotientAddGroup.mk (Matrix.intCastVecHom (Fin n) Q c) ∈ π.ker := by
      dsimp only [π]; rw [AddMonoidHom.mem_ker, map_zsmul, QuotientAddGroup.map_mk,
        AddMonoidHom.id_apply, h0, smul_zero]
    rw [hk] at hmem; dsimp only [π] at hmem
    rwa [AddMonoidHom.mem_ker, QuotientAddGroup.map_mk, AddMonoidHom.id_apply,
      QuotientAddGroup.eq_zero_iff] at hmem

private lemma ker_zmod_castHom_pow {p E a : ℕ} (hp : p.Prime) (d : ℤ) (hd : 0 < d)
    (ha_eq : a = d.natAbs.factorization p) (hle : a ≤ E) :
    (ZMod.castHom (Nat.pow_dvd_pow p hle) (ZMod (p ^ a))).toAddMonoidHom.ker =
      (AddMonoidHom.mulLeft (d : ZMod (p ^ E))).range := by
  have : NeZero (p ^ E) := ⟨(pow_pos hp.pos E).ne'⟩
  have : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have hgcd : Nat.gcd (p ^ E) d.natAbs = p ^ a := by
    apply Nat.factorization_inj (Nat.gcd_ne_zero_right (Int.natAbs_ne_zero.mpr hd.ne'))
      (pow_pos hp.pos a).ne'
    ext q; rw [Nat.factorization_gcd (pow_pos hp.pos E).ne' (Int.natAbs_ne_zero.mpr hd.ne'),
      Finsupp.inf_apply, hp.factorization_pow, hp.factorization_pow]
    by_cases hqp : q = p <;> simp [hqp, ha_eq, min_eq_right (ha_eq ▸ hle)]
  have hpa_dvd : ((p ^ a : ℕ) : ℤ) ∣ d := by
    rw [← Int.natAbs_of_nonneg hd.le, Int.natCast_dvd_natCast]
    exact hgcd ▸ Nat.gcd_dvd_right (p ^ E) d.natAbs
  ext x; rw [AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    ZMod.castHom_apply, AddMonoidHom.mem_range]
  constructor
  · intro hx
    obtain ⟨m, hm⟩ : p ^ a ∣ x.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [ZMod.cast_natCast (Nat.pow_dvd_pow p hle), ZMod.natCast_zmod_val] using hx
    have hgcdZ : ((Nat.gcd (p ^ E) d.natAbs : ℕ) : ℤ) = (p ^ E : ℤ).gcd d := by simp [Int.gcd]
    have hxZ : (x.val : ℤ) = ((p ^ E : ℕ) : ℤ) * ((p ^ E : ℤ).gcdA d * m) +
        d * ((p ^ E : ℤ).gcdB d * m) := by
      calc (x.val : ℤ) = ((p ^ a * m : ℕ) : ℤ) := by rw [hm]
        _ = ((Nat.gcd (p ^ E) d.natAbs : ℕ) : ℤ) * m := by rw [hgcd, Int.natCast_mul]
        _ = ((p ^ E : ℤ) * (p ^ E : ℤ).gcdA d + d * (p ^ E : ℤ).gcdB d) * m := by
          rw [hgcdZ, Int.gcd_eq_gcd_ab]
        _ = _ := by norm_cast; ring
    refine ⟨((p ^ E : ℤ).gcdB d * m : ℤ), ?_⟩
    have hx_eq : x = ((x.val : ℤ) : ZMod (p ^ E)) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    change (d : ZMod (p ^ E)) * ((p ^ E : ℤ).gcdB d * m : ℤ) = x
    rw [hx_eq, hxZ]; push_cast
    have h0E' : (p : ZMod (p ^ E)) ^ E = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [h0E']; ring
  · rintro ⟨y, rfl⟩
    have h0 : (d : ZMod (p ^ a)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd d (p ^ a)).mpr hpa_dvd
    change ZMod.castHom (Nat.pow_dvd_pow p hle) (ZMod (p ^ a)) ((d : ZMod (p ^ E)) * y) = 0
    rw [map_mul, map_intCast, h0, zero_mul]

private lemma modSubgroup_mul_unit {m n Q : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (W : GL (Fin n) ℤ) :
    Matrix.modSubgroup Q (A * (W : Matrix (Fin n) (Fin n) ℤ)) = Matrix.modSubgroup Q A := by
  ext x; constructor <;> rintro ⟨y, rfl⟩
  · exact ⟨Matrix.modMulVec Q (W : Matrix (Fin n) (Fin n) ℤ) y, by
      rw [← AddMonoidHom.comp_apply, ← Matrix.modMulVec_mul]⟩
  · refine ⟨Matrix.modMulVec Q (↑W⁻¹ : Matrix (Fin n) (Fin n) ℤ) y, ?_⟩
    rw [← AddMonoidHom.comp_apply, ← Matrix.modMulVec_mul, Matrix.mul_assoc A, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.mul_one]

private lemma quotient_modSubgroup_equiv_pi_zmod {m n p E : ℕ} (hp : p.Prime)
    (M : Matrix (Fin m) (Fin n) ℤ)
    (hE : ∀ i : Fin (intRank M), (invFactor M i).natAbs.factorization p ≤ E) :
    let a : Fin n → ℕ := fun i ↦
      if (i : ℕ) < intRank M then (invFactor M i).natAbs.factorization p else E
    Nonempty (((Fin n → ZMod (p ^ E)) ⧸ Matrix.modSubgroup (p ^ E) Mᵀ) ≃+
      (∀ i : Fin n, ZMod (p ^ a i))) := by
  intro a; let Q := p ^ E; have : NeZero Q := ⟨(pow_pos hp.pos E).ne'⟩
  have ha_le : ∀ i : Fin n, a i ≤ E := fun i ↦ by
    dsimp [a]; split_ifs with hi
    · exact hE ⟨i, hi⟩
    · exact le_rfl
  obtain ⟨U, V, hSNF⟩ := exists_rect_snf_invFactor M
  let d : Fin (intRank M) → ℤ := fun i ↦ invFactor M i
  have hSNFT : (transposeGL V : Matrix (Fin n) (Fin n) ℤ) * Mᵀ *
      (transposeGL U : Matrix (Fin m) (Fin m) ℤ) = Matrix.rectDiagonal n m d := by
    have ht := congrArg Matrix.transpose hSNF
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.rectDiagonal_transpose] at ht
    simpa [transposeGL, Matrix.mul_assoc] using ht
  let ψV := Matrix.modMulVec Q (transposeGL V : Matrix (Fin n) (Fin n) ℤ)
  have hψV_bij : Function.Bijective ψV := Function.bijective_iff_has_inverse.mpr
    ⟨Matrix.modMulVec Q (↑(transposeGL V)⁻¹ : Matrix (Fin n) (Fin n) ℤ),
      fun x ↦ by rw [← AddMonoidHom.comp_apply, ← Matrix.modMulVec_mul]; simp,
      fun x ↦ by rw [← AddMonoidHom.comp_apply, ← Matrix.modMulVec_mul]; simp⟩
  let eV : (Fin n → ZMod Q) ≃+ (Fin n → ZMod Q) := AddEquiv.ofBijective ψV hψV_bij
  have heV_map : AddSubgroup.map eV.toAddMonoidHom (Matrix.modSubgroup Q Mᵀ) =
      Matrix.modSubgroup Q (Matrix.rectDiagonal n m d) := by
    rw [← hSNFT, modSubgroup_mul_unit]; ext x; constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, by
        have hcomp : eV.toAddMonoidHom (Matrix.modMulVec Q Mᵀ y) =
            Matrix.modMulVec Q ((transposeGL V : Matrix (Fin n) (Fin n) ℤ) * Mᵀ) y := by
          rw [Matrix.modMulVec_mul, AddMonoidHom.comp_apply]; rfl
        exact hcomp.symm⟩
    · rintro ⟨y, rfl⟩
      refine ⟨Matrix.modMulVec Q Mᵀ y, ⟨y, rfl⟩, ?_⟩
      rw [Matrix.modMulVec_mul, AddMonoidHom.comp_apply]; rfl
  let Φ : (Fin n → ZMod Q) →+ (∀ i : Fin n, ZMod (p ^ a i)) :=
    { toFun := fun x i ↦ ZMod.castHom (Nat.pow_dvd_pow p (ha_le i)) (ZMod (p ^ a i)) (x i)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp only [Pi.add_apply, map_add] }
  have hΦ_surj : Function.Surjective Φ := fun y ↦
    ⟨fun i ↦ ((y i).val : ZMod Q), funext fun i ↦ by
      have : NeZero (p ^ a i) := ⟨(pow_pos hp.pos (a i)).ne'⟩
      rw [AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.castHom_apply,
        ZMod.cast_natCast (Nat.pow_dvd_pow p (ha_le i)), ZMod.natCast_zmod_val]⟩
  have hmap : (Matrix.rectDiagonal n m d).map (Int.castRingHom (ZMod Q)) =
      Matrix.rectDiagonal n m (fun t : Fin (intRank M) ↦ (d t : ZMod Q)) :=
    map_rectDiagonal (Int.castRingHom (ZMod Q)) (map_zero _) d
  have hΦ_ker : Φ.ker = Matrix.modSubgroup Q (Matrix.rectDiagonal n m d) := by
    ext x; rw [AddMonoidHom.mem_ker, funext_iff, Matrix.mem_modSubgroup_iff]; constructor
    · intro hx
      have hcoord : ∀ i : Fin n, ∃ y : ZMod Q,
          (if h : (i : ℕ) < intRank M then (d ⟨i, h⟩ : ZMod Q) * y else 0) = x i := fun i ↦ by
        have hxi := hx i
        by_cases hi : (i : ℕ) < intRank M
        · have hk := ker_zmod_castHom_pow hp (d ⟨i, hi⟩) (invFactor_pos M hi)
            (by simp [a, d, hi]) (ha_le i)
          obtain ⟨y, hy⟩ := (hk ▸ hxi : x i ∈ (AddMonoidHom.mulLeft (d ⟨i, hi⟩ : ZMod Q)).range)
          exact ⟨y, by simpa [hi] using hy⟩
        · have haE : a i = E := by simp [a, hi]
          have h0 : x i = 0 := by
            have hcast : (ZMod.cast (x i) : ZMod (p ^ a i)) = 0 := hxi
            rw [haE] at hcast; simpa [Q, ZMod.cast_id] using hcast
          exact ⟨0, by simp [hi, h0]⟩
      choose y hy using hcoord
      refine ⟨fun j ↦ if hj : (j : ℕ) < intRank M then y ⟨j, lt_of_lt_of_le hj (intRank_le_right M)⟩
        else 0, funext fun i ↦ ?_⟩
      rw [Matrix.modMulVec_apply, hmap, Matrix.rectDiagonal_mulVec_apply]
      by_cases hi : (i : ℕ) < intRank M
      · simpa [hi, lt_of_lt_of_le hi (intRank_le_left M)] using hy i
      · simpa [hi] using hy i
    · rintro ⟨y, rfl⟩ i
      dsimp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Matrix.modMulVec_apply, hmap, Matrix.rectDiagonal_mulVec_apply]
      by_cases hi : (i : ℕ) < intRank M
      · have him : (i : ℕ) < m := lt_of_lt_of_le hi (intRank_le_left M)
        rw [dite_eq_left ⟨hi, him⟩]
        change (ZMod.castHom (Nat.pow_dvd_pow p (ha_le i)) (ZMod (p ^ a i))).toAddMonoidHom
          ((d ⟨i, hi⟩ : ZMod Q) * y ⟨i, him⟩) = 0
        rw [← AddMonoidHom.mem_ker, ker_zmod_castHom_pow hp (d ⟨i, hi⟩) (invFactor_pos M hi)
          (by simp [a, d, hi]) (ha_le i)]
        exact ⟨y ⟨i, him⟩, rfl⟩
      · simp [hi]
  exact ⟨(QuotientAddGroup.congr _ _ eV heV_map).trans
    ((QuotientAddGroup.quotientAddEquivOfEq hΦ_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦ_surj))⟩

private lemma monotone_index_le_iff {n : ℕ} {a : Fin n → ℕ} (ha : Monotone a)
    (i : Fin n) (k : ℕ) :
    a i ≤ k ↔ (i : ℕ) + 1 ≤ (Finset.univ.filter fun j : Fin n ↦ a j ≤ k).card := by
  constructor
  · intro hik
    have hsub : Finset.Iic i ⊆ Finset.univ.filter fun j : Fin n ↦ a j ≤ k := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (ha (Finset.mem_Iic.mp hj)).trans hik⟩
    simpa [Fin.card_Iic] using Finset.card_le_card hsub
  · intro hcard; by_contra hlt
    have hklt : k < a i := Nat.lt_of_not_le hlt
    have hsub : Finset.univ.filter (fun j : Fin n ↦ a j ≤ k) ⊆ Finset.Iio i := fun j hj ↦ by
      rw [Finset.mem_Iio]; by_contra hle
      exact absurd ((hklt.trans_le (ha (Fin.not_lt.mp hle))).trans_le
        (Finset.mem_filter.mp hj).2) (lt_irrefl _)
    have hle := Finset.card_le_card hsub; rw [Fin.card_Iio] at hle; omega

private lemma invFactor_snocRow_dvd_at_prime {m n p : ℕ} (hp : p.Prime)
    (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ) :
    let N := snocRow M c
    ∀ i : ℕ, (i < intRank M →
        (invFactor N i).natAbs.factorization p ≤ (invFactor M i).natAbs.factorization p) ∧
      (i + 1 < intRank N → i < intRank M →
        (invFactor M i).natAbs.factorization p ≤ (invFactor N (i + 1)).natAbs.factorization p) := by
  intro N; let r := intRank M; let s := intRank N
  let vM : Fin r → ℕ := fun i ↦ (invFactor M i).natAbs.factorization p
  let vN : Fin s → ℕ := fun j ↦ (invFactor N j).natAbs.factorization p
  let E : ℕ := 1 + (Finset.univ.sup vM) ⊔ (Finset.univ.sup vN)
  have hEM : ∀ i : Fin r, vM i < E := fun i ↦ by
    have := Finset.le_sup (f := vM) (Finset.mem_univ i); dsimp only [E]; omega
  have hEN : ∀ j : Fin s, vN j < E := fun j ↦ by
    have := Finset.le_sup (f := vN) (Finset.mem_univ j); dsimp only [E]; omega
  let a : Fin n → ℕ := fun i ↦ if (i : ℕ) < r then (invFactor M i).natAbs.factorization p else E
  let b : Fin n → ℕ := fun j ↦ if (j : ℕ) < s then (invFactor N j).natAbs.factorization p else E
  have ha_le : ∀ i, a i ≤ E := fun i ↦ by
    dsimp [a]; split_ifs with hi
    · exact (hEM ⟨i, hi⟩).le
    · rfl
  have hb_le : ∀ j, b j ≤ E := fun j ↦ by
    dsimp [b]; split_ifs with hj
    · exact (hEN ⟨j, hj⟩).le
    · rfl
  have mk_mono : ∀ {k : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (f : Fin n → ℕ)
      (hf : ∀ i : Fin n, f i = if (i : ℕ) < intRank A then
        (invFactor A i).natAbs.factorization p else E)
      (hbound : ∀ i : Fin (intRank A), (invFactor A i).natAbs.factorization p ≤ E),
      Monotone f := by
    intro k A f hf hbound i j hij; rw [hf i, hf j]
    by_cases hi : (i : ℕ) < intRank A <;> by_cases hj : (j : ℕ) < intRank A
    · simp only [hi, hj, ite_true]
      exact (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr (invFactor_pos A hi).ne')
        (Int.natAbs_ne_zero.mpr (invFactor_pos A hj).ne')).mpr
        (Int.natAbs_dvd_natAbs.mpr (invFactor_dvd A hij)) p
    · simp only [hi, hj, ite_true, ite_false]; exact hbound ⟨i, hi⟩
    · exact False.elim (hi (lt_of_le_of_lt hij hj))
    · simp only [hi, hj, ite_false]; exact le_rfl
  have ha_mono : Monotone a := mk_mono M a (fun _ ↦ rfl) fun i ↦ (hEM i).le
  have hb_mono : Monotone b := mk_mono N b (fun _ ↦ rfl) fun j ↦ (hEN j).le
  let Q := p ^ E; have : NeZero Q := ⟨(pow_pos hp.pos E).ne'⟩
  obtain ⟨eG⟩ := quotient_modSubgroup_equiv_pi_zmod hp M fun i ↦ (hEM i).le
  obtain ⟨eH⟩ := quotient_modSubgroup_equiv_pi_zmod hp N fun j ↦ (hEN j).le
  let π := QuotientAddGroup.map (Matrix.modSubgroup Q Mᵀ) (Matrix.modSubgroup Q Nᵀ)
    (AddMonoidHom.id _) (fun _ hx ↦ modSubgroup_snocRow_le M c hx)
  have hπ_surj : Function.Surjective π := fun y ↦
    let ⟨v, hv⟩ := QuotientAddGroup.mk_surjective y; ⟨QuotientAddGroup.mk v, hv⟩
  have hstep (f : Fin n → ℕ) (k : ℕ) : (∑ i : Fin n, (f i - k)) =
      (∑ i : Fin n, (f i - (k + 1))) + (n - (Finset.univ.filter fun i : Fin n ↦ f i ≤ k).card) := by
    have hpt (i : Fin n) : f i - k = (f i - (k + 1)) + if k < f i then 1 else 0 := by
      split_ifs <;> omega
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    congr 1
    have hsdiff : (Finset.univ \ Finset.univ.filter fun i : Fin n ↦ k < f i) =
        Finset.univ.filter fun i : Fin n ↦ f i ≤ k := by ext i; simp
    have hsum := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun i : Fin n ↦ k < f i) Finset.univ)
    rw [hsdiff, Finset.card_univ, Fintype.card_fin] at hsum; omega
  have hcount (k : ℕ) :
      (Finset.univ.filter fun i : Fin n ↦ a i ≤ k).card ≤
        (Finset.univ.filter fun j : Fin n ↦ b j ≤ k).card ∧
      (Finset.univ.filter fun j : Fin n ↦ b j ≤ k).card ≤
        (Finset.univ.filter fun i : Fin n ↦ a i ≤ k).card + 1 := by
    obtain ⟨t, ht, hcard⟩ := card_mulSubgroup_surj_cyclic_ker π hπ_surj _
      (ker_quotientMap_snocRow M c) hp k
    rw [card_mulSubgroup_congr p k eG, card_mulSubgroup_congr p (k + 1) eH,
      card_mulSubgroup_congr p k eH, card_mulSubgroup_congr p (k + 1) eG,
      card_mulSubgroup_pi_zmod hp a, card_mulSubgroup_pi_zmod hp b,
      card_mulSubgroup_pi_zmod hp b, card_mulSubgroup_pi_zmod hp a,
      ← pow_add, ← pow_add] at hcard
    have hA : (Finset.univ.filter fun i : Fin n ↦ a i ≤ k).card ≤ n :=
      (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
    have hB : (Finset.univ.filter fun j : Fin n ↦ b j ≤ k).card ≤ n :=
      (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
    have h1 := hstep a k; have h2 := hstep b k
    rcases ht with rfl | rfl
    · rw [mul_one] at hcard; have := Nat.pow_right_injective hp.two_le hcard; omega
    · rw [← pow_succ] at hcard; have := Nat.pow_right_injective hp.two_le hcard; omega
  have hba : ∀ i : Fin n, b i ≤ a i := fun i ↦ by
    by_cases hai : a i = E
    · exact hai ▸ hb_le i
    · exact (monotone_index_le_iff hb_mono i (a i)).mpr
        (((monotone_index_le_iff ha_mono i (a i)).mp le_rfl).trans (hcount (a i)).1)
  have hab : ∀ (i : ℕ) (hi : i + 1 < n), a ⟨i, by omega⟩ ≤ b ⟨i + 1, hi⟩ := fun i hi ↦ by
    by_cases hbi : b ⟨i + 1, hi⟩ = E
    · exact hbi ▸ ha_le ⟨i, by omega⟩
    · have h1 := (monotone_index_le_iff hb_mono ⟨i + 1, hi⟩ (b ⟨i + 1, hi⟩)).mp le_rfl
      have h2 := (hcount (b ⟨i + 1, hi⟩)).2
      exact (monotone_index_le_iff ha_mono ⟨i, by omega⟩ (b ⟨i + 1, hi⟩)).mpr (by
        simp only at h1 ⊢; omega)
  intro i; refine ⟨fun hi ↦ ?_, fun his hir ↦ ?_⟩
  · have his : i < s := lt_of_lt_of_le hi (intRank_le_snocRow M c)
    have h := hba ⟨i, lt_of_lt_of_le hi (intRank_le_right M)⟩
    dsimp only [a, b] at h; rwa [ite_eq_left hi, ite_eq_left his] at h
  · have h := hab i (lt_of_lt_of_le his (intRank_le_right N))
    dsimp only [a, b] at h; rwa [ite_eq_left hir, ite_eq_left his] at h

/-- **Thompson's Interlacing Divisibility Theorem (row extension).** Appending a row `c` to an
integer matrix `M` satisfies `intRank M ≤ intRank (snocRow M c) ≤ intRank M + 1` and the
interlacing divisibility chain `invFactor (snocRow M c) i ∣ invFactor M i ∣
invFactor (snocRow M c) (i + 1)` for all `i : ℕ`. -/
theorem thompson_interlacing_row {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ) :
    (intRank M ≤ intRank (snocRow M c) ∧ intRank (snocRow M c) ≤ intRank M + 1) ∧
      ∀ i : ℕ, invFactor (snocRow M c) i ∣ invFactor M i ∧
        invFactor M i ∣ invFactor (snocRow M c) (i + 1) := by
  refine ⟨⟨intRank_le_snocRow M c, intRank_snocRow_le_add_one M c⟩, fun i ↦ ?_⟩
  let N := snocRow M c
  constructor
  · by_cases hi : i < intRank M
    · have his : i < intRank N := lt_of_lt_of_le hi (intRank_le_snocRow M c)
      rw [← Int.natAbs_dvd_natAbs]
      exact (Nat.factorization_prime_le_iff_dvd
        (Int.natAbs_ne_zero.mpr (invFactor_pos N his).ne')
        (Int.natAbs_ne_zero.mpr (invFactor_pos M hi).ne')).mp fun p hp ↦
        (invFactor_snocRow_dvd_at_prime hp M c i).1 hi
    · rw [invFactor_eq_zero_of_ge M (Nat.le_of_not_lt hi)]; exact dvd_zero _
  · by_cases hi : i < intRank M
    · by_cases his : i + 1 < intRank N
      · rw [← Int.natAbs_dvd_natAbs]
        exact (Nat.factorization_prime_le_iff_dvd
          (Int.natAbs_ne_zero.mpr (invFactor_pos M hi).ne')
          (Int.natAbs_ne_zero.mpr (invFactor_pos N his).ne')).mp fun p hp ↦
          (invFactor_snocRow_dvd_at_prime hp M c i).2 his hi
      · rw [invFactor_eq_zero_of_ge N (Nat.le_of_not_lt his)]; exact dvd_zero _
    · have hsi : intRank N ≤ i + 1 :=
        (intRank_snocRow_le_add_one M c).trans (Nat.add_le_add_right (Nat.le_of_not_lt hi) 1)
      rw [invFactor_eq_zero_of_ge M (Nat.le_of_not_lt hi), invFactor_eq_zero_of_ge N hsi]

/-- If appending a row preserves `intRank`, then `maxInvFactor (snocRow M c) ∣ maxInvFactor M`. -/
theorem maxInvFactor_snocRow_dvd_of_rank_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin n → ℤ) (hrank : intRank (snocRow M c) = intRank M) :
    maxInvFactor (snocRow M c) ∣ maxInvFactor M := by
  by_cases h0 : 0 < intRank M
  · simp only [maxInvFactor_def, ite_eq_left h0, hrank]
    exact ((thompson_interlacing_row M c).2 (intRank M - 1)).1
  · simp [maxInvFactor_def, hrank, Nat.eq_zero_of_not_pos h0]

/-- If appending a row increases `intRank` by `1`, then
`maxInvFactor M ∣ maxInvFactor (snocRow M c)`. -/
theorem maxInvFactor_dvd_snocRow_of_rank_succ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin n → ℤ) (hrank : intRank (snocRow M c) = intRank M + 1) :
    maxInvFactor M ∣ maxInvFactor (snocRow M c) := by
  by_cases h0 : 0 < intRank M
  · simp only [maxInvFactor_def, ite_eq_left h0, hrank]
    rw [ite_eq_left (Nat.succ_pos _), Nat.add_sub_cancel]
    have hprev := ((thompson_interlacing_row M c).2 (intRank M - 1)).2
    rwa [Nat.sub_add_cancel h0] at hprev
  · simp [maxInvFactor_def, Nat.eq_zero_of_not_pos h0]

/-- **Thompson's Interlacing Divisibility Theorem (column extension).** Appending a column `c` to
an integer matrix `M` satisfies `intRank M ≤ intRank (snocCol M c) ≤ intRank M + 1` and the
interlacing divisibility chain `invFactor (snocCol M c) i ∣ invFactor M i ∣
invFactor (snocCol M c) (i + 1)` for all `i : ℕ`. -/
theorem thompson_interlacing_col {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    (intRank M ≤ intRank (snocCol M c) ∧ intRank (snocCol M c) ≤ intRank M + 1) ∧
      ∀ i : ℕ, invFactor (snocCol M c) i ∣ invFactor M i ∧
        invFactor M i ∣ invFactor (snocCol M c) (i + 1) := by
  simpa only [← intRank_transpose M, ← intRank_transpose (snocCol M c),
    ← invFactor_transpose M, ← invFactor_transpose (snocCol M c), snocCol_transpose] using
    thompson_interlacing_row Mᵀ c

/-- If appending a column preserves `intRank`, then `maxInvFactor (snocCol M c) ∣ maxInvFactor M`.
-/
theorem maxInvFactor_snocCol_dvd_of_rank_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m → ℤ) (hrank : intRank (snocCol M c) = intRank M) :
    maxInvFactor (snocCol M c) ∣ maxInvFactor M := by
  have hrankT : intRank (snocRow Mᵀ c) = intRank Mᵀ := by
    rw [← snocCol_transpose, intRank_transpose, intRank_transpose, hrank]
  rw [← maxInvFactor_transpose (snocCol M c), ← maxInvFactor_transpose M, snocCol_transpose]
  exact maxInvFactor_snocRow_dvd_of_rank_eq Mᵀ c hrankT

/-- If appending a column increases `intRank` by `1`, then
`maxInvFactor M ∣ maxInvFactor (snocCol M c)`. -/
theorem maxInvFactor_dvd_snocCol_of_rank_succ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin m → ℤ) (hrank : intRank (snocCol M c) = intRank M + 1) :
    maxInvFactor M ∣ maxInvFactor (snocCol M c) := by
  have hrankT : intRank (snocRow Mᵀ c) = intRank Mᵀ + 1 := by
    rw [← snocCol_transpose, intRank_transpose, intRank_transpose, hrank]
  rw [← maxInvFactor_transpose (snocCol M c), ← maxInvFactor_transpose M, snocCol_transpose]
  exact maxInvFactor_dvd_snocRow_of_rank_succ Mᵀ c hrankT

end ThompsonInterlacing

end Papers.arxiv_2601_02912
