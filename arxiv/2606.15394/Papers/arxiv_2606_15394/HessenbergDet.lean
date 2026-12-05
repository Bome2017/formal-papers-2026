module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, with an
   appendix by Ken Ono, "Dominant Zeros of Nekrasov--Okounkov Polynomials", arXiv:2606.15394,
   https://arxiv.org/abs/2606.15394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15394.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Hessenberg Determinant Representations for Generalized D'Arcais Polynomials

This module formalizes Sections 3 and 4 (and the determinant identity and entry-sign pattern of
Theorem 2.3) of Heim--Neuhauser--Ono on generalized D'Arcais polynomials, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2606_15394.det_hessenbergPencil_eq_aeval_genDArcaisPoly`,
  `det_X_smul_inv_diagWeightMatrix_mul_lowerDivisorMatrix_sub_eq`: Proposition 3.1, expressing
  $\mathrm{P}_n^h(z)$ as $\det(z H_n^{-1} L_n - U_n)$.
* `Papers.arxiv_2606_15394.lowerDivisorMatrix_mul_invLowerDivisorMatrix`,
  `inv_lowerDivisorMatrix_eq`, `det_lowerDivisorMatrix`: Proposition 4.1, showing that
  $L_n$ is lower unitriangular with explicit inverse $L_n^{-1} = ((-1)^{i-j} c_{i-j})$.
* `Papers.arxiv_2606_15394.genDArcaisPoly_eq_inv_det_mul_charpoly_eigenMatrixA`: Eq. (4.1),
  expressing $\mathrm{P}_n^h(z) = \det(H_n)^{-1} \det(z I_n - A_n^h)$.
* `Papers.arxiv_2606_15394.charpoly_neg_conjugatedMatrixB`,
  `charpoly_conjugatedMatrixB_succ`, `charpoly_eigenMatrixA_comp_neg`,
  `genDArcaisPoly_comp_neg_X_eq_charpoly_hessenbergM`: Section 4.3 and the determinant identity of
  Theorem 2.3 relating $\mathrm{P}_n^h(-z)$ to $\det(z I_{n-1} - M_n^h)$.
* `Papers.arxiv_2606_15394.hessenbergM_nonneg_of_coeffC_nonneg`,
  `hessenbergM_entry_pos_iff_of_coeffC_pos`, `hessenbergM_entry_eq_zero_of_gt`: conditional entry
  nonnegativity and strict sign pattern of $M_n^h$ given nonnegativity or positivity of $(c_m)$.

## Source correspondence

* Source: Bernhard Heim, Markus Neuhauser, with an appendix by Ken Ono,
  *Dominant Zeros of Nekrasov--Okounkov Polynomials*, `arXiv:2606.15394`
  (`HN_Frobenius_13062026.tex`, Theorem 2.3 `\label{th:Hessenberg}`, Section 3 Proposition 3.1
  `\label{Hessenberg}`, Section 4 Eq. `\eqref{det:formula}` and Proposition 4.1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15394

open Polynomial Matrix
open scoped ArithmeticFunction

/-! ### Proposition 3.1: Hessenberg determinant representation -/

/-- Entrywise formula for $H_n^{-1} L_n$ when $h$ is a normalized positive sequence. -/
theorem inv_diagWeightMatrix_mul_lowerDivisorMatrix_apply {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h)
    {n : ℕ} (i j : Fin n) :
    ((diagWeightMatrix h n)⁻¹ * lowerDivisorMatrix n) i j =
      if j.1 ≤ i.1 then (h (i.1 + 1))⁻¹ * (ArithmeticFunction.sigma 1 (i.1 - j.1 + 1) : ℝ)
      else 0 := by
  rw [inv_diagWeightMatrix hh n, Matrix.diagonal_mul, lowerDivisorMatrix_apply]
  by_cases hji : j.1 ≤ i.1
  · simp [hji]
  · simp [hji]

private noncomputable def hessenbergPencil {A : Type*} [CommRing A] [Algebra ℝ A]
    (h : ℕ → ℝ) (n : ℕ) (z : A) : Matrix (Fin n) (Fin n) A :=
  z • (((diagWeightMatrix h n)⁻¹ * lowerDivisorMatrix n).map (algebraMap ℝ A)) -
    (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) A)

private lemma hessenbergPencil_apply {A : Type*} [CommRing A] [Algebra ℝ A] {h : ℕ → ℝ}
    (hh : IsNormalizedPosSeq h) {n : ℕ} (z : A) (i j : Fin n) :
    hessenbergPencil h n z i j =
      if j.1 ≤ i.1 then
        z * algebraMap ℝ A
          ((h (i.1 + 1))⁻¹ * (ArithmeticFunction.sigma 1 (i.1 - j.1 + 1) : ℝ))
      else if j.1 = i.1 + 1 then -1 else 0 := by
  simp only [hessenbergPencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, inv_diagWeightMatrix_mul_lowerDivisorMatrix_apply hh,
    TauCeti.superdiagonalShift_apply]
  by_cases hji : j.1 ≤ i.1
  · have hne : j.1 ≠ i.1 + 1 := by omega
    simp [hji, hne]
  · by_cases hsucc : j.1 = i.1 + 1
    · simp [hsucc]
    · simp [hji, hsucc]

private lemma hessenbergPencil_val_congr {A : Type*} [CommRing A] [Algebra ℝ A] {h : ℕ → ℝ}
    (hh : IsNormalizedPosSeq h) (z : A) {n₁ n₂ : ℕ} {i₁ j₁ : Fin n₁} {i₂ j₂ : Fin n₂}
    (hi : i₁.1 = i₂.1) (hj : j₁.1 = j₂.1) :
    hessenbergPencil h n₁ z i₁ j₁ = hessenbergPencil h n₂ z i₂ j₂ := by
  simp only [hessenbergPencil_apply hh, hi, hj]

private lemma hessenbergPencil_submatrix_det {A : Type*} [CommRing A] [Algebra ℝ A] {h : ℕ → ℝ}
    (hh : IsNormalizedPosSeq h) (z : A) {d : ℕ} (j : Fin (d + 1)) :
    ((hessenbergPencil h (d + 1) z).submatrix (Fin.last d).succAbove j.succAbove).det =
      (-1 : A) ^ (d - j.1) * (hessenbergPencil h j.1 z).det := by
  let M : Matrix (Fin d) (Fin d) A :=
    (hessenbergPencil h (d + 1) z).submatrix (Fin.last d).succAbove j.succAbove
  let p : Fin d → Prop := fun r ↦ r.1 < j.1
  have hzero : ∀ r, p r → ∀ c, ¬p c → M r c = 0 := by
    intro r hr c hc
    have hc_le : j ≤ c.castSucc := by
      rw [Fin.le_def, Fin.val_castSucc]
      dsimp [p] at hc
      omega
    have hr_val : ((Fin.last d).succAbove r : Fin (d + 1)).1 = r.1 := by
      rw [Fin.succAbove_last_apply, Fin.val_castSucc]
    have hc_val : (j.succAbove c : Fin (d + 1)).1 = c.1 + 1 := by
      rw [Fin.succAbove_of_le_castSucc j c hc_le, Fin.val_succ]
    dsimp [M]
    rw [hessenbergPencil_apply hh, hr_val, hc_val]
    have h1 : ¬ c.1 + 1 ≤ r.1 := by dsimp [p] at hr hc; omega
    have h2 : c.1 ≠ r.1 := by dsimp [p] at hr hc; omega
    simp [h1, h2]
  have hblock := Matrix.twoBlockTriangular_det' M p hzero
  let e₁ : Fin j.1 ≃ {r : Fin d // p r} :=
    { toFun := fun r ↦ ⟨⟨r.1, by omega⟩, r.isLt⟩
      invFun := fun r ↦ ⟨r.1.1, r.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hUL : (M.toSquareBlockProp p).det = (hessenbergPencil h j.1 z).det := by
    rw [← Matrix.det_reindex_self e₁.symm]
    congr 1
    ext r c
    have hc_lt : (⟨c.1, by omega⟩ : Fin d).castSucc < j := Fin.lt_def.mpr c.isLt
    have hr_val : ((Fin.last d).succAbove (e₁ r).1 : Fin (d + 1)).1 = r.1 := by
      rw [Fin.succAbove_last_apply, Fin.val_castSucc]
      rfl
    have hc_val : (j.succAbove (e₁ c).1 : Fin (d + 1)).1 = c.1 := by
      dsimp [e₁]
      rw [Fin.succAbove_of_castSucc_lt j _ hc_lt, Fin.val_castSucc]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.toSquareBlockProp_def,
      Matrix.of_apply, M, Matrix.submatrix_apply]
    exact hessenbergPencil_val_congr hh z hr_val hc_val
  let q : Fin d → Prop := fun r ↦ ¬ p r
  let L : Matrix {r : Fin d // q r} {r : Fin d // q r} A := M.toSquareBlockProp q
  have hLtri : L.IsLowerTriangular := by
    intro r c hrc
    have hrc_val : r.1.1 < c.1.1 := hrc
    have hc_le : j ≤ c.1.castSucc := by
      rw [Fin.le_def, Fin.val_castSucc]
      have hcq : ¬ c.1.1 < j.1 := c.2
      omega
    have hr_val : ((Fin.last d).succAbove r.1 : Fin (d + 1)).1 = r.1.1 := by
      rw [Fin.succAbove_last_apply, Fin.val_castSucc]
    have hc_val : (j.succAbove c.1 : Fin (d + 1)).1 = c.1.1 + 1 := by
      rw [Fin.succAbove_of_le_castSucc j c.1 hc_le, Fin.val_succ]
    dsimp [L, M]
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.submatrix_apply,
      hessenbergPencil_apply hh, hr_val, hc_val]
    have h1 : ¬ c.1.1 + 1 ≤ r.1.1 := by omega
    have h2 : c.1.1 ≠ r.1.1 := by omega
    simp [h1, h2]
  have hLdiag : ∀ r : {r : Fin d // q r}, L r r = -1 := by
    intro r
    have hr_le : j ≤ r.1.castSucc := by
      rw [Fin.le_def, Fin.val_castSucc]
      have hrq : ¬ r.1.1 < j.1 := r.2
      omega
    have hr_val : ((Fin.last d).succAbove r.1 : Fin (d + 1)).1 = r.1.1 := by
      rw [Fin.succAbove_last_apply, Fin.val_castSucc]
    have hc_val : (j.succAbove r.1 : Fin (d + 1)).1 = r.1.1 + 1 := by
      rw [Fin.succAbove_of_le_castSucc j r.1 hr_le, Fin.val_succ]
    dsimp [L, M]
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.submatrix_apply,
      hessenbergPencil_apply hh, hr_val, hc_val]
    simp
  let e₂ : Fin (d - j.1) ≃ {r : Fin d // q r} :=
    { toFun := fun k ↦ ⟨⟨j.1 + k.1, by omega⟩, by dsimp [q, p]; omega⟩
      invFun := fun r ↦ ⟨r.1.1 - j.1, by omega⟩
      left_inv := fun k ↦ by ext; dsimp; omega
      right_inv := fun r ↦ by
        ext
        have hrq : ¬ r.1.1 < j.1 := r.2
        dsimp
        omega }
  have hLR : L.det = (-1 : A) ^ (d - j.1) := by
    rw [Matrix.det_of_isLowerTriangular L hLtri]
    have hprod : ∏ r : {r : Fin d // q r}, L r r = ∏ _r : {r : Fin d // q r}, (-1 : A) :=
      Finset.prod_congr rfl fun r _ ↦ hLdiag r
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_congr e₂.symm, Fintype.card_fin]
  change M.det = (-1 : A) ^ (d - j.1) * (hessenbergPencil h j.1 z).det
  rw [hblock, hUL]
  change (hessenbergPencil h j.1 z).det * L.det = (-1 : A) ^ (d - j.1) * _
  rw [hLR, mul_comm]

/-- **Proposition 3.1**: over any commutative $\mathbb{R}$-algebra $A$ and any $z \in A$,
$\det(z H_n^{-1} L_n - U_n) = \mathrm{P}_n^h(z)$. -/
theorem det_hessenbergPencil_eq_aeval_genDArcaisPoly {A : Type*} [CommRing A] [Algebra ℝ A]
    {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n : ℕ) (z : A) :
    (z • (((diagWeightMatrix h n)⁻¹ * lowerDivisorMatrix n).map (algebraMap ℝ A)) -
      (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) A)).det =
        Polynomial.aeval z (genDArcaisPoly h n) := by
  change (hessenbergPencil h n z).det = Polynomial.aeval z (genDArcaisPoly h n)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Matrix.det_isEmpty, genDArcaisPoly_zero, map_one]
    | succ d =>
      rw [Matrix.det_succ_row (hessenbergPencil h (d + 1) z) (Fin.last d)]
      have hterm : ∀ j : Fin (d + 1),
          (-1 : A) ^ ((Fin.last d : ℕ) + (j : ℕ)) *
            hessenbergPencil h (d + 1) z (Fin.last d) j *
            ((hessenbergPencil h (d + 1) z).submatrix (Fin.last d).succAbove
              j.succAbove).det =
            algebraMap ℝ A (h (d + 1))⁻¹ * z *
              (algebraMap ℝ A (ArithmeticFunction.sigma 1 (d - j.1 + 1) : ℝ) *
                Polynomial.aeval z (genDArcaisPoly h j.1)) := by
        intro j
        have hjlt : j.1 < d + 1 := j.isLt
        have hjle : j.1 ≤ d := Nat.lt_succ_iff.mp hjlt
        rw [hessenbergPencil_submatrix_det hh z j, ih j.1 hjlt, Fin.val_last,
          hessenbergPencil_apply hh z (Fin.last d) j, Fin.val_last, map_mul]
        simp only [hjle, ↓reduceIte]
        have hsign : (-1 : A) ^ (d + j.1) * (-1 : A) ^ (d - j.1) = 1 := by
          rw [← pow_add]
          have hexp : d + j.1 + (d - j.1) = 2 * d := by omega
          rw [hexp, pow_mul]
          norm_num
        calc
          (-1 : A) ^ (d + j.1) *
              (z * (algebraMap ℝ A (h (d + 1))⁻¹ *
                algebraMap ℝ A (ArithmeticFunction.sigma 1 (d - j.1 + 1) : ℝ))) *
              ((-1 : A) ^ (d - j.1) * Polynomial.aeval z (genDArcaisPoly h j.1)) =
              ((-1 : A) ^ (d + j.1) * (-1 : A) ^ (d - j.1)) *
                (algebraMap ℝ A (h (d + 1))⁻¹ * z *
                  (algebraMap ℝ A (ArithmeticFunction.sigma 1 (d - j.1 + 1) : ℝ) *
                    Polynomial.aeval z (genDArcaisPoly h j.1))) := by ring
          _ = algebraMap ℝ A (h (d + 1))⁻¹ * z *
                (algebraMap ℝ A (ArithmeticFunction.sigma 1 (d - j.1 + 1) : ℝ) *
                  Polynomial.aeval z (genDArcaisPoly h j.1)) := by rw [hsign, one_mul]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
        aeval_genDArcaisPoly_of_pos h (Nat.succ_pos d) z]
      congr 1
      refine Finset.sum_nbij (fun j : Fin (d + 1) ↦ d + 1 - j.1) ?_ ?_ ?_ ?_
      · intro j _
        rw [Finset.mem_Icc]
        have := j.isLt
        omega
      · intro a _ b _ hab
        ext
        have ha := a.isLt
        have hb := b.isLt
        dsimp at hab
        omega
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkd⟩
        refine ⟨⟨d + 1 - k, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp
        omega
      · intro j _
        have hjlt := j.isLt
        have hsub1 : d - j.1 + 1 = d + 1 - j.1 := by omega
        have hsub2 : d + 1 - (d + 1 - j.1) = j.1 := by omega
        dsimp
        rw [hsub1, hsub2]

/-- **Proposition 3.1** as a polynomial identity in $\mathbb{R}[X]$:
$\mathrm{P}_n^h(X) = \det(X H_n^{-1} L_n - U_n)$. -/
theorem det_X_smul_inv_diagWeightMatrix_mul_lowerDivisorMatrix_sub_eq {h : ℕ → ℝ}
    (hh : IsNormalizedPosSeq h) (n : ℕ) :
    ((Polynomial.X : ℝ[X]) • (((diagWeightMatrix h n)⁻¹ * lowerDivisorMatrix n).map
        (Polynomial.C : ℝ →+* ℝ[X])) -
      (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ[X])).det =
        genDArcaisPoly h n := by
  have hmain := det_hessenbergPencil_eq_aeval_genDArcaisPoly (A := ℝ[X]) hh n Polynomial.X
  simpa [Polynomial.algebraMap_eq] using hmain

/-- **Proposition 3.1** evaluated at a real parameter $z \in \mathbb{R}$. -/
theorem det_smul_inv_diagWeightMatrix_mul_lowerDivisorMatrix_sub_eq_eval {h : ℕ → ℝ}
    (hh : IsNormalizedPosSeq h) (n : ℕ) (z : ℝ) :
    (z • ((diagWeightMatrix h n)⁻¹ * lowerDivisorMatrix n) -
      (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ)).det =
        (genDArcaisPoly h n).eval z := by
  have hmain := det_hessenbergPencil_eq_aeval_genDArcaisPoly (A := ℝ) hh n z
  simpa [Polynomial.aeval_def] using hmain

/-- **Proposition 3.1** evaluated at a complex parameter $z \in \mathbb{C}$. -/
theorem det_smul_inv_diagWeightMatrix_mul_lowerDivisorMatrix_sub_eq_aeval_complex {h : ℕ → ℝ}
    (hh : IsNormalizedPosSeq h) (n : ℕ) (z : ℂ) :
    (z • (((diagWeightMatrix h n)⁻¹ * lowerDivisorMatrix n).map Complex.ofRealHom) -
      (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℂ)).det =
        Polynomial.aeval z (genDArcaisPoly h n) := by
  exact det_hessenbergPencil_eq_aeval_genDArcaisPoly (A := ℂ) hh n z

/-! ### Proposition 4.1: Lower triangularity and explicit inverse of $L_n$ -/

/-- The divisor-sum Toeplitz matrix $L_n$ is lower triangular. -/
theorem isLowerTriangular_lowerDivisorMatrix (n : ℕ) :
    (lowerDivisorMatrix n).IsLowerTriangular := by
  intro i j hij
  have hij_nat : i.1 < j.1 := hij
  simp [hij_nat.not_ge]

/-- The determinant of $L_n$ equals $1$. -/
theorem det_lowerDivisorMatrix (n : ℕ) : (lowerDivisorMatrix n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (lowerDivisorMatrix n)
    (isLowerTriangular_lowerDivisorMatrix n)]
  exact Finset.prod_eq_one fun i _ ↦ lowerDivisorMatrix_apply_same i

/-- The determinant of $L_n$ is a unit in $\mathbb{R}$. -/
theorem isUnit_det_lowerDivisorMatrix (n : ℕ) : IsUnit (lowerDivisorMatrix n).det := by
  rw [det_lowerDivisorMatrix]
  exact isUnit_one

/-- The matrix $L_n$ is invertible. -/
theorem isUnit_lowerDivisorMatrix (n : ℕ) : IsUnit (lowerDivisorMatrix n) := by
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_lowerDivisorMatrix n)

/-- **Proposition 4.1 (right inverse)**: $L_n L_n^{-1} = I_n$ using the explicit formula
$(L_n^{-1})_{ij} = (-1)^{i-j} c_{i-j}$ for $i \ge j$. -/
theorem lowerDivisorMatrix_mul_invLowerDivisorMatrix (n : ℕ) :
    lowerDivisorMatrix n * invLowerDivisorMatrix n = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  rcases lt_trichotomy i.1 j.1 with hij | hij | hji
  · rw [Matrix.one_apply_ne (by intro h; subst h; omega)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k.1 ≤ i.1
    · have hjk : ¬ j.1 ≤ k.1 := by omega
      simp [hjk]
    · simp [hki]
  · have hij' : i = j := Fin.ext hij
    subst hij'
    rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
    · rw [lowerDivisorMatrix_apply_same, invLowerDivisorMatrix_apply_same, mul_one]
    · intro k _ hki
      by_cases hki_le : k.1 ≤ i.1
      · have hik_not : ¬ i.1 ≤ k.1 := by
          intro hik_le
          exact hki (Fin.ext (le_antisymm hki_le hik_le))
        simp [hik_not]
      · simp [hki_le]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [Matrix.one_apply_ne (by intro h; subst h; omega)]
    let d := i.1 - j.1
    have hd : 1 ≤ d := by dsimp [d]; omega
    let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ j.1 ≤ k.1 ∧ k.1 ≤ i.1
    have hsub : ∑ k : Fin n, lowerDivisorMatrix n i k * invLowerDivisorMatrix n k j =
        ∑ k ∈ S, lowerDivisorMatrix n i k * invLowerDivisorMatrix n k j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_
      have hk_not : ¬ (j.1 ≤ k.1 ∧ k.1 ≤ i.1) := by
        simpa [S] using hk
      by_cases hki : k.1 ≤ i.1
      · have hjk : ¬ j.1 ≤ k.1 := fun hjk ↦ hk_not ⟨hjk, hki⟩
        simp [hjk]
      · simp [hki]
    rw [hsub]
    have hbij : ∑ k ∈ S, lowerDivisorMatrix n i k * invLowerDivisorMatrix n k j =
        ∑ m ∈ Finset.range (d + 1), (-1 : ℝ) ^ d *
          ((((-1 : ℤ) ^ (d - m) *
            (ArithmeticFunction.sigma 1 (d - m + 1) : ℤ) * coeffC m : ℤ) : ℝ)) := by
      refine Finset.sum_nbij (fun k : Fin n ↦ k.1 - j.1) ?_ ?_ ?_ ?_
      · intro k hk
        have hkS := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_range]
        dsimp [d]
        omega
      · intro a ha b hb hab
        have haS := (Finset.mem_filter.mp ha).2
        have hbS := (Finset.mem_filter.mp hb).2
        ext
        dsimp at hab
        omega
      · intro m hm
        have hm' : m < d + 1 := Finset.mem_range.mp hm
        have hi_lt : i.1 < n := i.isLt
        have hji_le : j.1 ≤ i.1 := hji.le
        refine ⟨⟨j.1 + m, by dsimp [d] at hm'; omega⟩, ?_, ?_⟩
        · dsimp only [S]
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp [d] at hm' ⊢
          omega
        · dsimp
          omega
      · intro k hk
        have hkS := (Finset.mem_filter.mp hk).2
        have hki : k.1 ≤ i.1 := hkS.2
        have hjk : j.1 ≤ k.1 := hkS.1
        have hsub_eq : i.1 - k.1 = d - (k.1 - j.1) := by dsimp [d]; omega
        have hsign : (-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - (k.1 - j.1)) = (-1 : ℝ) ^ (k.1 - j.1) := by
          rw [← pow_add]
          have hexp : d + (d - (k.1 - j.1)) = 2 * (d - (k.1 - j.1)) + (k.1 - j.1) := by
            dsimp [d]; omega
          rw [hexp, pow_add, pow_mul]
          norm_num
        simp only [lowerDivisorMatrix_apply, invLowerDivisorMatrix_apply, hki, hjk, ↓reduceIte,
          hsub_eq, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
        rw [← hsign]
        ring
    rw [hbij, ← Finset.mul_sum, ← Int.cast_sum, sum_sigma_alt_mul_coeffC hd, Int.cast_zero,
      mul_zero]

/-- **Proposition 4.1 (left inverse)**: $L_n^{-1} L_n = I_n$. -/
theorem invLowerDivisorMatrix_mul_lowerDivisorMatrix (n : ℕ) :
    invLowerDivisorMatrix n * lowerDivisorMatrix n = 1 := by
  have hR := Matrix.inv_eq_right_inv (lowerDivisorMatrix_mul_invLowerDivisorMatrix n)
  have hL := Matrix.nonsing_inv_mul (lowerDivisorMatrix n) (isUnit_det_lowerDivisorMatrix n)
  rwa [hR] at hL

/-- **Proposition 4.1**: the nonsingular inverse of $L_n$ equals `invLowerDivisorMatrix n`. -/
theorem inv_lowerDivisorMatrix_eq (n : ℕ) :
    (lowerDivisorMatrix n)⁻¹ = invLowerDivisorMatrix n := by
  exact Matrix.inv_eq_right_inv (lowerDivisorMatrix_mul_invLowerDivisorMatrix n)

/-! ### Eq. (4.1): Characteristic polynomial representation in terms of $A_n^h$ -/

/-- Factor identity $H_n^{-1} L_n A_n^h = U_n$ for normalized positive $h$. -/
theorem inv_diagWeightMatrix_mul_lowerDivisorMatrix_mul_eigenMatrixA {h : ℕ → ℝ}
    (hh : IsNormalizedPosSeq h) (n : ℕ) :
    (diagWeightMatrix h n)⁻¹ * lowerDivisorMatrix n * eigenMatrixA h n =
      (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ) := by
  rw [eigenMatrixA_def]
  have hL : lowerDivisorMatrix n * invLowerDivisorMatrix n = 1 :=
    lowerDivisorMatrix_mul_invLowerDivisorMatrix n
  have hH : (diagWeightMatrix h n)⁻¹ * diagWeightMatrix h n = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_det_diagWeightMatrix hh n)
  calc
    (diagWeightMatrix h n)⁻¹ * lowerDivisorMatrix n *
        (invLowerDivisorMatrix n * diagWeightMatrix h n *
          (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ)) =
        (diagWeightMatrix h n)⁻¹ *
          ((lowerDivisorMatrix n * invLowerDivisorMatrix n) * diagWeightMatrix h n) *
          (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ) := by
      simp only [Matrix.mul_assoc]
    _ = ((diagWeightMatrix h n)⁻¹ * diagWeightMatrix h n) *
          (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hL, one_mul]
    _ = (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hH, one_mul]

/-- Matrix factorization relating $z H_n^{-1} L_n - U_n$ to $H_n^{-1} L_n (z I_n - A_n^h)$ over
any commutative $\mathbb{R}$-algebra $A$. -/
theorem inv_diagWeightMatrix_mul_lowerDivisorMatrix_sub {A : Type*} [CommRing A] [Algebra ℝ A]
    {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n : ℕ) (z : A) :
    ((diagWeightMatrix h n)⁻¹ * lowerDivisorMatrix n).map (algebraMap ℝ A) *
        (Matrix.scalar (Fin n) z - (eigenMatrixA h n).map (algebraMap ℝ A)) =
      z • (((diagWeightMatrix h n)⁻¹ * lowerDivisorMatrix n).map (algebraMap ℝ A)) -
        (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) A) := by
  have hmul :
      ((diagWeightMatrix h n)⁻¹ * lowerDivisorMatrix n).map (algebraMap ℝ A) *
          (eigenMatrixA h n).map (algebraMap ℝ A) =
        (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) A) := by
    rw [← Matrix.map_mul, inv_diagWeightMatrix_mul_lowerDivisorMatrix_mul_eigenMatrixA hh n]
    ext i j
    simp [TauCeti.superdiagonalShift_apply]
  rw [Matrix.mul_sub, hmul]
  congr 1
  ext i j
  simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]

/-- Polynomial-matrix form of `inv_diagWeightMatrix_mul_lowerDivisorMatrix_sub` using
`Matrix.charmatrix`. -/
theorem inv_diagWeightMatrix_mul_lowerDivisorMatrix_mul_charmatrix {h : ℕ → ℝ}
    (hh : IsNormalizedPosSeq h) (n : ℕ) :
    ((diagWeightMatrix h n)⁻¹ * lowerDivisorMatrix n).map (Polynomial.C : ℝ →+* ℝ[X]) *
        (eigenMatrixA h n).charmatrix =
      (Polynomial.X : ℝ[X]) •
          (((diagWeightMatrix h n)⁻¹ * lowerDivisorMatrix n).map (Polynomial.C : ℝ →+* ℝ[X])) -
        (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ[X]) := by
  simpa [Matrix.charmatrix, Polynomial.algebraMap_eq] using
    inv_diagWeightMatrix_mul_lowerDivisorMatrix_sub (A := ℝ[X]) hh n Polynomial.X

/-- **Eq. (4.1)**: $\mathrm{P}_n^h(X) = \det(H_n)^{-1} \chi_{A_n^h}(X)$ in $\mathbb{R}[X]$. -/
theorem genDArcaisPoly_eq_inv_det_mul_charpoly_eigenMatrixA {h : ℕ → ℝ}
    (hh : IsNormalizedPosSeq h) (n : ℕ) :
    genDArcaisPoly h n =
      Polynomial.C ((diagWeightMatrix h n).det)⁻¹ * (eigenMatrixA h n).charpoly := by
  have hdet := congrArg Matrix.det
    (inv_diagWeightMatrix_mul_lowerDivisorMatrix_mul_charmatrix hh n)
  rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, det_lowerDivisorMatrix, mul_one,
    ← Matrix.charpoly, RingHom.mapMatrix_apply,
    det_X_smul_inv_diagWeightMatrix_mul_lowerDivisorMatrix_sub_eq hh n] at hdet
  exact hdet.symm

/-- **Eq. (4.1)** evaluated over any commutative $\mathbb{R}$-algebra $A$:
$\mathrm{P}_n^h(z) = \left(\prod_{k=1}^n h(k)\right)^{-1} \det(z I_n - A_n^h)$. -/
theorem aeval_genDArcaisPoly_eq_inv_det_mul_det_eigenMatrixA {A : Type*} [CommRing A] [Algebra ℝ A]
    {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n : ℕ) (z : A) :
    Polynomial.aeval z (genDArcaisPoly h n) =
      algebraMap ℝ A (∏ k ∈ Finset.Icc 1 n, h k)⁻¹ *
        (Matrix.scalar (Fin n) z - (eigenMatrixA h n).map (algebraMap ℝ A)).det := by
  rw [genDArcaisPoly_eq_inv_det_mul_charpoly_eigenMatrixA hh n, det_diagWeightMatrix, map_mul,
    Polynomial.aeval_C, Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map,
    Matrix.eval_charpoly]

/-- **Eq. (4.1)** evaluated at a real parameter $z \in \mathbb{R}$. -/
theorem eval_genDArcaisPoly_eq_inv_det_mul_det_eigenMatrixA {h : ℕ → ℝ}
    (hh : IsNormalizedPosSeq h) (n : ℕ) (z : ℝ) :
    (genDArcaisPoly h n).eval z =
      (∏ k ∈ Finset.Icc 1 n, h k)⁻¹ *
        (Matrix.scalar (Fin n) z - eigenMatrixA h n).det := by
  simpa [Polynomial.aeval_def] using
    aeval_genDArcaisPoly_eq_inv_det_mul_det_eigenMatrixA (A := ℝ) hh n z

/-- **Eq. (4.1)** evaluated at a complex parameter $z \in \mathbb{C}$. -/
theorem aeval_complex_genDArcaisPoly_eq_inv_det_mul_det_eigenMatrixA {h : ℕ → ℝ}
    (hh : IsNormalizedPosSeq h) (n : ℕ) (z : ℂ) :
    Polynomial.aeval z (genDArcaisPoly h n) =
      (((∏ k ∈ Finset.Icc 1 n, h k)⁻¹ : ℝ) : ℂ) *
        (Matrix.scalar (Fin n) z - (eigenMatrixA h n).map Complex.ofRealHom).det := by
  convert aeval_genDArcaisPoly_eq_inv_det_mul_det_eigenMatrixA (A := ℂ) hh n z using 2

/-! ### Section 4.3 and Theorem 2.3: $B_n^h$, $M_n^h$, and determinant representation -/

/-- Sign conjugation $B_n^h = -D_n A_n^h D_n$ preserves the characteristic polynomial up to
negation: $\chi_{-B_n^h}(X) = \chi_{A_n^h}(X)$. -/
theorem charpoly_neg_conjugatedMatrixB (h : ℕ → ℝ) (n : ℕ) :
    (-conjugatedMatrixB h n).charpoly = (eigenMatrixA h n).charpoly := by
  rw [conjugatedMatrixB_def, neg_neg, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    signDiagMatrix_mul_self, Matrix.one_mul]

/-- Characteristic polynomial relation between $B_n^h$ and $A_n^h$:
$\chi_{B_n^h}(X) = (-1)^n \chi_{A_n^h}(-X)$. -/
theorem charpoly_conjugatedMatrixB_eq_mul_comp_neg (h : ℕ → ℝ) (n : ℕ) :
    (conjugatedMatrixB h n).charpoly =
      (-1 : ℝ[X]) ^ n * (eigenMatrixA h n).charpoly.comp (-Polynomial.X) := by
  have hneg := Matrix.charpoly_neg (-conjugatedMatrixB h n)
  rw [neg_neg, Fintype.card_fin, charpoly_neg_conjugatedMatrixB] at hneg
  exact hneg

/-- Column-$0$ Laplace expansion of $\chi_{B_{d+1}^h}(X)$ yields $X \chi_{M_{d+1}^h}(X)$. -/
theorem charpoly_conjugatedMatrixB_succ (h : ℕ → ℝ) (d : ℕ) :
    (conjugatedMatrixB h (d + 1)).charpoly =
      Polynomial.X * (hessenbergM h (d + 1)).charpoly := by
  rw [Matrix.charpoly, Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · have h00 : (conjugatedMatrixB h (d + 1)).charmatrix 0 0 = Polynomial.X := by
      simp [Matrix.charmatrix_apply_eq]
    have hsub :
        (conjugatedMatrixB h (d + 1)).charmatrix.submatrix (Fin.succAbove 0) Fin.succ =
          (hessenbergM h (d + 1)).charmatrix := by
      ext i j
      rw [Matrix.submatrix_apply, Fin.succAbove_zero]
      by_cases hij : i = j
      · subst hij
        simp [Matrix.charmatrix_apply_eq]
      · have hij_succ : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
        simp [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.charmatrix_apply_ne _ _ _ hij_succ]
    rw [Fin.val_zero, pow_zero, one_mul, h00, hsub]
    rfl
  · intro i _ hi
    have hi_ne : i ≠ 0 := hi
    simp [Matrix.charmatrix_apply_ne _ _ _ hi_ne]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

/-- For $n \ge 1$, $\chi_{A_n^h}(-X) = (-1)^n X \chi_{M_n^h}(X)$. -/
theorem charpoly_eigenMatrixA_comp_neg {h : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (eigenMatrixA h n).charpoly.comp (-Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ n) * Polynomial.X * (hessenbergM h n).charpoly := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hB := charpoly_conjugatedMatrixB_eq_mul_comp_neg h (d + 1)
  rw [charpoly_conjugatedMatrixB_succ] at hB
  have hsq : (-1 : ℝ[X]) ^ (d + 1) * (-1 : ℝ[X]) ^ (d + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hcomp :
      (eigenMatrixA h (d + 1)).charpoly.comp (-Polynomial.X) =
        (-1 : ℝ[X]) ^ (d + 1) * (Polynomial.X * (hessenbergM h (d + 1)).charpoly) := by
    calc
      (eigenMatrixA h (d + 1)).charpoly.comp (-Polynomial.X) =
          ((-1 : ℝ[X]) ^ (d + 1) * (-1 : ℝ[X]) ^ (d + 1)) *
            (eigenMatrixA h (d + 1)).charpoly.comp (-Polynomial.X) := by rw [hsq, one_mul]
      _ = (-1 : ℝ[X]) ^ (d + 1) *
            ((-1 : ℝ[X]) ^ (d + 1) *
              (eigenMatrixA h (d + 1)).charpoly.comp (-Polynomial.X)) := by ring
      _ = (-1 : ℝ[X]) ^ (d + 1) * (Polynomial.X * (hessenbergM h (d + 1)).charpoly) := by
        rw [← hB]
  rw [hcomp]
  have hC : Polynomial.C ((-1 : ℝ) ^ (d + 1)) = (-1 : ℝ[X]) ^ (d + 1) := by simp
  rw [hC, mul_assoc]

/-- **Theorem 2.3 (determinant identity)** in $\mathbb{R}[X]$: for $n \ge 1$ (in particular
$n \ge 2$),
$$\mathrm{P}_n^h(-X) = \frac{(-1)^n}{\prod_{k=1}^n h(k)} X \chi_{M_n^h}(X).$$ -/
theorem genDArcaisPoly_comp_neg_X_eq_charpoly_hessenbergM {h : ℕ → ℝ}
    (hh : IsNormalizedPosSeq h) {n : ℕ} (hn : 1 ≤ n) :
    (genDArcaisPoly h n).comp (-Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ n / ∏ k ∈ Finset.Icc 1 n, h k) *
        Polynomial.X * (hessenbergM h n).charpoly := by
  rw [genDArcaisPoly_eq_inv_det_mul_charpoly_eigenMatrixA hh n, det_diagWeightMatrix,
    Polynomial.mul_comp, Polynomial.C_comp, charpoly_eigenMatrixA_comp_neg hn]
  rw [← mul_assoc, ← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm ((-1 : ℝ) ^ n)]

/-- **Theorem 2.3 (determinant identity)** evaluated over any commutative $\mathbb{R}$-algebra
$A$:
$\mathrm{P}_n^h(-z) = \frac{(-1)^n z}{\prod_{k=1}^n h(k)} \det(z I_{n-1} - M_n^h)$. -/
theorem aeval_neg_genDArcaisPoly_eq_det_hessenbergM {A : Type*} [CommRing A] [Algebra ℝ A]
    {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ} (hn : 1 ≤ n) (z : A) :
    Polynomial.aeval (-z) (genDArcaisPoly h n) =
      algebraMap ℝ A ((-1 : ℝ) ^ n / ∏ k ∈ Finset.Icc 1 n, h k) * z *
        (Matrix.scalar (Fin (n - 1)) z - (hessenbergM h n).map (algebraMap ℝ A)).det := by
  have hcomp := congrArg (Polynomial.aeval z)
    (genDArcaisPoly_comp_neg_X_eq_charpoly_hessenbergM hh hn)
  rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X] at hcomp
  rw [hcomp, map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]

/-- **Theorem 2.3 (determinant identity)** evaluated at a real parameter $z \in \mathbb{R}$. -/
theorem eval_neg_genDArcaisPoly_eq_det_hessenbergM {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h)
    {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    (genDArcaisPoly h n).eval (-z) =
      ((-1 : ℝ) ^ n / ∏ k ∈ Finset.Icc 1 n, h k) * z *
        (Matrix.scalar (Fin (n - 1)) z - hessenbergM h n).det := by
  simpa [Polynomial.aeval_def] using
    aeval_neg_genDArcaisPoly_eq_det_hessenbergM (A := ℝ) hh hn z

/-- **Theorem 2.3 (determinant identity)** evaluated at a complex parameter $z \in \mathbb{C}$. -/
theorem aeval_complex_neg_genDArcaisPoly_eq_det_hessenbergM {h : ℕ → ℝ}
    (hh : IsNormalizedPosSeq h) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    Polynomial.aeval (-z) (genDArcaisPoly h n) =
      (((-1 : ℝ) ^ n / ∏ k ∈ Finset.Icc 1 n, h k : ℝ) : ℂ) * z *
        (Matrix.scalar (Fin (n - 1)) z - (hessenbergM h n).map Complex.ofRealHom).det := by
  convert aeval_neg_genDArcaisPoly_eq_det_hessenbergM (A := ℂ) hh hn z using 2

/-! ### Conditional entry nonnegativity and sign pattern of $M_n^h$ -/

/-- Entries of $M_n^h$ strictly above the first superdiagonal vanish unconditionally. -/
theorem hessenbergM_entry_eq_zero_of_gt (h : ℕ → ℝ) {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 < j.1) : hessenbergM h n i j = 0 := by
  rw [hessenbergM_apply]
  simp [hij.not_ge]

/-- Entries of $M_n^h$ on the first superdiagonal equal $h(j + 1)$. -/
theorem hessenbergM_entry_superdiag (h : ℕ → ℝ) {n : ℕ} {i j : Fin (n - 1)}
    (hij : j.1 = i.1 + 1) : hessenbergM h n i j = h (j.1 + 1) := by
  rw [hessenbergM_apply]
  simp [hij]

/-- If $c_m \ge 0$ for all $m \ge 0$ and $h$ is normalized positive, then every entry of $M_n^h$
is nonnegative. -/
theorem hessenbergM_nonneg_of_coeffC_nonneg {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h)
    (hc : ∀ m, 0 ≤ coeffC m) (n : ℕ) (i j : Fin (n - 1)) :
    0 ≤ hessenbergM h n i j := by
  rw [hessenbergM_apply]
  split_ifs with hij
  · exact mul_nonneg (Int.cast_nonneg_iff.mpr (hc _)) (hh.nonneg (Nat.le_add_left 1 j.1))
  · exact le_rfl

/-- If $c_m > 0$ for all $m \ge 0$ and $h$ is normalized positive, then $(M_n^h)_{ij} > 0$
precisely when $j \le i + 1$ (on and below the first superdiagonal). -/
theorem hessenbergM_entry_pos_iff_of_coeffC_pos {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h)
    (hc : ∀ m, 0 < coeffC m) (n : ℕ) (i j : Fin (n - 1)) :
    0 < hessenbergM h n i j ↔ j.1 ≤ i.1 + 1 := by
  rw [hessenbergM_apply]
  split_ifs with hij
  · exact iff_of_true
      (mul_pos (Int.cast_pos.mpr (hc _)) (hh.pos (Nat.le_add_left 1 j.1))) hij
  · exact iff_of_false (lt_irrefl 0) hij

end Papers.arxiv_2606_15394

end
