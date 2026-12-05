module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Mona Gatzweiler, Álvaro Gutiérrez, Christian Krattenthaler, Nishu
   Kumari, Markus Reibnegger, Marcus Schönfelder, Atsuro Yoshida, "More minor summation
   formulae", arXiv:2603.21021, https://arxiv.org/abs/2603.21021. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21021.Basic

import Papers.arxiv_2603_21021.MainFactorization
import Papers.arxiv_2603_21021.PfaffianExpansion
import Papers.arxiv_2603_21021.UpperTriangularMinors

/-!
# Asymmetric Extensions of the Minor Summation Formulae of Byun and Okada

Formalization of Subsection `\label{sec:AB}` (`\label{thm:AB}`, `\label{eq:AB}`,
`\label{thm:AB2}`, `\label{eq:AB22}`, `\label{eq:AB23}`) and Byun's minor summation formula
(`\label{thm:Byun}`, `\label{eq:MS2}`) of Chern et al., *More minor summation formulae*
(`minorsum.tex`, lines 181--193 and 1224--1321):

1. **Asymmetric Byun minor summation (`det_mul_strictUpperOnes_add_transpose_add_mul_transpose`)**:
   for all `m, n : ℕ` and `m × n` matrices `A, B` over a commutative ring `R`,
   `det (A * U_n * Bᵀ + B * U_n * Aᵀ + A * Bᵀ)` equals the product of the alternating-column
   determinant sum over weak-strict chains `i_0 ≤ j_0 < i_1 ≤ j_1 < ⋯` and the
   alternating-column determinant sum over strict-weak chains `i_0 < j_0 ≤ i_1 < j_1 ≤ ⋯`.
   Proved in both parities by specializing `\label{thm:main1}` at `X = U_n + 1`, applying
   `\label{lem:X1}` / `\label{lem:X2}` specializations (`det_submatrix_strictUpperOnes*`,
   `det_prependOnesCol_submatrix_strictUpperOnes*`), reindexing along `weakStrictChainEquiv` and
   `strictWeakChainEquiv`, and cancelling the column-shuffle signs `(-1)^C(p, 2)` and `(-1)^l`.
2. **Byun's minor summation formula (`sum_det_subCols_sq`)**:
   setting `A = B` collapses both weak-strict and strict-weak chains to strictly increasing
   `m`-tuples (adjacent equal columns yield zero determinant), proving
   `(∑_{|I| = m} det A^I)^2 = det (A * ((2 : R) • U_n + 1) * Aᵀ)` for all `m, n : ℕ`.
3. **Asymmetric Okada Pfaffian minor summations
   (`sum_isStrictWeakChain_det_altCols_eq_evenPfaffian`,
   `sum_isWeakStrictChain_det_altCols_eq_evenPfaffian`)**:
   for even `m`, specializing `\label{thm:main2}` at `X = U_n` and `X = U_n + 1` yields
   Pfaffian evaluations of the strict-weak and weak-strict alternating-column determinant sums.
4. **Non-vacuity checks**:
   concrete `[Nontrivial R]` evaluations for even and odd `m` with nonzero outputs.

## Main declarations

* `det_mul_strictUpperOnes_add_transpose_add_mul_transpose` (`\label{thm:AB}`, `\label{eq:AB}`)
* `sum_det_subCols_sq` (`\label{thm:Byun}`, `\label{eq:MS2}`)
* `sum_isStrictWeakChain_det_altCols_eq_evenPfaffian` (`\label{thm:AB2}`, `\label{eq:AB22}`)
* `sum_isWeakStrictChain_det_altCols_eq_evenPfaffian` (`\label{thm:AB2}`, `\label{eq:AB23}`)
* `asymmetric_minor_summation_nontrivial_fin_two`,
  `asymmetric_minor_summation_odd_nontrivial_fin_three_two`,
  `sum_det_subCols_sq_nontrivial_fin_two_three`

## Source correspondence

* `minorsum.tex`:
  - Section 1 (`\label{thm:Byun}`, `\label{eq:MS2}`, lines 181--193) and Section 5.3, Remark 18
    (lines 1246--1251): `sum_det_subCols_sq`.
  - Section 5.3 (`\label{thm:AB}`, `\label{eq:AB}`, lines 1227--1299):
    `det_mul_strictUpperOnes_add_transpose_add_mul_transpose`.
  - Section 5.3 (`\label{thm:AB2}`, `\label{eq:AB22}`, `\label{eq:AB23}`, lines 1305--1321):
    `sum_isStrictWeakChain_det_altCols_eq_evenPfaffian`,
    `sum_isWeakStrictChain_det_altCols_eq_evenPfaffian`.

-/

@[expose] public section

namespace Papers.arxiv_2603_21021

open Matrix

section MinorSumEvaluations

private lemma neg_one_pow_choose_two_sq {R : Type*} [Ring R] (p : ℕ) :
    (-1 : R) ^ p.choose 2 * (-1 : R) ^ p.choose 2 = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma sum_subtype_pred {α R : Type*} [Fintype α] [AddCommMonoid R]
    (P : α → Prop) [DecidablePred P] (f : α → R) :
    (∑ x : {x : α // P x}, f x.1) = ∑ x : α, if P x then f x else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun x _ ↦ x.1)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma minorSumF_strictUpperOnes_add_one {m n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin m) (Fin n) R) (hm : Even m) :
    minorSumF A B (strictUpperOnes n R + 1) hm =
      (-1 : R) ^ (m / 2).choose 2 *
        ∑ idx : {idx : Fin m → Fin n // IsWeakStrictChain idx}, (altCols A B idx.1).det := by
  have hk : m / 2 + m / 2 = m := by obtain ⟨t, rfl⟩ := hm; omega
  rw [minorSumF_def, ← Fintype.sum_prod_type']
  have hterm :
      (∑ p : Set.powersetCard (Fin n) (m / 2) × Set.powersetCard (Fin n) (m / 2),
        ((strictUpperOnes n R + 1).submatrix
          (p.1.val.orderEmbOfFin p.1.prop) (p.2.val.orderEmbOfFin p.2.prop)).det *
          (colConcat A B p.1 p.2 hk).det) =
      ∑ p : {pIJ : Set.powersetCard (Fin n) (m / 2) × Set.powersetCard (Fin n) (m / 2) //
          IsWeakStrictPair pIJ.1 pIJ.2},
        (-1 : R) ^ (m / 2).choose 2 *
          (altCols A B (interleavePair hk (le_refl _) (by omega) p.1.1 p.1.2)).det := by
    rw [sum_subtype_pred (fun p : Set.powersetCard (Fin n) (m / 2) ×
        Set.powersetCard (Fin n) (m / 2) ↦ IsWeakStrictPair p.1 p.2)
      (fun p ↦ (-1 : R) ^ (m / 2).choose 2 *
        (altCols A B (interleavePair hk (le_refl _) (by omega) p.1 p.2)).det)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [det_submatrix_strictUpperOnes_add_one]
    split_ifs with hws
    · rw [one_mul, det_colConcat_eq_neg_one_pow_det_altCols hk (le_refl _) (by omega)]
    · rw [zero_mul]
  rw [hterm, ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (weakStrictChainEquiv hk (le_refl _) (by omega)).symm
    (fun idx : {idx : Fin m → Fin n // IsWeakStrictChain idx} ↦ (altCols A B idx.1).det)

private lemma minorSumF_strictUpperOnes {m n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin m) (Fin n) R) (hm : Even m) :
    minorSumF A B (strictUpperOnes n R) hm =
      (-1 : R) ^ (m / 2).choose 2 *
        ∑ idx : {idx : Fin m → Fin n // IsStrictWeakChain idx}, (altCols A B idx.1).det := by
  have hk : m / 2 + m / 2 = m := by obtain ⟨t, rfl⟩ := hm; omega
  rw [minorSumF_def, ← Fintype.sum_prod_type']
  have hterm :
      (∑ p : Set.powersetCard (Fin n) (m / 2) × Set.powersetCard (Fin n) (m / 2),
        ((strictUpperOnes n R).submatrix
          (p.1.val.orderEmbOfFin p.1.prop) (p.2.val.orderEmbOfFin p.2.prop)).det *
          (colConcat A B p.1 p.2 hk).det) =
      ∑ p : {pIJ : Set.powersetCard (Fin n) (m / 2) × Set.powersetCard (Fin n) (m / 2) //
          IsStrictWeakPair pIJ.1 pIJ.2},
        (-1 : R) ^ (m / 2).choose 2 *
          (altCols A B (interleavePair hk (le_refl _) (by omega) p.1.1 p.1.2)).det := by
    rw [sum_subtype_pred (fun p : Set.powersetCard (Fin n) (m / 2) ×
        Set.powersetCard (Fin n) (m / 2) ↦ IsStrictWeakPair p.1 p.2)
      (fun p ↦ (-1 : R) ^ (m / 2).choose 2 *
        (altCols A B (interleavePair hk (le_refl _) (by omega) p.1 p.2)).det)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [det_submatrix_strictUpperOnes]
    split_ifs with hsw
    · rw [one_mul, det_colConcat_eq_neg_one_pow_det_altCols hk (le_refl _) (by omega)]
    · rw [zero_mul]
  rw [hterm, ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (strictWeakChainEquiv hk (le_refl _) (by omega)).symm
    (fun idx : {idx : Fin m → Fin n // IsStrictWeakChain idx} ↦ (altCols A B idx.1).det)

private lemma minorSumG_strictUpperOnes_add_one {m n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin m) (Fin n) R) (hm : Odd m) :
    minorSumG A B (strictUpperOnes n R + 1) hm =
      (-1 : R) ^ ((m - 1) / 2) * (-1 : R) ^ ((m - 1) / 2 + 1).choose 2 *
        ∑ idx : {idx : Fin m → Fin n // IsWeakStrictChain idx}, (altCols A B idx.1).det := by
  have hl : ((m - 1) / 2 + 1) + (m - 1) / 2 = m := by obtain ⟨t, rfl⟩ := hm; omega
  rw [minorSumG_def, ← Fintype.sum_prod_type']
  have hterm :
      (∑ p : Set.powersetCard (Fin n) ((m - 1) / 2 + 1) ×
          Set.powersetCard (Fin n) ((m - 1) / 2),
        (prependOnesCol ((strictUpperOnes n R + 1).submatrix
          (p.1.val.orderEmbOfFin p.1.prop) (p.2.val.orderEmbOfFin p.2.prop))).det *
          (colConcat A B p.1 p.2 hl).det) =
      ∑ p : {pIJ : Set.powersetCard (Fin n) ((m - 1) / 2 + 1) ×
          Set.powersetCard (Fin n) ((m - 1) / 2) // IsWeakStrictPair pIJ.1 pIJ.2},
        (-1 : R) ^ ((m - 1) / 2) * (-1 : R) ^ ((m - 1) / 2 + 1).choose 2 *
          (altCols A B (interleavePair hl (by omega) (by omega) p.1.1 p.1.2)).det := by
    rw [sum_subtype_pred (fun p : Set.powersetCard (Fin n) ((m - 1) / 2 + 1) ×
        Set.powersetCard (Fin n) ((m - 1) / 2) ↦ IsWeakStrictPair p.1 p.2)
      (fun p ↦ (-1 : R) ^ ((m - 1) / 2) * (-1 : R) ^ ((m - 1) / 2 + 1).choose 2 *
        (altCols A B (interleavePair hl (by omega) (by omega) p.1 p.2)).det)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [det_prependOnesCol_submatrix_strictUpperOnes_add_one]
    split_ifs with hws
    · rw [det_colConcat_eq_neg_one_pow_det_altCols hl (by omega) (by omega), mul_assoc]
    · rw [zero_mul]
  rw [hterm, ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (weakStrictChainEquiv hl (by omega) (by omega)).symm
    (fun idx : {idx : Fin m → Fin n // IsWeakStrictChain idx} ↦ (altCols A B idx.1).det)

private lemma minorSumG_strictUpperOnes {m n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin m) (Fin n) R) (hm : Odd m) :
    minorSumG A B (strictUpperOnes n R) hm =
      (-1 : R) ^ ((m - 1) / 2) * (-1 : R) ^ ((m - 1) / 2 + 1).choose 2 *
        ∑ idx : {idx : Fin m → Fin n // IsStrictWeakChain idx}, (altCols A B idx.1).det := by
  have hl : ((m - 1) / 2 + 1) + (m - 1) / 2 = m := by obtain ⟨t, rfl⟩ := hm; omega
  rw [minorSumG_def, ← Fintype.sum_prod_type']
  have hterm :
      (∑ p : Set.powersetCard (Fin n) ((m - 1) / 2 + 1) ×
          Set.powersetCard (Fin n) ((m - 1) / 2),
        (prependOnesCol ((strictUpperOnes n R).submatrix
          (p.1.val.orderEmbOfFin p.1.prop) (p.2.val.orderEmbOfFin p.2.prop))).det *
          (colConcat A B p.1 p.2 hl).det) =
      ∑ p : {pIJ : Set.powersetCard (Fin n) ((m - 1) / 2 + 1) ×
          Set.powersetCard (Fin n) ((m - 1) / 2) // IsStrictWeakPair pIJ.1 pIJ.2},
        (-1 : R) ^ ((m - 1) / 2) * (-1 : R) ^ ((m - 1) / 2 + 1).choose 2 *
          (altCols A B (interleavePair hl (by omega) (by omega) p.1.1 p.1.2)).det := by
    rw [sum_subtype_pred (fun p : Set.powersetCard (Fin n) ((m - 1) / 2 + 1) ×
        Set.powersetCard (Fin n) ((m - 1) / 2) ↦ IsStrictWeakPair p.1 p.2)
      (fun p ↦ (-1 : R) ^ ((m - 1) / 2) * (-1 : R) ^ ((m - 1) / 2 + 1).choose 2 *
        (altCols A B (interleavePair hl (by omega) (by omega) p.1 p.2)).det)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [det_prependOnesCol_submatrix_strictUpperOnes]
    split_ifs with hsw
    · rw [det_colConcat_eq_neg_one_pow_det_altCols hl (by omega) (by omega), mul_assoc]
    · rw [zero_mul]
  rw [hterm, ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (strictWeakChainEquiv hl (by omega) (by omega)).symm
    (fun idx : {idx : Fin m → Fin n // IsStrictWeakChain idx} ↦ (altCols A B idx.1).det)

end MinorSumEvaluations

section MainTheorems

/-- **Asymmetric extension of Byun's minor summation formula**:
for any `m, n : ℕ` and any `m × n` matrices `A` and `B` over a commutative ring `R`,
```
det (A * U_n * Bᵀ + B * U_n * Aᵀ + A * Bᵀ) =
  (∑_{i_0 ≤ j_0 < i_1 ≤ j_1 < ⋯} det (A^{i_0} B^{j_0} A^{i_1} B^{j_1} ⋯)) *
  (∑_{i_0 < j_0 ≤ i_1 < j_1 ≤ ⋯} det (B^{i_0} A^{j_0} B^{i_1} A^{j_1} ⋯)).
``` -/
theorem det_mul_strictUpperOnes_add_transpose_add_mul_transpose
    {m n : ℕ} {R : Type*} [CommRing R] (A B : Matrix (Fin m) (Fin n) R) :
    (A * strictUpperOnes n R * Bᵀ + B * strictUpperOnes n R * Aᵀ + A * Bᵀ).det =
      (∑ idx : {idx : Fin m → Fin n // IsWeakStrictChain idx}, (altCols A B idx.1).det) *
        (∑ idx : {idx : Fin m → Fin n // IsStrictWeakChain idx}, (altCols B A idx.1).det) := by
  have hlhs :
      A * strictUpperOnes n R * Bᵀ + B * strictUpperOnes n R * Aᵀ + A * Bᵀ =
        A * (strictUpperOnes n R + 1) * Bᵀ +
          B * (allOnesMatrix n n R - (strictUpperOnes n R + 1)ᵀ) * Aᵀ := by
    rw [allOnesMatrix_sub_strictUpperOnes_add_one_transpose, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one]
    abel
  rw [hlhs]
  rcases Nat.even_or_odd m with hm | hm
  · rw [det_add_allOnes_sub_transpose_of_even hm A B (strictUpperOnes n R + 1),
      allOnesMatrix_sub_strictUpperOnes_add_one_transpose, minorSumF_strictUpperOnes_add_one,
      minorSumF_strictUpperOnes]
    set S₁ := ∑ idx : {idx : Fin m → Fin n // IsWeakStrictChain idx}, (altCols A B idx.1).det
    set S₂ := ∑ idx : {idx : Fin m → Fin n // IsStrictWeakChain idx}, (altCols B A idx.1).det
    calc
      ((-1 : R) ^ (m / 2).choose 2 * S₁) * ((-1 : R) ^ (m / 2).choose 2 * S₂)
        = ((-1 : R) ^ (m / 2).choose 2 * (-1 : R) ^ (m / 2).choose 2) * (S₁ * S₂) := by ring
      _ = S₁ * S₂ := by rw [neg_one_pow_choose_two_sq, one_mul]
  · rw [det_add_allOnes_sub_transpose_of_odd hm A B (strictUpperOnes n R + 1),
      allOnesMatrix_sub_strictUpperOnes_add_one_transpose, minorSumG_strictUpperOnes_add_one,
      minorSumG_strictUpperOnes]
    set S₁ := ∑ idx : {idx : Fin m → Fin n // IsWeakStrictChain idx}, (altCols A B idx.1).det
    set S₂ := ∑ idx : {idx : Fin m → Fin n // IsStrictWeakChain idx}, (altCols B A idx.1).det
    set l := (m - 1) / 2
    calc
      ((-1 : R) ^ l * (-1 : R) ^ (l + 1).choose 2 * S₁) *
          ((-1 : R) ^ l * (-1 : R) ^ (l + 1).choose 2 * S₂)
        = (((-1 : R) ^ l * (-1 : R) ^ l) *
            ((-1 : R) ^ (l + 1).choose 2 * (-1 : R) ^ (l + 1).choose 2)) * (S₁ * S₂) := by ring
      _ = S₁ * S₂ := by
          rw [neg_one_pow_choose_two_sq, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
            one_mul, one_mul]

private lemma altCols_self_eq_submatrix {m n : ℕ} {R : Type*}
    (A : Matrix (Fin m) (Fin n) R) (idx : Fin m → Fin n) :
    altCols A A idx = A.submatrix id idx := by
  ext r c; simp [altCols_apply]

private lemma det_altCols_self_eq_zero_of_weak_not_strict {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) {idx : Fin m → Fin n}
    (hweak : ∀ (c : Fin m) (hc : c.1 + 1 < m), idx c ≤ idx ⟨c.1 + 1, hc⟩)
    (hnot : ¬ StrictMono idx) :
    (altCols A A idx).det = 0 := by
  have hex : ∃ (c : Fin m) (hc : c.1 + 1 < m), idx c = idx ⟨c.1 + 1, hc⟩ := by
    by_contra hne
    push Not at hne
    apply hnot
    intro a b hab
    have hrec : ∀ (d : ℕ) (a : Fin m) (hd : a.1 + d + 1 < m), idx a < idx ⟨a.1 + d + 1, hd⟩ := by
      intro d; induction d with
      | zero =>
        intro a hd
        exact lt_of_le_of_ne (hweak a hd) (hne a hd)
      | succ d ih =>
        intro a hd
        have hd' : a.1 + d + 1 < m := by omega
        have hstep := lt_of_le_of_ne (hweak ⟨a.1 + d + 1, hd'⟩ hd) (hne ⟨a.1 + d + 1, hd'⟩ hd)
        exact lt_trans (ih a hd') (by simpa [Nat.add_assoc] using hstep)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (hab : a.1 < b.1)
    have hb : a.1 + d + 1 < m := by rw [← hd]; exact b.isLt
    rw [show b = ⟨a.1 + d + 1, hb⟩ from Fin.ext (by omega)]
    exact hrec d a hb
  obtain ⟨c, hc, heq⟩ := hex
  let c' : Fin m := ⟨c.1 + 1, hc⟩
  have hne : c ≠ c' := fun h ↦ by have := congrArg Fin.val h; dsimp [c'] at this; omega
  rw [altCols_self_eq_submatrix]
  exact Matrix.det_zero_of_column_eq hne fun r ↦ by simp [c', heq]

private lemma sum_weakStrictChain_det_altCols_self {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) :
    (∑ idx : {idx : Fin m → Fin n // IsWeakStrictChain idx}, (altCols A A idx.1).det) =
      ∑ I : Set.powersetCard (Fin n) m, (subCols A I).det := by
  have hfilt :
      (∑ idx : {idx : Fin m → Fin n // IsWeakStrictChain idx}, (altCols A A idx.1).det) =
      ∑ idx : {idx : Fin m → Fin n // StrictMono idx}, (altCols A A idx.1).det := by
    rw [sum_subtype_pred IsWeakStrictChain (fun idx ↦ (altCols A A idx).det),
      sum_subtype_pred StrictMono (fun idx ↦ (altCols A A idx).det),
      ← Finset.sum_filter, ← Finset.sum_filter]
    refine (Finset.sum_subset (fun idx hidx ↦ ?_) (fun idx hidx hnot ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isWeakStrictChain_iff] at hidx ⊢
      intro c hc; split_ifs
      · exact (hidx (by simp [Fin.lt_def])).le
      · exact hidx (by simp [Fin.lt_def])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isWeakStrictChain_iff] at hidx hnot
      refine det_altCols_self_eq_zero_of_weak_not_strict A (fun c hc ↦ ?_) hnot
      have h1 := hidx c hc; split_ifs at h1
      · exact h1
      · exact h1.le
  rw [hfilt]
  let e : {idx : Fin m → Fin n // StrictMono idx} ≃ Set.powersetCard (Fin n) m :=
    { toFun := fun idx ↦ Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono idx.1 idx.2)
      invFun := fun I ↦ ⟨I.val.orderEmbOfFin I.prop, (I.val.orderEmbOfFin I.prop).strictMono⟩
      left_inv := fun idx ↦ Subtype.ext <| funext fun r ↦ by
        simp [← Set.powersetCard.ofFinEmbEquiv_symm_apply]
      right_inv := fun I ↦ Set.powersetCard.ofFinEmbEquiv.symm.injective <| by
        ext r; simp [Set.powersetCard.ofFinEmbEquiv_symm_apply] }
  refine Equiv.sum_comp e.symm (fun idx ↦ (altCols A A idx.1).det) |>.symm.trans ?_
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  dsimp [e]
  rw [altCols_self_eq_submatrix]
  rfl

private lemma sum_strictWeakChain_det_altCols_self {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) :
    (∑ idx : {idx : Fin m → Fin n // IsStrictWeakChain idx}, (altCols A A idx.1).det) =
      ∑ I : Set.powersetCard (Fin n) m, (subCols A I).det := by
  have hfilt :
      (∑ idx : {idx : Fin m → Fin n // IsStrictWeakChain idx}, (altCols A A idx.1).det) =
      ∑ idx : {idx : Fin m → Fin n // StrictMono idx}, (altCols A A idx.1).det := by
    rw [sum_subtype_pred IsStrictWeakChain (fun idx ↦ (altCols A A idx).det),
      sum_subtype_pred StrictMono (fun idx ↦ (altCols A A idx).det),
      ← Finset.sum_filter, ← Finset.sum_filter]
    refine (Finset.sum_subset (fun idx hidx ↦ ?_) (fun idx hidx hnot ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isStrictWeakChain_iff] at hidx ⊢
      intro c hc; split_ifs
      · exact hidx (by simp [Fin.lt_def])
      · exact (hidx (by simp [Fin.lt_def])).le
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isStrictWeakChain_iff] at hidx hnot
      refine det_altCols_self_eq_zero_of_weak_not_strict A (fun c hc ↦ ?_) hnot
      have h1 := hidx c hc; split_ifs at h1
      · exact h1.le
      · exact h1
  rw [hfilt]
  let e : {idx : Fin m → Fin n // StrictMono idx} ≃ Set.powersetCard (Fin n) m :=
    { toFun := fun idx ↦ Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono idx.1 idx.2)
      invFun := fun I ↦ ⟨I.val.orderEmbOfFin I.prop, (I.val.orderEmbOfFin I.prop).strictMono⟩
      left_inv := fun idx ↦ Subtype.ext <| funext fun r ↦ by
        simp [← Set.powersetCard.ofFinEmbEquiv_symm_apply]
      right_inv := fun I ↦ Set.powersetCard.ofFinEmbEquiv.symm.injective <| by
        ext r; simp [Set.powersetCard.ofFinEmbEquiv_symm_apply] }
  refine Equiv.sum_comp e.symm (fun idx ↦ (altCols A A idx.1).det) |>.symm.trans ?_
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  dsimp [e]
  rw [altCols_self_eq_submatrix]
  rfl

/-- **Byun's minor summation formula**:
for any `m, n : ℕ` and any `m × n` matrix `A` over a commutative ring `R`,
`(∑_{|I| = m} det A^I)^2 = det (A * ((2 : R) • U_n + 1) * Aᵀ)`. -/
theorem sum_det_subCols_sq {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) :
    (∑ I : Set.powersetCard (Fin n) m, (subCols A I).det) ^ 2 =
      (A * ((2 : R) • strictUpperOnes n R + 1) * Aᵀ).det := by
  have h1 := det_mul_strictUpperOnes_add_transpose_add_mul_transpose A A
  rw [sum_weakStrictChain_det_altCols_self, sum_strictWeakChain_det_altCols_self, ← sq] at h1
  rw [← h1]
  congr 1
  rw [two_smul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_one]

/-- **First asymmetric extension of Okada's minor summation formula**:
for any even `m : ℕ` and `m × n` matrices `A` and `B` over a commutative ring `R`,
`∑_{i_0 < j_0 ≤ i_1 < j_1 ≤ ⋯} det (A^{i_0} B^{j_0} ⋯) = Pf(A * U_n * Bᵀ - B * U_nᵀ * Aᵀ)`. -/
theorem sum_isStrictWeakChain_det_altCols_eq_evenPfaffian {m n : ℕ} {R : Type*} [CommRing R]
    (hm : Even m) (A B : Matrix (Fin m) (Fin n) R) :
    (∑ idx : {idx : Fin m → Fin n // IsStrictWeakChain idx}, (altCols A B idx.1).det) =
      evenPfaffian hm (A * strictUpperOnes n R * Bᵀ - B * (strictUpperOnes n R)ᵀ * Aᵀ) := by
  rw [evenPfaffian_mul_sub_mul_transpose, minorSumF_strictUpperOnes, ← mul_assoc,
    neg_one_pow_choose_two_sq, one_mul]

/-- **Second asymmetric extension of Okada's minor summation formula**:
for any even `m : ℕ` and `m × n` matrices `A` and `B` over a commutative ring `R`,
`∑_{i_0 ≤ j_0 < i_1 ≤ j_1 ≤ ⋯} det (A^{i_0} B^{j_0} ⋯) =`
`Pf(A * (U_n + 1) * Bᵀ - B * (U_nᵀ + 1) * Aᵀ)`. -/
theorem sum_isWeakStrictChain_det_altCols_eq_evenPfaffian {m n : ℕ} {R : Type*} [CommRing R]
    (hm : Even m) (A B : Matrix (Fin m) (Fin n) R) :
    (∑ idx : {idx : Fin m → Fin n // IsWeakStrictChain idx}, (altCols A B idx.1).det) =
      evenPfaffian hm
        (A * (strictUpperOnes n R + 1) * Bᵀ - B * ((strictUpperOnes n R)ᵀ + 1) * Aᵀ) := by
  have htr : (strictUpperOnes n R + 1)ᵀ = (strictUpperOnes n R)ᵀ + 1 := by
    rw [transpose_add, transpose_one]
  rw [← htr, evenPfaffian_mul_sub_mul_transpose, minorSumF_strictUpperOnes_add_one, ← mul_assoc,
    neg_one_pow_choose_two_sq, one_mul]

end MainTheorems

section ConcreteChecks

/-- Concrete `[Nontrivial]` non-vacuity check for the asymmetric Byun and Okada minor summation
identities in even dimension `m = 2, n = 2` (`det = -1 ≠ 0` and `evenPfaffian = ±1 ≠ 0`). -/
theorem asymmetric_minor_summation_nontrivial_fin_two {R : Type*} [CommRing R] [Nontrivial R] :
    let A : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 0 else 1
    let B : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    (A * strictUpperOnes 2 R * Bᵀ + B * strictUpperOnes 2 R * Aᵀ + A * Bᵀ).det = -1 ∧
      (∑ idx : {idx : Fin 2 → Fin 2 // IsWeakStrictChain idx}, (altCols A B idx.1).det) = -1 ∧
      (∑ idx : {idx : Fin 2 → Fin 2 // IsStrictWeakChain idx}, (altCols B A idx.1).det) = 1 ∧
      evenPfaffian (even_two_mul 1)
        (A * (strictUpperOnes 2 R + 1) * Bᵀ - B * ((strictUpperOnes 2 R)ᵀ + 1) * Aᵀ) = -1 ∧
      evenPfaffian (even_two_mul 1)
        (B * strictUpperOnes 2 R * Aᵀ - A * (strictUpperOnes 2 R)ᵀ * Bᵀ) = 1 ∧
      (A * strictUpperOnes 2 R * Bᵀ + B * strictUpperOnes 2 R * Aᵀ + A * Bᵀ).det ≠ 0 := by
  intro A B
  have hM : A * strictUpperOnes 2 R * Bᵀ + B * strictUpperOnes 2 R * Aᵀ + A * Bᵀ =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 4 else if i = 1 ∧ j = 1 then 0 else 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, B, strictUpperOnes_apply]; norm_num
  have hdet : (A * strictUpperOnes 2 R * Bᵀ + B * strictUpperOnes 2 R * Aᵀ + A * Bᵀ).det = -1 := by
    rw [hM, det_fin_two]; simp
  have hmat1 : A * (strictUpperOnes 2 R + 1) * Bᵀ - B * ((strictUpperOnes 2 R)ᵀ + 1) * Aᵀ =
      -upperOnesAlt R 2 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, B, strictUpperOnes_apply]; ring
  have hmat2 : B * strictUpperOnes 2 R * Aᵀ - A * (strictUpperOnes 2 R)ᵀ * Bᵀ =
      upperOnesAlt R 2 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, B, strictUpperOnes_apply]
  have hev1 : evenPfaffian (even_two_mul 1) (upperOnesAlt R 2) = 1 := by
    rw [evenPfaffian_eq_pfaffian, ← (isAlternating_upperOnesAlt R (2 * 1)).pfaffian_eq_pfaffian,
      pfaffian_upperOnesAlt]
  have hev2 : evenPfaffian (even_two_mul 1) (-upperOnesAlt R 2) = -1 := by
    rw [evenPfaffian_neg, hev1]; simp
  refine ⟨hdet, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_isWeakStrictChain_det_altCols_eq_evenPfaffian (m := 2) (n := 2) (even_two_mul 1) A B,
      hmat1, hev2]
  · rw [sum_isStrictWeakChain_det_altCols_eq_evenPfaffian (m := 2) (n := 2) (even_two_mul 1) B A,
      hmat2, hev1]
  · rw [hmat1, hev2]
  · rw [hmat2, hev1]
  · rw [hdet]; exact neg_ne_zero.mpr one_ne_zero

/-- Concrete `[Nontrivial]` non-vacuity check for the asymmetric Byun minor summation (`m = 3`,
`n = 2`), verifying both chain sums and the determinant equal `1 ≠ 0` with `A ≠ B`. -/
theorem asymmetric_minor_summation_odd_nontrivial_fin_three_two
    {R : Type*} [CommRing R] [Nontrivial R] :
    let A : Matrix (Fin 3) (Fin 2) R :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0
    let B : Matrix (Fin 3) (Fin 2) R :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    A ≠ B ∧
      (A * strictUpperOnes 2 R * Bᵀ + B * strictUpperOnes 2 R * Aᵀ + A * Bᵀ).det = 1 ∧
      (∑ idx : {idx : Fin 3 → Fin 2 // IsWeakStrictChain idx}, (altCols A B idx.1).det) = 1 ∧
      (∑ idx : {idx : Fin 3 → Fin 2 // IsStrictWeakChain idx}, (altCols B A idx.1).det) = 1 ∧
      (A * strictUpperOnes 2 R * Bᵀ + B * strictUpperOnes 2 R * Aᵀ + A * Bᵀ).det ≠ 0 := by
  intro A B
  have hAB : A ≠ B := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [A, B] at h00
  have hM : A * strictUpperOnes 2 R * Bᵀ + B * strictUpperOnes 2 R * Aᵀ + A * Bᵀ =
      Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, B, strictUpperOnes_apply]
  have hdet : (A * strictUpperOnes 2 R * Bᵀ + B * strictUpperOnes 2 R * Aᵀ + A * Bᵀ).det = 1 := by
    rw [hM, det_fin_three]; simp
  have hws : (∑ idx : {idx : Fin 3 → Fin 2 // IsWeakStrictChain idx}, (altCols A B idx.1).det) =
      1 := by
    let idx₀ : {idx : Fin 3 → Fin 2 // IsWeakStrictChain idx} := ⟨![0, 0, 1], by decide⟩
    rw [Finset.sum_eq_single idx₀]
    · have halt : altCols A B idx₀.1 = 1 := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [altCols_apply, idx₀, A, B]
      rw [halt, det_one]
    · intro idx _ hne
      exfalso; apply hne; apply Subtype.ext
      have h01 : idx.1 0 ≤ idx.1 1 := by simpa using idx.2 0 (by decide)
      have h12 : idx.1 1 < idx.1 2 := by simpa using idx.2 1 (by decide)
      have hv1 : (idx.1 1 : ℕ) < (idx.1 2 : ℕ) := h12
      have hv0 : (idx.1 0 : ℕ) ≤ (idx.1 1 : ℕ) := h01
      have hlt2 := (idx.1 2).isLt
      ext c
      fin_cases c
      · change (idx.1 0 : ℕ) = 0; omega
      · change (idx.1 1 : ℕ) = 0; omega
      · change (idx.1 2 : ℕ) = 1; omega
    · intro hmem; exact absurd (Finset.mem_univ idx₀) hmem
  have hsw : (∑ idx : {idx : Fin 3 → Fin 2 // IsStrictWeakChain idx}, (altCols B A idx.1).det) =
      1 := by
    let idx₁ : {idx : Fin 3 → Fin 2 // IsStrictWeakChain idx} := ⟨![0, 1, 1], by decide⟩
    rw [Finset.sum_eq_single idx₁]
    · rw [det_fin_three]; simp [altCols_apply, idx₁, A, B]
    · intro idx _ hne
      exfalso; apply hne; apply Subtype.ext
      have h01 : idx.1 0 < idx.1 1 := by simpa using idx.2 0 (by decide)
      have h12 : idx.1 1 ≤ idx.1 2 := by simpa using idx.2 1 (by decide)
      have hv0 : (idx.1 0 : ℕ) < (idx.1 1 : ℕ) := h01
      have hv1 : (idx.1 1 : ℕ) ≤ (idx.1 2 : ℕ) := h12
      have hlt2 := (idx.1 2).isLt
      ext c
      fin_cases c
      · change (idx.1 0 : ℕ) = 0; omega
      · change (idx.1 1 : ℕ) = 1; omega
      · change (idx.1 2 : ℕ) = 1; omega
    · intro hmem; exact absurd (Finset.mem_univ idx₁) hmem
  exact ⟨hAB, hdet, hws, hsw, hdet ▸ one_ne_zero⟩

/-- Concrete non-vacuity check for Byun's minor summation formula (`m = 2, n = 3`), where all three
`2 × 2` minors equal `1` and `(1 + 1 + 1)^2 = 9`. -/
theorem sum_det_subCols_sq_nontrivial_fin_two_three {R : Type*} [CommRing R] :
    let A : Matrix (Fin 2) (Fin 3) R :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) then 0 else 1
    (A * ((2 : R) • strictUpperOnes 3 R + 1) * Aᵀ).det = 9 ∧
      (∑ I : Set.powersetCard (Fin 3) 2, (subCols A I).det) ^ 2 = 9 := by
  intro A
  have hM : A * ((2 : R) • strictUpperOnes 3 R + 1) * Aᵀ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 4 else if i = 0 ∧ j = 1 then 7 else 1 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [A, strictUpperOnes_apply] <;> norm_num
  have hdet : (A * ((2 : R) • strictUpperOnes 3 R + 1) * Aᵀ).det = 9 := by
    rw [hM, det_fin_two]; simp; norm_num
  exact ⟨hdet, by rw [sum_det_subCols_sq, hdet]⟩

end ConcreteChecks

end Papers.arxiv_2603_21021
