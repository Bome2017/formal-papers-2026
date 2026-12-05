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

import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Papers.arxiv_2603_21021.PfaffianExpansion
import Papers.arxiv_2603_21021.RankOnePerturbation
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Main Determinantal-Pfaffian Minor Summation Factorizations

Formalization of Theorem 3 (`\label{thm:main1}`, `\label{eq:1}`, `\label{eq:1o}`), its
convex-combination interpolation specialization (`\label{eq:AB4}`), and Corollary 12
(`\label{cor:7}`) of Chern et al., *More minor summation formulae*
(`minorsum.tex`, lines 251--316, 769--868, and 908--932):

1. **Even-size factorization (`det_add_allOnes_sub_transpose_of_even`)**:
   for every even `m : ℕ`, arbitrary `n : ℕ`, and any commutative ring `R`,
   `det (A * X * Bᵀ + B * (allOnesMatrix n n R - Xᵀ) * Aᵀ) =`
   `minorSumF A B X hm * minorSumF B A (allOnesMatrix n n R - Xᵀ) hm`.
   Proved unconditionally without irreducibility or `m ≤ n` assumptions by combining
   `det_add_vecMulVec_of_even`, `evenPfaffian_mul_sub_mul_transpose`, a bordered
   complement minor expansion for `det (𝒥 - M)`, and a `2`-column Laplace expansion via
   `Matrix.det_eq_columnMinorSum_of_forall_mem_iff_lt`.
2. **Odd-size factorization (`det_add_allOnes_sub_transpose_of_odd`,
   `det_add_allOnes_sub_transpose_of_odd_eq`)**:
   for every odd `m : ℕ` and arbitrary `n : ℕ`,
   `det (A * X * Bᵀ + B * (allOnesMatrix n n R - Xᵀ) * Aᵀ) =`
   `minorSumG A B X hm * minorSumG B A (allOnesMatrix n n R - Xᵀ) hm =`
   `(-1 : R) ^ ((m - 1) / 2) * (minorSumG A B X hm * minorSumG B A Xᵀ hm)`.
3. **Symmetric specialization and interpolation (`\label{cor:7}`, `\label{eq:AB4}`)**:
   `det (A * (X + allOnesMatrix n n R - Xᵀ) * Aᵀ) = det (A * (X - Xᵀ) * Aᵀ) =`
   `symMinorSumF A X hm ^ 2` for even `m`, together with the even and odd determinant
   factorizations for
   `X = μ • strictUpperOnes n R + (1 - μ) • (strictUpperOnes n R)ᵀ + lam • 1`.
4. **Reducibility witness and non-vacuity checks**:
   `not_irreducible_minorSumF_four_two` shows that the generic minor sum `minorSumF` for
   `m = 4, n = 2` factors as `X_u.det * AB_u.det` into two non-units and is therefore reducible,
   alongside `[Nontrivial R]` non-vacuity witnesses for the main factorizations.

## Main declarations

* `det_add_allOnes_sub_transpose_of_even`
* `det_add_allOnes_sub_transpose_of_odd`,
  `det_add_allOnes_sub_transpose_of_odd_eq`
* `det_mul_add_allOnes_sub_transpose_eq_det_sub`,
  `det_mul_sub_transpose_mul_transpose_eq_sq`,
  `det_mul_add_allOnes_sub_transpose_eq_sq`
* `strictUpperOnes_add_transpose_add_one`,
  `allOnesMatrix_sub_convexComb_strictUpperOnes_transpose`,
  `convexComb_strictUpperOnes_eq`,
  `det_convexComb_strictUpperOnes_of_even`,
  `det_convexComb_strictUpperOnes_of_odd`,
  `det_convexComb_strictUpperOnes_of_odd_eq`
* `not_irreducible_minorSumF_four_two`
* `det_add_allOnes_sub_transpose_of_even_nontrivial_fin_two`,
  `det_add_allOnes_sub_transpose_of_even_nontrivial_fin_four_two`,
  `det_add_allOnes_sub_transpose_of_odd_nontrivial_fin_three`,
  `det_mul_add_allOnes_sub_transpose_eq_sq_nontrivial_fin_two`

## Source correspondence

* `minorsum.tex`:
  - Section 1 & Section 4, `\label{thm:main1}` (`\label{eq:1}`):
    `det_add_allOnes_sub_transpose_of_even`.
  - Section 1 & Section 4, `\label{thm:main1}` (`\label{eq:1o}`):
    `det_add_allOnes_sub_transpose_of_odd`,
    `det_add_allOnes_sub_transpose_of_odd_eq`.
  - Section 1, `\label{eq:AB4}`:
    `det_convexComb_strictUpperOnes_of_even`,
    `det_convexComb_strictUpperOnes_of_odd`,
    `det_convexComb_strictUpperOnes_of_odd_eq`.
  - Section 5.1, `\label{cor:7}`:
    `det_mul_add_allOnes_sub_transpose_eq_det_sub`,
    `det_mul_sub_transpose_mul_transpose_eq_sq`,
    `det_mul_add_allOnes_sub_transpose_eq_sq`.

-/

@[expose] public section

namespace Papers.arxiv_2603_21021

open Matrix

/-! ### 1. Even-Size Factorization (Theorem 3, Even Case) -/

section EvenMain1

private lemma minorSumF_two_mul {k n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin (2 * k)) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    minorSumF A B X (even_two_mul k) =
      ∑ I : Set.powersetCard (Fin n) k, ∑ J : Set.powersetCard (Fin n) k,
        (X.submatrix (I.val.orderEmbOfFin I.prop) (J.val.orderEmbOfFin J.prop)).det *
          (colConcat A B I J (two_mul k).symm).det := by
  have hk : (2 * k) / 2 = k := by omega
  let e : Set.powersetCard (Fin n) k ≃ Set.powersetCard (Fin n) ((2 * k) / 2) :=
    ⟨fun I ↦ ⟨I.val, I.prop.trans hk.symm⟩, fun I ↦ ⟨I.val, I.prop.trans hk⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [minorSumF_def, ← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hX : (X.submatrix ((e I).val.orderEmbOfFin (e I).prop)
      ((e J).val.orderEmbOfFin (e J).prop)).det =
      (X.submatrix (I.val.orderEmbOfFin I.prop) (J.val.orderEmbOfFin J.prop)).det := by
    rw [← det_submatrix_equiv_self (finCongr hk).symm]
    refine congrArg det ?_; ext a b
    simp only [submatrix_apply, finCongr_symm, finCongr_apply]
    have hI : (e I).val.orderEmbOfFin (e I).prop (Fin.cast hk.symm a) =
        I.val.orderEmbOfFin I.prop a := Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    have hJ : (e J).val.orderEmbOfFin (e J).prop (Fin.cast hk.symm b) =
        J.val.orderEmbOfFin J.prop b := Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    rw [hI, hJ]
  have hC :
      colConcat A B (e I) (e J) (by obtain ⟨t, ht⟩ := even_two_mul k; omega) =
        colConcat A B I J (two_mul k).symm := by
    ext i c
    simp only [colConcat_apply]
    by_cases hc : c.1 < (2 * k) / 2
    · have hc' : c.1 < k := by omega
      rw [dite_eq_left hc, dite_eq_left hc']
      exact congrArg (A i) (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl)
    · have hc' : ¬ c.1 < k := by omega
      rw [dite_eq_right hc, dite_eq_right hc']
      exact congrArg (B i) (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp))
  rw [hX, hC]

private lemma det_allOnesMatrix_sub {k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    (allOnesMatrix (k + 1) (k + 1) R - M).det =
      (-1 : R) ^ (k + 1) * M.det +
        ∑ u : Fin (k + 1), ∑ v : Fin (k + 1),
          (-1 : R) ^ (k + (u : ℕ) + (v : ℕ)) * (M.submatrix u.succAbove v.succAbove).det := by
  let C : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
    Matrix.of fun a b ↦ Fin.cases (1 : R) (fun r ↦ Fin.cases (1 : R) (M r) b) a
  let L : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
    Matrix.of fun a b ↦
      Fin.cases (Fin.cases (1 : R) (fun _ ↦ 0) b)
        (fun r ↦ Fin.cases (-1 : R) (fun c ↦ if c = r then 1 else 0) b) a
  have hL_lower : L.IsLowerTriangular := fun a b hab ↦ by
    cases a using Fin.cases with
    | zero => cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ b => simp [L]
    | succ a => cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b =>
        have hne : b ≠ a := fun h ↦ by subst h; exact absurd hab (lt_irrefl _)
        simp [L, hne]
  have hL_det : L.det = 1 := by
    rw [det_of_isLowerTriangular L hL_lower]
    exact Finset.prod_eq_one fun a _ ↦ by cases a using Fin.cases <;> simp [L]
  have hLC :
      L * C =
        Matrix.of fun a b ↦
          Fin.cases (1 : R) (fun r ↦ Fin.cases (0 : R) (fun c ↦ M r c - 1) b) a := by
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases a using Fin.cases with
    | zero =>
      simp only [L, C, of_apply, Fin.cases_zero, one_mul, Fin.cases_succ, zero_mul,
        Finset.sum_const_zero, add_zero]
    | succ a =>
      simp only [L, C, of_apply, Fin.cases_zero, Fin.cases_succ, neg_mul, one_mul]
      cases b using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero, mul_one]
        rw [Finset.sum_ite_eq' Finset.univ a (fun _ ↦ (1 : R)), ite_eq_left (Finset.mem_univ a),
          neg_add_cancel]
      | succ b =>
        simp only [Fin.cases_succ, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq' Finset.univ a (fun i ↦ M i b), ite_eq_left (Finset.mem_univ a)]
        ring
  have hC_lhs : C.det = (-1 : R) ^ (k + 1) * (allOnesMatrix (k + 1) (k + 1) R - M).det := by
    have hdet1 : C.det = (L * C).det := by rw [det_mul, hL_det, one_mul]
    rw [hdet1, hLC, det_succ_column_zero, Fin.sum_univ_succ]
    have hzero : ∑ a : Fin (k + 1), (-1 : R) ^ (a.succ : ℕ) *
        (Matrix.of fun r b ↦ Fin.cases (1 : R) (fun s ↦ Fin.cases (0 : R) (fun c ↦ M s c - 1) b) r)
          a.succ 0 *
        ((Matrix.of fun r b ↦ Fin.cases (1 : R) (fun s ↦ Fin.cases (0 : R) (fun c ↦ M s c - 1) b) r
          ).submatrix a.succ.succAbove Fin.succ).det = 0 := Finset.sum_eq_zero fun a _ ↦ by simp
    have hsub : (Matrix.of fun r b ↦
        Fin.cases (1 : R) (fun s ↦ Fin.cases (0 : R) (fun c ↦ M s c - 1) b) r).submatrix
          (0 : Fin (k + 2)).succAbove Fin.succ = -(allOnesMatrix (k + 1) (k + 1) R - M) := by
      ext r c; simp [allOnesMatrix_apply, sub_eq_add_neg, add_comm]
    rw [hzero, add_zero, Fin.val_zero, pow_zero, one_mul]
    simp only [of_apply, Fin.cases_zero, one_mul, hsub, det_neg, Fintype.card_fin]
  have hC_rhs : C.det = M.det + ∑ v : Fin (k + 1), (-1 : R) ^ ((v : ℕ) + 1) *
      ∑ u : Fin (k + 1), (-1 : R) ^ (u : ℕ) * (M.submatrix u.succAbove v.succAbove).det := by
    rw [det_succ_row_zero, Fin.sum_univ_succ]; congr 1
    · have hM : C.submatrix Fin.succ (0 : Fin (k + 2)).succAbove = M := by ext r c; simp [C]
      rw [Fin.val_zero, pow_zero, one_mul, hM]; simp [C]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      have h0 : C 0 v.succ = 1 := rfl
      rw [Fin.val_succ, h0, mul_one, det_succ_column_zero]; congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hv0 : v.succ.succAbove 0 = 0 := by
        rw [Fin.succAbove_of_castSucc_lt, Fin.castSucc_zero]
        rw [Fin.castSucc_zero]; exact Fin.succ_pos v
      have hcol0 : (C.submatrix Fin.succ v.succ.succAbove) u 0 = 1 := by simp [C, hv0]
      have hsub : (C.submatrix Fin.succ v.succ.succAbove).submatrix u.succAbove Fin.succ =
          M.submatrix u.succAbove v.succAbove := by ext r c; simp [C, Fin.succ_succAbove_succ]
      rw [hcol0, mul_one, hsub]
  have hmul := congrArg ((-1 : R) ^ (k + 1) * ·) (hC_lhs.symm.trans hC_rhs)
  have hsq : (-1 : R) ^ (k + 1) * (-1 : R) ^ (k + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [← mul_assoc, hsq, one_mul, mul_add, Finset.mul_sum] at hmul
  simp_rw [← mul_assoc, Finset.mul_sum] at hmul
  rw [Finset.sum_comm] at hmul; rw [hmul]; congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← mul_assoc, ← pow_add, ← pow_add,
    show k + 1 + ((v : ℕ) + 1) + (u : ℕ) = (k + (u : ℕ) + (v : ℕ)) + 2 by omega,
    pow_add, neg_one_sq, mul_one]

private def blockSwapPerm {m p q : ℕ} (hpq : p + q = m) (hqp : q + p = m) :
    Equiv.Perm (Fin m) :=
  (finCongr hpq).symm.trans
    (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin p) (Fin q)).trans
      (finSumFinEquiv.trans (finCongr hqp))))

private lemma blockSwapPerm_lt {m p q : ℕ} (hpq : p + q = m) (hqp : q + p = m)
    {c : Fin m} (hc : c.1 < p) : (blockSwapPerm hpq hqp c : ℕ) = q + c.1 := by
  have heq : (finCongr hpq).symm c = finSumFinEquiv (.inl ⟨c.1, hc⟩) := Fin.ext (by simp)
  change (finCongr hqp (finSumFinEquiv ((Equiv.sumComm (Fin p) (Fin q))
    (finSumFinEquiv.symm ((finCongr hpq).symm c)))) : ℕ) = q + c.1
  rw [heq, finSumFinEquiv.symm_apply_apply, Equiv.sumComm_apply, Sum.swap_inl]
  simp

private lemma blockSwapPerm_ge {m p q : ℕ} (hpq : p + q = m) (hqp : q + p = m)
    {c : Fin m} (hc : ¬ c.1 < p) : (blockSwapPerm hpq hqp c : ℕ) = c.1 - p := by
  have hclt := c.isLt
  have heq : (finCongr hpq).symm c = finSumFinEquiv (.inr ⟨c.1 - p, by omega⟩) :=
    Fin.ext (by simp; omega)
  change (finCongr hqp (finSumFinEquiv ((Equiv.sumComm (Fin p) (Fin q))
    (finSumFinEquiv.symm ((finCongr hpq).symm c)))) : ℕ) = c.1 - p
  rw [heq, finSumFinEquiv.symm_apply_apply, Equiv.sumComm_apply, Sum.swap_inr]
  simp

private lemma sign_blockSwapPerm {m p q : ℕ} (hpq : p + q = m) (hqp : q + p = m) :
    Equiv.Perm.sign (blockSwapPerm hpq hqp) = (-1 : ℤˣ) ^ (p * q) := by
  have hinv_iff (x : Fin m × Fin m) :
      (x.1 < x.2 ∧ blockSwapPerm hpq hqp x.2 < blockSwapPerm hpq hqp x.1) ↔
        (x.1.1 < p ∧ p ≤ x.2.1) := by
    constructor
    · rintro ⟨hlt, hinv⟩
      have h12 : x.1.1 < x.2.1 := hlt
      by_cases h1 : x.1.1 < p <;> by_cases h2 : x.2.1 < p
      · have : (blockSwapPerm hpq hqp x.2 : ℕ) < (blockSwapPerm hpq hqp x.1 : ℕ) := hinv
        rw [blockSwapPerm_lt hpq hqp h1, blockSwapPerm_lt hpq hqp h2] at this
        omega
      · exact ⟨h1, by omega⟩
      · omega
      · have : (blockSwapPerm hpq hqp x.2 : ℕ) < (blockSwapPerm hpq hqp x.1 : ℕ) := hinv
        rw [blockSwapPerm_ge hpq hqp h1, blockSwapPerm_ge hpq hqp h2] at this
        omega
    · rintro ⟨h1, h2⟩
      refine ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr ?_⟩
      rw [blockSwapPerm_lt hpq hqp h1, blockSwapPerm_ge hpq hqp (by omega)]
      have hlt2 := x.2.isLt
      omega
  have hcard :
      (Finset.univ.filter fun x : Fin m × Fin m ↦
          x.1 < x.2 ∧ blockSwapPerm hpq hqp x.2 < blockSwapPerm hpq hqp x.1).card = p * q := by
    have hbij :
        (Finset.univ.filter fun x : Fin m × Fin m ↦
            x.1 < x.2 ∧ blockSwapPerm hpq hqp x.2 < blockSwapPerm hpq hqp x.1).card =
          Fintype.card (Fin p × Fin q) := by
      refine Finset.card_bij
        (fun x hx ↦ (⟨x.1.1, ((hinv_iff x).mp (Finset.mem_filter.mp hx).2).1⟩,
          ⟨x.2.1 - p, by
            have hlt2 := x.2.isLt
            have hge2 := ((hinv_iff x).mp (Finset.mem_filter.mp hx).2).2
            omega⟩))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ heq ↦ by
          have hx₁' := (hinv_iff x₁).mp (Finset.mem_filter.mp hx₁).2
          have hx₂' := (hinv_iff x₂).mp (Finset.mem_filter.mp hx₂).2
          have hv1 := congrArg (fun z : Fin p × Fin q ↦ z.1.1) heq
          have hv2 := congrArg (fun z : Fin p × Fin q ↦ z.2.1) heq
          dsimp at hv1 hv2
          exact Prod.ext (Fin.ext hv1) (Fin.ext (by omega)))
        (fun y _ ↦ by
          have hy1 := y.1.isLt
          have hy2 := y.2.isLt
          refine ⟨(⟨y.1.1, by omega⟩, ⟨p + y.2.1, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinv_iff _).mpr ⟨hy1, by simp⟩⟩,
            Prod.ext (Fin.ext rfl) (Fin.ext (by simp))⟩)
    rw [hbij, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion, Finset.inversions_univ, hcard]

private lemma det_colConcat_swap {m n p q : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin m) (Fin n) R) (I : Set.powersetCard (Fin n) p)
    (J : Set.powersetCard (Fin n) q) (hpq : p + q = m) :
    (colConcat B A I J hpq).det =
      (-1 : R) ^ (p * q) * (colConcat A B J I (by omega : q + p = m)).det := by
  let hqp : q + p = m := by omega
  let σ := blockSwapPerm hpq hqp
  have hsub : colConcat B A I J hpq = (colConcat A B J I hqp).submatrix id σ := by
    ext i c
    simp only [submatrix_apply, id_eq, colConcat_apply]
    by_cases hc : c.1 < p
    · have hnot : ¬ (σ c : ℕ) < q := by rw [blockSwapPerm_lt hpq hqp hc]; omega
      rw [dite_eq_left hc, dite_eq_right hnot]
      exact congrArg (B i) (congrArg (I.val.orderEmbOfFin I.prop)
        (Fin.ext (by dsimp; rw [blockSwapPerm_lt hpq hqp hc]; omega)))
    · have hlt : (σ c : ℕ) < q := by
        have hc_lt := c.isLt
        rw [blockSwapPerm_ge hpq hqp hc]; omega
      rw [dite_eq_right hc, dite_eq_left hlt]
      exact congrArg (A i) (congrArg (J.val.orderEmbOfFin J.prop)
        (Fin.ext (by dsimp; rw [blockSwapPerm_ge hpq hqp hc])))
  rw [hsub, det_permute', sign_blockSwapPerm, Units.val_pow_eq_pow_val]
  simp

private def prependTwoCols {m k : ℕ} {R : Type*} (hm : 2 + (k + k) = m)
    (c₀ c₁ : Fin m → R) (M₀ M₁ : Matrix (Fin m) (Fin k) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i c ↦
    if hc0 : c.1 = 0 then c₀ i
    else if hc1 : c.1 = 1 then c₁ i
    else if hc : c.1 - 2 < k then M₀ i ⟨c.1 - 2, hc⟩
    else M₁ i ⟨c.1 - 2 - k, by have hlt := c.isLt; omega⟩

@[simp, grind =]
private lemma prependTwoCols_apply {m k : ℕ} {R : Type*} (hm : 2 + (k + k) = m)
    (c₀ c₁ : Fin m → R) (M₀ M₁ : Matrix (Fin m) (Fin k) R) (i c : Fin m) :
    prependTwoCols hm c₀ c₁ M₀ M₁ i c =
      if hc0 : c.1 = 0 then c₀ i
      else if hc1 : c.1 = 1 then c₁ i
      else if hc : c.1 - 2 < k then M₀ i ⟨c.1 - 2, hc⟩
      else M₁ i ⟨c.1 - 2 - k, by have hlt := c.isLt; omega⟩ := rfl

private def eraseSet {n k : ℕ} (I : Set.powersetCard (Fin n) (k + 1)) (u : Fin (k + 1)) :
    Set.powersetCard (Fin n) k :=
  ⟨I.val.erase (I.val.orderEmbOfFin I.prop u), Set.powersetCard.mem_iff.mpr (by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I.val I.prop u),
      Set.powersetCard.card_eq I]; simp)⟩

private lemma orderEmb_eraseSet {n k : ℕ} (I : Set.powersetCard (Fin n) (k + 1))
    (u : Fin (k + 1)) (r : Fin k) :
    (eraseSet I u).val.orderEmbOfFin (eraseSet I u).prop r =
      I.val.orderEmbOfFin I.prop (u.succAbove r) := by
  have huniq := Finset.orderEmbOfFin_unique (s := (eraseSet I u).val) (eraseSet I u).prop
    (f := (I.val.orderEmbOfFin I.prop) ∘ u.succAbove)
    (fun a ↦ Finset.mem_erase.mpr
      ⟨(I.val.orderEmbOfFin I.prop).injective.ne (Fin.succAbove_ne u a),
        Finset.orderEmbOfFin_mem I.val I.prop _⟩)
    ((I.val.orderEmbOfFin I.prop).strictMono.comp (Fin.strictMono_succAbove u))
  exact (congrFun huniq r).symm

private def embTwoLeft (k : ℕ) : Fin (k + 1) ↪ Fin (2 * (k + 1)) :=
  ⟨fun a ↦ ⟨a.1, by have ha := a.isLt; omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩

private def embTwoRight (k : ℕ) : Fin (k + 1) ↪ Fin (2 * (k + 1)) :=
  ⟨fun b ↦ ⟨(k + 1) + b.1, by have hb := b.isLt; omega⟩,
    fun a b h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩

private def embTwoSucc (k : ℕ) : Fin (2 * k + 1) ↪ Fin (2 * (k + 1)) :=
  ⟨fun a ↦ ⟨a.1 + 1, by have ha := a.isLt; omega⟩,
    fun a b h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩

private lemma det_colConcat_prependTwoCols {k n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin (2 * (k + 1))) (Fin n) R)
    (I J : Set.powersetCard (Fin n) (k + 1)) (u v : Fin (k + 1)) :
    (colConcat B A I J (by omega)).det =
      (-1 : R) ^ ((u : ℕ) + (v : ℕ)) *
        (prependTwoCols (by omega : 2 + (k + k) = 2 * (k + 1))
          (fun i ↦ B i (I.val.orderEmbOfFin I.prop u))
          (fun i ↦ A i (J.val.orderEmbOfFin J.prop v))
          (subCols A (eraseSet J v)) (subCols B (eraseSet I u))).det := by
  let πL := (u.cycleRange⁻¹ : Equiv.Perm _).viaFintypeEmbedding (embTwoLeft k)
  let πR := (v.cycleRange⁻¹ : Equiv.Perm _).viaFintypeEmbedding (embTwoRight k)
  let π₀ := (blockSwapPerm (p := k + 1) (q := k) (by omega) (by omega)).viaFintypeEmbedding
    (embTwoSucc k)
  have hπL_lt (a : Fin (k + 1)) : πL (embTwoLeft k a) = embTwoLeft k (u.cycleRange.symm a) :=
    Equiv.Perm.viaFintypeEmbedding_apply_image _ _ a
  have hπL_ge {c : Fin (2 * (k + 1))} (hc : k + 1 ≤ c.1) : πL c = c := by
    refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ ?_
    rintro ⟨a, ha⟩; have hv := congrArg Fin.val ha; have ha' := a.isLt
    change a.1 = c.1 at hv; omega
  have hπR_lt {c : Fin (2 * (k + 1))} (hc : c.1 < k + 1) : πR c = c := by
    refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ ?_
    rintro ⟨b, hb⟩; have hv := congrArg Fin.val hb
    change (k + 1) + b.1 = c.1 at hv; omega
  have hπR_ge (b : Fin (k + 1)) : πR (embTwoRight k b) = embTwoRight k (v.cycleRange.symm b) :=
    Equiv.Perm.viaFintypeEmbedding_apply_image _ _ b
  let π : Equiv.Perm (Fin (2 * (k + 1))) := πL * πR * π₀
  have hsub :
      prependTwoCols (by omega : 2 + (k + k) = 2 * (k + 1))
          (fun i ↦ B i (I.val.orderEmbOfFin I.prop u))
          (fun i ↦ A i (J.val.orderEmbOfFin J.prop v))
          (subCols A (eraseSet J v)) (subCols B (eraseSet I u)) =
        (colConcat B A I J (by omega)).submatrix id π := by
    ext i c
    have hclt := c.isLt
    simp only [prependTwoCols_apply, submatrix_apply, id_eq, Equiv.Perm.coe_mul,
      Function.comp_apply, π]
    by_cases hc0 : c.1 = 0
    · have hnot : c ∉ Set.range (embTwoSucc k) := by
        rintro ⟨a, ha⟩; have hv := congrArg Fin.val ha; change a.1 + 1 = c.1 at hv; omega
      have hc₀ : π₀ c = embTwoLeft k 0 := by
        rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hnot]
        exact Fin.ext hc0
      have h0lt : (embTwoLeft k 0).1 < k + 1 := Nat.zero_lt_succ k
      have hult : (embTwoLeft k u).1 < k + 1 := u.isLt
      rw [dite_eq_left hc0, hc₀, hπR_lt h0lt, hπL_lt 0, Fin.cycleRange_symm_zero,
        colConcat_apply, dite_eq_left hult]
      exact congrArg (B i) (congrArg (I.val.orderEmbOfFin I.prop) (Fin.ext rfl))
    · have hc_eq : c = embTwoSucc k ⟨c.1 - 1, by omega⟩ :=
        Fin.ext (show c.1 = (c.1 - 1) + 1 by omega)
      have hπ₀_s : π₀ c = embTwoSucc k (blockSwapPerm (p := k + 1) (q := k) (by omega) (by omega)
          ⟨c.1 - 1, by omega⟩) := by
        conv_lhs => rw [hc_eq]
        exact Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _
      by_cases hc1 : c.1 = 1
      · have hlt_a : (⟨c.1 - 1, by omega⟩ : Fin (2 * k + 1)).1 < k + 1 := by dsimp; omega
        have hc₀ : π₀ c = embTwoRight k 0 := Fin.ext (by
          rw [hπ₀_s]; change (blockSwapPerm (p := k + 1) (q := k) (by omega) (by omega)
            ⟨c.1 - 1, by omega⟩ : ℕ) + 1 = (k + 1) + 0
          rw [blockSwapPerm_lt (p := k + 1) (q := k) (by omega) (by omega) hlt_a]; dsimp; omega)
        have hc_ge : k + 1 ≤ (embTwoRight k v).1 := Nat.le_add_right _ _
        have hnot : ¬ (embTwoRight k v).1 < k + 1 := by
          change ¬ (k + 1) + v.1 < k + 1; omega
        rw [dite_eq_right hc0, dite_eq_left hc1, hc₀, hπR_ge 0, Fin.cycleRange_symm_zero,
          hπL_ge hc_ge, colConcat_apply, dite_eq_right hnot]
        exact congrArg (A i) (congrArg (J.val.orderEmbOfFin J.prop)
          (Fin.ext (show v.1 = ((k + 1) + v.1) - (k + 1) by omega)))
      · by_cases hck : c.1 < k + 2
        · let s : Fin k := ⟨c.1 - 2, by omega⟩
          have hlt_a : (⟨c.1 - 1, by omega⟩ : Fin (2 * k + 1)).1 < k + 1 := by dsimp; omega
          have hc₀ : π₀ c = embTwoRight k s.succ := Fin.ext (by
            rw [hπ₀_s]; change (blockSwapPerm (p := k + 1) (q := k) (by omega) (by omega)
              ⟨c.1 - 1, by omega⟩ : ℕ) + 1 = (k + 1) + (s.1 + 1)
            rw [blockSwapPerm_lt (p := k + 1) (q := k) (by omega) (by omega) hlt_a]
            dsimp [s]; omega)
          have hc_ge : k + 1 ≤ (embTwoRight k (v.succAbove s)).1 := Nat.le_add_right _ _
          have hck2 : c.1 - 2 < k := by omega
          have hnot : ¬ (embTwoRight k (v.succAbove s)).1 < k + 1 := by
            change ¬ (k + 1) + (v.succAbove s).1 < k + 1; omega
          rw [dite_eq_right hc0, dite_eq_right hc1, dite_eq_left hck2, hc₀, hπR_ge s.succ,
            Fin.cycleRange_symm_succ, hπL_ge hc_ge, colConcat_apply, dite_eq_right hnot,
            subCols_apply, orderEmb_eraseSet]
          exact congrArg (A i) (congrArg (J.val.orderEmbOfFin J.prop)
            (Fin.ext (show (v.succAbove s).1 = ((k + 1) + (v.succAbove s).1) - (k + 1) by omega)))
        · let r : Fin k := ⟨c.1 - (k + 2), by omega⟩
          have hge_a : ¬ (⟨c.1 - 1, by omega⟩ : Fin (2 * k + 1)).1 < k + 1 := by dsimp; omega
          have hc₀ : π₀ c = embTwoLeft k r.succ := Fin.ext (by
            rw [hπ₀_s]; change (blockSwapPerm (p := k + 1) (q := k) (by omega) (by omega)
              ⟨c.1 - 1, by omega⟩ : ℕ) + 1 = r.1 + 1
            rw [blockSwapPerm_ge (p := k + 1) (q := k) (by omega) (by omega) hge_a]
            dsimp [r]; omega)
          have hrlt : (embTwoLeft k r.succ).1 < k + 1 := r.succ.isLt
          have hnot : ¬ c.1 - 2 < k := by omega
          have hlt : (embTwoLeft k (u.succAbove r)).1 < k + 1 := (u.succAbove r).isLt
          rw [dite_eq_right hc0, dite_eq_right hc1, dite_eq_right hnot, hc₀, hπR_lt hrlt,
            hπL_lt r.succ, Fin.cycleRange_symm_succ, colConcat_apply, dite_eq_left hlt,
            subCols_apply, orderEmb_eraseSet]
          exact congrArg (B i) (congrArg (I.val.orderEmbOfFin I.prop)
            (congrArg u.succAbove (Fin.ext (show c.1 - 2 - k = c.1 - (k + 2) by omega))))
  have hsign₀ : Equiv.Perm.sign π₀ = 1 := by
    rw [Equiv.Perm.viaFintypeEmbedding_sign, sign_blockSwapPerm, mul_comm]
    exact (Nat.even_mul_succ_self k).neg_one_pow
  have hsign : Equiv.Perm.sign π = (-1 : ℤˣ) ^ ((u : ℕ) + (v : ℕ)) := by
    simp only [π, map_mul, hsign₀, mul_one, πL, πR, Equiv.Perm.viaFintypeEmbedding_sign,
      Equiv.Perm.sign_inv, Fin.sign_cycleRange, pow_add]
  have hdet_sub :
      (prependTwoCols (by omega : 2 + (k + k) = 2 * (k + 1))
          (fun i ↦ B i (I.val.orderEmbOfFin I.prop u))
          (fun i ↦ A i (J.val.orderEmbOfFin J.prop v))
          (subCols A (eraseSet J v)) (subCols B (eraseSet I u))).det =
        (-1 : R) ^ ((u : ℕ) + (v : ℕ)) * (colConcat B A I J (by omega)).det := by
    rw [hsub, det_permute', hsign, Units.val_pow_eq_pow_val]; simp
  have hmul := congrArg ((-1 : R) ^ ((u : ℕ) + (v : ℕ)) * ·) hdet_sub
  have hsq : (-1 : R) ^ ((u : ℕ) + (v : ℕ)) * (-1 : R) ^ ((u : ℕ) + (v : ℕ)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [← mul_assoc, hsq, one_mul] at hmul
  exact hmul.symm

private lemma det_updateCol_finset_sum {m : ℕ} {R α : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) (j : Fin m) (s : Finset α) (f : α → Fin m → R) :
    (M.updateCol j (∑ a ∈ s, f a)).det = ∑ a ∈ s, (M.updateCol j (f a)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Matrix.det_eq_zero_of_column_eq_zero j (fun i ↦ by simp)
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, det_updateCol_add, ih]

private lemma det_prependTwoCols_rowSum {k n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin (2 * (k + 1))) (Fin n) R) (J' I' : Set.powersetCard (Fin n) k) :
    (prependTwoCols (by omega : 2 + (k + k) = 2 * (k + 1)) B.rowSum A.rowSum
        (subCols A J') (subCols B I')).det =
      ∑ x : Fin n, ∑ y : Fin n, if x ∉ I'.val ∧ y ∉ J'.val then
        (prependTwoCols (by omega : 2 + (k + k) = 2 * (k + 1))
          (fun i ↦ B i x) (fun i ↦ A i y) (subCols A J') (subCols B I')).det else 0 := by
  let hm : 2 + (k + k) = 2 * (k + 1) := by omega
  let c₀ : Fin (2 * (k + 1)) := ⟨0, by omega⟩
  let c₁ : Fin (2 * (k + 1)) := ⟨1, by omega⟩
  have hB : B.rowSum = ∑ x : Fin n, fun i ↦ B i x := by ext i; simp [rowSum_apply]
  have hA : A.rowSum = ∑ y : Fin n, fun i ↦ A i y := by ext i; simp [rowSum_apply]
  have hupd0 (b₀ a₀ : Fin (2 * (k + 1)) → R) :
      prependTwoCols hm b₀ a₀ (subCols A J') (subCols B I') =
        (prependTwoCols hm 0 a₀ (subCols A J') (subCols B I')).updateCol c₀ b₀ := by
    ext i c; by_cases hc : c = c₀
    · subst hc; rfl
    · simp [Matrix.updateCol_ne hc, show c.1 ≠ 0 from fun h ↦ hc (Fin.ext h)]
  have hupd1 (b₀ a₀ : Fin (2 * (k + 1)) → R) :
      prependTwoCols hm b₀ a₀ (subCols A J') (subCols B I') =
        (prependTwoCols hm b₀ 0 (subCols A J') (subCols B I')).updateCol c₁ a₀ := by
    ext i c; by_cases hc : c = c₁
    · subst hc; change a₀ i = a₀ i; rfl
    · simp [Matrix.updateCol_ne hc, show c.1 ≠ 1 from fun h ↦ hc (Fin.ext h)]
  rw [hupd0 B.rowSum A.rowSum, hB, det_updateCol_finset_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← hupd0 (fun i ↦ B i x) A.rowSum, hupd1 (fun i ↦ B i x) A.rowSum, hA,
    det_updateCol_finset_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← hupd1 (fun i ↦ B i x) (fun i ↦ A i y)]
  by_cases hxy : x ∉ I'.val ∧ y ∉ J'.val
  · rw [ite_eq_left hxy]
  · rw [ite_eq_right hxy]; rw [not_and_or, not_not, not_not] at hxy
    rcases hxy with hx | hy
    · obtain ⟨r, hr⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I' x).mpr hx
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply] at hr
      let cᵣ : Fin (2 * (k + 1)) := ⟨2 + k + r.1, by have hlt := r.isLt; omega⟩
      have hne : c₀ ≠ cᵣ := Fin.ne_of_val_ne (show 0 ≠ 2 + k + r.1 by omega)
      refine det_zero_of_column_eq hne fun i ↦ ?_
      have hnot : ¬ cᵣ.1 - 2 < k := by change ¬ (2 + k + r.1) - 2 < k; omega
      have hc0 : cᵣ.1 ≠ 0 := by change 2 + k + r.1 ≠ 0; omega
      have hc1 : cᵣ.1 ≠ 1 := by change 2 + k + r.1 ≠ 1; omega
      rw [prependTwoCols_apply, dite_eq_left (rfl : c₀.1 = 0), prependTwoCols_apply,
        dite_eq_right hc0, dite_eq_right hc1, dite_eq_right hnot, subCols_apply, ← hr]
      exact congrArg (B i) (congrArg (I'.val.orderEmbOfFin I'.prop)
        (Fin.ext (show r.1 = (2 + k + r.1) - 2 - k by omega)))
    · obtain ⟨s, hs⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J' y).mpr hy
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply] at hs
      let cₛ : Fin (2 * (k + 1)) := ⟨2 + s.1, by have hlt := s.isLt; omega⟩
      have hne : c₁ ≠ cₛ := Fin.ne_of_val_ne (show 1 ≠ 2 + s.1 by omega)
      refine det_zero_of_column_eq hne fun i ↦ ?_
      have hlt : cₛ.1 - 2 < k := by change (2 + s.1) - 2 < k; have := s.isLt; omega
      have hc0 : cₛ.1 ≠ 0 := by change 2 + s.1 ≠ 0; omega
      have hc1 : cₛ.1 ≠ 1 := by change 2 + s.1 ≠ 1; omega
      rw [prependTwoCols_apply, dite_eq_right (Nat.one_ne_zero : c₁.1 ≠ 0),
        dite_eq_left (rfl : c₁.1 = 1), prependTwoCols_apply, dite_eq_right hc0, dite_eq_right hc1,
        dite_eq_left hlt, subCols_apply, ← hs]
      exact congrArg (A i) (congrArg (J'.val.orderEmbOfFin J'.prop)
        (Fin.ext (show s.1 = (2 + s.1) - 2 by omega)))

private noncomputable def erasePairEmb {k : ℕ} (hm : Even (2 * (k + 1)))
    {i j : Fin (2 * (k + 1))} (hij : i < j) : Fin (2 * k) ↪o Fin (2 * (k + 1)) :=
  ((EvenFinset.univEven hm).erasePair (EvenFinset.mem_univEven hm i)
    (EvenFinset.mem_univEven hm j) hij.ne).1.orderEmbOfFin
    (by rw [EvenFinset.card_erasePair, EvenFinset.val_univEven, Finset.card_univ,
      Fintype.card_fin]; omega)

private lemma det_prependTwoCols_colConcat {k n : ℕ} {R : Type*} [CommRing R]
    (hm : Even (2 * (k + 1))) (A B : Matrix (Fin (2 * (k + 1))) (Fin n) R)
    (c₀ c₁ : Fin (2 * (k + 1)) → R) (J' I' : Set.powersetCard (Fin n) k) :
    (prependTwoCols (by omega : 2 + (k + k) = 2 * (k + 1)) c₀ c₁
        (subCols A J') (subCols B I')).det =
      ∑ i : Fin (2 * (k + 1)), ∑ j : Fin (2 * (k + 1)), if hij : i < j then
        (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) * (c₀ i * c₁ j - c₀ j * c₁ i) *
          (colConcat (A.submatrix (erasePairEmb hm hij) id)
            (B.submatrix (erasePairEmb hm hij) id) J' I' (two_mul k).symm).det else 0 := by
  let N := prependTwoCols (by omega : 2 + (k + k) = 2 * (k + 1)) c₀ c₁
    (subCols A J') (subCols B I')
  let H : Finset (Fin (2 * (k + 1))) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hH : H.card = 2 := Finset.card_pair (Fin.ne_of_val_ne Nat.zero_ne_one)
  have hinit (c : Fin (2 * (k + 1))) : c ∈ H ↔ c.1 < 2 := by
    simp only [H, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  rw [show N.det = N.columnMinorSum H hH from
      det_eq_columnMinorSum_of_forall_mem_iff_lt N H hH hinit, columnMinorSum_def]
  have hs_pair (s : Set.powersetCard (Fin (2 * (k + 1))) 2) :
      s.val = {s.val.orderEmbOfFin s.prop 0, s.val.orderEmbOfFin s.prop 1} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      have hmem := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).mpr hx
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply] at hmem
      rcases hmem with ⟨a, rfl⟩; fin_cases a <;> simp
    · rw [Set.powersetCard.card_eq s,
        Finset.card_pair ((s.val.orderEmbOfFin s.prop).strictMono (by decide)).ne]
  have hpair_eq (s : Set.powersetCard (Fin (2 * (k + 1))) 2) :
      let i := s.val.orderEmbOfFin s.prop 0
      let j := s.val.orderEmbOfFin s.prop 1
      let hij : i < j := (s.val.orderEmbOfFin s.prop).strictMono (by decide)
      Set.powersetCard.sign s • ((N.submatrix (s.val.orderEmbOfFin s.prop)
        (H.orderEmbOfFin hH)).det * (N.submatrix (s.valᶜ.orderEmbOfFin
          (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq s]))
          (Hᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hH]))).det) =
        (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) * (c₀ i * c₁ j - c₀ j * c₁ i) *
          (colConcat (A.submatrix (erasePairEmb hm hij) id)
            (B.submatrix (erasePairEmb hm hij) id) J' I' (two_mul k).symm).det := by
    intro i j hij
    have hs_ij : s.val = {i, j} := hs_pair s
    have hsign : (Set.powersetCard.sign s : R) = (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) := by
      rw [Set.powersetCard.sign_eq_neg_one_pow_sum, hs_ij, Finset.sum_pair hij.ne,
        show ∑ a : Fin 2, (a : ℕ) = 1 by decide]; simp
    have hH_fn : ⇑(H.orderEmbOfFin hH) = Fin.castLE (by omega : 2 ≤ 2 * (k + 1)) := by
      symm; refine Finset.orderEmbOfFin_unique hH (fun a ↦ ?_) (Fin.strictMono_castLE _)
      fin_cases a
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
    have hdet2 : (N.submatrix (s.val.orderEmbOfFin s.prop) (H.orderEmbOfFin hH)).det =
        c₀ i * c₁ j - c₀ j * c₁ i := by
      rw [det_fin_two, submatrix_apply, submatrix_apply, submatrix_apply, submatrix_apply,
        congrFun hH_fn 0, congrFun hH_fn 1]
      have hn0 (r : Fin (2 * (k + 1))) : N r (Fin.castLE (by omega : 2 ≤ 2 * (k + 1)) 0) = c₀ r :=
        rfl
      have hn1 (r : Fin (2 * (k + 1))) :
          N r (Fin.castLE (by omega : 2 ≤ 2 * (k + 1)) 1) = c₁ r := by
        dsimp only [N]; rw [prependTwoCols_apply]
        have h10 : (Fin.castLE (by omega : 2 ≤ 2 * (k + 1)) 1).1 ≠ 0 := Nat.one_ne_zero
        rw [dite_eq_right h10, dite_eq_left (rfl : (Fin.castLE _ 1).1 = 1)]
      rw [hn0, hn1, hn1, hn0]; change c₀ i * c₁ j - c₁ i * c₀ j = c₀ i * c₁ j - c₀ j * c₁ i; ring
    have hcompl_eq : s.valᶜ = ((EvenFinset.univEven hm).erasePair
        (EvenFinset.mem_univEven hm i) (EvenFinset.mem_univEven hm j) hij.ne).1 := by
      ext x; simp [hs_ij, EvenFinset.val_erasePair, EvenFinset.val_univEven,
        Finset.mem_erase, and_comm]
    have hHc_card : Hᶜ.card = 2 * k := by rw [Finset.card_compl, Fintype.card_fin, hH]; omega
    let fc : Fin (2 * k) ≃ Fin (2 * (k + 1) - 2) := finCongr (by omega)
    have hrow_emb (r : Fin (2 * k)) :
        s.valᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin,
          Set.powersetCard.card_eq s]) (fc r) = erasePairEmb hm hij r := by
      have key : ∀ (U V : Finset (Fin (2 * (k + 1)))) (_ : U = V)
          (hU : U.card = 2 * (k + 1) - 2) (hV : V.card = 2 * k),
          U.orderEmbOfFin hU (fc r) = V.orderEmbOfFin hV r := by
        rintro U V rfl hU hV; exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp [fc])
      exact key _ _ hcompl_eq _ _
    have hcol_emb (c : Fin (2 * k)) :
        Hᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hH]) (fc c) =
          ⟨c.1 + 2, by have hc := c.isLt; omega⟩ := by
      let g : Fin (2 * k) → Fin (2 * (k + 1)) := fun a ↦ ⟨a.1 + 2, by have ha := a.isLt; omega⟩
      have huniq := Finset.orderEmbOfFin_unique hHc_card (f := g)
        (fun a ↦ by rw [Finset.mem_compl, hinit]; dsimp [g]; have ha := a.isLt; omega)
        (fun a b hab ↦ Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab; omega))
      have heq : Hᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hH]) (fc c) =
          Hᶜ.orderEmbOfFin hHc_card c :=
        Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp [fc])
      rw [heq, ← congrFun huniq c]
    have hminor : (N.submatrix (s.valᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin,
        Set.powersetCard.card_eq s])) (Hᶜ.orderEmbOfFin (by rw [Finset.card_compl,
          Fintype.card_fin, hH]))).det =
        (colConcat (A.submatrix (erasePairEmb hm hij) id)
          (B.submatrix (erasePairEmb hm hij) id) J' I' (two_mul k).symm).det := by
      rw [← det_submatrix_equiv_self fc]; refine congrArg det ?_; ext r c
      rw [submatrix_apply, submatrix_apply, hrow_emb, hcol_emb]
      dsimp only [N]; rw [prependTwoCols_apply]
      have hne0 : (⟨c.1 + 2, by have hc := c.isLt; omega⟩ : Fin (2 * (k + 1))).1 ≠ 0 :=
        show c.1 + 2 ≠ 0 by omega
      have hne1 : (⟨c.1 + 2, by have hc := c.isLt; omega⟩ : Fin (2 * (k + 1))).1 ≠ 1 :=
        show c.1 + 2 ≠ 1 by omega
      rw [dite_eq_right hne0, dite_eq_right hne1, colConcat_apply]
      by_cases hc : c.1 < k
      · have hc' : (⟨c.1 + 2, by have hc := c.isLt; omega⟩ : Fin (2 * (k + 1))).1 - 2 < k := hc
        rw [dite_eq_left hc', dite_eq_left hc, subCols_apply, submatrix_apply, id_eq]; rfl
      · have hc' : ¬ (⟨c.1 + 2, by have hc := c.isLt; omega⟩ : Fin (2 * (k + 1))).1 - 2 < k := hc
        rw [dite_eq_right hc', dite_eq_right hc, subCols_apply, submatrix_apply, id_eq]; rfl
    rw [Units.smul_def, zsmul_eq_mul, hsign, hdet2, hminor, mul_assoc]
  rw [Finset.sum_congr rfl fun s _ ↦ hpair_eq s, ← Fintype.sum_prod_type']
  have hsum_dite : (∑ x : Fin (2 * (k + 1)) × Fin (2 * (k + 1)), if hij : x.1 < x.2 then
      (-1 : R) ^ ((x.1 : ℕ) + (x.2 : ℕ) + 1) * (c₀ x.1 * c₁ x.2 - c₀ x.2 * c₁ x.1) *
        (colConcat (A.submatrix (erasePairEmb hm hij) id)
          (B.submatrix (erasePairEmb hm hij) id) J' I' (two_mul k).symm).det else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (2 * (k + 1)) × Fin (2 * (k + 1)) ↦ p.1 < p.2),
        if hij : p.1 < p.2 then
          (-1 : R) ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (c₀ p.1 * c₁ p.2 - c₀ p.2 * c₁ p.1) *
            (colConcat (A.submatrix (erasePairEmb hm hij) id)
              (B.submatrix (erasePairEmb hm hij) id) J' I' (two_mul k).symm).det else 0 := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    exact dite_eq_right (by simpa [Finset.mem_filter] using hx)
  rw [hsum_dite]
  refine Finset.sum_bij (fun s _ ↦ (s.val.orderEmbOfFin s.prop 0, s.val.orderEmbOfFin s.prop 1))
    (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (s.val.orderEmbOfFin s.prop).strictMono (by decide)⟩)
    (fun s₁ _ s₂ _ heq ↦ Subtype.ext (by
      have h0 : s₁.val.orderEmbOfFin s₁.prop 0 = s₂.val.orderEmbOfFin s₂.prop 0 :=
        congrArg Prod.fst heq
      have h1 : s₁.val.orderEmbOfFin s₁.prop 1 = s₂.val.orderEmbOfFin s₂.prop 1 :=
        congrArg Prod.snd heq
      rw [hs_pair s₁, hs_pair s₂, h0, h1]))
    (fun p hp ↦ by
      have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      refine ⟨⟨{p.1, p.2}, Set.powersetCard.mem_iff.mpr (Finset.card_pair hp'.ne)⟩,
        Finset.mem_univ _, ?_⟩
      have h0 := Finset.orderEmbOfFin_unique (Finset.card_pair hp'.ne)
        (f := ![p.1, p.2]) (fun a ↦ by fin_cases a <;> simp)
        (OrderEmbedding.ofStrictMono ![p.1, p.2]
          (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hp')).strictMono
      exact Prod.ext (congrFun h0 0).symm (congrFun h0 1).symm)
    (fun s _ ↦ by rw [dite_eq_left ((s.val.orderEmbOfFin s.prop).strictMono (by decide))])

private def insertEraseEquiv (n k : ℕ) :
    (Set.powersetCard (Fin n) (k + 1) × Fin (k + 1)) ≃
      Σ I' : Set.powersetCard (Fin n) k, {x : Fin n // x ∉ I'.val} where
  toFun p := ⟨eraseSet p.1 p.2, ⟨p.1.val.orderEmbOfFin p.1.prop p.2, Finset.notMem_erase _ _⟩⟩
  invFun q :=
    let I : Set.powersetCard (Fin n) (k + 1) := ⟨insert q.2.1 q.1.val,
      Set.powersetCard.mem_iff.mpr (by rw [Finset.card_insert_of_notMem q.2.2,
        Set.powersetCard.card_eq q.1])⟩
    (I, (I.val.orderIsoOfFin I.prop).symm ⟨q.2.1, Finset.mem_insert_self q.2.1 q.1.val⟩)
  left_inv p := by
    rcases p with ⟨I, u⟩
    have hmem := Finset.orderEmbOfFin_mem I.val I.prop u
    have hins : insert (I.val.orderEmbOfFin I.prop u) (eraseSet I u).val = I.val :=
      Finset.insert_erase hmem
    have hI : (⟨insert (I.val.orderEmbOfFin I.prop u) (eraseSet I u).val,
        Set.powersetCard.mem_iff.mpr (by rw [hins, Set.powersetCard.card_eq I])⟩ :
        Set.powersetCard (Fin n) (k + 1)) = I := Subtype.ext hins
    refine Prod.ext hI (Fin.ext ?_)
    have hval : ((insert (I.val.orderEmbOfFin I.prop u) (eraseSet I u).val).orderIsoOfFin
        (by rw [hins]; exact I.prop)).symm
          ⟨I.val.orderEmbOfFin I.prop u, Finset.mem_insert_self _ _⟩ =
        (I.val.orderIsoOfFin I.prop).symm ⟨I.val.orderEmbOfFin I.prop u, hmem⟩ := by
      have key : ∀ (S : Finset (Fin n)) (_ : S = I.val) (pf : S.card = k + 1)
          (hx : I.val.orderEmbOfFin I.prop u ∈ S),
          (S.orderIsoOfFin pf).symm ⟨I.val.orderEmbOfFin I.prop u, hx⟩ =
            (I.val.orderIsoOfFin I.prop).symm ⟨I.val.orderEmbOfFin I.prop u, hmem⟩ := by
        rintro S rfl pf hx; rfl
      exact key _ hins _ _
    have hu : (I.val.orderIsoOfFin I.prop).symm ⟨I.val.orderEmbOfFin I.prop u, hmem⟩ = u :=
      (OrderIso.symm_apply_eq _).mpr
        (Subtype.ext (Finset.coe_orderIsoOfFin_apply I.val I.prop u).symm)
    exact congrArg Fin.val (hval.trans hu)
  right_inv q := by
    rcases q with ⟨I', ⟨x, hx⟩⟩
    have hI_card : (insert x I'.val).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hx, Set.powersetCard.card_eq I']
    let u : Fin (k + 1) :=
      ((insert x I'.val).orderIsoOfFin hI_card).symm ⟨x, Finset.mem_insert_self x I'.val⟩
    have hx_eq : (insert x I'.val).orderEmbOfFin hI_card u = x := by
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val (((insert x I'.val).orderIsoOfFin hI_card).apply_symm_apply _)
    have hI'_val :
        (insert x I'.val).erase ((insert x I'.val).orderEmbOfFin hI_card u) = I'.val := by
      rw [hx_eq]; exact Finset.erase_insert hx
    have hI' : (⟨(insert x I'.val).erase ((insert x I'.val).orderEmbOfFin hI_card u),
        Set.powersetCard.mem_iff.mpr (by
          rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ _), hI_card]; simp)⟩ :
        Set.powersetCard (Fin n) k) = I' := Subtype.ext hI'_val
    have hfst : ∀ (z₁ z₂ : Σ S : Set.powersetCard (Fin n) k, {a : Fin n // a ∉ S.val}),
        z₁.1 = z₂.1 → z₁.2.1 = z₂.2.1 → z₁ = z₂ := by
      rintro ⟨S₁, a₁, ha₁⟩ ⟨S₂, a₂, ha₂⟩ rfl ha; dsimp at ha; subst ha; rfl
    exact hfst _ _ hI' hx_eq

private lemma sum_subtype_notMem {α R : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid R]
    (s : Finset α) (f : α → R) :
    (∑ x : {x : α // x ∉ s}, f x.1) = ∑ x : α, if x ∉ s then f x else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun x _ ↦ x.1)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_swap_four {α β γ δ R : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [AddCommMonoid R] (f : α → β → γ → δ → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma minorSumF_allOnes_sub_transpose_eq {k n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin (2 * (k + 1))) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    let hm : Even (2 * (k + 1)) := even_two_mul (k + 1)
    minorSumF B A (allOnesMatrix n n R - Xᵀ) hm =
      minorSumF A B X hm + (-1 : R) ^ k *
        ∑ i : Fin (2 * (k + 1)), ∑ j : Fin (2 * (k + 1)),
          if hij : i < j then
            (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) *
              (B.rowSum i * A.rowSum j - B.rowSum j * A.rowSum i) *
              minorSumF (A.submatrix (erasePairEmb hm hij) id)
                (B.submatrix (erasePairEmb hm hij) id) X (even_two_mul k)
          else 0 := by
  intro hm; rw [minorSumF_two_mul B A (allOnesMatrix n n R - Xᵀ)]
  let term (I : Set.powersetCard (Fin n) (k + 1)) (u : Fin (k + 1))
      (J : Set.powersetCard (Fin n) (k + 1)) (v : Fin (k + 1)) : R :=
    (X.submatrix ((eraseSet J v).val.orderEmbOfFin (eraseSet J v).prop)
        ((eraseSet I u).val.orderEmbOfFin (eraseSet I u).prop)).det *
      (prependTwoCols (by omega : 2 + (k + k) = 2 * (k + 1))
        (fun i ↦ B i (I.val.orderEmbOfFin I.prop u))
        (fun i ↦ A i (J.val.orderEmbOfFin J.prop v))
        (subCols A (eraseSet J v)) (subCols B (eraseSet I u))).det
  have hterm_split (I J : Set.powersetCard (Fin n) (k + 1)) :
      ((allOnesMatrix n n R - Xᵀ).submatrix (I.val.orderEmbOfFin I.prop)
          (J.val.orderEmbOfFin J.prop)).det *
          (colConcat B A I J (two_mul (k + 1)).symm).det =
        (X.submatrix (J.val.orderEmbOfFin J.prop) (I.val.orderEmbOfFin I.prop)).det *
            (colConcat A B J I (two_mul (k + 1)).symm).det +
          ∑ u : Fin (k + 1), ∑ v : Fin (k + 1), (-1 : R) ^ k * term I u J v := by
    have hsub_mat : (allOnesMatrix n n R - Xᵀ).submatrix (I.val.orderEmbOfFin I.prop)
        (J.val.orderEmbOfFin J.prop) = allOnesMatrix (k + 1) (k + 1) R -
          Xᵀ.submatrix (I.val.orderEmbOfFin I.prop) (J.val.orderEmbOfFin J.prop) := by
      ext r c; simp
    rw [hsub_mat, det_allOnesMatrix_sub, add_mul]; congr 1
    · have hXtr : (Xᵀ.submatrix (I.val.orderEmbOfFin I.prop) (J.val.orderEmbOfFin J.prop)).det =
          (X.submatrix (J.val.orderEmbOfFin J.prop) (I.val.orderEmbOfFin I.prop)).det := by
        rw [← det_transpose]; rfl
      rw [hXtr, det_colConcat_swap A B I J (two_mul (k + 1)).symm]
      have hpow : (-1 : R) ^ (k + 1) * (-1 : R) ^ ((k + 1) * (k + 1)) = 1 := by
        rw [← pow_add, show (k + 1) + (k + 1) * (k + 1) = (k + 1) * (k + 2) by ring]
        exact (Nat.even_mul_succ_self (k + 1)).neg_one_pow
      rw [mul_assoc _ _ ((_ : R) * _), mul_left_comm _ ((-1 : R) ^ ((k + 1) * (k + 1))) _,
        ← mul_assoc ((-1 : R) ^ (k + 1)) _ _, hpow, one_mul]
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hX_uv : ((Xᵀ.submatrix (I.val.orderEmbOfFin I.prop)
          (J.val.orderEmbOfFin J.prop)).submatrix u.succAbove v.succAbove).det =
          (X.submatrix ((eraseSet J v).val.orderEmbOfFin (eraseSet J v).prop)
            ((eraseSet I u).val.orderEmbOfFin (eraseSet I u).prop)).det := by
        rw [← det_transpose]; congr 1; ext a b
        rw [transpose_apply, submatrix_apply, submatrix_apply, transpose_apply, submatrix_apply,
          orderEmb_eraseSet, orderEmb_eraseSet]
      rw [hX_uv, det_colConcat_prependTwoCols A B I J u v]
      have hpow : (-1 : R) ^ (k + (u : ℕ) + (v : ℕ)) * (-1 : R) ^ ((u : ℕ) + (v : ℕ)) =
          (-1 : R) ^ k := by
        rw [← pow_add,
          show k + (u : ℕ) + (v : ℕ) + ((u : ℕ) + (v : ℕ)) = k + 2 * ((u : ℕ) + (v : ℕ)) by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      dsimp only [term]
      rw [mul_assoc _ _ ((_ : R) * _), mul_left_comm _ ((-1 : R) ^ ((u : ℕ) + (v : ℕ))) _,
        ← mul_assoc ((-1 : R) ^ (k + (u : ℕ) + (v : ℕ))) _ _, hpow]
  simp_rw [hterm_split, Finset.sum_add_distrib]; congr 1
  · rw [Finset.sum_comm]; exact (minorSumF_two_mul A B X).symm
  · have hswap1 : (∑ I, ∑ J, ∑ u, ∑ v, (-1 : R) ^ k * term I u J v) =
        (-1 : R) ^ k * ∑ p : Set.powersetCard (Fin n) (k + 1) × Fin (k + 1),
          ∑ q : Set.powersetCard (Fin n) (k + 1) × Fin (k + 1), term p.1 p.2 q.1 q.2 := by
      simp_rw [← Finset.mul_sum]; congr 1
      calc (∑ I, ∑ J, ∑ u, ∑ v, term I u J v)
          = ∑ I, ∑ u, ∑ J, ∑ v, term I u J v := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ I, ∑ u, ∑ q : Set.powersetCard (Fin n) (k + 1) × Fin (k + 1), term I u q.1 q.2 :=
              Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun u _ ↦
                (Fintype.sum_prod_type' (fun J v ↦ term I u J v)).symm
        _ = _ := (Fintype.sum_prod_type' _).symm
    rw [hswap1]; congr 1
    rw [← Equiv.sum_comp (insertEraseEquiv n k).symm]; simp_rw [Fintype.sum_sigma]
    have heqv_I : (∑ I' : Set.powersetCard (Fin n) k, ∑ x : {x : Fin n // x ∉ I'.val},
        ∑ q : Set.powersetCard (Fin n) (k + 1) × Fin (k + 1),
          term ((insertEraseEquiv n k).symm ⟨I', x⟩).1
            ((insertEraseEquiv n k).symm ⟨I', x⟩).2 q.1 q.2) =
        ∑ I' : Set.powersetCard (Fin n) k, ∑ x : {x : Fin n // x ∉ I'.val},
          ∑ J' : Set.powersetCard (Fin n) k, ∑ y : {y : Fin n // y ∉ J'.val},
            (X.submatrix (J'.val.orderEmbOfFin J'.prop) (I'.val.orderEmbOfFin I'.prop)).det *
              (prependTwoCols (by omega : 2 + (k + k) = 2 * (k + 1))
                (fun i ↦ B i x.1) (fun i ↦ A i y.1) (subCols A J') (subCols B I')).det := by
      refine Finset.sum_congr rfl fun I' _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      have hI'_eq : eraseSet ((insertEraseEquiv n k).symm ⟨I', x⟩).1
          ((insertEraseEquiv n k).symm ⟨I', x⟩).2 = I' :=
        congrArg Sigma.fst ((insertEraseEquiv n k).apply_symm_apply ⟨I', x⟩)
      have hx_eq : ((insertEraseEquiv n k).symm ⟨I', x⟩).1.val.orderEmbOfFin
          ((insertEraseEquiv n k).symm ⟨I', x⟩).1.prop
          ((insertEraseEquiv n k).symm ⟨I', x⟩).2 = x.1 :=
        congrArg (fun z : Σ S : Set.powersetCard (Fin n) k, {a : Fin n // a ∉ S.val} ↦
          z.2.1) ((insertEraseEquiv n k).apply_symm_apply ⟨I', x⟩)
      rw [← Equiv.sum_comp (insertEraseEquiv n k).symm, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun J' _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hJ'_eq : eraseSet ((insertEraseEquiv n k).symm ⟨J', y⟩).1
          ((insertEraseEquiv n k).symm ⟨J', y⟩).2 = J' :=
        congrArg Sigma.fst ((insertEraseEquiv n k).apply_symm_apply ⟨J', y⟩)
      have hy_eq : ((insertEraseEquiv n k).symm ⟨J', y⟩).1.val.orderEmbOfFin
          ((insertEraseEquiv n k).symm ⟨J', y⟩).1.prop
          ((insertEraseEquiv n k).symm ⟨J', y⟩).2 = y.1 :=
        congrArg (fun z : Σ S : Set.powersetCard (Fin n) k, {a : Fin n // a ∉ S.val} ↦
          z.2.1) ((insertEraseEquiv n k).apply_symm_apply ⟨J', y⟩)
      dsimp only [term]; rw [hI'_eq, hx_eq, hJ'_eq, hy_eq]
    rw [heqv_I]
    have hcollapse : (∑ I' : Set.powersetCard (Fin n) k, ∑ x : {x : Fin n // x ∉ I'.val},
        ∑ J' : Set.powersetCard (Fin n) k, ∑ y : {y : Fin n // y ∉ J'.val},
          (X.submatrix (J'.val.orderEmbOfFin J'.prop) (I'.val.orderEmbOfFin I'.prop)).det *
            (prependTwoCols (by omega : 2 + (k + k) = 2 * (k + 1))
              (fun i ↦ B i x.1) (fun i ↦ A i y.1) (subCols A J') (subCols B I')).det) =
        ∑ I' : Set.powersetCard (Fin n) k, ∑ J' : Set.powersetCard (Fin n) k,
          (X.submatrix (J'.val.orderEmbOfFin J'.prop) (I'.val.orderEmbOfFin I'.prop)).det *
            (prependTwoCols (by omega : 2 + (k + k) = 2 * (k + 1))
              B.rowSum A.rowSum (subCols A J') (subCols B I')).det := by
      refine Finset.sum_congr rfl fun I' _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J' _ ↦ ?_
      rw [det_prependTwoCols_rowSum A B J' I']; simp_rw [← Finset.mul_sum]; congr 1
      rw [sum_subtype_notMem I'.val (f := fun x ↦ ∑ y : {y : Fin n // y ∉ J'.val},
        (prependTwoCols (by omega : 2 + (k + k) = 2 * (k + 1))
          (fun i ↦ B i x) (fun i ↦ A i y.1) (subCols A J') (subCols B I')).det)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∉ I'.val
      · rw [ite_eq_left hx, sum_subtype_notMem J'.val
          (f := fun y ↦ (prependTwoCols (by omega : 2 + (k + k) = 2 * (k + 1))
            (fun i ↦ B i x) (fun i ↦ A i y) (subCols A J') (subCols B I')).det)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∉ J'.val
        · rw [ite_eq_left hy, ite_eq_left ⟨hx, hy⟩]
        · rw [ite_eq_right hy, ite_eq_right (fun h ↦ hy h.2)]
      · rw [ite_eq_right hx]
        exact (Finset.sum_eq_zero fun y _ ↦ ite_eq_right (fun h ↦ hx h.1)).symm
    rw [hcollapse]
    let lapTerm (I' J' : Set.powersetCard (Fin n) k) (i j : Fin (2 * (k + 1))) : R :=
      if hij : i < j then
        (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) *
          (B.rowSum i * A.rowSum j - B.rowSum j * A.rowSum i) *
          ((X.submatrix (J'.val.orderEmbOfFin J'.prop) (I'.val.orderEmbOfFin I'.prop)).det *
            (colConcat (A.submatrix (erasePairEmb hm hij) id)
              (B.submatrix (erasePairEmb hm hij) id) J' I' (two_mul k).symm).det)
      else 0
    have h1 : (∑ I', ∑ J', (X.submatrix (J'.val.orderEmbOfFin J'.prop)
        (I'.val.orderEmbOfFin I'.prop)).det * (prependTwoCols (by omega : 2 + (k + k) = 2 * (k + 1))
          B.rowSum A.rowSum (subCols A J') (subCols B I')).det) =
        ∑ I', ∑ J', ∑ i, ∑ j, lapTerm I' J' i j := by
      refine Finset.sum_congr rfl fun I' _ ↦ Finset.sum_congr rfl fun J' _ ↦ ?_
      rw [det_prependTwoCols_colConcat hm A B B.rowSum A.rowSum J' I', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [lapTerm]; split_ifs <;> ring
    rw [h1, sum_swap_four]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [lapTerm, dite_eq_left hij, ← Finset.mul_sum]; congr 1
      exact (minorSumF_two_mul (A.submatrix (erasePairEmb hm hij) id)
        (B.submatrix (erasePairEmb hm hij) id) X).symm
    · simp [lapTerm, dite_eq_right hij]

/-- **Even-size determinantal minor-sum factorization**:
for every even `m : ℕ`, arbitrary `n : ℕ`, matrices `A, B : Matrix (Fin m) (Fin n) R`, and
`X : Matrix (Fin n) (Fin n) R` over any commutative ring `R`,
`(A * X * Bᵀ + B * (allOnesMatrix n n R - Xᵀ) * Aᵀ).det =`
`minorSumF A B X hm * minorSumF B A (allOnesMatrix n n R - Xᵀ) hm`. -/
theorem det_add_allOnes_sub_transpose_of_even {m n : ℕ} {R : Type*} [CommRing R] (hm : Even m)
    (A B : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    (A * X * Bᵀ + B * (allOnesMatrix n n R - Xᵀ) * Aᵀ).det =
      minorSumF A B X hm * minorSumF B A (allOnesMatrix n n R - Xᵀ) hm := by
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hm; subst hk
  cases k with
  | zero =>
    have : IsEmpty (Fin (2 * 0)) := ⟨fun i ↦ Fin.elim0 i⟩
    have hm0 (A₀ B₀ : Matrix (Fin (2 * 0)) (Fin n) R) (X₀ : Matrix (Fin n) (Fin n) R) :
        minorSumF A₀ B₀ X₀ (even_two_mul 0) = 1 := by
      rw [minorSumF_two_mul]
      have huniq : Unique (Set.powersetCard (Fin n) 0) :=
        ⟨⟨⟨∅, by simp⟩⟩, fun s ↦ Subtype.ext (Finset.card_eq_zero.mp (Set.powersetCard.card_eq s))⟩
      rw [Finset.sum_eq_single default _ (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single default _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · simp
      · intro J _ hJ; exact absurd (Subsingleton.elim J default) hJ
      · intro I _ hI; exact absurd (Subsingleton.elim I default) hI
    rw [det_isEmpty, hm0 A B X, hm0 B A (allOnesMatrix n n R - Xᵀ), one_mul]
  | succ k =>
    let Y := A * X * Bᵀ - B * Xᵀ * Aᵀ
    have hY : Y.IsAlternating := isAlternating_mul_sub_mul_transpose A B X
    have hdecomp : A * X * Bᵀ + B * (allOnesMatrix n n R - Xᵀ) * Aᵀ =
        Y + vecMulVec B.rowSum A.rowSum := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← add_sub_assoc, add_sub_right_comm,
        mul_allOnesMatrix_mul_transpose]
    rw [hdecomp, det_add_vecMulVec_of_even hm hY B.rowSum A.rowSum]
    have hpfY : evenPfaffian hm Y = (-1 : R) ^ (k + 1).choose 2 * minorSumF A B X hm := by
      have h := evenPfaffian_mul_sub_mul_transpose hm A B X
      rwa [show (2 * (k + 1)) / 2 = k + 1 by omega] at h
    have hsub_pf (i j : Fin (2 * (k + 1))) (hij : i < j) :
        Y.principalSubPfaffian ((EvenFinset.univEven hm).erasePair (EvenFinset.mem_univEven hm i)
          (EvenFinset.mem_univEven hm j) hij.ne) = (-1 : R) ^ k.choose 2 *
            minorSumF (A.submatrix (erasePairEmb hm hij) id)
              (B.submatrix (erasePairEmb hm hij) id) X (even_two_mul k) := by
      let S := (EvenFinset.univEven hm).erasePair (EvenFinset.mem_univEven hm i)
        (EvenFinset.mem_univEven hm j) hij.ne
      have hcard : S.1.card = 2 * k := by
        rw [EvenFinset.card_erasePair, EvenFinset.val_univEven, Finset.card_univ, Fintype.card_fin]
        omega
      have hpf : Y.principalSubPfaffian S = evenPfaffian (even_two_mul k)
          (Y.submatrix (erasePairEmb hm hij) (erasePairEmb hm hij)) := by
        rw [principalSubPfaffian_eq_of_strictMono Y S (erasePairEmb hm hij).strictMono
            (fun r ↦ Finset.orderEmbOfFin_mem S.1 hcard r) hcard, evenPfaffian_eq_pfaffian]
      have hmat : Y.submatrix (erasePairEmb hm hij) (erasePairEmb hm hij) =
          (A.submatrix (erasePairEmb hm hij) id) * X * (B.submatrix (erasePairEmb hm hij) id)ᵀ -
            (B.submatrix (erasePairEmb hm hij) id) * Xᵀ *
              (A.submatrix (erasePairEmb hm hij) id)ᵀ := by
        ext r c; simp [Y, submatrix_apply, Matrix.mul_apply, transpose_apply]
      rw [hpf, hmat, evenPfaffian_mul_sub_mul_transpose (even_two_mul k),
        show (2 * k) / 2 = k by omega]
    have hsign_k : (-1 : R) ^ k.choose 2 = (-1 : R) ^ (k + 1).choose 2 * (-1 : R) ^ k := by
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, add_comm k (k.choose 2), pow_add,
        mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    have hsum_eq : (∑ i : Fin (2 * (k + 1)), ∑ j : Fin (2 * (k + 1)),
        if hij : i < j then (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) *
          (B.rowSum i * A.rowSum j - B.rowSum j * A.rowSum i) *
          Y.principalSubPfaffian ((EvenFinset.univEven hm).erasePair
            (EvenFinset.mem_univEven hm i) (EvenFinset.mem_univEven hm j) hij.ne) else 0) =
        (-1 : R) ^ (k + 1).choose 2 * ((-1 : R) ^ k *
          ∑ i : Fin (2 * (k + 1)), ∑ j : Fin (2 * (k + 1)),
            if hij : i < j then (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) *
              (B.rowSum i * A.rowSum j - B.rowSum j * A.rowSum i) *
              minorSumF (A.submatrix (erasePairEmb hm hij) id)
                (B.submatrix (erasePairEmb hm hij) id) X (even_two_mul k) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · rw [hsub_pf i j hij, hsign_k]; ring
      · simp
    rw [hpfY, hsum_eq, ← mul_add, ← minorSumF_allOnes_sub_transpose_eq A B X]
    have hsq : (-1 : R) ^ (k + 1).choose 2 * (-1 : R) ^ (k + 1).choose 2 = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc ((-1 : R) ^ (k + 1).choose 2 * minorSumF A B X hm) *
          ((-1 : R) ^ (k + 1).choose 2 * minorSumF B A (allOnesMatrix n n R - Xᵀ) hm)
        = ((-1 : R) ^ (k + 1).choose 2 * (-1 : R) ^ (k + 1).choose 2) *
            (minorSumF A B X hm * minorSumF B A (allOnesMatrix n n R - Xᵀ) hm) := by ring
      _ = minorSumF A B X hm * minorSumF B A (allOnesMatrix n n R - Xᵀ) hm := by rw [hsq, one_mul]

end EvenMain1

/-! ### 2. Odd-Size Factorization (Theorem 3, Odd Case) -/

section OddMain1

/-- **Odd-size determinantal minor-sum factorization (signed transpose form)**:
for every odd `m : ℕ`, arbitrary `n : ℕ`, matrices `A, B : Matrix (Fin m) (Fin n) R`, and
`X : Matrix (Fin n) (Fin n) R` over any commutative ring `R`,
`(A * X * Bᵀ + B * (allOnesMatrix n n R - Xᵀ) * Aᵀ).det =`
`(-1 : R) ^ ((m - 1) / 2) * (minorSumG A B X hm * minorSumG B A Xᵀ hm)`. -/
theorem det_add_allOnes_sub_transpose_of_odd_eq {m n : ℕ} {R : Type*} [CommRing R] (hm : Odd m)
    (A B : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    (A * X * Bᵀ + B * (allOnesMatrix n n R - Xᵀ) * Aᵀ).det =
      (-1 : R) ^ ((m - 1) / 2) * (minorSumG A B X hm * minorSumG B A Xᵀ hm) := by
  let Y := A * X * Bᵀ - B * Xᵀ * Aᵀ
  have hY : Y.IsAlternating := isAlternating_mul_sub_mul_transpose A B X
  have hdecomp : A * X * Bᵀ + B * (allOnesMatrix n n R - Xᵀ) * Aᵀ =
      Y + vecMulVec B.rowSum A.rowSum := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← add_sub_assoc, add_sub_right_comm,
      mul_allOnesMatrix_mul_transpose]
  rw [hdecomp, det_add_vecMulVec_of_odd hm hY B.rowSum A.rowSum, mul_comm]
  have hA := sum_rowSum_mul_principalSubPfaffian_eraseSingle hm A B X
  have hB_neg : (∑ i : Fin m, (-1 : R) ^ (i : ℕ) * B.rowSum i *
      (-Y).principalSubPfaffian (EvenFinset.eraseSingle hm i)) =
      (-1 : R) ^ ((m - 1) / 2).choose 2 * minorSumG B A Xᵀ hm := by
    rw [show -Y = B * Xᵀ * Aᵀ - A * (Xᵀ)ᵀ * Bᵀ by simp [Y, neg_sub]]
    exact sum_rowSum_mul_principalSubPfaffian_eraseSingle hm B A Xᵀ
  have hsub_neg (i : Fin m) : (-Y).principalSubPfaffian (EvenFinset.eraseSingle hm i) =
      (-1 : R) ^ ((m - 1) / 2) * Y.principalSubPfaffian (EvenFinset.eraseSingle hm i) := by
    let S := EvenFinset.eraseSingle hm i
    have hcard : S.1.card / 2 = (m - 1) / 2 := by rw [EvenFinset.card_eraseSingle]
    rw [principalSubPfaffian_def, principalSubPfaffian_def,
      ← evenPfaffian_eq_pfaffian (even_two_mul (S.1.card / 2)),
      ← evenPfaffian_eq_pfaffian (even_two_mul (S.1.card / 2)),
      show (-Y).submatrix S.orderEmb S.orderEmb = -(Y.submatrix S.orderEmb S.orderEmb) from rfl,
      evenPfaffian_neg, show (2 * (S.1.card / 2)) / 2 = (m - 1) / 2 by omega]
  have hB : (∑ i : Fin m, (-1 : R) ^ (i : ℕ) * B.rowSum i *
      Y.principalSubPfaffian (EvenFinset.eraseSingle hm i)) =
      (-1 : R) ^ ((m - 1) / 2) * (-1 : R) ^ ((m - 1) / 2).choose 2 * minorSumG B A Xᵀ hm := by
    have hsq : (-1 : R) ^ ((m - 1) / 2) * (-1 : R) ^ ((m - 1) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have h1 : (∑ i : Fin m, (-1 : R) ^ (i : ℕ) * B.rowSum i *
        Y.principalSubPfaffian (EvenFinset.eraseSingle hm i)) =
        (-1 : R) ^ ((m - 1) / 2) * ∑ i : Fin m, (-1 : R) ^ (i : ℕ) * B.rowSum i *
          (-Y).principalSubPfaffian (EvenFinset.eraseSingle hm i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsub_neg i]
      calc (-1 : R) ^ (i : ℕ) * B.rowSum i * Y.principalSubPfaffian (EvenFinset.eraseSingle hm i)
          = ((-1 : R) ^ ((m - 1) / 2) * (-1 : R) ^ ((m - 1) / 2)) *
              ((-1 : R) ^ (i : ℕ) * B.rowSum i *
                Y.principalSubPfaffian (EvenFinset.eraseSingle hm i)) := by rw [hsq, one_mul]
        _ = _ := by ring
    rw [h1, hB_neg]; ring
  rw [hA, hB]
  have hsq : (-1 : R) ^ ((m - 1) / 2).choose 2 * (-1 : R) ^ ((m - 1) / 2).choose 2 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc ((-1 : R) ^ ((m - 1) / 2).choose 2 * minorSumG A B X hm) *
        ((-1 : R) ^ ((m - 1) / 2) * (-1 : R) ^ ((m - 1) / 2).choose 2 * minorSumG B A Xᵀ hm)
      = (-1 : R) ^ ((m - 1) / 2) *
          ((-1 : R) ^ ((m - 1) / 2).choose 2 * (-1 : R) ^ ((m - 1) / 2).choose 2) *
          (minorSumG A B X hm * minorSumG B A Xᵀ hm) := by ring
    _ = (-1 : R) ^ ((m - 1) / 2) * (minorSumG A B X hm * minorSumG B A Xᵀ hm) := by
        rw [hsq, mul_one]

/-- **Odd-size determinantal minor-sum factorization (complement form)**:
for every odd `m : ℕ`, arbitrary `n : ℕ`, matrices `A, B : Matrix (Fin m) (Fin n) R`, and
`X : Matrix (Fin n) (Fin n) R` over any commutative ring `R`,
`(A * X * Bᵀ + B * (allOnesMatrix n n R - Xᵀ) * Aᵀ).det =`
`minorSumG A B X hm * minorSumG B A (allOnesMatrix n n R - Xᵀ) hm`. -/
theorem det_add_allOnes_sub_transpose_of_odd {m n : ℕ} {R : Type*} [CommRing R] (hm : Odd m)
    (A B : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    (A * X * Bᵀ + B * (allOnesMatrix n n R - Xᵀ) * Aᵀ).det =
      minorSumG A B X hm * minorSumG B A (allOnesMatrix n n R - Xᵀ) hm := by
  rw [det_add_allOnes_sub_transpose_of_odd_eq hm A B X,
    minorSumG_allOnes_sub_transpose B A X hm]; ring

end OddMain1

/-! ### 3. Symmetric Specialization (Corollary 12) and Convex-Combination Interpolation -/

section Cor7AndAB4

/-- **Symmetric all-ones determinant invariance**: for any even `m : ℕ`,
`(A * (X + allOnesMatrix n n R - Xᵀ) * Aᵀ).det = (A * (X - Xᵀ) * Aᵀ).det`. -/
theorem det_mul_add_allOnes_sub_transpose_eq_det_sub {m n : ℕ} {R : Type*} [CommRing R]
    (hm : Even m) (A : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    (A * (X + allOnesMatrix n n R - Xᵀ) * Aᵀ).det = (A * (X - Xᵀ) * Aᵀ).det := by
  have hL : A * (X + allOnesMatrix n n R - Xᵀ) * Aᵀ =
      (A * X * Aᵀ - A * Xᵀ * Aᵀ) + vecMulVec A.rowSum A.rowSum := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, add_sub_right_comm,
      mul_allOnesMatrix_mul_transpose]
  rw [hL, Matrix.mul_sub, Matrix.sub_mul]
  exact det_add_vecMulVec_self_eq_det_of_even hm (isAlternating_mul_sub_mul_transpose A A X)
    A.rowSum

/-- **Symmetric skew-part determinant square identity**: for any even `m : ℕ`,
`(A * (X - Xᵀ) * Aᵀ).det = symMinorSumF A X hm ^ 2`. -/
theorem det_mul_sub_transpose_mul_transpose_eq_sq {m n : ℕ} {R : Type*} [CommRing R]
    (hm : Even m) (A : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    (A * (X - Xᵀ) * Aᵀ).det = symMinorSumF A X hm ^ 2 := by
  rw [Matrix.mul_sub, Matrix.sub_mul,
    ← IsAlternating.evenPfaffian_sq_eq_det (isAlternating_mul_sub_mul_transpose A A X) hm,
    evenPfaffian_mul_sub_mul_transpose hm A A X, ← symMinorSumF_def]
  have hsq : (-1 : R) ^ (m / 2).choose 2 * (-1 : R) ^ (m / 2).choose 2 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc ((-1 : R) ^ (m / 2).choose 2 * symMinorSumF A X hm) ^ 2
      = ((-1 : R) ^ (m / 2).choose 2 * (-1 : R) ^ (m / 2).choose 2) * symMinorSumF A X hm ^ 2 := by
          ring
    _ = symMinorSumF A X hm ^ 2 := by rw [hsq, one_mul]

/-- **Symmetric determinantal minor-sum square identity**: for any even `m : ℕ`,
`(A * (X + allOnesMatrix n n R - Xᵀ) * Aᵀ).det = symMinorSumF A X hm ^ 2`. -/
theorem det_mul_add_allOnes_sub_transpose_eq_sq {m n : ℕ} {R : Type*} [CommRing R]
    (hm : Even m) (A : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    (A * (X + allOnesMatrix n n R - Xᵀ) * Aᵀ).det = symMinorSumF A X hm ^ 2 :=
  (det_mul_add_allOnes_sub_transpose_eq_det_sub hm A X).trans
    (det_mul_sub_transpose_mul_transpose_eq_sq hm A X)

/-- Decomposition of the all-ones matrix into `U_n + U_nᵀ + 1`. -/
theorem strictUpperOnes_add_transpose_add_one (n : ℕ) (R : Type*) [Ring R] :
    strictUpperOnes n R + (strictUpperOnes n R)ᵀ + 1 = allOnesMatrix n n R := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji
  · simp [strictUpperOnes_apply, allOnesMatrix_apply, hij, hij.not_gt, hij.ne]
  · simp [strictUpperOnes_apply, allOnesMatrix_apply]
  · simp [strictUpperOnes_apply, allOnesMatrix_apply, hji, hji.not_gt, hji.ne']

/-- Complement identity for the convex-combination matrix
`X = μ • strictUpperOnes n R + (1 - μ) • (strictUpperOnes n R)ᵀ + lam • 1`:
`allOnesMatrix n n R - Xᵀ =`
`μ • strictUpperOnes n R + (1 - μ) • (strictUpperOnes n R)ᵀ + (1 - lam) • 1`. -/
theorem allOnesMatrix_sub_convexComb_strictUpperOnes_transpose (n : ℕ) (R : Type*) [CommRing R]
    (μ lam : R) :
    allOnesMatrix n n R -
        (μ • strictUpperOnes n R + (1 - μ) • (strictUpperOnes n R)ᵀ + lam • 1)ᵀ =
      μ • strictUpperOnes n R + (1 - μ) • (strictUpperOnes n R)ᵀ + (1 - lam) • 1 := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji
  · simp [strictUpperOnes_apply, allOnesMatrix_apply, hij, hij.not_gt, hij.ne]
  · simp [strictUpperOnes_apply, allOnesMatrix_apply]
  · simp [strictUpperOnes_apply, allOnesMatrix_apply, hji, hji.not_gt, hji.ne']

/-- Matrix identity rewriting the strict-upper/lower/diagonal linear combination as
`A * X * Bᵀ + B * (allOnesMatrix n n R - Xᵀ) * Aᵀ` for
`X = μ • strictUpperOnes n R + (1 - μ) • (strictUpperOnes n R)ᵀ + lam • 1`. -/
theorem convexComb_strictUpperOnes_eq {m n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin m) (Fin n) R) (μ lam : R) :
    let U := strictUpperOnes n R
    let X := μ • U + (1 - μ) • Uᵀ + lam • 1
    μ • (A * U * Bᵀ + B * U * Aᵀ) + (1 - μ) • (A * Uᵀ * Bᵀ + B * Uᵀ * Aᵀ) +
        lam • (A * Bᵀ) + (1 - lam) • (B * Aᵀ) =
      A * X * Bᵀ + B * (allOnesMatrix n n R - Xᵀ) * Aᵀ := by
  intro U X; rw [allOnesMatrix_sub_convexComb_strictUpperOnes_transpose]
  simp only [X, U, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_add]; abel

/-- **Convex-combination minor-sum factorization (even `m`)**:
determinant factorization for
`μ • (A * U_n * Bᵀ + B * U_n * Aᵀ) + (1 - μ) • (A * U_nᵀ * Bᵀ + B * U_nᵀ * Aᵀ) +`
`lam • (A * Bᵀ) + (1 - lam) • (B * Aᵀ)`. -/
theorem det_convexComb_strictUpperOnes_of_even {m n : ℕ} {R : Type*} [CommRing R] (hm : Even m)
    (A B : Matrix (Fin m) (Fin n) R) (μ lam : R) :
    let U := strictUpperOnes n R
    (μ • (A * U * Bᵀ + B * U * Aᵀ) + (1 - μ) • (A * Uᵀ * Bᵀ + B * Uᵀ * Aᵀ) +
        lam • (A * Bᵀ) + (1 - lam) • (B * Aᵀ)).det =
      minorSumF A B (μ • U + (1 - μ) • Uᵀ + lam • 1) hm *
        minorSumF B A (μ • U + (1 - μ) • Uᵀ + (1 - lam) • 1) hm := by
  intro U; rw [convexComb_strictUpperOnes_eq A B μ lam, det_add_allOnes_sub_transpose_of_even hm,
    allOnesMatrix_sub_convexComb_strictUpperOnes_transpose]

/-- **Convex-combination minor-sum factorization (odd `m`, complement form)**:
determinant factorization into `minorSumG`. -/
theorem det_convexComb_strictUpperOnes_of_odd {m n : ℕ} {R : Type*} [CommRing R] (hm : Odd m)
    (A B : Matrix (Fin m) (Fin n) R) (μ lam : R) :
    let U := strictUpperOnes n R
    (μ • (A * U * Bᵀ + B * U * Aᵀ) + (1 - μ) • (A * Uᵀ * Bᵀ + B * Uᵀ * Aᵀ) +
        lam • (A * Bᵀ) + (1 - lam) • (B * Aᵀ)).det =
      minorSumG A B (μ • U + (1 - μ) • Uᵀ + lam • 1) hm *
        minorSumG B A (μ • U + (1 - μ) • Uᵀ + (1 - lam) • 1) hm := by
  intro U; rw [convexComb_strictUpperOnes_eq A B μ lam, det_add_allOnes_sub_transpose_of_odd hm,
    allOnesMatrix_sub_convexComb_strictUpperOnes_transpose]

/-- **Convex-combination minor-sum factorization (odd `m`, signed transpose form)**:
determinant factorization into `(-1) ^ ((m - 1) / 2) * (minorSumG A B X * minorSumG B A Xᵀ)`. -/
theorem det_convexComb_strictUpperOnes_of_odd_eq {m n : ℕ} {R : Type*} [CommRing R] (hm : Odd m)
    (A B : Matrix (Fin m) (Fin n) R) (μ lam : R) :
    let U := strictUpperOnes n R
    let X := μ • U + (1 - μ) • Uᵀ + lam • 1
    (μ • (A * U * Bᵀ + B * U * Aᵀ) + (1 - μ) • (A * Uᵀ * Bᵀ + B * Uᵀ * Aᵀ) +
        lam • (A * Bᵀ) + (1 - lam) • (B * Aᵀ)).det =
      (-1 : R) ^ ((m - 1) / 2) * (minorSumG A B X hm * minorSumG B A Xᵀ hm) := by
  intro U X
  rw [convexComb_strictUpperOnes_eq A B μ lam, det_add_allOnes_sub_transpose_of_odd_eq hm]

end Cor7AndAB4

/-! ### 4. Section 4 Reducibility Witness and Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma powersetCard_fin_two_one_univ {k : ℕ} (hk : k = 1) :
    let S₀ : Set.powersetCard (Fin 2) k := ⟨{0}, Set.powersetCard.mem_iff.mpr (by simp [hk])⟩
    let S₁ : Set.powersetCard (Fin 2) k := ⟨{1}, Set.powersetCard.mem_iff.mpr (by simp [hk])⟩
    (Finset.univ : Finset (Set.powersetCard (Fin 2) k)) = {S₀, S₁} := by
  subst hk
  ext S
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (Set.powersetCard.card_eq S)
  fin_cases a
  · exact Or.inl (Subtype.ext ha)
  · exact Or.inr (Subtype.ext ha)

private lemma orderEmb_univ_fin_two {k : ℕ} (hk : k = 2) (s : Finset (Fin 2))
    (hs : s.card = k) (a : Fin k) : s.orderEmbOfFin hs a = ⟨a.1, by omega⟩ := by
  subst hk
  have hlt := (s.orderEmbOfFin hs).strictMono (show (0 : Fin 2) < 1 by decide)
  have hlt' : (s.orderEmbOfFin hs 0 : ℕ) < (s.orderEmbOfFin hs 1 : ℕ) := hlt
  fin_cases a <;> exact Fin.ext (by dsimp; omega)

/-- **Reducibility of the generic minor sum `minorSumF` when `m > n` (`m = 4, n = 2`)**: over any
nontrivial commutative ring `R`, the generic minor sum `minorSumF A_u B_u X_u` equals the product
`X_u.det * AB_u.det` of two non-unit polynomials in disjoint variable sets, is nonzero, and is not
`Irreducible` in `MvPolynomial ((Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2) ⊕ (Fin 2 × Fin 2)) R`, showing
that generic irreducibility of `minorSumF` requires `m ≤ n` whereas
`det_add_allOnes_sub_transpose_of_even` holds unconditionally for all `m, n : ℕ`. -/
theorem not_irreducible_minorSumF_four_two {R : Type*} [CommRing R] [Nontrivial R] :
    let P := MvPolynomial ((Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2) ⊕ (Fin 2 × Fin 2)) R
    let A_u : Matrix (Fin 4) (Fin 2) P := Matrix.of fun i j ↦ MvPolynomial.X (.inl (i, j))
    let B_u : Matrix (Fin 4) (Fin 2) P := Matrix.of fun i j ↦ MvPolynomial.X (.inr (.inl (i, j)))
    let X_u : Matrix (Fin 2) (Fin 2) P := Matrix.of fun i j ↦ MvPolynomial.X (.inr (.inr (i, j)))
    let AB_u : Matrix (Fin 4) (Fin 4) P :=
      Matrix.of fun i c ↦ if hc : c.1 < 2 then A_u i ⟨c.1, hc⟩ else B_u i ⟨c.1 - 2, by omega⟩
    minorSumF A_u B_u X_u (by decide : Even 4) = X_u.det * AB_u.det ∧
      minorSumF A_u B_u X_u (by decide : Even 4) ≠ 0 ∧
      ¬ Irreducible (minorSumF A_u B_u X_u (by decide : Even 4)) := by
  intro P A_u B_u X_u AB_u
  let I₀ : Set.powersetCard (Fin 2) (4 / 2) :=
    ⟨Finset.univ, Set.powersetCard.mem_iff.mpr (by decide)⟩
  have huniq : Unique (Set.powersetCard (Fin 2) (4 / 2)) :=
    ⟨⟨I₀⟩, fun s ↦ Subtype.ext (Finset.eq_univ_of_card s.val (by
      rw [Set.powersetCard.card_eq s, Fintype.card_fin]))⟩
  have hord := orderEmb_univ_fin_two rfl I₀.val I₀.prop
  have hfact : minorSumF A_u B_u X_u (by decide : Even 4) = X_u.det * AB_u.det := by
    rw [minorSumF_def,
      Finset.sum_eq_single I₀ (fun I _ hI ↦ absurd (Subsingleton.elim I I₀) hI)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single I₀ (fun J _ hJ ↦ absurd (Subsingleton.elim J I₀) hJ)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hX : X_u.submatrix (I₀.val.orderEmbOfFin I₀.prop) (I₀.val.orderEmbOfFin I₀.prop) = X_u :=
      by ext i j; simp [hord]
    have hAB : colConcat A_u B_u I₀ I₀ (by decide) = AB_u := by
      ext i c; simp only [colConcat_apply, AB_u, of_apply]; split_ifs with hc <;> simp [hord]
    rw [hX, hAB]
  have hne : minorSumF A_u B_u X_u (by decide : Even 4) ≠ 0 := by
    rw [hfact]
    let v₁ : (Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2) ⊕ (Fin 2 × Fin 2) → R :=
      Sum.elim (fun ij ↦ if ij.1.1 = ij.2.1 then 1 else 0)
        (Sum.elim (fun ij ↦ if ij.1.1 = ij.2.1 + 2 then 1 else 0)
          (fun ij ↦ if ij.1 = ij.2 then 1 else 0))
    have hX1 : X_u.map (MvPolynomial.eval v₁) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X_u, v₁]
    have hAB1 : AB_u.map (MvPolynomial.eval v₁) = 1 := by
      ext i c; fin_cases i <;> fin_cases c <;> simp [AB_u, A_u, B_u, v₁]
    intro h0; have hev := congrArg (MvPolynomial.eval v₁) h0
    rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, hX1, hAB1, det_one, det_one, mul_one, map_zero] at hev
    exact one_ne_zero hev
  have hnot_irr : ¬ Irreducible (minorSumF A_u B_u X_u (by decide : Even 4)) := by
    rw [hfact]; intro hirr
    let z₀ : (Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2) ⊕ (Fin 2 × Fin 2) → R := 0
    rcases hirr.isUnit_or_isUnit rfl with hX | hAB
    · have hu := hX.map (MvPolynomial.eval z₀)
      have hX0 : X_u.map (MvPolynomial.eval z₀) = 0 := by ext i j; simp [X_u, z₀]
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hX0, det_zero (R := R)] at hu
      exact not_isUnit_zero hu
    · have hu := hAB.map (MvPolynomial.eval z₀)
      have hAB0 : AB_u.map (MvPolynomial.eval z₀) = 0 := by
        ext i c; simp only [Matrix.map_apply, AB_u, A_u, B_u, of_apply, Matrix.zero_apply]
        split_ifs <;> simp [z₀]
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hAB0, det_zero (R := R)] at hu
      exact not_isUnit_zero hu
  exact ⟨hfact, hne, hnot_irr⟩

private lemma orderEmb_singleton_fin_two {k : ℕ} (x : Fin 2)
    (s : Finset (Fin 2)) (hs : s.card = k) (hS : s = {x}) (a : Fin k) :
    s.orderEmbOfFin hs a = x :=
  Finset.mem_singleton.mp (hS ▸ Finset.orderEmbOfFin_mem s hs a)

/-- Concrete `m = 2, n = 2` non-vacuity check for `det_add_allOnes_sub_transpose_of_even`:
over any nontrivial commutative ring `R`, both sides evaluate independently to `1 ≠ 0` with
`A ≠ B`. -/
theorem det_add_allOnes_sub_transpose_of_even_nontrivial_fin_two
    {R : Type*} [CommRing R] [Nontrivial R] :
    let hm : Even 2 := even_two
    let A : Matrix (Fin 2) (Fin 2) R := 1
    let B : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = j then 0 else 1
    let X : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    A ≠ B ∧ (A * X * Bᵀ + B * (allOnesMatrix 2 2 R - Xᵀ) * Aᵀ).det = 1 ∧
      minorSumF A B X hm * minorSumF B A (allOnesMatrix 2 2 R - Xᵀ) hm = 1 ∧
      (A * X * Bᵀ + B * (allOnesMatrix 2 2 R - Xᵀ) * Aᵀ).det ≠ 0 := by
  intro hm A B X
  have hAB : A ≠ B := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [A, B] at h00
  have hlhs : (A * X * Bᵀ + B * (allOnesMatrix 2 2 R - Xᵀ) * Aᵀ).det = 1 := by
    have hM : A * X * Bᵀ + B * (allOnesMatrix 2 2 R - Xᵀ) * Aᵀ =
        Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 2 else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, X, Matrix.mul_apply, Fin.sum_univ_two, allOnesMatrix_apply, Function.swap]
      ring
    rw [hM, det_fin_two]; simp
  let S₀ : Set.powersetCard (Fin 2) (2 / 2) := ⟨{0}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let S₁ : Set.powersetCard (Fin 2) (2 / 2) := ⟨{1}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  have hS0 := orderEmb_singleton_fin_two 0 S₀.val S₀.prop rfl
  have hS1 := orderEmb_singleton_fin_two 1 S₁.val S₁.prop rfl
  have huniv1 := powersetCard_fin_two_one_univ (k := 2 / 2) (by decide)
  have hS01 : S₀ ≠ S₁ := fun h ↦ by
    have := congrArg Subtype.val h; simp [S₀, S₁, Finset.ext_iff] at this
  have hF1 : minorSumF A B X hm = 1 := by
    rw [minorSumF_def, huniv1, Finset.sum_pair hS01, Finset.sum_pair hS01, Finset.sum_pair hS01]
    simp [det_unique, det_fin_two, colConcat_apply, hS0, hS1, A, B, X, Matrix.one_apply]
  have hF2 : minorSumF B A (allOnesMatrix 2 2 R - Xᵀ) hm = 1 := by
    rw [minorSumF_def, huniv1, Finset.sum_pair hS01, Finset.sum_pair hS01, Finset.sum_pair hS01]
    simp [det_unique, det_fin_two, colConcat_apply, hS0, hS1, A, B, X, allOnesMatrix_apply,
      Matrix.one_apply, Function.swap]
  refine ⟨hAB, hlhs, by rw [hF1, hF2, one_mul], by rw [hlhs]; exact one_ne_zero⟩

/-- Concrete `m = 4, n = 2` (`m > n`) non-vacuity check for
`det_add_allOnes_sub_transpose_of_even`: over any nontrivial commutative ring `R`, both
sides evaluate independently to `-1 ≠ 0`. -/
theorem det_add_allOnes_sub_transpose_of_even_nontrivial_fin_four_two
    {R : Type*} [CommRing R] [Nontrivial R] :
    let hm : Even 4 := ⟨2, rfl⟩
    let A : Matrix (Fin 4) (Fin 2) R := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let B : Matrix (Fin 4) (Fin 2) R := Matrix.of fun i j ↦ if i.1 = j.1 + 2 then 1 else 0
    let X : Matrix (Fin 2) (Fin 2) R := 1
    (A * X * Bᵀ + B * (allOnesMatrix 2 2 R - Xᵀ) * Aᵀ).det = -1 ∧
      minorSumF A B X hm * minorSumF B A (allOnesMatrix 2 2 R - Xᵀ) hm = -1 ∧
      (A * X * Bᵀ + B * (allOnesMatrix 2 2 R - Xᵀ) * Aᵀ).det ≠ 0 := by
  intro hm A B X
  have hlhs : (A * X * Bᵀ + B * (allOnesMatrix 2 2 R - Xᵀ) * Aᵀ).det = -1 := by
    have hM : A * X * Bᵀ + B * (allOnesMatrix 2 2 R - Xᵀ) * Aᵀ = Matrix.of fun i j : Fin 4 ↦
        if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) then 1 else 0 :=
      by ext i j; fin_cases i <;> fin_cases j <;>
          simp [A, B, X, Matrix.mul_apply, Fin.sum_univ_two, allOnesMatrix_apply]
    rw [hM, det_succ_row_zero, Fin.sum_univ_four]; simp [det_fin_three, Fin.succAbove]
  let I₀ : Set.powersetCard (Fin 2) (4 / 2) :=
    ⟨Finset.univ, Set.powersetCard.mem_iff.mpr (by decide)⟩
  have huniq : Unique (Set.powersetCard (Fin 2) (4 / 2)) := ⟨⟨I₀⟩, fun s ↦ Subtype.ext
    (Finset.eq_univ_of_card s.val (by rw [Set.powersetCard.card_eq s, Fintype.card_fin]))⟩
  have hord := orderEmb_univ_fin_two rfl I₀.val I₀.prop
  have hF1 : minorSumF A B X hm = 1 := by
    rw [minorSumF_def,
      Finset.sum_eq_single I₀ (fun I _ hI ↦ absurd (Subsingleton.elim I I₀) hI)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single I₀ (fun J _ hJ ↦ absurd (Subsingleton.elim J I₀) hJ)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hX1 : X.submatrix (I₀.val.orderEmbOfFin I₀.prop) (I₀.val.orderEmbOfFin I₀.prop) = 1 := by
      ext i j; simp [hord, X, Matrix.one_apply]
    have hC1 : colConcat A B I₀ I₀ (by decide) = 1 := by
      ext i c; fin_cases i <;> fin_cases c <;> simp [colConcat_apply, hord, A, B]
    rw [hX1, hC1, det_one, det_one, mul_one]
  have hF2 : minorSumF B A (allOnesMatrix 2 2 R - Xᵀ) hm = -1 := by
    rw [minorSumF_def,
      Finset.sum_eq_single I₀ (fun I _ hI ↦ absurd (Subsingleton.elim I I₀) hI)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single I₀ (fun J _ hJ ↦ absurd (Subsingleton.elim J I₀) hJ)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hX2 : ((allOnesMatrix 2 2 R - Xᵀ).submatrix (I₀.val.orderEmbOfFin I₀.prop)
        (I₀.val.orderEmbOfFin I₀.prop)).det = -1 := by
      rw [det_fin_two]; simp [hord, X, allOnesMatrix_apply]
    have hC2 : (colConcat B A I₀ I₀ (by decide)).det = 1 := by
      rw [det_succ_row_zero, Fin.sum_univ_four]
      simp [colConcat_apply, hord, A, B, det_fin_three, Fin.succAbove]
    rw [hX2, hC2, mul_one]
  refine ⟨hlhs, by rw [hF1, hF2, one_mul], by rw [hlhs]; exact neg_ne_zero.mpr one_ne_zero⟩

/-- Concrete `m = 3, n = 2` non-vacuity check for `det_add_allOnes_sub_transpose_of_odd`
and `det_add_allOnes_sub_transpose_of_odd_eq`: over any nontrivial commutative ring `R`, all
expressions evaluate independently to `1 ≠ 0`. -/
theorem det_add_allOnes_sub_transpose_of_odd_nontrivial_fin_three
    {R : Type*} [CommRing R] [Nontrivial R] :
    let hm : Odd 3 := ⟨1, rfl⟩
    let A : Matrix (Fin 3) (Fin 2) R := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let B : Matrix (Fin 3) (Fin 2) R := Matrix.of fun i j ↦ if i.1 = j.1 + 1 then 1 else 0
    let X : Matrix (Fin 2) (Fin 2) R := 1
    (A * X * Bᵀ + B * (allOnesMatrix 2 2 R - Xᵀ) * Aᵀ).det = 1 ∧
      minorSumG A B X hm * minorSumG B A (allOnesMatrix 2 2 R - Xᵀ) hm = 1 ∧
      (-1 : R) ^ ((3 - 1) / 2) * (minorSumG A B X hm * minorSumG B A Xᵀ hm) = 1 ∧
      (A * X * Bᵀ + B * (allOnesMatrix 2 2 R - Xᵀ) * Aᵀ).det ≠ 0 := by
  intro hm A B X
  have hlhs : (A * X * Bᵀ + B * (allOnesMatrix 2 2 R - Xᵀ) * Aᵀ).det = 1 := by
    have hM : A * X * Bᵀ + B * (allOnesMatrix 2 2 R - Xᵀ) * Aᵀ = Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0 :=
      by ext i j; fin_cases i <;> fin_cases j <;>
          simp [A, B, X, Matrix.mul_apply, Fin.sum_univ_two, allOnesMatrix_apply]
    rw [hM, det_fin_three]; simp
  let I₀ : Set.powersetCard (Fin 2) ((3 - 1) / 2 + 1) :=
    ⟨Finset.univ, Set.powersetCard.mem_iff.mpr (by decide)⟩
  have huniqI : Unique (Set.powersetCard (Fin 2) ((3 - 1) / 2 + 1)) := ⟨⟨I₀⟩, fun s ↦ Subtype.ext
    (Finset.eq_univ_of_card s.val (by rw [Set.powersetCard.card_eq s, Fintype.card_fin]))⟩
  have hI0 := orderEmb_univ_fin_two rfl I₀.val I₀.prop
  let J₀ : Set.powersetCard (Fin 2) ((3 - 1) / 2) :=
    ⟨{0}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let J₁ : Set.powersetCard (Fin 2) ((3 - 1) / 2) :=
    ⟨{1}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  have hJ0 := orderEmb_singleton_fin_two 0 J₀.val J₀.prop rfl
  have hJ1 := orderEmb_singleton_fin_two 1 J₁.val J₁.prop rfl
  have hunivJ := powersetCard_fin_two_one_univ (k := (3 - 1) / 2) (by decide)
  have hJ01 : J₀ ≠ J₁ := fun h ↦ by
    have := congrArg Subtype.val h; simp [J₀, J₁, Finset.ext_iff] at this
  have hGAB : minorSumG A B X hm = 1 := by
    rw [minorSumG_def, Finset.sum_eq_single I₀ (fun I _ hI ↦ absurd (Subsingleton.elim I I₀) hI)
      (fun h ↦ absurd (Finset.mem_univ _) h), hunivJ, Finset.sum_pair hJ01]
    simp [det_prependOnesCol_eq_sum, Fin.sum_univ_two, det_unique, det_fin_three, colConcat_apply,
      hI0, hJ0, hJ1, A, B, X, Matrix.one_apply]
  have hGBA_tr : minorSumG B A Xᵀ hm = -1 := by
    rw [minorSumG_def, Finset.sum_eq_single I₀ (fun I _ hI ↦ absurd (Subsingleton.elim I I₀) hI)
      (fun h ↦ absurd (Finset.mem_univ _) h), hunivJ, Finset.sum_pair hJ01]
    simp [det_prependOnesCol_eq_sum, Fin.sum_univ_two, det_unique, det_fin_three, colConcat_apply,
      hI0, hJ0, hJ1, A, B, X, Matrix.one_apply]
  have hGBA_c : minorSumG B A (allOnesMatrix 2 2 R - Xᵀ) hm = 1 := by
    rw [minorSumG_def, Finset.sum_eq_single I₀ (fun I _ hI ↦ absurd (Subsingleton.elim I I₀) hI)
      (fun h ↦ absurd (Finset.mem_univ _) h), hunivJ, Finset.sum_pair hJ01]
    simp [det_prependOnesCol_eq_sum, Fin.sum_univ_two, det_unique, det_fin_three, colConcat_apply,
      hI0, hJ0, hJ1, A, B, X, allOnesMatrix_apply, Matrix.one_apply]
  refine ⟨hlhs, by rw [hGAB, hGBA_c, one_mul], by rw [hGAB, hGBA_tr]; simp,
    by rw [hlhs]; exact one_ne_zero⟩

/-- Concrete `m = 2, n = 2` non-vacuity check for `det_mul_add_allOnes_sub_transpose_eq_sq`
and `det_mul_sub_transpose_mul_transpose_eq_sq`: over any nontrivial commutative ring `R`,
all expressions evaluate independently to `1 ≠ 0`. -/
theorem det_mul_add_allOnes_sub_transpose_eq_sq_nontrivial_fin_two
    {R : Type*} [CommRing R] [Nontrivial R] :
    let hm : Even 2 := even_two
    let A : Matrix (Fin 2) (Fin 2) R := 1
    let X : Matrix (Fin 2) (Fin 2) R := strictUpperOnes 2 R
    (A * (X + allOnesMatrix 2 2 R - Xᵀ) * Aᵀ).det = 1 ∧ (A * (X - Xᵀ) * Aᵀ).det = 1 ∧
      symMinorSumF A X hm ^ 2 = 1 ∧ (A * (X + allOnesMatrix 2 2 R - Xᵀ) * Aᵀ).det ≠ 0 := by
  intro hm A X
  have h1 : (A * (X - Xᵀ) * Aᵀ).det = 1 := by
    have hM : A * (X - Xᵀ) * Aᵀ = upperOnesAlt R 2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, X, upperOnesAlt_apply]
    rw [hM, det_fin_two]; simp [upperOnesAlt_apply]
  have h2 : (A * (X + allOnesMatrix 2 2 R - Xᵀ) * Aᵀ).det = 1 := by
    have hM : A * (X + allOnesMatrix 2 2 R - Xᵀ) * Aᵀ =
        Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 2 else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, X, strictUpperOnes_apply, allOnesMatrix_apply]; ring
    rw [hM, det_fin_two]; simp
  let S₀ : Set.powersetCard (Fin 2) (2 / 2) := ⟨{0}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let S₁ : Set.powersetCard (Fin 2) (2 / 2) := ⟨{1}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  have hS0 := orderEmb_singleton_fin_two 0 S₀.val S₀.prop rfl
  have hS1 := orderEmb_singleton_fin_two 1 S₁.val S₁.prop rfl
  have huniv1 := powersetCard_fin_two_one_univ (k := 2 / 2) (by decide)
  have hS01 : S₀ ≠ S₁ := fun h ↦ by
    have := congrArg Subtype.val h; simp [S₀, S₁, Finset.ext_iff] at this
  have h3 : symMinorSumF A X hm ^ 2 = 1 := by
    rw [symMinorSumF_def, minorSumF_def, huniv1, Finset.sum_pair hS01, Finset.sum_pair hS01,
      Finset.sum_pair hS01]
    simp [det_unique, det_fin_two, colConcat_apply, hS0, hS1, A, X, strictUpperOnes_apply,
      Matrix.one_apply]
  refine ⟨h2, h1, h3, by rw [h2]; exact one_ne_zero⟩

end Witnesses

end Papers.arxiv_2603_21021
