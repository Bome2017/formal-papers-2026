module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Augusto Ferrante, "On the Positivity of a Class of Cauchy-Like Matrices",
arXiv:2606.11100 (v1), https://arxiv.org/abs/2606.11100. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_11100.AugmentedMatrix

import Mathlib.Analysis.Matrix.Order

/-!
# Main Theorem: Positive Semidefiniteness of Dual Cauchy-Like Matrices (Theorem 1.1)

This module proves the main theorem (Section 1 / Theorem 1.1) and the `l = n` partial result
(Section 3.1) of Augusto Ferrante's *On the Positivity of a Class of Cauchy-Like Matrices*
(`arXiv:2606.11100v1`):

1. **Section 3.1 partial result**: `B_n^{(r)}(x)` is positive semidefinite for all positive
   pairwise distinct nodes `x : Fin n → ℝ` and all `r : ℕ`
   (`Papers.arxiv_2606_11100.cauchyLikeAuxB_posSemidef`).
2. **Main theorem (Theorem 1.1)**: for `1 ≤ k, l ≤ n` and positive pairwise distinct nodes
   `λ : Fin n → ℝ` (and in particular for strictly increasing positive nodes
   `0 < λ_1 < λ_2 < ... < λ_n`), the Cauchy-like matrix
   `C_{ij} = (r_i(k, l) + r_j(k, l)) / (λ_i + λ_j)` is positive semidefinite
   (`Papers.arxiv_2606_11100.cauchyLike_posSemidef`,
   `Papers.arxiv_2606_11100.cauchyLike_posSemidef_of_strictMono`).
3. **Intended-domain witnesses and sharpness**: active `Fin 3` positive semidefiniteness, a
   singular `Fin 2` instance proving `C` need not be strictly positive definite, and a `Fin 2`
   counterexample showing node positivity cannot be dropped.

## Main declarations

* `Papers.arxiv_2606_11100.cauchyLikeAuxB_posSemidef`
* `Papers.arxiv_2606_11100.cauchyLike_posSemidef`
* `Papers.arxiv_2606_11100.cauchyLike_posSemidef_of_strictMono`
* `Papers.arxiv_2606_11100.cauchyLike_finThree_posSemidef`
* `Papers.arxiv_2606_11100.exists_cauchyLike_posSemidef_not_posDef_finTwo`
* `Papers.arxiv_2606_11100.exists_cauchyLike_not_posSemidef_finTwo`

## Source correspondence

* `Cauchy-like-matrices.tex` (`arXiv:2606.11100v1`):
  - Section 1, Theorem 1.1: `Papers.arxiv_2606_11100.cauchyLike_posSemidef_of_strictMono`,
    `Papers.arxiv_2606_11100.cauchyLike_posSemidef`
  - Section 3.1 (`B_n^{(r)}(x) ≽ 0`): `Papers.arxiv_2606_11100.cauchyLikeAuxB_posSemidef`
-/

@[expose] public section

namespace Papers.arxiv_2606_11100

open Matrix

/-! ### 1. Positive semidefiniteness of `B_n^{(r)}(x)` and Theorem 1.1 -/

section MainResults

/-- Positive semidefiniteness of `B_n^{(r)}(x)`: for positive pairwise distinct nodes
`x : Fin n → ℝ` and every `r : ℕ`, the auxiliary matrix `B_n^{(r)}(x)` is positive semidefinite. -/
theorem cauchyLikeAuxB_posSemidef {n : ℕ} {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_inj : Function.Injective x) (r : ℕ) :
    (cauchyLikeAuxB x r).PosSemidef := by
  cases n with
  | zero =>
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ by simp [Subsingleton.elim v 0]⟩
    ext i
    exact Fin.elim0 i
  | succ m =>
    have hA := cauchyLikeAuxA_posSemidef hx_pos hx_inj r m
    have hcongr := cauchyLikeAuxA_last_eq_congruence hx_pos r
    rw [Nat.succ_sub_one] at hcongr
    rw [hcongr] at hA
    have he_pos : 0 < esymmNodes x (m + 1) :=
      esymmNodes_pos hx_pos (by rw [Fintype.card_fin])
    have hinv_congr :
        (diagonal (fun i : Fin (m + 1) ↦ (x i)⁻¹) * cauchyLikeAuxB x r *
          diagonal (fun i : Fin (m + 1) ↦ (x i)⁻¹)).PosSemidef := by
      have hsmul := hA.smul (inv_pos.mpr he_pos).le
      rwa [smul_smul, inv_mul_cancel₀ he_pos.ne', one_smul] at hsmul
    let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := diagonal (fun i ↦ (x i)⁻¹)
    have hD_unit : IsUnit D := by
      rw [isUnit_iff_isUnit_det, det_diagonal]
      exact isUnit_iff_ne_zero.mpr <|
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hx_pos i).ne'
    have hD_star : star D = D := by
      ext i j
      by_cases hij : i = j
      · subst hij; rfl
      · simp [D, hij, Ne.symm hij]
    have hconj : (D * cauchyLikeAuxB x r * star D).PosSemidef := by
      rw [hD_star]
      exact hinv_congr
    exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hD_unit
      (x := cauchyLikeAuxB x r)).mp hconj

/-- Positive semidefiniteness of `C_{ij} = (r_i(k, l) + r_j(k, l)) / (λ_i + λ_j)` for any
positive pairwise distinct nodes `λ : Fin n → ℝ` and `1 ≤ k, l ≤ n`. -/
theorem cauchyLike_posSemidef {n : ℕ} {lam : Fin n → ℝ} (hpos : ∀ i, 0 < lam i)
    (hinj : Function.Injective lam) {k l : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n)
    (hl1 : 1 ≤ l) (hl2 : l ≤ n) :
    (cauchyLike lam k l).PosSemidef := by
  rw [cauchyLike_posSemidef_iff hpos hk1 hk2 hl1 hl2]
  exact cauchyLikeAuxA_posSemidef (recipNodes_pos hpos) (recipNodes_injective hinj)
    (k - 1) (l - 1)

/-- Positive semidefiniteness of `C_{ij} = (r_i(k, l) + r_j(k, l)) / (λ_i + λ_j)` for strictly
increasing positive nodes `0 < λ_1 < ... < λ_n` and `1 ≤ k, l ≤ n`. -/
theorem cauchyLike_posSemidef_of_strictMono {n : ℕ} {lam : Fin n → ℝ} (hpos : ∀ i, 0 < lam i)
    (hmono : StrictMono lam) {k l : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n)
    (hl1 : 1 ≤ l) (hl2 : l ≤ n) :
    (cauchyLike lam k l).PosSemidef :=
  cauchyLike_posSemidef hpos hmono.injective hk1 hk2 hl1 hl2

end MainResults

/-! ### 2. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active `Fin 3` witness: for `λ = ![1, 2, 3]` and all `1 ≤ k, l ≤ 3`, the Cauchy-like matrix
`cauchyLike ![1, 2, 3] k l` is positive semidefinite. -/
theorem cauchyLike_finThree_posSemidef {k l : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 3)
    (hl1 : 1 ≤ l) (hl2 : l ≤ 3) :
    (cauchyLike ![(1 : ℝ), 2, 3] k l).PosSemidef :=
  cauchyLike_posSemidef_of_strictMono
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num)
    hk1 hk2 hl1 hl2

/-- Strict semidefiniteness witness: `cauchyLike ![1, 2] 1 2` is positive semidefinite but not
positive definite (its matrix `[[2, 1], [1, 1/2]]` is annihilated by `![1, -2]`). -/
theorem exists_cauchyLike_posSemidef_not_posDef_finTwo :
    (cauchyLike ![(1 : ℝ), 2] 1 2).PosSemidef ∧
      ¬ (cauchyLike ![(1 : ℝ), 2] 1 2).PosDef := by
  let lam : Fin 2 → ℝ := ![1, 2]
  have hpsd : (cauchyLike lam 1 2).PosSemidef :=
    cauchyLike_posSemidef_of_strictMono
      (fun i ↦ by fin_cases i <;> norm_num [lam])
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [lam])
      le_rfl (by omega) (by omega) le_rfl
  refine ⟨hpsd, fun hpd ↦ ?_⟩
  let v : Fin 2 → ℝ := ![1, -2]
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [v] at this
  have hpos := hpd.dotProduct_mulVec_pos hv_ne
  have he0_1 : esymmNodesExcept lam 0 1 = 2 := by
    rw [esymmNodesExcept_eq_sum_powersetCard,
      show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.powersetCard_one]
    simp [lam]
  have he1_1 : esymmNodesExcept lam 1 1 = 1 := by
    rw [esymmNodesExcept_eq_sum_powersetCard,
      show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.powersetCard_one]
    simp [lam]
  have hw0 : cauchyLikeWeight lam 1 2 0 = 2 := by
    rw [cauchyLikeWeight_def, Fintype.card_fin]
    simp [esymmNodesExcept_zero, he0_1]
  have hw1 : cauchyLikeWeight lam 1 2 1 = 1 := by
    rw [cauchyLikeWeight_def, Fintype.card_fin]
    simp [esymmNodesExcept_zero, he1_1]
  have hzero : star v ⬝ᵥ cauchyLike lam 1 2 *ᵥ v = 0 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
      cauchyLike_apply, hw0, hw1, v, lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  linarith

/-- Sharpness witness for node positivity: `cauchyLike ![-1, 2] 1 1` fails to be positive
semidefinite because its `(0, 0)` diagonal entry equals `-1`. -/
theorem exists_cauchyLike_not_posSemidef_finTwo :
    ¬ (cauchyLike ![(-1 : ℝ), 2] 1 1).PosSemidef := by
  intro hpsd
  have hdiag := hpsd.diag_nonneg (i := 0)
  have he0 : esymmNodesExcept ![(-1 : ℝ), 2] 0 (Fintype.card (Fin 2) - 1) = 2 := by
    rw [esymmNodesExcept_eq_sum_powersetCard, Fintype.card_fin,
      show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.powersetCard_one]
    simp
  have hw0 : cauchyLikeWeight ![(-1 : ℝ), 2] 1 1 0 = 1 := by
    rw [cauchyLikeWeight_def, he0, div_self (by norm_num)]
  rw [cauchyLike_apply, hw0] at hdiag
  norm_num at hdiag

end Witnesses

end Papers.arxiv_2606_11100
