module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francis Brown, "Multivariable Vandermonde
   determinants, amalgams of matrices and Specht modules", arXiv:2604.20390v1,
   https://arxiv.org/abs/2604.20390v1, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.040.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.PiLex
public import Papers.arxiv_2604_20390.Vandermonde

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete Vandermonde Examples, Conic Formulas, Row-Sum Order, and DegLex Counterexample

Formalization of all concrete determinant examples and auxiliary remarks from Francis Brown,
*Multivariable Vandermonde determinants, amalgams of matrices and Specht modules*
(`arXiv:2604.20390v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 2.1--2.2 (Examples 2.2 and 2.4): `mvVandermonde_two_two_eq`,
  `det_mvVandermonde_two_two`, `det_mvVandermonde_two_two_symmetric`,
  `det_mvVandermonde_two_two_symmetric_div`.
* Section 2.3 (Example 2.6): `det_mvVandermonde_three_two_symmetric`,
  `det_mvVandermonde_three_two_symmetric_div`, `det_mvVandermonde_three_three_symmetric`,
  `det_mvVandermonde_three_three_symmetric_div`.
* Section 4 (Example 4.2): `mvVandermonde_three_two_eq`, `det_mvVandermonde_three_two`,
  `det_mvVandermonde_three_two_factorizes`, `det_mvVandermonde_three_two_eq_zero_of_aligned`.
* Sections 2.4 and 5 (Examples 2.10, 2.11, and 5.2): `conicDet`, `pascal_separate_det`,
  `conicDet_origin_eq_neg_det_five`, `pascal_conic_origin_det`, `pascal_collinear_det`.
* Section 3.4 (Remark 3.4): `rectRowSum`, `strictMono_rectRowSum`,
  `rectRowSum_lex_lt_of_fayersNumber_ne_zero`.
* Graded-lexicographic vs. colex/amalgam column-ordering counterexample (Section 2.1 vs.
  Lemma 4.1 and Theorems 2.3 and 2.5): `errata_degLex_amalgam_counterexample`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2604_20390

open TauCeti YoungDiagram

/-! ### 1. General Two-Variable Symmetric Specialization Helper -/

private lemma det_vandermonde_two {R : Type*} [CommRing R] (a b : R) :
    (Matrix.vandermonde ![a, b]).det = b - a := by
  rw [Matrix.det_vandermonde, Fin.prod_univ_two]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp [h0, h1]

private lemma det_vandermonde_three {R : Type*} [CommRing R] (a b c : R) :
    (Matrix.vandermonde ![a, b, c]).det = (c - a) * (c - b) * (b - a) := by
  rw [Matrix.det_vandermonde, Fin.prod_univ_three]
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  simp only [h0, h1, h2, Finset.prod_insert, Finset.mem_singleton, Finset.prod_singleton,
    Finset.prod_empty, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.reduceEq, not_false_eq_true, mul_one]
  ring

private lemma fin_append_singleton (m n : ℕ) :
    Fin.append (![m] : Fin 1 → ℕ) (![n] : Fin 1 → ℕ) = ![m, n] := by
  funext i; fin_cases i <;> rfl

private lemma mvVandermonde_pair_eq_amalgam_det {R : Type*} [CommRing R] (m n : ℕ)
    (x y : Fin (m * n) → R) :
    (mvVandermonde ![m, n]
        (fun i : Fin (∏ k : Fin 2, (![m, n] : Fin 2 → ℕ) k) ↦
          ![x (Fin.cast (by simp [Fin.prod_univ_two]) i),
            y (Fin.cast (by simp [Fin.prod_univ_two]) i)])).det =
      (mvVandermonde (Fin.append (![m] : Fin 1 → ℕ) (![n] : Fin 1 → ℕ))
        ((fun p : Fin ((∏ i : Fin 1, (![m] : Fin 1 → ℕ) i) * (∏ j : Fin 1, (![n] : Fin 1 → ℕ) j)) ↦
            ![x (Fin.cast (by simp) p), y (Fin.cast (by simp) p)]) ∘
          finCongr (prod_fin_append (![m] : Fin 1 → ℕ) (![n] : Fin 1 → ℕ)))).det := by
  have hN : Fin.append (![m] : Fin 1 → ℕ) (![n] : Fin 1 → ℕ) = ![m, n] := fin_append_singleton m n
  have hcard : (∏ i : Fin 2, (![m, n] : Fin 2 → ℕ) i) =
      (∏ i : Fin (1 + 1), Fin.append (![m] : Fin 1 → ℕ) (![n] : Fin 1 → ℕ) i) := by
    simp [hN]
  rw [← Matrix.det_submatrix_equiv_self (finCongr hcard)]
  refine congrArg Matrix.det (Matrix.ext fun r c ↦ ?_)
  simp only [Matrix.submatrix_apply, finCongr_apply, mvVandermonde_apply, mvMonomial_def,
    Function.comp_apply]
  conv_lhs => rw [Fin.prod_univ_two]
  conv_rhs => rw [Fin.prod_univ_two]
  have hc : ∀ k : Fin 2,
      (((colexEquiv (Fin.append (![m] : Fin 1 → ℕ) (![n] : Fin 1 → ℕ))).symm
        (Fin.cast hcard c)) k).val =
      (((colexEquiv ![m, n]).symm c) k).val := by
    have hval1 :
        (((colexEquiv ![m, n]).symm c) 0).val + m * (((colexEquiv ![m, n]).symm c) 1).val =
          c.val := by
      have h := val_colexEquiv_succ ![m, n] ((colexEquiv ![m, n]).symm c)
      rw [val_colexEquiv_one] at h
      simpa using h.symm.trans (congrArg Fin.val ((colexEquiv ![m, n]).apply_symm_apply c))
    have hval2 :
        (((colexEquiv (Fin.append (![m] : Fin 1 → ℕ) (![n] : Fin 1 → ℕ))).symm
            (Fin.cast hcard c)) 0).val +
          m * (((colexEquiv (Fin.append (![m] : Fin 1 → ℕ) (![n] : Fin 1 → ℕ))).symm
            (Fin.cast hcard c)) 1).val = c.val := by
      have h := val_colexEquiv_succ (Fin.append (![m] : Fin 1 → ℕ) (![n] : Fin 1 → ℕ))
        ((colexEquiv (Fin.append (![m] : Fin 1 → ℕ) (![n] : Fin 1 → ℕ))).symm (Fin.cast hcard c))
      rw [val_colexEquiv_one] at h
      have h0 : (Fin.append (![m] : Fin 1 → ℕ) (![n] : Fin 1 → ℕ)) 0 = m := by simp [hN]
      simpa [h0] using h.symm.trans
        (congrArg Fin.val ((colexEquiv _).apply_symm_apply (Fin.cast hcard c)))
    have hlt1 : (((colexEquiv ![m, n]).symm c) 0).val < m :=
      ((colexEquiv ![m, n]).symm c 0).isLt
    have hlt2 : (((colexEquiv (Fin.append (![m] : Fin 1 → ℕ) (![n] : Fin 1 → ℕ))).symm
        (Fin.cast hcard c)) 0).val < m := by
      simpa [hN] using ((colexEquiv (Fin.append (![m] : Fin 1 → ℕ) (![n] : Fin 1 → ℕ))).symm
        (Fin.cast hcard c) 0).isLt
    have hdiv : ∀ a₁ b₁ a₂ b₂ : ℕ, a₁ < m → a₂ < m → a₁ + m * b₁ = a₂ + m * b₂ →
        a₁ = a₂ ∧ b₁ = b₂ := fun a₁ b₁ a₂ b₂ ha₁ ha₂ heq ↦ by
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) ha₁
      refine ⟨?_, ?_⟩
      · have := congrArg (· % m) heq
        simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] using this
      · have := congrArg (· / m) heq
        simpa [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂] using this
    obtain ⟨he0, he1⟩ := hdiv _ _ _ _ hlt2 hlt1 (hval2.trans hval1.symm)
    intro k; fin_cases k
    · exact he0
    · exact he1
  simp only [hc 0, hc 1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  congr 2

private lemma brownHookProd_mul_det_mvVandermonde_pair {R : Type*} [CommRing R] (m n : ℕ)
    (x y : Fin (m * n) → R) :
    (brownHookProd m n : R) *
        (mvVandermonde ![m, n]
          (fun i : Fin (∏ k : Fin 2, (![m, n] : Fin 2 → ℕ) k) ↦
            ![x (Fin.cast (by simp [Fin.prod_univ_two]) i),
              y (Fin.cast (by simp [Fin.prod_univ_two]) i)])).det =
      ∑ σ : Equiv.Perm (Fin (m * n)),
        (Equiv.Perm.sign σ : R) *
          (∏ j : Fin n, (Matrix.vandermonde fun i : Fin m ↦
            x (σ (amalgamEquiv m n (i, j)))).det) *
          (∏ i : Fin m, (Matrix.vandermonde fun j : Fin n ↦
            y (σ (amalgamEquiv m n (i, j)))).det) := by
  let N₁ : Fin 1 → ℕ := ![m]
  let N₂ : Fin 1 → ℕ := ![n]
  have hm : (∏ i : Fin 1, N₁ i) = m := by simp [N₁]
  have hn : (∏ j : Fin 1, N₂ j) = n := by simp [N₂]
  let eMN : Fin ((∏ i : Fin 1, N₁ i) * (∏ j : Fin 1, N₂ j)) ≃ Fin (m * n) :=
    finCongr (by rw [hm, hn])
  let z : Fin ((∏ i : Fin 1, N₁ i) * (∏ j : Fin 1, N₂ j)) → Fin (1 + 1) → R :=
    fun p ↦ ![x (eMN p), y (eMN p)]
  rw [mvVandermonde_pair_eq_amalgam_det]
  have hz : (fun p : Fin ((∏ i : Fin 1, N₁ i) * (∏ j : Fin 1, N₂ j)) ↦
      ![x (Fin.cast (by rw [hm, hn]) p), y (Fin.cast (by rw [hm, hn]) p)]) = z := by
    funext p; simp [z, eMN]
  rw [show brownHookProd m n = brownHookProd (∏ i : Fin 1, N₁ i) (∏ j : Fin 1, N₂ j) by
      rw [hm, hn], hz, second_mvVandermonde_formula N₁ N₂ z]
  let eCard : Fin (YoungDiagram.rectangle (∏ i : Fin 1, N₁ i) (∏ j : Fin 1, N₂ j)).card ≃
      Fin (m * n) :=
    finCongr (by rw [YoungDiagram.card_rectangle, hm, hn])
  refine Fintype.sum_equiv eCard.permCongr _ _ fun σ ↦ ?_
  have hsign : Equiv.Perm.sign (eCard.permCongr σ) = Equiv.Perm.sign σ :=
    Equiv.Perm.sign_permCongr eCard σ
  rw [hsign]
  congr 1
  · congr 1
    refine Fintype.prod_equiv (finCongr hn) _ _ fun j ↦ ?_
    rw [← Matrix.det_submatrix_equiv_self (finCongr (Fin.prod_univ_one N₁).symm),
      mvVandermonde_one]
    refine congrArg Matrix.det (Matrix.ext fun i c ↦ ?_)
    simp only [Matrix.vandermonde_apply, tableauColPoints_apply, splitPointsLeft_apply,
      YoungTableau.relabel_apply, Equiv.permCongr_apply, eCard, eMN, z, finCongr_apply]
    congr 1
    have hcell := congrArg Fin.val
      (colSuperstandard_rectangle_apply (Fin.cast (Fin.prod_univ_one N₁).symm i) j)
    refine congrArg (fun idx ↦ x (Fin.cast (by rw [YoungDiagram.card_rectangle, hm, hn]) (σ idx)))
      (Fin.ext ?_)
    simp only [Fin.isValue, Fin.val_cast, StandardYoungTableau.toTableau_apply,
      StandardYoungTableau.colSuperstandard_apply_val, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, Prod.swap_prod_mk, finCongr_symm, finCongr_apply,
      val_amalgamEquiv] at hcell ⊢
    exact hcell
  · refine Fintype.prod_equiv (finCongr hm) _ _ fun i ↦ ?_
    rw [← Matrix.det_submatrix_equiv_self (finCongr (Fin.prod_univ_one N₂).symm),
      mvVandermonde_one]
    refine congrArg Matrix.det (Matrix.ext fun j c ↦ ?_)
    simp only [Matrix.vandermonde_apply, tableauRowPoints_apply, splitPointsRight_apply,
      YoungTableau.relabel_apply, Equiv.permCongr_apply, eCard, eMN, z, finCongr_apply]
    congr 1
    have hcell := congrArg Fin.val
      (colSuperstandard_rectangle_apply i (Fin.cast (Fin.prod_univ_one N₂).symm j))
    refine congrArg (fun idx ↦ y (Fin.cast (by rw [YoungDiagram.card_rectangle, hm, hn]) (σ idx)))
      (Fin.ext ?_)
    simp only [Fin.isValue, Fin.val_cast, StandardYoungTableau.toTableau_apply,
      StandardYoungTableau.colSuperstandard_apply_val, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, Prod.swap_prod_mk, finCongr_symm, finCongr_apply,
      val_amalgamEquiv] at hcell ⊢
    exact hcell

/-! ### 2. Examples 2.2 and 2.4: The `(2, 2)` Multivariable Vandermonde Determinant -/

/-- Matrix form of `mvVandermonde ![2, 2]`: its rows are `[1, x_i, y_i, x_i y_i]`. -/
theorem mvVandermonde_two_two_eq {R : Type*} [CommRing R] (x y : Fin 4 → R) :
    (mvVandermonde ![2, 2]
        (fun i : Fin (∏ k : Fin 2, (![2, 2] : Fin 2 → ℕ) k) ↦
          ![x (Fin.cast (by decide) i), y (Fin.cast (by decide) i)])).submatrix
        (finCongr (by decide)) (finCongr (by decide)) =
      Matrix.of fun i : Fin 4 ↦ ![1, x i, y i, x i * y i] := by
  ext i j
  simp only [Matrix.submatrix_apply, finCongr_apply, mvVandermonde_apply, mvMonomial_def,
    Fin.prod_univ_two, Matrix.of_apply]
  have hcol : ∀ c : Fin 4,
      (((colexEquiv ![2, 2]).symm (Fin.cast (by decide) c)) 0).val = c.val % 2 ∧
      (((colexEquiv ![2, 2]).symm (Fin.cast (by decide) c)) 1).val = c.val / 2 := fun c ↦ by
    have h := val_colexEquiv_succ ![2, 2] ((colexEquiv ![2, 2]).symm (Fin.cast (by decide) c))
    rw [val_colexEquiv_one] at h
    have heq : (((colexEquiv ![2, 2]).symm (Fin.cast (by decide) c)) 0).val +
        2 * (((colexEquiv ![2, 2]).symm (Fin.cast (by decide) c)) 1).val = c.val := by
      simpa using h.symm.trans (congrArg Fin.val ((colexEquiv ![2, 2]).apply_symm_apply _))
    have hlt : (((colexEquiv ![2, 2]).symm (Fin.cast (by decide) c)) 0).val < 2 :=
      ((colexEquiv ![2, 2]).symm _ 0).isLt
    omega
  obtain ⟨h0, h1⟩ := hcol j
  rw [h0, h1]
  fin_cases j <;> simp

/-- Explicit 2-term separated expansion of `det V_{(2,2)}(x, y)`. -/
theorem det_mvVandermonde_two_two {R : Type*} [CommRing R] (x y : Fin 4 → R) :
    (mvVandermonde ![2, 2]
        (fun i : Fin (∏ k : Fin 2, (![2, 2] : Fin 2 → ℕ) k) ↦
          ![x (Fin.cast (by decide) i), y (Fin.cast (by decide) i)])).det =
      (x 1 - x 0) * (x 3 - x 2) * (y 2 - y 0) * (y 3 - y 1) -
      (x 2 - x 0) * (x 3 - x 1) * (y 1 - y 0) * (y 3 - y 2) := by
  rw [mvVandermonde_pair_eq_amalgam_det 2 2 x y, det_mvVandermonde_eq_det_amalgam]
  let e4 : Fin ((∏ i : Fin 1, (![2] : Fin 1 → ℕ) i) * (∏ j : Fin 1, (![2] : Fin 1 → ℕ) j)) ≃
      Fin (2 * 2) := finCongr (by decide)
  let z4 : Fin ((∏ i : Fin 1, (![2] : Fin 1 → ℕ) i) * (∏ j : Fin 1, (![2] : Fin 1 → ℕ) j)) →
      Fin (1 + 1) → R := fun p ↦ ![x (Fin.cast (by decide) p), y (Fin.cast (by decide) p)]
  let A : Matrix (Fin (2 * 2)) (Fin 2) R := Matrix.of fun i j ↦ x i ^ j.val
  let B : Matrix (Fin (2 * 2)) (Fin 2) R := Matrix.of fun i j ↦ y i ^ j.val
  have hsub :
      Matrix.submatrix
        (mvVandermondeRect (![2] : Fin 1 → ℕ) (splitPointsLeft z4) ⋆
          mvVandermondeRect (![2] : Fin 1 → ℕ) (splitPointsRight z4))
        e4.symm e4.symm = A ⋆ B := by
    ext r c
    simp only [Matrix.submatrix_apply, amalgam_apply, mvVandermondeRect_apply, mvMonomial_one,
      val_colexEquiv_symm_one, splitPointsLeft_apply, splitPointsRight_apply, A, B,
      Matrix.of_apply, e4, z4]
    have hc1 : ((amalgamEquiv (∏ i : Fin 1, (![2] : Fin 1 → ℕ) i)
          (∏ j : Fin 1, (![2] : Fin 1 → ℕ) j)).symm (e4.symm c)).1.val =
        ((amalgamEquiv 2 2).symm c).1.val := by
      rw [amalgamEquiv_symm_fst_val, amalgamEquiv_symm_fst_val]; simp [e4]
    have hc2 : ((amalgamEquiv (∏ i : Fin 1, (![2] : Fin 1 → ℕ) i)
          (∏ j : Fin 1, (![2] : Fin 1 → ℕ) j)).symm (e4.symm c)).2.val =
        ((amalgamEquiv 2 2).symm c).2.val := by
      rw [amalgamEquiv_symm_snd_val, amalgamEquiv_symm_snd_val]; simp [e4]
    rw [hc1, hc2]
    rfl
  rw [← Matrix.det_submatrix_equiv_self e4.symm, hsub, det_amalgam_two_two]
  have hA : ∀ a b : Fin 4, (A.submatrix ![a, b] id).det = x b - x a := fun a b ↦ by
    rw [show A.submatrix ![a, b] id = Matrix.vandermonde ![x a, x b] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.vandermonde_apply]]
    exact det_vandermonde_two _ _
  have hB : ∀ a b : Fin 4, (B.submatrix ![a, b] id).det = y b - y a := fun a b ↦ by
    rw [show B.submatrix ![a, b] id = Matrix.vandermonde ![y a, y b] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.vandermonde_apply]]
    exact det_vandermonde_two _ _
  simp only [hA, hB]; ring

/-- Symmetric integral formula expressing `12 * det V_{(2,2)}(x, y)` as a `Σ₄` sum. -/
theorem det_mvVandermonde_two_two_symmetric {R : Type*} [CommRing R] (x y : Fin 4 → R) :
    (12 : R) * (mvVandermonde ![2, 2]
        (fun i : Fin (∏ k : Fin 2, (![2, 2] : Fin 2 → ℕ) k) ↦
          ![x (Fin.cast (by decide) i), y (Fin.cast (by decide) i)])).det =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : R) *
        ((x (σ 1) - x (σ 0)) * (x (σ 3) - x (σ 2))) *
        ((y (σ 2) - y (σ 0)) * (y (σ 3) - y (σ 1))) := by
  have h := brownHookProd_mul_det_mvVandermonde_pair 2 2 x y
  rw [brownHookProd_two_two, Nat.cast_ofNat] at h
  refine h.trans (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  have ha0 : (fun i : Fin 2 ↦ x (σ (amalgamEquiv 2 2 (i, 0)))) = ![x (σ 0), x (σ 1)] := by
    funext i; fin_cases i <;> rfl
  have ha1 : (fun i : Fin 2 ↦ x (σ (amalgamEquiv 2 2 (i, 1)))) = ![x (σ 2), x (σ 3)] := by
    funext i; fin_cases i <;> rfl
  have hb0 : (fun j : Fin 2 ↦ y (σ (amalgamEquiv 2 2 (0, j)))) = ![y (σ 0), y (σ 2)] := by
    funext j; fin_cases j <;> rfl
  have hb1 : (fun j : Fin 2 ↦ y (σ (amalgamEquiv 2 2 (1, j)))) = ![y (σ 1), y (σ 3)] := by
    funext j; fin_cases j <;> rfl
  rw [ha0, ha1, hb0, hb1, det_vandermonde_two, det_vandermonde_two,
    det_vandermonde_two, det_vandermonde_two]

/-- Symmetric division formula expressing `det V_{(2,2)}(x, y)` as `1/12 ∑_{σ ∈ Σ₄} …`. -/
theorem det_mvVandermonde_two_two_symmetric_div {K : Type*} [Field K] [CharZero K]
    (x y : Fin 4 → K) :
    (mvVandermonde ![2, 2]
        (fun i : Fin (∏ k : Fin 2, (![2, 2] : Fin 2 → ℕ) k) ↦
          ![x (Fin.cast (by decide) i), y (Fin.cast (by decide) i)])).det =
      (12 : K)⁻¹ * ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : K) *
        ((x (σ 1) - x (σ 0)) * (x (σ 3) - x (σ 2))) *
        ((y (σ 2) - y (σ 0)) * (y (σ 3) - y (σ 1))) := by
  rw [← det_mvVandermonde_two_two_symmetric, inv_mul_cancel_left₀ (by norm_num)]

/-! ### 3. Example 2.6: Symmetric Formulas for `(3, 2)` and `(3, 3)` -/

/-- Symmetric integral formula expressing `144 * det V_{(3,2)}(x, y)` as a `Σ₆` sum over products
of 3-point and 2-point Vandermonde determinants. -/
theorem det_mvVandermonde_three_two_symmetric {R : Type*} [CommRing R] (x y : Fin 6 → R) :
    (144 : R) * (mvVandermonde ![3, 2]
        (fun i : Fin (∏ k : Fin 2, (![3, 2] : Fin 2 → ℕ) k) ↦
          ![x (Fin.cast (by decide) i), y (Fin.cast (by decide) i)])).det =
      ∑ σ : Equiv.Perm (Fin 6), (Equiv.Perm.sign σ : R) *
        ((Matrix.vandermonde ![x (σ 0), x (σ 1), x (σ 2)]).det *
          (Matrix.vandermonde ![x (σ 3), x (σ 4), x (σ 5)]).det) *
        ((Matrix.vandermonde ![y (σ 0), y (σ 3)]).det *
          (Matrix.vandermonde ![y (σ 1), y (σ 4)]).det *
          (Matrix.vandermonde ![y (σ 2), y (σ 5)]).det) := by
  have h := brownHookProd_mul_det_mvVandermonde_pair 3 2 x y
  rw [brownHookProd_three_two, Nat.cast_ofNat] at h
  refine h.trans (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [Fin.prod_univ_two, Fin.prod_univ_three]
  have ha0 : (fun i : Fin 3 ↦ x (σ (amalgamEquiv 3 2 (i, 0)))) =
      ![x (σ 0), x (σ 1), x (σ 2)] := by funext i; fin_cases i <;> rfl
  have ha1 : (fun i : Fin 3 ↦ x (σ (amalgamEquiv 3 2 (i, 1)))) =
      ![x (σ 3), x (σ 4), x (σ 5)] := by funext i; fin_cases i <;> rfl
  have hb0 : (fun j : Fin 2 ↦ y (σ (amalgamEquiv 3 2 (0, j)))) = ![y (σ 0), y (σ 3)] := by
    funext j; fin_cases j <;> rfl
  have hb1 : (fun j : Fin 2 ↦ y (σ (amalgamEquiv 3 2 (1, j)))) = ![y (σ 1), y (σ 4)] := by
    funext j; fin_cases j <;> rfl
  have hb2 : (fun j : Fin 2 ↦ y (σ (amalgamEquiv 3 2 (2, j)))) = ![y (σ 2), y (σ 5)] := by
    funext j; fin_cases j <;> rfl
  rw [ha0, ha1, hb0, hb1, hb2]

/-- Symmetric division formula for `det V_{(3,2)}(x, y)` over any field of characteristic zero. -/
theorem det_mvVandermonde_three_two_symmetric_div {K : Type*} [Field K] [CharZero K]
    (x y : Fin 6 → K) :
    (mvVandermonde ![3, 2]
        (fun i : Fin (∏ k : Fin 2, (![3, 2] : Fin 2 → ℕ) k) ↦
          ![x (Fin.cast (by decide) i), y (Fin.cast (by decide) i)])).det =
      (144 : K)⁻¹ * ∑ σ : Equiv.Perm (Fin 6), (Equiv.Perm.sign σ : K) *
        ((Matrix.vandermonde ![x (σ 0), x (σ 1), x (σ 2)]).det *
          (Matrix.vandermonde ![x (σ 3), x (σ 4), x (σ 5)]).det) *
        ((Matrix.vandermonde ![y (σ 0), y (σ 3)]).det *
          (Matrix.vandermonde ![y (σ 1), y (σ 4)]).det *
          (Matrix.vandermonde ![y (σ 2), y (σ 5)]).det) := by
  rw [← det_mvVandermonde_three_two_symmetric, inv_mul_cancel_left₀ (by norm_num)]

/-- Symmetric integral formula expressing `8640 * det V_{(3,3)}(x, y)` as a `Σ₉` sum over products
of six 3-point Vandermonde determinants. -/
theorem det_mvVandermonde_three_three_symmetric {R : Type*} [CommRing R] (x y : Fin 9 → R) :
    (8640 : R) * (mvVandermonde ![3, 3]
        (fun i : Fin (∏ k : Fin 2, (![3, 3] : Fin 2 → ℕ) k) ↦
          ![x (Fin.cast (by decide) i), y (Fin.cast (by decide) i)])).det =
      ∑ σ : Equiv.Perm (Fin 9), (Equiv.Perm.sign σ : R) *
        ((Matrix.vandermonde ![x (σ 0), x (σ 1), x (σ 2)]).det *
          (Matrix.vandermonde ![x (σ 3), x (σ 4), x (σ 5)]).det *
          (Matrix.vandermonde ![x (σ 6), x (σ 7), x (σ 8)]).det) *
        ((Matrix.vandermonde ![y (σ 0), y (σ 3), y (σ 6)]).det *
          (Matrix.vandermonde ![y (σ 1), y (σ 4), y (σ 7)]).det *
          (Matrix.vandermonde ![y (σ 2), y (σ 5), y (σ 8)]).det) := by
  have h := brownHookProd_mul_det_mvVandermonde_pair 3 3 x y
  rw [brownHookProd_three_three, Nat.cast_ofNat] at h
  refine h.trans (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have ha0 : (fun i : Fin 3 ↦ x (σ (amalgamEquiv 3 3 (i, 0)))) =
      ![x (σ 0), x (σ 1), x (σ 2)] := by funext i; fin_cases i <;> rfl
  have ha1 : (fun i : Fin 3 ↦ x (σ (amalgamEquiv 3 3 (i, 1)))) =
      ![x (σ 3), x (σ 4), x (σ 5)] := by funext i; fin_cases i <;> rfl
  have ha2 : (fun i : Fin 3 ↦ x (σ (amalgamEquiv 3 3 (i, 2)))) =
      ![x (σ 6), x (σ 7), x (σ 8)] := by funext i; fin_cases i <;> rfl
  have hb0 : (fun j : Fin 3 ↦ y (σ (amalgamEquiv 3 3 (0, j)))) =
      ![y (σ 0), y (σ 3), y (σ 6)] := by funext j; fin_cases j <;> rfl
  have hb1 : (fun j : Fin 3 ↦ y (σ (amalgamEquiv 3 3 (1, j)))) =
      ![y (σ 1), y (σ 4), y (σ 7)] := by funext j; fin_cases j <;> rfl
  have hb2 : (fun j : Fin 3 ↦ y (σ (amalgamEquiv 3 3 (2, j)))) =
      ![y (σ 2), y (σ 5), y (σ 8)] := by funext j; fin_cases j <;> rfl
  rw [ha0, ha1, ha2, hb0, hb1, hb2]

/-- Symmetric division formula for `det V_{(3,3)}(x, y)` over any field of characteristic zero. -/
theorem det_mvVandermonde_three_three_symmetric_div {K : Type*} [Field K] [CharZero K]
    (x y : Fin 9 → K) :
    (mvVandermonde ![3, 3]
        (fun i : Fin (∏ k : Fin 2, (![3, 3] : Fin 2 → ℕ) k) ↦
          ![x (Fin.cast (by decide) i), y (Fin.cast (by decide) i)])).det =
      (8640 : K)⁻¹ * ∑ σ : Equiv.Perm (Fin 9), (Equiv.Perm.sign σ : K) *
        ((Matrix.vandermonde ![x (σ 0), x (σ 1), x (σ 2)]).det *
          (Matrix.vandermonde ![x (σ 3), x (σ 4), x (σ 5)]).det *
          (Matrix.vandermonde ![x (σ 6), x (σ 7), x (σ 8)]).det) *
        ((Matrix.vandermonde ![y (σ 0), y (σ 3), y (σ 6)]).det *
          (Matrix.vandermonde ![y (σ 1), y (σ 4), y (σ 7)]).det *
          (Matrix.vandermonde ![y (σ 2), y (σ 5), y (σ 8)]).det) := by
  rw [← det_mvVandermonde_three_three_symmetric, inv_mul_cancel_left₀ (by norm_num)]

/-! ### 4. Example 4.2: Explicit 6-Term Expansion of `det V_{(3,2)}(x, y)` -/

/-- Matrix form of `mvVandermonde ![3, 2]`: its rows are
`[1, x_i, x_i^2, y_i, x_i y_i, x_i^2 y_i]`. -/
theorem mvVandermonde_three_two_eq {R : Type*} [CommRing R] (x y : Fin 6 → R) :
    (mvVandermonde ![3, 2]
        (fun i : Fin (∏ k : Fin 2, (![3, 2] : Fin 2 → ℕ) k) ↦
          ![x (Fin.cast (by decide) i), y (Fin.cast (by decide) i)])).submatrix
        (finCongr (by decide)) (finCongr (by decide)) =
      Matrix.of fun i : Fin 6 ↦ ![1, x i, x i ^ 2, y i, x i * y i, x i ^ 2 * y i] := by
  ext i j
  simp only [Matrix.submatrix_apply, finCongr_apply, mvVandermonde_apply, mvMonomial_def,
    Fin.prod_univ_two, Matrix.of_apply]
  have hcol : ∀ c : Fin 6,
      (((colexEquiv ![3, 2]).symm (Fin.cast (by decide) c)) 0).val = c.val % 3 ∧
      (((colexEquiv ![3, 2]).symm (Fin.cast (by decide) c)) 1).val = c.val / 3 := fun c ↦ by
    have h := val_colexEquiv_succ ![3, 2] ((colexEquiv ![3, 2]).symm (Fin.cast (by decide) c))
    rw [val_colexEquiv_one] at h
    have heq : (((colexEquiv ![3, 2]).symm (Fin.cast (by decide) c)) 0).val +
        3 * (((colexEquiv ![3, 2]).symm (Fin.cast (by decide) c)) 1).val = c.val := by
      simpa using h.symm.trans (congrArg Fin.val ((colexEquiv ![3, 2]).apply_symm_apply _))
    have hlt : (((colexEquiv ![3, 2]).symm (Fin.cast (by decide) c)) 0).val < 3 :=
      ((colexEquiv ![3, 2]).symm _ 0).isLt
    omega
  obtain ⟨h0, h1⟩ := hcol j
  rw [h0, h1]
  fin_cases j <;> simp

/-- Explicit 6-term separated expansion of `det V_{(3,2)}(x, y)`. -/
theorem det_mvVandermonde_three_two {R : Type*} [CommRing R] (x y : Fin 6 → R) :
    (mvVandermonde ![3, 2]
        (fun i : Fin (∏ k : Fin 2, (![3, 2] : Fin 2 → ℕ) k) ↦
          ![x (Fin.cast (by decide) i), y (Fin.cast (by decide) i)])).det =
      ((x 2 - x 0) * (x 2 - x 1) * (x 1 - x 0) *
          ((x 5 - x 3) * (x 5 - x 4) * (x 4 - x 3))) *
        ((y 3 - y 0) * (y 4 - y 1) * (y 5 - y 2)) +
      ((x 2 - x 0) * (x 2 - x 1) * (x 1 - x 0) *
          ((x 5 - x 3) * (x 5 - x 4) * (x 4 - x 3))) *
        ((y 1 - y 0) * (y 3 - y 2) * (y 5 - y 4)) -
      ((x 3 - x 0) * (x 3 - x 1) * (x 1 - x 0) *
          ((x 5 - x 2) * (x 5 - x 4) * (x 4 - x 2))) *
        ((y 2 - y 0) * (y 4 - y 1) * (y 5 - y 3)) +
      ((x 4 - x 0) * (x 4 - x 1) * (x 1 - x 0) *
          ((x 5 - x 2) * (x 5 - x 3) * (x 3 - x 2))) *
        ((y 2 - y 0) * (y 3 - y 1) * (y 5 - y 4)) +
      ((x 3 - x 0) * (x 3 - x 2) * (x 2 - x 0) *
          ((x 5 - x 1) * (x 5 - x 4) * (x 4 - x 1))) *
        ((y 1 - y 0) * (y 4 - y 2) * (y 5 - y 3)) -
      ((x 4 - x 0) * (x 4 - x 2) * (x 2 - x 0) *
          ((x 5 - x 1) * (x 5 - x 3) * (x 3 - x 1))) *
        ((y 1 - y 0) * (y 3 - y 2) * (y 5 - y 4)) := by
  rw [mvVandermonde_pair_eq_amalgam_det 3 2 x y, det_mvVandermonde_eq_det_amalgam]
  let e6 : Fin ((∏ i : Fin 1, (![3] : Fin 1 → ℕ) i) * (∏ j : Fin 1, (![2] : Fin 1 → ℕ) j)) ≃
      Fin (3 * 2) := finCongr (by decide)
  let z6 : Fin ((∏ i : Fin 1, (![3] : Fin 1 → ℕ) i) * (∏ j : Fin 1, (![2] : Fin 1 → ℕ) j)) →
      Fin (1 + 1) → R := fun p ↦ ![x (Fin.cast (by decide) p), y (Fin.cast (by decide) p)]
  let A : Matrix (Fin (3 * 2)) (Fin 3) R := Matrix.of fun i j ↦ x i ^ j.val
  let B : Matrix (Fin (3 * 2)) (Fin 2) R := Matrix.of fun i j ↦ y i ^ j.val
  have hsub :
      Matrix.submatrix
        (mvVandermondeRect (![3] : Fin 1 → ℕ) (splitPointsLeft z6) ⋆
          mvVandermondeRect (![2] : Fin 1 → ℕ) (splitPointsRight z6))
        e6.symm e6.symm = A ⋆ B := by
    ext r c
    simp only [Matrix.submatrix_apply, amalgam_apply, mvVandermondeRect_apply, mvMonomial_one,
      val_colexEquiv_symm_one, splitPointsLeft_apply, splitPointsRight_apply, A, B,
      Matrix.of_apply, e6, z6]
    have hc1 : ((amalgamEquiv (∏ i : Fin 1, (![3] : Fin 1 → ℕ) i)
          (∏ j : Fin 1, (![2] : Fin 1 → ℕ) j)).symm (e6.symm c)).1.val =
        ((amalgamEquiv 3 2).symm c).1.val := by
      rw [amalgamEquiv_symm_fst_val, amalgamEquiv_symm_fst_val]; simp [e6]
    have hc2 : ((amalgamEquiv (∏ i : Fin 1, (![3] : Fin 1 → ℕ) i)
          (∏ j : Fin 1, (![2] : Fin 1 → ℕ) j)).symm (e6.symm c)).2.val =
        ((amalgamEquiv 3 2).symm c).2.val := by
      rw [amalgamEquiv_symm_snd_val, amalgamEquiv_symm_snd_val]; simp [e6]
    rw [hc1, hc2]
    rfl
  rw [← Matrix.det_submatrix_equiv_self e6.symm, hsub, det_amalgam_three_two]
  have hA : ∀ a b c : Fin 6,
      (A.submatrix ![a, b, c] id).det = (x c - x a) * (x c - x b) * (x b - x a) := fun a b c ↦ by
    rw [show A.submatrix ![a, b, c] id = Matrix.vandermonde ![x a, x b, x c] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.vandermonde_apply]]
    exact det_vandermonde_three _ _ _
  have hB : ∀ a b : Fin 6, (B.submatrix ![a, b] id).det = y b - y a := fun a b ↦ by
    rw [show B.submatrix ![a, b] id = Matrix.vandermonde ![y a, y b] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.vandermonde_apply]]
    exact det_vandermonde_two _ _
  simp only [hA, hB]

/-- Factorisation corollary for `det V_{(3,2)}(x, y)`: if `y 0 = y 1` and `x 5 = x 2`, all terms
except the first vanish and the determinant completely factorises into linear factors. -/
theorem det_mvVandermonde_three_two_factorizes {R : Type*} [CommRing R] (x y : Fin 6 → R)
    (hy : y 0 = y 1) (hx : x 5 = x 2) :
    (mvVandermonde ![3, 2]
        (fun i : Fin (∏ k : Fin 2, (![3, 2] : Fin 2 → ℕ) k) ↦
          ![x (Fin.cast (by decide) i), y (Fin.cast (by decide) i)])).det =
      ((x 2 - x 0) * (x 2 - x 1) * (x 1 - x 0) *
          ((x 5 - x 3) * (x 5 - x 4) * (x 4 - x 3))) *
        ((y 3 - y 0) * (y 4 - y 1) * (y 5 - y 2)) := by
  rw [det_mvVandermonde_three_two, hy, hx]; ring

/-- Vanishing corollary for `det V_{(3,2)}(x, y)`: if `p 0, p 1` share their `y`-coordinate and
`p 2, p 3, p 5` share their `x`-coordinate, then `det V_{(3,2)}(x, y) = 0`. -/
theorem det_mvVandermonde_three_two_eq_zero_of_aligned {R : Type*} [CommRing R] (x y : Fin 6 → R)
    (hy : y 0 = y 1) (hx23 : x 2 = x 3) (hx35 : x 3 = x 5) :
    (mvVandermonde ![3, 2]
        (fun i : Fin (∏ k : Fin 2, (![3, 2] : Fin 2 → ℕ) k) ↦
          ![x (Fin.cast (by decide) i), y (Fin.cast (by decide) i)])).det = 0 := by
  rw [det_mvVandermonde_three_two_factorizes x y hy (hx23.trans hx35).symm, hx23, hx35]; ring

/-! ### 5. Examples 2.10, 5.2, and 2.11: The `6 × 6` Conic Vandermonde Determinant -/

/-- Determinant of the `6 × 6` homogeneous degree-`≤ 2` conic Vandermonde matrix
`V_{2,2}^{hom}(p_1, …, p_6)` for `p_i = (x_i, y_i)`. -/
def conicDet {R : Type*} [CommRing R] (x y : Fin 6 → R) : R :=
  (Matrix.of fun i : Fin 6 ↦ ![1, x i, y i, x i ^ 2, x i * y i, y i ^ 2]).det

/-- Definitional unfolding of `conicDet`. -/
theorem conicDet_def {R : Type*} [CommRing R] (x y : Fin 6 → R) :
    conicDet x y =
      (Matrix.of fun i : Fin 6 ↦ ![1, x i, y i, x i ^ 2, x i * y i, y i ^ 2]).det := by rfl

private lemma det_fin_four_expand {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M.submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det -
      M 0 1 * (M.submatrix (Fin.succAbove 0) (Fin.succAbove 1)).det +
      M 0 2 * (M.submatrix (Fin.succAbove 0) (Fin.succAbove 2)).det -
      M 0 3 * (M.submatrix (Fin.succAbove 0) (Fin.succAbove 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.succAbove_zero, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, pow_one, one_mul, neg_mul]
  ring

private lemma det_fin_five_expand {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R) :
    M.det =
      M 0 0 * (M.submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det -
      M 0 1 * (M.submatrix (Fin.succAbove 0) (Fin.succAbove 1)).det +
      M 0 2 * (M.submatrix (Fin.succAbove 0) (Fin.succAbove 2)).det -
      M 0 3 * (M.submatrix (Fin.succAbove 0) (Fin.succAbove 3)).det +
      M 0 4 * (M.submatrix (Fin.succAbove 0) (Fin.succAbove 4)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Fin.succAbove_zero, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
    pow_zero, pow_one, one_mul, neg_mul]
  ring

private lemma det_sub_row_zero_six {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R)
    (hcol0 : ∀ i : Fin 6, M i 0 = 1) :
    M.det =
      (Matrix.of fun (i j : Fin 5) ↦ M i.succ j.succ - M 0 j.succ).det := by
  let M₁ : Matrix (Fin 6) (Fin 6) R :=
    Matrix.of fun i j ↦ if i = 0 then M 0 j else M i j - M 0 j
  have hdet1 : M₁.det = M.det := by
    have step : ∀ (k : Fin 6) (A : Matrix (Fin 6) (Fin 6) R), k ≠ 0 →
        (A.updateRow k (A k - A 0)).det = A.det := fun k A hk ↦ by
      rw [show A k - A 0 = A k + (-1 : R) • A 0 by ext j; simp [sub_eq_add_neg]]
      exact Matrix.det_updateRow_add_smul_self A hk (-1)
    let A1 := M.updateRow 1 (M 1 - M 0)
    let A2 := A1.updateRow 2 (A1 2 - A1 0)
    let A3 := A2.updateRow 3 (A2 3 - A2 0)
    let A4 := A3.updateRow 4 (A3 4 - A3 0)
    let A5 := A4.updateRow 5 (A4 5 - A4 0)
    have hM1 : M₁ = A5 := by
      ext i j
      fin_cases i <;> simp [M₁, A5, A4, A3, A2, A1]
    rw [hM1, step 5 A4 (by decide), step 4 A3 (by decide), step 3 A2 (by decide),
      step 2 A1 (by decide), step 1 M (by decide)]
  rw [← hdet1, Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single (0 : Fin 6)]
  · simp only [Fin.val_zero, pow_zero, one_mul, M₁, Matrix.of_apply, ↓reduceIte, hcol0 0]
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    simp [Fin.succ_ne_zero]
  · intro i _ hi
    simp [M₁, hi, hcol0]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Separated 8-term expansion of `det V_{2,2}^{hom}(p_1, …, p_6)` when `x 1 = x 0` (`p_1` and
`p_2` have the same `x`-coordinate). -/
theorem pascal_separate_det {R : Type*} [CommRing R] (x y : Fin 6 → R) (hx : x 1 = x 0) :
    let V3 : R → R → R → R := fun a b c ↦ (a - b) * (b - c) * (a - c)
    conicDet x y =
      (V3 (x 0) (x 2) (x 3) * (x 0 - x 5) * ((y 1 - y 4) * (y 0 - y 4) * (y 2 - y 5)) +
       V3 (x 0) (x 2) (x 4) * (x 0 - x 3) * ((y 1 - y 5) * (y 0 - y 5) * (y 2 - y 3)) +
       V3 (x 0) (x 2) (x 5) * (x 0 - x 4) * ((y 1 - y 3) * (y 0 - y 3) * (y 2 - y 4)) +
       V3 (x 0) (x 3) (x 4) * (x 0 - x 5) * ((y 1 - y 2) * (y 0 - y 2) * (y 3 - y 5)) -
       V3 (x 0) (x 2) (x 3) * (x 0 - x 4) * ((y 1 - y 5) * (y 0 - y 5) * (y 2 - y 4)) -
       V3 (x 0) (x 2) (x 4) * (x 0 - x 5) * ((y 1 - y 3) * (y 0 - y 3) * (y 2 - y 5)) -
       V3 (x 0) (x 2) (x 5) * (x 0 - x 3) * ((y 1 - y 4) * (y 0 - y 4) * (y 2 - y 3)) -
       V3 (x 0) (x 3) (x 5) * (x 0 - x 4) * ((y 1 - y 2) * (y 0 - y 2) * (y 3 - y 4))) *
        (y 0 - y 1) := by
  intro V3
  rw [conicDet_def, det_sub_row_zero_six _ (fun _ ↦ rfl)]
  let M5 : Matrix (Fin 5) (Fin 5) R :=
    Matrix.of fun i j ↦
      (Matrix.of fun k : Fin 6 ↦ ![1, x k, y k, x k ^ 2, x k * y k, y k ^ 2]) i.succ j.succ -
        (Matrix.of fun k : Fin 6 ↦ ![1, x k, y k, x k ^ 2, x k * y k, y k ^ 2]) 0 j.succ
  let M5' : Matrix (Fin 5) (Fin 5) R :=
    (M5.updateCol 3 (fun i ↦ M5 i 3 + (-x 0) * M5 i 1)).updateCol 4
      (fun i ↦ M5 i 4 + (-(y 1 + y 0)) * M5 i 1)
  have hM5 : M5'.det = M5.det := by
    let N1 := M5.updateCol 3 (fun i ↦ M5 i 3 + (-x 0) * M5 i 1)
    have h1 : N1.det = M5.det := by
      have : N1 = M5.updateCol 3 (fun i ↦ M5 i 3 + (-x 0) • M5 i 1) := rfl
      rw [this, Matrix.det_updateCol_add_smul_self M5 (by decide)]
    have h2 : M5' = N1.updateCol 4 (fun i ↦ N1 i 4 + (-(y 1 + y 0)) • N1 i 1) := by
      ext i j; fin_cases j <;> simp [M5', N1]
    rw [h2, Matrix.det_updateCol_add_smul_self N1 (by decide), h1]
  change M5.det = _
  rw [← hM5, Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (1 : Fin 5)]
  · have hrow0 : M5' 0 1 = y 1 - y 0 := by simp [M5', M5]
    rw [Fin.val_one, pow_one, hrow0]
    let M4 := M5'.submatrix (Fin.succAbove 0) (Fin.succAbove 1)
    change (-1) * (y 1 - y 0) * M4.det = _
    have hM4 : M4 = Matrix.of fun i : Fin 4 ↦
        ![x i.succ.succ - x 0, x i.succ.succ ^ 2 - x 0 ^ 2,
          (x i.succ.succ - x 0) * y i.succ.succ,
          (y i.succ.succ - y 0) * (y i.succ.succ - y 1)] := by
      ext i j
      fin_cases j <;> simp [M4, M5', M5, Fin.succAbove] <;> ring
    rw [hM4, det_fin_four_expand]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
      Fin.succAbove, Fin.reduceLT, ↓reduceIte, Fin.reduceSucc, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.reduceCastSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, V3]
    ring
  · intro j _ hj
    fin_cases j
    · simp [M5', M5, hx]
    · exact (hj rfl).elim
    · simp [M5', M5, hx]
    · have h03 : M5' 0 3 = 0 := by simp [M5', M5, hx]; ring
      simp [h03]
    · have h04 : M5' 0 4 = 0 := by simp [M5', M5]; ring
      simp [h04]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Reduction of `conicDet x y` to a `5 × 5` determinant: when `p 5 = (0, 0)`, `conicDet x y`
equals the negation of the `5 × 5` determinant of `[x_i, y_i, x_i^2, x_i y_i, y_i^2]`. -/
theorem conicDet_origin_eq_neg_det_five {R : Type*} [CommRing R] (x y : Fin 6 → R)
    (hx5 : x 5 = 0) (hy5 : y 5 = 0) :
    conicDet x y =
      -(Matrix.of fun i : Fin 5 ↦
        ![x i.castSucc, y i.castSucc, x i.castSucc ^ 2,
          x i.castSucc * y i.castSucc, y i.castSucc ^ 2]).det := by
  rw [conicDet_def, Matrix.det_succ_row _ (5 : Fin 6)]
  rw [Finset.sum_eq_single (0 : Fin 6)]
  · simp only [Fin.val_zero, show ((5 : Fin 6) : ℕ) = 5 from rfl, add_zero, Matrix.of_apply,
      Matrix.cons_val_zero, mul_one]
    have hsign : (-1 : R) ^ 5 = -1 := by ring
    rw [hsign, neg_one_mul]
    refine congrArg (fun M : Matrix (Fin 5) (Fin 5) R ↦ -M.det) (Matrix.ext fun i j ↦ ?_)
    have hi : i.castSucc < (5 : Fin 6) := i.isLt
    fin_cases j <;> simp [Fin.succAbove, hi]
  · intro j _ hj
    fin_cases j
    · exact (hj rfl).elim
    · simp [hx5]
    · simp [hy5]
    · simp [hx5]
    · simp [hx5, hy5]
    · simp [hy5]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Explicit 6-term collinear expansion of `det V_{2,2}^{hom}(p_1, …, p_5, (0, 0))`. -/
theorem pascal_conic_origin_det {R : Type*} [CommRing R] (x y : Fin 6 → R)
    (hx5 : x 5 = 0) (hy5 : y 5 = 0) :
    let V : Fin 6 → Fin 6 → Fin 6 → R := fun i j k ↦
      (Matrix.of ![![1, x i, y i], ![1, x j, y j], ![1, x k, y k]]).det
    let c : Fin 6 → Fin 6 → R := fun i j ↦ x i * y j - x j * y i
    conicDet x y =
      V 0 1 4 * c 0 2 * c 1 3 * y 4 * (x 3 - x 2) +
      V 0 1 2 * c 0 3 * c 1 4 * y 2 * (x 4 - x 3) +
      V 0 1 2 * c 0 1 * c 2 3 * y 4 * (x 4 - x 3) +
      V 0 2 3 * c 0 1 * c 2 4 * y 3 * (x 4 - x 1) -
      V 0 2 4 * c 0 1 * c 2 3 * y 4 * (x 3 - x 1) -
      V 0 1 3 * c 0 2 * c 1 4 * y 3 * (x 4 - x 2) := by
  intro V c
  rw [conicDet_origin_eq_neg_det_five x y hx5 hy5, det_fin_five_expand]
  simp only [det_fin_four_expand, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.succAbove, Fin.reduceLT, ↓reduceIte, Fin.reduceSucc, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.reduceCastSucc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, V, c]
  ring

/-- Explicit 3-term collinear expansion of `det V_{2,2}^{hom}(p_1, …, p_6)` when `p 5 = (0, 0)` is
the origin and `p 4` lies on the `x`-axis (`y 4 = 0`). -/
theorem pascal_collinear_det {R : Type*} [CommRing R] (x y : Fin 6 → R)
    (hx5 : x 5 = 0) (hy5 : y 5 = 0) (hy4 : y 4 = 0) :
    let V : Fin 6 → Fin 6 → Fin 6 → R := fun i j k ↦
      (Matrix.of ![![1, x i, y i], ![1, x j, y j], ![1, x k, y k]]).det
    conicDet x y =
      V 0 1 2 * (x 0 * y 3 - x 3 * y 0) * (x 1 * y 4 - x 4 * y 1) * y 2 * (x 4 - x 3) +
      V 0 2 3 * (x 0 * y 1 - x 1 * y 0) * (x 2 * y 4 - x 4 * y 2) * y 3 * (x 4 - x 1) -
      V 0 1 3 * (x 0 * y 2 - x 2 * y 0) * (x 1 * y 4 - x 4 * y 1) * y 3 * (x 4 - x 2) := by
  intro V
  rw [pascal_conic_origin_det x y hx5 hy5]
  dsimp only [V]
  rw [hy4]
  ring

/-! ### 6. Remark 3.4: Row-Sum Lexicographic Ordering on Rectangular Tableaux -/

/-- Sum of 1-indexed entries in row `i` of a rectangular standard Young tableau `α`. -/
def rectRowSum {m n : ℕ} (α : StandardYoungTableau (YoungDiagram.rectangle m n))
    (i : Fin m) : ℕ :=
  ∑ j : Fin n, ((α ⟨(i.1, j.1), (YoungDiagram.mem_cells _).mpr
    (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩).val + 1)

/-- Definitional unfolding of `rectRowSum`. -/
theorem rectRowSum_def {m n : ℕ} (α : StandardYoungTableau (YoungDiagram.rectangle m n))
    (i : Fin m) :
    rectRowSum α i =
      ∑ j : Fin n, ((α ⟨(i.1, j.1), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩).val + 1) := by rfl

/-- Increasing row sums: for `0 < n`, the sequence of row sums `r_0 < r_1 < … < r_{m-1}` of a
rectangular standard Young tableau is strictly increasing. -/
theorem strictMono_rectRowSum {m n : ℕ} (hn : 0 < n)
    (α : StandardYoungTableau (YoungDiagram.rectangle m n)) :
    StrictMono (rectRowSum α) := by
  intro i₁ i₂ hi
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
  exact Nat.add_lt_add_right (strictMono_col_standardTableau α j hi) 1

private lemma sum_lt_perm_ge {m : ℕ} (f : Fin m → ℕ) (hf : StrictMono f)
    (σ : Equiv.Perm (Fin m)) (k : ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), f i) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), f (σ i)) ∧
    ((∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), f i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), f (σ i)) →
      ∀ i : Fin m, i.1 < k → (σ i).1 < k) := by
  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < k)
  let T : Finset (Fin m) := S.image σ
  have hsumT : (∑ i ∈ S, f (σ i)) = ∑ b ∈ T, f b :=
    (Finset.sum_image fun _ _ _ _ h ↦ σ.injective h).symm
  have hcard : (S \ T).card = (T \ S).card := by
    have hST : S.card = T.card := (Finset.card_image_of_injective S σ.injective).symm
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2; omega
  have hsplitS : ∑ a ∈ S, f a = (∑ a ∈ S \ T, f a) + ∑ a ∈ S ∩ T, f a :=
    (Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := T))).symm.trans (by
      rw [Finset.sdiff_inter_self_left])
  have hsplitT : ∑ b ∈ T, f b = (∑ b ∈ T \ S, f b) + ∑ b ∈ S ∩ T, f b :=
    (Finset.sum_sdiff (Finset.inter_subset_right (s₁ := S) (s₂ := T))).symm.trans (by
      rw [Finset.sdiff_inter_self_right, Finset.inter_comm])
  by_cases hne : (S \ T).Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    have hTne : (T \ S).Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr ⟨a₀, ha₀⟩)
    obtain ⟨b₀, hb₀⟩ := hTne
    have hkpos : 0 < k := by
      have haS := (Finset.mem_sdiff.mp ha₀).1
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_filter.mp haS).2
    have hkm : k - 1 < m := by
      have hbnotS : ¬ b₀.1 < k := by simpa [S] using (Finset.mem_sdiff.mp hb₀).2
      have hbm : b₀.1 < m := b₀.2
      omega
    let pivot : Fin m := ⟨k - 1, hkm⟩
    have hle : ∑ a ∈ S \ T, f a ≤ (S \ T).card * f pivot := by
      calc ∑ a ∈ S \ T, f a
          ≤ ∑ _a ∈ S \ T, f pivot := Finset.sum_le_sum fun a ha ↦ by
            have haS : a.1 < k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
            exact hf.monotone (show a ≤ pivot by change a.1 ≤ k - 1; omega)
        _ = (S \ T).card * f pivot := by simp
    have hlt : (T \ S).card * f pivot < ∑ b ∈ T \ S, f b := by
      calc (T \ S).card * f pivot
          = ∑ _b ∈ T \ S, f pivot := by simp
        _ < ∑ b ∈ T \ S, f b := Finset.sum_lt_sum_of_nonempty ⟨b₀, hb₀⟩ fun b hb ↦ by
            have hbnotS : ¬ b.1 < k := by
              have h := (Finset.mem_sdiff.mp hb).2
              simpa [S] using h
            exact hf (show pivot < b by change k - 1 < b.1; omega)
    rw [hsumT, hsplitS, hsplitT]
    rw [hcard] at hle
    have hstrict : ∑ a ∈ S \ T, f a < ∑ b ∈ T \ S, f b := lt_of_le_of_lt hle hlt
    exact ⟨by omega, fun heq ↦ by omega⟩
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    have hSTeq : S = T := Finset.eq_of_subset_of_card_le hne
      (Finset.card_image_of_injective S σ.injective).le
    refine ⟨by rw [hsumT, ← hSTeq], fun _ i hi ↦ ?_⟩
    have hmem : σ i ∈ S := by
      rw [hSTeq]
      exact Finset.mem_image_of_mem σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    exact (Finset.mem_filter.mp hmem).2

/-- Lexicographic row-sum dominance: for a rectangular diagram `rectangle m n`, if
`fayersNumber (rectangle m n) α β ≠ 0` and `β ≠ α.transpose`, then `β'` is strictly greater than
`α` in the lexicographic ordering on row sums. -/
theorem rectRowSum_lex_lt_of_fayersNumber_ne_zero {m n : ℕ}
    {α : StandardYoungTableau (YoungDiagram.rectangle m n)}
    {β : StandardYoungTableau (YoungDiagram.rectangle m n).transpose}
    (hf : fayersNumber (YoungDiagram.rectangle m n) α β ≠ 0) (hne : β ≠ α.transpose) :
    toLex (rectRowSum α) <
      toLex (rectRowSum ((StandardYoungTableau.transposeEquiv (YoungDiagram.rectangle m n)).symm β))
    := by
  let μ := YoungDiagram.rectangle m n
  let τ : StandardYoungTableau μ := (StandardYoungTableau.transposeEquiv μ).symm β
  have hnot : ¬ YoungTableau.RowMeetsColumnTwice τ.toTableau α.toTableau :=
    fun h ↦ hf (fayersNumber_eq_zero_of_rowMeetsColumnTwice h)
  let γ : YoungTableau μ := fayersTableau α β hnot
  let cell (i : Fin m) (j : Fin n) : ↥μ.cells :=
    ⟨(i.1, j.1), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩
  have hrowSumγ : ∀ i : Fin m, ∑ j : Fin n, ((γ (cell i j)).val + 1) = rectRowSum τ i := by
    intro i
    let eRow : Fin n ≃ Fin n :=
      Equiv.ofBijective
        (fun j ↦ ⟨(τ.toTableau.symm (γ (cell i j))).1.2,
          (YoungDiagram.mem_rectangle_iff.mp
            ((YoungDiagram.mem_cells _).mp (τ.toTableau.symm (γ (cell i j))).2)).2⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ h ↦ by
          have hr1 : (τ.toTableau.symm (γ (cell i j₁))).1.1 = i.1 := by
            have := rowIndex_fayersTableau α β hnot (γ (cell i j₁))
            simpa [γ, YoungTableau.rowIndex_apply, YoungTableau.rowIndex_def, cell] using this.symm
          have hr2 : (τ.toTableau.symm (γ (cell i j₂))).1.1 = i.1 := by
            have := rowIndex_fayersTableau α β hnot (γ (cell i j₂))
            simpa [γ, YoungTableau.rowIndex_apply, YoungTableau.rowIndex_def, cell] using this.symm
          have hcell : τ.toTableau.symm (γ (cell i j₁)) = τ.toTableau.symm (γ (cell i j₂)) :=
            Subtype.ext (Prod.ext (hr1.trans hr2.symm) (congrArg Fin.val h))
          exact Fin.ext (congrArg (fun c : ↥μ.cells ↦ c.1.2)
            (γ.injective (τ.toTableau.symm.injective hcell))), rfl⟩)
    rw [rectRowSum_def]
    refine Fintype.sum_equiv eRow _ _ fun j ↦ ?_
    congr 1
    have hr : (τ.toTableau.symm (γ (cell i j))).1.1 = i.1 := by
      have := rowIndex_fayersTableau α β hnot (γ (cell i j))
      simpa [γ, YoungTableau.rowIndex_apply, YoungTableau.rowIndex_def, cell] using this.symm
    have hcell : cell i (eRow j) = τ.toTableau.symm (γ (cell i j)) :=
      Subtype.ext (Prod.ext hr.symm rfl)
    change (γ (cell i j)).val = (τ.toTableau (cell i (eRow j))).val
    rw [hcell, τ.toTableau.apply_symm_apply]
  let colPerm (j : Fin n) : Equiv.Perm (Fin m) :=
    Equiv.ofBijective
      (fun i ↦ ⟨(α.toTableau.symm (γ (cell i j))).1.1,
        (YoungDiagram.mem_rectangle_iff.mp
          ((YoungDiagram.mem_cells _).mp (α.toTableau.symm (γ (cell i j))).2)).1⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h ↦ by
        have hc1 : (α.toTableau.symm (γ (cell i₁ j))).1.2 = j.1 := by
          have := colIndex_fayersTableau α β hnot (γ (cell i₁ j))
          simpa [γ, YoungTableau.colIndex_apply, YoungTableau.colIndex_def, cell] using this.symm
        have hc2 : (α.toTableau.symm (γ (cell i₂ j))).1.2 = j.1 := by
          have := colIndex_fayersTableau α β hnot (γ (cell i₂ j))
          simpa [γ, YoungTableau.colIndex_apply, YoungTableau.colIndex_def, cell] using this.symm
        have hcell : α.toTableau.symm (γ (cell i₁ j)) = α.toTableau.symm (γ (cell i₂ j)) :=
          Subtype.ext (Prod.ext (congrArg Fin.val h) (hc1.trans hc2.symm))
        exact Fin.ext (congrArg (fun c : ↥μ.cells ↦ c.1.1)
          (γ.injective (α.toTableau.symm.injective hcell))), rfl⟩)
  have hγval : ∀ (i : Fin m) (j : Fin n),
      (γ (cell i j)).val + 1 = (α (cell (colPerm j i) j)).val + 1 := fun i j ↦ by
    congr 1
    have hc : (α.toTableau.symm (γ (cell i j))).1.2 = j.1 := by
      have := colIndex_fayersTableau α β hnot (γ (cell i j))
      simpa [γ, YoungTableau.colIndex_apply, YoungTableau.colIndex_def, cell] using this.symm
    have hcell : cell (colPerm j i) j = α.toTableau.symm (γ (cell i j)) :=
      Subtype.ext (Prod.ext rfl hc.symm)
    change (γ (cell i j)).val = (α.toTableau (cell (colPerm j i) j)).val
    rw [hcell, α.toTableau.apply_symm_apply]
  have hprefix : ∀ k : ℕ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), rectRowSum α i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), rectRowSum τ i := fun k ↦ by
    simp_rw [← hrowSumγ, rectRowSum_def, hγval]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter _)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (sum_lt_perm_ge (fun i : Fin m ↦ (α (cell i j)).val + 1)
      (fun _ _ h ↦ Nat.add_lt_add_right (strictMono_col_standardTableau α j h) 1)
      (colPerm j) k).1
  have hsumNe : rectRowSum α ≠ rectRowSum τ := by
    intro heq
    have hperm_id : ∀ j : Fin n, colPerm j = 1 := fun j ↦ by
      have hlt_all : ∀ (k : ℕ) (i : Fin m), i.1 < k → (colPerm j i).1 < k := fun k ↦ by
        have hsum_eq :
            (∑ j' : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k),
                ((α (cell i j')).val + 1)) =
              ∑ j' : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k),
                ((α (cell (colPerm j' i) j')).val + 1) := by
          rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [← hγval]
          rw [hrowSumγ, ← heq, rectRowSum_def]
        have hj_eq :
            (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k),
                ((α (cell i j)).val + 1)) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k),
                ((α (cell (colPerm j i) j)).val + 1) := by
          by_contra hne_j
          have hle_all : ∀ j' ∈ (Finset.univ : Finset (Fin n)),
              (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), ((α (cell i j')).val + 1)) ≤
                ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k),
                  ((α (cell (colPerm j' i) j')).val + 1) := fun j' _ ↦
            (sum_lt_perm_ge (fun i : Fin m ↦ (α (cell i j')).val + 1)
              (fun _ _ h ↦ Nat.add_lt_add_right (strictMono_col_standardTableau α j' h) 1)
              (colPerm j') k).1
          have hlt_j :
              (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), ((α (cell i j)).val + 1)) <
                ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k),
                  ((α (cell (colPerm j i) j)).val + 1) :=
            lt_of_le_of_ne (hle_all j (Finset.mem_univ j)) hne_j
          exact ne_of_lt (Finset.sum_lt_sum hle_all ⟨j, Finset.mem_univ j, hlt_j⟩) hsum_eq
        exact (sum_lt_perm_ge (fun i : Fin m ↦ (α (cell i j)).val + 1)
          (fun _ _ h ↦ Nat.add_lt_add_right (strictMono_col_standardTableau α j h) 1)
          (colPerm j) k).2 hj_eq
      ext i
      have hle : (colPerm j i).1 ≤ i.1 :=
        Nat.lt_succ_iff.mp (hlt_all (i.1 + 1) i (Nat.lt_succ_self _))
      have hge : i.1 ≤ (colPerm j i).1 := by
        by_contra hlt
        push Not at hlt
        have hinj :
            Finset.card ((Finset.univ.filter fun a : Fin m ↦ a.1 < i.1).image (colPerm j)) =
              Finset.card (Finset.univ.filter fun a : Fin m ↦ a.1 < i.1) :=
          Finset.card_image_of_injective _ (colPerm j).injective
        have hsub : (Finset.univ.filter fun a : Fin m ↦ a.1 < i.1).image (colPerm j) ⊆
            Finset.univ.filter fun a : Fin m ↦ a.1 < i.1 := by
          intro x hx
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hlt_all i.1 a (Finset.mem_filter.mp ha).2⟩
        have hfull := Finset.eq_of_subset_of_card_le hsub hinj.ge
        have hmem :
            colPerm j i ∈ (Finset.univ.filter fun a : Fin m ↦ a.1 < i.1).image (colPerm j) := by
          rw [hfull]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        obtain ⟨a, ha, hai⟩ := Finset.mem_image.mp hmem
        have : a = i := (colPerm j).injective hai
        subst this
        exact Nat.lt_irrefl _ (Finset.mem_filter.mp ha).2
      exact Nat.le_antisymm hle hge
    have hγα : γ = α.toTableau := by
      ext ⟨⟨a, b⟩, hc⟩
      have hab := YoungDiagram.mem_rectangle_iff.mp ((YoungDiagram.mem_cells _).mp hc)
      have hv := hγval ⟨a, hab.1⟩ ⟨b, hab.2⟩
      rw [hperm_id ⟨b, hab.2⟩] at hv
      exact Nat.add_right_cancel hv
    have hτα : τ = α := by
      ext ⟨⟨a, b⟩, hc⟩
      have hab := YoungDiagram.mem_rectangle_iff.mp ((YoungDiagram.mem_cells _).mp hc)
      let i : Fin m := ⟨a, hab.1⟩
      let fα : Fin n → ℕ := fun j ↦ (α (cell i j)).val
      let fτ : Fin n → ℕ := fun j ↦ (τ (cell i j)).val
      have hfα : StrictMono fα := fun _ j₂ hj ↦
        α.row_strict hj (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j₂.2⟩)
      have hfτ : StrictMono fτ := fun _ j₂ hj ↦
        τ.row_strict hj (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j₂.2⟩)
      have hrange : Set.range fτ = Set.range fα := by
        ext v; constructor
        · rintro ⟨j, rfl⟩
          have hrow : (α.toTableau.symm (τ.toTableau (cell i j))).1.1 = i.1 := by
            have h := rowIndex_fayersTableau α β hnot (τ.toTableau (cell i j))
            change YoungTableau.rowIndex γ (τ.toTableau (cell i j)) =
              YoungTableau.rowIndex τ.toTableau (τ.toTableau (cell i j)) at h
            rw [hγα, YoungTableau.rowIndex_def, YoungTableau.rowIndex_apply] at h
            exact h
          have hmem := YoungDiagram.mem_rectangle_iff.mp
            ((YoungDiagram.mem_cells _).mp (α.toTableau.symm (τ.toTableau (cell i j))).2)
          refine ⟨⟨(α.toTableau.symm (τ.toTableau (cell i j))).1.2, hmem.2⟩, ?_⟩
          have hc' : cell i ⟨(α.toTableau.symm (τ.toTableau (cell i j))).1.2, hmem.2⟩ =
              α.toTableau.symm (τ.toTableau (cell i j)) :=
            Subtype.ext (Prod.ext hrow.symm rfl)
          change (α.toTableau (cell i ⟨(α.toTableau.symm (τ.toTableau (cell i j))).1.2,
            hmem.2⟩)).val = (τ.toTableau (cell i j)).val
          rw [hc', α.toTableau.apply_symm_apply]
        · rintro ⟨j, rfl⟩
          have hrow : (τ.toTableau.symm (α.toTableau (cell i j))).1.1 = i.1 := by
            have h := rowIndex_fayersTableau α β hnot (α.toTableau (cell i j))
            change YoungTableau.rowIndex γ (α.toTableau (cell i j)) =
              YoungTableau.rowIndex τ.toTableau (α.toTableau (cell i j)) at h
            rw [hγα, YoungTableau.rowIndex_apply, YoungTableau.rowIndex_def] at h
            exact h.symm
          have hmem := YoungDiagram.mem_rectangle_iff.mp
            ((YoungDiagram.mem_cells _).mp (τ.toTableau.symm (α.toTableau (cell i j))).2)
          refine ⟨⟨(τ.toTableau.symm (α.toTableau (cell i j))).1.2, hmem.2⟩, ?_⟩
          have hc' : cell i ⟨(τ.toTableau.symm (α.toTableau (cell i j))).1.2, hmem.2⟩ =
              τ.toTableau.symm (α.toTableau (cell i j)) :=
            Subtype.ext (Prod.ext hrow.symm rfl)
          change (τ.toTableau (cell i ⟨(τ.toTableau.symm (α.toTableau (cell i j))).1.2,
            hmem.2⟩)).val = (α.toTableau (cell i j)).val
          rw [hc', τ.toTableau.apply_symm_apply]
      have hfeq : fτ = fα := (hfτ.range_inj_of_wellFoundedLT hfα).mp hrange
      exact congrFun hfeq ⟨b, hab.2⟩
    have hβα : β = α.transpose := by
      have := congrArg (StandardYoungTableau.transposeEquiv μ) hτα
      simpa [τ] using this
    exact hne hβα
  have hex : ∃ i : Fin m, rectRowSum α i ≠ rectRowSum τ i := by
    by_contra hall; push Not at hall; exact hsumNe (funext hall)
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ rectRowSum α i ≠ rectRowSum τ i
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i₀ : Fin m := S.min' hSne
  have hi₀ne : rectRowSum α i₀ ≠ rectRowSum τ i₀ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  have hi₀lt : ∀ i : Fin m, i < i₀ → rectRowSum α i = rectRowSum τ i := fun i hi ↦ by
    by_contra hne_i
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i⟩
    exact not_le_of_gt hi (S.min'_le i hmem)
  refine ⟨i₀, hi₀lt, ?_⟩
  have hle := hprefix (i₀.1 + 1)
  have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 < i₀.1 + 1) =
      insert i₀ (Finset.univ.filter fun i : Fin m ↦ i.1 < i₀.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotin : i₀ ∉ Finset.univ.filter (fun i : Fin m ↦ i.1 < i₀.1) := by simp
  rw [hfilt, Finset.sum_insert hnotin, Finset.sum_insert hnotin] at hle
  have hrest :
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < i₀.1), rectRowSum α i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < i₀.1), rectRowSum τ i :=
    Finset.sum_congr rfl fun i hi ↦ hi₀lt i (Finset.mem_filter.mp hi).2
  rw [hrest] at hle
  change rectRowSum α i₀ < rectRowSum τ i₀
  omega

/-! ### 7. Compiling Counterexample: Literal Graded-Lex Ordering vs. Amalgam/Colex at `(3, 2)` -/

/-- Explicit rational `(3, 2)` point configuration `(0,0), (1,0), (2,0), (0,1), (1,1), (2,1)`
witnessing the sign discrepancy between literal graded-lexicographic column ordering and the
Kronecker/colex ordering used in the amalgam splitting and multivariable Vandermonde formulas. -/
theorem errata_degLex_amalgam_counterexample :
    ∃ z : Fin (∏ k : Fin 2, (![3, 2] : Fin 2 → ℕ) k) → Fin 2 → ℚ,
      mvVandermondeDegLex ![3, 2] z ≠ mvVandermonde ![3, 2] z ∧
      (mvVandermonde ![3, 2] z).det = 4 ∧
      (mvVandermondeDegLex ![3, 2] z).det = -4 ∧
      (mvVandermondeDegLex ![3, 2] z).det ≠ (mvVandermonde ![3, 2] z).det := by
  let x : Fin 6 → ℚ := ![0, 1, 2, 0, 1, 2]
  let y : Fin 6 → ℚ := ![0, 0, 0, 1, 1, 1]
  let z : Fin (∏ k : Fin 2, (![3, 2] : Fin 2 → ℕ) k) → Fin 2 → ℚ :=
    fun i ↦ ![x (Fin.cast (by decide) i), y (Fin.cast (by decide) i)]
  have hdet : (mvVandermonde ![3, 2] z).det = 4 := by
    rw [det_mvVandermonde_three_two_factorizes x y (by decide) (by decide)]
    norm_num [x, y]
  have hdetDeg : (mvVandermondeDegLex ![3, 2] z).det = -4 := by
    rw [det_mvVandermondeDegLex_three_two, hdet]
  refine ⟨z, ?_, hdet, hdetDeg, by rw [hdet, hdetDeg]; norm_num⟩
  intro hmat
  have hne := congrArg Matrix.det hmat
  rw [hdetDeg, hdet] at hne
  norm_num at hne

end Papers.arxiv_2604_20390
