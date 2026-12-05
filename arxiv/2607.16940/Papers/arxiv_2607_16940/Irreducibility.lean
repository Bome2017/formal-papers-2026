module

/- Source paper attribution (adapted work):
   Adapted from: Karl Dilcher, Seon-Hong Kim, Kenneth B. Stolarsky,
   "Properties of two Chebyshev-like polynomial sequences", arXiv:2607.16940v1,
   https://arxiv.org/abs/2607.16940v1. Copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied.
-/

public import PaperLib.Algebra.Polynomial.ReciprocalIrreducibility
public import Papers.arxiv_2607_16940.Companion

import PaperLib.Algebra.Polynomial.JoukowskyLift
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevAlgebraic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Irreducibility Results for the Chebyshev-like Polynomials `p_n(z)`

Formalization of Section 6 of Karl Dilcher, Seon-Hong Kim, and Kenneth B. Stolarsky,
*"Properties of two Chebyshev-like polynomial sequences"* (`arXiv:2607.16940v1`), establishing the
irreducibility over `ℚ` of `p_{p - 2}(x)` for every odd prime `p` via the Cafure--Cesaratto
reciprocal irreducibility criterion, exact integer content formulas for `p_n`, `p_{n - 1}`, and
`q_n`, explicit binomial and Chebyshev expansions of the odd-index Joukowsky image polynomials
`f_{2m + 1}(x)` (together with the auxiliary alternating binomial sum identities), and the
reversed `p`-Eisenstein property of `f_{p - 2}(x)`.

## Main declarations

* Symmetric decomposition, image-polynomial bridge, and Cafure--Cesaratto reduction
  (Section 6, equations (6.2), (6.3), Lemma 6.2, equation (6.4), Theorem 6.3):
  `Papers.arxiv_2607_16940.pPoly_eq_sum_symm_pow`,
  `Papers.arxiv_2607_16940.eval_pPoly_eq_sum_symm_zpow`,
  `Papers.arxiv_2607_16940.reciprocalTrace_pPoly_map`,
  `Papers.arxiv_2607_16940.reciprocalLift_reciprocalTrace_pPoly`,
  `Papers.arxiv_2607_16940.eval_pPoly_eq_reciprocalTrace`,
  `Papers.arxiv_2607_16940.existsUnique_reciprocalLift_eq_pPoly`,
  `Papers.arxiv_2607_16940.reciprocalTrace_pPoly_eq_sum_chebyshevC`,
  `Papers.arxiv_2607_16940.reciprocalTrace_pPoly_eq_sum_chebyshevT_rat`,
  `Papers.arxiv_2607_16940.irreducible_pPoly_rat_of_irreducible_reciprocalTrace` (building on
  `Polynomial.reciprocalTrace_eq_sum_chebyshevT_rat` and
  `Polynomial.IsSelfReciprocal.irreducible_map_rat_of_irreducible_reciprocalTrace`).
* Integer content of `p_n`, `p_{n - 1}`, and `q_n` (Lemma 6.4, equations (6.5), (6.6), (6.6a),
  (6.7)–(6.9), and Remark):
  `Papers.arxiv_2607_16940.mul_coeff_two_mul_pPoly_eq_choose`,
  `Papers.arxiv_2607_16940.coeff_two_mul_pPoly_eq_choose_rat`,
  `Papers.arxiv_2607_16940.not_dvd_coeff_two_mul_pPoly_of_odd_prime`,
  `Papers.arxiv_2607_16940.content_pPoly_of_odd`,
  `Papers.arxiv_2607_16940.isPrimitive_pPoly_of_mod_four_eq_one`,
  `Papers.arxiv_2607_16940.content_pPoly_pred_of_odd`, `Papers.arxiv_2607_16940.content_qPoly`.
* Odd-index image polynomials `f_{2m + 1}`, Table 3, and alternating binomial identities
  (Lemma 6.5, equation (6.19), Lemma 6.6, equations (6.10), (6.11), (6.20)–(6.28)):
  `Papers.arxiv_2607_16940.fPoly`, `Papers.arxiv_2607_16940.fPoly_def`,
  `Papers.arxiv_2607_16940.fPoly_map`, `Papers.arxiv_2607_16940.fPoly_rat_eq`,
  `Papers.arxiv_2607_16940.coeff_two_mul_fPoly`,
  `Papers.arxiv_2607_16940.coeff_two_mul_add_one_fPoly`,
  `Papers.arxiv_2607_16940.coeff_two_mul_sub_one_fPoly`,
  `Papers.arxiv_2607_16940.coeff_zero_fPoly`, `Papers.arxiv_2607_16940.coeff_top_fPoly`,
  `Papers.arxiv_2607_16940.natDegree_fPoly_le`, `Papers.arxiv_2607_16940.natDegree_fPoly`,
  `Papers.arxiv_2607_16940.leadingCoeff_fPoly`, `Papers.arxiv_2607_16940.sixteen_mul_fPoly`,
  `Papers.arxiv_2607_16940.reciprocalLift_fPoly`,
  `Papers.arxiv_2607_16940.reciprocalTrace_pPoly_odd`,
  `Papers.arxiv_2607_16940.reciprocalTrace_pPoly_odd_rat_eq`,
  `Papers.arxiv_2607_16940.eval_pPoly_odd_eq_fPoly`,
  `Papers.arxiv_2607_16940.fPoly_rat_eq_chebyshevT_even_odd`,
  `Papers.arxiv_2607_16940.sum_alternating_choose_S3_eq`,
  `Papers.arxiv_2607_16940.sum_alternating_choose_even_eq`,
  `Papers.arxiv_2607_16940.sum_alternating_choose_odd_eq`, and `Papers.arxiv_2607_16940.fPoly_zero`
  through `Papers.arxiv_2607_16940.fPoly_four`.
* Reversed Eisenstein property of `f_{p - 2}` and irreducibility of `p_{p - 2}`
  (Theorem 6.7, Theorem 6.1):
  `Papers.arxiv_2607_16940.isReversedEisensteinAt_fPoly_sub_three_div_two`,
  `Papers.arxiv_2607_16940.isReversedEisensteinAt_reciprocalTrace_pPoly_sub_two`,
  `Papers.arxiv_2607_16940.irreducible_fPoly_sub_three_div_two_rat`,
  `Papers.arxiv_2607_16940.irreducible_reciprocalTrace_pPoly_sub_two_rat`,
  `Papers.arxiv_2607_16940.irreducible_primPart_pPoly_sub_two_int`,
  `Papers.arxiv_2607_16940.irreducible_pPoly_sub_two_int_of_mod_four_eq_three`,
  `Papers.arxiv_2607_16940.irreducible_map_rat_pPoly_sub_two`,
  `Papers.arxiv_2607_16940.irreducible_pPoly_sub_two_rat`,
  `Papers.arxiv_2607_16940.irreducible_pPoly_one_rat`,
  `Papers.arxiv_2607_16940.irreducible_pPoly_three_rat`,
  `Papers.arxiv_2607_16940.irreducible_pPoly_five_rat`,
  `Papers.arxiv_2607_16940.not_irreducible_pPoly_three_int`.

## Source correspondence

* `chebyshev-like8.tex`:
  * Section 6: Theorem 6.1, equations (6.2), (6.3), Lemma 6.2 (equation (6.4)), Theorem 6.3,
    Lemma 6.4 (equations (6.5), (6.6), (6.6a), (6.7)–(6.9)), Remark (`cont(p_{n-1})`,
    `cont(q_n)`), Lemma 6.5 (equations (6.19)–(6.28)), Lemma 6.6 (equations (6.10), (6.11)),
    Table 3, and Theorem 6.7.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2607_16940

open Polynomial

/-! ### Image Polynomials, Chebyshev Trace Expansion, and Cafure--Cesaratto Reduction -/
section ImagePolynomialBridge

private lemma reciprocalLift_reciprocalTrace_pPoly_int (n : ℕ) :
    Polynomial.reciprocalLift n (Polynomial.reciprocalTrace n (pPoly ℤ n)) = pPoly ℤ n :=
  Polynomial.reciprocalLift_reciprocalTrace (isSelfReciprocal_pPoly_int n) (natDegree_pPoly ℤ n)

private lemma reciprocalTrace_pPoly_eq_map_int (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.reciprocalTrace n (pPoly R n) =
      (Polynomial.reciprocalTrace n (pPoly ℤ n)).map (Int.castRingHom R) := by
  set Q : R[X] := (Polynomial.reciprocalTrace n (pPoly ℤ n)).map (Int.castRingHom R)
  have hQ_deg : Q.natDegree ≤ n :=
    natDegree_map_le.trans (Polynomial.natDegree_reciprocalTrace_le n _)
  have hlift : Polynomial.reciprocalLift n Q = pPoly R n := by
    rw [← Polynomial.reciprocalLift_map, reciprocalLift_reciprocalTrace_pPoly_int, pPoly_map]
  rw [← hlift, Polynomial.reciprocalTrace_reciprocalLift hQ_deg]

/-- The Joukowsky image polynomial `Polynomial.reciprocalTrace n (pPoly R n)` commutes with
ring homomorphisms `f : R →+* S` between commutative rings. -/
theorem reciprocalTrace_pPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (Polynomial.reciprocalTrace n (pPoly R n)).map f =
      Polynomial.reciprocalTrace n (pPoly S n) := by
  rw [reciprocalTrace_pPoly_eq_map_int R n, reciprocalTrace_pPoly_eq_map_int S n,
    Polynomial.map_map, Subsingleton.elim (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

/-- Polynomial Joukowsky identity `reciprocalLift n (reciprocalTrace n (pPoly R n)) = pPoly R n`
over any commutative ring `R`. -/
theorem reciprocalLift_reciprocalTrace_pPoly (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.reciprocalLift n (Polynomial.reciprocalTrace n (pPoly R n)) = pPoly R n := by
  rw [reciprocalTrace_pPoly_eq_map_int, ← Polynomial.reciprocalLift_map,
    reciprocalLift_reciprocalTrace_pPoly_int, pPoly_map]

/-- Evaluated Joukowsky image-polynomial equation `p_n(z) = z^n f_n(z + z⁻¹)` for `z ≠ 0` over
any field `K`, where `f_n = Polynomial.reciprocalTrace n (pPoly K n)`. -/
theorem eval_pPoly_eq_reciprocalTrace {K : Type*} [Field K] (n : ℕ) {z : K} (hz : z ≠ 0) :
    (pPoly K n).eval z =
      z ^ n * (Polynomial.reciprocalTrace n (pPoly K n)).eval (z + z⁻¹) := by
  conv_lhs => rw [← reciprocalLift_reciprocalTrace_pPoly K n]
  exact Polynomial.eval_reciprocalLift (Polynomial.natDegree_reciprocalTrace_le n _) hz

/-- Uniqueness of the degree-`n` Joukowsky image polynomial lifting to `pPoly R n` over any
characteristic-zero commutative ring `R`. -/
theorem existsUnique_reciprocalLift_eq_pPoly (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    ∃! f : R[X], f.natDegree = n ∧ Polynomial.reciprocalLift n f = pPoly R n :=
  Polynomial.existsUnique_reciprocalLift_eq (isSelfReciprocal_pPoly R n) (natDegree_pPoly R n)

/-- Vieta--Lucas Chebyshev expansion of the image polynomial
`Polynomial.reciprocalTrace n (pPoly R n)` over any commutative ring `R`. -/
theorem reciprocalTrace_pPoly_eq_sum_chebyshevC (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.reciprocalTrace n (pPoly R n) =
      Polynomial.C ((pPoly R n).coeff n) +
        ∑ k ∈ Finset.Icc 1 n,
          Polynomial.C ((pPoly R n).coeff (n + k)) * Polynomial.Chebyshev.C R k := by
  have hint := Polynomial.reciprocalTrace_eq_sum_chebyshevC
    (isSelfReciprocal_pPoly_int n) (natDegree_pPoly ℤ n)
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hint
  rw [← reciprocalTrace_pPoly_eq_map_int] at hmap
  rw [hmap, Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum]
  have hc : ∀ m : ℕ, (Int.castRingHom R) ((pPoly ℤ n).coeff m) = (pPoly R n).coeff m := fun m ↦ by
    rw [← pPoly_map (Int.castRingHom R) n, coeff_map]
  rw [hc n]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, hc (n + k), Polynomial.Chebyshev.map_C]

/-- Symmetric monomial grouping of `pPoly R n` pairing `X^{n + k}` and `X^{n - k}` around the
central term `X^n` over any commutative ring `R`. -/
theorem pPoly_eq_sum_symm_pow (R : Type*) [CommRing R] (n : ℕ) :
    pPoly R n =
      Polynomial.C ((pPoly R n).coeff n) * X ^ n +
        ∑ k ∈ Finset.Icc 1 n,
          Polynomial.C ((pPoly R n).coeff (n + k)) * (X ^ (n + k) + X ^ (n - k)) := by
  conv_lhs =>
    rw [← reciprocalLift_reciprocalTrace_pPoly R n, reciprocalTrace_pPoly_eq_sum_chebyshevC,
      show Polynomial.C ((pPoly R n).coeff n) = Polynomial.C ((pPoly R n).coeff n) * 1 by simp,
      map_add, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, Polynomial.reciprocalLift_one_eq_X_pow,
      map_sum]
  refine congrArg (Polynomial.C ((pPoly R n).coeff n) * X ^ n + ·)
    (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul, Polynomial.reciprocalLift_chebyshevC hk_le]

/-- Symmetric Laurent evaluation formula for `pPoly K n` at `z ≠ 0` over any field `K`. -/
theorem eval_pPoly_eq_sum_symm_zpow {K : Type*} [Field K] (n : ℕ) {z : K} (hz : z ≠ 0) :
    (pPoly K n).eval z =
      z ^ n * ((pPoly K n).coeff n +
        ∑ k ∈ Finset.Icc 1 n, (pPoly K n).coeff (n + k) * (z ^ k + (z⁻¹) ^ k)) := by
  conv_lhs => rw [pPoly_eq_sum_symm_pow]
  rw [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum, mul_add,
    mul_comm ((pPoly K n).coeff n) (z ^ n), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X]
  have hsub : z ^ (n - k) = z ^ n * (z⁻¹) ^ k := by
    calc z ^ (n - k) = z ^ (n - k) * (z * z⁻¹) ^ k := by rw [mul_inv_cancel₀ hz, one_pow, mul_one]
      _ = z ^ (n - k + k) * (z⁻¹) ^ k := by rw [mul_pow, ← mul_assoc, ← pow_add]
      _ = z ^ n * (z⁻¹) ^ k := by rw [Nat.sub_add_cancel hk_le]
  rw [pow_add, hsub]; ring

/-- Chebyshev first-kind representation of the rational image polynomial
`Polynomial.reciprocalTrace n (pPoly ℚ n)` in terms of `T_k(x / 2)`. -/
theorem reciprocalTrace_pPoly_eq_sum_chebyshevT_rat (n : ℕ) :
    Polynomial.reciprocalTrace n (pPoly ℚ n) =
      Polynomial.C ((pPoly ℚ n).coeff n) +
        2 * ∑ k ∈ Finset.Icc 1 n,
          Polynomial.C ((pPoly ℚ n).coeff (n + k)) *
            (Polynomial.Chebyshev.T ℚ k).comp (Polynomial.C (1 / 2 : ℚ) * X) :=
  Polynomial.reciprocalTrace_eq_sum_chebyshevT_rat (isSelfReciprocal_pPoly_rat n)
    (natDegree_pPoly ℚ n)

private lemma isSelfReciprocal_primPart_of_isSelfReciprocal {P : ℤ[X]}
    (hP : P.IsSelfReciprocal) : P.primPart.IsSelfReciprocal := by
  by_cases h0 : P = 0
  · subst h0; rw [primPart_zero]; exact Polynomial.isSelfReciprocal_one
  have hC_ne : (Polynomial.C P.content : ℤ[X]) ≠ 0 :=
    C_ne_zero.mpr (mt content_eq_zero_iff.mp h0)
  rw [Polynomial.isSelfReciprocal_iff]
  apply mul_left_cancel₀ hC_ne
  calc Polynomial.C P.content * P.primPart.reverse
      = (Polynomial.C P.content).reverse * P.primPart.reverse := by rw [reverse_C]
    _ = (Polynomial.C P.content * P.primPart).reverse := (reverse_mul_of_domain _ _).symm
    _ = P.reverse := by rw [← P.eq_C_content_mul_primPart]
    _ = Polynomial.C P.content * P.primPart := by
        rw [hP.reverse_eq]; exact P.eq_C_content_mul_primPart

/-- Cafure--Cesaratto irreducibility reduction specialized to `pPoly ℚ n`: if the rational image
polynomial `Polynomial.reciprocalTrace n (pPoly ℚ n)` is irreducible over `ℚ` and at least one of
`|((pPoly ℤ n).primPart.eval 1)|` or `|((pPoly ℤ n).primPart.eval (-1))|` is not a square in `ℕ`,
then `pPoly ℚ n` is irreducible over `ℚ`. -/
theorem irreducible_pPoly_rat_of_irreducible_reciprocalTrace {n : ℕ}
    (hirr : Irreducible (Polynomial.reciprocalTrace n (pPoly ℚ n)))
    (hsq : ¬ IsSquare ((pPoly ℤ n).primPart.eval 1).natAbs ∨
      ¬ IsSquare ((pPoly ℤ n).primPart.eval (-1)).natAbs) :
    Irreducible (pPoly ℚ n) := by
  set P := pPoly ℤ n
  set P₀ := P.primPart
  have hc_ne : (P.content : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp (pPoly_ne_zero ℤ n))
  have hunit : IsUnit (Polynomial.C (P.content : ℚ)) := isUnit_C.mpr hc_ne.isUnit
  have hP₀_sr : P₀.IsSelfReciprocal :=
    isSelfReciprocal_primPart_of_isSelfReciprocal (isSelfReciprocal_pPoly_int n)
  have hP₀_prim : P₀.IsPrimitive := isPrimitive_primPart P
  have hP₀_deg : P₀.natDegree = 2 * n := (natDegree_primPart P).trans (natDegree_pPoly ℤ n)
  have htr_rel : Polynomial.reciprocalTrace n (pPoly ℚ n) =
      Polynomial.C (P.content : ℚ) * (Polynomial.reciprocalTrace n P₀).map (Int.castRingHom ℚ) := by
    rw [← reciprocalTrace_pPoly_map (Int.castRingHom ℚ) n]
    have hsmul : P = P.content • P₀ := by rw [smul_eq_C_mul]; exact P.eq_C_content_mul_primPart
    conv_lhs => rw [show pPoly ℤ n = P from rfl, hsmul]
    rw [map_smul, smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, eq_intCast]
  have htr_irr : Irreducible ((Polynomial.reciprocalTrace n P₀).map (Int.castRingHom ℚ)) :=
    (associated_unit_mul_left _ _ hunit).irreducible (htr_rel ▸ hirr)
  have hP₀_irr : Irreducible (P₀.map (Int.castRingHom ℚ)) :=
    hP₀_sr.irreducible_map_rat_of_irreducible_reciprocalTrace hP₀_prim hP₀_deg htr_irr hsq
  have hP_rat : pPoly ℚ n = Polynomial.C (P.content : ℚ) * P₀.map (Int.castRingHom ℚ) := by
    rw [← pPoly_map (Int.castRingHom ℚ) n]
    conv_lhs => rw [show pPoly ℤ n = P from rfl, P.eq_C_content_mul_primPart]
    rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast]
  rw [hP_rat]
  exact (associated_unit_mul_left _ _ hunit).symm.irreducible hP₀_irr

end ImagePolynomialBridge

/-! ### Lemma 6.4 and Remark: Content of `p_n(z)`, `p_{n - 1}(z)`, and `q_n(z)` -/
section ContentOfChebyshevLike

private lemma odd_mul_choose_two_mul_add_two (n j : ℕ) :
    ((2 * j + 1 : ℕ) : ℤ) * ((2 * n + 2).choose (2 * j + 1) : ℤ) =
      2 * ((n : ℤ) + 1) * ((2 * n + 1).choose (2 * j) : ℤ) := by
  have hnat : (2 * j + 1) * (2 * n + 2).choose (2 * j + 1) =
      2 * (n + 1) * (2 * n + 1).choose (2 * j) := by
    have h := Nat.add_one_mul_choose_eq (2 * n + 1) (2 * j); linarith
  exact_mod_cast hnat

/-- Cleared integer binomial identity for the even-index coefficients of `pPoly ℤ n`:
`2 * (2j + 1) * a_{2j}^{(n)} = (n + 2)(n + 1) * choose (2n + 1) (2j)` for `j ≤ n`. -/
theorem mul_coeff_two_mul_pPoly_eq_choose {n j : ℕ} (hj : j ≤ n) :
    2 * (2 * j + 1 : ℤ) * (pPoly ℤ n).coeff (2 * j) =
      (n + 2 : ℤ) * (n + 1 : ℤ) * ((2 * n + 1).choose (2 * j) : ℤ) := by
  have hc := four_mul_coeff_two_mul_pPoly hj
  have habs := odd_mul_choose_two_mul_add_two n j
  push_cast at habs
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
  calc 2 * (2 * (2 * (j : ℤ) + 1) * (pPoly ℤ n).coeff (2 * j))
      = (2 * (j : ℤ) + 1) * (4 * (pPoly ℤ n).coeff (2 * j)) := by ring
    _ = ((n : ℤ) + 2) * ((2 * (j : ℤ) + 1) * ((2 * n + 2).choose (2 * j + 1) : ℤ)) := by
          rw [hc]; ring
    _ = 2 * (((n : ℤ) + 2) * ((n : ℤ) + 1) * ((2 * n + 1).choose (2 * j) : ℤ)) := by
          rw [habs]; ring

/-- Rational binomial formula for the even-index coefficients of `pPoly ℚ n`:
`a_{2j}^{(n)} = ((n + 2)(n + 1) / (2(2j + 1))) * choose (2n + 1) (2j)` for `j ≤ n`. -/
theorem coeff_two_mul_pPoly_eq_choose_rat {n j : ℕ} (hj : j ≤ n) :
    (pPoly ℚ n).coeff (2 * j) =
      ((n + 2 : ℚ) * (n + 1 : ℚ) / (2 * (2 * j + 1 : ℚ))) *
        ((2 * n + 1).choose (2 * j) : ℚ) := by
  rw [← pPoly_map (Int.castRingHom ℚ) n, coeff_map, eq_intCast]
  have hc : (2 * (2 * (j : ℚ) + 1)) * ((pPoly ℤ n).coeff (2 * j) : ℚ) =
      ((n : ℚ) + 2) * ((n : ℚ) + 1) * ((2 * n + 1).choose (2 * j) : ℚ) := by
    exact_mod_cast mul_coeff_two_mul_pPoly_eq_choose hj
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : (2 * (2 * (j : ℚ) + 1)) ≠ 0),
    mul_comm _ (2 * (2 * (j : ℚ) + 1))]
  exact hc

private lemma choose_mul_pow_sub_one_modEq_one {p : ℕ} [Fact p.Prime] {c : ℕ} (hc : 1 ≤ c)
    (α : ℕ) :
    (c * p ^ α - 1).choose (p ^ α - 1) ≡ 1 [MOD p] := by
  have hp : p.Prime := Fact.out
  have hp_pos : 1 ≤ p := hp.pos
  induction α with
  | zero => simp [Nat.ModEq.refl]
  | succ α ih =>
    have hpα : 1 ≤ p ^ α := Nat.one_le_pow α p hp_pos
    have hcpα : 1 ≤ c * p ^ α := Nat.mul_pos hc hpα
    have hpα1 : 1 ≤ p ^ (α + 1) := Nat.one_le_pow (α + 1) p hp_pos
    have hcpα1 : 1 ≤ c * p ^ (α + 1) := Nat.mul_pos hc hpα1
    have hA : c * p ^ (α + 1) - 1 = (p - 1) + p * (c * p ^ α - 1) := by
      zify [hp_pos, hcpα, hcpα1]; rw [pow_succ]; ring
    have hB : p ^ (α + 1) - 1 = (p - 1) + p * (p ^ α - 1) := by
      zify [hp_pos, hpα, hpα1]; rw [pow_succ]; ring
    have hlt : p - 1 < p := by omega
    have hA_mod : (c * p ^ (α + 1) - 1) % p = p - 1 := by
      rw [hA, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hA_div : (c * p ^ (α + 1) - 1) / p = c * p ^ α - 1 := by
      rw [hA, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hlt, zero_add]
    have hB_mod : (p ^ (α + 1) - 1) % p = p - 1 := by
      rw [hB, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hB_div : (p ^ (α + 1) - 1) / p = p ^ α - 1 := by
      rw [hB, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hlt, zero_add]
    calc (c * p ^ (α + 1) - 1).choose (p ^ (α + 1) - 1)
        ≡ ((c * p ^ (α + 1) - 1) % p).choose ((p ^ (α + 1) - 1) % p) *
            ((c * p ^ (α + 1) - 1) / p).choose ((p ^ (α + 1) - 1) / p) [MOD p] :=
          Choose.choose_modEq_choose_mod_mul_choose_div_nat
      _ = (c * p ^ α - 1).choose (p ^ α - 1) := by
          rw [hA_mod, hB_mod, hA_div, hB_div, Nat.choose_self, one_mul]
      _ ≡ 1 [MOD p] := ih

/-- Lucas-congruence non-divisibility step: if `p` is a prime with `p ^ α ∣ n + 1` and
`¬ p ^ (α + 1) ∣ n + 1` (`1 ≤ α`), then at `2 * j + 1 = p ^ α`, `p` does not divide
`(pPoly ℤ n).coeff (2 * j)`. -/
theorem not_dvd_coeff_two_mul_pPoly_of_odd_prime {n p α j : ℕ} (hp : Nat.Prime p)
    (hα : 1 ≤ α) (hdvd : p ^ α ∣ n + 1) (hndvd : ¬ p ^ (α + 1) ∣ n + 1)
    (hj : 2 * j + 1 = p ^ α) :
    ¬ (p : ℤ) ∣ (pPoly ℤ n).coeff (2 * j) := by
  obtain ⟨B, hB⟩ := hdvd
  have hB_pos : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with rfl | hpos
    · simp at hB
    · exact hpos
  have hj_le : j ≤ n := by
    have hle : p ^ α ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) ⟨B, hB⟩; omega
  have hc := mul_coeff_two_mul_pPoly_eq_choose hj_le
  have hpα_ne : ((p ^ α : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero α hp.ne_zero)
  have hrel : 2 * (pPoly ℤ n).coeff (2 * j) =
      (n + 2 : ℤ) * (B : ℤ) * ((2 * n + 1).choose (2 * j) : ℤ) := by
    apply mul_left_cancel₀ hpα_ne
    have hj_int : (2 * (j : ℤ) + 1) = ((p ^ α : ℕ) : ℤ) := by exact_mod_cast hj
    have hn_int : ((n : ℤ) + 1) = ((p ^ α : ℕ) : ℤ) * (B : ℤ) := by exact_mod_cast hB
    calc ((p ^ α : ℕ) : ℤ) * (2 * (pPoly ℤ n).coeff (2 * j))
        = 2 * (2 * (j : ℤ) + 1) * (pPoly ℤ n).coeff (2 * j) := by rw [hj_int]; ring
      _ = ((n : ℤ) + 2) * ((n : ℤ) + 1) * ((2 * n + 1).choose (2 * j) : ℤ) := hc
      _ = ((p ^ α : ℕ) : ℤ) * (((n : ℤ) + 2) * (B : ℤ) * ((2 * n + 1).choose (2 * j) : ℤ)) := by
            rw [hn_int]; ring
  intro hp_dvd
  have hp_dvd_lhs : (p : ℤ) ∣ 2 * (pPoly ℤ n).coeff (2 * j) := dvd_mul_of_dvd_right hp_dvd 2
  rw [hrel] at hp_dvd_lhs
  have hp_dvd_nat : p ∣ (n + 2) * B * (2 * n + 1).choose (2 * j) :=
    Int.ofNat_dvd.mp (by simpa [Nat.cast_mul, Nat.cast_add] using hp_dvd_lhs)
  rcases hp.dvd_mul.mp hp_dvd_nat with hp_n2B | hp_choose
  · rcases hp.dvd_mul.mp hp_n2B with ⟨v, hv⟩ | ⟨C, rfl⟩
    · obtain ⟨u, hu⟩ : p ∣ n + 1 := (dvd_pow_self p (by omega : α ≠ 0)).trans ⟨B, hB⟩
      have hsub : p * (v - u) = 1 := by rw [Nat.mul_sub, ← hv, ← hu]; omega
      exact hp.not_dvd_one ⟨v - u, hsub.symm⟩
    · exact hndvd ⟨C, by rw [hB, pow_succ]; ring⟩
  · let : Fact p.Prime := ⟨hp⟩
    have h2n1 : 2 * n + 1 = (2 * B) * p ^ α - 1 := by
      have h2 : 2 * (n + 1) = (2 * B) * p ^ α := by rw [hB]; ring
      omega
    have h2j : 2 * j = p ^ α - 1 := by omega
    have hmod := choose_mul_pow_sub_one_modEq_one (p := p) (c := 2 * B) (by omega) α
    rw [← h2n1, ← h2j, Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp hp_choose,
      Nat.mod_eq_of_lt hp.one_lt] at hmod
    exact zero_ne_one hmod

private lemma isCoprime_two_pow_odd {u : ℕ} (hu : Odd u) (r : ℕ) :
    IsCoprime ((2 : ℤ) ^ r) (u : ℤ) := by
  obtain ⟨t, rfl⟩ := hu
  have h2 : IsCoprime (2 : ℤ) ((2 * t + 1 : ℕ) : ℤ) := ⟨-(t : ℤ), 1, by push_cast; ring⟩
  exact h2.pow_left

private lemma content_dvd_eval (P : ℤ[X]) (x : ℤ) : P.content ∣ P.eval x := by
  refine ⟨P.primPart.eval x, ?_⟩
  conv_lhs => rw [P.eq_C_content_mul_primPart, eval_mul, eval_C]

private lemma dvd_two_pow_of_dvd_two_pow_and_mul_odd {d : ℤ} {N s u : ℕ}
    (hdN : d ∣ (2 : ℤ) ^ N) (hu : Odd u) (hds : d ∣ (2 : ℤ) ^ s * (u : ℤ)) :
    d ∣ (2 : ℤ) ^ s := by
  obtain ⟨w, hw⟩ := hdN
  have hcop_prod : IsCoprime (d * w) (u : ℤ) := hw ▸ isCoprime_two_pow_odd hu N
  exact hcop_prod.of_mul_left_left.dvd_of_dvd_mul_right hds

private lemma content_eq_two_pow_of_dvd {P : ℤ[X]} {s : ℕ}
    (h_le : P.content ∣ (2 : ℤ) ^ s) (h_ge : ∀ i, (2 : ℤ) ^ s ∣ P.coeff i) :
    P.content = (2 : ℤ) ^ s := by
  have hdvd : (2 : ℤ) ^ s ∣ P.content := by
    rw [content_eq_gcd_range_succ, Finset.dvd_gcd_iff]; exact fun i _ ↦ h_ge i
  exact dvd_antisymm_of_normalize_eq normalize_content
    (Int.normalize_of_nonneg (by positivity)) h_le hdvd

private lemma two_pow_pred_cast_and_div {k u v : ℕ} (hk : 1 ≤ k) :
    ((2 ^ k * u : ℕ) : ℤ) = 2 * (2 : ℤ) ^ (k - 1) * (u : ℤ) ∧
      (2 ^ k * u) * v / 2 = 2 ^ (k - 1) * (u * v) := by
  have hk2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  refine ⟨by rw [hk2]; push_cast; ring, ?_⟩
  rw [hk2, show 2 * 2 ^ (k - 1) * u * v = 2 * (2 ^ (k - 1) * (u * v)) by ring,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Exact integer content of `pPoly ℤ n` for odd `n`: writing `n + 1 = 2 ^ k * m` with `1 ≤ k`
and `m` odd, `(pPoly ℤ n).content = 2 ^ (k - 1)`. -/
theorem content_pPoly_of_odd {n k m : ℕ} (hn : Odd n) (hk : 1 ≤ k) (hm : Odd m)
    (heq : n + 1 = 2 ^ k * m) :
    (pPoly ℤ n).content = (2 : ℤ) ^ (k - 1) := by
  obtain ⟨hcast, hdiv⟩ := two_pow_pred_cast_and_div (u := m) (v := n + 2) hk
  have hn1_int : ((n : ℤ) + 1) = 2 * (2 : ℤ) ^ (k - 1) * (m : ℤ) := by
    have h : ((n + 1 : ℕ) : ℤ) = ((2 ^ k * m : ℕ) : ℤ) := congrArg Nat.cast heq
    push_cast at h; exact h.trans hcast
  refine content_eq_two_pow_of_dvd ?_ fun i ↦ ?_
  · have hd_m1 : (pPoly ℤ n).content ∣ (2 : ℤ) ^ (2 * n) := by
      simpa [eval_neg_one_pPoly] using content_dvd_eval (pPoly ℤ n) (-1)
    have hd_c0 : (pPoly ℤ n).content ∣ (2 : ℤ) ^ (k - 1) * ((m * (n + 2) : ℕ) : ℤ) := by
      have h0 := content_dvd_coeff (p := pPoly ℤ n) 0
      rwa [coeff_zero_pPoly, heq, hdiv, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h0
    have hodd_prod : Odd (m * (n + 2)) := hm.mul (by obtain ⟨t, rfl⟩ := hn; exact ⟨t + 1, by ring⟩)
    exact dvd_two_pow_of_dvd_two_pow_and_mul_odd hd_m1 hodd_prod hd_c0
  · by_cases hi : i ≤ 2 * n
    · rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [← two_mul] at hi ⊢
        have hc := mul_coeff_two_mul_pPoly_eq_choose (by omega : j ≤ n)
        rw [hn1_int] at hc
        have hrel : ((2 * j + 1 : ℕ) : ℤ) * (pPoly ℤ n).coeff (2 * j) =
            (2 : ℤ) ^ (k - 1) * (((n : ℤ) + 2) * (m : ℤ) * ((2 * n + 1).choose (2 * j) : ℤ)) :=
          mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (by push_cast; linear_combination hc)
        exact (isCoprime_two_pow_odd ⟨j, rfl⟩ (k - 1)).dvd_of_dvd_mul_left ⟨_, hrel⟩
      · have hc := two_mul_coeff_two_mul_add_one_pPoly (by omega : j < n)
        have habs := odd_mul_choose_two_mul_add_two n j
        have hrel : (((2 * j + 1) * (2 * j + 3) : ℕ) : ℤ) * (pPoly ℤ n).coeff (2 * j + 1) =
            (2 : ℤ) ^ (k - 1) * (2 * ((n : ℤ) + 2) * ((n : ℤ) - (j : ℤ)) * (m : ℤ) *
              ((2 * n + 1).choose (2 * j) : ℤ)) := by
          apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
          calc 2 * ((((2 * j + 1) * (2 * j + 3) : ℕ) : ℤ) * (pPoly ℤ n).coeff (2 * j + 1))
              = ((2 * j + 1 : ℕ) : ℤ) *
                  (2 * (2 * (j : ℤ) + 3) * (pPoly ℤ n).coeff (2 * j + 1)) := by push_cast; ring
            _ = ((n : ℤ) + 2) * ((n : ℤ) - (j : ℤ)) *
                  (((2 * j + 1 : ℕ) : ℤ) * ((2 * n + 2).choose (2 * j + 1) : ℤ)) := by rw [hc]; ring
            _ = 2 * ((2 : ℤ) ^ (k - 1) * (2 * ((n : ℤ) + 2) * ((n : ℤ) - (j : ℤ)) * (m : ℤ) *
                  ((2 * n + 1).choose (2 * j) : ℤ))) := by rw [habs, hn1_int]; ring
        have hodd_prod : Odd ((2 * j + 1) * (2 * j + 3)) := Odd.mul ⟨j, rfl⟩ ⟨j + 1, by ring⟩
        exact (isCoprime_two_pow_odd hodd_prod (k - 1)).dvd_of_dvd_mul_left ⟨_, hrel⟩
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_pPoly_le ℤ n).trans_lt (not_le.mp hi))]
      exact dvd_zero _

/-- When `n ≡ 1 (mod 4)`, `pPoly ℤ n` has content `1` and is therefore primitive in `ℤ[X]`. -/
theorem isPrimitive_pPoly_of_mod_four_eq_one {n : ℕ} (hn : n % 4 = 1) :
    (pPoly ℤ n).IsPrimitive := by
  have hodd_n : Odd n := ⟨2 * (n / 4), by omega⟩
  have hodd_m : Odd (2 * (n / 4) + 1) := ⟨n / 4, rfl⟩
  have heq : n + 1 = 2 ^ 1 * (2 * (n / 4) + 1) := by omega
  rw [isPrimitive_iff_content_eq_one, content_pPoly_of_odd hodd_n (le_refl 1) hodd_m heq]; rfl

/-- Exact integer content of `pPoly ℤ (n - 1)` for odd `n`: writing `n + 1 = 2 ^ k * m` with
`1 ≤ k` and `m` odd, `(pPoly ℤ (n - 1)).content = 2 ^ (k - 1)`. -/
theorem content_pPoly_pred_of_odd {n k m : ℕ} (hn : Odd n) (hk : 1 ≤ k) (hm : Odd m)
    (heq : n + 1 = 2 ^ k * m) :
    (pPoly ℤ (n - 1)).content = (2 : ℤ) ^ (k - 1) := by
  have hn_pos : 1 ≤ n := by obtain ⟨t, rfl⟩ := hn; omega
  set n' := n - 1
  have hn'_add_one : n' + 1 = n := Nat.sub_add_cancel hn_pos
  have hn'_add_two : n' + 2 = 2 ^ k * m := by omega
  obtain ⟨hcast, hdiv⟩ := two_pow_pred_cast_and_div (u := m) (v := n) hk
  have hn'2_int : ((n' : ℤ) + 2) = 2 * (2 : ℤ) ^ (k - 1) * (m : ℤ) := by
    have h : ((n' + 2 : ℕ) : ℤ) = ((2 ^ k * m : ℕ) : ℤ) := congrArg Nat.cast hn'_add_two
    push_cast at h; exact h.trans hcast
  refine content_eq_two_pow_of_dvd ?_ fun i ↦ ?_
  · have hd_m1 : (pPoly ℤ n').content ∣ (2 : ℤ) ^ (2 * n') := by
      simpa [eval_neg_one_pPoly] using content_dvd_eval (pPoly ℤ n') (-1)
    have hd_c0 : (pPoly ℤ n').content ∣ (2 : ℤ) ^ (k - 1) * ((m * n : ℕ) : ℤ) := by
      have h0 := content_dvd_coeff (p := pPoly ℤ n') 0
      rwa [coeff_zero_pPoly, hn'_add_one, hn'_add_two, mul_comm n (2 ^ k * m), hdiv,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h0
    exact dvd_two_pow_of_dvd_two_pow_and_mul_odd hd_m1 (hm.mul hn) hd_c0
  · by_cases hi : i ≤ 2 * n'
    · rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [← two_mul] at hi ⊢
        have hc := mul_coeff_two_mul_pPoly_eq_choose (by omega : j ≤ n')
        rw [hn'2_int] at hc
        have hrel : ((2 * j + 1 : ℕ) : ℤ) * (pPoly ℤ n').coeff (2 * j) =
            (2 : ℤ) ^ (k - 1) * ((m : ℤ) * ((n' : ℤ) + 1) * ((2 * n' + 1).choose (2 * j) : ℤ)) :=
          mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (by push_cast; linear_combination hc)
        exact (isCoprime_two_pow_odd ⟨j, rfl⟩ (k - 1)).dvd_of_dvd_mul_left ⟨_, hrel⟩
      · have hc := two_mul_coeff_two_mul_add_one_pPoly (by omega : j < n')
        rw [hn'2_int] at hc
        have hrel : ((2 * j + 3 : ℕ) : ℤ) * (pPoly ℤ n').coeff (2 * j + 1) =
            (2 : ℤ) ^ (k - 1) *
              ((m : ℤ) * ((n' : ℤ) - (j : ℤ)) * ((2 * n' + 2).choose (2 * j + 1) : ℤ)) :=
          mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (by push_cast; linear_combination hc)
        exact (isCoprime_two_pow_odd ⟨j + 1, by ring⟩ (k - 1)).dvd_of_dvd_mul_left ⟨_, hrel⟩
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_pPoly_le ℤ n').trans_lt (not_le.mp hi))]
      exact dvd_zero _

/-- Exact integer content of the companion polynomial `qPoly ℤ n` for all `n : ℕ`: writing
`n + 1 = 2 ^ k * m` with `m` odd, `(qPoly ℤ n).content = 2 ^ k`. -/
theorem content_qPoly {n k m : ℕ} (hm : Odd m) (heq : n + 1 = 2 ^ k * m) :
    (qPoly ℤ n).content = (2 : ℤ) ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hk0 : k = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rfl
      · exfalso
        have heven : Even (2 ^ k * m) := (even_two.pow_of_ne_zero hk_pos.ne').mul_right m
        rw [← heq] at heven; exact absurd heven (by decide)
    rw [hk0, pow_zero, qPoly_zero, content_one]
  · have hn1_int : ((n : ℤ) + 1) = (2 : ℤ) ^ k * (m : ℤ) := by
      have h : ((n + 1 : ℕ) : ℤ) = ((2 ^ k * m : ℕ) : ℤ) := congrArg Nat.cast heq
      push_cast at h; exact h
    refine content_eq_two_pow_of_dvd ?_ fun i ↦ ?_
    · have hd_m1 : (qPoly ℤ n).content ∣ (2 : ℤ) ^ (2 * n - 1) := by
        simpa [eval_neg_one_qPoly ℤ hn_pos] using content_dvd_eval (qPoly ℤ n) (-1)
      have hd_c0 : (qPoly ℤ n).content ∣ (2 : ℤ) ^ k * (m : ℤ) := by
        have h0 := content_dvd_coeff (p := qPoly ℤ n) 0
        rwa [coeff_zero_qPoly, hn1_int] at h0
      exact dvd_two_pow_of_dvd_two_pow_and_mul_odd hd_m1 hm hd_c0
    · by_cases hi : i ≤ 2 * n
      · rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [← two_mul] at hi ⊢
          have hc := mul_coeff_two_mul_qPoly (by omega : j ≤ n)
          have habs := odd_mul_choose_two_mul_add_two n j
          have hrel : (((2 * n + 1) * (2 * j + 1) : ℕ) : ℤ) * (qPoly ℤ n).coeff (2 * j) =
              (2 : ℤ) ^ k * ((2 * (n : ℤ) * j + 2 * n - 2 * j ^ 2 + 1) * (m : ℤ) *
                ((2 * n + 1).choose (2 * j) : ℤ)) := by
            apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
            calc 2 * ((((2 * n + 1) * (2 * j + 1) : ℕ) : ℤ) * (qPoly ℤ n).coeff (2 * j))
                = ((2 * j + 1 : ℕ) : ℤ) * ((4 * (n : ℤ) + 2) * (qPoly ℤ n).coeff (2 * j)) := by
                    push_cast; ring
              _ = (2 * (n : ℤ) * j + 2 * n - 2 * j ^ 2 + 1) *
                    (((2 * j + 1 : ℕ) : ℤ) * ((2 * n + 2).choose (2 * j + 1) : ℤ)) := by
                    rw [hc]; ring
              _ = 2 * ((2 : ℤ) ^ k * ((2 * (n : ℤ) * j + 2 * n - 2 * j ^ 2 + 1) * (m : ℤ) *
                    ((2 * n + 1).choose (2 * j) : ℤ))) := by
                    rw [habs, hn1_int]; ring
          have hodd_prod : Odd ((2 * n + 1) * (2 * j + 1)) := Odd.mul ⟨n, rfl⟩ ⟨j, rfl⟩
          exact (isCoprime_two_pow_odd hodd_prod k).dvd_of_dvd_mul_left ⟨_, hrel⟩
        · have hc := two_mul_coeff_two_mul_add_one_qPoly n j
          have habs : ((2 * j + 1 : ℕ) : ℤ) * ((2 * n).choose (2 * j + 1) : ℤ) =
              2 * (n : ℤ) * ((2 * n - 1).choose (2 * j) : ℤ) := by
            have hnat : (2 * j + 1) * (2 * n).choose (2 * j + 1) =
                2 * n * (2 * n - 1).choose (2 * j) := by
              have h := Nat.add_one_mul_choose_eq (2 * n - 1) (2 * j)
              rw [show 2 * n - 1 + 1 = 2 * n by omega] at h; linarith
            exact_mod_cast hnat
          have hrel : ((2 * j + 1 : ℕ) : ℤ) * (qPoly ℤ n).coeff (2 * j + 1) =
              (2 : ℤ) ^ k * ((m : ℤ) * (n : ℤ) * ((2 * n - 1).choose (2 * j) : ℤ)) := by
            apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
            calc 2 * (((2 * j + 1 : ℕ) : ℤ) * (qPoly ℤ n).coeff (2 * j + 1))
                = ((2 * j + 1 : ℕ) : ℤ) * (2 * (qPoly ℤ n).coeff (2 * j + 1)) := by ring
              _ = ((n : ℤ) + 1) * (((2 * j + 1 : ℕ) : ℤ) * ((2 * n).choose (2 * j + 1) : ℤ)) := by
                    rw [hc]; ring
              _ = 2 * ((2 : ℤ) ^ k * ((m : ℤ) * (n : ℤ) * ((2 * n - 1).choose (2 * j) : ℤ))) := by
                    rw [habs, hn1_int]; ring
          exact (isCoprime_two_pow_odd ⟨j, rfl⟩ k).dvd_of_dvd_mul_left ⟨_, hrel⟩
      · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_qPoly_le ℤ n).trans_lt (not_le.mp hi))]
        exact dvd_zero _

end ContentOfChebyshevLike

/-! ### Lemmas 6.5 and 6.6: Explicit Odd-Index Image Polynomials `f_{2m + 1}` and Table 3 -/
section OddImagePolynomialAndBinomialSums

/-- The explicit odd-index image polynomial `f_{2m + 1}(x)` over any commutative ring `R`,
defined via its binomial power-basis expansion of degree `2m + 1`. -/
noncomputable def fPoly (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  (∑ j ∈ Finset.range (m + 1),
      Polynomial.C
          (((2 ^ (2 * m + 1 - 2 * j) * (m + 1 - j) * (2 * m + 3).choose (2 * j) : ℕ) : R)) *
        X ^ (2 * j)) +
    ∑ j ∈ Finset.Icc 1 (m + 1),
      Polynomial.C
          (((2 ^ (2 * m + 2 - 2 * j) * j * (2 * m + 3).choose (2 * j) : ℕ) : R)) *
        X ^ (2 * j - 1)

/-- Definitional expansion of `Papers.arxiv_2607_16940.fPoly`. -/
theorem fPoly_def (R : Type*) [CommRing R] (m : ℕ) :
    fPoly R m =
      (∑ j ∈ Finset.range (m + 1),
          Polynomial.C
              (((2 ^ (2 * m + 1 - 2 * j) * (m + 1 - j) * (2 * m + 3).choose (2 * j) : ℕ) : R)) *
            X ^ (2 * j)) +
        ∑ j ∈ Finset.Icc 1 (m + 1),
          Polynomial.C
              (((2 ^ (2 * m + 2 - 2 * j) * j * (2 * m + 3).choose (2 * j) : ℕ) : R)) *
            X ^ (2 * j - 1) :=
  rfl

/-- `fPoly` commutes with coefficient mapping along any commutative ring homomorphism. -/
theorem fPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    (fPoly R m).map f = fPoly S m := by
  simp only [fPoly_def, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, map_natCast, Polynomial.map_natCast]

/-- Rational binomial sum expression for `fPoly ℚ m` with the `(j(2j + 1) / (2m + 3 - 2j))`
factor on `choose (2m + 3) (2j + 1)`. -/
theorem fPoly_rat_eq (m : ℕ) :
    fPoly ℚ m =
      (∑ j ∈ Finset.range (m + 1),
          Polynomial.C ((2 : ℚ) ^ (2 * m + 1 - 2 * j) * (m + 1 - j : ℚ) *
            ((2 * m + 3).choose (2 * j) : ℚ)) * X ^ (2 * j)) +
        ∑ j ∈ Finset.Icc 1 (m + 1),
          Polynomial.C ((2 : ℚ) ^ (2 * m + 2 - 2 * j) *
            ((j : ℚ) * (2 * j + 1 : ℚ) / (2 * m + 3 - 2 * j : ℚ)) *
            ((2 * m + 3).choose (2 * j + 1) : ℚ)) * X ^ (2 * j - 1) := by
  rw [fPoly_def]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    congr 2; push_cast [Nat.cast_sub (by omega : j ≤ m + 1)]; ring
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    have hden : (2 * (m : ℚ) + 3 - 2 * (j : ℚ)) ≠ 0 := by
      have : (2 * (j : ℚ)) < 2 * (m : ℚ) + 3 := by exact_mod_cast (by omega : 2 * j < 2 * m + 3)
      linarith
    have hbin : ((2 * m + 3).choose (2 * j) : ℚ) * (2 * (m : ℚ) + 3 - 2 * (j : ℚ)) =
        ((2 * m + 3).choose (2 * j + 1) : ℚ) * (2 * (j : ℚ) + 1) := by
      have hcast := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq (2 * m + 3) (2 * j)).symm
      push_cast [Nat.cast_sub (by omega : 2 * j ≤ 2 * m + 3)] at hcast
      simpa [add_assoc] using hcast
    congr 2
    rw [show (((2 ^ (2 * m + 2 - 2 * j) * j * (2 * m + 3).choose (2 * j) : ℕ) : ℚ)) =
        (2 : ℚ) ^ (2 * m + 2 - 2 * j) * (j : ℚ) * ((2 * m + 3).choose (2 * j) : ℚ) by
          push_cast; ring,
      show (2 : ℚ) ^ (2 * m + 2 - 2 * j) *
          ((j : ℚ) * (2 * j + 1 : ℚ) / (2 * m + 3 - 2 * j : ℚ)) *
          ((2 * m + 3).choose (2 * j + 1) : ℚ) =
        (2 : ℚ) ^ (2 * m + 2 - 2 * j) * (j : ℚ) *
          (((2 * m + 3).choose (2 * j + 1) : ℚ) * (2 * (j : ℚ) + 1) /
            (2 * (m : ℚ) + 3 - 2 * (j : ℚ))) by ring,
      ← hbin, mul_div_cancel_right₀ _ hden]

/-- Even-index coefficient `(fPoly R m).coeff (2 * j)` for `j ≤ m`. -/
theorem coeff_two_mul_fPoly (R : Type*) [CommRing R] {m j : ℕ} (hj : j ≤ m) :
    (fPoly R m).coeff (2 * j) =
      (((2 ^ (2 * m + 1 - 2 * j) * (m + 1 - j) * (2 * m + 3).choose (2 * j) : ℕ) : R)) := by
  rw [fPoly_def, coeff_add, finsetSum_coeff, finsetSum_coeff]
  have hodd : ∑ i ∈ Finset.Icc 1 (m + 1),
      (Polynomial.C (((2 ^ (2 * m + 2 - 2 * i) * i * (2 * m + 3).choose (2 * i) : ℕ) : R)) *
        X ^ (2 * i - 1)).coeff (2 * j) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega : ¬ 2 * j = 2 * i - 1)]
  rw [hodd, add_zero, Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro i _ hij; rw [coeff_C_mul_X_pow, ite_eq_right fun h ↦ hij (by omega)]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot

/-- Odd-index coefficient `(fPoly R m).coeff (2 * j - 1)` for `1 ≤ j ≤ m + 1`. -/
theorem coeff_two_mul_sub_one_fPoly (R : Type*) [CommRing R] {m j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ m + 1) :
    (fPoly R m).coeff (2 * j - 1) =
      (((2 ^ (2 * m + 2 - 2 * j) * j * (2 * m + 3).choose (2 * j) : ℕ) : R)) := by
  rw [fPoly_def, coeff_add, finsetSum_coeff, finsetSum_coeff]
  have heven : ∑ i ∈ Finset.range (m + 1),
      (Polynomial.C (((2 ^ (2 * m + 1 - 2 * i) * (m + 1 - i) *
          (2 * m + 3).choose (2 * i) : ℕ) : R)) * X ^ (2 * i)).coeff (2 * j - 1) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega : ¬ 2 * j - 1 = 2 * i)]
  rw [heven, zero_add, Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro i hi hij
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [coeff_C_mul_X_pow, ite_eq_right fun h ↦ hij (by omega)]
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hj1, hj2⟩) hnot

/-- Odd-index coefficient `(fPoly R m).coeff (2 * j + 1)` for `j ≤ m`. -/
theorem coeff_two_mul_add_one_fPoly (R : Type*) [CommRing R] {m j : ℕ} (hj : j ≤ m) :
    (fPoly R m).coeff (2 * j + 1) =
      (((2 ^ (2 * m - 2 * j) * (j + 1) * (2 * m + 3).choose (2 * j + 2) : ℕ) : R)) := by
  have h := coeff_two_mul_sub_one_fPoly R (m := m) (j := j + 1) (by omega) (by omega)
  simpa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
    show 2 * m + 2 - 2 * (j + 1) = 2 * m - 2 * j by omega,
    show 2 * (j + 1) = 2 * j + 2 by omega] using h

/-- Constant coefficient `(fPoly R m).coeff 0 = (m + 1) * 2 ^ (2m + 1)`. -/
theorem coeff_zero_fPoly (R : Type*) [CommRing R] (m : ℕ) :
    (fPoly R m).coeff 0 = (((m + 1) * 2 ^ (2 * m + 1) : ℕ) : R) := by
  simpa [mul_comm] using coeff_two_mul_fPoly R (Nat.zero_le m)

/-- Degree-`(2m + 1)` coefficient `(fPoly R m).coeff (2m + 1) = (m + 1)(2m + 3)`. -/
theorem coeff_top_fPoly (R : Type*) [CommRing R] (m : ℕ) :
    (fPoly R m).coeff (2 * m + 1) = (((m + 1) * (2 * m + 3) : ℕ) : R) := by
  have hchoose : (2 * m + 3).choose (2 * m + 2) = 2 * m + 3 := by
    rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, Nat.choose_succ_self_right]
  rw [coeff_two_mul_add_one_fPoly R (le_refl m), Nat.sub_self, pow_zero, one_mul, hchoose]

/-- Upper bound `(fPoly R m).natDegree ≤ 2 * m + 1` over any commutative ring `R`. -/
theorem natDegree_fPoly_le (R : Type*) [CommRing R] (m : ℕ) :
    (fPoly R m).natDegree ≤ 2 * m + 1 := by
  rw [fPoly_def]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hj_le : j ≤ m + 1 := (Finset.mem_Icc.mp hj).2
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- Exact degree `(fPoly R m).natDegree = 2 * m + 1` over any characteristic-zero commutative
ring `R`. -/
theorem natDegree_fPoly (R : Type*) [CommRing R] [CharZero R] (m : ℕ) :
    (fPoly R m).natDegree = 2 * m + 1 := by
  refine le_antisymm (natDegree_fPoly_le R m) (le_natDegree_of_ne_zero ?_)
  rw [coeff_top_fPoly]; exact Nat.cast_ne_zero.mpr (by positivity)

/-- Leading coefficient `(fPoly R m).leadingCoeff = (m + 1)(2m + 3)` over any characteristic-zero
commutative ring `R`. -/
theorem leadingCoeff_fPoly (R : Type*) [CommRing R] [CharZero R] (m : ℕ) :
    (fPoly R m).leadingCoeff = (((m + 1) * (2 * m + 3) : ℕ) : R) := by
  rw [leadingCoeff, natDegree_fPoly, coeff_top_fPoly]

private lemma choose_two_mul_add_three_even {m j : ℕ} (hj : j ≤ m + 1) :
    (2 * m + 3) * (2 * m + 2).choose (2 * j) =
      (2 * m + 3 - 2 * j) * (2 * m + 3).choose (2 * j) := by
  have h1 := Nat.choose_symm (by omega : 2 * j ≤ 2 * m + 2)
  have h2 := Nat.choose_symm (by omega : 2 * j ≤ 2 * m + 3)
  have h3 := Nat.add_one_mul_choose_eq (2 * m + 2) (2 * m + 2 - 2 * j)
  rw [show 2 * m + 2 - 2 * j + 1 = 2 * m + 3 - 2 * j by omega] at h3
  rw [← h1, ← h2]; linarith

private lemma coeff_X_add_C_pow_int (c : ℤ) (N r : ℕ) :
    ((X + Polynomial.C c : ℤ[X]) ^ N).coeff r = c ^ (N - r) * (N.choose r : ℤ) := by
  rw [add_pow, finsetSum_coeff, Finset.sum_eq_single r]
  · by_cases hr : r ≤ N
    · rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm (X ^ r),
        coeff_C_mul_X_pow, ite_eq_left rfl, mul_comm]
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hr), Nat.cast_zero, mul_zero, coeff_zero,
        Nat.cast_zero, mul_zero]
  · intro i _ hir
    rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm (X ^ i),
      coeff_C_mul_X_pow, ite_eq_right hir.symm]
  · intro hr
    rw [Nat.choose_eq_zero_of_lt (not_le.mp fun h ↦
      hr (Finset.mem_range.mpr (Nat.lt_succ_of_le h))), Nat.cast_zero, mul_zero, coeff_zero]

private lemma sixteen_mul_fPoly_int (m : ℕ) :
    16 * fPoly ℤ m =
      (X - 2) ^ (2 * m + 3) - (X + 2) ^ (2 * m + 3) +
        Polynomial.C ((4 * (2 * m + 3) : ℕ) : ℤ) * (X + 2) ^ (2 * m + 2) := by
  ext r
  have hsub2 : (X - 2 : ℤ[X]) = X + Polynomial.C (-2) := by simp [sub_eq_add_neg]
  have hadd2 : (X + 2 : ℤ[X]) = X + Polynomial.C 2 := by simp
  rw [coeff_ofNat_mul, coeff_add, coeff_sub, hsub2, hadd2, coeff_C_mul,
    coeff_X_add_C_pow_int, coeff_X_add_C_pow_int, coeff_X_add_C_pow_int]
  by_cases hr_le : r ≤ 2 * m + 1
  · rcases Nat.even_or_odd r with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← two_mul] at hr_le ⊢
      have hj : j ≤ m := by omega
      rw [coeff_two_mul_fPoly ℤ hj]
      have hpar : Odd (2 * m + 3 - 2 * j) := ⟨m - j + 1, by omega⟩
      have hodd : (-2 : ℤ) ^ (2 * m + 3 - 2 * j) = -(2 : ℤ) ^ (2 * m + 3 - 2 * j) := by
        rw [show (-2 : ℤ) = (-1) * 2 by ring, mul_pow, hpar.neg_one_pow, neg_one_mul]
      have hbin : ((2 * m + 3 : ℕ) : ℤ) * ((2 * m + 2).choose (2 * j) : ℤ) =
          ((2 * m + 3 - 2 * j : ℕ) : ℤ) * ((2 * m + 3).choose (2 * j) : ℤ) := by
        exact_mod_cast choose_two_mul_add_three_even (by omega : j ≤ m + 1)
      have hp1 : (2 : ℤ) ^ (2 * m + 3 - 2 * j) = 4 * (2 : ℤ) ^ (2 * m + 1 - 2 * j) := by
        rw [show 2 * m + 3 - 2 * j = (2 * m + 1 - 2 * j) + 2 by omega, pow_add]; ring
      have hp2 : (2 : ℤ) ^ (2 * m + 2 - 2 * j) = 2 * (2 : ℤ) ^ (2 * m + 1 - 2 * j) := by
        rw [show 2 * m + 2 - 2 * j = (2 * m + 1 - 2 * j) + 1 by omega, pow_succ']
      rw [hodd, hp1, hp2, Nat.cast_mul 4 (2 * m + 3), Nat.cast_ofNat]
      have hmul : 4 * ((2 * m + 3 : ℕ) : ℤ) * (2 * (2 : ℤ) ^ (2 * m + 1 - 2 * j) *
            ((2 * m + 2).choose (2 * j) : ℤ)) =
          8 * (2 : ℤ) ^ (2 * m + 1 - 2 * j) *
            (((2 * m + 3 - 2 * j : ℕ) : ℤ) * ((2 * m + 3).choose (2 * j) : ℤ)) := by
        linear_combination 8 * (2 : ℤ) ^ (2 * m + 1 - 2 * j) * hbin
      rw [hmul]
      push_cast [Nat.cast_sub (by omega : j ≤ m + 1), Nat.cast_sub (by omega : 2 * j ≤ 2 * m + 3)]
      ring
    · have hj : j ≤ m := by omega
      rw [coeff_two_mul_add_one_fPoly ℤ hj]
      have hpar : Even (2 * m + 3 - (2 * j + 1)) := ⟨m + 1 - j, by omega⟩
      have heven : (-2 : ℤ) ^ (2 * m + 3 - (2 * j + 1)) = (2 : ℤ) ^ (2 * m + 3 - (2 * j + 1)) := by
        rw [show (-2 : ℤ) = (-1) * 2 by ring, mul_pow, hpar.neg_one_pow, one_mul]
      have hbin_nat : (2 * m + 3) * (2 * m + 2).choose (2 * j + 1) =
          2 * (j + 1) * (2 * m + 3).choose (2 * j + 2) := by
        have h := Nat.add_one_mul_choose_eq (2 * m + 2) (2 * j + 1); linarith
      have hbin : ((2 * m + 3 : ℕ) : ℤ) * ((2 * m + 2).choose (2 * j + 1) : ℤ) =
          2 * ((j + 1 : ℕ) : ℤ) * ((2 * m + 3).choose (2 * j + 2) : ℤ) := by
        exact_mod_cast hbin_nat
      have hp : (2 : ℤ) ^ (2 * m + 2 - (2 * j + 1)) = 2 * (2 : ℤ) ^ (2 * m - 2 * j) := by
        rw [show 2 * m + 2 - (2 * j + 1) = (2 * m - 2 * j) + 1 by omega, pow_succ']
      rw [heven, sub_self, zero_add, hp, Nat.cast_mul 4 (2 * m + 3), Nat.cast_ofNat]
      push_cast at hbin ⊢
      linear_combination -8 * (2 : ℤ) ^ (2 * m - 2 * j) * hbin
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_fPoly_le ℤ m).trans_lt (not_le.mp hr_le)),
      mul_zero]
    rcases eq_or_ne r (2 * m + 2) with rfl | hr2
    · rw [show 2 * m + 3 - (2 * m + 2) = 1 by omega, Nat.sub_self, pow_one, pow_one, pow_zero,
        show 2 * m + 3 = (2 * m + 2) + 1 by omega, Nat.choose_succ_self_right, Nat.choose_self]
      push_cast; ring
    · rcases eq_or_ne r (2 * m + 3) with rfl | hr3
      · rw [Nat.sub_self, pow_zero, pow_zero, Nat.choose_self,
          Nat.choose_eq_zero_of_lt (by omega : 2 * m + 2 < 2 * m + 3)]; simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * m + 3 < r),
          Nat.choose_eq_zero_of_lt (by omega : 2 * m + 2 < r)]; simp

/-- Closed-form polynomial identity for `16 * fPoly R m` over any commutative ring `R`:
`16 * fPoly R m = (X - 2)^{2m + 3} - (X + 2)^{2m + 3} + 4(2m + 3)(X + 2)^{2m + 2}`. -/
theorem sixteen_mul_fPoly (R : Type*) [CommRing R] (m : ℕ) :
    16 * fPoly R m =
      (X - 2) ^ (2 * m + 3) - (X + 2) ^ (2 * m + 3) +
        Polynomial.C ((4 * (2 * m + 3) : ℕ) : R) * (X + 2) ^ (2 * m + 2) := by
  have hint := congrArg (Polynomial.map (Int.castRingHom R)) (sixteen_mul_fPoly_int m)
  rw [Polynomial.map_mul, Polynomial.map_ofNat, fPoly_map, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_C, eq_intCast,
    Int.cast_natCast] at hint
  exact hint

private lemma reciprocalLift_fPoly_int (m : ℕ) :
    Polynomial.reciprocalLift (2 * m + 1) (fPoly ℤ m) = pPoly ℤ (2 * m + 1) := by
  have hdeg_sub : (X - 2 : ℤ[X]).natDegree ≤ 1 := by
    rw [show (X - 2 : ℤ[X]) = X - C 2 by simp]; exact (natDegree_X_sub_C _).le
  have hdeg_add : (X + 2 : ℤ[X]).natDegree ≤ 1 := by
    rw [show (X + 2 : ℤ[X]) = X + C 2 by simp]; exact (natDegree_X_add_C _).le
  have hlift_sub1 : Polynomial.reciprocalLift 1 (X - 2 : ℤ[X]) = (X - 1) ^ 2 := by
    rw [Polynomial.reciprocalLift_one]
    have hc1 : (X - 2 : ℤ[X]).coeff 1 = 1 := by simp [coeff_X]
    have hc0 : (X - 2 : ℤ[X]).coeff 0 = -2 := by simp [coeff_X]
    rw [hc1, hc0, C_1, C_neg, C_ofNat]; ring
  have hlift_add1 : Polynomial.reciprocalLift 1 (X + 2 : ℤ[X]) = (X + 1) ^ 2 := by
    rw [Polynomial.reciprocalLift_one]
    have hc1 : (X + 2 : ℤ[X]).coeff 1 = 1 := by simp [coeff_X]
    have hc0 : (X + 2 : ℤ[X]).coeff 0 = 2 := by simp [coeff_X]
    rw [hc1, hc0, C_1, C_ofNat]; ring
  have hlift_sub : Polynomial.reciprocalLift (2 * m + 3) ((X - 2 : ℤ[X]) ^ (2 * m + 3)) =
      (X - 1) ^ (4 * m + 6) := by
    have h := Polynomial.reciprocalLift_pow hdeg_sub (2 * m + 3)
    rw [mul_one, hlift_sub1, ← pow_mul] at h
    simpa [show 2 * (2 * m + 3) = 4 * m + 6 by omega] using h
  have hlift_add : Polynomial.reciprocalLift (2 * m + 3) ((X + 2 : ℤ[X]) ^ (2 * m + 3)) =
      (X + 1) ^ (4 * m + 6) := by
    have h := Polynomial.reciprocalLift_pow hdeg_add (2 * m + 3)
    rw [mul_one, hlift_add1, ← pow_mul] at h
    simpa [show 2 * (2 * m + 3) = 4 * m + 6 by omega] using h
  have hlift_add2 : Polynomial.reciprocalLift (2 * m + 3) ((X + 2 : ℤ[X]) ^ (2 * m + 2)) =
      X * (X + 1) ^ (4 * m + 4) := by
    have hpow := Polynomial.reciprocalLift_pow hdeg_add (2 * m + 2)
    rw [mul_one, hlift_add1, ← pow_mul] at hpow
    have hdeg_pow : ((X + 2 : ℤ[X]) ^ (2 * m + 2)).natDegree ≤ 2 * m + 2 :=
      natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hdeg_add).trans_eq (mul_one _))
    rw [show 2 * m + 3 = 1 + (2 * m + 2) by omega,
      show ((X + 2 : ℤ[X]) ^ (2 * m + 2)) = 1 * (X + 2) ^ (2 * m + 2) from (one_mul _).symm,
      Polynomial.reciprocalLift_mul (natDegree_one.le.trans (Nat.zero_le 1)) hdeg_pow,
      Polynomial.reciprocalLift_one_eq_X_pow, pow_one, hpow,
      show 2 * (2 * m + 2) = 4 * m + 4 by omega]
  have hlift_f : Polynomial.reciprocalLift (2 * m + 3) (fPoly ℤ m) =
      X ^ 2 * Polynomial.reciprocalLift (2 * m + 1) (fPoly ℤ m) := by
    conv_lhs => rw [show 2 * m + 3 = 2 + (2 * m + 1) by omega,
      show fPoly ℤ m = 1 * fPoly ℤ m from (one_mul _).symm]
    rw [Polynomial.reciprocalLift_mul (natDegree_one.le.trans (Nat.zero_le 2))
      (natDegree_fPoly_le ℤ m), Polynomial.reciprocalLift_one_eq_X_pow]
  have h16 := congrArg (Polynomial.reciprocalLift (2 * m + 3)) (sixteen_mul_fPoly_int m)
  rw [show (16 * fPoly ℤ m : ℤ[X]) = (16 : ℤ) • fPoly ℤ m by simp [smul_eq_C_mul],
    map_smul, hlift_f, map_add, map_sub, hlift_sub, hlift_add,
    ← smul_eq_C_mul, map_smul, hlift_add2] at h16
  simp only [smul_eq_C_mul, C_ofNat] at h16
  have hp := sixteen_mul_X_sq_mul_pPoly_eq ℤ (2 * m + 1)
  rw [show 2 * (2 * m + 1) + 4 = 4 * m + 6 by omega,
    show 2 * (2 * m + 1) + 2 = 4 * m + 4 by omega,
    show 4 * (2 * m + 1) + 8 = 4 * (2 * m + 3) by omega] at hp
  have heq_mul : (16 * X ^ 2 : ℤ[X]) * Polynomial.reciprocalLift (2 * m + 1) (fPoly ℤ m) =
      (16 * X ^ 2 : ℤ[X]) * pPoly ℤ (2 * m + 1) := by linear_combination h16 - hp
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 X_ne_zero)) heq_mul

/-- Over any commutative ring `R`, `Polynomial.reciprocalLift (2 * m + 1) (fPoly R m)` equals
`pPoly R (2 * m + 1)`. -/
theorem reciprocalLift_fPoly (R : Type*) [CommRing R] (m : ℕ) :
    Polynomial.reciprocalLift (2 * m + 1) (fPoly R m) = pPoly R (2 * m + 1) := by
  rw [← fPoly_map (Int.castRingHom R) m, ← Polynomial.reciprocalLift_map, reciprocalLift_fPoly_int,
    pPoly_map]

/-- Over any commutative ring `R`, the Joukowsky image polynomial
`Polynomial.reciprocalTrace (2 * m + 1) (pPoly R (2 * m + 1))` equals `fPoly R m`. -/
theorem reciprocalTrace_pPoly_odd (R : Type*) [CommRing R] (m : ℕ) :
    Polynomial.reciprocalTrace (2 * m + 1) (pPoly R (2 * m + 1)) = fPoly R m := by
  rw [← reciprocalLift_fPoly, Polynomial.reciprocalTrace_reciprocalLift (natDegree_fPoly_le R m)]

/-- Explicit rational binomial expansion of the odd-index image polynomial
`Polynomial.reciprocalTrace (2 * m + 1) (pPoly ℚ (2 * m + 1))`. -/
theorem reciprocalTrace_pPoly_odd_rat_eq (m : ℕ) :
    Polynomial.reciprocalTrace (2 * m + 1) (pPoly ℚ (2 * m + 1)) =
      (∑ j ∈ Finset.range (m + 1),
          Polynomial.C ((2 : ℚ) ^ (2 * m + 1 - 2 * j) * (m + 1 - j : ℚ) *
            ((2 * m + 3).choose (2 * j) : ℚ)) * X ^ (2 * j)) +
        ∑ j ∈ Finset.Icc 1 (m + 1),
          Polynomial.C ((2 : ℚ) ^ (2 * m + 2 - 2 * j) *
            ((j : ℚ) * (2 * j + 1 : ℚ) / (2 * m + 3 - 2 * j : ℚ)) *
            ((2 * m + 3).choose (2 * j + 1) : ℚ)) * X ^ (2 * j - 1) := by
  rw [reciprocalTrace_pPoly_odd, fPoly_rat_eq]

/-- Evaluated Joukowsky relation `p_{2m + 1}(z) = z^{2m + 1} f_{2m + 1}(z + z⁻¹)` for `z ≠ 0`
over any field `K`. -/
theorem eval_pPoly_odd_eq_fPoly {K : Type*} [Field K] (m : ℕ) {z : K} (hz : z ≠ 0) :
    (pPoly K (2 * m + 1)).eval z = z ^ (2 * m + 1) * (fPoly K m).eval (z + z⁻¹) := by
  rw [eval_pPoly_eq_reciprocalTrace (2 * m + 1) hz, reciprocalTrace_pPoly_odd]

private lemma sum_Icc_even_odd {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → M) :
    (∑ k ∈ Finset.Icc 1 (2 * m + 1), g k) =
      (∑ l ∈ Finset.Icc 1 m, g (2 * l)) + ∑ l ∈ Finset.Icc 1 (m + 1), g (2 * l - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (2 * (m + 1) + 1) =
        insert (2 * m + 3) (insert (2 * m + 2) (Finset.Icc 1 (2 * m + 1))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have lhs_step : (∑ k ∈ Finset.Icc 1 (2 * (m + 1) + 1), g k) =
        g (2 * m + 3) + g (2 * m + 2) + ∑ k ∈ Finset.Icc 1 (2 * m + 1), g k := by
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
    have rhs1 : (∑ l ∈ Finset.Icc 1 (m + 1), g (2 * l)) =
        g (2 * m + 2) + ∑ l ∈ Finset.Icc 1 m, g (2 * l) := by
      rw [h1, Finset.sum_insert (by simp), show 2 * (m + 1) = 2 * m + 2 by omega]
    have rhs2 : (∑ l ∈ Finset.Icc 1 (m + 2), g (2 * l - 1)) =
        g (2 * m + 3) + ∑ l ∈ Finset.Icc 1 (m + 1), g (2 * l - 1) := by
      rw [h2, Finset.sum_insert (by simp), show 2 * (m + 2) - 1 = 2 * m + 3 by omega]
    rw [lhs_step, ih, rhs1, rhs2]; abel

/-- Even/odd Chebyshev `T_k(x / 2)` decomposition of `fPoly ℚ m`. -/
theorem fPoly_rat_eq_chebyshevT_even_odd (m : ℕ) :
    fPoly ℚ m =
      Polynomial.C ((pPoly ℚ (2 * m + 1)).coeff (2 * m + 1)) +
        2 * (∑ l ∈ Finset.Icc 1 m,
            Polynomial.C ((pPoly ℚ (2 * m + 1)).coeff (2 * m + 2 * l + 1)) *
              (Polynomial.Chebyshev.T ℚ (2 * l : ℕ)).comp (Polynomial.C (1 / 2 : ℚ) * X)) +
        2 * ∑ l ∈ Finset.Icc 1 (m + 1),
            Polynomial.C ((pPoly ℚ (2 * m + 1)).coeff (2 * m + 2 * l)) *
              (Polynomial.Chebyshev.T ℚ (2 * l - 1 : ℕ)).comp
                (Polynomial.C (1 / 2 : ℚ) * X) := by
  rw [← reciprocalTrace_pPoly_odd ℚ m, reciprocalTrace_pPoly_eq_sum_chebyshevT_rat,
    sum_Icc_even_odd, mul_add, ← add_assoc]
  congr 1
  · congr 2; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show 2 * m + 1 + 2 * l = 2 * m + 2 * l + 1 by omega]
  · congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    rw [show 2 * m + 1 + (2 * l - 1) = 2 * m + 2 * l by omega]

private lemma coeff_chebyshevC_even_even {l j : ℕ} (hl : 1 ≤ l) :
    (Polynomial.Chebyshev.C ℚ (2 * l : ℕ)).coeff (2 * j) =
      if j ≤ l then
        (2 * (l : ℚ)) * ((-1 : ℚ) ^ (l - j) / ((l + j : ℕ) : ℚ) * ((l + j).choose (l - j) : ℚ))
      else 0 := by
  rw [Polynomial.Chebyshev.chebyshevC_eq_sum_binomial (by omega : 1 ≤ 2 * l),
    show 2 * l / 2 = l by omega, ← Polynomial.C_eq_natCast, coeff_C_mul, finsetSum_coeff]
  split_ifs with hjl
  · rw [Finset.sum_eq_single (l - j)]
    · rw [coeff_C_mul_X_pow, ite_eq_left (by omega : 2 * j = 2 * l - 2 * (l - j)),
        show 2 * l - (l - j) = l + j by omega, Nat.cast_mul, Nat.cast_ofNat]
    · intro i hi hij
      have hi_le : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_C_mul_X_pow, ite_eq_right fun h ↦ hij (by omega)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Finset.sum_eq_zero]
    · ring
    · intro i hi
      have hi_le : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega : ¬ 2 * j = 2 * l - 2 * i)]

private lemma coeff_chebyshevC_of_mod_two_ne {k r : ℕ} (hk : 1 ≤ k) (hpar : k % 2 ≠ r % 2) :
    (Polynomial.Chebyshev.C ℚ k).coeff r = 0 := by
  rw [Polynomial.Chebyshev.chebyshevC_eq_sum_binomial hk,
    ← Polynomial.C_eq_natCast, coeff_C_mul, finsetSum_coeff, Finset.sum_eq_zero, mul_zero]
  intro i hi
  have hi_le : i ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_C_mul_X_pow, ite_eq_right (by omega : ¬ r = k - 2 * i)]

private lemma coeff_chebyshevC_odd_even {l : ℕ} (hl : 1 ≤ l) (j : ℕ) :
    (Polynomial.Chebyshev.C ℚ (2 * l - 1 : ℕ)).coeff (2 * j) = 0 :=
  coeff_chebyshevC_of_mod_two_ne (by omega) (by omega)

private lemma coeff_chebyshevC_even_odd {l j : ℕ} (hl : 1 ≤ l) (hj : 1 ≤ j) :
    (Polynomial.Chebyshev.C ℚ (2 * l : ℕ)).coeff (2 * j - 1) = 0 :=
  coeff_chebyshevC_of_mod_two_ne (by omega) (by omega)

private lemma coeff_chebyshevC_odd_odd {l j : ℕ} (hl : 1 ≤ l) (hj : 1 ≤ j) :
    (Polynomial.Chebyshev.C ℚ (2 * l - 1 : ℕ)).coeff (2 * j - 1) =
      if j ≤ l then
        (2 * (l : ℚ) - 1) * ((-1 : ℚ) ^ (l - j) / ((l + j - 1 : ℕ) : ℚ) *
          ((l + j - 1).choose (l - j) : ℚ))
      else 0 := by
  rw [Polynomial.Chebyshev.chebyshevC_eq_sum_binomial (by omega : 1 ≤ 2 * l - 1),
    show (2 * l - 1) / 2 = l - 1 by omega, show l - 1 + 1 = l by omega,
    ← Polynomial.C_eq_natCast, coeff_C_mul, finsetSum_coeff]
  have hcast : ((2 * l - 1 : ℕ) : ℚ) = 2 * (l : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * l), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hcast]
  split_ifs with hjl
  · rw [Finset.sum_eq_single (l - j)]
    · rw [coeff_C_mul_X_pow, ite_eq_left (by omega : 2 * j - 1 = 2 * l - 1 - 2 * (l - j)),
        show 2 * l - 1 - (l - j) = l + j - 1 by omega]
    · intro i hi hij
      have hi_lt : i < l := Finset.mem_range.mp hi
      rw [coeff_C_mul_X_pow, ite_eq_right fun h ↦ hij (by omega)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Finset.sum_eq_zero]
    · ring
    · intro i hi
      have hi_lt : i < l := Finset.mem_range.mp hi
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega : ¬ 2 * j - 1 = 2 * l - 1 - 2 * i)]

private lemma fPoly_rat_eq_chebyshevC_even_odd (m : ℕ) :
    fPoly ℚ m =
      Polynomial.C ((pPoly ℚ (2 * m + 1)).coeff (2 * m + 1)) +
        (∑ l ∈ Finset.Icc 1 m,
            Polynomial.C ((pPoly ℚ (2 * m + 1)).coeff (2 * m + 2 * l + 1)) *
              Polynomial.Chebyshev.C ℚ (2 * l : ℕ)) +
        ∑ l ∈ Finset.Icc 1 (m + 1),
            Polynomial.C ((pPoly ℚ (2 * m + 1)).coeff (2 * m + 2 * l)) *
              Polynomial.Chebyshev.C ℚ (2 * l - 1 : ℕ) := by
  rw [← reciprocalTrace_pPoly_odd ℚ m, reciprocalTrace_pPoly_eq_sum_chebyshevC,
    sum_Icc_even_odd, ← add_assoc]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show 2 * m + 1 + 2 * l = 2 * m + 2 * l + 1 by omega]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    rw [show 2 * m + 1 + (2 * l - 1) = 2 * m + 2 * l by omega]

/-- Evaluation of the constant-term alternating binomial sum `S_3^{(m)}`:
`∑_{l=1}^m (-1)^l ((2m + 3)(m - l + 1) / (2m + 2l + 3)) * choose (4m + 4) (2m + 2l + 1)`
equals `(m + 1) * 2^{2m + 1} - ((m + 1) / 2) * choose (4m + 4) (2m + 1)`. -/
theorem sum_alternating_choose_S3_eq (m : ℕ) :
    (∑ l ∈ Finset.Icc 1 m,
        (-1 : ℚ) ^ l * ((2 * m + 3 : ℚ) * (m - l + 1 : ℚ) / (2 * m + 2 * l + 3 : ℚ)) *
          ((4 * m + 4).choose (2 * m + 2 * l + 1) : ℚ)) =
      (m + 1 : ℚ) * (2 : ℚ) ^ (2 * m + 1) -
        ((m + 1 : ℚ) / 2) * ((4 * m + 4).choose (2 * m + 1) : ℚ) := by
  have hc0 := congrArg (fun P : ℚ[X] ↦ P.coeff 0) (fPoly_rat_eq_chebyshevC_even_odd m)
  rw [coeff_zero_fPoly, coeff_add, coeff_add, coeff_C_zero, finsetSum_coeff, finsetSum_coeff]
    at hc0
  have hodd0 : ∑ l ∈ Finset.Icc 1 (m + 1),
      (Polynomial.C ((pPoly ℚ (2 * m + 1)).coeff (2 * m + 2 * l)) *
        Polynomial.Chebyshev.C ℚ (2 * l - 1 : ℕ)).coeff 0 = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      rw [coeff_C_mul, show (0 : ℕ) = 2 * 0 from rfl,
        coeff_chebyshevC_odd_even (Finset.mem_Icc.mp hl).1 0, mul_zero]
  have hmid : (pPoly ℚ (2 * m + 1)).coeff (2 * m + 1) =
      ((m + 1 : ℚ) / 2) * ((4 * m + 4).choose (2 * m + 1) : ℚ) := by
    have h := coeff_two_mul_add_one_pPoly_rat (n := 2 * m + 1) (j := m) (by omega)
    rw [show 2 * (2 * m + 1) + 2 = 4 * m + 4 by omega] at h; rw [h]; congr 1
    have hden : (2 * (m : ℚ) + 3) ≠ 0 := by positivity
    push_cast; field_simp [hden]; ring
  have heven0 : ∑ l ∈ Finset.Icc 1 m,
      (Polynomial.C ((pPoly ℚ (2 * m + 1)).coeff (2 * m + 2 * l + 1)) *
        Polynomial.Chebyshev.C ℚ (2 * l : ℕ)).coeff 0 =
      ∑ l ∈ Finset.Icc 1 m,
        (-1 : ℚ) ^ l * ((2 * m + 3 : ℚ) * (m - l + 1 : ℚ) / (2 * m + 2 * l + 3 : ℚ)) *
          ((4 * m + 4).choose (2 * m + 2 * l + 1) : ℚ) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hlm⟩
    rw [coeff_C_mul, show (0 : ℕ) = 2 * 0 from rfl, coeff_chebyshevC_even_even hl1,
      ite_eq_left (Nat.zero_le l), Nat.sub_zero, add_zero, Nat.choose_self, Nat.cast_one, mul_one,
      show 2 * m + 2 * l + 1 = 2 * (m + l) + 1 by omega,
      coeff_two_mul_add_one_pPoly_rat (by omega : m + l < 2 * m + 1),
      show 2 * (2 * m + 1) + 2 = 4 * m + 4 by omega,
      show 2 * (m + l) + 1 = 2 * m + 2 * l + 1 by omega]
    have hl_ne : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : (2 * (m : ℚ) + 2 * (l : ℚ) + 3) ≠ 0 := by positivity
    push_cast; field_simp [hl_ne, hden]; ring
  rw [hodd0, add_zero, hmid, heven0] at hc0; push_cast at hc0; linarith

/-- First alternating binomial identity for the even-degree coefficients of `f_{2m + 1}`:
for `1 ≤ j ≤ m`,
`∑_{l=j}^m (-1)^{l - j} ((m - l + 1) l / ((2m + 2l + 3)(l + j))) * choose (4m + 4) (2m + 2l + 1) *
choose (l + j) (l - j)` equals `2^{2m - 2j} * ((m + 1 - j) / j) * choose (2m + 2) (2j - 1)`. -/
theorem sum_alternating_choose_even_eq {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (∑ l ∈ Finset.Icc j m,
        (-1 : ℚ) ^ (l - j) *
          (((m - l + 1 : ℚ) * (l : ℚ)) / ((2 * m + 2 * l + 3 : ℚ) * (l + j : ℚ))) *
          ((4 * m + 4).choose (2 * m + 2 * l + 1) : ℚ) *
          ((l + j).choose (l - j) : ℚ)) =
      (2 : ℚ) ^ (2 * m - 2 * j) * ((m + 1 - j : ℚ) / (j : ℚ)) *
        ((2 * m + 2).choose (2 * j - 1) : ℚ) := by
  have hc := congrArg (fun P : ℚ[X] ↦ P.coeff (2 * j)) (fPoly_rat_eq_chebyshevC_even_odd m)
  rw [coeff_two_mul_fPoly ℚ hjm, coeff_add, coeff_add,
    coeff_C_of_ne_zero (by omega : 2 * j ≠ 0), zero_add, finsetSum_coeff, finsetSum_coeff] at hc
  have hodd : ∑ l ∈ Finset.Icc 1 (m + 1),
      (Polynomial.C ((pPoly ℚ (2 * m + 1)).coeff (2 * m + 2 * l)) *
        Polynomial.Chebyshev.C ℚ (2 * l - 1 : ℕ)).coeff (2 * j) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      rw [coeff_C_mul, coeff_chebyshevC_odd_even (Finset.mem_Icc.mp hl).1 j, mul_zero]
  have hsub_sum : ∑ l ∈ Finset.Icc 1 m,
      (Polynomial.C ((pPoly ℚ (2 * m + 1)).coeff (2 * m + 2 * l + 1)) *
        Polynomial.Chebyshev.C ℚ (2 * l : ℕ)).coeff (2 * j) =
      (2 * m + 3 : ℚ) * ∑ l ∈ Finset.Icc j m,
        (-1 : ℚ) ^ (l - j) *
          (((m - l + 1 : ℚ) * (l : ℚ)) / ((2 * m + 2 * l + 3 : ℚ) * (l + j : ℚ))) *
          ((4 * m + 4).choose (2 * m + 2 * l + 1) : ℚ) *
          ((l + j).choose (l - j) : ℚ) := by
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left hj1) fun l hl hnot ↦ by
      rcases Finset.mem_Icc.mp hl with ⟨hl1, hlm⟩
      have hlj : ¬ j ≤ l := fun hjl ↦ hnot (Finset.mem_Icc.mpr ⟨hjl, hlm⟩)
      rw [coeff_C_mul, coeff_chebyshevC_even_even hl1, ite_eq_right hlj, mul_zero],
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rcases Finset.mem_Icc.mp hl with ⟨hjl, hlm⟩
    rw [coeff_C_mul, coeff_chebyshevC_even_even (hj1.trans hjl), ite_eq_left hjl,
      show 2 * m + 2 * l + 1 = 2 * (m + l) + 1 by omega,
      coeff_two_mul_add_one_pPoly_rat (by omega : m + l < 2 * m + 1),
      show 2 * (2 * m + 1) + 2 = 4 * m + 4 by omega,
      show 2 * (m + l) + 1 = 2 * m + 2 * l + 1 by omega]
    have hden1 : (2 * (m : ℚ) + 2 * (l : ℚ) + 3) ≠ 0 := by positivity
    have hden2 : ((l : ℚ) + (j : ℚ)) ≠ 0 := by positivity
    push_cast; field_simp [hden1, hden2]; ring
  rw [hodd, add_zero, hsub_sum] at hc
  have hbin_nat : 2 * j * (2 * m + 3).choose (2 * j) =
      (2 * m + 3) * (2 * m + 2).choose (2 * j - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 * m + 2) (2 * j - 1)
    rw [show 2 * j - 1 + 1 = 2 * j by omega] at h; linarith
  have hbin : 2 * (j : ℚ) * ((2 * m + 3).choose (2 * j) : ℚ) =
      (2 * (m : ℚ) + 3) * ((2 * m + 2).choose (2 * j - 1) : ℚ) := by exact_mod_cast hbin_nat
  have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm3_ne : (2 * (m : ℚ) + 3) ≠ 0 := by positivity
  have hlhs_rw : (((2 ^ (2 * m + 1 - 2 * j) * (m + 1 - j) *
      (2 * m + 3).choose (2 * j) : ℕ) : ℚ)) =
      (2 * (m : ℚ) + 3) * ((2 : ℚ) ^ (2 * m - 2 * j) * ((m + 1 - j : ℚ) / (j : ℚ)) *
        ((2 * m + 2).choose (2 * j - 1) : ℚ)) := by
    rw [show 2 * m + 1 - 2 * j = (2 * m - 2 * j) + 1 by omega, pow_succ]
    push_cast [Nat.cast_sub (by omega : j ≤ m + 1)]
    apply mul_left_cancel₀ hj_ne
    have hdiv := mul_div_cancel₀ ((m : ℚ) + 1 - j) hj_ne
    linear_combination (2 : ℚ) ^ (2 * m - 2 * j) * ((m : ℚ) + 1 - j) * hbin -
      (2 * (m : ℚ) + 3) * (2 : ℚ) ^ (2 * m - 2 * j) * ((2 * m + 2).choose (2 * j - 1) : ℚ) * hdiv
  rw [hlhs_rw] at hc
  exact mul_left_cancel₀ hm3_ne hc.symm

/-- Second alternating binomial identity for the odd-degree coefficients of `f_{2m + 1}`:
for `1 ≤ j ≤ m + 1`,
`∑_{l=j}^{m + 1} (-1)^{l - j} ((2l - 1) / (l + j - 1)) * choose (4m + 4) (2m + 2l + 1) *
choose (l + j - 1) (l - j)` equals `2^{2m + 4 - 2j} * (j / (2m + 3 - 2j)) * choose (2m + 2) (2j)`.
-/
theorem sum_alternating_choose_odd_eq {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) :
    (∑ l ∈ Finset.Icc j (m + 1),
        (-1 : ℚ) ^ (l - j) * ((2 * l - 1 : ℚ) / (l + j - 1 : ℚ)) *
          ((4 * m + 4).choose (2 * m + 2 * l + 1) : ℚ) *
          ((l + j - 1).choose (l - j) : ℚ)) =
      (2 : ℚ) ^ (2 * m + 4 - 2 * j) * ((j : ℚ) / (2 * m + 3 - 2 * j : ℚ)) *
        ((2 * m + 2).choose (2 * j) : ℚ) := by
  have hc := congrArg (fun P : ℚ[X] ↦ P.coeff (2 * j - 1)) (fPoly_rat_eq_chebyshevC_even_odd m)
  rw [coeff_two_mul_sub_one_fPoly ℚ hj1 hjm, coeff_add, coeff_add,
    coeff_C_of_ne_zero (by omega : 2 * j - 1 ≠ 0), zero_add, finsetSum_coeff, finsetSum_coeff]
    at hc
  have heven : ∑ l ∈ Finset.Icc 1 m,
      (Polynomial.C ((pPoly ℚ (2 * m + 1)).coeff (2 * m + 2 * l + 1)) *
        Polynomial.Chebyshev.C ℚ (2 * l : ℕ)).coeff (2 * j - 1) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      rw [coeff_C_mul, coeff_chebyshevC_even_odd (Finset.mem_Icc.mp hl).1 hj1, mul_zero]
  have hsub_sum : ∑ l ∈ Finset.Icc 1 (m + 1),
      (Polynomial.C ((pPoly ℚ (2 * m + 1)).coeff (2 * m + 2 * l)) *
        Polynomial.Chebyshev.C ℚ (2 * l - 1 : ℕ)).coeff (2 * j - 1) =
      ((2 * m + 3 : ℚ) / 4) * ∑ l ∈ Finset.Icc j (m + 1),
        (-1 : ℚ) ^ (l - j) * ((2 * l - 1 : ℚ) / (l + j - 1 : ℚ)) *
          ((4 * m + 4).choose (2 * m + 2 * l + 1) : ℚ) *
          ((l + j - 1).choose (l - j) : ℚ) := by
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left hj1) fun l hl hnot ↦ by
      rcases Finset.mem_Icc.mp hl with ⟨hl1, hlm⟩
      have hlj : ¬ j ≤ l := fun hjl ↦ hnot (Finset.mem_Icc.mpr ⟨hjl, hlm⟩)
      rw [coeff_C_mul, coeff_chebyshevC_odd_odd hl1 hj1, ite_eq_right hlj, mul_zero],
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rcases Finset.mem_Icc.mp hl with ⟨hjl, hlm⟩
    have hl1 : 1 ≤ l := hj1.trans hjl
    rw [coeff_C_mul, coeff_chebyshevC_odd_odd hl1 hj1, ite_eq_left hjl,
      show 2 * m + 2 * l = 2 * (m + l) by omega,
      coeff_two_mul_pPoly_rat (by omega : m + l ≤ 2 * m + 1),
      show 2 * (2 * m + 1) + 2 = 4 * m + 4 by omega,
      show 2 * (m + l) + 1 = 2 * m + 2 * l + 1 by omega]
    have hcast_den : ((l + j - 1 : ℕ) : ℚ) = (l : ℚ) + (j : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ l + j), Nat.cast_add, Nat.cast_one]
    rw [hcast_den]; push_cast; ring
  rw [heven, zero_add, hsub_sum] at hc
  have hbin : (2 * (m : ℚ) + 3 - 2 * (j : ℚ)) * ((2 * m + 3).choose (2 * j) : ℚ) =
      (2 * (m : ℚ) + 3) * ((2 * m + 2).choose (2 * j) : ℚ) := by
    have hcast := congrArg (Nat.cast (R := ℚ)) (choose_two_mul_add_three_even hjm).symm
    push_cast [Nat.cast_sub (by omega : 2 * j ≤ 2 * m + 3)] at hcast
    simpa [add_assoc] using hcast
  have hden : (2 * (m : ℚ) + 3 - 2 * (j : ℚ)) ≠ 0 := by
    have : (2 * (j : ℚ)) < 2 * (m : ℚ) + 3 := by exact_mod_cast (by omega : 2 * j < 2 * m + 3)
    linarith
  have hm34_ne : ((2 * (m : ℚ) + 3) / 4) ≠ 0 := by positivity
  have hlhs_rw : (((2 ^ (2 * m + 2 - 2 * j) * j * (2 * m + 3).choose (2 * j) : ℕ) : ℚ)) =
      ((2 * (m : ℚ) + 3) / 4) * ((2 : ℚ) ^ (2 * m + 4 - 2 * j) *
        ((j : ℚ) / (2 * (m : ℚ) + 3 - 2 * (j : ℚ))) * ((2 * m + 2).choose (2 * j) : ℚ)) := by
    have hp : (2 : ℚ) ^ (2 * m + 4 - 2 * j) = 4 * (2 : ℚ) ^ (2 * m + 2 - 2 * j) := by
      rw [show 2 * m + 4 - 2 * j = (2 * m + 2 - 2 * j) + 2 by omega, pow_add]; ring
    push_cast; rw [hp]
    apply mul_left_cancel₀ hden
    have hdiv := mul_div_cancel₀ (j : ℚ) hden
    linear_combination (2 : ℚ) ^ (2 * m + 2 - 2 * j) * (j : ℚ) * hbin -
      (2 * (m : ℚ) + 3) * (2 : ℚ) ^ (2 * m + 2 - 2 * j) * ((2 * m + 2).choose (2 * j) : ℚ) * hdiv
  rw [hlhs_rw] at hc
  exact mul_left_cancel₀ hm34_ne hc.symm

private lemma fPoly_eq_of_sixteen_mul {R : Type*} [CommRing R] {m : ℕ} {P : ℤ[X]}
    (h : (X - 2 : ℤ[X]) ^ (2 * m + 3) - (X + 2) ^ (2 * m + 3) +
        Polynomial.C ((4 * (2 * m + 3) : ℕ) : ℤ) * (X + 2) ^ (2 * m + 2) = 16 * P) :
    fPoly R m = P.map (Int.castRingHom R) := by
  have h16 : (16 : ℤ[X]) ≠ 0 := by norm_num
  have hf : fPoly ℤ m = P := mul_left_cancel₀ h16 ((sixteen_mul_fPoly ℤ m).trans h)
  rw [← fPoly_map (Int.castRingHom R) m, hf]

/-- Table 3 (`m = 0`, `n = 1`): `f_1(x) = 3 x + 2`. -/
theorem fPoly_zero (R : Type*) [CommRing R] : fPoly R 0 = 3 * X + 2 := by
  rw [fPoly_eq_of_sixteen_mul (P := 3 * X + 2) (by norm_num; ring)]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X]

/-- Table 3 (`m = 1`, `n = 3`): `f_3(x) = 10 x^3 + 20 x^2 + 40 x + 16`. -/
theorem fPoly_one (R : Type*) [CommRing R] :
    fPoly R 1 = 10 * X ^ 3 + 20 * X ^ 2 + 40 * X + 16 := by
  rw [fPoly_eq_of_sixteen_mul (P := 10 * X ^ 3 + 20 * X ^ 2 + 40 * X + 16)
    (by norm_num; ring)]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
    Polynomial.map_X]

/-- Table 3 (`m = 2`, `n = 5`):
`f_5(x) = 21 x^5 + 70 x^4 + 280 x^3 + 336 x^2 + 336 x + 96`. -/
theorem fPoly_two (R : Type*) [CommRing R] :
    fPoly R 2 = 21 * X ^ 5 + 70 * X ^ 4 + 280 * X ^ 3 + 336 * X ^ 2 + 336 * X + 96 := by
  rw [fPoly_eq_of_sixteen_mul
    (P := 21 * X ^ 5 + 70 * X ^ 4 + 280 * X ^ 3 + 336 * X ^ 2 + 336 * X + 96)
    (by norm_num; ring)]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
    Polynomial.map_X]

/-- Table 3 (`m = 3`, `n = 7`):
`f_7(x) = 36 x^7 + 168 x^6 + 1008 x^5 + 2016 x^4 + 4032 x^3 + 3456 x^2 + 2304 x + 512`. -/
theorem fPoly_three (R : Type*) [CommRing R] :
    fPoly R 3 =
      36 * X ^ 7 + 168 * X ^ 6 + 1008 * X ^ 5 + 2016 * X ^ 4 + 4032 * X ^ 3 + 3456 * X ^ 2 +
        2304 * X + 512 := by
  rw [fPoly_eq_of_sixteen_mul
    (P := 36 * X ^ 7 + 168 * X ^ 6 + 1008 * X ^ 5 + 2016 * X ^ 4 + 4032 * X ^ 3 +
      3456 * X ^ 2 + 2304 * X + 512)
    (by norm_num; ring)]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
    Polynomial.map_X]

/-- Table 3 (`m = 4`, `n = 9`):
`f_9(x) = 55 x^9 + 330 x^8 + 2640 x^7 + 7392 x^6 + 22176 x^5 + 31680 x^4 + 42240 x^3 +
28160 x^2 + 14080 x + 2560`. -/
theorem fPoly_four (R : Type*) [CommRing R] :
    fPoly R 4 =
      55 * X ^ 9 + 330 * X ^ 8 + 2640 * X ^ 7 + 7392 * X ^ 6 + 22176 * X ^ 5 + 31680 * X ^ 4 +
        42240 * X ^ 3 + 28160 * X ^ 2 + 14080 * X + 2560 := by
  rw [fPoly_eq_of_sixteen_mul
    (P := 55 * X ^ 9 + 330 * X ^ 8 + 2640 * X ^ 7 + 7392 * X ^ 6 + 22176 * X ^ 5 +
      31680 * X ^ 4 + 42240 * X ^ 3 + 28160 * X ^ 2 + 14080 * X + 2560)
    (by norm_num; ring)]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
    Polynomial.map_X]

end OddImagePolynomialAndBinomialSums

/-! ### Theorems 6.7 and 6.1: Reversed Eisenstein Property of `f_{p - 2}` and Irreducibility -/
section IrreducibilityTheorems

private lemma odd_prime_ge_three {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    3 ≤ p ∧ 2 * ((p - 3) / 2) + 1 = p - 2 ∧ 2 * ((p - 3) / 2) + 3 = p := by
  have h2 := hp.two_le
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  exact ⟨by omega, by omega, by omega⟩

private lemma fPoly_sub_three_div_two_eisenstein_props {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (∀ i, 0 < i → (p : ℤ) ∣ (fPoly ℤ ((p - 3) / 2)).coeff i) ∧
      ¬ ((p : ℤ) ^ 2 ∣ (fPoly ℤ ((p - 3) / 2)).leadingCoeff) ∧
      ¬ ((p : ℤ) ∣ (fPoly ℤ ((p - 3) / 2)).coeff 0) := by
  obtain ⟨hp3, hm1, hm3⟩ := odd_prime_ge_three hp hp2
  set m := (p - 3) / 2
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    by_cases hi_le : i ≤ 2 * m + 1
    · rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [← two_mul] at hi hi_le ⊢
        rw [coeff_two_mul_fPoly ℤ (by omega : j ≤ m), hm3]
        have hdvd := Nat.Prime.dvd_choose_self hp (by omega : 2 * j ≠ 0) (by omega : 2 * j < p)
        exact Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right hdvd _)
      · rw [coeff_two_mul_add_one_fPoly ℤ (by omega : j ≤ m), hm3]
        have hdvd :=
          Nat.Prime.dvd_choose_self hp (by omega : 2 * j + 2 ≠ 0) (by omega : 2 * j + 2 < p)
        exact Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right hdvd _)
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_fPoly_le ℤ m).trans_lt (not_le.mp hi_le))]
      exact dvd_zero _
  · rw [leadingCoeff_fPoly ℤ m, hm3]
    intro hdvd
    have hdvd_nat : p * p ∣ (m + 1) * p := by
      rw [← sq]; exact Int.ofNat_dvd.mp (by simpa [Nat.cast_pow] using hdvd)
    have hle : p ≤ m + 1 :=
      Nat.le_of_dvd (by omega) ((Nat.mul_dvd_mul_iff_right hp.pos).mp hdvd_nat)
    omega
  · rw [coeff_zero_fPoly ℤ m]
    intro hdvd
    rcases hp.dvd_mul.mp (Int.ofNat_dvd.mp hdvd) with hp_m1 | hp_pow2
    · have hle : p ≤ m + 1 := Nat.le_of_dvd (by omega) hp_m1; omega
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp_pow2))

/-- For every odd prime `p`, the odd-index image polynomial `fPoly ℤ ((p - 3) / 2)` (representing
`f_{p - 2}`) is reversed Eisenstein at `(p)`. -/
theorem isReversedEisensteinAt_fPoly_sub_three_div_two {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) :
    (fPoly ℤ ((p - 3) / 2)).IsReversedEisensteinAt (Ideal.span {(p : ℤ)}) := by
  obtain ⟨hmem, hlead, hc0⟩ := fPoly_sub_three_div_two_eisenstein_props hp hp2
  rw [Polynomial.isReversedEisensteinAt_iff, Ideal.span_singleton_pow]
  refine ⟨?_, fun n hn ↦ Ideal.mem_span_singleton.mpr (hmem n hn), ?_⟩
  · rwa [Ideal.mem_span_singleton]
  · rwa [Ideal.mem_span_singleton]

/-- For every odd prime `p`, the Joukowsky image polynomial
`Polynomial.reciprocalTrace (p - 2) (pPoly ℤ (p - 2))` is reversed Eisenstein at `(p)`. -/
theorem isReversedEisensteinAt_reciprocalTrace_pPoly_sub_two {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) :
    (Polynomial.reciprocalTrace (p - 2) (pPoly ℤ (p - 2))).IsReversedEisensteinAt
      (Ideal.span {(p : ℤ)}) := by
  obtain ⟨_, hm1, _⟩ := odd_prime_ge_three hp hp2
  rw [← hm1, reciprocalTrace_pPoly_odd]
  exact isReversedEisensteinAt_fPoly_sub_three_div_two hp hp2

/-- For every odd prime `p`, the image polynomial `fPoly ℚ ((p - 3) / 2)` (`f_{p - 2}`) is
irreducible over `ℚ`. -/
theorem irreducible_fPoly_sub_three_div_two_rat {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    Irreducible (fPoly ℚ ((p - 3) / 2)) := by
  obtain ⟨hmem, hlead, hc0⟩ := fPoly_sub_three_div_two_eisenstein_props hp hp2
  rw [← fPoly_map (Int.castRingHom ℚ) ((p - 3) / 2)]
  have hdeg : 0 < (fPoly ℤ ((p - 3) / 2)).natDegree := by rw [natDegree_fPoly]; omega
  exact Polynomial.irreducible_map_rat_of_reversed_eisenstein hdeg hp hmem hlead hc0

/-- For every odd prime `p`, the rational Joukowsky image polynomial
`Polynomial.reciprocalTrace (p - 2) (pPoly ℚ (p - 2))` is irreducible over `ℚ`. -/
theorem irreducible_reciprocalTrace_pPoly_sub_two_rat {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) :
    Irreducible (Polynomial.reciprocalTrace (p - 2) (pPoly ℚ (p - 2))) := by
  obtain ⟨_, hm1, _⟩ := odd_prime_ge_three hp hp2
  rw [← hm1, reciprocalTrace_pPoly_odd]
  exact irreducible_fPoly_sub_three_div_two_rat hp hp2

private lemma exists_eq_two_pow_mul_odd_of_even {N : ℕ} (hN_pos : 1 ≤ N) (hN_even : Even N) :
    ∃ k u : ℕ, 1 ≤ k ∧ Odd u ∧ N = 2 ^ k * u := by
  have hgen : ∀ M : ℕ, 1 ≤ M → ∃ k u : ℕ, Odd u ∧ M = 2 ^ k * u := fun M ↦ by
    induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro hM
      rcases Nat.even_or_odd M with ⟨M', rfl⟩ | hodd
      · obtain ⟨k, u, hu, heq⟩ := ih M' (by omega) (by omega)
        exact ⟨k + 1, u, hu, by rw [← two_mul, heq, pow_succ']; ring⟩
      · exact ⟨0, M, hodd, by simp⟩
  obtain ⟨k, u, hu, heq⟩ := hgen N hN_pos
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [pow_zero, one_mul] at heq; subst heq
      exact absurd hN_even (Nat.not_even_iff_odd.mpr hu)
    · exact hpos
  exact ⟨k, u, hk_pos, hu, heq⟩

private lemma not_isSquare_odd_mul_two_pow_odd {u : ℕ} (hu : Odd u) (n : ℕ) :
    ¬ IsSquare (u * 2 ^ (2 * n + 1)) := by
  induction n with
  | zero =>
    rintro ⟨r, hr⟩
    rw [mul_zero, zero_add, pow_one] at hr
    rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨v, rfl⟩ := hu
      have hlin : 4 * v + 2 = 4 * (t * t) := by linear_combination hr
      omega
    · have hlin : 2 * u = 4 * (t * t + t) + 1 := by linear_combination hr
      omega
  | succ n ih =>
    rintro ⟨r, hr⟩
    have hr4 : u * 2 ^ (2 * n + 1) * 4 = r * r := by
      rw [← hr, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]; ring
    rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hlin : u * 2 ^ (2 * n + 1) * 4 = t * t * 4 := by linear_combination hr4
      exact ih ⟨t, by omega⟩
    · have hlin : u * 2 ^ (2 * n + 1) * 4 = 4 * (t * t + t) + 1 := by linear_combination hr4
      omega

private lemma not_isSquare_natAbs_eval_one_primPart_pPoly_of_odd {n : ℕ} (hn : Odd n) :
    ¬ IsSquare ((pPoly ℤ n).primPart.eval 1).natAbs := by
  obtain ⟨k, u, hk, hu, heq⟩ :=
    exists_eq_two_pow_mul_odd_of_even (Nat.succ_pos n) hn.add_one
  have hcont := content_pPoly_of_odd hn hk hu heq
  have heval_eq : (2 : ℤ) ^ (k - 1) * (pPoly ℤ n).primPart.eval 1 =
      (2 : ℤ) ^ (k - 1) * ((u * 2 ^ (2 * n + 1) : ℕ) : ℤ) := by
    have hmul := congrArg (Polynomial.eval 1) (pPoly ℤ n).eq_C_content_mul_primPart
    rw [eval_mul, eval_C, hcont, eval_one_pPoly] at hmul; rw [← hmul]
    have hn1_cast : ((n : ℤ) + 1) = ((2 ^ k * u : ℕ) : ℤ) := by exact_mod_cast heq
    rw [hn1_cast, show 2 ^ k = 2 ^ (k - 1) * 2 by
      rw [← pow_succ, show k - 1 + 1 = k by omega]]; push_cast; ring
  have heval : (pPoly ℤ n).primPart.eval 1 = ((u * 2 ^ (2 * n + 1) : ℕ) : ℤ) :=
    mul_left_cancel₀ (pow_ne_zero (k - 1) (by norm_num : (2 : ℤ) ≠ 0)) heval_eq
  rw [heval, Int.natAbs_natCast]
  exact not_isSquare_odd_mul_two_pow_odd hu n

/-- For every odd prime `p`, the Chebyshev-like reciprocal polynomial `pPoly ℚ (p - 2)` is
irreducible over `ℚ`. -/
theorem irreducible_pPoly_sub_two_rat {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    Irreducible (pPoly ℚ (p - 2)) := by
  obtain ⟨_, hm1, _⟩ := odd_prime_ge_three hp hp2
  exact irreducible_pPoly_rat_of_irreducible_reciprocalTrace
    (irreducible_reciprocalTrace_pPoly_sub_two_rat hp hp2)
    (Or.inl (not_isSquare_natAbs_eval_one_primPart_pPoly_of_odd ⟨(p - 3) / 2, hm1.symm⟩))

/-- Rational-cast form: for every odd prime `p`, `(pPoly ℤ (p - 2)).map (Int.castRingHom ℚ)` is
irreducible over `ℚ`. -/
theorem irreducible_map_rat_pPoly_sub_two {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    Irreducible ((pPoly ℤ (p - 2)).map (Int.castRingHom ℚ)) := by
  rw [pPoly_map]; exact irreducible_pPoly_sub_two_rat hp hp2

/-- For every odd prime `p`, the primitive part `(pPoly ℤ (p - 2)).primPart` is irreducible in
`ℤ[X]`. -/
theorem irreducible_primPart_pPoly_sub_two_int {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    Irreducible ((pPoly ℤ (p - 2)).primPart) := by
  set P := pPoly ℤ (p - 2)
  have hc_ne : (P.content : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp (pPoly_ne_zero ℤ (p - 2)))
  have hunit : IsUnit (Polynomial.C (P.content : ℚ)) := isUnit_C.mpr hc_ne.isUnit
  have hmap : P.map (Int.castRingHom ℚ) =
      Polynomial.C (P.content : ℚ) * P.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [P.eq_C_content_mul_primPart]
    rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast]
  have hrat : Irreducible (P.primPart.map (Int.castRingHom ℚ)) := by
    have hirr := irreducible_map_rat_pPoly_sub_two hp hp2
    change Irreducible (P.map (Int.castRingHom ℚ)) at hirr
    exact (associated_unit_mul_left _ _ hunit).irreducible (hmap ▸ hirr)
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (isPrimitive_primPart P)).mpr hrat

/-- When `p` is a prime satisfying `p % 4 = 3`, `pPoly ℤ (p - 2)` is primitive and irreducible in
`ℤ[X]`. -/
theorem irreducible_pPoly_sub_two_int_of_mod_four_eq_three {p : ℕ} (hp : Nat.Prime p)
    (hmod : p % 4 = 3) :
    Irreducible (pPoly ℤ (p - 2)) := by
  have hprim : (pPoly ℤ (p - 2)).IsPrimitive :=
    isPrimitive_pPoly_of_mod_four_eq_one (by omega : (p - 2) % 4 = 1)
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr
    (irreducible_map_rat_pPoly_sub_two hp (by omega))

/-- Concrete irreducibility witness (`p = 3`): `pPoly ℚ 1 = 3 X^2 + 2 X + 3` is irreducible over
`ℚ`. -/
theorem irreducible_pPoly_one_rat : Irreducible (pPoly ℚ 1) :=
  irreducible_pPoly_sub_two_rat Nat.prime_three (by decide)

/-- Concrete irreducibility witness (`p = 5`, non-unit content `cont(p_3) = 2`): `pPoly ℚ 3` is
irreducible over `ℚ`. -/
theorem irreducible_pPoly_three_rat : Irreducible (pPoly ℚ 3) :=
  irreducible_pPoly_sub_two_rat (by decide : Nat.Prime 5) (by decide)

/-- Concrete irreducibility witness (`p = 7`): `pPoly ℚ 5` is irreducible over `ℚ`. -/
theorem irreducible_pPoly_five_rat : Irreducible (pPoly ℚ 5) :=
  irreducible_pPoly_sub_two_rat (by decide : Nat.Prime 7) (by decide)

/-- Sharpness witness over `ℤ`: although `pPoly ℚ 3` (`3 = 5 - 2`) is irreducible over `ℚ`,
`pPoly ℤ 3` has integer content `2` and is therefore reducible in `ℤ[X]`. -/
theorem not_irreducible_pPoly_three_int : ¬ Irreducible (pPoly ℤ 3) := by
  intro hirr
  have hdeg : (pPoly ℤ 3).natDegree ≠ 0 := by rw [natDegree_pPoly]; decide
  have hprim : (pPoly ℤ 3).IsPrimitive := hirr.isPrimitive hdeg
  have hcont : (pPoly ℤ 3).content = 2 :=
    content_pPoly_of_odd (k := 2) (m := 1) ⟨1, rfl⟩ (by decide) ⟨0, rfl⟩ (by decide)
  rw [isPrimitive_iff_content_eq_one, hcont] at hprim
  norm_num at hprim

end IrreducibilityTheorems

end Papers.arxiv_2607_16940
