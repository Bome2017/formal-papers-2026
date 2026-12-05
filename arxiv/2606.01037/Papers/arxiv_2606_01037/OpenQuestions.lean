module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neranga Fernando, Bhitali Kousik, "A
   further study of polynomial $g_{n,q}$ over finite fields", arXiv:2606.01037 (v1),
   https://arxiv.org/abs/2606.01037. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2606_01037.Identities

import Mathlib.Algebra.CharP.Lemmas

/-!
# Algebraic Reductions for Open Questions on Permutation Polynomials from $g_{n,q}$

This module formalizes all eight algebraic reduction identities and desirable-triple permutation
reformulations from Section 6 (`\label{Q1}`–`\label{Q8}`, lines 889–976) together with concrete
base-$4$ desirable-triple witnesses from the Appendix table of Neranga Fernando
and Bhitali Kousik, *A further study of polynomial $g_{n,q}$ over finite fields*
(`arXiv:2606.01037v1`), proved under standard Lean axioms:

1. **Exact polynomial reductions in $R[X]$**:
   - $g_{(q-1) + (q-1) q^{e/2} + q^e, q} = S_1 + S_{e/2}^{q^{e/2}} + S_e S_{e/2}^{q-1}$ for even
     $e$ and $q = 2^m \ge 4$ (`houPoly_pred_add_pred_mul_pow_half_add_pow`).
   - $g_{1 + 4^{e-2} + 4^{e-1} + 2 \cdot 4^e, 4} = S_{e-1} S_e + S_2^{4^{e-2}} S_{e-1} + S_e^2$
     for $e \ge 2$ (`houPoly_four_one_add_pow_sub_two_add_pow_sub_one_add_two_mul_pow`).
   - $g_{1 + (q-1) q^{e/2} + (q-1) q^e, q} = S_{e/2 + 1}^{q^{e/2}} + S_e +
     S_e (S_{e/2}^{q^{e/2}})^{q-1}$ for even $e$ and $q = 2^m \ge 4$
     (`houPoly_one_add_pred_mul_pow_half_add_pred_mul_pow`).
2. **Finite-field trace reductions over $\mathbb{F}_{q^e}$ (`\label{Q4}`–`\label{Q8}`)**:
   - Pointwise evaluation identities and `IsDesirable` permutation equivalences over any finite
     field $L$ of characteristic $2$ with $|L| = q^e$ (`eval_houPoly_question_four`,
     `eval_houPoly_question_five`, `eval_houPoly_question_six`,
     `eval_houPoly_question_six_simplified`, `eval_houPoly_question_seven`,
     `eval_houPoly_question_seven_simplified`, `eval_houPoly_question_eight`).
3. **Concrete desirable triples and base-$4$ specializations on `GaloisField`**:
   - Proves $g_{29, 4} = X^5$ in characteristic $2$ and verifies the desirable triples
     $(29, 3; 4)$ over $\mathbb{F}_{4^3}$ and $(29, 5; 4)$ over $\mathbb{F}_{4^5}$, alongside
     explicit specializations to the unexplained base-$4$ indices $(307, 4; 4)$, $(149, 3; 4)$,
     $(817, 4; 4)$, $(4387, 4; 4)$, $(4387, 5; 4)$, $(2441, 4; 4)$, $(1469, 4; 4)$, and
     $(2201, 4; 4)$.

## Main declarations

- `Papers.arxiv_2606_01037.eval_traceSumPoly_add_of_card_eq_pow`,
  `Papers.arxiv_2606_01037.eval_traceSumPoly_pow_eq_self_of_card_eq_pow`,
  `Papers.arxiv_2606_01037.isDesirable_iff_isPermutation_of_eval_eq`
- `Papers.arxiv_2606_01037.houPoly_pred_add_pred_mul_pow_half_add_pow`,
  `Papers.arxiv_2606_01037.isDesirable_question_one_iff`
- `Papers.arxiv_2606_01037.houPoly_four_one_add_pow_sub_two_add_pow_sub_one_add_two_mul_pow`,
  `Papers.arxiv_2606_01037.isDesirable_question_two_iff`
- `Papers.arxiv_2606_01037.houPoly_one_add_pred_mul_pow_half_add_pred_mul_pow`,
  `Papers.arxiv_2606_01037.isDesirable_question_three_iff`
- `Papers.arxiv_2606_01037.houPoly_pred_add_sub_two_mul_sq_add_pow_add_pow`,
  `Papers.arxiv_2606_01037.eval_houPoly_question_four`,
  `Papers.arxiv_2606_01037.isDesirable_question_four_iff`,
  `Papers.arxiv_2606_01037.eval_houPoly_question_five`,
  `Papers.arxiv_2606_01037.isDesirable_question_five_iff`
- `Papers.arxiv_2606_01037.houPoly_four_one_add_two_mul_pows`,
  `Papers.arxiv_2606_01037.eval_houPoly_question_six`,
  `Papers.arxiv_2606_01037.eval_houPoly_question_six_simplified`,
  `Papers.arxiv_2606_01037.isDesirable_question_six_iff`
- `Papers.arxiv_2606_01037.eval_houPoly_question_seven`,
  `Papers.arxiv_2606_01037.eval_houPoly_question_seven_simplified`,
  `Papers.arxiv_2606_01037.isDesirable_question_seven_iff`
- `Papers.arxiv_2606_01037.houPoly_four_twenty_nine`,
  `Papers.arxiv_2606_01037.eval_houPoly_question_eight`,
  `Papers.arxiv_2606_01037.isDesirable_question_eight_iff`,
  `Papers.arxiv_2606_01037.isPermutation_houPoly_galoisField_six_29`,
  `Papers.arxiv_2606_01037.isPermutation_houPoly_galoisField_ten_29`,
  `Papers.arxiv_2606_01037.isDesirable_29_three_four`,
  `Papers.arxiv_2606_01037.isDesirable_29_five_four`,
  `Papers.arxiv_2606_01037.exists_field_isDesirable_29_three_four`,
  `Papers.arxiv_2606_01037.exists_field_isDesirable_29_five_four`

## Source correspondence

- `draftMay31.tex` (`arXiv:2606.01037v1`):
  - Section 6, `\label{Q1}` (lines 893–895):
    `houPoly_pred_add_pred_mul_pow_half_add_pow`, `isDesirable_question_one_iff`,
    `isDesirable_307_four_four_iff`.
  - Section 6, `\label{Q2}` (lines 902–904):
    `houPoly_four_one_add_pow_sub_two_add_pow_sub_one_add_two_mul_pow`,
    `isDesirable_question_two_iff`, `isDesirable_149_three_four_iff`.
  - Section 6, `\label{Q3}` (lines 911–915):
    `houPoly_one_add_pred_mul_pow_half_add_pred_mul_pow`, `isDesirable_question_three_iff`,
    `isDesirable_817_four_four_iff`.
  - Section 6, `\label{Q4}` (lines 923–925):
    `houPoly_pred_add_sub_two_mul_sq_add_pow_add_pow`, `eval_houPoly_question_four`,
    `isDesirable_question_four_iff`, `isDesirable_4387_four_four_iff`.
  - Section 6, `\label{Q5}` (lines 931–933):
    `eval_houPoly_question_five`, `isDesirable_question_five_iff`,
    `isDesirable_4387_five_four_iff`.
  - Section 6, `\label{Q6}` (lines 939–946):
    `houPoly_four_one_add_two_mul_pows`, `eval_houPoly_question_six`,
    `eval_houPoly_question_six_simplified`, `isDesirable_question_six_iff`,
    `isDesirable_2441_four_four_iff`.
  - Section 6, `\label{Q7}` (lines 952–961):
    `eval_houPoly_question_seven`, `eval_houPoly_question_seven_simplified`,
    `isDesirable_question_seven_iff`, `isDesirable_1469_four_four_iff`.
  - Section 6, `\label{Q8}` (lines 967–971):
    `eval_houPoly_question_eight`, `isDesirable_question_eight_iff`,
    `isDesirable_2201_four_four_iff`.
  - Appendix, `\label{Tb3}` (lines 1062, 1087):
    `houPoly_four_twenty_nine`, `isPermutation_houPoly_galoisField_six_29`,
    `isPermutation_houPoly_galoisField_ten_29`, `isDesirable_29_three_four`,
    `isDesirable_29_five_four`, `exists_field_isDesirable_29_three_four`,
    `exists_field_isDesirable_29_five_four`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_01037

open Finset Polynomial

/-! ### 1. Characteristic-$2$ Shift and Finite-Field Trace Helpers -/

section FrobeniusHelpers

private lemma poly_two_eq_zero {R : Type*} [CommRing R] [CharP R 2] : (2 : R[X]) = 0 := by
  rw [← Nat.cast_ofNat, ← C_eq_natCast, (CharP.cast_eq_zero_iff R 2 2).mpr dvd_rfl, map_zero]

private lemma ring_two_eq_zero {R : Type*} [CommRing R] [CharP R 2] : (2 : R) = 0 := by
  rw [← Nat.cast_ofNat, (CharP.cast_eq_zero_iff R 2 2).mpr dvd_rfl]

private lemma houPoly_add_two_mul_pow_charTwo {R : Type*} [CommRing R] [CharP R 2] {m q : ℕ}
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (l k : ℕ) :
    houPoly R q (l + 2 * q ^ k) =
      houPoly R q (l + 2) + traceSumPoly R q k ^ 2 * houPoly R q l := by
  have h2 : (2 : R[X]) = 0 := poly_two_eq_zero
  rw [houPoly_add_mul_pow Nat.prime_two hq hm l 2 k]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, Nat.sub_zero, Nat.reduceSub, add_zero]
  linear_combination traceSumPoly R q k * houPoly R q (l + 1) * h2

private lemma houPoly_add_pow_add_pow {R : Type*} [CommRing R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (l a b : ℕ) :
    houPoly R q (l + q ^ a + q ^ b) =
      houPoly R q (l + 2) +
        (traceSumPoly R q a + traceSumPoly R q b) * houPoly R q (l + 1) +
        traceSumPoly R q a * traceSumPoly R q b * houPoly R q l := by
  rw [houPoly_add_pow hp hq hm (l + q ^ a) b, show l + q ^ a + 1 = (l + 1) + q ^ a by omega,
    houPoly_add_pow hp hq hm (l + 1) a, houPoly_add_pow hp hq hm l a]
  ring

/-- Over a finite field `L` of cardinality `q ^ e`, the partial trace sum satisfies
`S_{e + k}(x) = S_e(x) + S_k(x)` for every `k ≥ 0` and `x ∈ L`. -/
theorem eval_traceSumPoly_add_of_card_eq_pow {L : Type*} [Field L] [Fintype L] {q e : ℕ}
    (hcard : Fintype.card L = q ^ e) (k : ℕ) (x : L) :
    (traceSumPoly L q (e + k)).eval x =
      (traceSumPoly L q e).eval x + (traceSumPoly L q k).eval x := by
  have hx : x ^ (q ^ e) = x := by rw [← hcard, FiniteField.pow_card]
  rw [traceSumPoly_add, eval_add, eval_comp, eval_pow, eval_X, hx]

/-- Over a finite field `L` of prime characteristic `p` with `q = p^m` and `|L| = q^e`,
`(S_e(x))^q = S_e(x)` for every `x ∈ L`. -/
theorem eval_traceSumPoly_pow_eq_self_of_card_eq_pow {L : Type*} [Field L] [Fintype L]
    {p m q e : ℕ} [CharP L p] (hp : p.Prime) (hq : q = p ^ m)
    (hcard : Fintype.card L = q ^ e) (x : L) :
    ((traceSumPoly L q e).eval x) ^ q = (traceSumPoly L q e).eval x := by
  have hx : x ^ (q ^ e) = x := by rw [← hcard, FiniteField.pow_card]
  have h₁ := congrArg (Polynomial.eval x) (traceSumPoly_succ L q e)
  have h₂ := congrArg (Polynomial.eval x) (traceSumPoly_succ_eq_X_add_pow (R := L) hp hq e)
  simp only [eval_add, eval_pow, eval_X, hx] at h₁ h₂
  linear_combination h₁ - h₂

/-- If `|L| = q^e` and `houPoly L q n` agrees pointwise on `L` with a polynomial `P`, then
`(n, e; q)` is desirable over `L` if and only if `P` is a permutation polynomial of `L`. -/
theorem isDesirable_iff_isPermutation_of_eval_eq {L : Type*} [Field L] [Fintype L]
    {n e q : ℕ} {P : L[X]} (hcard : Fintype.card L = q ^ e)
    (heval : ∀ x : L, (houPoly L q n).eval x = P.eval x) :
    IsDesirable L n e q ↔ P.IsPermutation := by
  rw [isDesirable_iff, and_iff_right hcard, Polynomial.isPermutation_iff,
    Polynomial.isPermutation_iff,
    show (fun x : L ↦ (houPoly L q n).eval x) = fun x : L ↦ P.eval x from funext heval]

end FrobeniusHelpers

/-! ### 2. Exact Polynomial Reductions in Characteristic $2$ -/

section PolynomialQuestions

/-- In characteristic $2$ with $q = 2^m$ ($m \ge 2$) and even $e$,
$$g_{(q - 1) + (q - 1) q^{e/2} + q^e, q} =
  S_1 + S_{e/2}^{q^{e/2}} + S_e S_{e/2}^{q - 1}.$$ -/
theorem houPoly_pred_add_pred_mul_pow_half_add_pow {R : Type*} [CommRing R] [CharP R 2]
    {m q e : ℕ} (hq : q = 2 ^ m) (hm : 2 ≤ m) (he : Even e) :
    houPoly R q ((q - 1) + (q - 1) * q ^ (e / 2) + q ^ e) =
      traceSumPoly R q 1 + traceSumPoly R q (e / 2) ^ (q ^ (e / 2)) +
        traceSumPoly R q e * traceSumPoly R q (e / 2) ^ (q - 1) := by
  have h2 : (2 : R[X]) = 0 := poly_two_eq_zero
  have hq4 : 4 ≤ q := by
    rw [hq]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hq0 : (q : R[X]) = 0 := by
    have hdvd : 2 ∣ q := hq ▸ dvd_pow_self 2 (by omega)
    rw [← C_eq_natCast, (CharP.cast_eq_zero_iff R 2 q).mpr hdvd, map_zero]
  obtain ⟨k, rfl⟩ := he
  have hk : (k + k) / 2 = k := by omega
  rw [hk]
  set l := (q - 1) + (q - 1) * q ^ k
  have hshift := houPoly_add_pow (R := R) Nat.prime_two hq (by omega) l (k + k)
  have hl0 : houPoly R q l = -1 - traceSumPoly R q k ^ (q - 1) := by
    have h := houPoly_pred_mul_pow_add_pred_mul_pow (R := R) Nat.prime_two hq (by omega) 0 k
    simpa [l] using h
  set cs : List ℕ := 1 :: List.replicate (q - 1) k
  have hcs_sum : (cs.map (q ^ ·)).sum = l + 1 := by
    simp [cs, l]
    omega
  have hl1 := houPoly_list_pow_of_length_eq_self (R := R) Nat.prime_two hq (by omega) (by omega)
    (cs := cs) (by simp [cs]; omega)
  rw [hcs_sum] at hl1
  have hcs_tr : (cs.map (traceSumPoly R q ·)).sum =
      traceSumPoly R q 1 + ((q - 1 : ℕ) : R[X]) * traceSumPoly R q k := by
    simp [cs, nsmul_eq_mul]
  have hpred_cast : ((q - 1 : ℕ) : R[X]) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), hq0, zero_sub, Nat.cast_one]
  have hSk : traceSumPoly R q (k + k) = traceSumPoly R q k + traceSumPoly R q k ^ (q ^ k) :=
    traceSumPoly_add_eq_add_pow Nat.prime_two hq k k
  rw [hshift, hl1, hcs_tr, hpred_cast, hl0]
  linear_combination -hSk +
    (-traceSumPoly R q 1 - traceSumPoly R q k ^ (q ^ k) -
      traceSumPoly R q (k + k) * traceSumPoly R q k ^ (q - 1)) * h2

/-- Desirable-triple criterion for $n = (q - 1) + (q - 1) q^{e/2} + q^e$ over $\mathbb{F}_{q^e}$
in characteristic $2$. -/
theorem isDesirable_question_one_iff {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {m q e : ℕ} (hq : q = 2 ^ m) (hm : 2 ≤ m) (he : Even e)
    (hcard : Fintype.card L = q ^ e) :
    IsDesirable L ((q - 1) + (q - 1) * q ^ (e / 2) + q ^ e) e q ↔
      (traceSumPoly L q 1 + traceSumPoly L q (e / 2) ^ (q ^ (e / 2)) +
        traceSumPoly L q e * traceSumPoly L q (e / 2) ^ (q - 1)).IsPermutation := by
  rw [isDesirable_iff, and_iff_right hcard,
    houPoly_pred_add_pred_mul_pow_half_add_pow hq hm he]

/-- In characteristic $2$ for $q = 4$ and $e \ge 2$,
$$g_{1 + 4^{e - 2} + 4^{e - 1} + 2 \cdot 4^e, 4} =
  S_{e - 1} S_e + S_2^{4^{e - 2}} S_{e - 1} + S_e^2.$$ -/
theorem houPoly_four_one_add_pow_sub_two_add_pow_sub_one_add_two_mul_pow {R : Type*}
    [CommRing R] [CharP R 2] {e : ℕ} (he : 2 ≤ e) :
    houPoly R 4 (1 + 4 ^ (e - 2) + 4 ^ (e - 1) + 2 * 4 ^ e) =
      traceSumPoly R 4 (e - 1) * traceSumPoly R 4 e +
        traceSumPoly R 4 2 ^ (4 ^ (e - 2)) * traceSumPoly R 4 (e - 1) +
        traceSumPoly R 4 e ^ 2 := by
  have h2 : (2 : R[X]) = 0 := poly_two_eq_zero
  let a : Fin (4 / 2) → ℕ := ![e - 2, e]
  let b : Fin (4 / 2) → ℕ := ![e - 1, e]
  have hthm := houPoly_one_add_sum_pow_add_pow (R := R) (m := 2) (q := 4) (by norm_num) le_rfl a b
  have hidx : 1 + ∑ i : Fin (4 / 2), (4 ^ a i + 4 ^ b i) =
      1 + 4 ^ (e - 2) + 4 ^ (e - 1) + 2 * 4 ^ e := by
    change 1 + ∑ i : Fin 2, (4 ^ a i + 4 ^ b i) = _
    rw [Fin.sum_univ_two]
    dsimp [a, b]
    ring
  rw [hidx] at hthm
  rw [hthm]
  change (∑ i : Fin 2, traceSumPoly R 4 (a i) * traceSumPoly R 4 (b i)) +
      ∑ i : Fin 2, ∑ j ∈ Finset.Ioi i,
        (traceSumPoly R 4 (a i) + traceSumPoly R 4 (b i)) *
          (traceSumPoly R 4 (a j) + traceSumPoly R 4 (b j)) = _
  have hI0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hI1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hI0, hI1, Finset.sum_singleton, Finset.sum_empty]
  dsimp [a, b]
  have hSe : traceSumPoly R 4 e =
      traceSumPoly R 4 (e - 2) + traceSumPoly R 4 2 ^ (4 ^ (e - 2)) := by
    conv_lhs => rw [show e = (e - 2) + 2 by omega]
    exact traceSumPoly_add_eq_add_pow (R := R) Nat.prime_two (m := 2) (by norm_num) (e - 2) 2
  linear_combination -traceSumPoly R 4 (e - 1) * hSe +
    ((traceSumPoly R 4 (e - 2) + traceSumPoly R 4 (e - 1)) * traceSumPoly R 4 e -
      traceSumPoly R 4 2 ^ (4 ^ (e - 2)) * traceSumPoly R 4 (e - 1)) * h2

/-- Desirable-triple criterion for $n = 1 + 4^{e - 2} + 4^{e - 1} + 2 \cdot 4^e$ over
$\mathbb{F}_{4^e}$ ($e \ge 2$) in characteristic $2$. -/
theorem isDesirable_question_two_iff {L : Type*} [Field L] [Fintype L] [CharP L 2] {e : ℕ}
    (he : 2 ≤ e) (hcard : Fintype.card L = 4 ^ e) :
    IsDesirable L (1 + 4 ^ (e - 2) + 4 ^ (e - 1) + 2 * 4 ^ e) e 4 ↔
      (traceSumPoly L 4 (e - 1) * traceSumPoly L 4 e +
        traceSumPoly L 4 2 ^ (4 ^ (e - 2)) * traceSumPoly L 4 (e - 1) +
        traceSumPoly L 4 e ^ 2).IsPermutation := by
  rw [isDesirable_iff, and_iff_right hcard,
    houPoly_four_one_add_pow_sub_two_add_pow_sub_one_add_two_mul_pow he]

/-- In characteristic $2$ with $q = 2^m$ ($m \ge 2$) and even $e$,
$$g_{1 + (q - 1) q^{e/2} + (q - 1) q^e, q} =
  S_{e/2 + 1}^{q^{e/2}} + S_e + S_e (S_{e/2}^{q^{e/2}})^{q - 1}.$$ -/
theorem houPoly_one_add_pred_mul_pow_half_add_pred_mul_pow {R : Type*} [CommRing R] [CharP R 2]
    {m q e : ℕ} (hq : q = 2 ^ m) (hm : 2 ≤ m) (he : Even e) :
    houPoly R q (1 + (q - 1) * q ^ (e / 2) + (q - 1) * q ^ e) =
      traceSumPoly R q (e / 2 + 1) ^ (q ^ (e / 2)) + traceSumPoly R q e +
        traceSumPoly R q e * (traceSumPoly R q (e / 2) ^ (q ^ (e / 2))) ^ (q - 1) := by
  obtain ⟨k, rfl⟩ := he
  have hk : (k + k) / 2 = k := by omega
  rw [hk, houPoly_one_add_pred_mul_pow_add_pred_mul_pow hq hm (a := k) (b := k + k) (by omega),
    show k + k + 1 - k = k + 1 by omega,
    traceSumPoly_sub_eq_pow Nat.prime_two hq (a := k) (b := k + k) (by omega),
    show k + k - k = k by omega]

/-- Desirable-triple criterion for $n = 1 + (q - 1) q^{e/2} + (q - 1) q^e$ over $\mathbb{F}_{q^e}$
in characteristic $2$. -/
theorem isDesirable_question_three_iff {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {m q e : ℕ} (hq : q = 2 ^ m) (hm : 2 ≤ m) (he : Even e)
    (hcard : Fintype.card L = q ^ e) :
    IsDesirable L (1 + (q - 1) * q ^ (e / 2) + (q - 1) * q ^ e) e q ↔
      (traceSumPoly L q (e / 2 + 1) ^ (q ^ (e / 2)) + traceSumPoly L q e +
        traceSumPoly L q e *
          (traceSumPoly L q (e / 2) ^ (q ^ (e / 2))) ^ (q - 1)).IsPermutation := by
  rw [isDesirable_iff, and_iff_right hcard,
    houPoly_one_add_pred_mul_pow_half_add_pred_mul_pow hq hm he]

end PolynomialQuestions

/-! ### 3. Finite-Field Reductions for Base Index $(q - 1) + (q - 2) q^2$ -/

section QuestionsFourAndFive

/-- In characteristic $2$ with $q = 2^m$ ($m \ge 2$), for all exponents $a, b \ge 0$,
$$g_{(q - 1) + (q - 2) q^2 + q^a + q^b, q} =
  X + S_a + S_b + S_a S_b S_2^{q - 2}.$$ -/
theorem houPoly_pred_add_sub_two_mul_sq_add_pow_add_pow {R : Type*} [CommRing R] [CharP R 2]
    {m q : ℕ} (hq : q = 2 ^ m) (hm : 2 ≤ m) (a b : ℕ) :
    houPoly R q ((q - 1) + (q - 2) * q ^ 2 + q ^ a + q ^ b) =
      X + traceSumPoly R q a + traceSumPoly R q b +
        traceSumPoly R q a * traceSumPoly R q b * traceSumPoly R q 2 ^ (q - 2) := by
  have h2 : (2 : R[X]) = 0 := poly_two_eq_zero
  have hq4 : 4 ≤ q := by
    rw [hq]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  set l := (q - 1) + (q - 2) * q ^ 2
  have hl0 : houPoly R q l = -traceSumPoly R q 2 ^ (q - 2) := by
    have h := houPoly_sub_one_mul_pow_add_sub_two_mul_pow (R := R) Nat.prime_two hq (by omega) 0 2
    simpa [l] using h
  have hl1 : houPoly R q (l + 1) = -1 := by
    have hidx : l + 1 = 1 * q ^ 1 + (q - 2) * q ^ 2 := by
      dsimp [l]; rw [one_mul, pow_one]; omega
    rw [hidx, houPoly_mul_pow_add_mul_pow_of_eq_pred Nat.prime_two hq (by omega) (by omega)]
  set cs : List ℕ := 0 :: 1 :: List.replicate (q - 2) 2
  have hcs_sum : (cs.map (q ^ ·)).sum = l + 2 := by
    simp [cs, l]
    omega
  have hl2 := houPoly_list_pow_of_length_eq_self (R := R) Nat.prime_two hq (by omega) (by omega)
    (cs := cs) (by simp [cs]; omega)
  rw [hcs_sum] at hl2
  have hsub2_zero : ((q - 2 : ℕ) : R[X]) = 0 := by
    have hdvd : 2 ∣ q - 2 := by
      have hq_dvd : 2 ∣ q := hq ▸ dvd_pow_self 2 (by omega)
      exact Nat.dvd_sub hq_dvd dvd_rfl
    rw [← C_eq_natCast, (CharP.cast_eq_zero_iff R 2 (q - 2)).mpr hdvd, map_zero]
  have hcs_tr : (cs.map (traceSumPoly R q ·)).sum = X := by
    simp [cs, nsmul_eq_mul, hsub2_zero]
  rw [houPoly_add_pow_add_pow Nat.prime_two hq (by omega) l a b, hl0, hl1, hl2, hcs_tr]
  linear_combination (-X - traceSumPoly R q a - traceSumPoly R q b -
    traceSumPoly R q a * traceSumPoly R q b * traceSumPoly R q 2 ^ (q - 2)) * h2

/-- Over any finite field $L$ of characteristic $2$ with $|L| = q^e$ ($q = 2^m \ge 4$),
for every $x \in L$,
$$g_{(q - 1) + (q - 2) q^2 + q^e + q^{e + 2}, q}(x) =
  x^q + S_e(x)^2 S_2(x)^{q - 2} + S_e(x) S_2(x)^{q - 1}.$$ -/
theorem eval_houPoly_question_four {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {m q e : ℕ} (hq : q = 2 ^ m) (hm : 2 ≤ m) (hcard : Fintype.card L = q ^ e) (x : L) :
    (houPoly L q ((q - 1) + (q - 2) * q ^ 2 + q ^ e + q ^ (e + 2))).eval x =
      x ^ q + (traceSumPoly L q e).eval x ^ 2 * (traceSumPoly L q 2).eval x ^ (q - 2) +
        (traceSumPoly L q e).eval x * (traceSumPoly L q 2).eval x ^ (q - 1) := by
  have h2 : (2 : L) = 0 := ring_two_eq_zero
  have hq4 : 4 ≤ q := by
    rw [hq]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  rw [houPoly_pred_add_sub_two_mul_sq_add_pow_add_pow hq hm e (e + 2)]
  simp only [eval_add, eval_mul, eval_pow, eval_X,
    eval_traceSumPoly_add_of_card_eq_pow hcard 2 x]
  set s₂ := (traceSumPoly L q 2).eval x
  set sₑ := (traceSumPoly L q e).eval x
  have hs₂_eq : s₂ = x + x ^ q := by dsimp only [s₂]; simp [traceSumPoly_two]
  have hs₂_pow : s₂ * s₂ ^ (q - 2) = s₂ ^ (q - 1) := by
    rw [← pow_succ', show q - 2 + 1 = q - 1 by omega]
  linear_combination hs₂_eq + sₑ * hs₂_pow + (x + sₑ) * h2

/-- Desirable-triple criterion for $n = (q - 1) + (q - 2) q^2 + q^e + q^{e + 2}$ over
$\mathbb{F}_{q^e}$ in characteristic $2$. -/
theorem isDesirable_question_four_iff {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {m q e : ℕ} (hq : q = 2 ^ m) (hm : 2 ≤ m) (hcard : Fintype.card L = q ^ e) :
    IsDesirable L ((q - 1) + (q - 2) * q ^ 2 + q ^ e + q ^ (e + 2)) e q ↔
      (X ^ q + traceSumPoly L q e ^ 2 * traceSumPoly L q 2 ^ (q - 2) +
        traceSumPoly L q e * traceSumPoly L q 2 ^ (q - 1)).IsPermutation := by
  refine isDesirable_iff_isPermutation_of_eval_eq hcard fun x ↦ ?_
  rw [eval_houPoly_question_four hq hm hcard x]
  simp

/-- Over any finite field $L$ of characteristic $2$ with $|L| = q^e$ ($q = 2^m \ge 4$, $e \ge 1$),
for every $x \in L$,
$$g_{(q - 1) + (q - 2) q^2 + q^{e - 1} + q^{e + 1}, q}(x) =
  x^{q^{e - 1}} + x S_2(x)^{q - 2} S_{e - 1}(x) + S_2(x)^{q - 2} S_{e - 1}(x) S_e(x).$$ -/
theorem eval_houPoly_question_five {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {m q e : ℕ} (hq : q = 2 ^ m) (hm : 2 ≤ m) (he : 1 ≤ e)
    (hcard : Fintype.card L = q ^ e) (x : L) :
    (houPoly L q ((q - 1) + (q - 2) * q ^ 2 + q ^ (e - 1) + q ^ (e + 1))).eval x =
      x ^ (q ^ (e - 1)) +
        x * (traceSumPoly L q 2).eval x ^ (q - 2) * (traceSumPoly L q (e - 1)).eval x +
        (traceSumPoly L q 2).eval x ^ (q - 2) *
          (traceSumPoly L q (e - 1)).eval x * (traceSumPoly L q e).eval x := by
  have h2 : (2 : L) = 0 := ring_two_eq_zero
  rw [houPoly_pred_add_sub_two_mul_sq_add_pow_add_pow hq hm (e - 1) (e + 1)]
  simp only [eval_add, eval_mul, eval_pow, eval_X,
    eval_traceSumPoly_add_of_card_eq_pow hcard 1 x, traceSumPoly_one]
  have hSe : (traceSumPoly L q e).eval x =
      (traceSumPoly L q (e - 1)).eval x + x ^ (q ^ (e - 1)) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega]
    simp [traceSumPoly_succ]
  linear_combination hSe + (x + (traceSumPoly L q (e - 1)).eval x) * h2

/-- Desirable-triple criterion for $n = (q - 1) + (q - 2) q^2 + q^{e - 1} + q^{e + 1}$ over
$\mathbb{F}_{q^e}$ ($e \ge 1$) in characteristic $2$. -/
theorem isDesirable_question_five_iff {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {m q e : ℕ} (hq : q = 2 ^ m) (hm : 2 ≤ m) (he : 1 ≤ e)
    (hcard : Fintype.card L = q ^ e) :
    IsDesirable L ((q - 1) + (q - 2) * q ^ 2 + q ^ (e - 1) + q ^ (e + 1)) e q ↔
      (X ^ (q ^ (e - 1)) +
        X * traceSumPoly L q 2 ^ (q - 2) * traceSumPoly L q (e - 1) +
        traceSumPoly L q 2 ^ (q - 2) *
          traceSumPoly L q (e - 1) * traceSumPoly L q e).IsPermutation := by
  refine isDesirable_iff_isPermutation_of_eval_eq hcard fun x ↦ ?_
  rw [eval_houPoly_question_five hq hm he hcard x]
  simp

end QuestionsFourAndFive

/-! ### 4. Base-$4$ Finite-Field Reductions -/

section BaseFourQuestions

/-- In characteristic $2$ for $q = 4$ and arbitrary exponents $a, b, c, d \ge 0$,
$$g_{1 + 2 \cdot 4^a + 2 \cdot 4^b + 4^c + 2 \cdot 4^d, 4} =
  S_a^2 + S_b^2 + S_d^2 + S_c \bigl(X + S_a^2 S_b^2 + S_d^2 (S_a^2 + S_b^2)\bigr).$$ -/
theorem houPoly_four_one_add_two_mul_pows {R : Type*} [CommRing R] [CharP R 2]
    (a b c d : ℕ) :
    houPoly R 4 (1 + 2 * 4 ^ a + 2 * 4 ^ b + 4 ^ c + 2 * 4 ^ d) =
      traceSumPoly R 4 a ^ 2 + traceSumPoly R 4 b ^ 2 + traceSumPoly R 4 d ^ 2 +
        traceSumPoly R 4 c *
          (X + traceSumPoly R 4 a ^ 2 * traceSumPoly R 4 b ^ 2 +
            traceSumPoly R 4 d ^ 2 *
              (traceSumPoly R 4 a ^ 2 + traceSumPoly R 4 b ^ 2)) := by
  have hg1 : houPoly R 4 1 = 0 := houPoly_of_lt (by omega)
  have hg2 : houPoly R 4 2 = 0 := houPoly_of_lt (by omega)
  have hg3 : houPoly R 4 3 = 1 := houPoly_pred_of_charTwo R (by omega)
  have hg4 : houPoly R 4 4 = 0 := houPoly_self_of_three_le R (by omega)
  have hg5 : houPoly R 4 5 = 0 := by
    simp
  have hg6 : houPoly R 4 6 = 1 := by
    rw [show (6 : ℕ) = 2 + 4 by omega, houPoly_add_self R (by omega), hg2, hg3, mul_zero,
      zero_add]
  have hg7 : houPoly R 4 7 = X := by
    rw [show (7 : ℕ) = 3 + 4 by omega, houPoly_add_self R (by omega), hg3, hg4, mul_one,
      add_zero]
  have hg8 : houPoly R 4 8 = 0 := by
    rw [show (8 : ℕ) = 4 + 4 by omega, houPoly_add_self R (by omega), hg4, hg5, mul_zero,
      add_zero]
  have hstep2 := fun l k ↦
    houPoly_add_two_mul_pow_charTwo (R := R) (m := 2) (q := 4) (by norm_num) (by omega) l k
  have hstep1 := fun l k ↦
    houPoly_add_pow (R := R) Nat.prime_two (m := 2) (q := 4) (by norm_num) (by omega) l k
  rw [hstep2, show 1 + 2 * 4 ^ a + 2 * 4 ^ b + 4 ^ c + 2 =
      (1 + 2 * 4 ^ a + 2 * 4 ^ b + 2) + 4 ^ c by omega,
    hstep1, hstep1,
    show 1 + 2 * 4 ^ a + 2 * 4 ^ b + 2 + 1 = (1 + 2 * 4 ^ a + 3) + 2 * 4 ^ b by omega,
    show 1 + 2 * 4 ^ a + 2 * 4 ^ b + 2 = (1 + 2 * 4 ^ a + 2) + 2 * 4 ^ b by omega,
    show 1 + 2 * 4 ^ a + 2 * 4 ^ b + 1 = (1 + 2 * 4 ^ a + 1) + 2 * 4 ^ b by omega,
    hstep2, hstep2, hstep2, hstep2,
    show 1 + 2 * 4 ^ a + 3 + 2 = 6 + 2 * 4 ^ a by omega,
    show 1 + 2 * 4 ^ a + 3 = 4 + 2 * 4 ^ a by omega,
    show 1 + 2 * 4 ^ a + 2 + 2 = 5 + 2 * 4 ^ a by omega,
    show 1 + 2 * 4 ^ a + 2 = 3 + 2 * 4 ^ a by omega,
    show 1 + 2 * 4 ^ a + 1 = 2 + 2 * 4 ^ a by omega,
    hstep2, hstep2, hstep2, hstep2, hstep2, hstep2]
  simp only [Nat.reduceAdd, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  ring

private lemma eval_traceSumPoly_half_pow_four_pow_pred {L : Type*} [Field L] [Fintype L]
    [CharP L 2] {e : ℕ} (he : 2 ≤ e) (he_even : Even e) (hcard : Fintype.card L = 4 ^ e)
    (x : L) :
    ((traceSumPoly L 4 (e / 2)).eval x) ^ (4 ^ (e - 1)) =
      (traceSumPoly L 4 e).eval x + (traceSumPoly L 4 (e - 1)).eval x +
        (traceSumPoly L 4 (e / 2 - 1)).eval x := by
  have h2 : (2 : L) = 0 := ring_two_eq_zero
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hhalf_pos : 1 ≤ e / 2 := by
    obtain ⟨k, rfl⟩ := he_even
    omega
  have hleft : (traceSumPoly L 4 (e / 2)).eval x =
      x + ((traceSumPoly L 4 (e / 2 - 1)).eval x) ^ 4 := by
    conv_lhs => rw [show e / 2 = (e / 2 - 1) + 1 by omega]
    have h := congrArg (Polynomial.eval x)
      (traceSumPoly_succ_eq_X_add_pow (R := L) Nat.prime_two (m := 2) (q := 4)
        (by norm_num) (e / 2 - 1))
    simpa using h
  have hpow4 : 4 ^ (e - 1) = 2 ^ (2 * (e - 1)) := by
    rw [pow_mul]
    norm_num
  have hpow_add :
      (x + ((traceSumPoly L 4 (e / 2 - 1)).eval x) ^ 4) ^ (4 ^ (e - 1)) =
        x ^ (4 ^ (e - 1)) + (((traceSumPoly L 4 (e / 2 - 1)).eval x) ^ 4) ^ (4 ^ (e - 1)) := by
    rw [hpow4, add_pow_char_pow]
  have hcard_pow :
      (((traceSumPoly L 4 (e / 2 - 1)).eval x) ^ 4) ^ (4 ^ (e - 1)) =
        (traceSumPoly L 4 (e / 2 - 1)).eval x := by
    rw [← pow_mul, show 4 * 4 ^ (e - 1) = 4 ^ e by
      conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ'],
      ← hcard, FiniteField.pow_card]
  have hSe : (traceSumPoly L 4 e).eval x =
      (traceSumPoly L 4 (e - 1)).eval x + x ^ (4 ^ (e - 1)) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega]
    simp [traceSumPoly_succ]
  rw [hleft, hpow_add, hcard_pow]
  linear_combination -hSe - (traceSumPoly L 4 (e - 1)).eval x * h2

/-- Over any finite field $L$ of characteristic $2$ with $|L| = 4^e$ and even $e \ge 2$,
for every $x \in L$, $g_{1 + 2 \cdot 4^{e/2 - 1} + 2 \cdot 4^{e - 1} + 4^e +
2 \cdot 4^{(3e - 2)/2}, 4}(x)$ evaluates to the degree-$5$ trace-sum polynomial in $S_{e/2 - 1}$,
$S_{e/2}$, $S_{e - 1}$, $S_e$, and $S_{3e/2 - 1}$. -/
theorem eval_houPoly_question_six {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {e : ℕ} (he : 2 ≤ e) (he_even : Even e) (hcard : Fintype.card L = 4 ^ e) (x : L) :
    (houPoly L 4
      (1 + 2 * 4 ^ (e / 2 - 1) + 2 * 4 ^ (e - 1) + 4 ^ e +
        2 * 4 ^ ((3 * e - 2) / 2))).eval x =
      (traceSumPoly L 4 (e / 2 - 1)).eval x ^ 2 +
        (traceSumPoly L 4 (e / 2)).eval x ^ (2 * 4 ^ (e - 1)) +
        (traceSumPoly L 4 e).eval x * (traceSumPoly L 4 (3 * e / 2 - 1)).eval x +
        x * (traceSumPoly L 4 e).eval x +
        (traceSumPoly L 4 e).eval x * (traceSumPoly L 4 (e - 1)).eval x ^ 2 *
          (traceSumPoly L 4 (e / 2 - 1)).eval x ^ 2 +
        (traceSumPoly L 4 e).eval x * (traceSumPoly L 4 (3 * e / 2 - 1)).eval x +
        (traceSumPoly L 4 e).eval x * (traceSumPoly L 4 (3 * e / 2 - 1)).eval x ^ 2 *
          ((traceSumPoly L 4 (e / 2 - 1)).eval x ^ 2 +
            (traceSumPoly L 4 (e - 1)).eval x ^ 2) := by
  have h2 : (2 : L) = 0 := ring_two_eq_zero
  have hexp_eq : (3 * e - 2) / 2 = 3 * e / 2 - 1 := by
    obtain ⟨k, rfl⟩ := he_even
    omega
  have hexp_add : 3 * e / 2 - 1 = e + (e / 2 - 1) := by
    obtain ⟨k, rfl⟩ := he_even
    omega
  rw [hexp_eq, houPoly_four_one_add_two_mul_pows]
  simp only [eval_add, eval_mul, eval_pow, eval_X]
  have hhalf_sq :
      (traceSumPoly L 4 (e / 2)).eval x ^ (2 * 4 ^ (e - 1)) =
        ((traceSumPoly L 4 (e / 2)).eval x ^ (4 ^ (e - 1))) ^ 2 := by
    rw [mul_comm 2, pow_mul]
  rw [hhalf_sq, eval_traceSumPoly_half_pow_four_pow_pred he he_even hcard x]
  have hC : (traceSumPoly L 4 (3 * e / 2 - 1)).eval x =
      (traceSumPoly L 4 e).eval x + (traceSumPoly L 4 (e / 2 - 1)).eval x := by
    rw [hexp_add]
    exact eval_traceSumPoly_add_of_card_eq_pow hcard (e / 2 - 1) x
  set A := (traceSumPoly L 4 (e / 2 - 1)).eval x
  set B := (traceSumPoly L 4 (e - 1)).eval x
  set C := (traceSumPoly L 4 (3 * e / 2 - 1)).eval x
  set T := (traceSumPoly L 4 e).eval x
  have hC_sq : C ^ 2 = (T + A) ^ 2 := by rw [hC]
  linear_combination hC_sq + (-T * B - B * A - T * C) * h2

/-- Simplified evaluation form of
$g_{1 + 2 \cdot 4^{e/2 - 1} + 2 \cdot 4^{e - 1} + 4^e + 2 \cdot 4^{(3e - 2)/2}, 4}(x)$ over
$\mathbb{F}_{4^e}$ ($e \ge 2$ even) in terms of $S_{e/2 - 1}$, $S_{e - 1}$, and $S_e$ alone. -/
theorem eval_houPoly_question_six_simplified {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {e : ℕ} (he : 2 ≤ e) (he_even : Even e) (hcard : Fintype.card L = 4 ^ e) (x : L) :
    (houPoly L 4
      (1 + 2 * 4 ^ (e / 2 - 1) + 2 * 4 ^ (e - 1) + 4 ^ e +
        2 * 4 ^ ((3 * e - 2) / 2))).eval x =
      (traceSumPoly L 4 (e - 1)).eval x ^ 2 + (traceSumPoly L 4 e).eval x ^ 2 +
        x * (traceSumPoly L 4 e).eval x +
        (traceSumPoly L 4 e).eval x * (traceSumPoly L 4 (e / 2 - 1)).eval x ^ 4 +
        (traceSumPoly L 4 e).eval x ^ 3 *
          ((traceSumPoly L 4 (e / 2 - 1)).eval x ^ 2 +
            (traceSumPoly L 4 (e - 1)).eval x ^ 2) := by
  have h2 : (2 : L) = 0 := ring_two_eq_zero
  have hexp_eq : (3 * e - 2) / 2 = e + (e / 2 - 1) := by
    obtain ⟨k, rfl⟩ := he_even
    omega
  rw [hexp_eq, houPoly_four_one_add_two_mul_pows]
  simp only [eval_add, eval_mul, eval_pow, eval_X,
    eval_traceSumPoly_add_of_card_eq_pow hcard (e / 2 - 1) x]
  set A := (traceSumPoly L 4 (e / 2 - 1)).eval x
  set B := (traceSumPoly L 4 (e - 1)).eval x
  set T := (traceSumPoly L 4 e).eval x
  linear_combination (A ^ 2 + T * A + T * (T * A) * (A ^ 2 + B ^ 2) + T * A ^ 2 * B ^ 2) * h2

/-- Desirable-triple criterion for
$n = 1 + 2 \cdot 4^{e/2 - 1} + 2 \cdot 4^{e - 1} + 4^e + 2 \cdot 4^{(3e - 2)/2}$ over
$\mathbb{F}_{4^e}$ ($e \ge 2$ even) in characteristic $2$. -/
theorem isDesirable_question_six_iff {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {e : ℕ} (he : 2 ≤ e) (he_even : Even e) (hcard : Fintype.card L = 4 ^ e) :
    IsDesirable L
        (1 + 2 * 4 ^ (e / 2 - 1) + 2 * 4 ^ (e - 1) + 4 ^ e + 2 * 4 ^ ((3 * e - 2) / 2)) e 4 ↔
      (traceSumPoly L 4 (e / 2 - 1) ^ 2 +
        traceSumPoly L 4 (e / 2) ^ (2 * 4 ^ (e - 1)) +
        traceSumPoly L 4 e * traceSumPoly L 4 (3 * e / 2 - 1) +
        X * traceSumPoly L 4 e +
        traceSumPoly L 4 e * traceSumPoly L 4 (e - 1) ^ 2 * traceSumPoly L 4 (e / 2 - 1) ^ 2 +
        traceSumPoly L 4 e * traceSumPoly L 4 (3 * e / 2 - 1) +
        traceSumPoly L 4 e * traceSumPoly L 4 (3 * e / 2 - 1) ^ 2 *
          (traceSumPoly L 4 (e / 2 - 1) ^ 2 + traceSumPoly L 4 (e - 1) ^ 2)).IsPermutation := by
  refine isDesirable_iff_isPermutation_of_eval_eq hcard fun x ↦ ?_
  rw [eval_houPoly_question_six he he_even hcard x]
  simp

private lemma houPoly_four_61 {R : Type*} [CommRing R] [CharP R 2] :
    houPoly R 4 61 = X + X ^ 13 := by
  have h2 : (2 : R[X]) = 0 := poly_two_eq_zero
  have h : (61 : ℕ) = 1 + (4 - 1) * 4 ^ 1 + (4 - 1) * 4 ^ 2 := by decide
  rw [h, houPoly_one_add_pred_mul_pow_add_pred_mul_pow (R := R) (m := 2) (q := 4)
      (by norm_num) le_rfl (by omega : 1 ≤ 2 + 1),
    show 2 + 1 - 1 = 2 by omega, pow_one, traceSumPoly_one, traceSumPoly_two]
  linear_combination
    (X ^ 4 + 2 * X ^ 7 + 3 * X ^ 10 + 2 * X ^ 13 + X ^ 16) * h2

private lemma houPoly_four_62 {R : Type*} [CommRing R] [CharP R 2] :
    houPoly R 4 62 = X ^ 2 + X ^ 14 := by
  have h2 : (2 : R[X]) = 0 := poly_two_eq_zero
  have hrec := houPoly_add_self R (q := 4) (by omega) 61
  have h65 : houPoly R 4 (61 + 4) = 0 := by
    rw [show (61 + 4 : ℕ) = 1 + 4 ^ 3 by decide,
      houPoly_add_pow Nat.prime_two (m := 2) (q := 4) (by norm_num) (by omega) 1 3,
      houPoly_of_lt (by omega), houPoly_of_lt (by omega), mul_zero, add_zero]
  rw [h65, houPoly_four_61] at hrec
  linear_combination -hrec - (X ^ 2 + X ^ 14) * h2

private lemma houPoly_four_63 {R : Type*} [CommRing R] [CharP R 2] :
    houPoly R 4 63 = 1 + X ^ 3 + X ^ 15 := by
  have h2 : (2 : R[X]) = 0 := poly_two_eq_zero
  have hrec := houPoly_add_self R (q := 4) (by omega) 62
  have h66 : houPoly R 4 (62 + 4) = 1 := by
    rw [show (62 + 4 : ℕ) = 2 + 4 ^ 3 by decide,
      houPoly_add_pow Nat.prime_two (m := 2) (q := 4) (by norm_num) (by omega) 2 3,
      houPoly_pred_of_charTwo R (by omega), houPoly_of_lt (by omega), mul_zero, add_zero]
  rw [h66, houPoly_four_62] at hrec
  linear_combination -hrec - (X ^ 3 + X ^ 15) * h2

private lemma houPoly_four_189 {R : Type*} [CommRing R] [CharP R 2] :
    houPoly R 4 189 = 1 + X ^ 3 + X ^ 15 + traceSumPoly R 4 3 ^ 2 * (X + X ^ 13) := by
  rw [show (189 : ℕ) = 61 + 2 * 4 ^ 3 by decide,
    houPoly_add_two_mul_pow_charTwo (m := 2) (q := 4) (by norm_num) (by omega) 61 3,
    houPoly_four_63, houPoly_four_61]

private lemma houPoly_four_190 {R : Type*} [CommRing R] [CharP R 2] :
    houPoly R 4 190 = traceSumPoly R 4 3 ^ 2 * (X ^ 2 + X ^ 14) := by
  have h64 : houPoly R 4 64 = 0 := by
    rw [show (64 : ℕ) = 0 + 4 ^ 3 by decide,
      houPoly_add_pow Nat.prime_two (m := 2) (q := 4) (by norm_num) (by omega) 0 3,
      houPoly_of_lt (by omega), houPoly_of_lt (by omega), mul_zero, add_zero]
  rw [show (190 : ℕ) = 62 + 2 * 4 ^ 3 by decide,
    houPoly_add_two_mul_pow_charTwo (m := 2) (q := 4) (by norm_num) (by omega) 62 3,
    show (62 + 2 : ℕ) = 64 by decide, h64, houPoly_four_62, zero_add]

private lemma houPoly_four_191 {R : Type*} [CommRing R] [CharP R 2] :
    houPoly R 4 191 = traceSumPoly R 4 3 ^ 2 * (1 + X ^ 3 + X ^ 15) := by
  have h65 : houPoly R 4 65 = 0 := by
    rw [show (65 : ℕ) = 1 + 4 ^ 3 by decide,
      houPoly_add_pow Nat.prime_two (m := 2) (q := 4) (by norm_num) (by omega) 1 3,
      houPoly_of_lt (by omega), houPoly_of_lt (by omega), mul_zero, add_zero]
  rw [show (191 : ℕ) = 63 + 2 * 4 ^ 3 by decide,
    houPoly_add_two_mul_pow_charTwo (m := 2) (q := 4) (by norm_num) (by omega) 63 3,
    show (63 + 2 : ℕ) = 65 by decide, h65, houPoly_four_63, zero_add]

/-- Simplified evaluation form of
$g_{1 + 3 \cdot 4 + 3 \cdot 4^2 + 2 \cdot 4^3 + 4^e + 4^{e + 1}, 4}(x)$ over any finite field $L$
of characteristic $2$ with $|L| = 4^e$. -/
theorem eval_houPoly_question_seven_simplified {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {e : ℕ} (hcard : Fintype.card L = 4 ^ e) (x : L) :
    (houPoly L 4 (1 + 3 * 4 + 3 * 4 ^ 2 + 2 * 4 ^ 3 + 4 ^ e + 4 ^ (e + 1))).eval x =
      (traceSumPoly L 4 3).eval x ^ 2 +
        (traceSumPoly L 4 e).eval x * (traceSumPoly L 4 (e + 1)).eval x *
          (1 + x ^ 3 + x ^ 15 + (traceSumPoly L 4 3).eval x ^ 2 * (x + x ^ 13)) := by
  have h2 : (2 : L) = 0 := ring_two_eq_zero
  have hbase : 1 + 3 * 4 + 3 * 4 ^ 2 + 2 * 4 ^ 3 = 189 := by decide
  rw [hbase, houPoly_add_pow_add_pow Nat.prime_two (m := 2) (q := 4) (by norm_num)
      (by omega) 189 e (e + 1),
    show (189 + 2 : ℕ) = 191 by decide, show (189 + 1 : ℕ) = 190 by decide,
    houPoly_four_191, houPoly_four_190, houPoly_four_189]
  simp only [eval_add, eval_mul, eval_pow, eval_one, eval_X]
  have hSe1 : (traceSumPoly L 4 e).eval x + (traceSumPoly L 4 (e + 1)).eval x = x := by
    rw [eval_traceSumPoly_add_of_card_eq_pow hcard 1 x, traceSumPoly_one, eval_X]
    linear_combination (traceSumPoly L 4 e).eval x * h2
  rw [hSe1]
  linear_combination
    (traceSumPoly L 4 3).eval x ^ 2 * (x ^ 3 + x ^ 15) * h2

/-- Over any finite field $L$ of characteristic $2$ with $|L| = 4^e$, for every $x \in L$,
$g_{1 + 3 \cdot 4 + 3 \cdot 4^2 + 2 \cdot 4^3 + 4^e + 4^{e + 1}, 4}(x)$ evaluates to its factored
expression in $S_2(x)$, $S_3(x)$, $S_e(x)$, and $S_{e + 1}(x)$. -/
theorem eval_houPoly_question_seven {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {e : ℕ} (hcard : Fintype.card L = 4 ^ e) (x : L) :
    (houPoly L 4 (1 + 3 * 4 + 3 * 4 ^ 2 + 2 * 4 ^ 3 + 4 ^ e + 4 ^ (e + 1))).eval x =
      ((traceSumPoly L 4 2).eval x ^ 4 * (traceSumPoly L 4 3).eval x +
          x * (traceSumPoly L 4 3).eval x +
          (traceSumPoly L 4 e).eval x * (traceSumPoly L 4 (e + 1)).eval x) *
        (1 + (1 + x ^ (4 - 1)) * (traceSumPoly L 4 2).eval x ^ (4 - 1)) +
      x * (traceSumPoly L 4 3).eval x ^ 2 *
        ((1 + x ^ (4 - 1)) * (traceSumPoly L 4 2).eval x ^ 2 +
          x ^ 2 * (traceSumPoly L 4 2).eval x ^ (4 - 1)) +
      (traceSumPoly L 4 3).eval x ^ 2 * (traceSumPoly L 4 e).eval x *
        (traceSumPoly L 4 (e + 1)).eval x *
        ((1 + x ^ (4 - 1)) * (traceSumPoly L 4 2).eval x +
          x ^ (4 + 1) * (traceSumPoly L 4 2).eval x ^ 2) := by
  have h2 : (2 : L) = 0 := ring_two_eq_zero
  rw [eval_houPoly_question_seven_simplified hcard x]
  set u := (traceSumPoly L 4 e).eval x * (traceSumPoly L 4 (e + 1)).eval x
  have hs2 : (traceSumPoly L 4 2).eval x = x + x ^ 4 := by simp [traceSumPoly_two]
  set s₃ := (traceSumPoly L 4 3).eval x
  have hs3 : s₃ = x + x ^ 4 + x ^ 16 := by dsimp only [s₃]; simp [traceSumPoly_three]
  rw [hs2]
  have hs2_pow4 : (x + x ^ 4) ^ 4 + x = s₃ := by
    rw [hs3]
    linear_combination (2 * x ^ 7 + 3 * x ^ 10 + 2 * x ^ 13) * h2
  have hc1 : (1 + x ^ (4 - 1)) * (x + x ^ 4) ^ (4 - 1) = x ^ 3 + x ^ 15 := by
    linear_combination (2 * x ^ 6 + 3 * x ^ 9 + 2 * x ^ 12) * h2
  have hc2 : (1 + x ^ (4 - 1)) * (x + x ^ 4) ^ 2 + x ^ 2 * (x + x ^ 4) ^ (4 - 1) =
      x ^ 2 + x ^ 14 := by
    linear_combination (2 * x ^ 5 + 3 * x ^ 8 + 2 * x ^ 11) * h2
  have hc3 : (1 + x ^ (4 - 1)) * (x + x ^ 4) + x ^ (4 + 1) * (x + x ^ 4) ^ 2 =
      x + x ^ 13 := by
    linear_combination (x ^ 4 + x ^ 7 + x ^ 10) * h2
  have hfirst : (x + x ^ 4) ^ 4 * s₃ + x * s₃ = s₃ ^ 2 := by
    calc (x + x ^ 4) ^ 4 * s₃ + x * s₃ = ((x + x ^ 4) ^ 4 + x) * s₃ := by ring
      _ = s₃ * s₃ := by rw [hs2_pow4]
      _ = s₃ ^ 2 := by ring
  rw [hc1, hc2, hc3]
  calc s₃ ^ 2 + u * (1 + x ^ 3 + x ^ 15 + s₃ ^ 2 * (x + x ^ 13))
      = s₃ ^ 2 * (1 + (x ^ 3 + x ^ 15)) + x * s₃ ^ 2 * (x ^ 2 + x ^ 14) +
          u * (1 + (x ^ 3 + x ^ 15)) + s₃ ^ 2 * u * (x + x ^ 13) -
          s₃ ^ 2 * (x ^ 3 + x ^ 15) * 2 := by ring
    _ = ((x + x ^ 4) ^ 4 * s₃ + x * s₃ +
          (traceSumPoly L 4 e).eval x * (traceSumPoly L 4 (e + 1)).eval x) *
          (1 + (x ^ 3 + x ^ 15)) +
          x * s₃ ^ 2 * (x ^ 2 + x ^ 14) +
          s₃ ^ 2 * (traceSumPoly L 4 e).eval x * (traceSumPoly L 4 (e + 1)).eval x *
            (x + x ^ 13) := by
          rw [hfirst, h2, mul_zero, sub_zero]
          dsimp [u]
          ring

/-- Desirable-triple criterion for
$n = 1 + 3 \cdot 4 + 3 \cdot 4^2 + 2 \cdot 4^3 + 4^e + 4^{e + 1}$ over $\mathbb{F}_{4^e}$ in
characteristic $2$. -/
theorem isDesirable_question_seven_iff {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {e : ℕ} (hcard : Fintype.card L = 4 ^ e) :
    IsDesirable L (1 + 3 * 4 + 3 * 4 ^ 2 + 2 * 4 ^ 3 + 4 ^ e + 4 ^ (e + 1)) e 4 ↔
      ((traceSumPoly L 4 2 ^ 4 * traceSumPoly L 4 3 +
          X * traceSumPoly L 4 3 +
          traceSumPoly L 4 e * traceSumPoly L 4 (e + 1)) *
        (1 + (1 + X ^ (4 - 1)) * traceSumPoly L 4 2 ^ (4 - 1)) +
      X * traceSumPoly L 4 3 ^ 2 *
        ((1 + X ^ (4 - 1)) * traceSumPoly L 4 2 ^ 2 +
          X ^ 2 * traceSumPoly L 4 2 ^ (4 - 1)) +
      traceSumPoly L 4 3 ^ 2 * traceSumPoly L 4 e * traceSumPoly L 4 (e + 1) *
        ((1 + X ^ (4 - 1)) * traceSumPoly L 4 2 +
          X ^ (4 + 1) * traceSumPoly L 4 2 ^ 2)).IsPermutation := by
  refine isDesirable_iff_isPermutation_of_eval_eq hcard fun x ↦ ?_
  rw [eval_houPoly_question_seven hcard x]
  simp

private lemma houPoly_four_25 {R : Type*} [CommRing R] [CharP R 2] :
    houPoly R 4 25 = traceSumPoly R 4 2 := by
  have h2 : (2 : R[X]) = 0 := poly_two_eq_zero
  let cs : List ℕ := [0, 1, 1, 2]
  have hsum : (cs.map (4 ^ ·)).sum = 25 := by decide
  have h := houPoly_list_pow_of_length_eq_self (R := R) Nat.prime_two (m := 2) (q := 4)
    (by norm_num) (by omega) (by omega) (cs := cs) (by decide)
  rw [hsum] at h
  rw [h]
  simp only [cs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, traceSumPoly_zero,
    traceSumPoly_one, add_zero, zero_add]
  linear_combination (-X - traceSumPoly R 4 2) * h2

private lemma houPoly_four_27 {R : Type*} [CommRing R] [CharP R 2] :
    houPoly R 4 27 = 1 + X ^ 2 * traceSumPoly R 4 2 := by
  have h2 : (2 : R[X]) = 0 := poly_two_eq_zero
  have h11 : houPoly R 4 11 = -X ^ 2 := by
    have h := houPoly_sub_one_mul_pow_add_sub_two_mul_pow (R := R) Nat.prime_two (m := 2)
      (q := 4) (by norm_num) (by omega) 0 1
    simpa using h
  have h12 : houPoly R 4 12 = -1 := by
    have h := houPoly_mul_pow_add_mul_pow_of_eq_pred (R := R) Nat.prime_two (m := 2) (q := 4)
      (u := 3) (v := 0) (by norm_num) (by omega) (by omega) 1 0
    simpa using h
  rw [show (27 : ℕ) = 11 + 4 ^ 2 by decide,
    houPoly_add_pow Nat.prime_two (m := 2) (q := 4) (by norm_num) (by omega) 11 2,
    show (11 + 1 : ℕ) = 12 by decide, h12, h11]
  linear_combination (-1 - X ^ 2 * traceSumPoly R 4 2) * h2

/-- In characteristic $2$, $g_{29, 4}(X) = X^5$. -/
theorem houPoly_four_twenty_nine {R : Type*} [CommRing R] [CharP R 2] :
    houPoly R 4 29 = X ^ 5 := by
  have h2 : (2 : R[X]) = 0 := poly_two_eq_zero
  let cs : List ℕ := [0, 1, 1, 1]
  have hsum : (cs.map (4 ^ ·)).sum = 13 := by decide
  have h13 := houPoly_list_pow_of_length_eq_self (R := R) Nat.prime_two (m := 2) (q := 4)
    (by norm_num) (by omega) (by omega) (cs := cs) (by decide)
  rw [hsum] at h13
  simp only [cs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, traceSumPoly_zero,
    traceSumPoly_one, add_zero, zero_add] at h13
  have h14 : houPoly R 4 14 = X ^ 2 := by
    have h := houPoly_sub_two_mul_pow_add_sub_one_mul_pow (R := R) Nat.prime_two (m := 2)
      (q := 4) (by norm_num) (by omega) 0 1
    simpa using h
  rw [show (29 : ℕ) = 13 + 4 ^ 2 by decide,
    houPoly_add_pow Nat.prime_two (m := 2) (q := 4) (by norm_num) (by omega) 13 2,
    show (13 + 1 : ℕ) = 14 by decide, h14, h13, traceSumPoly_two]
  linear_combination (-X ^ 2 - 2 * X ^ 5) * h2

private lemma houPoly_four_153 {R : Type*} [CommRing R] [CharP R 2] :
    houPoly R 4 153 =
      1 + X ^ 2 * traceSumPoly R 4 2 + traceSumPoly R 4 2 * traceSumPoly R 4 3 ^ 2 := by
  rw [show (153 : ℕ) = 25 + 2 * 4 ^ 3 by decide,
    houPoly_add_two_mul_pow_charTwo (m := 2) (q := 4) (by norm_num) (by omega) 25 3,
    show (25 + 2 : ℕ) = 27 by decide, houPoly_four_27, houPoly_four_25]
  ring

private lemma houPoly_four_155 {R : Type*} [CommRing R] [CharP R 2] :
    houPoly R 4 155 =
      X ^ 5 + traceSumPoly R 4 3 ^ 2 * (1 + X ^ 2 * traceSumPoly R 4 2) := by
  rw [show (155 : ℕ) = 27 + 2 * 4 ^ 3 by decide,
    houPoly_add_two_mul_pow_charTwo (m := 2) (q := 4) (by norm_num) (by omega) 27 3,
    show (27 + 2 : ℕ) = 29 by decide, houPoly_four_twenty_nine, houPoly_four_27]

/-- Over any finite field $L$ of characteristic $2$ with $|L| = 4^e$, for every $x \in L$,
$$g_{1 + 2 \cdot 4 + 4^2 + 2 \cdot 4^3 + 2 \cdot 4^{e + 1}, 4}(x) =
  x S_3(x) + S_2(x)^4 S_3(x) + S_2(x)^5 + S_2(x) S_3(x) + S_e(x)^2 +
  x^4 S_2(x) + x^2 S_2(x) S_e(x)^2 + S_2(x) S_3(x)^2 S_e(x)^2.$$ -/
theorem eval_houPoly_question_eight {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {e : ℕ} (hcard : Fintype.card L = 4 ^ e) (x : L) :
    (houPoly L 4 (1 + 2 * 4 + 4 ^ 2 + 2 * 4 ^ 3 + 2 * 4 ^ (e + 1))).eval x =
      x * (traceSumPoly L 4 3).eval x +
        (traceSumPoly L 4 2).eval x ^ 4 * (traceSumPoly L 4 3).eval x +
        (traceSumPoly L 4 2).eval x ^ 5 +
        (traceSumPoly L 4 2).eval x * (traceSumPoly L 4 3).eval x +
        (traceSumPoly L 4 e).eval x ^ 2 +
        x ^ 4 * (traceSumPoly L 4 2).eval x +
        x ^ 2 * (traceSumPoly L 4 2).eval x * (traceSumPoly L 4 e).eval x ^ 2 +
        (traceSumPoly L 4 2).eval x * (traceSumPoly L 4 3).eval x ^ 2 *
          (traceSumPoly L 4 e).eval x ^ 2 := by
  have h2 : (2 : L) = 0 := ring_two_eq_zero
  have hbase : 1 + 2 * 4 + 4 ^ 2 + 2 * 4 ^ 3 = 153 := by decide
  rw [hbase, houPoly_add_two_mul_pow_charTwo (m := 2) (q := 4) (by norm_num) (by omega)
      153 (e + 1),
    show (153 + 2 : ℕ) = 155 by decide, houPoly_four_155, houPoly_four_153]
  simp only [eval_add, eval_mul, eval_pow, eval_one, eval_X,
    eval_traceSumPoly_add_of_card_eq_pow hcard 1 x, traceSumPoly_one]
  set sₑ := (traceSumPoly L 4 e).eval x
  set s₂ := (traceSumPoly L 4 2).eval x
  set s₃ := (traceSumPoly L 4 3).eval x
  have hs₂ : s₂ = x + x ^ 4 := by dsimp only [s₂]; simp [traceSumPoly_two]
  have hs₃ : s₃ = x + x ^ 4 + x ^ 16 := by dsimp only [s₃]; simp [traceSumPoly_three]
  have hs₂_pow4 : s₂ ^ 4 = x ^ 4 + x ^ 16 := by
    rw [hs₂]
    linear_combination (2 * x ^ 7 + 3 * x ^ 10 + 2 * x ^ 13) * h2
  have hsub : x * s₃ + s₂ ^ 4 * s₃ + s₂ ^ 5 + s₂ * s₃ = x ^ 5 + s₃ ^ 2 + x ^ 2 := by
    have hsum1 : x + s₂ ^ 4 = s₃ := by
      rw [hs₂_pow4, hs₃]
      ring
    have hsum2 : s₂ ^ 5 + s₂ * s₃ = x ^ 2 + x ^ 5 := by
      calc s₂ ^ 5 + s₂ * s₃ = s₂ * (s₂ ^ 4 + s₃) := by ring
        _ = (x + x ^ 4) * (x ^ 4 + x ^ 16 + (x + x ^ 4 + x ^ 16)) := by rw [hs₂_pow4, hs₃, hs₂]
        _ = x ^ 2 + x ^ 5 + (x + x ^ 4) * (x ^ 4 + x ^ 16) * 2 := by ring
        _ = x ^ 2 + x ^ 5 := by rw [h2]; ring
    calc x * s₃ + s₂ ^ 4 * s₃ + s₂ ^ 5 + s₂ * s₃
        = (x + s₂ ^ 4) * s₃ + (s₂ ^ 5 + s₂ * s₃) := by ring
      _ = s₃ * s₃ + (x ^ 2 + x ^ 5) := by rw [hsum1, hsum2]
      _ = x ^ 5 + s₃ ^ 2 + x ^ 2 := by ring
  linear_combination -hsub +
    (sₑ * x * (1 + x ^ 2 * s₂ + s₂ * s₃ ^ 2) + x ^ 2 * s₂ * s₃ ^ 2) * h2

/-- Desirable-triple criterion for
$n = 1 + 2 \cdot 4 + 4^2 + 2 \cdot 4^3 + 2 \cdot 4^{e + 1}$ over $\mathbb{F}_{4^e}$ in
characteristic $2$. -/
theorem isDesirable_question_eight_iff {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {e : ℕ} (hcard : Fintype.card L = 4 ^ e) :
    IsDesirable L (1 + 2 * 4 + 4 ^ 2 + 2 * 4 ^ 3 + 2 * 4 ^ (e + 1)) e 4 ↔
      (X * traceSumPoly L 4 3 +
        traceSumPoly L 4 2 ^ 4 * traceSumPoly L 4 3 +
        traceSumPoly L 4 2 ^ 5 +
        traceSumPoly L 4 2 * traceSumPoly L 4 3 +
        traceSumPoly L 4 e ^ 2 +
        X ^ 4 * traceSumPoly L 4 2 +
        X ^ 2 * traceSumPoly L 4 2 * traceSumPoly L 4 e ^ 2 +
        traceSumPoly L 4 2 * traceSumPoly L 4 3 ^ 2 *
          traceSumPoly L 4 e ^ 2).IsPermutation := by
  refine isDesirable_iff_isPermutation_of_eval_eq hcard fun x ↦ ?_
  rw [eval_houPoly_question_eight hcard x]
  simp

end BaseFourQuestions

/-! ### 5. Concrete Desirable Triples and Base-$4$ Specializations -/

section DesirableWitnesses

/-- Over $\mathbb{F}_{4^3} = \mathrm{GF}(2^6)$, $g_{29, 4}$ is a permutation polynomial. -/
theorem isPermutation_houPoly_galoisField_six_29 :
    (houPoly (GaloisField 2 6) 4 29).IsPermutation := by
  rw [houPoly_four_twenty_nine, FiniteField.isPermutation_X_pow_iff (by omega),
    GaloisField.card 2 6 (by omega)]
  decide

/-- Over $\mathbb{F}_{4^5} = \mathrm{GF}(2^{10})$, $g_{29, 4}$ is a permutation polynomial. -/
theorem isPermutation_houPoly_galoisField_ten_29 :
    (houPoly (GaloisField 2 10) 4 29).IsPermutation := by
  rw [houPoly_four_twenty_nine, FiniteField.isPermutation_X_pow_iff (by omega),
    GaloisField.card 2 10 (by omega)]
  decide

/-- Over any finite field $L$ of characteristic $2$ and cardinality $4^3 = 64$, the triple
$(29, 3; 4)$ is desirable. -/
theorem isDesirable_29_three_four {L : Type*} [Field L] [Fintype L] [CharP L 2]
    (hcard : Fintype.card L = 4 ^ 3) :
    IsDesirable L 29 3 4 := by
  rw [isDesirable_iff, and_iff_right hcard, houPoly_four_twenty_nine,
    FiniteField.isPermutation_X_pow_iff (by omega), Nat.card_eq_fintype_card, hcard]
  decide

/-- Over any finite field $L$ of characteristic $2$ and cardinality $4^5 = 1024$, the triple
$(29, 5; 4)$ is desirable. -/
theorem isDesirable_29_five_four {L : Type*} [Field L] [Fintype L] [CharP L 2]
    (hcard : Fintype.card L = 4 ^ 5) :
    IsDesirable L 29 5 4 := by
  rw [isDesirable_iff, and_iff_right hcard, houPoly_four_twenty_nine,
    FiniteField.isPermutation_X_pow_iff (by omega), Nat.card_eq_fintype_card, hcard]
  decide

/-- Concrete inhabited witness for the desirable triple $(29, 3; 4)$ in characteristic $2$,
realized by $\mathrm{GF}(2^6) = \mathbb{F}_{4^3}$. -/
theorem exists_field_isDesirable_29_three_four :
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : CharP L 2), IsDesirable L 29 3 4 := by
  let : Fintype (GaloisField 2 6) := Fintype.ofFinite (GaloisField 2 6)
  refine ⟨GaloisField 2 6, inferInstance, inferInstance, inferInstance,
    isDesirable_29_three_four ?_⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by omega)]
  decide

/-- Concrete inhabited witness for the desirable triple $(29, 5; 4)$ in characteristic $2$,
realized by $\mathrm{GF}(2^{10}) = \mathbb{F}_{4^5}$. -/
theorem exists_field_isDesirable_29_five_four :
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : CharP L 2), IsDesirable L 29 5 4 := by
  let : Fintype (GaloisField 2 10) := Fintype.ofFinite (GaloisField 2 10)
  refine ⟨GaloisField 2 10, inferInstance, inferInstance, inferInstance,
    isDesirable_29_five_four ?_⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 10 (by omega)]
  decide

/-- Desirable-triple characterization for $(307, 4; 4)$ over any finite field $L$ of
characteristic $2$ with $|L| = 4^4$. -/
theorem isDesirable_307_four_four_iff {L : Type*} [Field L] [Fintype L] [CharP L 2]
    (hcard : Fintype.card L = 4 ^ 4) :
    IsDesirable L 307 4 4 ↔
      (traceSumPoly L 4 1 + traceSumPoly L 4 2 ^ 16 +
        traceSumPoly L 4 4 * traceSumPoly L 4 2 ^ 3).IsPermutation := by
  have h := isDesirable_question_one_iff (L := L) (m := 2) (q := 4) (e := 4)
    (by norm_num) le_rfl (by decide) hcard
  rw [show (4 - 1) + (4 - 1) * 4 ^ (4 / 2) + 4 ^ 4 = 307 by decide,
    show (4 / 2 : ℕ) = 2 by decide, show (4 ^ 2 : ℕ) = 16 by decide,
    show (4 - 1 : ℕ) = 3 by decide] at h
  exact h

/-- Desirable-triple characterization for $(149, 3; 4)$ over any finite field $L$ of
characteristic $2$ with $|L| = 4^3$. -/
theorem isDesirable_149_three_four_iff {L : Type*} [Field L] [Fintype L] [CharP L 2]
    (hcard : Fintype.card L = 4 ^ 3) :
    IsDesirable L 149 3 4 ↔
      (traceSumPoly L 4 2 * traceSumPoly L 4 3 +
        traceSumPoly L 4 2 ^ 4 * traceSumPoly L 4 2 +
        traceSumPoly L 4 3 ^ 2).IsPermutation := by
  have h := isDesirable_question_two_iff (L := L) (e := 3) (by omega) hcard
  rw [show 1 + 4 ^ (3 - 2) + 4 ^ (3 - 1) + 2 * 4 ^ 3 = 149 by decide,
    show (3 - 1 : ℕ) = 2 by decide, show (4 ^ (3 - 2) : ℕ) = 4 by decide] at h
  exact h

/-- Desirable-triple characterization for $(817, 4; 4)$ over any finite field $L$ of
characteristic $2$ with $|L| = 4^4$. -/
theorem isDesirable_817_four_four_iff {L : Type*} [Field L] [Fintype L] [CharP L 2]
    (hcard : Fintype.card L = 4 ^ 4) :
    IsDesirable L 817 4 4 ↔
      (traceSumPoly L 4 3 ^ 16 + traceSumPoly L 4 4 +
        traceSumPoly L 4 4 * (traceSumPoly L 4 2 ^ 16) ^ 3).IsPermutation := by
  have h := isDesirable_question_three_iff (L := L) (m := 2) (q := 4) (e := 4)
    (by norm_num) le_rfl (by decide) hcard
  rw [show 1 + (4 - 1) * 4 ^ (4 / 2) + (4 - 1) * 4 ^ 4 = 817 by decide,
    show (4 / 2 + 1 : ℕ) = 3 by decide, show (4 / 2 : ℕ) = 2 by decide,
    show (4 ^ 2 : ℕ) = 16 by decide, show (4 - 1 : ℕ) = 3 by decide] at h
  exact h

/-- Desirable-triple characterization for $(4387, 4; 4)$ over any finite field $L$ of
characteristic $2$ with $|L| = 4^4$. -/
theorem isDesirable_4387_four_four_iff {L : Type*} [Field L] [Fintype L] [CharP L 2]
    (hcard : Fintype.card L = 4 ^ 4) :
    IsDesirable L 4387 4 4 ↔
      (X ^ 4 + traceSumPoly L 4 4 ^ 2 * traceSumPoly L 4 2 ^ 2 +
        traceSumPoly L 4 4 * traceSumPoly L 4 2 ^ 3).IsPermutation := by
  have h := isDesirable_question_four_iff (L := L) (m := 2) (q := 4) (e := 4)
    (by norm_num) le_rfl hcard
  rw [show (4 - 1) + (4 - 2) * 4 ^ 2 + 4 ^ 4 + 4 ^ (4 + 2) = 4387 by decide,
    show (4 - 2 : ℕ) = 2 by decide, show (4 - 1 : ℕ) = 3 by decide] at h
  exact h

/-- Desirable-triple characterization for $(4387, 5; 4)$ over any finite field $L$ of
characteristic $2$ with $|L| = 4^5$. -/
theorem isDesirable_4387_five_four_iff {L : Type*} [Field L] [Fintype L] [CharP L 2]
    (hcard : Fintype.card L = 4 ^ 5) :
    IsDesirable L 4387 5 4 ↔
      (X ^ 256 +
        X * traceSumPoly L 4 2 ^ 2 * traceSumPoly L 4 4 +
        traceSumPoly L 4 2 ^ 2 * traceSumPoly L 4 4 * traceSumPoly L 4 5).IsPermutation := by
  have h := isDesirable_question_five_iff (L := L) (m := 2) (q := 4) (e := 5)
    (by norm_num) le_rfl (by omega) hcard
  rw [show (4 - 1) + (4 - 2) * 4 ^ 2 + 4 ^ (5 - 1) + 4 ^ (5 + 1) = 4387 by decide,
    show (4 ^ (5 - 1) : ℕ) = 256 by decide, show (4 - 2 : ℕ) = 2 by decide,
    show (5 - 1 : ℕ) = 4 by decide] at h
  exact h

/-- Desirable-triple characterization for $(2441, 4; 4)$ over any finite field $L$ of
characteristic $2$ with $|L| = 4^4$. -/
theorem isDesirable_2441_four_four_iff {L : Type*} [Field L] [Fintype L] [CharP L 2]
    (hcard : Fintype.card L = 4 ^ 4) :
    IsDesirable L 2441 4 4 ↔
      (traceSumPoly L 4 1 ^ 2 +
        traceSumPoly L 4 2 ^ 128 +
        traceSumPoly L 4 4 * traceSumPoly L 4 5 +
        X * traceSumPoly L 4 4 +
        traceSumPoly L 4 4 * traceSumPoly L 4 3 ^ 2 * traceSumPoly L 4 1 ^ 2 +
        traceSumPoly L 4 4 * traceSumPoly L 4 5 +
        traceSumPoly L 4 4 * traceSumPoly L 4 5 ^ 2 *
          (traceSumPoly L 4 1 ^ 2 + traceSumPoly L 4 3 ^ 2)).IsPermutation := by
  have h := isDesirable_question_six_iff (L := L) (e := 4) (by omega) (by decide) hcard
  rw [show 1 + 2 * 4 ^ (4 / 2 - 1) + 2 * 4 ^ (4 - 1) + 4 ^ 4 +
      2 * 4 ^ ((3 * 4 - 2) / 2) = 2441 by decide,
    show (4 / 2 - 1 : ℕ) = 1 by decide, show (4 / 2 : ℕ) = 2 by decide,
    show (2 * 4 ^ (4 - 1) : ℕ) = 128 by decide, show (3 * 4 / 2 - 1 : ℕ) = 5 by decide,
    show (4 - 1 : ℕ) = 3 by decide] at h
  exact h

/-- Desirable-triple characterization for $(1469, 4; 4)$ over any finite field $L$ of
characteristic $2$ with $|L| = 4^4$. -/
theorem isDesirable_1469_four_four_iff {L : Type*} [Field L] [Fintype L] [CharP L 2]
    (hcard : Fintype.card L = 4 ^ 4) :
    IsDesirable L 1469 4 4 ↔
      ((traceSumPoly L 4 2 ^ 4 * traceSumPoly L 4 3 +
          X * traceSumPoly L 4 3 +
          traceSumPoly L 4 4 * traceSumPoly L 4 5) *
        (1 + (1 + X ^ 3) * traceSumPoly L 4 2 ^ 3) +
      X * traceSumPoly L 4 3 ^ 2 *
        ((1 + X ^ 3) * traceSumPoly L 4 2 ^ 2 +
          X ^ 2 * traceSumPoly L 4 2 ^ 3) +
      traceSumPoly L 4 3 ^ 2 * traceSumPoly L 4 4 * traceSumPoly L 4 5 *
        ((1 + X ^ 3) * traceSumPoly L 4 2 +
          X ^ 5 * traceSumPoly L 4 2 ^ 2)).IsPermutation := by
  have h := isDesirable_question_seven_iff (L := L) (e := 4) hcard
  rw [show 1 + 3 * 4 + 3 * 4 ^ 2 + 2 * 4 ^ 3 + 4 ^ 4 + 4 ^ (4 + 1) = 1469 by decide,
    show (4 + 1 : ℕ) = 5 by decide, show (4 - 1 : ℕ) = 3 by decide] at h
  exact h

/-- Desirable-triple characterization for $(2201, 4; 4)$ over any finite field $L$ of
characteristic $2$ with $|L| = 4^4$. -/
theorem isDesirable_2201_four_four_iff {L : Type*} [Field L] [Fintype L] [CharP L 2]
    (hcard : Fintype.card L = 4 ^ 4) :
    IsDesirable L 2201 4 4 ↔
      (X * traceSumPoly L 4 3 +
        traceSumPoly L 4 2 ^ 4 * traceSumPoly L 4 3 +
        traceSumPoly L 4 2 ^ 5 +
        traceSumPoly L 4 2 * traceSumPoly L 4 3 +
        traceSumPoly L 4 4 ^ 2 +
        X ^ 4 * traceSumPoly L 4 2 +
        X ^ 2 * traceSumPoly L 4 2 * traceSumPoly L 4 4 ^ 2 +
        traceSumPoly L 4 2 * traceSumPoly L 4 3 ^ 2 *
          traceSumPoly L 4 4 ^ 2).IsPermutation := by
  have h := isDesirable_question_eight_iff (L := L) (e := 4) hcard
  rw [show 1 + 2 * 4 + 4 ^ 2 + 2 * 4 ^ 3 + 2 * 4 ^ (4 + 1) = 2201 by decide] at h
  exact h

end DesirableWitnesses

end Papers.arxiv_2606_01037
