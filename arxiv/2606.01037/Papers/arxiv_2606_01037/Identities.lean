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

public import Papers.arxiv_2606_01037.Defs

import Mathlib.Algebra.CharP.Lemmas
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Algebraic Identities for $g_{n,q}$ in Terms of Partial Trace Sums $S_k$

This module formalizes all univariate identities from Section 2 (lines 127–286) of Neranga
Fernando and Bhitali Kousik, *A further study of polynomial $g_{n,q}$ over finite fields*
(`arXiv:2606.01037v1`), proved under standard Lean axioms over arbitrary commutative rings of
prime characteristic $p$ with $q = p^m$ ($m \ge 1$):

1. **Base-$q$ low-weight and weight-$q$ identities (`houPoly_list_pow_of_length_lt`,
   `houPoly_list_pow_of_length_eq_pred`, `houPoly_list_pow_of_length_eq_self`)**: closed forms
   for sums of fewer than $q - 1$, $q - 1$, or $q$ powers of $q$.
2. **Even-characteristic weight-$(q + 1)$ quadratic identity
   (`houPoly_one_add_sum_pow_add_pow`)**: evaluates
   $g_{1 + \sum_{i=1}^{q/2} (q^{a_i} + q^{b_i}), q}$ via the second elementary symmetric
   polynomial of $(S_{a_i}, S_{b_i})$.
3. **Two-power-of-$q$ difference identities (`houPoly_pred_mul_pow_add_pred_mul_pow`,
   `houPoly_one_add_pred_mul_pow_add_pred_mul_pow`, `houPoly_sub_mul_pow_add_sub_mul_pow`)**:
   proves the general binomial formula
   $g_{(q-r)q^a + (q-s)q^b, q} = (-1)^r \binom{r+s-2}{r-1} (S_b - S_a)^{q+1-r-s}$ by domain
   cancellation in $\mathbb{F}_p[X]$ and ring-homomorphism transfer, specializing to all eight
   two-term identities in Section 2 together with a concrete disproof of the duplicated index in
   item (6) of `\label{lem 3.3}`.
4. **Three-digit base-$q$ identities**:
   evaluates $g_{(q-3) + (q-3)q + r q^2, q}$ for $r \in \{1, 2, 3, 4\}$ together with all
   intermediate shifts from the proofs, the expanded monomial form at $r = 4$, and a concrete
   disproof over $\mathbb{F}_5$ for the sign typo in the parenthesized factor at $r = 4$.

## Main declarations

- `Papers.arxiv_2606_01037.houPoly_list_pow_of_length_lt`,
  `Papers.arxiv_2606_01037.houPoly_list_pow_of_length_eq_pred`,
  `Papers.arxiv_2606_01037.houPoly_list_pow_of_length_eq_self`
- `Papers.arxiv_2606_01037.houPoly_one_add_sum_pow_add_pow`
- `Papers.arxiv_2606_01037.houPoly_pred_mul_pow_add_pred_mul_pow`
- `Papers.arxiv_2606_01037.houPoly_one_add_pred_mul_pow_add_pred_mul_pow`,
  `Papers.arxiv_2606_01037.houPoly_one_add_pred_mul_pow_add_pred_mul_pow_eq`
- `Papers.arxiv_2606_01037.houPoly_sub_mul_pow_add_sub_mul_pow`
- `Papers.arxiv_2606_01037.houPoly_sub_one_mul_pow_add_sub_two_mul_pow`,
  `Papers.arxiv_2606_01037.houPoly_sub_two_mul_pow_add_sub_one_mul_pow`,
  `Papers.arxiv_2606_01037.houPoly_sub_two_mul_pow_add_sub_two_mul_pow`,
  `Papers.arxiv_2606_01037.houPoly_sub_one_mul_pow_add_sub_three_mul_pow`,
  `Papers.arxiv_2606_01037.houPoly_sub_three_mul_pow_add_sub_one_mul_pow`,
  `Papers.arxiv_2606_01037.houPoly_sub_three_mul_pow_add_sub_two_mul_pow`,
  `Papers.arxiv_2606_01037.houPoly_sub_two_mul_pow_add_sub_three_mul_pow`,
  `Papers.arxiv_2606_01037.houPoly_sub_three_mul_pow_add_sub_three_mul_pow`
- `Papers.arxiv_2606_01037.houPoly_sub_three_add_sub_three_mul_add_sq`,
  `Papers.arxiv_2606_01037.houPoly_sub_three_add_sub_three_mul_add_two_mul_sq`,
  `Papers.arxiv_2606_01037.houPoly_sub_three_add_sub_three_mul_add_three_mul_sq`,
  `Papers.arxiv_2606_01037.houPoly_sub_three_add_sub_three_mul_add_four_mul_sq`,
  `Papers.arxiv_2606_01037.houPoly_sub_three_add_sub_three_mul_add_four_mul_sq_expanded`
- `Papers.arxiv_2606_01037.houPoly_lem_2_6_item_6_counterexample_zmod_five`,
  `Papers.arxiv_2606_01037.houPoly_lem_2_9_counterexample_zmod_five`

## Source correspondence

- `draftMay31.tex` (`arXiv:2606.01037v1`):
  - Section 2, `\label{T6.1a}` (lines 127–137): `houPoly_one_add_sum_pow_add_pow`.
  - Section 2, unlabelled lemma citing Fernando–Hou–Lappano Lemma 6.5 (lines 139–144):
    `houPoly_pred_mul_pow_add_pred_mul_pow`.
  - Section 2, `\label{L310}` (lines 148–171):
    `houPoly_one_add_pred_mul_pow_add_pred_mul_pow`,
    `houPoly_one_add_pred_mul_pow_add_pred_mul_pow_eq`.
  - Section 2, `\label{lem 3.2}` (lines 173–189):
    `houPoly_sub_one_mul_pow_add_sub_two_mul_pow`.
  - Section 2, `\label{lem 3.3}` items (1)–(7) (lines 193–211):
    `houPoly_sub_mul_pow_add_sub_mul_pow`,
    `houPoly_sub_two_mul_pow_add_sub_one_mul_pow`,
    `houPoly_sub_two_mul_pow_add_sub_two_mul_pow`,
    `houPoly_sub_one_mul_pow_add_sub_three_mul_pow`,
    `houPoly_sub_three_mul_pow_add_sub_one_mul_pow`,
    `houPoly_sub_three_mul_pow_add_sub_two_mul_pow`,
    `houPoly_sub_two_mul_pow_add_sub_three_mul_pow`,
    `houPoly_lem_2_6_item_6_counterexample_zmod_five`,
    `houPoly_sub_three_mul_pow_add_sub_three_mul_pow`.
  - Section 2, `\label{lem 3.4}` (lines 217–221):
    `houPoly_sub_three_add_sub_three_mul_add_sq`,
    `houPoly_sub_three_add_sub_three_mul_add_two_mul_sq`.
  - Section 2, `\label{lem 3.5}` (lines 222–250):
    `houPoly_sub_three_add_sub_two_mul_add_sq`,
    `houPoly_sub_three_add_sub_two_mul_add_two_mul_sq`,
    `houPoly_sub_three_add_sub_three_mul_add_three_mul_sq`.
  - Section 2, `\label{lem 3.6}` (lines 252–285):
    `houPoly_sub_three_add_sub_one_mul_add_sq`,
    `houPoly_sub_three_add_sub_one_mul_add_two_mul_sq`,
    `houPoly_sub_three_add_sub_three_mul_add_four_mul_sq`,
    `houPoly_sub_three_add_sub_three_mul_add_four_mul_sq_expanded`,
    `houPoly_lem_2_9_counterexample_zmod_five`.

## Formalization notes

1. In `\label{lem 3.3}` item (6) (`draftMay31.tex:207`), the subscript repeats
   $(q - 3) q^a + (q - 2) q^b$ from item (5) instead of $(q - 2) q^a + (q - 3) q^b$ (which is
   used immediately in `\label{lem 3.4}` at $a = 0, b = 1$). Refuted for the literal index over
   $\mathbb{F}_5$ ($q = 5, a = 0, b = 1$) in `houPoly_lem_2_6_item_6_counterexample_zmod_five`
   and proved for $(q - 2) q^a + (q - 3) q^b$ in `houPoly_sub_two_mul_pow_add_sub_three_mul_pow`.
2. In `\label{lem 3.6}` (`draftMay31.tex:253, 279`), the parenthesized factor is printed as
   $S_2^2 + 2 S_2 S_1 - S_1^2$ instead of $-S_2^2 + 2 S_2 S_1 - S_1^2 = -(S_2 - S_1)^2$, whereas
   line 284 of its own proof expands with $-S_2^2 + 2 S_2 S_1 - S_1^2$ to obtain the correct
   monomial formula $-1 - 6 X^{5q-5} - 12 X^{4q-4} - 6 X^{3q-3}$. Refuted for the printed sign
   over $\mathbb{F}_5$ ($q = 5, n = 112$) in `houPoly_lem_2_9_counterexample_zmod_five`, with
   both repaired forms proved in `houPoly_sub_three_add_sub_three_mul_add_four_mul_sq` and
   `houPoly_sub_three_add_sub_three_mul_add_four_mul_sq_expanded`.
-/

public section

namespace Papers.arxiv_2606_01037

open Finset Polynomial

/-! ### 1. Base-$q$ Weight Identities from Shift Expansions -/

section BaseQWeight

private lemma poly_two_eq_zero {R : Type*} [CommRing R] [CharP R 2] : (2 : R[X]) = 0 := by
  rw [← Nat.cast_ofNat, ← C_eq_natCast, (CharP.cast_eq_zero_iff R 2 2).mpr dvd_rfl, map_zero]

private lemma poly_prime_pow_eq_zero {R : Type*} [CommRing R] {p m q : ℕ} [CharP R p]
    (hq : q = p ^ m) (hm : 1 ≤ m) : (q : R[X]) = 0 := by
  have hdvd : p ∣ q := hq ▸ dvd_pow_self p (by omega)
  rw [← C_eq_natCast, (CharP.cast_eq_zero_iff R p q).mpr hdvd, map_zero]

/-- If `n` is the sum of fewer than `q - 1` powers of `q = p^m`, then `houPoly R q n = 0`. -/
theorem houPoly_list_pow_of_length_lt {R : Type*} [CommRing R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) {cs : List ℕ} (hlen : cs.length + 1 < q) :
    houPoly R q (cs.map (q ^ ·)).sum = 0 := by
  have h := houPoly_add_list_pow (R := R) hp hq hm 0 cs
  rw [zero_add] at h
  rw [h]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [zero_add, houPoly_of_lt (by omega), mul_zero]

/-- If `n` is the sum of exactly `q - 1` powers of `q = p^m` (`m ≥ 1`), then
`houPoly R q n = -1`. -/
theorem houPoly_list_pow_of_length_eq_pred {R : Type*} [CommRing R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) {cs : List ℕ} (hlen : cs.length = q - 1) :
    houPoly R q (cs.map (q ^ ·)).sum = -1 := by
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have h := houPoly_add_list_pow (R := R) hp hq hm 0 cs
  rw [zero_add] at h
  rw [h, Finset.sum_eq_single 0]
  · rw [Multiset.esymm_zero, one_mul, zero_add, Nat.sub_zero, hlen, houPoly_pred (by omega)]
  · intro j hj hj0
    rw [zero_add, houPoly_of_lt (by omega), mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr (by omega))

private lemma houPoly_list_pow_of_length_eq_self_aux {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) {cs : List ℕ}
    (hlen : cs.length = q) :
    houPoly R q (cs.map (q ^ ·)).sum =
      houPoly R q 1 - (cs.map (traceSumPoly R q ·)).sum := by
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have h := houPoly_add_list_pow (R := R) hp hq hm 0 cs
  rw [zero_add] at h
  rw [h, hlen, show q + 1 = (q - 1) + 1 + 1 by omega, Finset.sum_range_succ',
    Finset.sum_range_succ']
  have htail :
      ∑ k ∈ Finset.range (q - 1),
        ((cs.map (traceSumPoly R q ·) : Multiset R[X]).esymm (k + 1 + 1)) *
          houPoly R q (0 + (q - (k + 1 + 1))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [zero_add, houPoly_of_lt (by omega), mul_zero]
  have hgq : houPoly R q q = houPoly R q 1 := by
    simpa [houPoly_zero R hq2] using houPoly_add_self R hq2 0
  rw [htail, zero_add, zero_add, zero_add, zero_add, Nat.sub_zero, Multiset.esymm_zero, one_mul,
    hgq, Multiset.esymm_one, Multiset.sum_coe, houPoly_pred (by omega)]
  ring

/-- If `n` is the sum of `q` powers of `q = p^m` with `q ≥ 3`, then
`houPoly R q n = -∑_{c ∈ cs} S_c`. -/
theorem houPoly_list_pow_of_length_eq_self {R : Type*} [CommRing R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq3 : 3 ≤ q) {cs : List ℕ}
    (hlen : cs.length = q) :
    houPoly R q (cs.map (q ^ ·)).sum = -(cs.map (traceSumPoly R q ·)).sum := by
  rw [houPoly_list_pow_of_length_eq_self_aux hp hq hm hlen, houPoly_of_lt (by omega), zero_sub]

/-- Two-term specialization of `houPoly_list_pow_of_length_lt`: if `u + v < q - 1`, then
`houPoly R q (u * q ^ a + v * q ^ b) = 0`. -/
theorem houPoly_mul_pow_add_mul_pow_of_lt {R : Type*} [CommRing R] {p m q u v : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (huv : u + v + 1 < q) (a b : ℕ) :
    houPoly R q (u * q ^ a + v * q ^ b) = 0 := by
  set cs : List ℕ := List.replicate u a ++ List.replicate v b
  have hsum : (cs.map (q ^ ·)).sum = u * q ^ a + v * q ^ b := by
    simp [cs]
  rw [← hsum]
  exact houPoly_list_pow_of_length_lt hp hq hm (by simp [cs]; omega)

/-- Two-term specialization of `houPoly_list_pow_of_length_eq_pred`: if `u + v = q - 1`, then
`houPoly R q (u * q ^ a + v * q ^ b) = -1`. -/
theorem houPoly_mul_pow_add_mul_pow_of_eq_pred {R : Type*} [CommRing R] {p m q u v : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (huv : u + v = q - 1) (a b : ℕ) :
    houPoly R q (u * q ^ a + v * q ^ b) = -1 := by
  set cs : List ℕ := List.replicate u a ++ List.replicate v b
  have hsum : (cs.map (q ^ ·)).sum = u * q ^ a + v * q ^ b := by
    simp [cs]
  rw [← hsum]
  exact houPoly_list_pow_of_length_eq_pred hp hq hm (by simp [cs, huv])

end BaseQWeight

/-! ### 2. Even-Characteristic Weight-$(q + 1)$ Quadratic Identity -/

section EvenWeightQPlusOne

private def pairList {α : Type*} : ∀ {k : ℕ}, (Fin k → α) → (Fin k → α) → List α
  | 0, _, _ => []
  | _ + 1, u, v => u 0 :: v 0 :: pairList (fun i ↦ u i.succ) (fun i ↦ v i.succ)

private lemma pairList_length {α : Type*} {k : ℕ} (u v : Fin k → α) :
    (pairList u v).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pairList, List.length_cons, ih]
    omega

private lemma pairList_map {α β : Type*} (f : α → β) {k : ℕ} (u v : Fin k → α) :
    (pairList u v).map f = pairList (fun i ↦ f (u i)) (fun i ↦ f (v i)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pairList, ih]

private lemma pairList_sum {M : Type*} [AddCommMonoid M] {k : ℕ} (u v : Fin k → M) :
    (pairList u v).sum = ∑ i : Fin k, (u i + v i) := by
  induction k with
  | zero => simp [pairList]
  | succ k ih =>
    rw [pairList, List.sum_cons, List.sum_cons, ih, Fin.sum_univ_succ, add_assoc]

private lemma sum_Ioi_zero_fin {M : Type*} [AddCommMonoid M] {k : ℕ}
    (f : Fin (k + 1) → M) :
    ∑ j ∈ Finset.Ioi (0 : Fin (k + 1)), f j = ∑ j : Fin k, f j.succ := by
  refine (Finset.sum_bij (fun (j : Fin k) _ ↦ j.succ)
    (fun j _ ↦ Finset.mem_Ioi.mpr (Fin.succ_pos j))
    (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)
    (fun j hj ↦ ?_)
    (fun _ _ ↦ rfl)).symm
  have hj0 : j ≠ 0 := Fin.pos_iff_ne_zero.mp (Finset.mem_Ioi.mp hj)
  exact ⟨j.pred hj0, Finset.mem_univ _, Fin.succ_pred j hj0⟩

private lemma sum_Ioi_succ_fin {M : Type*} [AddCommMonoid M] {k : ℕ} (i : Fin k)
    (f : Fin (k + 1) → M) :
    ∑ j ∈ Finset.Ioi i.succ, f j = ∑ j ∈ Finset.Ioi i, f j.succ := by
  refine (Finset.sum_bij (fun (j : Fin k) _ ↦ j.succ)
    (fun j hj ↦ Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hj)))
    (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)
    (fun j hj ↦ ?_)
    (fun _ _ ↦ rfl)).symm
  have hj_lt : i.succ < j := Finset.mem_Ioi.mp hj
  have hj0 : j ≠ 0 := Fin.pos_iff_ne_zero.mp (lt_trans (Fin.succ_pos i) hj_lt)
  refine ⟨j.pred hj0, Finset.mem_Ioi.mpr ?_, Fin.succ_pred j hj0⟩
  exact Fin.succ_lt_succ_iff.mp (by simpa [Fin.succ_pred j hj0] using hj_lt)

private lemma pairList_esymm_two {A : Type*} [CommSemiring A] {k : ℕ} (u v : Fin k → A) :
    ((pairList u v : Multiset A).esymm 2) =
      (∑ i : Fin k, u i * v i) +
        ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (u i + v i) * (u j + v j) := by
  induction k with
  | zero =>
    have h0 : ((pairList u v : Multiset A)).esymm 2 = 0 :=
      Multiset.esymm_of_card_lt (by simp [pairList])
    simp [h0]
  | succ k ih =>
    set u' : Fin k → A := fun i ↦ u i.succ
    set v' : Fin k → A := fun i ↦ v i.succ
    have hcons :
        ((pairList u v : Multiset A).esymm 2) =
          ((pairList u' v' : Multiset A).esymm 2) + u 0 * v 0 +
            (u 0 + v 0) * ∑ j : Fin k, (u' j + v' j) := by
      rw [pairList, ← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.esymm_cons,
        Multiset.esymm_cons, Multiset.esymm_cons, Multiset.esymm_zero, Multiset.esymm_one,
        Multiset.sum_coe, pairList_sum]
      ring
    rw [hcons, ih u' v', Fin.sum_univ_succ, Fin.sum_univ_succ, sum_Ioi_zero_fin]
    have htail :
        (∑ i : Fin k, ∑ j ∈ Finset.Ioi i.succ, (u i.succ + v i.succ) * (u j + v j)) =
          ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (u' i + v' i) * (u' j + v' j) :=
      Finset.sum_congr rfl fun i _ ↦ sum_Ioi_succ_fin i _
    rw [htail, Finset.mul_sum]
    ring

/-- **Fernando–Hou–Lappano quadratic identity for weight $q + 1$ in characteristic $2$**: for
$q = 2^m$ with $m \ge 2$ ($q \ge 4$) and exponents $a, b : \mathrm{Fin}(q/2) \to \mathbb{N}$,
$$g_{1 + \sum_i (q^{a_i} + q^{b_i}), q} =
  \sum_i S_{a_i} S_{b_i} + \sum_{i < j} (S_{a_i} + S_{b_i})(S_{a_j} + S_{b_j}).$$ -/
theorem houPoly_one_add_sum_pow_add_pow {R : Type*} [CommRing R] [CharP R 2] {m q : ℕ}
    (hq : q = 2 ^ m) (hm : 2 ≤ m) (a b : Fin (q / 2) → ℕ) :
    houPoly R q (1 + ∑ i : Fin (q / 2), (q ^ a i + q ^ b i)) =
      (∑ i : Fin (q / 2), traceSumPoly R q (a i) * traceSumPoly R q (b i)) +
        ∑ i : Fin (q / 2), ∑ j ∈ Finset.Ioi i,
          (traceSumPoly R q (a i) + traceSumPoly R q (b i)) *
            (traceSumPoly R q (a j) + traceSumPoly R q (b j)) := by
  have hq4 : 4 ≤ q := by
    rw [hq]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hq_even : 2 * (q / 2) = q := by
    have hdvd : 2 ∣ q := by
      rw [hq]
      exact dvd_pow_self 2 (by omega)
    exact Nat.mul_div_cancel' hdvd
  set cs := pairList a b
  have hlen : cs.length = q := by rw [pairList_length, hq_even]
  have hsum : (cs.map (q ^ ·)).sum = ∑ i : Fin (q / 2), (q ^ a i + q ^ b i) := by
    rw [pairList_map, pairList_sum]
  rw [← hsum, houPoly_add_list_pow (R := R) Nat.prime_two hq (by omega) 1 cs, hlen,
    Finset.sum_eq_single 2]
  · rw [show 1 + (q - 2) = q - 1 by omega, houPoly_pred_of_charTwo R (by omega), mul_one,
      pairList_map, pairList_esymm_two]
  · intro j hj hj2
    rw [Finset.mem_range] at hj
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.sub_zero, add_comm 1 q, houPoly_add_of_lt R (by omega), mul_zero]
    · by_cases hj1 : j = 1
      · subst hj1
        rw [show 1 + (q - 1) = q by omega, houPoly_self_of_three_le R (by omega), mul_zero]
      · rw [houPoly_of_lt (by omega), mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr (by omega))

end EvenWeightQPlusOne

/-! ### 3. Two-Term Base-$q$ Difference Identities -/

section TwoTermIdentities

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot _ => simp [Finset.sum_insert hnot]

private lemma traceSumPoly_ne_zero_zmod {p q d : ℕ} (hp : p.Prime) (hq2 : 2 ≤ q) (hd : 1 ≤ d) :
    traceSumPoly (ZMod p) q d ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h0
  have hc : (traceSumPoly (ZMod p) q d).coeff 1 = 1 := by
    rw [traceSumPoly_def, coeff_finset_sum, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      have hqj : 2 ≤ q ^ j := le_trans hq2 (Nat.le_self_pow hj0 q)
      rw [coeff_X_pow, ite_eq_right (by omega)]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  rw [h0, coeff_zero] at hc
  exact one_ne_zero hc.symm

private lemma traceSumPoly_sub_ne_zero_zmod {p m q a b : ℕ} (hp : p.Prime) (hq : q = p ^ m)
    (hm : 1 ≤ m) (hab : a ≠ b) :
    traceSumPoly (ZMod p) q b - traceSumPoly (ZMod p) q a ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [traceSumPoly_sub_eq_pow hp hq (le_of_lt hlt)]
    exact pow_ne_zero _ (traceSumPoly_ne_zero_zmod hp hq2 (by omega))
  · have hswap : traceSumPoly (ZMod p) q b - traceSumPoly (ZMod p) q a =
        -(traceSumPoly (ZMod p) q a - traceSumPoly (ZMod p) q b) := by ring
    rw [hswap, neg_ne_zero, traceSumPoly_sub_eq_pow hp hq (le_of_lt hgt)]
    exact pow_ne_zero _ (traceSumPoly_ne_zero_zmod hp hq2 (by omega))

private lemma houPoly_pred_mul_pow_add_succ_pow_sub_swap {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (a b : ℕ) :
    houPoly R q ((q - 1) * q ^ a + q ^ (b + 1)) -
        houPoly R q (q ^ (a + 1) + (q - 1) * q ^ b) =
      (traceSumPoly R q b - traceSumPoly R q a) *
        (-1 - (traceSumPoly R q b - traceSumPoly R q a) ^ (q - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hq0 : (q : R[X]) = 0 := poly_prime_pow_eq_zero hq hm
  set cs₁ : List ℕ := List.replicate (q - 1) a ++ [b + 1]
  set cs₂ : List ℕ := [a + 1] ++ List.replicate (q - 1) b
  have hsum₁ : (cs₁.map (q ^ ·)).sum = (q - 1) * q ^ a + q ^ (b + 1) := by simp [cs₁]
  have hsum₂ : (cs₂.map (q ^ ·)).sum = q ^ (a + 1) + (q - 1) * q ^ b := by simp [cs₂]
  have h₁ := houPoly_list_pow_of_length_eq_self_aux (R := R) hp hq hm (cs := cs₁)
    (by simp [cs₁]; omega)
  have h₂ := houPoly_list_pow_of_length_eq_self_aux (R := R) hp hq hm (cs := cs₂)
    (by simp [cs₂]; omega)
  rw [hsum₁] at h₁
  rw [hsum₂] at h₂
  have htr₁ : (cs₁.map (traceSumPoly R q ·)).sum =
      ((q - 1 : ℕ) : R[X]) * traceSumPoly R q a + traceSumPoly R q (b + 1) := by
    simp [cs₁, nsmul_eq_mul]
  have htr₂ : (cs₂.map (traceSumPoly R q ·)).sum =
      traceSumPoly R q (a + 1) + ((q - 1 : ℕ) : R[X]) * traceSumPoly R q b := by
    simp [cs₂, nsmul_eq_mul]
  have hpred_cast : ((q - 1 : ℕ) : R[X]) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), hq0, zero_sub, Nat.cast_one]
  have hpow_sub :
      (traceSumPoly R q b - traceSumPoly R q a) ^ q =
        traceSumPoly R q b ^ q - traceSumPoly R q a ^ q := by
    rw [hq, sub_pow_char_pow]
  have hpow_split :
      (traceSumPoly R q b - traceSumPoly R q a) *
          (traceSumPoly R q b - traceSumPoly R q a) ^ (q - 1) =
        (traceSumPoly R q b - traceSumPoly R q a) ^ q := by
    rw [← pow_succ', show q - 1 + 1 = q by omega]
  rw [h₁, h₂, htr₁, htr₂, hpred_cast, traceSumPoly_succ_eq_X_add_pow hp hq a,
    traceSumPoly_succ_eq_X_add_pow hp hq b]
  rw [← hpow_split] at hpow_sub
  linear_combination hpow_sub

private lemma houPoly_pred_mul_pow_add_pred_mul_pow_zmod {p m q : ℕ} (hp : p.Prime)
    (hq : q = p ^ m) (hm : 1 ≤ m) (a b : ℕ) :
    houPoly (ZMod p) q ((q - 1) * q ^ a + (q - 1) * q ^ b) =
      -1 - (traceSumPoly (ZMod p) q b - traceSumPoly (ZMod p) q a) ^ (q - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  by_cases hab : a = b
  · subst hab
    have hidx : (q - 1) * q ^ a + (q - 1) * q ^ a = (q - 2) * q ^ a + 1 * q ^ (a + 1) := by
      rw [pow_succ', one_mul]
      zify [show 1 ≤ q by omega, show 2 ≤ q by omega]
      ring
    rw [hidx, houPoly_mul_pow_add_mul_pow_of_eq_pred hp hq hm (by omega), sub_self,
      zero_pow (by omega), sub_zero]
  · apply mul_left_cancel₀ (traceSumPoly_sub_ne_zero_zmod hp hq hm hab)
    have hstep := sub_traceSumPoly_mul_houPoly (R := ZMod p) hp hq hm
      ((q - 1) * q ^ a + (q - 1) * q ^ b) a b
    have hidx_b : (q - 1) * q ^ a + (q - 1) * q ^ b + q ^ b =
        (q - 1) * q ^ a + q ^ (b + 1) := by
      rw [add_assoc, ← add_one_mul, show q - 1 + 1 = q by omega, pow_succ']
    have hidx_a : (q - 1) * q ^ a + (q - 1) * q ^ b + q ^ a =
        q ^ (a + 1) + (q - 1) * q ^ b := by
      rw [show (q - 1) * q ^ a + (q - 1) * q ^ b + q ^ a =
        ((q - 1) * q ^ a + q ^ a) + (q - 1) * q ^ b by ring,
        ← add_one_mul, show q - 1 + 1 = q by omega, pow_succ']
    rw [hstep, hidx_b, hidx_a, houPoly_pred_mul_pow_add_succ_pow_sub_swap hp hq hm a b]

/-- **Fernando–Hou–Lappano two-term identity**: in characteristic $p$ with $q = p^m$ ($m \ge 1$),
for all $a, b \ge 0$, $g_{(q - 1) q^a + (q - 1) q^b, q} = -1 - (S_b - S_a)^{q - 1}$. -/
theorem houPoly_pred_mul_pow_add_pred_mul_pow {R : Type*} [CommRing R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (a b : ℕ) :
    houPoly R q ((q - 1) * q ^ a + (q - 1) * q ^ b) =
      -1 - (traceSumPoly R q b - traceSumPoly R q a) ^ (q - 1) := by
  let f : ZMod p →+* R := ZMod.castHom dvd_rfl R
  have hz := congrArg (Polynomial.map f)
    (houPoly_pred_mul_pow_add_pred_mul_pow_zmod hp hq hm a b)
  simpa [map_houPoly, map_traceSumPoly] using hz

/-- **Unrestricted even-characteristic weight-$(2q - 1)$ identity**: for $q = 2^m$ ($m \ge 2$)
and all $a, b \ge 0$ in characteristic $2$,
$$g_{1 + (q - 1) q^a + (q - 1) q^b, q} = S_{b + 1} + S_a + S_b + S_b (S_b - S_a)^{q - 1}.$$ -/
theorem houPoly_one_add_pred_mul_pow_add_pred_mul_pow_eq {R : Type*} [CommRing R] [CharP R 2]
    {m q : ℕ} (hq : q = 2 ^ m) (hm : 2 ≤ m) (a b : ℕ) :
    houPoly R q (1 + (q - 1) * q ^ a + (q - 1) * q ^ b) =
      traceSumPoly R q (b + 1) + traceSumPoly R q a + traceSumPoly R q b +
        traceSumPoly R q b * (traceSumPoly R q b - traceSumPoly R q a) ^ (q - 1) := by
  have h2 : (2 : R[X]) = 0 := poly_two_eq_zero
  have hq4 : 4 ≤ q := by
    rw [hq]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hq0 : (q : R[X]) = 0 := poly_prime_pow_eq_zero hq (by omega)
  set l := (q - 1) * q ^ a + (q - 1) * q ^ b
  have hshift := houPoly_add_pow (R := R) Nat.prime_two hq (by omega) l b
  have hl_succ : l + 1 = 1 + (q - 1) * q ^ a + (q - 1) * q ^ b := by omega
  have hl_pow : l + q ^ b = (q - 1) * q ^ a + q ^ (b + 1) := by
    dsimp [l]
    rw [add_assoc, ← add_one_mul, show q - 1 + 1 = q by omega, pow_succ']
  set cs : List ℕ := List.replicate (q - 1) a ++ [b + 1]
  have hcs_sum : (cs.map (q ^ ·)).sum = (q - 1) * q ^ a + q ^ (b + 1) := by simp [cs]
  have htop := houPoly_list_pow_of_length_eq_self (R := R) Nat.prime_two hq (by omega) (by omega)
    (cs := cs) (by simp [cs]; omega)
  rw [hcs_sum] at htop
  have hcs_tr : (cs.map (traceSumPoly R q ·)).sum =
      ((q - 1 : ℕ) : R[X]) * traceSumPoly R q a + traceSumPoly R q (b + 1) := by
    simp [cs, nsmul_eq_mul]
  have hpred_cast : ((q - 1 : ℕ) : R[X]) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), hq0, zero_sub, Nat.cast_one]
  have hbase := houPoly_pred_mul_pow_add_pred_mul_pow (R := R) Nat.prime_two hq (by omega) a b
  rw [hl_succ, hl_pow] at hshift
  rw [htop, hcs_tr, hpred_cast, hbase] at hshift
  rw [eq_sub_of_add_eq hshift.symm]
  linear_combination -traceSumPoly R q (b + 1) * h2

/-- **Even-characteristic weight-$(2q - 1)$ identity**: for $q = 2^m$ ($m \ge 2$) and
$a \le b + 1$ in characteristic $2$,
$$g_{1 + (q - 1) q^a + (q - 1) q^b, q} = S_{b + 1 - a}^{q^a} + S_b + S_b (S_b - S_a)^{q - 1}.$$ -/
theorem houPoly_one_add_pred_mul_pow_add_pred_mul_pow {R : Type*} [CommRing R] [CharP R 2]
    {m q : ℕ} (hq : q = 2 ^ m) (hm : 2 ≤ m) {a b : ℕ} (hab : a ≤ b + 1) :
    houPoly R q (1 + (q - 1) * q ^ a + (q - 1) * q ^ b) =
      traceSumPoly R q (b + 1 - a) ^ (q ^ a) + traceSumPoly R q b +
        traceSumPoly R q b * (traceSumPoly R q b - traceSumPoly R q a) ^ (q - 1) := by
  have h2 : (2 : R[X]) = 0 := poly_two_eq_zero
  rw [houPoly_one_add_pred_mul_pow_add_pred_mul_pow_eq hq hm a b]
  have hsub := traceSumPoly_sub_eq_pow (R := R) Nat.prime_two hq hab
  linear_combination hsub + traceSumPoly R q a * h2

private lemma neg_one_pow_mul_choose_pred_zmod {p m q k : ℕ} (hp : p.Prime) (hq : q = p ^ m)
    (hk : k < q) :
    (-1 : ZMod p) ^ k * ((q - 1).choose k : ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hq1 : 1 ≤ q := hq ▸ Nat.one_le_pow m p hp.pos
  have hpoly : (1 - X : (ZMod p)[X]) ^ (q - 1) = ∑ j ∈ Finset.range q, X ^ j := by
    have hne : (1 - X : (ZMod p)[X]) ≠ 0 := by
      intro h0
      have hc : (1 - X : (ZMod p)[X]).coeff 0 = 1 := by simp
      rw [h0, coeff_zero] at hc
      exact one_ne_zero hc.symm
    apply mul_left_cancel₀ hne
    have hlhs : (1 - X : (ZMod p)[X]) * (1 - X) ^ (q - 1) = 1 - X ^ q := by
      rw [← pow_succ', show q - 1 + 1 = q by omega, hq, sub_pow_char_pow, one_pow]
    have hrhs : (1 - X : (ZMod p)[X]) * (∑ j ∈ Finset.range q, X ^ j) = 1 - X ^ q := by
      have hgeom := geom_sum_mul_neg (X : (ZMod p)[X]) q
      linear_combination hgeom
    exact hlhs.trans hrhs.symm
  have hc := congrArg (fun P : (ZMod p)[X] ↦ P.coeff k) hpoly
  have hrhs_coeff : (∑ j ∈ Finset.range q, (X : (ZMod p)[X]) ^ j).coeff k = 1 := by
    rw [coeff_finset_sum, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [coeff_X_pow, ite_eq_right hjk.symm]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr hk)
  have hlhs_coeff :
      ((1 - X : (ZMod p)[X]) ^ (q - 1)).coeff k =
        (-1 : ZMod p) ^ k * ((q - 1).choose k : ZMod p) := by
    rw [show (1 - X : (ZMod p)[X]) = -X + 1 by ring, add_pow, coeff_finset_sum,
      Finset.sum_eq_single k]
    · rw [one_pow, mul_one, show (-X : (ZMod p)[X]) = C (-1) * X by simp, mul_pow, ← map_pow,
        ← C_eq_natCast, mul_right_comm, ← map_mul, coeff_C_mul, coeff_X_pow, ite_eq_left rfl,
        mul_one, mul_comm]
    · intro j _ hjk
      rw [one_pow, mul_one, show (-X : (ZMod p)[X]) = C (-1) * X by simp, mul_pow, ← map_pow,
        ← C_eq_natCast, mul_right_comm, ← map_mul, coeff_C_mul, coeff_X_pow,
        ite_eq_right hjk.symm, mul_zero]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  exact hlhs_coeff.symm.trans (hc.trans hrhs_coeff)

private lemma houPoly_sub_mul_pow_add_sub_mul_pow_zmod {p m q : ℕ} (hp : p.Prime)
    (hq : q = p ^ m) (hm : 1 ≤ m) :
    ∀ n r s : ℕ, r + s = n → 1 ≤ r → 1 ≤ s → 3 ≤ r + s → r + s - 1 ≤ q → ∀ a b : ℕ,
      houPoly (ZMod p) q ((q - r) * q ^ a + (q - s) * q ^ b) =
        (-1 : (ZMod p)[X]) ^ r * ((r + s - 2).choose (r - 1) : (ZMod p)[X]) *
          (traceSumPoly (ZMod p) q b - traceSumPoly (ZMod p) q a) ^ (q + 1 - r - s) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r s hn hr hs hrs hqrs a b
    by_cases hab : a = b
    · subst hab
      by_cases hboundary : r + s - 1 = q
      · have hidx : (q - r) * q ^ a + (q - s) * q ^ a = (q - 1) * q ^ a + 0 * q ^ a := by
          rw [zero_mul, add_zero, ← add_mul]
          congr 1
          omega
        rw [hidx, houPoly_mul_pow_add_mul_pow_of_eq_pred hp hq hm (by omega),
          show q + 1 - r - s = 0 by omega, pow_zero, mul_one,
          show r + s - 2 = q - 1 by omega]
        have hchoose := neg_one_pow_mul_choose_pred_zmod hp hq (k := r - 1) (by omega)
        have hpow_r : (-1 : ZMod p) ^ r = -((-1 : ZMod p) ^ (r - 1)) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
          ring
        have hconst : (-1 : ZMod p) ^ r * ((q - 1).choose (r - 1) : ZMod p) = -1 := by
          rw [hpow_r, neg_mul, hchoose]
        have hmap := congrArg (C : ZMod p →+* (ZMod p)[X]) hconst
        simpa using hmap.symm
      · have hlt_q : r + s ≤ q := by omega
        have hidx : (q - r) * q ^ a + (q - s) * q ^ a =
            (q - r - s) * q ^ a + 1 * q ^ (a + 1) := by
          rw [pow_succ', one_mul]
          zify [show r ≤ q by omega, show s ≤ q by omega, show s ≤ q - r by omega]
          ring
        rw [hidx, houPoly_mul_pow_add_mul_pow_of_lt hp hq hm (by omega), sub_self,
          zero_pow (by omega), mul_zero]
    · apply mul_left_cancel₀ (traceSumPoly_sub_ne_zero_zmod hp hq hm hab)
      set D := traceSumPoly (ZMod p) q b - traceSumPoly (ZMod p) q a
      have hstep := sub_traceSumPoly_mul_houPoly (R := ZMod p) hp hq hm
        ((q - r) * q ^ a + (q - s) * q ^ b) a b
      have hidx_b : (q - r) * q ^ a + (q - s) * q ^ b + q ^ b =
          (q - r) * q ^ a + (q - (s - 1)) * q ^ b := by
        rw [add_assoc, ← add_one_mul]
        congr 2
        omega
      have hidx_a : (q - r) * q ^ a + (q - s) * q ^ b + q ^ a =
          (q - (r - 1)) * q ^ a + (q - s) * q ^ b := by
        rw [show (q - r) * q ^ a + (q - s) * q ^ b + q ^ a =
          ((q - r) * q ^ a + q ^ a) + (q - s) * q ^ b by ring, ← add_one_mul]
        congr 2
        omega
      rw [hstep, hidx_b, hidx_a]
      by_cases hr1 : r = 1
      · subst hr1
        rw [Nat.sub_self, Nat.sub_zero, pow_one, Nat.choose_zero_right, Nat.cast_one, mul_one,
          show q * q ^ a = 1 * q ^ (a + 1) by rw [pow_succ']; ring]
        by_cases hs2 : s = 2
        · subst hs2
          rw [show 2 - 1 = 1 by omega, houPoly_pred_mul_pow_add_pred_mul_pow_zmod hp hq hm a b,
            houPoly_mul_pow_add_mul_pow_of_eq_pred hp hq hm (by omega),
            show q + 1 - 1 - 2 = q - 2 by omega]
          have hp1 : D * D ^ (q - 2) = D ^ (q - 1) := by
            rw [← pow_succ', show q - 2 + 1 = q - 1 by omega]
          dsimp only [D] at hp1 ⊢
          rw [← hp1]
          ring
        · have hs3 : 3 ≤ s := by omega
          rw [ih (1 + (s - 1)) (by omega) 1 (s - 1) rfl le_rfl (by omega) (by omega)
              (by omega) a b,
            houPoly_mul_pow_add_mul_pow_of_lt hp hq hm (by omega), sub_zero, pow_one,
            Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
            show q + 1 - 1 - (s - 1) = (q + 1 - 1 - s) + 1 by omega, pow_succ']
          dsimp only [D]
          ring
      · by_cases hs1 : s = 1
        · subst hs1
          rw [Nat.sub_self, Nat.sub_zero,
            show q * q ^ b = 1 * q ^ (b + 1) by rw [pow_succ']; ring,
            show r + 1 - 2 = r - 1 by omega, Nat.choose_self, Nat.cast_one, mul_one]
          by_cases hr2 : r = 2
          · subst hr2
            rw [show 2 - 1 = 1 by omega, houPoly_pred_mul_pow_add_pred_mul_pow_zmod hp hq hm a b,
              houPoly_mul_pow_add_mul_pow_of_eq_pred hp hq hm (by omega),
              show q + 1 - 2 - 1 = q - 2 by omega]
            have hp1 : D * D ^ (q - 2) = D ^ (q - 1) := by
              rw [← pow_succ', show q - 2 + 1 = q - 1 by omega]
            dsimp only [D] at hp1 ⊢
            rw [← hp1]
            ring
          · have hr3 : 3 ≤ r := by omega
            rw [ih ((r - 1) + 1) (by omega) (r - 1) 1 rfl (by omega) le_rfl (by omega)
                (by omega) a b,
              houPoly_mul_pow_add_mul_pow_of_lt hp hq hm (by omega), zero_sub,
              show r - 1 + 1 - 2 = r - 2 by omega, show r - 1 - 1 = r - 2 by omega,
              Nat.choose_self, Nat.cast_one, mul_one,
              show q + 1 - (r - 1) - 1 = (q + 1 - r - 1) + 1 by omega, pow_succ']
            conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ,
              show q + 1 - (r - 1 + 1) - 1 = q + 1 - r - 1 by omega]
            dsimp only [D]
            ring
        · have hr2 : 2 ≤ r := by omega
          have hs2 : 2 ≤ s := by omega
          rw [ih (r + (s - 1)) (by omega) r (s - 1) rfl (by omega) (by omega) (by omega)
              (by omega) a b,
            ih ((r - 1) + s) (by omega) (r - 1) s rfl (by omega) (by omega) (by omega)
              (by omega) a b,
            show r + (s - 1) - 2 = r + s - 3 by omega,
            show r - 1 + s - 2 = r + s - 3 by omega,
            show r - 1 - 1 = r - 2 by omega,
            show q + 1 - r - (s - 1) = (q + 1 - r - s) + 1 by omega,
            show q + 1 - (r - 1) - s = (q + 1 - r - s) + 1 by omega]
          have hpascal :
              (r + s - 2).choose (r - 1) =
                (r + s - 3).choose (r - 2) + (r + s - 3).choose (r - 1) := by
            conv_lhs =>
              rw [show r + s - 2 = (r + s - 3) + 1 by omega,
                show r - 1 = (r - 2) + 1 by omega, Nat.choose_succ_succ]
            congr 1
            exact congrArg _ (by omega)
          rw [hpascal, Nat.cast_add, pow_succ']
          conv_lhs => rw [show (-1 : (ZMod p)[X]) ^ r = (-1) ^ (r - 1) * (-1) by
            conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]]
          conv_rhs => rw [show (-1 : (ZMod p)[X]) ^ r = (-1) ^ (r - 1) * (-1) by
            conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]]
          dsimp only [D]
          ring

/-- **General two-term binomial identity for $g_{(q - r) q^a + (q - s) q^b, q}$**: in
characteristic $p$ with $p$ prime, $q = p^m$ ($m \ge 1$), $1 \le r$, $1 \le s$, $3 \le r + s$,
and $r + s - 1 \le q$,
$$g_{(q - r) q^a + (q - s) q^b, q} =
  (-1)^r \binom{r + s - 2}{r - 1} (S_b - S_a)^{q + 1 - r - s}.$$ -/
theorem houPoly_sub_mul_pow_add_sub_mul_pow {R : Type*} [CommRing R] {p m q r s : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hrs : 3 ≤ r + s) (hqrs : r + s - 1 ≤ q) (a b : ℕ) :
    houPoly R q ((q - r) * q ^ a + (q - s) * q ^ b) =
      (-1 : R[X]) ^ r * ((r + s - 2).choose (r - 1) : R[X]) *
        (traceSumPoly R q b - traceSumPoly R q a) ^ (q + 1 - r - s) := by
  let f : ZMod p →+* R := ZMod.castHom dvd_rfl R
  have hz := congrArg (Polynomial.map f)
    (houPoly_sub_mul_pow_add_sub_mul_pow_zmod hp hq hm (r + s) r s rfl hr hs hrs hqrs a b)
  simpa [map_houPoly, map_traceSumPoly] using hz

/-- Identity $g_{(q - 1) q^a + (q - 2) q^b, q} = -(S_b - S_a)^{q - 2}$ for $q = p^m$
($m \ge 1$). -/
theorem houPoly_sub_one_mul_pow_add_sub_two_mul_pow {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (a b : ℕ) :
    houPoly R q ((q - 1) * q ^ a + (q - 2) * q ^ b) =
      -(traceSumPoly R q b - traceSumPoly R q a) ^ (q - 2) := by
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have h := houPoly_sub_mul_pow_add_sub_mul_pow (R := R) hp hq hm (r := 1) (s := 2)
    le_rfl (by omega) (by omega) (by omega) a b
  rw [h, show q + 1 - 1 - 2 = q - 2 by omega]
  norm_num [Nat.choose]

/-- Identity $g_{(q - 2) q^a + (q - 1) q^b, q} = (S_b - S_a)^{q - 2}$ for $q = p^m$
($m \ge 1$). -/
theorem houPoly_sub_two_mul_pow_add_sub_one_mul_pow {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (a b : ℕ) :
    houPoly R q ((q - 2) * q ^ a + (q - 1) * q ^ b) =
      (traceSumPoly R q b - traceSumPoly R q a) ^ (q - 2) := by
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have h := houPoly_sub_mul_pow_add_sub_mul_pow (R := R) hp hq hm (r := 2) (s := 1)
    (by omega) le_rfl (by omega) (by omega) a b
  rw [h, show q + 1 - 2 - 1 = q - 2 by omega]
  norm_num [Nat.choose]

/-- Identity $g_{(q - 2) q^a + (q - 2) q^b, q} = 2 (S_b - S_a)^{q - 3}$ for $q = p^m \ge 3$. -/
theorem houPoly_sub_two_mul_pow_add_sub_two_mul_pow {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq3 : 3 ≤ q) (a b : ℕ) :
    houPoly R q ((q - 2) * q ^ a + (q - 2) * q ^ b) =
      2 * (traceSumPoly R q b - traceSumPoly R q a) ^ (q - 3) := by
  have h := houPoly_sub_mul_pow_add_sub_mul_pow (R := R) hp hq hm (r := 2) (s := 2)
    (by omega) (by omega) (by omega) (by omega) a b
  rw [h, show q + 1 - 2 - 2 = q - 3 by omega]
  norm_num [Nat.choose]

/-- Identity $g_{(q - 1) q^a + (q - 3) q^b, q} = -(S_b - S_a)^{q - 3}$ for $q = p^m \ge 3$. -/
theorem houPoly_sub_one_mul_pow_add_sub_three_mul_pow {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq3 : 3 ≤ q) (a b : ℕ) :
    houPoly R q ((q - 1) * q ^ a + (q - 3) * q ^ b) =
      -(traceSumPoly R q b - traceSumPoly R q a) ^ (q - 3) := by
  have h := houPoly_sub_mul_pow_add_sub_mul_pow (R := R) hp hq hm (r := 1) (s := 3)
    le_rfl (by omega) (by omega) (by omega) a b
  rw [h, show q + 1 - 1 - 3 = q - 3 by omega]
  norm_num [Nat.choose]

/-- Identity $g_{(q - 3) q^a + (q - 1) q^b, q} = -(S_b - S_a)^{q - 3}$ for $q = p^m \ge 3$. -/
theorem houPoly_sub_three_mul_pow_add_sub_one_mul_pow {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq3 : 3 ≤ q) (a b : ℕ) :
    houPoly R q ((q - 3) * q ^ a + (q - 1) * q ^ b) =
      -(traceSumPoly R q b - traceSumPoly R q a) ^ (q - 3) := by
  have h := houPoly_sub_mul_pow_add_sub_mul_pow (R := R) hp hq hm (r := 3) (s := 1)
    (by omega) le_rfl (by omega) (by omega) a b
  rw [h, show q + 1 - 3 - 1 = q - 3 by omega]
  norm_num [Nat.choose]

/-- Identity $g_{(q - 3) q^a + (q - 2) q^b, q} = -3 (S_b - S_a)^{q - 4}$ for $q = p^m \ge 4$. -/
theorem houPoly_sub_three_mul_pow_add_sub_two_mul_pow {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq4 : 4 ≤ q) (a b : ℕ) :
    houPoly R q ((q - 3) * q ^ a + (q - 2) * q ^ b) =
      -3 * (traceSumPoly R q b - traceSumPoly R q a) ^ (q - 4) := by
  have h := houPoly_sub_mul_pow_add_sub_mul_pow (R := R) hp hq hm (r := 3) (s := 2)
    (by omega) (by omega) (by omega) (by omega) a b
  rw [h, show q + 1 - 3 - 2 = q - 4 by omega]
  norm_num [Nat.choose]

/-- Repaired identity $g_{(q - 2) q^a + (q - 3) q^b, q} = 3 (S_b - S_a)^{q - 4}$ for
$q = p^m \ge 4$. -/
theorem houPoly_sub_two_mul_pow_add_sub_three_mul_pow {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq4 : 4 ≤ q) (a b : ℕ) :
    houPoly R q ((q - 2) * q ^ a + (q - 3) * q ^ b) =
      3 * (traceSumPoly R q b - traceSumPoly R q a) ^ (q - 4) := by
  have h := houPoly_sub_mul_pow_add_sub_mul_pow (R := R) hp hq hm (r := 2) (s := 3)
    (by omega) (by omega) (by omega) (by omega) a b
  rw [h, show q + 1 - 2 - 3 = q - 4 by omega]
  norm_num [Nat.choose]

/-- Over $\mathbb{F}_5$ ($q = 5, a = 0, b = 1$), the duplicated index
$(q - 3) q^a + (q - 2) q^b = 17$ satisfies $g_{17, 5} = -3 X \ne 3 X$. -/
theorem houPoly_lem_2_6_item_6_counterexample_zmod_five :
    houPoly (ZMod 5) 5 ((5 - 3) * 5 ^ 0 + (5 - 2) * 5 ^ 1) ≠
      3 * (traceSumPoly (ZMod 5) 5 1 - traceSumPoly (ZMod 5) 5 0) ^ (5 - 4) := by
  have h5 : Nat.Prime 5 := by decide
  rw [houPoly_sub_three_mul_pow_add_sub_two_mul_pow (R := ZMod 5) h5 (m := 1) (by norm_num)
    le_rfl (by omega) 0 1]
  intro heq
  have hev := congrArg (Polynomial.eval (1 : ZMod 5)) heq
  simp only [traceSumPoly_one, traceSumPoly_zero, sub_zero, Nat.reduceSub, pow_one, eval_mul,
    eval_neg, eval_ofNat, eval_X, mul_one] at hev
  revert hev
  decide

/-- Identity $g_{(q - 3) q^a + (q - 3) q^b, q} = -6 (S_b - S_a)^{q - 5}$ for $q = p^m \ge 5$. -/
theorem houPoly_sub_three_mul_pow_add_sub_three_mul_pow {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq5 : 5 ≤ q) (a b : ℕ) :
    houPoly R q ((q - 3) * q ^ a + (q - 3) * q ^ b) =
      -6 * (traceSumPoly R q b - traceSumPoly R q a) ^ (q - 5) := by
  have h := houPoly_sub_mul_pow_add_sub_mul_pow (R := R) hp hq hm (r := 3) (s := 3)
    (by omega) (by omega) (by omega) (by omega) a b
  rw [h, show q + 1 - 3 - 3 = q - 5 by omega]
  norm_num [Nat.choose]

end TwoTermIdentities

/-! ### 4. Three-Digit Base-$q$ Identities for $(q - 3) + (q - 3) q + r q^2$ -/

section ThreeDigitIdentities

/-- For $q = p^m \ge 5$ and $l = (q - 3) + (q - 3) q$,
$g_{l + q^2, q} = 3 S_1^{q - 4} - 6 S_2 S_1^{q - 5}$. -/
theorem houPoly_sub_three_add_sub_three_mul_add_sq {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq5 : 5 ≤ q) :
    houPoly R q ((q - 3) + (q - 3) * q + q ^ 2) =
      3 * traceSumPoly R q 1 ^ (q - 4) -
        6 * traceSumPoly R q 2 * traceSumPoly R q 1 ^ (q - 5) := by
  set l := (q - 3) + (q - 3) * q
  have h0 : houPoly R q l = -6 * traceSumPoly R q 1 ^ (q - 5) := by
    simpa [l] using
      houPoly_sub_three_mul_pow_add_sub_three_mul_pow (R := R) hp hq hm hq5 0 1
  have h1 : houPoly R q (l + 1) = 3 * traceSumPoly R q 1 ^ (q - 4) := by
    have hidx : l + 1 = (q - 2) * q ^ 0 + (q - 3) * q ^ 1 := by
      dsimp [l]; rw [mul_one, pow_one]; omega
    rw [hidx, houPoly_sub_two_mul_pow_add_sub_three_mul_pow hp hq hm (by omega) 0 1,
      traceSumPoly_zero, sub_zero]
  rw [houPoly_add_pow hp hq hm l 2, h0, h1]
  ring

/-- For $q = p^m \ge 5$ and $l = (q - 3) + (q - 3) q$,
$g_{l + 2 q^2, q} = -S_1^{q - 3} + 6 S_2 S_1^{q - 4} - 6 S_2^2 S_1^{q - 5}$. -/
theorem houPoly_sub_three_add_sub_three_mul_add_two_mul_sq {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq5 : 5 ≤ q) :
    houPoly R q ((q - 3) + (q - 3) * q + 2 * q ^ 2) =
      -traceSumPoly R q 1 ^ (q - 3) +
        6 * traceSumPoly R q 2 * traceSumPoly R q 1 ^ (q - 4) -
        6 * traceSumPoly R q 2 ^ 2 * traceSumPoly R q 1 ^ (q - 5) := by
  set l := (q - 3) + (q - 3) * q
  have h0 : houPoly R q l = -6 * traceSumPoly R q 1 ^ (q - 5) := by
    simpa [l] using
      houPoly_sub_three_mul_pow_add_sub_three_mul_pow (R := R) hp hq hm hq5 0 1
  have h1 : houPoly R q (l + 1) = 3 * traceSumPoly R q 1 ^ (q - 4) := by
    have hidx : l + 1 = (q - 2) * q ^ 0 + (q - 3) * q ^ 1 := by
      dsimp [l]; rw [mul_one, pow_one]; omega
    rw [hidx, houPoly_sub_two_mul_pow_add_sub_three_mul_pow hp hq hm (by omega) 0 1,
      traceSumPoly_zero, sub_zero]
  have h2 : houPoly R q (l + 2) = -traceSumPoly R q 1 ^ (q - 3) := by
    have hidx : l + 2 = (q - 1) * q ^ 0 + (q - 3) * q ^ 1 := by
      dsimp [l]; rw [mul_one, pow_one]; omega
    rw [hidx, houPoly_sub_one_mul_pow_add_sub_three_mul_pow hp hq hm (by omega) 0 1,
      traceSumPoly_zero, sub_zero]
  rw [houPoly_add_mul_pow hp hq hm l 2 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, Nat.sub_zero, Nat.reduceSub, add_zero]
  rw [h0, h1, h2]
  ring

/-- For $q = p^m \ge 4$ and $j = (q - 3) + (q - 2) q$,
$g_{j + q^2, q} = 2 S_1^{q - 3} - 3 S_2 S_1^{q - 4}$. -/
theorem houPoly_sub_three_add_sub_two_mul_add_sq {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq4 : 4 ≤ q) :
    houPoly R q ((q - 3) + (q - 2) * q + q ^ 2) =
      2 * traceSumPoly R q 1 ^ (q - 3) -
        3 * traceSumPoly R q 2 * traceSumPoly R q 1 ^ (q - 4) := by
  set j := (q - 3) + (q - 2) * q
  have h0 : houPoly R q j = -3 * traceSumPoly R q 1 ^ (q - 4) := by
    simpa [j] using
      houPoly_sub_three_mul_pow_add_sub_two_mul_pow (R := R) hp hq hm hq4 0 1
  have h1 : houPoly R q (j + 1) = 2 * traceSumPoly R q 1 ^ (q - 3) := by
    have hidx : j + 1 = (q - 2) * q ^ 0 + (q - 2) * q ^ 1 := by
      dsimp [j]; rw [mul_one, pow_one]; omega
    rw [hidx, houPoly_sub_two_mul_pow_add_sub_two_mul_pow hp hq hm (by omega) 0 1,
      traceSumPoly_zero, sub_zero]
  rw [houPoly_add_pow hp hq hm j 2, h0, h1]
  ring

/-- For $q = p^m \ge 4$ and $j = (q - 3) + (q - 2) q$,
$g_{j + 2 q^2, q} = -S_1^{q - 2} + 4 S_2 S_1^{q - 3} - 3 S_2^2 S_1^{q - 4}$. -/
theorem houPoly_sub_three_add_sub_two_mul_add_two_mul_sq {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq4 : 4 ≤ q) :
    houPoly R q ((q - 3) + (q - 2) * q + 2 * q ^ 2) =
      -traceSumPoly R q 1 ^ (q - 2) +
        4 * traceSumPoly R q 2 * traceSumPoly R q 1 ^ (q - 3) -
        3 * traceSumPoly R q 2 ^ 2 * traceSumPoly R q 1 ^ (q - 4) := by
  set j := (q - 3) + (q - 2) * q
  have h0 : houPoly R q j = -3 * traceSumPoly R q 1 ^ (q - 4) := by
    simpa [j] using
      houPoly_sub_three_mul_pow_add_sub_two_mul_pow (R := R) hp hq hm hq4 0 1
  have h1 : houPoly R q (j + 1) = 2 * traceSumPoly R q 1 ^ (q - 3) := by
    have hidx : j + 1 = (q - 2) * q ^ 0 + (q - 2) * q ^ 1 := by
      dsimp [j]; rw [mul_one, pow_one]; omega
    rw [hidx, houPoly_sub_two_mul_pow_add_sub_two_mul_pow hp hq hm (by omega) 0 1,
      traceSumPoly_zero, sub_zero]
  have h2 : houPoly R q (j + 2) = -traceSumPoly R q 1 ^ (q - 2) := by
    have hidx : j + 2 = (q - 1) * q ^ 0 + (q - 2) * q ^ 1 := by
      dsimp [j]; rw [mul_one, pow_one]; omega
    rw [hidx, houPoly_sub_one_mul_pow_add_sub_two_mul_pow hp hq hm 0 1,
      traceSumPoly_zero, sub_zero]
  rw [houPoly_add_mul_pow hp hq hm j 2 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, Nat.sub_zero, Nat.reduceSub, add_zero]
  rw [h0, h1, h2]
  ring

/-- For $q = p^m \ge 5$,
$g_{(q - 3) + (q - 3) q + 3 q^2, q} =
  -3 S_2 S_1^{q - 3} + 9 S_2^2 S_1^{q - 4} - 6 S_2^3 S_1^{q - 5}$. -/
theorem houPoly_sub_three_add_sub_three_mul_add_three_mul_sq {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq5 : 5 ≤ q) :
    houPoly R q ((q - 3) + (q - 3) * q + 3 * q ^ 2) =
      -3 * traceSumPoly R q 2 * traceSumPoly R q 1 ^ (q - 3) +
        9 * traceSumPoly R q 2 ^ 2 * traceSumPoly R q 1 ^ (q - 4) -
        6 * traceSumPoly R q 2 ^ 3 * traceSumPoly R q 1 ^ (q - 5) := by
  set l := (q - 3) + (q - 3) * q
  set j := (q - 3) + (q - 2) * q
  have hstep := sub_traceSumPoly_mul_houPoly (R := R) hp hq hm (l + 2 * q ^ 2) 1 2
  have hidx1 : l + 2 * q ^ 2 + q ^ 2 = l + 3 * q ^ 2 := by ring
  have hidx2 : l + 2 * q ^ 2 + q ^ 1 = j + 2 * q ^ 2 := by
    dsimp [l, j]
    rw [pow_one]
    have hq_sub : (q - 3) * q + q = (q - 2) * q := by
      calc (q - 3) * q + q = ((q - 3) + 1) * q := by ring
        _ = (q - 2) * q := by rw [show q - 3 + 1 = q - 2 by omega]
    omega
  rw [hidx1, hidx2] at hstep
  have hl2 := houPoly_sub_three_add_sub_three_mul_add_two_mul_sq (R := R) hp hq hm hq5
  have hj2 := houPoly_sub_three_add_sub_two_mul_add_two_mul_sq (R := R) hp hq hm (by omega)
  have heq : houPoly R q (l + 3 * q ^ 2) =
      houPoly R q (j + 2 * q ^ 2) +
        (traceSumPoly R q 2 - traceSumPoly R q 1) * houPoly R q (l + 2 * q ^ 2) := by
    linear_combination -hstep
  rw [heq, hj2, hl2]
  set S₁ := traceSumPoly R q 1
  set S₂ := traceSumPoly R q 2
  have hp4 : S₁ ^ (q - 4) = S₁ ^ (q - 5) * S₁ := by
    rw [← pow_succ, show q - 5 + 1 = q - 4 by omega]
  have hp3 : S₁ ^ (q - 3) = S₁ ^ (q - 5) * S₁ ^ 2 := by
    rw [← pow_add, show q - 5 + 2 = q - 3 by omega]
  have hp2 : S₁ ^ (q - 2) = S₁ ^ (q - 5) * S₁ ^ 3 := by
    rw [← pow_add, show q - 5 + 3 = q - 2 by omega]
  rw [hp4, hp3, hp2]
  ring

/-- For $q = p^m \ge 3$ and $j' = (q - 3) + (q - 1) q$,
$g_{j' + q^2, q} = S_1^{q - 2} - S_2 S_1^{q - 3}$. -/
theorem houPoly_sub_three_add_sub_one_mul_add_sq {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq3 : 3 ≤ q) :
    houPoly R q ((q - 3) + (q - 1) * q + q ^ 2) =
      traceSumPoly R q 1 ^ (q - 2) -
        traceSumPoly R q 2 * traceSumPoly R q 1 ^ (q - 3) := by
  set j := (q - 3) + (q - 1) * q
  have h0 : houPoly R q j = -traceSumPoly R q 1 ^ (q - 3) := by
    simpa [j] using
      houPoly_sub_three_mul_pow_add_sub_one_mul_pow (R := R) hp hq hm hq3 0 1
  have h1 : houPoly R q (j + 1) = traceSumPoly R q 1 ^ (q - 2) := by
    have hidx : j + 1 = (q - 2) * q ^ 0 + (q - 1) * q ^ 1 := by
      dsimp [j]; rw [mul_one, pow_one]; omega
    rw [hidx, houPoly_sub_two_mul_pow_add_sub_one_mul_pow hp hq hm 0 1,
      traceSumPoly_zero, sub_zero]
  rw [houPoly_add_pow hp hq hm j 2, h0, h1]
  ring

/-- For $q = p^m \ge 3$ and $j' = (q - 3) + (q - 1) q$,
$g_{j' + 2 q^2, q} = -1 - S_1^{q - 1} + 2 S_2 S_1^{q - 2} - S_2^2 S_1^{q - 3}$. -/
theorem houPoly_sub_three_add_sub_one_mul_add_two_mul_sq {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq3 : 3 ≤ q) :
    houPoly R q ((q - 3) + (q - 1) * q + 2 * q ^ 2) =
      -1 - traceSumPoly R q 1 ^ (q - 1) +
        2 * traceSumPoly R q 2 * traceSumPoly R q 1 ^ (q - 2) -
        traceSumPoly R q 2 ^ 2 * traceSumPoly R q 1 ^ (q - 3) := by
  set j := (q - 3) + (q - 1) * q
  have h0 : houPoly R q j = -traceSumPoly R q 1 ^ (q - 3) := by
    simpa [j] using
      houPoly_sub_three_mul_pow_add_sub_one_mul_pow (R := R) hp hq hm hq3 0 1
  have h1 : houPoly R q (j + 1) = traceSumPoly R q 1 ^ (q - 2) := by
    have hidx : j + 1 = (q - 2) * q ^ 0 + (q - 1) * q ^ 1 := by
      dsimp [j]; rw [mul_one, pow_one]; omega
    rw [hidx, houPoly_sub_two_mul_pow_add_sub_one_mul_pow hp hq hm 0 1,
      traceSumPoly_zero, sub_zero]
  have h2 : houPoly R q (j + 2) = -1 - traceSumPoly R q 1 ^ (q - 1) := by
    have hidx : j + 2 = (q - 1) * q ^ 0 + (q - 1) * q ^ 1 := by
      dsimp [j]; rw [mul_one, pow_one]; omega
    rw [hidx, houPoly_pred_mul_pow_add_pred_mul_pow hp hq hm 0 1,
      traceSumPoly_zero, sub_zero]
  rw [houPoly_add_mul_pow hp hq hm j 2 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, Nat.sub_zero, Nat.reduceSub, add_zero]
  rw [h0, h1, h2]
  ring

/-- Repaired identity for $q = p^m \ge 5$:
$$g_{(q - 3) + (q - 3) q + 4 q^2, q} =
  -1 + 6 S_2^2 S_1^{q - 5} (-S_2^2 + 2 S_2 S_1 - S_1^2).$$ -/
theorem houPoly_sub_three_add_sub_three_mul_add_four_mul_sq {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq5 : 5 ≤ q) :
    houPoly R q ((q - 3) + (q - 3) * q + 4 * q ^ 2) =
      -1 + 6 * traceSumPoly R q 2 ^ 2 * traceSumPoly R q 1 ^ (q - 5) *
        (-traceSumPoly R q 2 ^ 2 + 2 * traceSumPoly R q 2 * traceSumPoly R q 1 -
          traceSumPoly R q 1 ^ 2) := by
  set l := (q - 3) + (q - 3) * q
  set j := (q - 3) + (q - 2) * q
  set j' := (q - 3) + (q - 1) * q
  have hstep₁ := sub_traceSumPoly_mul_houPoly (R := R) hp hq hm (l + 3 * q ^ 2) 1 2
  have hstep₂ := sub_traceSumPoly_mul_houPoly (R := R) hp hq hm (j + 2 * q ^ 2) 1 2
  have hidx₁ : l + 3 * q ^ 2 + q ^ 2 = l + 4 * q ^ 2 := by ring
  have hidx₂ : l + 3 * q ^ 2 + q ^ 1 = j + 2 * q ^ 2 + q ^ 2 := by
    dsimp [l, j]
    rw [pow_one]
    have hq_sub : (q - 3) * q + q = (q - 2) * q := by
      calc (q - 3) * q + q = ((q - 3) + 1) * q := by ring
        _ = (q - 2) * q := by rw [show q - 3 + 1 = q - 2 by omega]
    omega
  have hidx₃ : j + 2 * q ^ 2 + q ^ 1 = j' + 2 * q ^ 2 := by
    dsimp [j, j']
    rw [pow_one]
    have hq_sub : (q - 2) * q + q = (q - 1) * q := by
      calc (q - 2) * q + q = ((q - 2) + 1) * q := by ring
        _ = (q - 1) * q := by rw [show q - 2 + 1 = q - 1 by omega]
    omega
  rw [hidx₁, hidx₂] at hstep₁
  rw [hidx₃] at hstep₂
  have hcomb : houPoly R q (l + 4 * q ^ 2) =
      houPoly R q (j' + 2 * q ^ 2) +
        (traceSumPoly R q 2 - traceSumPoly R q 1) *
          (houPoly R q (j + 2 * q ^ 2) + houPoly R q (l + 3 * q ^ 2)) := by
    linear_combination -hstep₁ - hstep₂
  rw [hcomb,
    houPoly_sub_three_add_sub_one_mul_add_two_mul_sq hp hq hm (by omega),
    houPoly_sub_three_add_sub_two_mul_add_two_mul_sq hp hq hm (by omega),
    houPoly_sub_three_add_sub_three_mul_add_three_mul_sq hp hq hm hq5]
  set S₁ := traceSumPoly R q 1
  set S₂ := traceSumPoly R q 2
  have hp4 : S₁ ^ (q - 4) = S₁ ^ (q - 5) * S₁ := by
    rw [← pow_succ, show q - 5 + 1 = q - 4 by omega]
  have hp3 : S₁ ^ (q - 3) = S₁ ^ (q - 5) * S₁ ^ 2 := by
    rw [← pow_add, show q - 5 + 2 = q - 3 by omega]
  have hp2 : S₁ ^ (q - 2) = S₁ ^ (q - 5) * S₁ ^ 3 := by
    rw [← pow_add, show q - 5 + 3 = q - 2 by omega]
  have hp1 : S₁ ^ (q - 1) = S₁ ^ (q - 5) * S₁ ^ 4 := by
    rw [← pow_add, show q - 5 + 4 = q - 1 by omega]
  rw [hp4, hp3, hp2, hp1]
  ring

/-- Expanded monomial form of $g_{(q - 3) + (q - 3) q + 4 q^2, q}$ for $q = p^m \ge 5$:
$$g_{(q - 3) + (q - 3) q + 4 q^2, q} =
  -1 - 6 X^{5q - 5} - 12 X^{4q - 4} - 6 X^{3q - 3}.$$ -/
theorem houPoly_sub_three_add_sub_three_mul_add_four_mul_sq_expanded {R : Type*} [CommRing R]
    {p m q : ℕ} [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (hq5 : 5 ≤ q) :
    houPoly R q ((q - 3) + (q - 3) * q + 4 * q ^ 2) =
      -1 - 6 * X ^ (5 * q - 5) - 12 * X ^ (4 * q - 4) - 6 * X ^ (3 * q - 3) := by
  rw [houPoly_sub_three_add_sub_three_mul_add_four_mul_sq hp hq hm hq5, traceSumPoly_one,
    traceSumPoly_two]
  have hfac :
      (X + X ^ q : R[X]) ^ 2 * X ^ (q - 5) *
          (-(X + X ^ q) ^ 2 + 2 * (X + X ^ q) * X - X ^ 2) =
        -(X ^ q * X ^ q * X ^ (q - 5) * X ^ q * X ^ q) -
          2 * (X * X ^ q * X ^ (q - 5) * X ^ q * X ^ q) -
          X * X * X ^ (q - 5) * X ^ q * X ^ q := by
    ring
  have he5 : (X : R[X]) ^ q * X ^ q * X ^ (q - 5) * X ^ q * X ^ q = X ^ (5 * q - 5) := by
    simp only [← pow_add]
    congr 1
    omega
  have he4 : (X : R[X]) * X ^ q * X ^ (q - 5) * X ^ q * X ^ q = X ^ (4 * q - 4) := by
    rw [show (X : R[X]) * X ^ q = X ^ (1 + q) by rw [pow_add, pow_one]]
    simp only [← pow_add]
    congr 1
    omega
  have he3 : (X : R[X]) * X * X ^ (q - 5) * X ^ q * X ^ q = X ^ (3 * q - 3) := by
    rw [show (X : R[X]) * X = X ^ 2 by ring]
    simp only [← pow_add]
    congr 1
    omega
  rw [mul_assoc (6 : R[X]), mul_assoc (6 : R[X]), hfac, he5, he4, he3]
  ring

/-- Over $\mathbb{F}_5$ ($q = 5, n = 112$), evaluating at $X = 1$ refutes the un-negated
$+S_2^2$ sign inside the parenthesized factor of $g_{(q - 3) + (q - 3) q + 4 q^2, q}$. -/
theorem houPoly_lem_2_9_counterexample_zmod_five :
    houPoly (ZMod 5) 5 ((5 - 3) + (5 - 3) * 5 + 4 * 5 ^ 2) ≠
      -1 + 6 * traceSumPoly (ZMod 5) 5 2 ^ 2 * traceSumPoly (ZMod 5) 5 1 ^ (5 - 5) *
        (traceSumPoly (ZMod 5) 5 2 ^ 2 +
          2 * traceSumPoly (ZMod 5) 5 2 * traceSumPoly (ZMod 5) 5 1 -
          traceSumPoly (ZMod 5) 5 1 ^ 2) := by
  have h5 : Nat.Prime 5 := by decide
  rw [houPoly_sub_three_add_sub_three_mul_add_four_mul_sq_expanded (R := ZMod 5) h5 (m := 1)
    (by norm_num) le_rfl (by omega)]
  intro heq
  have hev := congrArg (Polynomial.eval (1 : ZMod 5)) heq
  simp only [traceSumPoly_one, traceSumPoly_two, Nat.reduceMul, Nat.reduceSub, pow_zero,
    eval_sub, eval_add, eval_mul, eval_neg, eval_one, eval_ofNat, eval_pow, eval_X, one_pow,
    mul_one] at hev
  revert hev
  decide

end ThreeDigitIdentities

end Papers.arxiv_2606_01037
