module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Yaqubi, Madjid Mirzavaziri, "Prime
   and Touchard Congruences of Mixed-Type Bell Numbers", arXiv:2608.30097,
   https://arxiv.org/abs/2608.30097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30097.Defs
public import PaperLib.Combinatorics.Enumerative.Touchard
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular Properties and Prime-Power Congruences of Mixed-Type Bell Numbers

Formalizes Section 3 (Modular Properties, lines 551–695) of Daniel Yaqubi and
Madjid Mirzavaziri, *Prime and Touchard Congruences of Mixed-Type Bell Numbers*
(`arXiv:2608.30097v1`) under standard Lean axioms, covering Stirling congruences,
`thm:3.7`(1)–(4) (with Case-1 disproof & `m < p` repair for (4)), `thm:prime-congruences`(1)–(4),
`thm:mixed_p2_congruences`(1)–(4) via `fermatQuot` and `lambdaWeight` (with Case-1 disproofs &
repairs for (2)–(4)), `lem:fermat_p2_lifting`, and `mixedStirlingSecond_p2_lifting` (`m + k < p`).
-/

public section

namespace Papers.arxiv_2608_30097

open Finset
open scoped Polynomial

/-! ### 1. Foundational Stirling prime congruences -/

/-- Classical Stirling congruence modulo any prime `p`. -/
theorem stirlingSecond_prime_modEq {p : ℕ} (hp : p.Prime) (j : ℕ) :
    p.stirlingSecond j ≡ (if j = 1 then 1 else 0) + (if j = p then 1 else 0) [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [show p.stirlingSecond 0 = 0 by rw [hq, Nat.stirlingSecond_succ_zero], hp.ne_zero.symm]
  rcases eq_or_ne j 1 with rfl | hj1
  · simp [show p.stirlingSecond 1 = 1 by rw [hq, Nat.stirlingSecond_one_right], hp.ne_one.symm]
  rcases lt_trichotomy j p with hjp | rfl | hpj
  · have hsum_p := congrArg (Int.castRingHom (ZMod p))
      (Nat.factorial_mul_stirlingSecond_eq_alternating_sum p j)
    have hsum_1 := congrArg (Int.castRingHom (ZMod p))
      (Nat.factorial_mul_stirlingSecond_eq_alternating_sum 1 j)
    rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < j), mul_zero, Nat.cast_zero] at hsum_1
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_zero, eq_intCast,
      Int.cast_natCast, pow_one] at hsum_p hsum_1
    have hzero : (j.factorial : ZMod p) * (p.stirlingSecond j : ZMod p) = 0 := by
      rw [← Nat.cast_mul, hsum_p]
      exact (Finset.sum_congr rfl fun i _ ↦ by rw [ZMod.pow_card]).trans hsum_1.symm
    have hne : (j.factorial : ZMod p) ≠ 0 := fun h ↦
      hp.dvd_factorial.not.mpr hjp.not_ge ((ZMod.natCast_eq_zero_iff j.factorial p).mp h)
    simp [hj1, hjp.ne, (mul_eq_zero.mp hzero).resolve_left hne]
  · simp [hp.ne_one, Nat.stirlingSecond_self]
  · simp [hj1, hpj.ne', Nat.stirlingSecond_eq_zero_of_lt hpj]

/-- Foundational Stirling shift congruence modulo any prime `p`. -/
theorem stirlingSecond_add_prime_modEq {p : ℕ} (hp : p.Prime) (n j : ℕ) :
    (n + p).stirlingSecond j ≡
      (n + 1).stirlingSecond j + (if j < p then 0 else n.stirlingSecond (j - p)) [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  induction n generalizing j with
  | zero =>
    rw [zero_add, (ZMod.natCast_eq_natCast_iff _ _ p).mpr (stirlingSecond_prime_modEq hp j)]
    rcases eq_or_ne j 0 with rfl | hj0; · simp [hp.pos, hp.ne_zero.symm]
    rcases eq_or_ne j 1 with rfl | hj1
    · simp [hp.one_lt, hp.ne_one.symm, Nat.stirlingSecond_one_right]
    rcases eq_or_ne j p with rfl | hjp
    · simp [hp.ne_one, Nat.stirlingSecond_eq_zero_of_lt hp.one_lt]
    · have hst0 : (if j < p then 0 else (0 : ℕ).stirlingSecond (j - p)) = 0 := by
        split_ifs with hlt
        · rfl
        · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - p ≠ 0)
          rw [hq, Nat.stirlingSecond_zero_succ]
      simp [hj1, hjp, Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < j), hst0]
  | succ n ih =>
    cases j with
    | zero =>
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n + 1 + p ≠ 0)
      simp [ha, Nat.stirlingSecond_succ_zero, hp.pos]
    | succ k =>
      rw [show n + 1 + p = n + p + 1 by omega, Nat.stirlingSecond_succ_succ,
        Nat.stirlingSecond_succ_succ]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ih (k + 1), ih k]
      rcases lt_trichotomy (k + 1) p with hklt | hkeq | hkgt
      · simp [hklt, Nat.lt_of_succ_lt hklt]
      · have hkz : (k : ZMod p) + 1 = 0 := by norm_cast; rw [hkeq, ZMod.natCast_self]
        simp only [show k < p by omega, ↓reduceIte, hkeq, lt_irrefl, Nat.sub_self,
          Nat.stirlingSecond_succ_zero, Nat.cast_zero, add_zero, hkz]; ring
      · have hmod : (k : ZMod p) + 1 = ((k - p : ℕ) : ZMod p) + 1 := by
          norm_cast
          rw [show k + 1 = (k - p + 1) + p by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
        simp only [show ¬ k + 1 < p by omega, show ¬ k < p by omega, ↓reduceIte,
          show k + 1 - p = (k - p) + 1 by omega]
        rw [Nat.stirlingSecond_succ_succ n (k - p)]; push_cast; rw [hmod]; ring

/-! ### 2. Touchard-type congruences (`thm:3.7`) -/

/-- Touchard polynomial Frobenius shift identity in `(ZMod p)[X]`. -/
theorem touchardPoly_add_prime_zmod {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Polynomial.touchardPoly (ZMod p) (n + p) =
      Polynomial.touchardPoly (ZMod p) (n + 1) +
        Polynomial.X ^ p * Polynomial.touchardPoly (ZMod p) n := by
  have : Fact p.Prime := ⟨hp⟩
  ext j
  rw [Polynomial.coeff_add, Polynomial.coeff_touchardPoly, Polynomial.coeff_touchardPoly,
    Polynomial.coeff_X_pow_mul',
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr (stirlingSecond_add_prime_modEq hp n j)]
  by_cases hjp : j < p
  · simp [hjp, Nat.not_le.mpr hjp]
  · simp [hjp, Nat.le_of_not_lt hjp]

/-- Touchard congruence for integer Touchard polynomial evaluations modulo `p`. -/
theorem touchardPoly_eval_add_prime_modEq {p : ℕ} (hp : p.Prime) (n : ℕ) (a : ℤ) :
    (Polynomial.touchardPoly ℤ (n + p)).eval a ≡
      (Polynomial.touchardPoly ℤ (n + 1)).eval a +
        a ^ p * (Polynomial.touchardPoly ℤ n).eval a [ZMOD p] ∧
    (Polynomial.touchardPoly ℤ (n + p)).eval a ≡
      (Polynomial.touchardPoly ℤ (n + 1)).eval a +
        a * (Polynomial.touchardPoly ℤ n).eval a [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (Polynomial.touchardPoly ℤ (n + p)).eval a ≡
      (Polynomial.touchardPoly ℤ (n + 1)).eval a +
        a ^ p * (Polynomial.touchardPoly ℤ n).eval a [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow,
      show ∀ m : ℕ, (((Polynomial.touchardPoly ℤ m).eval a : ℤ) : ZMod p) =
          (Polynomial.touchardPoly (ZMod p) m).eval (a : ZMod p) from
        fun m ↦ by simp [Polynomial.touchardPoly_def, Polynomial.eval_finsetSum],
      touchardPoly_add_prime_zmod hp n, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X]
  exact ⟨h1, (ZMod.intCast_eq_intCast_iff _ _ p).mp
    (by simpa [ZMod.pow_card] using (ZMod.intCast_eq_intCast_iff _ _ p).mpr h1)⟩

/-- Touchard congruence modulo `p` for general mixed Bell numbers. -/
theorem generalMixedBell_add_prime_modEq {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    generalMixedBell (n + p) k ≡
      generalMixedBell (n + 1) k + k ^ p * generalMixedBell n k [MOD p] ∧
    generalMixedBell (n + p) k ≡
      generalMixedBell (n + 1) k + k * generalMixedBell n k [MOD p] := by
  simpa only [← generalMixedBell_eq_eval_touchardPoly ℤ, ← Nat.cast_pow, ← Nat.cast_mul,
    ← Nat.cast_add, Int.natCast_modEq_iff] using touchardPoly_eval_add_prime_modEq hp n (k : ℤ)

/-- Derivative identity `(d^k / dX^k T_m)(1) = extMixedBellOrder m k`. -/
theorem eval_one_iterate_derivative_touchardPoly (R : Type*) [CommSemiring R] (m k : ℕ) :
    (Polynomial.derivative^[k] (Polynomial.touchardPoly R m)).eval 1 =
      (extMixedBellOrder m k : R) := by
  rw [Polynomial.touchardPoly_def, Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum,
    extMixedBellOrder_eq_sum_choose_mul_stirlingSecond, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, Polynomial.iterate_derivative_smul,
    Polynomial.iterate_derivative_X_pow_eq_natCast_mul, Polynomial.smul_eq_C_mul,
    Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one]; push_cast; ring

/-- Touchard congruence modulo `p` for `extMixedBellOrder` (all `k : ℕ`). -/
theorem extMixedBellOrder_add_prime_modEq {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    extMixedBellOrder (n + p) k ≡ extMixedBellOrder (n + 1) k + extMixedBellOrder n k [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hadd : ∀ m (P Q : (ZMod p)[X]), Polynomial.derivative^[m] (P + Q) =
      Polynomial.derivative^[m] P + Polynomial.derivative^[m] Q := fun m P Q ↦ by
    induction m with | zero => rfl | succ m ih =>
      simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_add]
  have hxp : ∀ m (Q : (ZMod p)[X]), Polynomial.derivative^[m] (Polynomial.X ^ p * Q) =
      Polynomial.X ^ p * Polynomial.derivative^[m] Q := fun m Q ↦ by
    induction m with | zero => rfl | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        Polynomial.derivative_mul, Polynomial.derivative_X_pow]; simp
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add,
    ← eval_one_iterate_derivative_touchardPoly (ZMod p),
    ← eval_one_iterate_derivative_touchardPoly (ZMod p),
    ← eval_one_iterate_derivative_touchardPoly (ZMod p), touchardPoly_add_prime_zmod hp n,
    hadd, hxp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, one_mul]

/-- Touchard congruence modulo `p` for `mixedBellOrder` (`0 ≤ k < p`). -/
theorem mixedBellOrder_add_prime_modEq {p : ℕ} (hp : p.Prime) (n : ℕ) {k : ℕ} (hk : k < p) :
    mixedBellOrder (n + p) k ≡
      mixedBellOrder (n + 1) k + mixedBellOrder n k +
        k.factorial * n.stirlingSecond k [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  have hext := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (extMixedBellOrder_add_prime_modEq hp n k)
  have hst := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (stirlingSecond_add_prime_modEq hp n k)
  simp only [hk, ↓reduceIte, add_zero] at hst
  have hrel : ∀ m : ℕ, (extMixedBellOrder m k : ZMod p) =
      (mixedBellOrder m k : ZMod p) + (k.factorial : ZMod p) * (m.stirlingSecond k : ZMod p) :=
    fun m ↦ by simpa using (congrArg (Nat.cast (R := ZMod p))
      (mixedBellOrder_add_factorial_mul_stirlingSecond m k)).symm
  rw [Nat.cast_add, hrel (n + p), hrel (n + 1), hrel n, hst] at hext; push_cast
  linear_combination hext

private lemma sum_Icc_eq_Ico {M : Type*} [AddCommMonoid M] {a b c : ℕ} (f : ℕ → M)
    (hb : ∀ j, b < j → f j = 0) (hc : ∀ j, c ≤ j → f j = 0) :
    ∑ j ∈ Finset.Icc a b, f j = ∑ j ∈ Finset.Ico a c, f j := by
  have sub : ∀ u v, u ≤ v → (∀ j, u ≤ j → f j = 0) →
      ∑ j ∈ Finset.Ico a u, f j = ∑ j ∈ Finset.Ico a v, f j := fun u v huv hu ↦
    Finset.sum_subset (Finset.Ico_subset_Ico_right huv) fun j hj hn ↦ by
      simp only [Finset.mem_Ico, not_and, not_lt] at hj hn; exact hu j (hn hj.1)
  rw [show Finset.Icc a b = Finset.Ico a (b + 1) by ext; simp]
  exact (sub (b + 1) (max (b + 1) c) (le_max_left _ _) (fun j hj ↦ hb j (by omega))).trans
    (sub c (max (b + 1) c) (le_max_right _ _) hc).symm

private lemma totalMixedBell_zmod_eq_sum_Ico {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (totalMixedBell m : ZMod p) = ∑ k ∈ Finset.Ico 1 p, (mixedBellOrder m k : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [totalMixedBell_def, Nat.cast_sum]
  exact sum_Icc_eq_Ico (a := 1) (b := m) (c := p) _
    (fun k hk ↦ by rw [mixedBellOrder_eq_zero_of_le (by omega), Nat.cast_zero])
    (fun k hk ↦ by rw [mixedBellOrder_eq_factorial_mul_sub, Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff k.factorial p).mpr (Nat.dvd_factorial hp.pos hk), zero_mul])

private lemma sum_Ico_factorial_mul_stirlingSecond_zmod {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 p, (k.factorial * n.stirlingSecond k : ZMod p) =
      (Nat.orderedBell n : ZMod p) - (if n = 0 then 1 else 0) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond, Nat.cast_sum,
    show Finset.range (n + 1) = Finset.Icc 0 n by ext; simp]
  simp_rw [Nat.cast_mul]
  rw [sum_Icc_eq_Ico (a := 0) (b := n) (c := p) _
      (fun k hk ↦ by simp [Nat.stirlingSecond_eq_zero_of_lt hk]) (fun k hk ↦ by
        rw [(ZMod.natCast_eq_zero_iff k.factorial p).mpr (Nat.dvd_factorial hp.pos hk), zero_mul]),
    Nat.Ico_zero_eq_range, Finset.sum_range_eq_add_Ico _ hp.pos]
  cases n <;> simp [Nat.stirlingSecond_succ_zero]

private lemma totalMixedBell_add_prime_zmod {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (totalMixedBell (n + p) : ZMod p) = (totalMixedBell (n + 1) : ZMod p) +
      (totalMixedBell n : ZMod p) + (Nat.orderedBell n : ZMod p) - (if n = 0 then 1 else 0) := by
  have : Fact p.Prime := ⟨hp⟩
  simp_rw [totalMixedBell_zmod_eq_sum_Ico hp]
  have hsum : ∑ k ∈ Finset.Ico 1 p, (mixedBellOrder (n + p) k : ZMod p) =
      ∑ k ∈ Finset.Ico 1 p, ((mixedBellOrder (n + 1) k : ZMod p) + (mixedBellOrder n k : ZMod p) +
        (k.factorial * n.stirlingSecond k : ZMod p)) := Finset.sum_congr rfl fun k hk ↦ by
    simpa [Nat.cast_add, Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (mixedBellOrder_add_prime_modEq hp n (Finset.mem_Ico.mp hk).2)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_Ico_factorial_mul_stirlingSecond_zmod hp n]; ring

/-- Touchard-type congruence modulo `p` for `totalMixedBell` when `n ≥ 1` (all primes `p`). -/
theorem totalMixedBell_add_prime_modEq {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    totalMixedBell (n + p) ≡
      totalMixedBell (n + 1) + totalMixedBell n + Nat.orderedBell n [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff, totalMixedBell_add_prime_zmod hp n,
    ite_eq_right_iff.mpr (fun h ↦ by omega), sub_zero]; push_cast; rfl

/-- Boundary congruence modulo `p` for `totalMixedBell p` at `n = 0` (all primes `p`). -/
theorem totalMixedBell_prime_modEq {p : ℕ} (hp : p.Prime) :
    totalMixedBell p ≡ totalMixedBell 1 + totalMixedBell 0 + Nat.orderedBell 0 - 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]; simpa using totalMixedBell_add_prime_zmod hp 0

/-- Case-1 counterexample to `thm:3.7`(4) at `m = p, n = 0` for every prime `p`. -/
theorem mixedFubini_add_prime_false_at_self {p : ℕ} (hp : p.Prime) :
    ¬ (mixedFubini (0 + p) p ≡ mixedFubini (0 + 1) p [MOD p]) := by
  rw [zero_add, zero_add, mixedFubini_self, mixedFubini_eq_zero_of_lt hp.one_lt]
  exact fun h ↦ one_ne_zero (h.eq_of_lt_of_lt hp.one_lt hp.pos)

/-- Case-1 disproof of the literal statement of `thm:3.7`(4) for odd primes. -/
theorem mixedFubini_add_prime_false_of_odd :
    ¬ (∀ p m n : ℕ, p.Prime → p ≠ 2 →
      mixedFubini (n + p) m ≡ mixedFubini (n + 1) m [MOD p]) :=
  fun h ↦ mixedFubini_add_prime_false_at_self Nat.prime_three (h 3 3 0 Nat.prime_three (by decide))

/-- Explicit `thm:3.7`(4) counterexamples at `(3,3,0)`, `(3,3,3)`, and `(p,p,0)`. -/
theorem mixedFubini_add_prime_counterexamples :
    (mixedFubini (0 + 3) 3 = 1 ∧ mixedFubini (0 + 1) 3 = 0 ∧
      ¬ (mixedFubini (0 + 3) 3 ≡ mixedFubini (0 + 1) 3 [MOD 3])) ∧
    (mixedFubini (3 + 3) 3 = 770 ∧ mixedFubini (3 + 1) 3 = 10 ∧
      ¬ (mixedFubini (3 + 3) 3 ≡ mixedFubini (3 + 1) 3 [MOD 3])) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      mixedFubini (0 + p) p = 1 ∧ mixedFubini (0 + 1) p = 0 ∧
        ¬ (mixedFubini (0 + p) p ≡ mixedFubini (0 + 1) p [MOD p])) :=
  ⟨by decide, by decide, fun p hp _ ↦
    ⟨by rw [zero_add, mixedFubini_self], by rw [zero_add, mixedFubini_eq_zero_of_lt hp.one_lt],
      mixedFubini_add_prime_false_at_self hp⟩⟩

private lemma factorial_mul_mixedFubini_zmod {p m : ℕ} (hp : p.Prime) (k : ℕ) :
    (m.factorial : ZMod p) * (mixedFubini k m : ZMod p) =
      ∑ j ∈ Finset.Ico m p, (j.factorial : ZMod p) * (k.stirlingSecond j : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h := congrArg (Nat.cast (R := ZMod p)) (factorial_mul_mixedFubini_eq_sum_Icc k m)
  simp only [Nat.cast_mul, Nat.cast_sum] at h; rw [h]
  exact sum_Icc_eq_Ico (a := m) (b := k) (c := p) _
    (fun j hj ↦ by rw [Nat.stirlingSecond_eq_zero_of_lt hj, Nat.cast_zero, mul_zero])
    (fun j hj ↦ by
      rw [(ZMod.natCast_eq_zero_iff j.factorial p).mpr (Nat.dvd_factorial hp.pos hj), zero_mul])

/-- Sharp repair of `thm:3.7`(4) for every prime `p` and `m < p`. -/
theorem mixedFubini_add_prime_modEq {p m : ℕ} (hp : p.Prime) (hm : m < p) (n : ℕ) :
    mixedFubini (n + p) m ≡ mixedFubini (n + 1) m [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  have hmul : (m.factorial : ZMod p) * (mixedFubini (n + p) m : ZMod p) =
      (m.factorial : ZMod p) * (mixedFubini (n + 1) m : ZMod p) := by
    rw [factorial_mul_mixedFubini_zmod hp (n + p), factorial_mul_mixedFubini_zmod hp (n + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hst := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (stirlingSecond_add_prime_modEq hp n j)
    simp only [(Finset.mem_Ico.mp hj).2, ↓reduceIte, add_zero] at hst; rw [hst]
  have hne : (m.factorial : ZMod p) ≠ 0 := fun h ↦
    hp.dvd_factorial.not.mpr hm.not_ge ((ZMod.natCast_eq_zero_iff m.factorial p).mp h)
  exact mul_left_cancel₀ hne hmul

/-! ### 3. Prime-index congruences (`thm:prime-congruences`) -/

/-- Prime-index congruence modulo `p` for integer Touchard polynomial evaluations. -/
theorem touchardPoly_eval_prime_modEq {p : ℕ} (hp : p.Prime) (a : ℤ) :
    (Polynomial.touchardPoly ℤ p).eval a ≡ a + a ^ p [ZMOD p] ∧
      (Polynomial.touchardPoly ℤ p).eval a ≡ 2 * a [ZMOD p] := by
  have ⟨h1, h2⟩ := touchardPoly_eval_add_prime_modEq hp 0 a
  simp only [zero_add, Polynomial.touchardPoly_one, Polynomial.touchardPoly_zero,
    Polynomial.eval_X, Polynomial.eval_one, mul_one] at h1 h2
  exact ⟨h1, h2.trans (by rw [← two_mul])⟩

/-- Prime-index congruence modulo `p` for `generalMixedBell`. -/
theorem generalMixedBell_prime_modEq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    generalMixedBell p k ≡ k + k ^ p [MOD p] ∧ generalMixedBell p k ≡ 2 * k [MOD p] := by
  have ⟨h1, h2⟩ := generalMixedBell_add_prime_modEq hp 0 k
  simp only [zero_add, generalMixedBell_one_left, generalMixedBell_zero_left, mul_one] at h1 h2
  exact ⟨h1, h2.trans (by rw [← two_mul])⟩

/-- Prime-index congruence modulo `p` for `extMixedBellOrder` (`1 ≤ k`). -/
theorem extMixedBellOrder_prime_modEq {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) :
    extMixedBellOrder p k ≡ (if k = 1 then 1 else 0) [MOD p] := by
  have h := extMixedBellOrder_add_prime_modEq hp 0 k
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [zero_add, zero_add, extMixedBellOrder_zero_succ, add_zero] at h
  rcases eq_or_ne k' 0 with rfl | hk'
  · simpa using h
  · rw [extMixedBellOrder_eq_zero_of_lt (by omega : 1 < k' + 1)] at h; simpa [hk'] using h

/-- Prime-index boundary congruences for `extMixedBellOrder` at `k = 0` and `k = p`. -/
theorem extMixedBellOrder_prime_boundaries {p : ℕ} (hp : p.Prime) :
    extMixedBellOrder p 0 ≡ 2 [MOD p] ∧
      extMixedBellOrder p p = p.factorial ∧ extMixedBellOrder p p ≡ 0 [MOD p] := by
  have h0 := extMixedBellOrder_add_prime_modEq hp 0 0
  rw [zero_add, zero_add, extMixedBellOrder_zero_zero,
    show extMixedBellOrder 1 0 = 1 by rw [extMixedBellOrder_zero_right, Nat.bell_one]] at h0
  exact ⟨h0, extMixedBellOrder_self p, by
    rw [extMixedBellOrder_self, Nat.modEq_zero_iff_dvd]; exact Nat.dvd_factorial hp.pos le_rfl⟩

/-- Prime divisibility of total mixed Bell numbers: `p ∣ totalMixedBell p`. -/
theorem totalMixedBell_prime_dvd {p : ℕ} (hp : p.Prime) : p ∣ totalMixedBell p := by
  rw [← Nat.modEq_zero_iff_dvd]
  simpa [totalMixedBell_zero, totalMixedBell_one] using totalMixedBell_prime_modEq hp

/-- Prime-index congruence modulo `p` for `mixedFubini` (`1 ≤ m < p`, while `MF_{p,p} = 1`). -/
theorem mixedFubini_prime_modEq {p m : ℕ} (hp : p.Prime) (hm1 : 1 ≤ m) (hmp : m < p) :
    mixedFubini p m ≡ (if m = 1 then 1 else 0) [MOD p] := by
  have h := mixedFubini_add_prime_modEq hp hmp 0
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
  rw [zero_add, zero_add] at h
  rcases eq_or_ne m' 0 with rfl | hm'
  · simpa using h
  · rw [mixedFubini_eq_zero_of_lt (by omega : 1 < m' + 1)] at h; simpa [hm'] using h

/-! ### 4. Fermat quotients, `lambdaWeight`, and modulo-$p^2$ congruences -/

/-- The Fermat quotient $q_i = (i^{p-1} - 1) / p$ in `ℤ`. -/
@[expose] def fermatQuot (p i : ℕ) : ℤ := ((i : ℤ) ^ (p - 1) - 1) / (p : ℤ)

/-- Definitional unfolding of `fermatQuot`. -/
theorem fermatQuot_def (p i : ℕ) : fermatQuot p i = ((i : ℤ) ^ (p - 1) - 1) / (p : ℤ) := rfl

/-- For prime `p` and `¬ p ∣ i`, `p * fermatQuot p i + 1 = i ^ (p - 1)` in `ℤ`. -/
theorem fermatQuot_mul_add_one {p i : ℕ} (hp : p.Prime) (hi : ¬ p ∣ i) :
    (p : ℤ) * fermatQuot p i + 1 = (i : ℤ) ^ (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : (i : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hi
  have hdvd : (p : ℤ) ∣ (i : ℤ) ^ (p - 1) - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    (by push_cast; rw [ZMod.pow_card_sub_one_eq_one hne, sub_self])
  rw [fermatQuot_def, Int.mul_ediv_cancel' hdvd, sub_add_cancel]

/-- Exact Fermat-quotient power expansion for prime `p` and `¬ p ∣ i`. -/
theorem pow_prime_eq_add_mul_fermatQuot {p i : ℕ} (hp : p.Prime) (hi : ¬ p ∣ i) :
    (i : ℤ) ^ p = (i : ℤ) + (p : ℤ) * (i : ℤ) * fermatQuot p i := by
  calc (i : ℤ) ^ p = (i : ℤ) ^ (p - 1) * (i : ℤ) := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
    _ = ((p : ℤ) * fermatQuot p i + 1) * (i : ℤ) := by rw [fermatQuot_mul_add_one hp hi]
    _ = (i : ℤ) + (p : ℤ) * (i : ℤ) * fermatQuot p i := by ring

/-- The Fermat-quotient Stirling weight
$\Lambda_j = \frac{1}{(j-1)!}\sum_{i=1}^j (-1)^{j-i}\binom{j-1}{i-1} q_i$ in `ℤ`. -/
@[expose] def lambdaWeight (p j : ℕ) : ℤ :=
  (∑ i ∈ Finset.Icc 1 j, (-1 : ℤ) ^ (j - i) * ((j - 1).choose (i - 1) : ℤ) * fermatQuot p i) /
    ((j - 1).factorial : ℤ)

/-- Definitional unfolding of `lambdaWeight`. -/
theorem lambdaWeight_def (p j : ℕ) : lambdaWeight p j = (∑ i ∈ Finset.Icc 1 j,
    (-1 : ℤ) ^ (j - i) * ((j - 1).choose (i - 1) : ℤ) * fermatQuot p i) /
      ((j - 1).factorial : ℤ) := rfl

private lemma factorial_pred_mul_stirlingSecond_prime {p j : ℕ} (hp : p.Prime)
    (hj2 : 2 ≤ j) (hjp : j < p) :
    ((j - 1).factorial : ℤ) * (p.stirlingSecond j : ℤ) =
      (p : ℤ) * ∑ i ∈ Finset.Icc 1 j,
        (-1 : ℤ) ^ (j - i) * ((j - 1).choose (i - 1) : ℤ) * fermatQuot p i := by
  have hsum_p := Nat.factorial_mul_stirlingSecond_eq_alternating_sum p j
  have hsum_1 := Nat.factorial_mul_stirlingSecond_eq_alternating_sum 1 j
  rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < j), mul_zero, Nat.cast_zero] at hsum_1
  have hrange : ∀ m : ℕ, 1 ≤ m →
      ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) * (i : ℤ) ^ m =
        ∑ i ∈ Finset.Icc 1 j, (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) * (i : ℤ) ^ m := fun m hm ↦ by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos j),
      show Finset.Ico 1 (j + 1) = Finset.Icc 1 j by ext; simp]; simp [zero_pow (by omega : m ≠ 0)]
  rw [hrange p hp.one_le] at hsum_p; rw [hrange 1 le_rfl] at hsum_1
  have hpow_sub : ∑ i ∈ Finset.Icc 1 j, (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) * (i : ℤ) ^ p =
      (∑ i ∈ Finset.Icc 1 j, (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) * (i : ℤ) ^ 1) +
        (p : ℤ) * (j : ℤ) * ∑ i ∈ Finset.Icc 1 j,
          (-1 : ℤ) ^ (j - i) * ((j - 1).choose (i - 1) : ℤ) * fermatQuot p i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, hij⟩ := Finset.mem_Icc.mp hi
    have habs : (j : ℤ) * ((j - 1).choose (i - 1) : ℤ) = (j.choose i : ℤ) * (i : ℤ) := by
      exact_mod_cast (by
        have h := Nat.add_one_mul_choose_eq (j - 1) (i - 1)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ j), Nat.sub_add_cancel hi1] at h)
    rw [pow_prime_eq_add_mul_fermatQuot hp (Nat.not_dvd_of_pos_of_lt hi1 (hij.trans_lt hjp)),
      pow_one]; linear_combination -((-1 : ℤ) ^ (j - i) * (p : ℤ) * fermatQuot p i * habs)
  rw [hpow_sub, ← hsum_1, zero_add, Nat.cast_mul, ← Nat.mul_factorial_pred (by omega : j ≠ 0),
    Nat.cast_mul] at hsum_p
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : j ≠ 0)) (by linear_combination hsum_p)

/-- Exact divisibility of the `lambdaWeight` numerator by `(j - 1)!` for `2 ≤ j < p`. -/
theorem factorial_pred_dvd_lambdaWeight_num {p j : ℕ} (hp : p.Prime) (hj2 : 2 ≤ j) (hjp : j < p) :
    ((j - 1).factorial : ℤ) ∣
      ∑ i ∈ Finset.Icc 1 j, (-1 : ℤ) ^ (j - i) * ((j - 1).choose (i - 1) : ℤ) * fermatQuot p i :=
  (Nat.isCoprime_iff_coprime.mpr (hp.coprime_factorial_of_lt (by omega)).symm).dvd_of_dvd_mul_left
    ⟨(p.stirlingSecond j : ℤ), (factorial_pred_mul_stirlingSecond_prime hp hj2 hjp).symm⟩

/-- Cleared-denominator identity for `lambdaWeight` (`2 ≤ j < p`). -/
theorem factorial_mul_lambdaWeight {p j : ℕ} (hp : p.Prime) (hj2 : 2 ≤ j) (hjp : j < p) :
    ((j - 1).factorial : ℤ) * lambdaWeight p j = ∑ i ∈ Finset.Icc 1 j,
      (-1 : ℤ) ^ (j - i) * ((j - 1).choose (i - 1) : ℤ) * fermatQuot p i :=
  Int.mul_ediv_cancel' (factorial_pred_dvd_lambdaWeight_num hp hj2 hjp)

/-- Exact Fermat-quotient identity `(p.stirlingSecond j : ℤ) = p * lambdaWeight p j`. -/
theorem stirlingSecond_prime_eq_mul_lambdaWeight {p j : ℕ} (hp : p.Prime)
    (hj2 : 2 ≤ j) (hjp : j < p) : (p.stirlingSecond j : ℤ) = (p : ℤ) * lambdaWeight p j := by
  have hmul := factorial_pred_mul_stirlingSecond_prime hp hj2 hjp
  rw [← factorial_mul_lambdaWeight hp hj2 hjp] at hmul
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (by linear_combination hmul)

/-- Modulo-$p^2$ Stirling congruence (`2 ≤ j < p`). -/
theorem stirlingSecond_prime_modEq_sq {p j : ℕ} (hp : p.Prime) (hj2 : 2 ≤ j) (hjp : j < p) :
    (p.stirlingSecond j : ℤ) ≡ (p : ℤ) * lambdaWeight p j [ZMOD (p ^ 2 : ℤ)] := by
  rw [stirlingSecond_prime_eq_mul_lambdaWeight hp hj2 hjp]

private lemma sum_range_prime_split {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : p.Prime)
    (f : ℕ → M) :
    ∑ j ∈ Finset.range (p + 1), f j = f p + (f 1 + (f 0 + ∑ j ∈ Finset.Icc 2 (p - 1), f j)) := by
  have hp2 := hp.two_le
  rw [show Finset.range (p + 1) = insert p (insert 1 (insert 0 (Finset.Icc 2 (p - 1)))) by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]

private lemma sum_Icc_stirlingSecond_prime_mul {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (f : ℕ → ℤ) : ∑ j ∈ Finset.Icc a (p - 1), f j * (p.stirlingSecond j : ℤ) =
      (p : ℤ) * ∑ j ∈ Finset.Icc a (p - 1), f j * lambdaWeight p j := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj_ge, hj_le⟩ := Finset.mem_Icc.mp hj
  rw [stirlingSecond_prime_eq_mul_lambdaWeight hp (ha.trans hj_ge) (by omega)]; ring

private lemma eq_and_modEq {a b m : ℤ} (h : a = b) : a = b ∧ a ≡ b [ZMOD m] := ⟨h, by rw [h]⟩

/-- Exact `ℤ` Fermat-quotient expansion for `(Polynomial.touchardPoly ℤ p).eval k`. -/
theorem touchardPoly_eval_prime_eq {p : ℕ} (hp : p.Prime) (k : ℤ) :
    (Polynomial.touchardPoly ℤ p).eval k =
      k + k ^ p + (p : ℤ) * ∑ j ∈ Finset.Icc 2 (p - 1), lambdaWeight p j * k ^ j := by
  rw [Polynomial.touchardPoly_def, Polynomial.eval_finsetSum, sum_range_prime_split hp]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Nat.stirlingSecond_self, Nat.cast_one, one_mul, pow_one]
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [hq, Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_one_right, ← hq]
  simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add]
  have hmid := sum_Icc_stirlingSecond_prime_mul hp le_rfl (fun j ↦ k ^ j)
  rw [show ∑ j ∈ Finset.Icc 2 (p - 1), (p.stirlingSecond j : ℤ) * k ^ j =
      (p : ℤ) * ∑ j ∈ Finset.Icc 2 (p - 1), lambdaWeight p j * k ^ j by
    simpa [mul_comm] using hmid]; ring

/-- Modulo-$p^2$ Touchard polynomial congruence for `k : ℤ`. -/
theorem touchardPoly_eval_prime_sq_modEq {p : ℕ} (hp : p.Prime) (k : ℤ) :
    (Polynomial.touchardPoly ℤ p).eval k ≡
      k + k ^ p + (p : ℤ) * ∑ j ∈ Finset.Icc 2 (p - 1), lambdaWeight p j * k ^ j
      [ZMOD (p ^ 2 : ℤ)] := by rw [touchardPoly_eval_prime_eq hp k]

/-- Modulo-$p^2$ general mixed Bell congruence for `k : ℕ`. -/
theorem generalMixedBell_prime_sq_modEq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (generalMixedBell p k : ℤ) ≡ (k : ℤ) + (k : ℤ) ^ p +
      (p : ℤ) * ∑ j ∈ Finset.Icc 2 (p - 1), lambdaWeight p j * (k : ℤ) ^ j
      [ZMOD (p ^ 2 : ℤ)] := by
  rw [generalMixedBell_eq_eval_touchardPoly ℤ p k, touchardPoly_eval_prime_eq hp (k : ℤ)]

/-- Case-1 disproof of literal `thm:mixed_p2_congruences`(2) at `p = 5, k = 2`. -/
theorem mixed_p2_order_false :
    ¬ (∀ p k : ℕ, p.Prime → 5 ≤ p → 1 ≤ k → k < p →
      (extMixedBellOrder p k : ℤ) ≡
        (k.factorial : ℤ) * ((p.stirlingSecond k : ℤ) +
          (p : ℤ) * ∑ j ∈ Finset.Icc k (p - 1), (j.stirlingSecond k : ℤ) * lambdaWeight p j)
          [ZMOD (p ^ 2 : ℤ)]) ∧
    extMixedBellOrder 5 2 = 320 ∧
    ((2 : ℕ).factorial : ℤ) * (((5 : ℕ).stirlingSecond 2 : ℤ) +
      (5 : ℤ) * ∑ j ∈ Finset.Icc 2 4, (j.stirlingSecond 2 : ℤ) * lambdaWeight 5 j) = 350 ∧
    ¬ ((320 : ℤ) ≡ 350 [ZMOD (5 ^ 2 : ℤ)]) :=
  ⟨fun h ↦ absurd (h 5 2 (by decide) le_rfl (by decide) (by decide)) (by decide),
    by decide, by decide, by decide⟩

/-- Sharp `ℤ` identity repairing `thm:mixed_p2_congruences`(2) (`1 ≤ k < p`). -/
theorem extMixedBellOrder_prime_eq {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (extMixedBellOrder p k : ℤ) =
      (k.factorial : ℤ) * ((if k = 1 then 1 else 0) + (p.choose k : ℤ) +
        (p : ℤ) * ∑ j ∈ Finset.Icc (max k 2) (p - 1), (j.choose k : ℤ) * lambdaWeight p j) := by
  rw [extMixedBellOrder_eq_sum_choose_mul_stirlingSecond, Nat.cast_mul, Nat.cast_sum,
    sum_range_prime_split hp]; congr 1; simp_rw [Nat.cast_mul]
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have h1 : ((1 : ℕ).choose k : ℤ) * (p.stirlingSecond 1 : ℤ) = if k = 1 then 1 else 0 := by
    rw [hq, Nat.stirlingSecond_one_right, Nat.cast_one, mul_one]
    rcases eq_or_ne k 1 with rfl | hk1'
    · simp
    · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k), hk1']
  have hsub : ∑ j ∈ Finset.Icc 2 (p - 1), (j.choose k : ℤ) * (p.stirlingSecond j : ℤ) =
      ∑ j ∈ Finset.Icc (max k 2) (p - 1), (j.choose k : ℤ) * (p.stirlingSecond j : ℤ) :=
    (Finset.sum_subset (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega) fun j hj hn ↦ by
      simp only [Finset.mem_Icc, not_and, not_le] at hj hn
      rw [Nat.choose_eq_zero_of_lt (by omega : j < k), Nat.cast_zero, zero_mul]).symm
  rw [Nat.choose_eq_zero_of_lt hk1, Nat.cast_zero, zero_mul, Nat.stirlingSecond_self,
    Nat.cast_one, mul_one, h1, hsub, sum_Icc_stirlingSecond_prime_mul hp (le_max_right k 2)]; ring

/-- Sharp modulo-$p^2$ repair of `thm:mixed_p2_congruences`(2) for `extMixedBellOrder`. -/
theorem extMixedBellOrder_prime_sq_modEq {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (extMixedBellOrder p k : ℤ) ≡
      (k.factorial : ℤ) * ((if k = 1 then 1 else 0) + (p.choose k : ℤ) +
        (p : ℤ) * ∑ j ∈ Finset.Icc (max k 2) (p - 1), (j.choose k : ℤ) * lambdaWeight p j)
        [ZMOD (p ^ 2 : ℤ)] := by rw [extMixedBellOrder_prime_eq hp hk1 hkp]

/-- Sharp `ℤ` identity and modulo-$p^2$ congruence for `mixedBellOrder p k` (`1 ≤ k < p`). -/
theorem mixedBellOrder_prime_sq_modEq {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (mixedBellOrder p k : ℤ) =
      (k.factorial : ℤ) * ((p.choose k : ℤ) +
        (p : ℤ) * ∑ j ∈ Finset.Icc (k + 1) (p - 1), (j.choose k : ℤ) * lambdaWeight p j) ∧
    (mixedBellOrder p k : ℤ) ≡
      (k.factorial : ℤ) * ((p.choose k : ℤ) +
        (p : ℤ) * ∑ j ∈ Finset.Icc (k + 1) (p - 1), (j.choose k : ℤ) * lambdaWeight p j)
        [ZMOD (p ^ 2 : ℤ)] := by
  refine eq_and_modEq ?_
  have hrel := congrArg (Nat.cast (R := ℤ)) (mixedBellOrder_add_factorial_mul_stirlingSecond p k)
  push_cast at hrel
  have hext := extMixedBellOrder_prime_eq hp hk1 hkp
  rcases eq_or_ne k 1 with rfl | hk1'
  · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have hp1 : p.stirlingSecond 1 = 1 := by rw [hq, Nat.stirlingSecond_one_right]
    simp only [↓reduceIte, Nat.factorial_one, Nat.cast_one, one_mul, hp1,
      show max 1 2 = 1 + 1 by decide] at hext hrel ⊢
    linarith
  · rw [show Finset.Icc (max k 2) (p - 1) = insert k (Finset.Icc (k + 1) (p - 1)) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)] at hext
    simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1'), Nat.choose_self, Nat.cast_one,
      one_mul] at hext
    rw [stirlingSecond_prime_eq_mul_lambdaWeight hp (by omega) hkp] at hrel
    linear_combination hrel + hext

/-- Case-1 disproof of `thm:mixed_p2_congruences`(3) with `W_j = Nat.orderedBell j`. -/
theorem totalMixedBell_prime_sq_orderedBell_false :
    (∀ j : ℕ, 1 ≤ j →
      ∑ k ∈ Finset.Icc 1 j, j.stirlingSecond k * k.factorial = Nat.orderedBell j) ∧
    ¬ (∀ p : ℕ, p.Prime → 5 ≤ p →
      (totalMixedBell p : ℤ) ≡
        (p : ℤ) * ∑ i ∈ Finset.Icc 1 (p - 1), (-1 : ℤ) ^ (i - 1) * ((i - 1).factorial : ℤ) +
          (p : ℤ) * ∑ j ∈ Finset.Icc 2 (p - 1), lambdaWeight p j * (Nat.orderedBell j : ℤ)
          [ZMOD (p ^ 2 : ℤ)]) ∧
    totalMixedBell 5 = 860 ∧
    (5 : ℤ) * ∑ i ∈ Finset.Icc 1 4, (-1 : ℤ) ^ (i - 1) * ((i - 1).factorial : ℤ) +
      (5 : ℤ) * ∑ j ∈ Finset.Icc 2 4, lambdaWeight 5 j * (Nat.orderedBell j : ℤ) = 1100 ∧
    ¬ ((860 : ℤ) ≡ 1100 [ZMOD (5 ^ 2 : ℤ)]) := by
  refine ⟨fun j hj ↦ ?_,
    fun h ↦ absurd (h 5 (by decide) le_rfl) (by decide), by decide, by decide, by decide⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _),
    show Finset.Ico 1 (q + 1).succ = Finset.Icc 1 (q + 1) by ext; simp]
  simp [Nat.stirlingSecond_succ_zero, mul_comm]

private lemma descFactorial_prime_pred_zmod {p m : ℕ} (hm : m < p) :
    (((p - 1).descFactorial m : ℕ) : ZMod p) = (-1 : ZMod p) ^ m * (m.factorial : ZMod p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Nat.factorial_succ]; push_cast; rw [ih (Nat.lt_of_succ_lt hm)]
    rw [show ((p - 1 - m : ℕ) : ZMod p) = -((m + 1 : ℕ) : ZMod p) by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show p - 1 - m + (m + 1) = p by omega,
        ZMod.natCast_self], pow_succ]; push_cast; ring

/-- True modulo-$p^2$ formula for `totalMixedBell p` using `tbWeight` (all primes `p`). -/
theorem totalMixedBell_prime_sq_modEq {p : ℕ} (hp : p.Prime) :
    (totalMixedBell p : ℤ) ≡
      (p : ℤ) * ∑ i ∈ Finset.Icc 1 (p - 1), (-1 : ℤ) ^ (i - 1) * ((i - 1).factorial : ℤ) +
        (p : ℤ) * ∑ j ∈ Finset.Icc 2 (p - 1), lambdaWeight p j * (tbWeight j : ℤ)
        [ZMOD (p ^ 2 : ℤ)] := by
  rw [totalMixedBell_eq_sum_stirlingSecond_mul_tbWeight, Nat.cast_sum]; simp_rw [Nat.cast_mul]
  have hp2 := hp.two_le
  rw [show Finset.Icc 2 p = insert p (Finset.Icc 2 (p - 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.stirlingSecond_self,
    Nat.cast_one, one_mul, show ∑ j ∈ Finset.Icc 2 (p - 1),
        (p.stirlingSecond j : ℤ) * (tbWeight j : ℤ) = (p : ℤ) * ∑ j ∈ Finset.Icc 2 (p - 1),
        lambdaWeight p j * (tbWeight j : ℤ) from by
      simpa [mul_comm] using sum_Icc_stirlingSecond_prime_mul hp le_rfl (fun j ↦ (tbWeight j : ℤ))]
  refine Int.ModEq.add_right _ ?_
  rw [show (p ^ 2 : ℤ) = ((p ^ 2 : ℕ) : ℤ) by push_cast; rfl, ← ZMod.intCast_eq_intCast_iff,
    tbWeight_def, show Finset.Ico 1 p = Finset.Icc 1 (p - 1) by ext; simp; omega, Nat.cast_sum,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hi1, hip⟩ := Finset.mem_Icc.mp hi
  have hchoose : p.choose i * i.factorial = p * (p - 1).descFactorial (i - 1) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    simpa [Nat.sub_add_cancel hp.one_le, Nat.sub_add_cancel hi1] using
      Nat.succ_descFactorial_succ (p - 1) (i - 1)
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (by
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast
    exact descFactorial_prime_pred_zmod (by omega : i - 1 < p) :
      ((p - 1).descFactorial (i - 1) : ℤ) ≡
        (-1 : ℤ) ^ (i - 1) * ((i - 1).factorial : ℤ) [ZMOD (p : ℤ)])
  simpa using (ZMod.intCast_eq_intCast_iff _ _ (p ^ 2)).mpr (Int.modEq_iff_dvd.mpr ⟨t, by
    rw [hchoose, Nat.cast_mul]; push_cast; linear_combination (p : ℤ) * ht⟩ :
    ((p.choose i * i.factorial : ℕ) : ℤ) ≡
      (p : ℤ) * ((-1 : ℤ) ^ (i - 1) * ((i - 1).factorial : ℤ)) [ZMOD ((p ^ 2 : ℕ) : ℤ)])

/-- Case-1 disproof of literal `thm:mixed_p2_congruences`(4) at `p = 5, r = 2`. -/
theorem mixedFubini_prime_sq_false :
    (∀ r j : ℕ, r ≤ j → j.factorial / (r.factorial * (j - r).factorial) = j.choose r) ∧
    ¬ (∀ p r : ℕ, p.Prime → 5 ≤ p → 1 ≤ r → r < p →
      (mixedFubini p r : ℤ) ≡
        (p.stirlingSecond r : ℤ) +
          (p : ℤ) * ∑ j ∈ Finset.Icc r (p - 1), (j.choose r : ℤ) * lambdaWeight p j
          [ZMOD (p ^ 2 : ℤ)]) ∧
    mixedFubini 5 2 = 270 ∧
    ((5 : ℕ).stirlingSecond 2 : ℤ) +
      (5 : ℤ) * ∑ j ∈ Finset.Icc 2 4, (j.choose 2 : ℤ) * lambdaWeight 5 j = 165 ∧
    ¬ ((270 : ℤ) ≡ 165 [ZMOD (5 ^ 2 : ℤ)]) :=
  ⟨fun r j hrj ↦ (Nat.choose_eq_factorial_div_factorial hrj).symm,
    fun h ↦ absurd (h 5 2 (by decide) le_rfl (by decide) (by decide)) (by decide),
    by decide, by decide, by decide⟩

/-- Sharp `ℤ` identity and modulo-$p^2$ repair of `thm:mixed_p2_congruences`(4) (`1 ≤ r < p`). -/
theorem mixedFubini_prime_sq_modEq {p r : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hrp : r < p) :
    (mixedFubini p r : ℤ) =
      ((p.choose r * (p - r).factorial : ℕ) : ℤ) + (if r = 1 then 1 else 0) +
        (p : ℤ) * ∑ j ∈ Finset.Icc (max r 2) (p - 1),
          ((j.choose r * (j - r).factorial : ℕ) : ℤ) * lambdaWeight p j ∧
    (mixedFubini p r : ℤ) ≡
      ((p.choose r * (p - r).factorial : ℕ) : ℤ) + (if r = 1 then 1 else 0) +
        (p : ℤ) * ∑ j ∈ Finset.Icc (max r 2) (p - 1),
          ((j.choose r * (j - r).factorial : ℕ) : ℤ) * lambdaWeight p j
        [ZMOD (p ^ 2 : ℤ)] := by
  refine eq_and_modEq ?_
  rw [mixedFubini_eq_sum_Icc, Nat.cast_sum, show Finset.Icc r p = insert p (Finset.Icc r (p - 1))
      by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    Nat.cast_mul, Nat.stirlingSecond_self, Nat.cast_one, mul_one]
  have hmid : ∑ j ∈ Finset.Icc r (p - 1),
        ((j.choose r * (j - r).factorial : ℕ) : ℤ) * (p.stirlingSecond j : ℤ) =
      (if r = 1 then 1 else 0) + (p : ℤ) * ∑ j ∈ Finset.Icc (max r 2) (p - 1),
          ((j.choose r * (j - r).factorial : ℕ) : ℤ) * lambdaWeight p j := by
    rcases eq_or_ne r 1 with rfl | hr1'
    · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      rw [show Finset.Icc 1 (p - 1) = insert 1 (Finset.Icc 2 (p - 1)) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; have := hp.two_le; omega,
        Finset.sum_insert (by simp), Nat.choose_self, Nat.sub_self, Nat.factorial_zero, mul_one,
        show p.stirlingSecond 1 = 1 by rw [hq, Nat.stirlingSecond_one_right], Nat.cast_one,
        mul_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), show max 1 2 = 2 by decide,
        sum_Icc_stirlingSecond_prime_mul hp le_rfl]
    · have hr2 : 2 ≤ r := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr1'), zero_add, max_eq_left hr2,
        sum_Icc_stirlingSecond_prime_mul hp hr2]
  simp_rw [Nat.cast_mul] at hmid ⊢; rw [hmid]; ring

/-! ### 5. Fermat and mixed Stirling $p^2$-lifting (`lem:fermat_p2_lifting`) -/

/-- Fermat-$p^2$ power lifting: `a ^ (p ^ 2 + n) ≡ a ^ (p + n) [ZMOD p^2]`. -/
theorem fermat_p2_lifting {p : ℕ} (hp : p.Prime) (a : ℤ) (n : ℕ) :
    a ^ (p ^ 2) ≡ a ^ p [ZMOD (p ^ 2 : ℤ)] ∧ a ^ (p ^ 2 + n) ≡ a ^ (p + n) [ZMOD (p ^ 2 : ℤ)] := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hbase : a ^ (p ^ 2) ≡ a ^ p [ZMOD (p ^ 2 : ℤ)] := by
    rw [show (p ^ 2 : ℤ) = ((p ^ 2 : ℕ) : ℤ) by push_cast; rfl, ← ZMod.intCast_eq_intCast_iff]
    set m : ℕ := (a : ZMod (p ^ 2)).val
    rw [Int.cast_pow, Int.cast_pow, (ZMod.natCast_zmod_val (a : ZMod (p ^ 2))).symm,
      ← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    by_cases hpm : p ∣ m
    · exact (Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow_of_dvd hpm 2).trans
        (pow_dvd_pow m (by nlinarith [hp.two_le])))).trans (Nat.modEq_zero_iff_dvd.mpr
          ((pow_dvd_pow_of_dvd hpm 2).trans (pow_dvd_pow m hp.two_le))).symm
    · have htot := Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr hpm).symm.pow_right 2)
      rw [Nat.totient_prime_pow hp (by omega)] at htot
      have hpow : m ^ (p ^ 2) = m ^ p * m ^ (p ^ 1 * (p - 1)) := by
        rw [show p ^ 2 = p + p ^ 1 * (p - 1) by
          calc p ^ 2 = p * p := sq p
            _ = p * (1 + (p - 1)) := by rw [Nat.add_sub_cancel' hp.one_le]
            _ = p + p ^ 1 * (p - 1) := by ring, pow_add]
      rw [hpow]; simpa using (Nat.ModEq.refl (m ^ p)).mul htot
  exact ⟨hbase, by rw [pow_add, pow_add]; exact hbase.mul_right (a ^ n)⟩

/-- Mixed Stirling $p^2$-lifting theorem for `m + k < p`. -/
theorem mixedStirlingSecond_p2_lifting {p : ℕ} (hp : p.Prime) {m k : ℕ} (hr : m + k < p)
    (n : ℕ) :
    mixedStirlingSecond (p ^ 2 + n) m k ≡ mixedStirlingSecond (p + n) m k [MOD p ^ 2] := by
  have hmod_z : ((m.factorial * mixedStirlingSecond (p ^ 2 + n) m k : ℕ) : ℤ) ≡
      ((m.factorial * mixedStirlingSecond (p + n) m k : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, factorial_mul_mixedStirlingSecond_eq_alternating_sum,
      factorial_mul_mixedStirlingSecond_eq_alternating_sum, Int.cast_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow := (ZMod.intCast_eq_intCast_iff _ _ (p ^ 2)).mpr (fermat_p2_lifting hp (j : ℤ) n).2
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at hpow ⊢
    rw [hpow]
  exact Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow_left 2 (hp.coprime_factorial_of_lt (by omega : m < p)))
    (by exact_mod_cast hmod_z)

/-- Sharpness witnesses for `mixedStirlingSecond_p2_lifting` (`rem:p2_mixed_stirling_scope`). -/
theorem mixedStirlingSecond_p2_lifting_sharpness :
    mixedStirlingSecond (2 ^ 2 + 0) 2 0 = 7 ∧ mixedStirlingSecond (2 + 0) 2 0 = 1 ∧
      ¬ (mixedStirlingSecond (2 ^ 2 + 0) 2 0 ≡ mixedStirlingSecond (2 + 0) 2 0 [MOD 2 ^ 2]) ∧
      mixedStirlingSecond (3 ^ 2 + 0) 3 1 = 31080 ∧ mixedStirlingSecond (3 + 0) 3 1 = 0 ∧
      ¬ (mixedStirlingSecond (3 ^ 2 + 0) 3 1 ≡ mixedStirlingSecond (3 + 0) 3 1 [MOD 3 ^ 2]) := by
  decide

end Papers.arxiv_2608_30097
end
