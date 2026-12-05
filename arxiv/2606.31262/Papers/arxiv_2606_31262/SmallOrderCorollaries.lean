module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Ding, "Several classes of
   permutation pentanomials", arXiv:2606.31262, https://arxiv.org/abs/2606.31262. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2606_31262.PentanomialClassifications

import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Small-Order Root-of-Unity Corollaries and Coefficient Support Exactness

This module formalizes the small-order specializations ($m \in \{3, 4, 6\}$), exact support
cardinalities, equal-up-to-sign coefficient properties for pairwise distinct prime-power
exponents, and concrete finite-field non-vacuity witnesses from Sections 1 and 2 of Zhiguo Ding's
*"Several classes of permutation pentanomials"* (`arXiv:2606.31262`), proved under standard Lean
axioms:

- `quadrinomialB1`, `quadrinomialB2`, `quadrinomialB3`: the $\pm 1$-coefficient quadrinomial
  factors at $m = 4$, with `_def`, `@[simp, grind =]` evaluation/map APIs, degree bounds, and
  specialization/reflection bridges to `pentanomialB1`, `pentanomialB2`, and `pentanomialB3`.
- Complete permutation characterizations `isPermutation_cor36th_iff`, `isPermutation_cor4th_iff`,
  `isPermutation_cor36th_prime_iff`, `isPermutation_cor4th_prime_iff`, and explicit families
  `isPermutation_pp36th` and `isPermutation_pp4th`.
- Subset-sum distinctness (`nodup_subset_sums_of_prime_pow`), exact support cardinalities ($5$
  and $4$) with $\pm 1$ coefficients, equal-up-to-sign coefficients for `eightTermDPlus` and
  `eightTermDMinus` at $m \in \{3, 4, 6\}$, and `GaloisField` witnesses ($q \in \{2, 5, 7\}$).

## Source correspondence

- `powermapcoeffs1_followup.tex`:
  `\label{pp-36th}` (`isPermutation_pp36th_f12`, `isPermutation_pp36th_f34`,
  `isPermutation_pp36th`), `\label{pp-4th}` (`quadrinomialB1`, `quadrinomialB2`,
  `isPermutation_pp4th_f1`, `isPermutation_pp4th_f2`, `isPermutation_pp4th`),
  `\label{36th}` (`isPermutation_cor36th_iff`), `\label{4th}` (`isPermutation_cor4th_iff`),
  `\label{36th'}` (`isPermutation_cor36th_prime_iff`), `\label{4th'}` (`quadrinomialB3`,
  `isPermutation_cor4th_prime_iff`), Remark 327 (`nodup_subset_sums_of_prime_pow`,
  `support_card_and_coeffs_pentanomialB1`, `support_card_and_coeffs_pentanomialB2`,
  `support_card_and_coeffs_pentanomialB3`, `support_card_and_coeffs_quadrinomialB1`,
  `support_card_and_coeffs_quadrinomialB2`, `support_card_and_coeffs_quadrinomialB3`,
  `coeffs_eightTermDPlus_eq_pm_of_small_order`, `coeffs_eightTermDMinus_eq_pm_of_small_order`).
-/

public section

namespace Papers.arxiv_2606_31262

open Polynomial

/-! ### 1. Quadrinomial Factor Definitions and Bridge Identities -/

section QuadrinomialDefinitions

/-- First quadrinomial factor $B_1(X) = X^{Q+R} + X^{Q+S} + X^{R+S} - 1 \in K[X]$. -/
noncomputable def quadrinomialB1 {K : Type*} [Ring K] (Q R S : ℕ) : K[X] :=
  X ^ (Q + R) + X ^ (Q + S) + X ^ (R + S) - 1

/-- Definitional unfolding of `quadrinomialB1`. -/
theorem quadrinomialB1_def {K : Type*} [Ring K] (Q R S : ℕ) :
    (quadrinomialB1 Q R S : K[X]) = X ^ (Q + R) + X ^ (Q + S) + X ^ (R + S) - 1 := by rfl

/-- Evaluation of `quadrinomialB1` at a point $x \in K$. -/
@[simp, grind =]
theorem eval_quadrinomialB1 {K : Type*} [Ring K] (Q R S : ℕ) (x : K) :
    (quadrinomialB1 Q R S : K[X]).eval x = x ^ (Q + R) + x ^ (Q + S) + x ^ (R + S) - 1 := by
  simp only [quadrinomialB1, eval_sub, eval_add, eval_X_pow, eval_one]

/-- Coefficient-ring map of `quadrinomialB1`. -/
@[simp, grind =]
theorem map_quadrinomialB1 {F K : Type*} [Ring F] [Ring K] (φ : F →+* K) (Q R S : ℕ) :
    (quadrinomialB1 Q R S : F[X]).map φ = quadrinomialB1 Q R S := by simp [quadrinomialB1]

/-- Degree bound `(quadrinomialB1 Q R S).natDegree ≤ Q + R + S`. -/
theorem natDegree_quadrinomialB1_le {K : Type*} [Ring K] (Q R S : ℕ) :
    (quadrinomialB1 Q R S : K[X]).natDegree ≤ Q + R + S := by
  rw [quadrinomialB1_def]
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ((natDegree_X_pow_le _).trans (by omega))
      ((natDegree_X_pow_le _).trans (by omega))))
    ((natDegree_X_pow_le _).trans (by omega)))) (by simp))

/-- `quadrinomialB1 Q R S` is the negated degree-$(Q + R + S)$ reflection of
`pentanomialB1 Q R S 0`. -/
theorem quadrinomialB1_eq_neg_reflect_pentanomialB1 {K : Type*} [CommRing K] (Q R S : ℕ) :
    (quadrinomialB1 Q R S : K[X]) =
      C (-1 : K) * (pentanomialB1 Q R S (0 : K)).reflect (Q + R + S) := by
  rw [quadrinomialB1_def, reflect_pentanomialB1]; simp only [C_0, C_neg, C_1]; ring

/-- Second quadrinomial factor $B_2(X) = X^{Q+R} - X^{Q+S} - X^{R+S} - 1 \in K[X]$. -/
noncomputable def quadrinomialB2 {K : Type*} [Ring K] (Q R S : ℕ) : K[X] :=
  X ^ (Q + R) - X ^ (Q + S) - X ^ (R + S) - 1

/-- Definitional unfolding of `quadrinomialB2`. -/
theorem quadrinomialB2_def {K : Type*} [Ring K] (Q R S : ℕ) :
    (quadrinomialB2 Q R S : K[X]) = X ^ (Q + R) - X ^ (Q + S) - X ^ (R + S) - 1 := by rfl

/-- Evaluation of `quadrinomialB2` at a point $x \in K$. -/
@[simp, grind =]
theorem eval_quadrinomialB2 {K : Type*} [Ring K] (Q R S : ℕ) (x : K) :
    (quadrinomialB2 Q R S : K[X]).eval x = x ^ (Q + R) - x ^ (Q + S) - x ^ (R + S) - 1 := by
  simp only [quadrinomialB2, eval_sub, eval_X_pow, eval_one]

/-- Coefficient-ring map of `quadrinomialB2`. -/
@[simp, grind =]
theorem map_quadrinomialB2 {F K : Type*} [Ring F] [Ring K] (φ : F →+* K) (Q R S : ℕ) :
    (quadrinomialB2 Q R S : F[X]).map φ = quadrinomialB2 Q R S := by simp [quadrinomialB2]

/-- `quadrinomialB2 Q R S` coincides with `pentanomialB2 Q R S 0`. -/
theorem quadrinomialB2_eq_pentanomialB2_zero {K : Type*} [Ring K] (Q R S : ℕ) :
    (quadrinomialB2 Q R S : K[X]) = pentanomialB2 Q R S (0 : K) := by
  rw [quadrinomialB2_def, pentanomialB2_def, C_0, zero_mul, add_zero]

/-- Degree bound `(quadrinomialB2 Q R S).natDegree ≤ Q + R + S`. -/
theorem natDegree_quadrinomialB2_le {K : Type*} [Ring K] (Q R S : ℕ) :
    (quadrinomialB2 Q R S : K[X]).natDegree ≤ Q + R + S := by
  rw [quadrinomialB2_eq_pentanomialB2_zero]; exact natDegree_pentanomialB2_le Q R S 0

/-- Third quadrinomial factor $B_3(X) = X^{R+S} - X^{Q+R} - X^{Q+S} - 1 \in K[X]$. -/
noncomputable def quadrinomialB3 {K : Type*} [Ring K] (Q R S : ℕ) : K[X] :=
  X ^ (R + S) - X ^ (Q + R) - X ^ (Q + S) - 1

/-- Definitional unfolding of `quadrinomialB3`. -/
theorem quadrinomialB3_def {K : Type*} [Ring K] (Q R S : ℕ) :
    (quadrinomialB3 Q R S : K[X]) = X ^ (R + S) - X ^ (Q + R) - X ^ (Q + S) - 1 := by rfl

/-- Evaluation of `quadrinomialB3` at a point $x \in K$. -/
@[simp, grind =]
theorem eval_quadrinomialB3 {K : Type*} [Ring K] (Q R S : ℕ) (x : K) :
    (quadrinomialB3 Q R S : K[X]).eval x = x ^ (R + S) - x ^ (Q + R) - x ^ (Q + S) - 1 := by
  simp only [quadrinomialB3, eval_sub, eval_X_pow, eval_one]

/-- Coefficient-ring map of `quadrinomialB3`. -/
@[simp, grind =]
theorem map_quadrinomialB3 {F K : Type*} [Ring F] [Ring K] (φ : F →+* K) (Q R S : ℕ) :
    (quadrinomialB3 Q R S : F[X]).map φ = quadrinomialB3 Q R S := by simp [quadrinomialB3]

/-- `quadrinomialB3 Q R S` coincides with `pentanomialB3 Q R S 0`. -/
theorem quadrinomialB3_eq_pentanomialB3_zero {K : Type*} [Ring K] (Q R S : ℕ) :
    (quadrinomialB3 Q R S : K[X]) = pentanomialB3 Q R S (0 : K) := by
  rw [quadrinomialB3_def, pentanomialB3_def, C_0, zero_mul, add_zero]

/-- Degree bound `(quadrinomialB3 Q R S).natDegree ≤ Q + R + S`. -/
theorem natDegree_quadrinomialB3_le {K : Type*} [Ring K] (Q R S : ℕ) :
    (quadrinomialB3 Q R S : K[X]).natDegree ≤ Q + R + S := by
  rw [quadrinomialB3_eq_pentanomialB3_zero]; exact natDegree_pentanomialB3_le Q R S 0

/-- Permuting $(Q, R, S) \mapsto (S, R, Q)$ sends `quadrinomialB3` to `quadrinomialB2`. -/
theorem quadrinomialB3_swap_eq_quadrinomialB2 {K : Type*} [Ring K] (Q R S : ℕ) :
    (quadrinomialB3 S R Q : K[X]) = quadrinomialB2 Q R S := by
  rw [quadrinomialB3_eq_pentanomialB3_zero, quadrinomialB2_eq_pentanomialB2_zero,
    pentanomialB3_swap_eq_pentanomialB2]

end QuadrinomialDefinitions

/-! ### 2. Small-Order ($m \in \{3, 4, 6\}$) Permutation Corollaries -/

section SmallOrderCorollaries

private lemma neg_one_eq_one_of_card_two_pow {Fq Fq2 : Type*} [Field Fq] [Finite Fq]
    [Ring Fq2] [Algebra Fq Fq2] {k : ℕ} (hq : Nat.card Fq = 2 ^ k) : (-1 : Fq2) = 1 := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  obtain ⟨n, hqchar_prime, hcard⟩ := FiniteField.card Fq (ringChar Fq)
  have hdvd : ringChar Fq ∣ 2 ^ k := by
    rw [← hq, Nat.card_eq_fintype_card, hcard]; exact dvd_pow_self _ n.ne_zero
  have _ : CharP Fq 2 := ringChar.of_eq (((Nat.dvd_prime Nat.prime_two).mp
    (hqchar_prime.dvd_of_dvd_pow hdvd)).resolve_left hqchar_prime.ne_one)
  simpa only [map_neg, map_one] using congrArg (algebraMap Fq Fq2) (CharTwo.neg_eq (1 : Fq))

private lemma modEqPM_three_of_prime_ne_three {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    modEqPM 3 (p ^ k : ℕ) 1 := by
  have hn : ¬ 3 ∣ p ^ k := fun hdvd ↦ hp3 (((Nat.dvd_prime hp).mp
    (Nat.prime_three.dvd_of_dvd_pow hdvd)).resolve_left (by decide)).symm
  rw [modEqPM_iff, Int.modEq_iff_dvd, Int.modEq_iff_dvd]; omega

private lemma odd_modEq_six_iff_modEq_three {n : ℕ} (hn : Odd n) {a : ℤ}
    (ha : a = 1 ∨ a = -1) : (n : ℤ) ≡ a [ZMOD (6 : ℕ)] ↔ (n : ℤ) ≡ a [ZMOD (3 : ℕ)] := by
  rcases hn with ⟨t, rfl⟩
  rcases ha with rfl | rfl <;> rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd] <;> omega

private lemma tripleModEqPM_six_of_three_of_prime_ne_two {p Q R S : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hQ : ∃ i, Q = p ^ i) (hR : ∃ j, R = p ^ j) (hS : ∃ l, S = p ^ l) {a b c : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (htr : tripleModEqPM 3 Q R S a b c) : tripleModEqPM 6 Q R S a b c := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  rcases hQ with ⟨i, rfl⟩; rcases hR with ⟨j, rfl⟩; rcases hS with ⟨l, rfl⟩
  have hna : -a = 1 ∨ -a = -1 := by rcases ha with rfl | rfl <;> simp
  have hnb : -b = 1 ∨ -b = -1 := by rcases hb with rfl | rfl <;> simp
  have hnc : -c = 1 ∨ -c = -1 := by rcases hc with rfl | rfl <;> simp
  rwa [tripleModEqPM_iff, odd_modEq_six_iff_modEq_three hp_odd.pow ha,
    odd_modEq_six_iff_modEq_three hp_odd.pow hb, odd_modEq_six_iff_modEq_three hp_odd.pow hc,
    odd_modEq_six_iff_modEq_three hp_odd.pow hna, odd_modEq_six_iff_modEq_three hp_odd.pow hnb,
    odd_modEq_six_iff_modEq_three hp_odd.pow hnc, ← tripleModEqPM_iff]

private lemma modEqPM_four_of_odd {n : ℕ} (hn : Odd n) : modEqPM 4 n 1 := by
  rcases hn with ⟨t, rfl⟩; rw [modEqPM_iff, Int.modEq_iff_dvd, Int.modEq_iff_dvd]; omega

private lemma cor36_family_iff {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (hq : Nat.card Fq = p ^ k) (hQ : ∃ i, Q = p ^ i) (hR : ∃ j, R = p ^ j)
    (hS : ∃ l, S = p ^ l) {a b c : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (htr : tripleModEqPM 3 Q R S a b c) (P : Fq2 → Fq2[X])
    {T : ℕ → Prop} (hEqv : Odd (Nat.card Fq) → (T 6 ↔ T 3))
    (hPm : ∀ {m : ℕ} {v : Fq2}, 3 ≤ m → modEqPM m (Nat.card Fq) 1 → IsPrimitiveRoot v m →
      tripleModEqPM m Q R S a b c →
      ((X ^ r * (P (rootUnityCoeff v)).comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔ T m))
    {ε : Fq2} (hε : ε = 1 ∨ ε = -1) :
    (X ^ r * (P ε).comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔ T 3 := by
  have hq3 : modEqPM 3 (Nat.card Fq) 1 := hq ▸ modEqPM_three_of_prime_ne_three hp hp3
  obtain ⟨v3, hv3⟩ := exists_isPrimitiveRoot_fq2_of_modEqPM hdeg hq3
  have h1 : (X ^ r * (P (1 : Fq2)).comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔ T 3 :=
    rootUnityCoeff_eq_one_of_three hv3 ▸ hPm (by decide) hq3 hv3 htr
  rcases hε with rfl | rfl
  · exact h1
  · by_cases hp2 : p = 2
    · rwa [neg_one_eq_one_of_card_two_pow (hp2 ▸ hq)]
    · have hq_odd : Odd (Nat.card Fq) := hq ▸ (hp.odd_of_ne_two hp2).pow
      have hq6 : modEqPM 6 (Nat.card Fq) 1 := by
        rwa [modEqPM_iff, odd_modEq_six_iff_modEq_three hq_odd (Or.inl rfl),
          odd_modEq_six_iff_modEq_three hq_odd (Or.inr rfl), ← modEqPM_iff]
      obtain ⟨v6, hv6⟩ := exists_isPrimitiveRoot_fq2_of_modEqPM hdeg hq6
      rw [← rootUnityCoeff_eq_neg_one_of_six hv6, hPm (by decide) hq6 hv6
        (tripleModEqPM_six_of_three_of_prime_ne_two hp hp2 hQ hR hS ha hb hc htr), hEqv hq_odd]

private lemma swap_QRS_prime_cond {m Q R S r q : ℕ} (hmod : r ≡ Q + R + S [MOD q + 1])
    (htr : tripleModEqPM m Q R S 1 (-1) 1) (hgcd : Int.gcd ((Q : ℤ) - R - S) (q + 1) = 1) :
    r ≡ S + R + Q [MOD q + 1] ∧ tripleModEqPM m S R Q 1 (-1) 1 ∧
      Int.gcd ((S : ℤ) + R - Q) (q + 1) = 1 :=
  ⟨by simpa only [show S + R + Q = Q + R + S by omega] using hmod,
    by rw [tripleModEqPM_iff] at htr ⊢
       exact htr.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h2, h1⟩) (fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h2, h1⟩),
    by rw [show (S : ℤ) + R - Q = -((Q : ℤ) - R - S) by ring, Int.gcd, Int.natAbs_neg, ← Int.gcd]
       exact hgcd⟩

/-- **First small-order ($m \in \{3, 6\}$) permutation pentanomial classification**: for
$q = p^k$ ($p \neq 3$ prime, $k > 0$), $Q, R, S$ powers of $p$, and $r > 0$ with
$r \equiv Q + R + S \pmod{q + 1}$, $X^r B(X^{q-1})$ permutes $F_{q^2}$ for the four
$\pm 1$-coefficient pentanomial families mod $3$ iff $\gcd(r, q - 1) = 1$ and either
($q \equiv 1 \pmod 3$ and $\gcd(Q + R + S, q + 1) = 1$) or ($q \equiv -1 \pmod 3$ and
$\gcd(Q + R + S, q - 1) = 1$). -/
theorem isPermutation_cor36th_iff {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (hk : 0 < k) (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i)
    (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r)
    (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1]) {B : Fq2[X]}
    (hB : (B = pentanomialB1 Q R S 1 ∧ tripleModEqPM 3 Q R S 1 1 1) ∨
      (B = pentanomialB1 Q R S (-1) ∧ tripleModEqPM 3 Q R S 1 1 1) ∨
      (B = pentanomialB2 Q R S 1 ∧ tripleModEqPM 3 Q R S 1 1 (-1)) ∨
      (B = pentanomialB2 Q R S (-1) ∧ tripleModEqPM 3 Q R S 1 1 (-1))) :
    (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      Nat.Coprime r (Nat.card Fq - 1) ∧
        (((Nat.card Fq : ℤ) ≡ 1 [ZMOD 3] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
          ((Nat.card Fq : ℤ) ≡ -1 [ZMOD 3] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq - 1))) := by
  let T (m : ℕ) : Prop := Nat.Coprime r (Nat.card Fq - 1) ∧
    (((Nat.card Fq : ℤ) ≡ 1 [ZMOD (m : ℕ)] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
      ((Nat.card Fq : ℤ) ≡ -1 [ZMOD (m : ℕ)] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq - 1)))
  have hEqv (hq_odd : Odd (Nat.card Fq)) : T 6 ↔ T 3 := by
    dsimp only [T]
    rw [odd_modEq_six_iff_modEq_three hq_odd (Or.inl rfl),
      odd_modEq_six_iff_modEq_three hq_odd (Or.inr rfl)]
  have hB1 {ε} (hε : ε = 1 ∨ ε = -1) (htr) :=
    cor36_family_iff hdeg hp hp3 hq hQ hR hS (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) htr
      (pentanomialB1 Q R S) hEqv
      (fun hm hqm hv htrm ↦ isPermutation_mth_B1_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv htrm)
      hε
  have hB2 {ε} (hε : ε = 1 ∨ ε = -1) (htr) :=
    cor36_family_iff hdeg hp hp3 hq hQ hR hS (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) htr
      (pentanomialB2 Q R S) hEqv
      (fun hm hqm hv htrm ↦ isPermutation_mth_B2_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv htrm)
      hε
  rcases hB with ⟨rfl, htr⟩ | ⟨rfl, htr⟩ | ⟨rfl, htr⟩ | ⟨rfl, htr⟩
  exacts [hB1 (Or.inl rfl) htr, hB1 (Or.inr rfl) htr, hB2 (Or.inl rfl) htr, hB2 (Or.inr rfl) htr]

/-- **First fourth-root-of-unity ($m = 4$) permutation quadrinomial classification**: for
$q = p^k$ ($p$ odd prime, $k > 0$), $Q, R, S$ powers of $p$, and $r > 0$ with
$r \equiv Q + R + S \pmod{q + 1}$, $X^r B(X^{q-1})$ permutes $F_{q^2}$ for the two
$\pm 1$-coefficient quadrinomial families mod $4$ iff $\gcd(r, q - 1) = 1$ and either
($q \equiv 1 \pmod 4$ and $\gcd(Q + R + S, q + 1) = 1$) or ($q \equiv -1 \pmod 4$ and
$\gcd(Q + R + S, q - 1) = 1$). -/
theorem isPermutation_cor4th_iff {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (hk : 0 < k) (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i)
    (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r)
    (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1]) {B : Fq2[X]}
    (hB : (B = quadrinomialB1 Q R S ∧ tripleModEqPM 4 Q R S 1 1 1) ∨
      (B = quadrinomialB2 Q R S ∧ tripleModEqPM 4 Q R S 1 1 (-1))) :
    (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      Nat.Coprime r (Nat.card Fq - 1) ∧
        (((Nat.card Fq : ℤ) ≡ 1 [ZMOD 4] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
          ((Nat.card Fq : ℤ) ≡ -1 [ZMOD 4] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq - 1))) := by
  have hq4 : modEqPM 4 (Nat.card Fq) 1 := modEqPM_four_of_odd (hq ▸ hp_odd.pow)
  obtain ⟨v4, hv4⟩ := exists_isPrimitiveRoot_fq2_of_modEqPM hdeg hq4
  have hb4 := rootUnityCoeff_eq_zero_of_four hv4
  rcases hB with ⟨rfl, htr⟩ | ⟨rfl, htr⟩
  · rw [quadrinomialB1_eq_neg_reflect_pentanomialB1, ← hb4]
    exact isPermutation_mth_reflect_iff hdeg hp hk hq hQ hR hS hr hmod (by decide) hq4 hv4
      (Or.inl ⟨rfl, htr⟩) (Or.inr rfl)
  · rw [quadrinomialB2_eq_pentanomialB2_zero, ← hb4]
    exact isPermutation_mth_B2_iff hdeg hp hk hq hQ hR hS hr hmod (by decide) hq4 hv4 htr

/-- **Second small-order ($m \in \{3, 6\}$) permutation pentanomial classification**: for
$q = p^k$ ($p \neq 3$ prime, $k > 0$), $Q, R, S$ powers of $p$, $r > 0$ with
$r \equiv Q + R + S \pmod{q + 1}$, and one of the six $\pm 1$-coefficient pentanomial families
mod $3$, $X^r B(X^{q-1})$ permutes $F_{q^2}$ iff $q \equiv 1 \pmod 3$, $\gcd(r, q - 1) = 1$, and
$\gcd(Q + R - S, q + 1) = 1$. -/
theorem isPermutation_cor36th_prime_iff {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (hk : 0 < k) (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i)
    (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r)
    (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1]) {B : Fq2[X]}
    (hB : (B = pentanomialB2 Q R S 1 ∧ tripleModEqPM 3 Q R S 1 1 1) ∨
      (B = pentanomialB2 Q R S (-1) ∧ tripleModEqPM 3 Q R S 1 1 1) ∨
      (B = pentanomialB3 Q R S 1 ∧ tripleModEqPM 3 Q R S 1 (-1) 1) ∨
      (B = pentanomialB3 Q R S (-1) ∧ tripleModEqPM 3 Q R S 1 (-1) 1) ∨
      (B = pentanomialB1 Q R S 1 ∧ tripleModEqPM 3 Q R S 1 1 (-1)) ∨
      (B = pentanomialB1 Q R S (-1) ∧ tripleModEqPM 3 Q R S 1 1 (-1))) :
    (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      (Nat.card Fq : ℤ) ≡ 1 [ZMOD 3] ∧ Nat.Coprime r (Nat.card Fq - 1) ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1 := by
  let T (m : ℕ) : Prop := (Nat.card Fq : ℤ) ≡ 1 [ZMOD (m : ℕ)] ∧
    Nat.Coprime r (Nat.card Fq - 1) ∧ Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1
  have hEqv (hq_odd : Odd (Nat.card Fq)) : T 6 ↔ T 3 := by
    dsimp only [T]; rw [odd_modEq_six_iff_modEq_three hq_odd (Or.inl rfl)]
  have hB2 {ε} (hε : ε = 1 ∨ ε = -1) (htr) :=
    cor36_family_iff hdeg hp hp3 hq hQ hR hS (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) htr
      (pentanomialB2 Q R S) hEqv (fun hm hqm hv htrm ↦
        isPermutation_mth_prime_B2_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv htrm) hε
  have hB3 {ε} (hε : ε = 1 ∨ ε = -1) (htr) :=
    cor36_family_iff hdeg hp hp3 hq hQ hR hS (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) htr
      (pentanomialB3 Q R S) hEqv (fun hm hqm hv htrm ↦
        isPermutation_mth_prime_B3_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv htrm) hε
  have hB1 {ε} (hε : ε = 1 ∨ ε = -1) (htr) :=
    cor36_family_iff hdeg hp hp3 hq hQ hR hS (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) htr
      (pentanomialB1 Q R S) hEqv (fun hm hqm hv htrm ↦
        isPermutation_mth_prime_B1_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv htrm) hε
  rcases hB with ⟨rfl, htr⟩ | ⟨rfl, htr⟩ | ⟨rfl, htr⟩ | ⟨rfl, htr⟩ | ⟨rfl, htr⟩ | ⟨rfl, htr⟩
  exacts [hB2 (Or.inl rfl) htr, hB2 (Or.inr rfl) htr, hB3 (Or.inl rfl) htr, hB3 (Or.inr rfl) htr,
    hB1 (Or.inl rfl) htr, hB1 (Or.inr rfl) htr]

/-- **Second fourth-root-of-unity ($m = 4$) permutation quadrinomial classification**: for
$q = p^k$ ($p$ odd prime, $k > 0$), $Q, R, S$ powers of $p$, $r > 0$ with
$r \equiv Q + R + S \pmod{q + 1}$, and one of the three $\pm 1$-coefficient quadrinomial families
mod $4$, $X^r B(X^{q-1})$ permutes $F_{q^2}$ iff $q \equiv 1 \pmod 4$, $\gcd(r, q - 1) = 1$, and
$\gcd(Q + R - S, q + 1) = 1$. -/
theorem isPermutation_cor4th_prime_iff {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (hk : 0 < k) (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i)
    (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r)
    (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1]) {B : Fq2[X]}
    (hB : (B = quadrinomialB2 Q R S ∧ tripleModEqPM 4 Q R S 1 1 1) ∨
      (B = quadrinomialB3 Q R S ∧ tripleModEqPM 4 Q R S 1 (-1) 1) ∨
      (B = quadrinomialB1 Q R S ∧ tripleModEqPM 4 Q R S 1 1 (-1))) :
    (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      (Nat.card Fq : ℤ) ≡ 1 [ZMOD 4] ∧ Nat.Coprime r (Nat.card Fq - 1) ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1 := by
  have hq4 : modEqPM 4 (Nat.card Fq) 1 := modEqPM_four_of_odd (hq ▸ hp_odd.pow)
  obtain ⟨v4, hv4⟩ := exists_isPrimitiveRoot_fq2_of_modEqPM hdeg hq4
  have hb4 := rootUnityCoeff_eq_zero_of_four hv4
  rcases hB with ⟨rfl, htr⟩ | ⟨rfl, htr⟩ | ⟨rfl, htr⟩
  · rw [quadrinomialB2_eq_pentanomialB2_zero, ← hb4]
    exact isPermutation_mth_prime_B2_iff hdeg hp hk hq hQ hR hS hr hmod (by decide) hq4 hv4 htr
  · rw [quadrinomialB3_eq_pentanomialB3_zero, ← hb4]
    exact isPermutation_mth_prime_B3_iff hdeg hp hk hq hQ hR hS hr hmod (by decide) hq4 hv4 htr
  · rw [quadrinomialB1_eq_neg_reflect_pentanomialB1, ← hb4]
    exact isPermutation_mth_prime_reflect_iff hdeg hp hk hq hQ hR hS hr hmod (by decide) hq4 hv4
      (Or.inr (Or.inr ⟨rfl, htr⟩)) (Or.inr rfl)

/-- Sufficient conditions for $f_1(X), f_2(X) = X^r (X^{Q+R+S} - X^Q - X^R - X^S \pm 1)(X^{q-1})$
to permute $F_{q^2}$ when $p \neq 3$. -/
theorem isPermutation_pp36th_f12 {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (hk : 0 < k) (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i)
    (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r)
    (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1]) (hr_cop : Nat.Coprime r (Nat.card Fq - 1))
    {b : Fq2} (hb : b = 1 ∨ b = -1)
    (hcond : ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 3] ∧ tripleModEqPM 3 Q R S 1 1 1 ∧
        Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
      ((Nat.card Fq : ℤ) ≡ -1 [ZMOD 3] ∧ tripleModEqPM 3 Q R S 1 1 1 ∧
        Nat.Coprime (Q + R + S) (Nat.card Fq - 1)) ∨
      ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 3] ∧ tripleModEqPM 3 Q R S 1 1 (-1) ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1)) :
    (X ^ r * (pentanomialB1 Q R S b).comp (X ^ (Nat.card Fq - 1))).IsPermutation := by
  have hb_cor36 (htr) := isPermutation_cor36th_iff hdeg hp hp3 hk hq hQ hR hS hr hmod
    (hb.imp (fun h ↦ ⟨congrArg (pentanomialB1 Q R S) h, htr⟩)
      (fun h ↦ Or.inl ⟨congrArg (pentanomialB1 Q R S) h, htr⟩))
  have hb_cor36' (htr) := isPermutation_cor36th_prime_iff hdeg hp hp3 hk hq hQ hR hS hr hmod
    (Or.inr (Or.inr (Or.inr (Or.inr (hb.imp (fun h ↦ ⟨congrArg (pentanomialB1 Q R S) h, htr⟩)
      (fun h ↦ ⟨congrArg (pentanomialB1 Q R S) h, htr⟩))))))
  rcases hcond with ⟨hq1, htr, hcop⟩ | ⟨hqm1, htr, hcop⟩ | ⟨hq1, htr, hgcd⟩
  exacts [(hb_cor36 htr).mpr ⟨hr_cop, Or.inl ⟨hq1, hcop⟩⟩,
    (hb_cor36 htr).mpr ⟨hr_cop, Or.inr ⟨hqm1, hcop⟩⟩, (hb_cor36' htr).mpr ⟨hq1, hr_cop, hgcd⟩]

/-- Sufficient conditions for
$f_3(X), f_4(X) = X^r (X^{Q+R} - X^{Q+S} - X^{R+S} \pm X^S - 1)(X^{q-1})$ to permute $F_{q^2}$
when $p \neq 3$. -/
theorem isPermutation_pp36th_f34 {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (hk : 0 < k) (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i)
    (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r)
    (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1]) (hr_cop : Nat.Coprime r (Nat.card Fq - 1))
    {b : Fq2} (hb : b = 1 ∨ b = -1)
    (hcond : ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 3] ∧ tripleModEqPM 3 Q R S 1 1 (-1) ∧
        Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
      ((Nat.card Fq : ℤ) ≡ -1 [ZMOD 3] ∧ tripleModEqPM 3 Q R S 1 1 (-1) ∧
        Nat.Coprime (Q + R + S) (Nat.card Fq - 1)) ∨
      ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 3] ∧ tripleModEqPM 3 Q R S 1 1 1 ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1) ∨
      ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 3] ∧ tripleModEqPM 3 Q R S 1 (-1) 1 ∧
        Int.gcd ((Q : ℤ) - R - S) (Nat.card Fq + 1) = 1)) :
    (X ^ r * (pentanomialB2 Q R S b).comp (X ^ (Nat.card Fq - 1))).IsPermutation := by
  have hb_cor36 (htr) := isPermutation_cor36th_iff hdeg hp hp3 hk hq hQ hR hS hr hmod
    (Or.inr (Or.inr (hb.imp (fun h ↦ ⟨congrArg (pentanomialB2 Q R S) h, htr⟩)
      (fun h ↦ ⟨congrArg (pentanomialB2 Q R S) h, htr⟩))))
  rcases hcond with ⟨hq1, htr, hcop⟩ | ⟨hqm1, htr, hcop⟩ | ⟨hq1, htr, hgcd⟩ | ⟨hq1, htr, hgcd⟩
  · exact (hb_cor36 htr).mpr ⟨hr_cop, Or.inl ⟨hq1, hcop⟩⟩
  · exact (hb_cor36 htr).mpr ⟨hr_cop, Or.inr ⟨hqm1, hcop⟩⟩
  · exact (isPermutation_cor36th_prime_iff hdeg hp hp3 hk hq hQ hR hS hr hmod
      (hb.imp (fun h ↦ ⟨congrArg (pentanomialB2 Q R S) h, htr⟩)
        (fun h ↦ Or.inl ⟨congrArg (pentanomialB2 Q R S) h, htr⟩))).mpr ⟨hq1, hr_cop, hgcd⟩
  · obtain ⟨hmod', htr', hgcd'⟩ := swap_QRS_prime_cond hmod htr hgcd
    rw [← pentanomialB3_swap_eq_pentanomialB2]
    exact (isPermutation_cor36th_prime_iff hdeg hp hp3 hk hq hS hR hQ hr hmod'
      (Or.inr (Or.inr (hb.imp (fun h ↦ ⟨congrArg (pentanomialB3 S R Q) h, htr'⟩)
        (fun h ↦ Or.inl ⟨congrArg (pentanomialB3 S R Q) h, htr'⟩))))).mpr ⟨hq1, hr_cop, hgcd'⟩

/-- **Four classes of $\pm 1$-coefficient permutation pentanomials** ($m \in \{3, 6\}$): unified
sufficient conditions for `pentanomialB1 Q R S (±1)` and `pentanomialB2 Q R S (±1)` to permute
$F_{q^2}$ when $q = p^k$ with prime $p \neq 3$ and $k > 0$. -/
theorem isPermutation_pp36th {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (hk : 0 < k) (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i)
    (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r)
    (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1]) (hr_cop : Nat.Coprime r (Nat.card Fq - 1)) :
    ((((Nat.card Fq : ℤ) ≡ 1 [ZMOD 3] ∧ tripleModEqPM 3 Q R S 1 1 1 ∧
           Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
         ((Nat.card Fq : ℤ) ≡ -1 [ZMOD 3] ∧ tripleModEqPM 3 Q R S 1 1 1 ∧
           Nat.Coprime (Q + R + S) (Nat.card Fq - 1)) ∨
         ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 3] ∧ tripleModEqPM 3 Q R S 1 1 (-1) ∧
           Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1)) →
       (X ^ r * (pentanomialB1 Q R S (1 : Fq2)).comp (X ^ (Nat.card Fq - 1))).IsPermutation ∧
         (X ^ r * (pentanomialB1 Q R S (-1 : Fq2)).comp (X ^ (Nat.card Fq - 1))).IsPermutation) ∧
    ((((Nat.card Fq : ℤ) ≡ 1 [ZMOD 3] ∧ tripleModEqPM 3 Q R S 1 1 (-1) ∧
           Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
         ((Nat.card Fq : ℤ) ≡ -1 [ZMOD 3] ∧ tripleModEqPM 3 Q R S 1 1 (-1) ∧
           Nat.Coprime (Q + R + S) (Nat.card Fq - 1)) ∨
         ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 3] ∧ tripleModEqPM 3 Q R S 1 1 1 ∧
           Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1) ∨
         ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 3] ∧ tripleModEqPM 3 Q R S 1 (-1) 1 ∧
           Int.gcd ((Q : ℤ) - R - S) (Nat.card Fq + 1) = 1)) →
       (X ^ r * (pentanomialB2 Q R S (1 : Fq2)).comp (X ^ (Nat.card Fq - 1))).IsPermutation ∧
         (X ^ r * (pentanomialB2 Q R S (-1 : Fq2)).comp (X ^ (Nat.card Fq - 1))).IsPermutation) :=
  ⟨fun hcond ↦
      ⟨isPermutation_pp36th_f12 hdeg hp hp3 hk hq hQ hR hS hr hmod hr_cop (Or.inl rfl) hcond,
        isPermutation_pp36th_f12 hdeg hp hp3 hk hq hQ hR hS hr hmod hr_cop (Or.inr rfl) hcond⟩,
    fun hcond ↦
      ⟨isPermutation_pp36th_f34 hdeg hp hp3 hk hq hQ hR hS hr hmod hr_cop (Or.inl rfl) hcond,
        isPermutation_pp36th_f34 hdeg hp hp3 hk hq hQ hR hS hr hmod hr_cop (Or.inr rfl) hcond⟩⟩

/-- Sufficient conditions for $f_1(X) = X^r (X^{Q+R} + X^{Q+S} + X^{R+S} - 1)(X^{q-1})$ to permute
$F_{q^2}$ when $p$ is an odd prime. -/
theorem isPermutation_pp4th_f1 {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (hk : 0 < k) (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i)
    (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r)
    (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1]) (hr_cop : Nat.Coprime r (Nat.card Fq - 1))
    (hcond : ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 4] ∧ tripleModEqPM 4 Q R S 1 1 1 ∧
        Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
      ((Nat.card Fq : ℤ) ≡ -1 [ZMOD 4] ∧ tripleModEqPM 4 Q R S 1 1 1 ∧
        Nat.Coprime (Q + R + S) (Nat.card Fq - 1)) ∨
      ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 4] ∧ tripleModEqPM 4 Q R S 1 1 (-1) ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1)) :
    (X ^ r * (quadrinomialB1 Q R S : Fq2[X]).comp (X ^ (Nat.card Fq - 1))).IsPermutation := by
  rcases hcond with ⟨hq1, htr, hcop⟩ | ⟨hqm1, htr, hcop⟩ | ⟨hq1, htr, hgcd⟩
  exacts [(isPermutation_cor4th_iff hdeg hp hp_odd hk hq hQ hR hS hr hmod (Or.inl ⟨rfl, htr⟩)).mpr
      ⟨hr_cop, Or.inl ⟨hq1, hcop⟩⟩,
    (isPermutation_cor4th_iff hdeg hp hp_odd hk hq hQ hR hS hr hmod (Or.inl ⟨rfl, htr⟩)).mpr
      ⟨hr_cop, Or.inr ⟨hqm1, hcop⟩⟩,
    (isPermutation_cor4th_prime_iff hdeg hp hp_odd hk hq hQ hR hS hr hmod
      (Or.inr (Or.inr ⟨rfl, htr⟩))).mpr ⟨hq1, hr_cop, hgcd⟩]

/-- Sufficient conditions for $f_2(X) = X^r (X^{Q+R} - X^{Q+S} - X^{R+S} - 1)(X^{q-1})$ to permute
$F_{q^2}$ when $p$ is an odd prime. -/
theorem isPermutation_pp4th_f2 {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (hk : 0 < k) (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i)
    (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r)
    (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1]) (hr_cop : Nat.Coprime r (Nat.card Fq - 1))
    (hcond : ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 4] ∧ tripleModEqPM 4 Q R S 1 1 (-1) ∧
        Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
      ((Nat.card Fq : ℤ) ≡ -1 [ZMOD 4] ∧ tripleModEqPM 4 Q R S 1 1 (-1) ∧
        Nat.Coprime (Q + R + S) (Nat.card Fq - 1)) ∨
      ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 4] ∧ tripleModEqPM 4 Q R S 1 1 1 ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1) ∨
      ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 4] ∧ tripleModEqPM 4 Q R S 1 (-1) 1 ∧
        Int.gcd ((Q : ℤ) - R - S) (Nat.card Fq + 1) = 1)) :
    (X ^ r * (quadrinomialB2 Q R S : Fq2[X]).comp (X ^ (Nat.card Fq - 1))).IsPermutation := by
  rcases hcond with ⟨hq1, htr, hcop⟩ | ⟨hqm1, htr, hcop⟩ | ⟨hq1, htr, hgcd⟩ | ⟨hq1, htr, hgcd⟩
  · exact (isPermutation_cor4th_iff hdeg hp hp_odd hk hq hQ hR hS hr hmod
      (Or.inr ⟨rfl, htr⟩)).mpr ⟨hr_cop, Or.inl ⟨hq1, hcop⟩⟩
  · exact (isPermutation_cor4th_iff hdeg hp hp_odd hk hq hQ hR hS hr hmod
      (Or.inr ⟨rfl, htr⟩)).mpr ⟨hr_cop, Or.inr ⟨hqm1, hcop⟩⟩
  · exact (isPermutation_cor4th_prime_iff hdeg hp hp_odd hk hq hQ hR hS hr hmod
      (Or.inl ⟨rfl, htr⟩)).mpr ⟨hq1, hr_cop, hgcd⟩
  · obtain ⟨hmod', htr', hgcd'⟩ := swap_QRS_prime_cond hmod htr hgcd
    rw [← quadrinomialB3_swap_eq_quadrinomialB2]
    exact (isPermutation_cor4th_prime_iff hdeg hp hp_odd hk hq hS hR hQ hr hmod'
      (Or.inr (Or.inl ⟨rfl, htr'⟩))).mpr ⟨hq1, hr_cop, hgcd'⟩

/-- **Two classes of $\pm 1$-coefficient permutation quadrinomials** ($m = 4$): unified sufficient
conditions for `quadrinomialB1 Q R S` and `quadrinomialB2 Q R S` to permute $F_{q^2}$ when
$q = p^k$ with odd prime $p$ and $k > 0$. -/
theorem isPermutation_pp4th {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (hk : 0 < k) (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i)
    (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r)
    (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1]) (hr_cop : Nat.Coprime r (Nat.card Fq - 1)) :
    ((((Nat.card Fq : ℤ) ≡ 1 [ZMOD 4] ∧ tripleModEqPM 4 Q R S 1 1 1 ∧
           Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
         ((Nat.card Fq : ℤ) ≡ -1 [ZMOD 4] ∧ tripleModEqPM 4 Q R S 1 1 1 ∧
           Nat.Coprime (Q + R + S) (Nat.card Fq - 1)) ∨
         ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 4] ∧ tripleModEqPM 4 Q R S 1 1 (-1) ∧
           Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1)) →
       (X ^ r * (quadrinomialB1 Q R S : Fq2[X]).comp (X ^ (Nat.card Fq - 1))).IsPermutation) ∧
    ((((Nat.card Fq : ℤ) ≡ 1 [ZMOD 4] ∧ tripleModEqPM 4 Q R S 1 1 (-1) ∧
           Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
         ((Nat.card Fq : ℤ) ≡ -1 [ZMOD 4] ∧ tripleModEqPM 4 Q R S 1 1 (-1) ∧
           Nat.Coprime (Q + R + S) (Nat.card Fq - 1)) ∨
         ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 4] ∧ tripleModEqPM 4 Q R S 1 1 1 ∧
           Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1) ∨
         ((Nat.card Fq : ℤ) ≡ 1 [ZMOD 4] ∧ tripleModEqPM 4 Q R S 1 (-1) 1 ∧
           Int.gcd ((Q : ℤ) - R - S) (Nat.card Fq + 1) = 1)) →
       (X ^ r * (quadrinomialB2 Q R S : Fq2[X]).comp (X ^ (Nat.card Fq - 1))).IsPermutation) :=
  ⟨isPermutation_pp4th_f1 hdeg hp hp_odd hk hq hQ hR hS hr hmod hr_cop,
    isPermutation_pp4th_f2 hdeg hp hp_odd hk hq hQ hR hS hr hmod hr_cop⟩

end SmallOrderCorollaries

/-! ### 3. Exact Support Cardinalities and Equal-Up-To-Sign Coefficients -/

section SupportExactnessAndCoeffs

private lemma two_mul_le_of_pow_ne {p a b : ℕ} (hp : 2 ≤ p) (hne : p ^ a ≠ p ^ b) :
    2 * p ^ a ≤ p ^ b ∨ 2 * p ^ b ≤ p ^ a := by
  rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (h ▸ rfl) : a ≠ b) with hlt | hgt
  · refine Or.inl (le_trans ?_ (Nat.pow_le_pow_right (by omega) hlt))
    rw [pow_succ]; nlinarith [Nat.one_le_pow a p (by omega)]
  · refine Or.inr (le_trans ?_ (Nat.pow_le_pow_right (by omega) hgt))
    rw [pow_succ]; nlinarith [Nat.one_le_pow b p (by omega)]

/-- If $p \ge 2$ and $Q, R, S$ are pairwise distinct powers of $p$, then all eight subset sums
$Q + R + S, Q + R, Q + S, R + S, Q, R, S, 0$ are pairwise distinct. -/
theorem nodup_subset_sums_of_prime_pow {p Q R S : ℕ} (hp : 2 ≤ p)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S) :
    [Q + R + S, Q + R, Q + S, R + S, Q, R, S, 0].Nodup := by
  rcases hQ with ⟨i, rfl⟩; rcases hR with ⟨j, rfl⟩; rcases hS with ⟨l, rfl⟩
  have := Nat.one_le_pow i p (by omega); have := Nat.one_le_pow j p (by omega)
  have := Nat.one_le_pow l p (by omega)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
    and_true, or_false, not_or]
  rcases two_mul_le_of_pow_ne hp hQR with _ | _ <;>
    rcases two_mul_le_of_pow_ne hp hQS with _ | _ <;>
    rcases two_mul_le_of_pow_ne hp hRS with _ | _ <;> omega

private lemma nodup_sublists_eight {Q R S : ℕ}
    (hnodup : [Q + R + S, Q + R, Q + S, R + S, Q, R, S, 0].Nodup) :
    [Q + R + S, Q, R, S, 0].Nodup ∧ [Q + R, Q + S, R + S, S, 0].Nodup ∧
      [R + S, Q + R, Q + S, Q, 0].Nodup ∧ [Q + R, Q + S, R + S, 0].Nodup ∧
      [R + S, Q + R, Q + S, 0].Nodup ∧ [Q + R + S, Q, R, S].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
    and_true, or_false, not_or] at hnodup ⊢
  omega

private noncomputable def monomialListSum {K : Type*} [Ring K] (l : List (K × ℕ)) : K[X] :=
  (l.map fun (p : K × ℕ) ↦ C p.1 * X ^ p.2).sum

private lemma support_and_coeffs_monomial_list {K : Type*} [Ring K] [Nontrivial K] :
    ∀ {l : List (K × ℕ)}, (l.map Prod.snd).Nodup → (∀ p ∈ l, p.1 = 1 ∨ p.1 = -1) →
      (monomialListSum l).support = (l.map Prod.snd).toFinset ∧
        ∀ d ∈ (monomialListSum l).support,
          (monomialListSum l).coeff d = 1 ∨ (monomialListSum l).coeff d = -1
  | [], _, _ => by simp [monomialListSum]
  | (c, e) :: tl, hnodup, hpm => by
    classical
    rw [List.map_cons, List.nodup_cons] at hnodup; obtain ⟨he_not, htl_nodup⟩ := hnodup
    have hce : c = 1 ∨ c = -1 := hpm (c, e) (List.mem_cons_self ..)
    have hc : c ≠ 0 := by rcases hce with rfl | rfl; exacts [one_ne_zero, by simp]
    obtain ⟨hsupp_tl, hcoeff_tl⟩ :=
      support_and_coeffs_monomial_list htl_nodup fun p hp ↦ hpm p (List.mem_cons_of_mem _ hp)
    set Q_tl : K[X] := monomialListSum tl
    have hQ_e : Q_tl.coeff e = 0 := Polynomial.notMem_support_iff.mp (by
      rw [hsupp_tl, List.mem_toFinset]; exact he_not)
    have hsupp : (C c * X ^ e + Q_tl).support = insert e Q_tl.support := by
      ext d; simp only [Polynomial.mem_support_iff, Finset.mem_insert, coeff_add, coeff_C_mul,
        coeff_X_pow]
      by_cases hde : d = e; · subst hde; simp [hQ_e, hc]
      · simp [hde]
    have hcons : monomialListSum ((c, e) :: tl) = C c * X ^ e + Q_tl := by
      simp [monomialListSum, Q_tl]
    rw [hcons, List.map_cons, List.toFinset_cons]
    refine ⟨hsupp.trans (by rw [hsupp_tl]), fun d hd ↦ ?_⟩
    rw [hsupp, Finset.mem_insert] at hd; rw [coeff_add, coeff_C_mul, coeff_X_pow]
    rcases hd with rfl | hd_tl
    · simp [hQ_e, hce]
    · simp [show d ≠ e from fun h ↦ he_not (List.mem_toFinset.mp (hsupp_tl ▸ h ▸ hd_tl)),
        hcoeff_tl d hd_tl]

private lemma card_and_coeffs_of_monomial_list {K : Type*} [Ring K] [Nontrivial K] {P : K[X]}
    (l : List (K × ℕ)) (hnodup : (l.map Prod.snd).Nodup) (hpm : ∀ p ∈ l, p.1 = 1 ∨ p.1 = -1)
    (hP : P = monomialListSum l) :
    P.support.card = l.length ∧ ∀ d ∈ P.support, P.coeff d = 1 ∨ P.coeff d = -1 := by
  classical
  obtain ⟨hsupp, hcoeff⟩ := support_and_coeffs_monomial_list hnodup hpm
  rw [hP]; exact ⟨by rw [hsupp, List.toFinset_card_of_nodup hnodup, List.length_map], hcoeff⟩

/-- When all eight subset sums are distinct and $b \in \{1, -1\}$ over a nontrivial ring,
`pentanomialB1 Q R S b` has exactly $5$ nonzero terms and every nonzero coefficient is $\pm 1$. -/
theorem support_card_and_coeffs_pentanomialB1 {K : Type*} [Ring K] [Nontrivial K] {Q R S : ℕ}
    (hnodup : [Q + R + S, Q + R, Q + S, R + S, Q, R, S, 0].Nodup) {b : K}
    (hb : b = 1 ∨ b = -1) :
    (pentanomialB1 Q R S b).support.card = 5 ∧ ∀ d ∈ (pentanomialB1 Q R S b).support,
      (pentanomialB1 Q R S b).coeff d = 1 ∨ (pentanomialB1 Q R S b).coeff d = -1 :=
  card_and_coeffs_of_monomial_list [(1, Q + R + S), (-1, Q), (-1, R), (-1, S), (b, 0)]
    (nodup_sublists_eight hnodup).1 (by simp [hb])
    (by simp [monomialListSum, pentanomialB1_def, sub_eq_add_neg, add_assoc])

/-- When all eight subset sums are distinct and $b \in \{1, -1\}$ over a nontrivial ring,
`pentanomialB2 Q R S b` has exactly $5$ nonzero terms and every nonzero coefficient is $\pm 1$. -/
theorem support_card_and_coeffs_pentanomialB2 {K : Type*} [Ring K] [Nontrivial K] {Q R S : ℕ}
    (hnodup : [Q + R + S, Q + R, Q + S, R + S, Q, R, S, 0].Nodup) {b : K}
    (hb : b = 1 ∨ b = -1) :
    (pentanomialB2 Q R S b).support.card = 5 ∧ ∀ d ∈ (pentanomialB2 Q R S b).support,
      (pentanomialB2 Q R S b).coeff d = 1 ∨ (pentanomialB2 Q R S b).coeff d = -1 :=
  card_and_coeffs_of_monomial_list [(1, Q + R), (-1, Q + S), (-1, R + S), (b, S), (-1, 0)]
    (nodup_sublists_eight hnodup).2.1 (by simp [hb])
    (by simp [monomialListSum, pentanomialB2_def, sub_eq_add_neg, add_assoc])

/-- When all eight subset sums are distinct and $b \in \{1, -1\}$ over a nontrivial ring,
`pentanomialB3 Q R S b` has exactly $5$ nonzero terms and every nonzero coefficient is $\pm 1$. -/
theorem support_card_and_coeffs_pentanomialB3 {K : Type*} [Ring K] [Nontrivial K] {Q R S : ℕ}
    (hnodup : [Q + R + S, Q + R, Q + S, R + S, Q, R, S, 0].Nodup) {b : K}
    (hb : b = 1 ∨ b = -1) :
    (pentanomialB3 Q R S b).support.card = 5 ∧ ∀ d ∈ (pentanomialB3 Q R S b).support,
      (pentanomialB3 Q R S b).coeff d = 1 ∨ (pentanomialB3 Q R S b).coeff d = -1 :=
  card_and_coeffs_of_monomial_list [(1, R + S), (-1, Q + R), (-1, Q + S), (b, Q), (-1, 0)]
    (nodup_sublists_eight hnodup).2.2.1 (by simp [hb])
    (by simp [monomialListSum, pentanomialB3_def, sub_eq_add_neg, add_assoc])

/-- When all eight subset sums are distinct over a nontrivial ring, `quadrinomialB1 Q R S` has
exactly $4$ nonzero terms and every nonzero coefficient is $\pm 1$. -/
theorem support_card_and_coeffs_quadrinomialB1 {K : Type*} [Ring K] [Nontrivial K] {Q R S : ℕ}
    (hnodup : [Q + R + S, Q + R, Q + S, R + S, Q, R, S, 0].Nodup) :
    (quadrinomialB1 Q R S : K[X]).support.card = 4 ∧ ∀ d ∈ (quadrinomialB1 Q R S : K[X]).support,
      (quadrinomialB1 Q R S : K[X]).coeff d = 1 ∨ (quadrinomialB1 Q R S : K[X]).coeff d = -1 :=
  card_and_coeffs_of_monomial_list [(1, Q + R), (1, Q + S), (1, R + S), (-1, 0)]
    (nodup_sublists_eight hnodup).2.2.2.1 (by simp)
    (by simp [monomialListSum, quadrinomialB1_def, sub_eq_add_neg, add_assoc])

/-- When all eight subset sums are distinct over a nontrivial ring, `quadrinomialB2 Q R S` has
exactly $4$ nonzero terms and every nonzero coefficient is $\pm 1$. -/
theorem support_card_and_coeffs_quadrinomialB2 {K : Type*} [Ring K] [Nontrivial K] {Q R S : ℕ}
    (hnodup : [Q + R + S, Q + R, Q + S, R + S, Q, R, S, 0].Nodup) :
    (quadrinomialB2 Q R S : K[X]).support.card = 4 ∧ ∀ d ∈ (quadrinomialB2 Q R S : K[X]).support,
      (quadrinomialB2 Q R S : K[X]).coeff d = 1 ∨ (quadrinomialB2 Q R S : K[X]).coeff d = -1 :=
  card_and_coeffs_of_monomial_list [(1, Q + R), (-1, Q + S), (-1, R + S), (-1, 0)]
    (nodup_sublists_eight hnodup).2.2.2.1 (by simp)
    (by simp [monomialListSum, quadrinomialB2_def, sub_eq_add_neg, add_assoc])

/-- When all eight subset sums are distinct over a nontrivial ring, `quadrinomialB3 Q R S` has
exactly $4$ nonzero terms and every nonzero coefficient is $\pm 1$. -/
theorem support_card_and_coeffs_quadrinomialB3 {K : Type*} [Ring K] [Nontrivial K] {Q R S : ℕ}
    (hnodup : [Q + R + S, Q + R, Q + S, R + S, Q, R, S, 0].Nodup) :
    (quadrinomialB3 Q R S : K[X]).support.card = 4 ∧ ∀ d ∈ (quadrinomialB3 Q R S : K[X]).support,
      (quadrinomialB3 Q R S : K[X]).coeff d = 1 ∨ (quadrinomialB3 Q R S : K[X]).coeff d = -1 :=
  card_and_coeffs_of_monomial_list [(1, R + S), (-1, Q + R), (-1, Q + S), (-1, 0)]
    (nodup_sublists_eight hnodup).2.2.2.2.1 (by simp)
    (by simp [monomialListSum, quadrinomialB3_def, sub_eq_add_neg, add_assoc])

private def hasPMOneCoeffs {K : Type*} [Ring K] (P : K[X]) : Prop :=
  P ≠ 0 ∧ ∀ d ∈ P.support, P.coeff d = 1 ∨ P.coeff d = -1

private lemma hasPMOneCoeffs_of_card_pos {K : Type*} [Ring K] {P : K[X]} {n : ℕ} (hn : n ≠ 0)
    (h : P.support.card = n ∧ ∀ d ∈ P.support, P.coeff d = 1 ∨ P.coeff d = -1) :
    hasPMOneCoeffs P := ⟨by rintro rfl; simp [hn.symm] at h, h.2⟩

private lemma coeffs_pentanomial_zero_pm_one {K : Type*} [Ring K] [Nontrivial K] {Q R S : ℕ}
    (hnodup : [Q + R + S, Q + R, Q + S, R + S, Q, R, S, 0].Nodup) {b : K}
    (hb : b = 0 ∨ b = 1 ∨ b = -1) :
    hasPMOneCoeffs (pentanomialB1 Q R S b) ∧ hasPMOneCoeffs (pentanomialB2 Q R S b) ∧
      hasPMOneCoeffs (pentanomialB3 Q R S b) := by
  rcases hb with rfl | hb'
  · have hB1 := card_and_coeffs_of_monomial_list (P := pentanomialB1 Q R S (0 : K))
      [(1, Q + R + S), (-1, Q), (-1, R), (-1, S)] (nodup_sublists_eight hnodup).2.2.2.2.2 (by simp)
      (by simp [monomialListSum, pentanomialB1_def, sub_eq_add_neg, add_assoc])
    rw [← quadrinomialB2_eq_pentanomialB2_zero, ← quadrinomialB3_eq_pentanomialB3_zero]
    exact ⟨hasPMOneCoeffs_of_card_pos (Nat.succ_ne_zero _) hB1,
      hasPMOneCoeffs_of_card_pos (Nat.succ_ne_zero _)
        (support_card_and_coeffs_quadrinomialB2 hnodup),
      hasPMOneCoeffs_of_card_pos (Nat.succ_ne_zero _)
        (support_card_and_coeffs_quadrinomialB3 hnodup)⟩
  · exact ⟨hasPMOneCoeffs_of_card_pos (Nat.succ_ne_zero _)
        (support_card_and_coeffs_pentanomialB1 hnodup hb'),
      hasPMOneCoeffs_of_card_pos (Nat.succ_ne_zero _)
        (support_card_and_coeffs_pentanomialB2 hnodup hb'),
      hasPMOneCoeffs_of_card_pos (Nat.succ_ne_zero _)
        (support_card_and_coeffs_pentanomialB3 hnodup hb')⟩

private lemma coeffs_reflect_pm {K : Type*} [Ring K] {P : K[X]} {c : K} (N : ℕ)
    (hP : ∀ d ∈ P.support, P.coeff d = c ∨ P.coeff d = -c) :
    ∀ d ∈ (P.reflect N).support, (P.reflect N).coeff d = c ∨ (P.reflect N).coeff d = -c :=
  fun d hd ↦ coeff_reflect N P d ▸ hP _ (Polynomial.mem_support_iff.mpr
    (by simpa only [coeff_reflect] using Polynomial.mem_support_iff.mp hd))

private lemma hasPMOneCoeffs_reflect {K : Type*} [Ring K] {P : K[X]} (N : ℕ)
    (hpm : hasPMOneCoeffs P) : hasPMOneCoeffs (P.reflect N) :=
  ⟨fun h0 ↦ hpm.1 (by
      have hcard := support_card_reflect P N
      rw [h0, support_zero, Finset.card_empty, eq_comm, Finset.card_eq_zero,
        support_eq_empty] at hcard
      exact hcard),
    coeffs_reflect_pm N hpm.2⟩

private lemma hasPMOneCoeffs_neg_mul {K : Type*} [Ring K] {P : K[X]} (hP : hasPMOneCoeffs P) :
    hasPMOneCoeffs (C (-1 : K) * P) :=
  ⟨fun h0 ↦ hP.1 (by simpa [← mul_assoc] using congrArg (C (-1 : K) * ·) h0), fun d hd ↦ by
    have hdP := Polynomial.mem_support_iff.mpr fun h0 ↦
      Polynomial.mem_support_iff.mp hd (by rw [coeff_C_mul, h0, mul_zero])
    rw [coeff_C_mul]; rcases hP.2 d hdP with h | h <;> rw [h] <;> simp⟩

private lemma exists_scale_pm_of_eq_C_inv_mul {K : Type*} [Field K] {P D : K[X]} {c : K}
    (heq : P = C c⁻¹ * D) (N : ℕ) (hP : hasPMOneCoeffs P) :
    ∃ c₀ : K, c₀ ≠ 0 ∧ (∀ d ∈ D.support, D.coeff d = c₀ ∨ D.coeff d = -c₀) ∧
      (∀ d ∈ (D.reflect N).support, (D.reflect N).coeff d = c₀ ∨ (D.reflect N).coeff d = -c₀) := by
  have hc : c ≠ 0 := fun hc0 ↦ hP.1 (by simp [heq, hc0])
  have hD : D = C c * P := by rw [heq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  have hD_pm : ∀ d ∈ D.support, D.coeff d = c ∨ D.coeff d = -c := fun d hd ↦ by
    have hdP := Polynomial.mem_support_iff.mpr fun h0 ↦
      Polynomial.mem_support_iff.mp hd (by rw [hD, coeff_C_mul, h0, mul_zero])
    rw [hD, coeff_C_mul]; rcases hP.2 d hdP with h | h <;> rw [h] <;> simp
  exact ⟨c, hc, hD_pm, coeffs_reflect_pm N hD_pm⟩

private lemma eightTermDPlus_swap_QR_local {K : Type*} [CommRing K] (Q R S : ℕ) (v : K) :
    eightTermDPlus Q R S v = eightTermDPlus R Q S v := by
  rw [eightTermDPlus_def, eightTermDPlus_def, add_comm Q R]; ring

private lemma eightTermDPlus_swap_RS_local {K : Type*} [CommRing K] (Q R S : ℕ) (v : K) :
    eightTermDPlus Q R S v = eightTermDPlus Q S R v := by
  rw [eightTermDPlus_def, eightTermDPlus_def, show Q + R + S = Q + S + R by omega, add_comm R S]
  ring

private lemma eightTermDMinus_swap_QR_local {K : Type*} [CommRing K] (Q R S : ℕ) (v : K) :
    eightTermDMinus Q R S v = eightTermDMinus R Q S v := by
  rw [eightTermDMinus_def, eightTermDMinus_def, add_comm Q R]; ring

/-- When $p \ge 2$, $Q, R, S$ are pairwise distinct powers of $p$, $m \in \{3, 4, 6\}$, $v$ is a
primitive $m$-th root of unity, and $Q, R, S \equiv \pm 1 \pmod m$, all nonzero coefficients of
`eightTermDPlus Q R S v` and its degree-$(Q + R + S)$ reflection are equal up to sign. -/
theorem coeffs_eightTermDPlus_eq_pm_of_small_order {K : Type*} [Field K] {p Q R S m : ℕ} {v : K}
    (hp : 2 ≤ p) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S) (hm : m = 3 ∨ m = 4 ∨ m = 6)
    (hv : IsPrimitiveRoot v m) (hcQ : modEqPM m Q 1) (hcR : modEqPM m R 1)
    (hcS : modEqPM m S 1) :
    ∃ c : K, c ≠ 0 ∧ (∀ d ∈ (eightTermDPlus Q R S v).support,
        (eightTermDPlus Q R S v).coeff d = c ∨ (eightTermDPlus Q R S v).coeff d = -c) ∧
      (∀ d ∈ ((eightTermDPlus Q R S v).reflect (Q + R + S)).support,
        ((eightTermDPlus Q R S v).reflect (Q + R + S)).coeff d = c ∨
          ((eightTermDPlus Q R S v).reflect (Q + R + S)).coeff d = -c) := by
  have hm3 : 3 ≤ m := by rcases hm with rfl | rfl | rfl <;> decide
  have hb := (rootUnityCoeff_mem_zero_one_neg_one_iff hv hm3).mpr hm
  have h11m1 {a b s : ℕ} (hn : [a + b + s, a + b, a + s, b + s, a, b, s, 0].Nodup)
      (hca : (a : ℤ) ≡ 1 [ZMOD m]) (hcb : (b : ℤ) ≡ 1 [ZMOD m]) (hcs : (s : ℤ) ≡ -1 [ZMOD m]) :=
    exists_scale_pm_of_eq_C_inv_mul
      (pentanomialB2_eq_eightTermDPlus_of_one_one_neg_one hm3 hv hca hcb hcs) (a + b + s)
      (coeffs_pentanomial_zero_pm_one hn hb).2.1
  have hm1m11 {a b s : ℕ} (hn : [a + b + s, a + b, a + s, b + s, a, b, s, 0].Nodup)
      (hca : (a : ℤ) ≡ -1 [ZMOD m]) (hcb : (b : ℤ) ≡ -1 [ZMOD m]) (hcs : (s : ℤ) ≡ 1 [ZMOD m]) :=
    exists_scale_pm_of_eq_C_inv_mul
      (neg_reflect_pentanomialB2_eq_eightTermDPlus_of_neg_one_neg_one_one hm3 hv hca hcb hcs)
      (a + b + s) (hasPMOneCoeffs_neg_mul (hasPMOneCoeffs_reflect (a + b + s)
        (coeffs_pentanomial_zero_pm_one hn hb).2.1))
  have hnod := nodup_subset_sums_of_prime_pow hp hQ hR hS hQR hQS hRS
  have hnod_QSR := nodup_subset_sums_of_prime_pow hp hQ hS hR hQS hQR hRS.symm
  have hnod_RSQ := nodup_subset_sums_of_prime_pow hp hR hS hQ hRS hQR.symm hQS.symm
  rcases (modEqPM_iff m Q 1).mp hcQ with hQ1 | hQm1 <;>
    rcases (modEqPM_iff m R 1).mp hcR with hR1 | hRm1 <;>
    rcases (modEqPM_iff m S 1).mp hcS with hS1 | hSm1
  · exact exists_scale_pm_of_eq_C_inv_mul
      (pentanomialB1_eq_eightTermDPlus_of_one_one_one hm3 hv hQ1 hR1 hS1) (Q + R + S)
      (coeffs_pentanomial_zero_pm_one hnod hb).1
  · exact h11m1 hnod hQ1 hR1 hSm1
  · rw [eightTermDPlus_swap_RS_local, show Q + R + S = Q + S + R by omega]
    exact h11m1 hnod_QSR hQ1 hS1 hRm1
  · rw [eightTermDPlus_swap_QR_local, eightTermDPlus_swap_RS_local,
      show Q + R + S = R + S + Q by omega]
    exact hm1m11 hnod_RSQ hRm1 hSm1 hQ1
  · rw [eightTermDPlus_swap_QR_local, eightTermDPlus_swap_RS_local,
      show Q + R + S = R + S + Q by omega]
    exact h11m1 hnod_RSQ hR1 hS1 hQm1
  · rw [eightTermDPlus_swap_RS_local, show Q + R + S = Q + S + R by omega]
    exact hm1m11 hnod_QSR hQm1 hSm1 hR1
  · exact hm1m11 hnod hQm1 hRm1 hS1
  · exact exists_scale_pm_of_eq_C_inv_mul
      (reflect_pentanomialB1_eq_eightTermDPlus_of_neg_one hm3 hv hQm1 hRm1 hSm1) (Q + R + S)
      (hasPMOneCoeffs_reflect (Q + R + S) (coeffs_pentanomial_zero_pm_one hnod hb).1)

/-- When $p \ge 2$, $Q, R, S$ are pairwise distinct powers of $p$, $m \in \{3, 4, 6\}$, $v$ is a
primitive $m$-th root of unity, and $Q, R, S \equiv \pm 1 \pmod m$, all nonzero coefficients of
`eightTermDMinus Q R S v` and its degree-$(Q + R + S)$ reflection are equal up to sign. -/
theorem coeffs_eightTermDMinus_eq_pm_of_small_order {K : Type*} [Field K] {p Q R S m : ℕ} {v : K}
    (hp : 2 ≤ p) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S) (hm : m = 3 ∨ m = 4 ∨ m = 6)
    (hv : IsPrimitiveRoot v m) (hcQ : modEqPM m Q 1) (hcR : modEqPM m R 1)
    (hcS : modEqPM m S 1) :
    ∃ c : K, c ≠ 0 ∧ (∀ d ∈ (eightTermDMinus Q R S v).support,
        (eightTermDMinus Q R S v).coeff d = c ∨ (eightTermDMinus Q R S v).coeff d = -c) ∧
      (∀ d ∈ ((eightTermDMinus Q R S v).reflect (Q + R + S)).support,
        ((eightTermDMinus Q R S v).reflect (Q + R + S)).coeff d = c ∨
          ((eightTermDMinus Q R S v).reflect (Q + R + S)).coeff d = -c) := by
  have hm3 : 3 ≤ m := by rcases hm with rfl | rfl | rfl <;> decide
  have hb := (rootUnityCoeff_mem_zero_one_neg_one_iff hv hm3).mpr hm
  have h1m11 {a b s : ℕ} (hn : [a + b + s, a + b, a + s, b + s, a, b, s, 0].Nodup)
      (hca : (a : ℤ) ≡ 1 [ZMOD m]) (hcb : (b : ℤ) ≡ -1 [ZMOD m]) (hcs : (s : ℤ) ≡ 1 [ZMOD m]) :=
    exists_scale_pm_of_eq_C_inv_mul
      (reflect_pentanomialB3_eq_eightTermDMinus_of_one_neg_one_one hm3 hv hca hcb hcs) (a + b + s)
      (hasPMOneCoeffs_reflect (a + b + s) (coeffs_pentanomial_zero_pm_one hn hb).2.2)
  have hm11m1 {a b s : ℕ} (hn : [a + b + s, a + b, a + s, b + s, a, b, s, 0].Nodup)
      (hca : (a : ℤ) ≡ -1 [ZMOD m]) (hcb : (b : ℤ) ≡ 1 [ZMOD m]) (hcs : (s : ℤ) ≡ -1 [ZMOD m]) :=
    exists_scale_pm_of_eq_C_inv_mul
      (pentanomialB3_eq_eightTermDMinus_of_neg_one_one_neg_one hm3 hv hca hcb hcs) (a + b + s)
      (coeffs_pentanomial_zero_pm_one hn hb).2.2
  have hnod := nodup_subset_sums_of_prime_pow hp hQ hR hS hQR hQS hRS
  have hnod_RQS := nodup_subset_sums_of_prime_pow hp hR hQ hS hQR.symm hRS hQS
  rcases (modEqPM_iff m Q 1).mp hcQ with hQ1 | hQm1 <;>
    rcases (modEqPM_iff m R 1).mp hcR with hR1 | hRm1 <;>
    rcases (modEqPM_iff m S 1).mp hcS with hS1 | hSm1
  · exact exists_scale_pm_of_eq_C_inv_mul
      (pentanomialB2_eq_eightTermDMinus_of_one_one_one hm3 hv hQ1 hR1 hS1) (Q + R + S)
      (coeffs_pentanomial_zero_pm_one hnod hb).2.1
  · exact exists_scale_pm_of_eq_C_inv_mul
      (pentanomialB1_eq_eightTermDMinus_of_one_one_neg_one hm3 hv hQ1 hR1 hSm1) (Q + R + S)
      (coeffs_pentanomial_zero_pm_one hnod hb).1
  · exact h1m11 hnod hQ1 hRm1 hS1
  · rw [eightTermDMinus_swap_QR_local, show Q + R + S = R + Q + S by omega]
    exact hm11m1 hnod_RQS hRm1 hQ1 hSm1
  · rw [eightTermDMinus_swap_QR_local, show Q + R + S = R + Q + S by omega]
    exact h1m11 hnod_RQS hR1 hQm1 hS1
  · exact hm11m1 hnod hQm1 hR1 hSm1
  · exact exists_scale_pm_of_eq_C_inv_mul
      (neg_reflect_pentanomialB1_eq_eightTermDMinus_of_neg_one_neg_one_one hm3 hv hQm1 hRm1 hS1)
      (Q + R + S) (hasPMOneCoeffs_neg_mul (hasPMOneCoeffs_reflect (Q + R + S)
        (coeffs_pentanomial_zero_pm_one hnod hb).1))
  · exact exists_scale_pm_of_eq_C_inv_mul
      (reflect_pentanomialB2_eq_eightTermDMinus_of_neg_one hm3 hv hQm1 hRm1 hSm1) (Q + R + S)
      (hasPMOneCoeffs_reflect (Q + R + S) (coeffs_pentanomial_zero_pm_one hnod hb).2.1)

end SupportExactnessAndCoeffs

/-! ### 4. Concrete Finite-Field Non-Vacuity Witnesses (`GaloisField`) -/

section ConcreteNonVacuityWitnesses

/-- Concrete $m = 4$ non-vacuity witness over $\mathbb{F}_{25} = \mathrm{GaloisField}\, 5\, 2$
($q = 5 \equiv 1 \pmod 4$, $(Q, R, S) = (1, 5, 25)$, $r = 31$): `quadrinomialB1 1 5 25` and
`quadrinomialB2 1 5 25` have $4$ nonzero terms and induce permutation quadrinomials on
$\mathbb{F}_{25}$. -/
theorem isPermutation_quadrinomials_gf25_witness :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    (X ^ 31 * (quadrinomialB1 1 5 25 : (GaloisField 5 2)[X]).comp (X ^ 4)).IsPermutation ∧
      (X ^ 31 * (quadrinomialB2 1 5 25 : (GaloisField 5 2)[X]).comp (X ^ 4)).IsPermutation ∧
      (quadrinomialB1 1 5 25 : (GaloisField 5 2)[X]).support.card = 4 ∧
      (quadrinomialB2 1 5 25 : (GaloisField 5 2)[X]).support.card = 4 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hq : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
  have htr : tripleModEqPM 4 1 5 25 1 1 1 := (tripleModEqPM_iff 4 1 5 25 1 1 1).mpr
    (Or.inl ⟨by decide, by decide, by decide⟩)
  have hpp := isPermutation_pp4th (GaloisField.finrank 5 (by decide : (2 : ℕ) ≠ 0))
    (p := 5) (k := 1) (Q := 1) (R := 5) (S := 25) (r := 31) (by decide) ⟨2, rfl⟩ (by decide)
    (by rw [hq, pow_one]) ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ (by decide) (by rw [hq]) (by rw [hq]; decide)
  have h1 := hpp.1 (Or.inl ⟨by rw [hq]; decide, htr, by rw [hq]; decide⟩)
  have h2 := hpp.2 (Or.inr (Or.inr (Or.inl ⟨by rw [hq]; decide, htr, by rw [hq]; decide⟩)))
  rw [hq] at h1 h2
  have hnod := nodup_subset_sums_of_prime_pow (p := 5) (by decide) ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩
    (by decide : 1 ≠ 5) (by decide : 1 ≠ 25) (by decide : 5 ≠ 25)
  exact ⟨h1, h2, (support_card_and_coeffs_quadrinomialB1 hnod).1,
    (support_card_and_coeffs_quadrinomialB2 hnod).1⟩

/-- Concrete $m \in \{3, 6\}$ non-vacuity witness in the $q \equiv -1 \pmod 3$ branch over
$\mathbb{F}_{25} = \mathrm{GaloisField}\, 5\, 2$ ($q = 5$, $(Q, R, S) = (1, 25, 5)$, $r = 31$):
`pentanomialB2 1 25 5 (±1)` have $5$ nonzero terms and induce permutation pentanomials on
$\mathbb{F}_{25}$. -/
theorem isPermutation_pentanomials_gf25_witness :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    (X ^ 31 * (pentanomialB2 1 25 5 (1 : GaloisField 5 2)).comp (X ^ 4)).IsPermutation ∧
      (X ^ 31 * (pentanomialB2 1 25 5 (-1 : GaloisField 5 2)).comp (X ^ 4)).IsPermutation ∧
      (pentanomialB2 1 25 5 (1 : GaloisField 5 2)).support.card = 5 ∧
      (pentanomialB2 1 25 5 (-1 : GaloisField 5 2)).support.card = 5 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hq : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
  have htr : tripleModEqPM 3 1 25 5 1 1 (-1) := (tripleModEqPM_iff 3 1 25 5 1 1 (-1)).mpr
    (Or.inl ⟨by decide, by decide, by decide⟩)
  have hpp := isPermutation_pp36th (GaloisField.finrank 5 (by decide : (2 : ℕ) ≠ 0))
    (p := 5) (k := 1) (Q := 1) (R := 25) (S := 5) (r := 31) (by decide) (by decide) (by decide)
    (by rw [hq, pow_one]) ⟨0, rfl⟩ ⟨2, rfl⟩ ⟨1, rfl⟩ (by decide) (by rw [hq]) (by rw [hq]; decide)
  have hperm := hpp.2 (Or.inr (Or.inl ⟨by rw [hq]; decide, htr, by rw [hq]; decide⟩))
  rw [hq] at hperm
  have hnod := nodup_subset_sums_of_prime_pow (p := 5) (by decide) ⟨0, rfl⟩ ⟨2, rfl⟩ ⟨1, rfl⟩
    (by decide : 1 ≠ 25) (by decide : 1 ≠ 5) (by decide : 25 ≠ 5)
  exact ⟨hperm.1, hperm.2, (support_card_and_coeffs_pentanomialB2 hnod (Or.inl rfl)).1,
    (support_card_and_coeffs_pentanomialB2 hnod (Or.inr rfl)).1⟩

/-- Concrete $m \in \{3, 6\}$ non-vacuity witness in the $q \equiv 1 \pmod 3$ branch over
$\mathbb{F}_{49} = \mathrm{GaloisField}\, 7\, 2$ ($q = 7$, $(Q, R, S) = (1, 7, 49)$, $r = 65$):
`pentanomialB1 1 7 49 (±1)` and `pentanomialB2 1 7 49 1` have $5$ nonzero terms and induce
permutation pentanomials on $\mathbb{F}_{49}$. -/
theorem isPermutation_pentanomials_gf49_witness :
    have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    (X ^ 65 * (pentanomialB1 1 7 49 (1 : GaloisField 7 2)).comp (X ^ 6)).IsPermutation ∧
      (X ^ 65 * (pentanomialB1 1 7 49 (-1 : GaloisField 7 2)).comp (X ^ 6)).IsPermutation ∧
      (X ^ 65 * (pentanomialB2 1 7 49 (1 : GaloisField 7 2)).comp (X ^ 6)).IsPermutation ∧
      (pentanomialB1 1 7 49 (1 : GaloisField 7 2)).support.card = 5 := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hq : Nat.card (ZMod 7) = 7 := Nat.card_zmod 7
  have htr : tripleModEqPM 3 1 7 49 1 1 1 := (tripleModEqPM_iff 3 1 7 49 1 1 1).mpr
    (Or.inl ⟨by decide, by decide, by decide⟩)
  have hpp := isPermutation_pp36th (GaloisField.finrank 7 (by decide : (2 : ℕ) ≠ 0))
    (p := 7) (k := 1) (Q := 1) (R := 7) (S := 49) (r := 65) (by decide) (by decide) (by decide)
    (by rw [hq, pow_one]) ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ (by decide) (by rw [hq]; decide)
    (by rw [hq]; decide)
  have hperm1 := hpp.1 (Or.inl ⟨by rw [hq]; decide, htr, by rw [hq]; decide⟩)
  have hperm2 := hpp.2 (Or.inr (Or.inr (Or.inl ⟨by rw [hq]; decide, htr, by rw [hq]; decide⟩)))
  rw [hq] at hperm1 hperm2
  have hnod := nodup_subset_sums_of_prime_pow (p := 7) (by decide) ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩
    (by decide : 1 ≠ 7) (by decide : 1 ≠ 49) (by decide : 7 ≠ 49)
  exact ⟨hperm1.1, hperm1.2, hperm2.1,
    (support_card_and_coeffs_pentanomialB1 hnod (Or.inl rfl)).1⟩

/-- Concrete characteristic-$2$ non-vacuity witness over
$\mathbb{F}_4 = \mathrm{GaloisField}\, 2\, 2$ ($q = 2 \equiv -1 \pmod 3$,
$(Q, R, S) = (1, 4, 16)$, $r = 21$): `pentanomialB1 1 4 16 1` has $5$ nonzero terms and induces a
permutation pentanomial on $\mathbb{F}_4$. -/
theorem isPermutation_pentanomial_gf4_witness :
    (X ^ 21 * (pentanomialB1 1 4 16 (1 : GaloisField 2 2)).comp (X ^ 1)).IsPermutation ∧
      (pentanomialB1 1 4 16 (1 : GaloisField 2 2)).support.card = 5 := by
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have htr : tripleModEqPM 3 1 4 16 1 1 1 := (tripleModEqPM_iff 3 1 4 16 1 1 1).mpr
    (Or.inl ⟨by decide, by decide, by decide⟩)
  have hpp := isPermutation_pp36th (GaloisField.finrank 2 (by decide : (2 : ℕ) ≠ 0))
    (p := 2) (k := 1) (Q := 1) (R := 4) (S := 16) (r := 21) (by decide) (by decide) (by decide)
    (by rw [hq, pow_one]) ⟨0, rfl⟩ ⟨2, rfl⟩ ⟨4, rfl⟩ (by decide) (by rw [hq]) (by rw [hq]; decide)
  have hperm := hpp.1 (Or.inr (Or.inl ⟨by rw [hq]; decide, htr, by rw [hq]; decide⟩))
  rw [hq] at hperm
  have hnod := nodup_subset_sums_of_prime_pow (p := 2) (by decide) ⟨0, rfl⟩ ⟨2, rfl⟩ ⟨4, rfl⟩
    (by decide : 1 ≠ 4) (by decide : 1 ≠ 16) (by decide : 4 ≠ 16)
  exact ⟨hperm.1, (support_card_and_coeffs_pentanomialB1 hnod (Or.inl rfl)).1⟩

end ConcreteNonVacuityWitnesses

end Papers.arxiv_2606_31262
