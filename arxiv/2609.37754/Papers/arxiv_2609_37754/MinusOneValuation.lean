module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Fairfax-Ball, "Restricted Binomial
   GCDs at Primes Congruent to -1", arXiv:2609.37754, https://arxiv.org/abs/2609.37754. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37754.Preliminaries
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Minus-One Valuation Formula for Restricted Binomial GCDs

This module proves the complete $p$-adic valuation formula for the restricted binomial greatest
common divisor
$$G(N; m) = \gcd\left\{\binom{N}{k} : 0 < k < N,\ m \mid k\right\}$$
at primes $p \equiv -1 \pmod m$ under the hypotheses $m \ge 3$, $m \mid N$, and $m < N$,
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_37754.minusOneFormula`: the closed-form $p$-adic valuation formula
  $M_-(m, p, N)$ in terms of $(E_p(N), O_p(N))$ and the dichotomy $p = m - 1$ versus $m < p$.
* `Papers.arxiv_2609_37754.zmodeq_neg_one_iff_mod_eq`: equivalence between
  $p \equiv -1 \pmod m$ and $p \bmod m = m - 1$ for $m > 0$.
* `Papers.arxiv_2609_37754.eq_sub_one_or_lt_of_prime_zmodeq_neg_one`: the prime dichotomy
  $p = m - 1 \lor m < p$ for primes $p \equiv -1 \pmod m$ when $m \ge 3$.
* `Papers.arxiv_2609_37754.minus_one_valuation`: the main minus-one valuation formula
  $v_p(G(N; m)) = M_-(m, p, N)$.
* `Papers.arxiv_2609_37754.minus_one_valuation_mod`: the same valuation formula stated with
  the congruence hypothesis $p \bmod m = m - 1$.

## Source correspondence

* : `minus_one_valuation` and `minus_one_valuation_mod`.
* : branchwise proof of the one-parity, mixed $m < p$, and exceptional
  mixed $p = m - 1$ cases.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37754

/-! ### 1. Closed-Form Valuation Formula and Congruence Dichotomy -/

/-- The minus-one $p$-adic valuation formula $M_-(m, p, N)$ for $v_p(G(N; m))$ when $m \ge 3$,
$m \mid N$, $m < N$, and $p \equiv -1 \pmod m$ is prime. -/
def minusOneFormula (m p N : ℕ) : ℕ :=
  let A := evenDigitSum p N
  let B := oddDigitSum p N
  if (A, B) = (1, 1) ∧ p = m - 1 then 2
  else if (A, B) = (1, 1) ∧ m < p then 1
  else if (A, B) = (m, 0) ∨ (A, B) = (0, m) then 1
  else 0

lemma minusOneFormula_def (m p N : ℕ) :
    minusOneFormula m p N =
      let A := evenDigitSum p N
      let B := oddDigitSum p N
      if (A, B) = (1, 1) ∧ p = m - 1 then 2
      else if (A, B) = (1, 1) ∧ m < p then 1
      else if (A, B) = (m, 0) ∨ (A, B) = (0, m) then 1
      else 0 := rfl

lemma minusOneFormula_of_one_one_sub_one {m p N : ℕ}
    (hAB : (evenDigitSum p N, oddDigitSum p N) = (1, 1)) (hp : p = m - 1) :
    minusOneFormula m p N = 2 := by
  rw [minusOneFormula_def]
  dsimp only
  rw [ite_eq_left ⟨hAB, hp⟩]

lemma minusOneFormula_of_one_one_lt {m p N : ℕ}
    (hAB : (evenDigitSum p N, oddDigitSum p N) = (1, 1)) (hp : m < p) :
    minusOneFormula m p N = 1 := by
  rw [minusOneFormula_def]
  dsimp only
  rw [ite_eq_right (fun h ↦ by lia), ite_eq_left ⟨hAB, hp⟩]

lemma minusOneFormula_of_one_parity {m p N : ℕ}
    (hAB : (evenDigitSum p N, oddDigitSum p N) = (m, 0) ∨
      (evenDigitSum p N, oddDigitSum p N) = (0, m)) :
    minusOneFormula m p N = 1 := by
  have hne : (evenDigitSum p N, oddDigitSum p N) ≠ (1, 1) := by
    intro h11
    rcases hAB with h | h
    · have h0 : (1 : ℕ) = 0 := congrArg Prod.snd (h11.symm.trans h)
      lia
    · have h0 : (1 : ℕ) = 0 := congrArg Prod.fst (h11.symm.trans h)
      lia
  rw [minusOneFormula_def]
  dsimp only
  rw [ite_eq_right (fun h ↦ hne h.1), ite_eq_right (fun h ↦ hne h.1), ite_eq_left hAB]

lemma minusOneFormula_of_ne {m p N : ℕ}
    (h1 : (evenDigitSum p N, oddDigitSum p N) ≠ (1, 1))
    (h2 : (evenDigitSum p N, oddDigitSum p N) ≠ (m, 0))
    (h3 : (evenDigitSum p N, oddDigitSum p N) ≠ (0, m)) :
    minusOneFormula m p N = 0 := by
  rw [minusOneFormula_def]
  dsimp only
  rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right (fun h ↦ h1 h.1),
    ite_eq_right (fun h ↦ h.elim h2 h3)]

/-- For `m > 0`, `p ≡ -1 [ZMOD m]` is equivalent to `p % m = m - 1`. -/
lemma zmodeq_neg_one_iff_mod_eq {m p : ℕ} (hm : 0 < m) :
    (p : ℤ) ≡ -1 [ZMOD m] ↔ p % m = m - 1 := by
  rw [Int.ModEq]
  have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  have hneg : (-1 : ℤ) % m = (m : ℤ) - 1 := by
    have h0 : (-1 : ℤ) = (m : ℤ) * (-1 : ℤ) + ((m : ℤ) - 1) := by ring
    conv_lhs => rw [h0]
    rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by lia) (by lia)]
  rw [hneg, ← Int.natCast_mod]
  constructor <;> intro h <;> lia

/-- For `m ≥ 3` and prime `p ≡ -1 [ZMOD m]`, either `p = m - 1` or `m < p`. -/
lemma eq_sub_one_or_lt_of_prime_zmodeq_neg_one {m p : ℕ} (hm : 3 ≤ m) (hp : p.Prime)
    (hpm : (p : ℤ) ≡ -1 [ZMOD m]) : p = m - 1 ∨ m < p := by
  have hm0 : 0 < m := by lia
  have hmod : p % m = m - 1 := (zmodeq_neg_one_iff_mod_eq hm0).mp hpm
  rcases lt_trichotomy p m with hlt | rfl | hgt
  · exact Or.inl ((Nat.mod_eq_of_lt hlt).symm.trans hmod)
  · have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.two_le
    rw [Nat.mod_self] at hmod
    lia
  · exact Or.inr hgt

/-! ### 2. Base-$p$ Digit Helpers and Structural Decompositions -/

private lemma mod_pow_succ_eq {p : ℕ} (hp : 0 < p) (x j : ℕ) :
    x % p ^ (j + 1) = p ^ j * ((x / p ^ j) % p) + x % p ^ j := by
  have hpow : 0 < p ^ j := Nat.pow_pos hp
  have h1 := Nat.div_add_mod (x % p ^ (j + 1)) (p ^ j)
  have hmod : (x % p ^ (j + 1)) % p ^ j = x % p ^ j :=
    Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow p (Nat.le_succ j))
  have hdiv : (x % p ^ (j + 1)) / p ^ j = x / p ^ j % p := by
    have h0 : x = p ^ j * (p * (x / p ^ (j + 1))) + x % p ^ (j + 1) := by
      have hd := (Nat.div_add_mod x (p ^ (j + 1))).symm
      rwa [pow_succ, mul_assoc] at hd
    have h2 : x / p ^ j = p * (x / p ^ (j + 1)) + (x % p ^ (j + 1)) / p ^ j := by
      conv_lhs => rw [h0, Nat.mul_add_div hpow]
    have hlt : (x % p ^ (j + 1)) / p ^ j < p := by
      rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]
      exact Nat.mod_lt x (Nat.pow_pos hp)
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hdiv, hmod] at h1
  exact h1.symm

private lemma digit_getD_lt {p x j : ℕ} (hp : 2 ≤ p) :
    (Nat.digits p x).getD j 0 < p := by
  rw [Nat.getD_digits x j hp]
  exact Nat.mod_lt _ (by lia)

private lemma digit_le_evenDigitSum {p x j : ℕ} (hj : Even j) :
    (Nat.digits p x).getD j 0 ≤ evenDigitSum p x := by
  rw [evenDigitSum_def]
  by_cases hlen : j < (Nat.digits p x).length
  · have hmem : j ∈ (Finset.range (Nat.digits p x).length).filter Even :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen, hj⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    exact Nat.le_add_right _ _
  · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hlen)]
    exact Nat.zero_le _

private lemma digit_le_oddDigitSum {p x j : ℕ} (hj : Odd j) :
    (Nat.digits p x).getD j 0 ≤ oddDigitSum p x := by
  rw [oddDigitSum_def]
  by_cases hlen : j < (Nat.digits p x).length
  · have hmem : j ∈ (Finset.range (Nat.digits p x).length).filter Odd :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen, hj⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    exact Nat.le_add_right _ _
  · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hlen)]
    exact Nat.zero_le _

private lemma eq_zero_of_digits_getD_eq_zero {p x : ℕ}
    (h : ∀ j, (Nat.digits p x).getD j 0 = 0) : x = 0 := by
  by_contra hx0
  have hne : Nat.digits p x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx0
  have hlast_pos : 0 < (Nat.digits p x).length := List.length_pos_of_ne_nil hne
  have hget : (Nat.digits p x).getD ((Nat.digits p x).length - 1) 0 =
      (Nat.digits p x).getLast hne := by
    rw [List.getLast_eq_getElem, List.getD_eq_getElem _ _ (by lia)]
  exact Nat.getLast_digit_ne_zero p hx0 (hget ▸ h _)

private lemma digitSums_ne_zero_of_pos {p N : ℕ} (hN : 0 < N) :
    (evenDigitSum p N, oddDigitSum p N) ≠ (0, 0) := by
  intro h0
  obtain ⟨hev0, hodd0⟩ := Prod.mk.inj h0
  have hall : ∀ j, (Nat.digits p N).getD j 0 = 0 := by
    intro j
    rcases Nat.even_or_odd j with hj | hj
    · exact Nat.eq_zero_of_le_zero ((digit_le_evenDigitSum hj).trans_eq hev0)
    · exact Nat.eq_zero_of_le_zero ((digit_le_oddDigitSum hj).trans_eq hodd0)
  exact hN.ne' (eq_zero_of_digits_getD_eq_zero hall)

private lemma digits_getD_pow_add_pow {p s t j : ℕ} (hp : 2 ≤ p) (hst : s < t) :
    (Nat.digits p (p ^ s + p ^ t)).getD j 0 =
      (if j = s then 1 else 0) + (if j = t then 1 else 0) := by
  have hp0 : 0 < p := by lia
  rw [Nat.getD_digits _ j hp]
  rcases lt_trichotomy j s with hjs | rfl | hjs
  · have hs1 : 1 ≤ s - j := by lia
    have ht1 : 1 ≤ t - j := by lia
    have hps : p ^ s = p ^ j * p ^ (s - j) := by rw [← pow_add, Nat.add_sub_cancel' hjs.le]
    have hpt : p ^ t = p ^ j * p ^ (t - j) := by
      rw [← pow_add, Nat.add_sub_cancel' (hjs.trans hst).le]
    rw [hps, hpt, ← mul_add, Nat.mul_div_right _ (Nat.pow_pos hp0)]
    have hps_dvd : p ∣ p ^ (s - j) := dvd_pow_self p (by lia)
    have hpt_dvd : p ∣ p ^ (t - j) := dvd_pow_self p (by lia)
    rw [Nat.dvd_iff_mod_eq_zero.mp (dvd_add hps_dvd hpt_dvd)]
    split_ifs <;> lia
  · have ht1 : 1 ≤ t - j := by lia
    have hpt : p ^ t = p ^ j * p ^ (t - j) := by rw [← pow_add, Nat.add_sub_cancel' hst.le]
    have hsum : p ^ j + p ^ t = p ^ j * (1 + p ^ (t - j)) := by rw [hpt]; ring
    rw [hsum, Nat.mul_div_right _ (Nat.pow_pos hp0), add_comm, Nat.add_mod,
      Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self p (by lia)), zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hp]
    split_ifs <;> lia
  · rcases lt_trichotomy j t with hjt | rfl | hjt
    · have ht1 : 1 ≤ t - j := by lia
      have hps_lt : p ^ s < p ^ j := Nat.pow_lt_pow_right (by lia) hjs
      have hpt : p ^ t = p ^ j * p ^ (t - j) := by rw [← pow_add, Nat.add_sub_cancel' hjt.le]
      rw [hpt, add_comm, Nat.mul_add_div (Nat.pow_pos hp0), Nat.div_eq_of_lt hps_lt, add_zero,
        Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self p (by lia))]
      split_ifs <;> lia
    · have hps_lt : p ^ s < p ^ j := Nat.pow_lt_pow_right (by lia) hst
      have hnum : p ^ s + p ^ j = p ^ j * 1 + p ^ s := by ring
      rw [hnum, Nat.mul_add_div (Nat.pow_pos hp0), Nat.div_eq_of_lt hps_lt, add_zero,
        Nat.mod_eq_of_lt hp]
      split_ifs <;> lia
    · have hlt : p ^ s + p ^ t < p ^ j := by
        have h1 : p ^ s < p ^ t := Nat.pow_lt_pow_right (by lia) hst
        have h2 : p ^ s + p ^ t < 2 * p ^ t := by lia
        have h3 : 2 * p ^ t ≤ p * p ^ t := Nat.mul_le_mul_right _ hp
        have h4 : p ^ s + p ^ t < p ^ (t + 1) := by rw [pow_succ']; exact h2.trans_le h3
        exact h4.trans_le (Nat.pow_le_pow_right hp0 hjt)
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
      split_ifs <;> lia

private lemma log_pow_add_pow {p s t : ℕ} (hp : 2 ≤ p) (hst : s < t) :
    Nat.log p (p ^ s + p ^ t) = t := by
  apply le_antisymm
  · have h1 : p ^ s < p ^ t := Nat.pow_lt_pow_right (by lia) hst
    have h2 : p ^ s + p ^ t < 2 * p ^ t := by lia
    have h3 : 2 * p ^ t ≤ p * p ^ t := Nat.mul_le_mul_right _ hp
    have h4 : p ^ s + p ^ t < p ^ (t + 1) := by rw [pow_succ']; exact h2.trans_le h3
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by positivity) h4)
  · exact Nat.le_log_of_pow_le hp (Nat.le_add_left _ _)

private lemma digitSums_of_support_singleton {p x j₀ : ℕ}
    (hsupp : ∀ j, j ≠ j₀ → (Nat.digits p x).getD j 0 = 0) :
    (Even j₀ → evenDigitSum p x = (Nat.digits p x).getD j₀ 0 ∧ oddDigitSum p x = 0) ∧
      (Odd j₀ → evenDigitSum p x = 0 ∧ oddDigitSum p x = (Nat.digits p x).getD j₀ 0) := by
  let B := max (Nat.digits p x).length (j₀ + 1)
  have hB : (Nat.digits p x).length ≤ B := le_max_left _ _
  have hjB : j₀ ∈ Finset.range B := Finset.mem_range.mpr (by lia)
  rw [evenDigitSum_eq_sum_range hB, oddDigitSum_eq_sum_range hB]
  constructor
  · intro hj
    constructor
    · rw [Finset.sum_eq_single j₀]
      · intro j _ hne
        exact hsupp j hne
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨hjB, hj⟩))
    · apply Finset.sum_eq_zero
      intro j hj'
      have hne : j ≠ j₀ := by
        intro heq
        subst heq
        exact (Nat.not_odd_iff_even.mpr hj) (Finset.mem_filter.mp hj').2
      exact hsupp j hne
  · intro hj
    constructor
    · apply Finset.sum_eq_zero
      intro j hj'
      have hne : j ≠ j₀ := by
        intro heq
        subst heq
        exact (Nat.not_even_iff_odd.mpr hj) (Finset.mem_filter.mp hj').2
      exact hsupp j hne
    · rw [Finset.sum_eq_single j₀]
      · intro j _ hne
        exact hsupp j hne
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨hjB, hj⟩))

private lemma digitSums_of_support_pair_same_parity {p x j₁ j₂ : ℕ} (hne : j₁ ≠ j₂)
    (hpar : Even j₁ ↔ Even j₂)
    (hsupp : ∀ j, j ≠ j₁ → j ≠ j₂ → (Nat.digits p x).getD j 0 = 0) :
    (Even j₁ → evenDigitSum p x = (Nat.digits p x).getD j₁ 0 + (Nat.digits p x).getD j₂ 0 ∧
        oddDigitSum p x = 0) ∧
      (Odd j₁ → evenDigitSum p x = 0 ∧
        oddDigitSum p x = (Nat.digits p x).getD j₁ 0 + (Nat.digits p x).getD j₂ 0) := by
  let B := max (Nat.digits p x).length (max j₁ j₂ + 1)
  have hB : (Nat.digits p x).length ≤ B := le_max_left _ _
  have hj1B : j₁ ∈ Finset.range B := Finset.mem_range.mpr (by lia)
  have hj2B : j₂ ∈ Finset.range B := Finset.mem_range.mpr (by lia)
  rw [evenDigitSum_eq_sum_range hB, oddDigitSum_eq_sum_range hB]
  constructor
  · intro hj1
    have hj2 : Even j₂ := hpar.mp hj1
    constructor
    · have hsub : ({j₁, j₂} : Finset ℕ) ⊆ (Finset.range B).filter Even := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hj1B, hj1⟩
        · exact Finset.mem_filter.mpr ⟨hj2B, hj2⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne]
      · intro j _ hjnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
        exact hsupp j hjnot.1 hjnot.2
    · apply Finset.sum_eq_zero
      intro j hj
      have hj_odd : Odd j := (Finset.mem_filter.mp hj).2
      have h1 : j ≠ j₁ := fun h ↦ (Nat.not_odd_iff_even.mpr hj1) (h ▸ hj_odd)
      have h2 : j ≠ j₂ := fun h ↦ (Nat.not_odd_iff_even.mpr hj2) (h ▸ hj_odd)
      exact hsupp j h1 h2
  · intro hj1
    have hj2 : Odd j₂ := by grind
    constructor
    · apply Finset.sum_eq_zero
      intro j hj
      have hj_ev : Even j := (Finset.mem_filter.mp hj).2
      have h1 : j ≠ j₁ := fun h ↦ (Nat.not_even_iff_odd.mpr hj1) (h ▸ hj_ev)
      have h2 : j ≠ j₂ := fun h ↦ (Nat.not_even_iff_odd.mpr hj2) (h ▸ hj_ev)
      exact hsupp j h1 h2
    · have hsub : ({j₁, j₂} : Finset ℕ) ⊆ (Finset.range B).filter Odd := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hj1B, hj1⟩
        · exact Finset.mem_filter.mpr ⟨hj2B, hj2⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne]
      · intro j _ hjnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
        exact hsupp j hjnot.1 hjnot.2

private lemma eq_pow_of_digitSums_eq_one_zero {p : ℕ} (hp : 2 ≤ p) :
    ∀ M, ((evenDigitSum p M, oddDigitSum p M) = (1, 0) ∨
        (evenDigitSum p M, oddDigitSum p M) = (0, 1)) →
      ∃ r, M = p ^ r ∧ (Even r ↔ evenDigitSum p M = 1)
  | M, hM => by
    have hM0 : 0 < M := by
      rcases Nat.eq_zero_or_pos M with rfl | hpos
      · rcases hM with h | h <;> simp at h
      · exact hpos
    by_cases hdvd : p ∣ M
    · have hlt : M / p < M := Nat.div_lt_self hM0 (by lia)
      have hev : evenDigitSum p M = oddDigitSum p (M / p) := by
        rw [evenDigitSum_div_rec hp hM0, Nat.dvd_iff_mod_eq_zero.mp hdvd, zero_add]
      have hodd : oddDigitSum p M = evenDigitSum p (M / p) := oddDigitSum_div_rec hp hM0
      have hsub : (evenDigitSum p (M / p), oddDigitSum p (M / p)) = (1, 0) ∨
          (evenDigitSum p (M / p), oddDigitSum p (M / p)) = (0, 1) := by
        rcases hM with h | h
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Or.inr (Prod.ext (hodd.symm.trans h2) (hev.symm.trans h1))
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Or.inl (Prod.ext (hodd.symm.trans h2) (hev.symm.trans h1))
      obtain ⟨r, hr, hpar⟩ := eq_pow_of_digitSums_eq_one_zero hp (M / p) hsub
      refine ⟨r + 1, ?_, ?_⟩
      · rw [pow_succ', ← hr, Nat.mul_div_cancel' hdvd]
      · rw [hev]
        have hsum1 : evenDigitSum p (M / p) + oddDigitSum p (M / p) = 1 := by
          rcases hsub with h | h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h <;> rw [h1, h2]
        grind
    · have hmod_pos : 0 < M % p := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hdvd)
      have hev_rec : evenDigitSum p M = M % p + oddDigitSum p (M / p) :=
        evenDigitSum_div_rec hp hM0
      have hodd_rec : oddDigitSum p M = evenDigitSum p (M / p) := oddDigitSum_div_rec hp hM0
      have hev1 : evenDigitSum p M = 1 := by
        rcases hM with h | h
        · exact (Prod.mk.inj h).1
        · have hev0 : evenDigitSum p M = 0 := (Prod.mk.inj h).1
          lia
      have hodd0 : oddDigitSum p M = 0 := by
        rcases hM with h | h
        · exact (Prod.mk.inj h).2
        · have hev0 : evenDigitSum p M = 0 := (Prod.mk.inj h).1
          lia
      have hmod1 : M % p = 1 := by lia
      have hdiv_ev0 : evenDigitSum p (M / p) = 0 := by lia
      have hdiv_odd0 : oddDigitSum p (M / p) = 0 := by lia
      have hdiv0 : M / p = 0 := by
        by_contra hne0
        exact digitSums_ne_zero_of_pos (Nat.pos_of_ne_zero hne0)
          (Prod.ext hdiv_ev0 hdiv_odd0)
      refine ⟨0, ?_, ?_⟩
      · have hM1 : M = p * (M / p) + M % p := (Nat.div_add_mod M p).symm
        rw [hdiv0, mul_zero, zero_add, hmod1] at hM1
        rw [pow_zero]
        exact hM1
      · simp [hev1]
termination_by M => M

private lemma eq_pow_add_pow_of_digitSums_eq_one_one {p : ℕ} (hp : 2 ≤ p) :
    ∀ N, evenDigitSum p N = 1 → oddDigitSum p N = 1 →
      ∃ s t, s < t ∧ (Even s ↔ ¬ Even t) ∧ N = p ^ s + p ^ t
  | N, hevN, hoddN => by
    have hN0 : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | hpos
      · simp at hevN
      · exact hpos
    by_cases hdvd : p ∣ N
    · have hlt : N / p < N := Nat.div_lt_self hN0 (by lia)
      have hev' : evenDigitSum p (N / p) = 1 := by
        rw [← oddDigitSum_div_rec hp hN0, hoddN]
      have hodd' : oddDigitSum p (N / p) = 1 := by
        have hrec := evenDigitSum_div_rec hp hN0
        rw [Nat.dvd_iff_mod_eq_zero.mp hdvd, zero_add, hevN] at hrec
        exact hrec.symm
      obtain ⟨s, t, hst, hpar, hEq⟩ := eq_pow_add_pow_of_digitSums_eq_one_one hp (N / p) hev' hodd'
      refine ⟨s + 1, t + 1, by lia, by grind, ?_⟩
      rw [← Nat.mul_div_cancel' hdvd, hEq, mul_add, ← pow_succ', ← pow_succ']
    · have hmod_pos : 0 < N % p := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hdvd)
      have hev_rec := evenDigitSum_div_rec hp hN0
      have hodd_rec := oddDigitSum_div_rec hp hN0
      have hdiv_ev : evenDigitSum p (N / p) = 1 := by lia
      have hdiv_odd : oddDigitSum p (N / p) = 0 := by lia
      have hmod1 : N % p = 1 := by lia
      obtain ⟨r, hr, hpar⟩ := eq_pow_of_digitSums_eq_one_zero hp (N / p)
        (Or.inl (Prod.ext hdiv_ev hdiv_odd))
      have hr_ev : Even r := hpar.mpr hdiv_ev
      refine ⟨0, r + 1, by lia, by grind, ?_⟩
      have hN_eq : N = p * (N / p) + N % p := (Nat.div_add_mod N p).symm
      rw [hr, hmod1] at hN_eq
      rw [pow_zero, pow_succ', add_comm]
      exact hN_eq
termination_by N => N

private lemma exists_pow_mul_not_dvd {p : ℕ} (hp : 2 ≤ p) :
    ∀ M, 0 < M → ∃ r q, 0 < q ∧ ¬ p ∣ q ∧ M = p ^ r * q
  | M, hM0 => by
    by_cases hdvd : p ∣ M
    · have hlt : M / p < M := Nat.div_lt_self hM0 (by lia)
      have hpos : 0 < M / p := Nat.div_pos (Nat.le_of_dvd hM0 hdvd) (by lia)
      obtain ⟨r, q, hq0, hndvd, hEq⟩ := exists_pow_mul_not_dvd hp (M / p) hpos
      refine ⟨r + 1, q, hq0, hndvd, ?_⟩
      rw [pow_succ', mul_assoc, ← hEq, Nat.mul_div_cancel' hdvd]
    · exact ⟨0, M, hM0, hdvd, by rw [pow_zero, one_mul]⟩
termination_by M => M

private lemma one_parity_decomp {p : ℕ} (hp : 2 ≤ p) :
    ∀ N, p < evenDigitSum p N + oddDigitSum p N →
      (evenDigitSum p N = 0 ∨ oddDigitSum p N = 0) →
      ∃ d s t q, 0 < d ∧ d < p ∧ 0 < q ∧ ¬ p ∣ q ∧ s + 2 ≤ t ∧
        (Even s ↔ Even t) ∧ N = d * p ^ s + p ^ t * q
  | N, hsum, hpar0 => by
    have hN0 : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | hpos
      · simp at hsum
      · exact hpos
    by_cases hdvd : p ∣ N
    · have hlt : N / p < N := Nat.div_lt_self hN0 (by lia)
      have hev : evenDigitSum p N = oddDigitSum p (N / p) := by
        rw [evenDigitSum_div_rec hp hN0, Nat.dvd_iff_mod_eq_zero.mp hdvd, zero_add]
      have hodd : oddDigitSum p N = evenDigitSum p (N / p) := oddDigitSum_div_rec hp hN0
      have hsum' : p < evenDigitSum p (N / p) + oddDigitSum p (N / p) := by lia
      have hpar' : evenDigitSum p (N / p) = 0 ∨ oddDigitSum p (N / p) = 0 := by
        rcases hpar0 with h | h
        · exact Or.inr (hev ▸ h)
        · exact Or.inl (hodd ▸ h)
      obtain ⟨d, s, t, q, hd0, hdp, hq0, hndvd, hst2, hpar, hEq⟩ :=
        one_parity_decomp hp (N / p) hsum' hpar'
      refine ⟨d, s + 1, t + 1, q, hd0, hdp, hq0, hndvd, by lia, by grind, ?_⟩
      rw [← Nat.mul_div_cancel' hdvd, hEq, mul_add]
      have h1 : p * (d * p ^ s) = d * p ^ (s + 1) := by rw [pow_succ']; ring
      have h2 : p * (p ^ t * q) = p ^ (t + 1) * q := by rw [pow_succ']; ring
      rw [h1, h2]
    · have hd_pos : 0 < N % p := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hdvd)
      have hd_lt : N % p < p := Nat.mod_lt _ (by lia)
      have hev_rec : evenDigitSum p N = N % p + oddDigitSum p (N / p) :=
        evenDigitSum_div_rec hp hN0
      have hodd_rec : oddDigitSum p N = evenDigitSum p (N / p) := oddDigitSum_div_rec hp hN0
      have hodd0 : oddDigitSum p N = 0 := by
        rcases hpar0 with h | h
        · lia
        · exact h
      have hdiv_ev0 : evenDigitSum p (N / p) = 0 := by lia
      have hdiv_odd_pos : 0 < oddDigitSum p (N / p) := by lia
      have hM_pos : 0 < N / p := by
        rcases Nat.eq_zero_or_pos (N / p) with h0 | hpos
        · rw [h0, oddDigitSum_zero] at hdiv_odd_pos
          lia
        · exact hpos
      obtain ⟨r, q, hq0, hndvd_q, hM_eq⟩ := exists_pow_mul_not_dvd hp (N / p) hM_pos
      have hN_eq : N = (N % p) * p ^ 0 + p ^ (r + 1) * q := by
        have h0 : N = p * (N / p) + N % p := (Nat.div_add_mod N p).symm
        rw [hM_eq] at h0
        rw [pow_zero, mul_one, pow_succ']
        linarith
      have hdt : (Nat.digits p N).getD (r + 1) 0 = q % p := by
        rw [Nat.getD_digits N (r + 1) hp, hN_eq]
        have hrem_lt : N % p * p ^ 0 < p ^ (r + 1) := by
          rw [pow_zero, mul_one]
          exact hd_lt.trans_le (le_self_pow₀ (by lia) (by lia))
        rw [add_comm ((N % p) * p ^ 0), Nat.mul_add_div (Nat.pow_pos (by lia)),
          Nat.div_eq_of_lt hrem_lt, add_zero]
      have hdt_pos : 0 < (Nat.digits p N).getD (r + 1) 0 := by
        rw [hdt]
        exact Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hndvd_q)
      have hr_not_odd : ¬ Odd (r + 1) := fun hro ↦ by
        have := (digit_le_oddDigitSum (p := p) (x := N) hro).trans_eq hodd0
        lia
      have hpar_r : Even 0 ↔ Even (r + 1) := by
        have hrev : Even (r + 1) := Nat.not_odd_iff_even.mp hr_not_odd
        exact iff_of_true Even.zero hrev
      have hr2 : 0 + 2 ≤ r + 1 := by
        have : Even (r + 1) := hpar_r.mp Even.zero
        obtain ⟨k, hk⟩ := this
        have hkpos : 0 < k := by lia
        lia
      exact ⟨N % p, 0, r + 1, q, hd_pos, hd_lt, hq0, hndvd_q, hr2, hpar_r, hN_eq⟩
termination_by N => N

/-! ### 3. Case-by-Case Witness Constructions and Lower Bound -/

private lemma int_dvd_of_zmodeq_zero {m : ℕ} {z : ℤ} (hz : z ≡ 0 [ZMOD m]) :
    (m : ℤ) ∣ z := by
  rw [Int.ModEq, Int.zero_emod] at hz
  exact Int.dvd_of_emod_eq_zero hz

private lemma zmodeq_neg_one_pow_add {m p a b : ℕ} (hpm : (p : ℤ) ≡ -1 [ZMOD m])
    (hpar : Even a ↔ ¬ Even b) :
    ((p ^ a + p ^ b : ℕ) : ℤ) ≡ 0 [ZMOD m] := by
  push_cast
  have hpow_a : (p : ℤ) ^ a ≡ (-1 : ℤ) ^ a [ZMOD m] := hpm.pow a
  have hpow_b : (p : ℤ) ^ b ≡ (-1 : ℤ) ^ b [ZMOD m] := hpm.pow b
  have hsum : (-1 : ℤ) ^ a + (-1 : ℤ) ^ b = 0 := by
    rcases Nat.even_or_odd a with ha | ha
    · have hb : Odd b := Nat.not_even_iff_odd.mp (hpar.mp ha)
      rw [ha.neg_one_pow, hb.neg_one_pow]
      ring
    · have hb : Even b := by grind
      rw [ha.neg_one_pow, hb.neg_one_pow]
      ring
  exact hsum ▸ hpow_a.add hpow_b

private lemma one_parity_lt_witness {m N p : ℕ} (hm : 3 ≤ m) (hN : m ∣ N) (hlt : m < N)
    (hp : p.Prime) (hpm : (p : ℤ) ≡ -1 [ZMOD m]) (hmp : m < p)
    (hAB : (evenDigitSum p N, oddDigitSum p N) = (m, 0) ∨
      (evenDigitSum p N, oddDigitSum p N) = (0, m)) :
    ∃ k, 0 < k ∧ k < N ∧ m ∣ k ∧ padicValNat p (N.choose k) = 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hN0 : 0 < N := by lia
  have hsum : (Nat.digits p N).sum = m := by
    rw [← evenDigitSum_add_oddDigitSum p N]
    rcases hAB with h | h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h <;> rw [h1, h2] <;> ring
  have hpN : p ≤ N := by
    by_contra hlt_p
    have hNlt : N < p := Nat.not_le.mp hlt_p
    have hdig : Nat.digits p N = [N] := Nat.digits_of_lt p N hN0.ne' hNlt
    rw [hdig, List.sum_singleton] at hsum
    lia
  let b := Nat.log p N
  have hb1 : 1 ≤ b := Nat.le_log_of_pow_le hp2 (by simpa using hpN)
  have hpb_le_N : p ^ b ≤ N := Nat.pow_log_le_self p hN0.ne'
  have hN_lt_succ : N < p ^ (b + 1) := Nat.lt_pow_succ_log_self hp.one_lt N
  let db := (Nat.digits p N).getD b 0
  have hdb_eq : db = N / p ^ b := by
    dsimp [db]
    rw [Nat.getD_digits N b hp2]
    have hlt_p : N / p ^ b < p := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hp.pos), mul_comm, ← pow_succ]
      exact hN_lt_succ
    exact Nat.mod_eq_of_lt hlt_p
  have hdb_pos : 0 < db := by
    rw [hdb_eq]
    exact Nat.div_pos hpb_le_N (Nat.pow_pos hp.pos)
  have hdb_prev : (Nat.digits p N).getD (b - 1) 0 = 0 := by
    rcases hAB with h | h
    · have hodd0 : oddDigitSum p N = 0 := (Prod.mk.inj h).2
      have hb_even : Even b := by
        by_contra hb_not
        have hodd_b : Odd b := Nat.not_even_iff_odd.mp hb_not
        have := (digit_le_oddDigitSum (p := p) (x := N) hodd_b).trans_eq hodd0
        change db ≤ 0 at this
        lia
      have hprev_odd : Odd (b - 1) := by grind
      exact Nat.eq_zero_of_le_zero
        ((digit_le_oddDigitSum (p := p) (x := N) hprev_odd).trans_eq hodd0)
    · have hev0 : evenDigitSum p N = 0 := (Prod.mk.inj h).1
      have hb_odd : Odd b := by
        by_contra hb_not
        have hev_b : Even b := Nat.not_odd_iff_even.mp hb_not
        have := (digit_le_evenDigitSum (p := p) (x := N) hev_b).trans_eq hev0
        change db ≤ 0 at this
        lia
      have hprev_ev : Even (b - 1) := by grind
      exact Nat.eq_zero_of_le_zero
        ((digit_le_evenDigitSum (p := p) (x := N) hprev_ev).trans_eq hev0)
  have hmod_b : N % p ^ b = N % p ^ (b - 1) := by
    have hb_succ : b = (b - 1) + 1 := by lia
    conv_lhs => rw [hb_succ]
    rw [mod_pow_succ_eq hp.pos N (b - 1)]
    have hdiv_mod : N / p ^ (b - 1) % p = 0 := by
      rw [← Nat.getD_digits N (b - 1) hp2]
      exact hdb_prev
    rw [hdiv_mod, mul_zero, zero_add]
  let k := N - p ^ b + (m - 1) * p ^ (b - 1)
  have hk0 : 0 < k := by
    have h1 : 0 < (m - 1) * p ^ (b - 1) := Nat.mul_pos (by lia) (Nat.pow_pos hp.pos)
    lia
  have hmul_lt_pb : (m - 1) * p ^ (b - 1) < p ^ b := by
    have hb_succ : p ^ b = p * p ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by lia, pow_succ']
    rw [hb_succ]
    exact Nat.mul_lt_mul_of_pos_right (by lia) (Nat.pow_pos hp.pos)
  have hkN : k < N := by
    dsimp [k]
    lia
  have hmk : m ∣ k := by
    rw [← Int.natCast_dvd_natCast]
    have hk_int : (k : ℤ) = (N : ℤ) + ((m : ℤ) - 1 - (p : ℤ)) * (p : ℤ) ^ (b - 1) := by
      have hm1 : 1 ≤ m := by lia
      have hb_succ : p ^ b = p * p ^ (b - 1) := by
        conv_lhs => rw [show b = (b - 1) + 1 by lia, pow_succ']
      have hb_succ_z : (p : ℤ) ^ b = (p : ℤ) * (p : ℤ) ^ (b - 1) := by exact_mod_cast hb_succ
      dsimp [k]
      zify [hpb_le_N, hm1]
      rw [hb_succ_z]
      ring
    have hmN : ((m : ℤ) ∣ (N : ℤ)) := Int.natCast_dvd_natCast.mpr hN
    have hm_diff : (m : ℤ) ∣ ((m : ℤ) - 1 - (p : ℤ)) := by
      have hm_dvd_p1 : (m : ℤ) ∣ (p : ℤ) + 1 := by
        have h1 : (-1 : ℤ) ≡ (p : ℤ) [ZMOD m] := hpm.symm
        have hd := Int.modEq_iff_dvd.mp h1
        simpa [sub_neg_eq_add, add_comm] using hd
      have h_eq : (m : ℤ) - 1 - (p : ℤ) = (m : ℤ) - ((p : ℤ) + 1) := by ring
      rw [h_eq]
      exact dvd_sub dvd_rfl hm_dvd_p1
    rw [hk_int]
    exact dvd_add hmN (dvd_mul_of_dvd_left hm_diff _)
  let r := p - (m - 1)
  have hr_pos : 0 < r := by lia
  have hr_lt : r < p := by lia
  have hNk_eq : N - k = r * p ^ (b - 1) := by
    have hb_succ : p ^ b = p * p ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by lia, pow_succ']
    have hsum_k : r * p ^ (b - 1) + k = N := by
      dsimp [k, r]
      have h1 : (m - 1) + (p - (m - 1)) = p := by lia
      calc
        (p - (m - 1)) * p ^ (b - 1) + (N - p ^ b + (m - 1) * p ^ (b - 1))
            = N - p ^ b + ((m - 1) + (p - (m - 1))) * p ^ (b - 1) := by ring
        _ = N - p ^ b + p * p ^ (b - 1) := by rw [h1]
        _ = N - p ^ b + p ^ b := by rw [← hb_succ]
        _ = N := Nat.sub_add_cancel hpb_le_N
    exact Nat.sub_eq_of_eq_add hsum_k.symm
  have hcarry : carryCount p N k = 1 := by
    rw [carryCount_def]
    have hfilt : (Finset.Ico 1 (Nat.log p N + 1)).filter
        (fun i ↦ p ^ i ≤ k % p ^ i + (N - k) % p ^ i) = {b} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hi1, hib⟩, hle⟩
        change i < b + 1 at hib
        by_contra hne_b
        have hi_le : i ≤ b - 1 := by lia
        have hdvd_i : p ^ i ∣ N - k := by
          rw [hNk_eq]
          exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hi_le) r
        have hmod0 : (N - k) % p ^ i = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd_i
        have hlt_k : k % p ^ i < p ^ i := Nat.mod_lt k (Nat.pow_pos hp.pos)
        rw [hmod0, add_zero] at hle
        exact absurd hle (Nat.not_le.mpr hlt_k)
      · intro hi_eq
        subst hi_eq
        refine ⟨⟨hb1, Nat.lt_succ_self b⟩, ?_⟩
        have hb_succ : p ^ b = p * p ^ (b - 1) := by
          conv_lhs => rw [show b = (b - 1) + 1 by lia, pow_succ']
        have hk_mod : k % p ^ b = (m - 1) * p ^ (b - 1) + N % p ^ (b - 1) := by
          have hN_split : N = db * p ^ b + N % p ^ (b - 1) := by
            have := (Nat.div_add_mod N (p ^ b)).symm
            rw [← hdb_eq, hmod_b, mul_comm (p ^ b) db] at this
            exact this
          have hk_split : k = (db - 1) * p ^ b + ((m - 1) * p ^ (b - 1) + N % p ^ (b - 1)) := by
            dsimp [k]
            have hdb1 : db = (db - 1) + 1 := (Nat.sub_add_cancel hdb_pos).symm
            have h1 : db * p ^ b = (db - 1) * p ^ b + p ^ b := by
              conv_lhs => rw [hdb1, add_mul, one_mul]
            omega
          have hrem_lt : (m - 1) * p ^ (b - 1) + N % p ^ (b - 1) < p ^ b := by
            have hmod_lt : N % p ^ (b - 1) < p ^ (b - 1) :=
              Nat.mod_lt N (Nat.pow_pos hp.pos)
            have h1 : (m - 1) * p ^ (b - 1) + N % p ^ (b - 1) < m * p ^ (b - 1) := by
              have hm_eq : m * p ^ (b - 1) = (m - 1) * p ^ (b - 1) + p ^ (b - 1) := by
                rw [← add_one_mul, Nat.sub_add_cancel (by lia)]
              lia
            have h2 : m * p ^ (b - 1) < p * p ^ (b - 1) :=
              Nat.mul_lt_mul_of_pos_right hmp (Nat.pow_pos hp.pos)
            rw [← hb_succ] at h2
            exact h1.trans h2
          rw [hk_split, mul_comm (db - 1) (p ^ b), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
        have hNk_mod : (N - k) % p ^ b = r * p ^ (b - 1) := by
          rw [hNk_eq]
          apply Nat.mod_eq_of_lt
          rw [hb_succ]
          exact Nat.mul_lt_mul_of_pos_right hr_lt (Nat.pow_pos hp.pos)
        rw [hk_mod, hNk_mod]
        have hadd : (m - 1) * p ^ (b - 1) + N % p ^ (b - 1) + r * p ^ (b - 1) =
            p ^ b + N % p ^ (b - 1) := by
          have hr_eq : (m - 1) + r = p := by dsimp [r]; lia
          calc
            (m - 1) * p ^ (b - 1) + N % p ^ (b - 1) + r * p ^ (b - 1)
                = ((m - 1) + r) * p ^ (b - 1) + N % p ^ (b - 1) := by ring
            _ = p * p ^ (b - 1) + N % p ^ (b - 1) := by rw [hr_eq]
            _ = p ^ b + N % p ^ (b - 1) := by rw [← hb_succ]
        rw [hadd]
        exact Nat.le_add_right _ _
    rw [hfilt, Finset.card_singleton]
  exact ⟨k, hk0, hkN, hmk, (kummer_valuation_carry hp hkN.le).trans hcarry⟩

private lemma one_parity_sub_one_witness {m N p : ℕ} (hm : 3 ≤ m) (hp : p.Prime)
    (hpm : (p : ℤ) ≡ -1 [ZMOD m]) (hp_eq : p = m - 1)
    (hAB : (evenDigitSum p N, oddDigitSum p N) = (m, 0) ∨
      (evenDigitSum p N, oddDigitSum p N) = (0, m)) :
    ∃ k, 0 < k ∧ k < N ∧ m ∣ k ∧ padicValNat p (N.choose k) = 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hsum : p < evenDigitSum p N + oddDigitSum p N := by
    rcases hAB with h | h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h <;> rw [h1, h2] <;> lia
  have hpar0 : evenDigitSum p N = 0 ∨ oddDigitSum p N = 0 := by
    rcases hAB with h | h
    · exact Or.inr (Prod.mk.inj h).2
    · exact Or.inl (Prod.mk.inj h).1
  obtain ⟨d, s, t, q, hd0, hdp, hq0, hndvd, hst2, hpar, hN_eq⟩ :=
    one_parity_decomp hp2 N hsum hpar0
  let k := p ^ (t - 1) + p ^ s
  have hk0 : 0 < k := by positivity
  have hds_lt : d * p ^ s < p ^ (s + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right hdp (Nat.pow_pos hp.pos)
  have hps_lt : p ^ s < p ^ (t - 1) := Nat.pow_lt_pow_right hp.one_lt (by lia)
  have hk_lt_pt : k < p ^ t := by
    have h1 : k < 2 * p ^ (t - 1) := by dsimp [k]; lia
    have h2 : 2 * p ^ (t - 1) ≤ p * p ^ (t - 1) := Nat.mul_le_mul_right _ hp2
    have h3 : p * p ^ (t - 1) = p ^ t := by
      conv_rhs => rw [show t = (t - 1) + 1 by lia, pow_succ']
    exact h1.trans_le (h2.trans_eq h3)
  have hkN : k < N := by
    rw [hN_eq]
    have hpt_le : p ^ t ≤ p ^ t * q := Nat.le_mul_of_pos_right _ hq0
    lia
  have hmk : m ∣ k := by
    rw [← Int.natCast_dvd_natCast]
    apply int_dvd_of_zmodeq_zero
    apply zmodeq_neg_one_pow_add hpm
    obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by lia⟩
    rw [ht', Nat.add_sub_cancel]
    rw [ht', Nat.even_add_one] at hpar
    exact hpar.symm.not_right
  have hborrow : borrowCount p N k = 1 := by
    rw [borrowCount_def]
    have ht_log : t ≤ Nat.log p N := by
      apply Nat.le_log_of_pow_le hp2
      rw [hN_eq]
      have : p ^ t ≤ p ^ t * q := Nat.le_mul_of_pos_right _ hq0
      lia
    have hfilt : (Finset.Ico 1 (Nat.log p N + 1)).filter (fun i ↦ N % p ^ i < k % p ^ i) = {t} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hi1, hi_log⟩, hlt_i⟩
        by_contra hne_t
        rcases lt_or_gt_of_ne hne_t with hit | hti
        · rcases le_or_gt i s with his | hsi
          · have hdvd_N : p ^ i ∣ N := by
              rw [hN_eq]
              exact dvd_add (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p his) d)
                (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by lia)) q)
            have hdvd_k : p ^ i ∣ k := by
              dsimp [k]
              exact dvd_add (Nat.pow_dvd_pow p (by lia)) (Nat.pow_dvd_pow p his)
            rw [Nat.dvd_iff_mod_eq_zero.mp hdvd_N, Nat.dvd_iff_mod_eq_zero.mp hdvd_k] at hlt_i
            lia
          · have hlt_ds : d * p ^ s < p ^ i :=
              hds_lt.trans_le (Nat.pow_le_pow_right hp.pos (by lia))
            have hlt_ps : p ^ s < p ^ i := Nat.pow_lt_pow_right hp.one_lt hsi
            have hN_mod : N % p ^ i = d * p ^ s := by
              rw [hN_eq]
              have hpt_dvd : p ^ i ∣ p ^ t := Nat.pow_dvd_pow p (by lia)
              obtain ⟨c, hc⟩ := hpt_dvd
              rw [hc, mul_assoc, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_ds]
            have hk_mod : k % p ^ i = p ^ s := by
              dsimp [k]
              have hpt1_dvd : p ^ i ∣ p ^ (t - 1) := Nat.pow_dvd_pow p (by lia)
              obtain ⟨c, hc⟩ := hpt1_dvd
              rw [hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_ps]
            rw [hN_mod, hk_mod] at hlt_i
            have : p ^ s ≤ d * p ^ s := Nat.le_mul_of_pos_left _ hd0
            lia
        · have hk_mod : k % p ^ i = k :=
            Nat.mod_eq_of_lt (hk_lt_pt.trans (Nat.pow_lt_pow_right hp.one_lt hti))
          have hq_split : q = p ^ (i - t) * (q / p ^ (i - t)) + q % p ^ (i - t) :=
            (Nat.div_add_mod q (p ^ (i - t))).symm
          have hq_mod_pos : 0 < q % p ^ (i - t) := by
            by_contra h0
            have hmod0 : q % p ^ (i - t) = 0 := Nat.eq_zero_of_not_pos h0
            have hdvd_pow : p ^ (i - t) ∣ q := Nat.dvd_of_mod_eq_zero hmod0
            have hdvd_p : p ∣ p ^ (i - t) := dvd_pow_self p (by lia)
            exact hndvd (hdvd_p.trans hdvd_pow)
          have hpi_eq : p ^ i = p ^ t * p ^ (i - t) := by
            rw [← pow_add, Nat.add_sub_cancel' hti.le]
          have hN_split : N = p ^ i * (q / p ^ (i - t)) +
              (d * p ^ s + p ^ t * (q % p ^ (i - t))) := by
            conv_lhs => rw [hN_eq, hq_split]
            rw [hpi_eq]
            ring
          have hrem_lt : d * p ^ s + p ^ t * (q % p ^ (i - t)) < p ^ i := by
            have hds_pt : d * p ^ s < p ^ t :=
              hds_lt.trans_le (Nat.pow_le_pow_right hp.pos (by lia))
            have hqm_le : q % p ^ (i - t) + 1 ≤ p ^ (i - t) :=
              Nat.mod_lt q (Nat.pow_pos hp.pos)
            have hmul_le : p ^ t * (q % p ^ (i - t) + 1) ≤ p ^ i := by
              rw [hpi_eq]
              exact Nat.mul_le_mul_left _ hqm_le
            linarith
          have hN_mod : N % p ^ i = d * p ^ s + p ^ t * (q % p ^ (i - t)) := by
            rw [hN_split, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
          have hpt_le_mod : p ^ t ≤ N % p ^ i := by
            rw [hN_mod]
            have : p ^ t ≤ p ^ t * (q % p ^ (i - t)) := Nat.le_mul_of_pos_right _ hq_mod_pos
            lia
          rw [hk_mod] at hlt_i
          lia
      · intro hi_eq
        rw [hi_eq]
        refine ⟨⟨by lia, by lia⟩, ?_⟩
        have hds_pt : d * p ^ s < p ^ t :=
          hds_lt.trans_le (Nat.pow_le_pow_right hp.pos (by lia))
        have hN_mod : N % p ^ t = d * p ^ s := by
          rw [hN_eq, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hds_pt]
        have hk_mod : k % p ^ t = k := Nat.mod_eq_of_lt hk_lt_pt
        rw [hN_mod, hk_mod]
        have hds_pt1 : d * p ^ s < p ^ (t - 1) :=
          hds_lt.trans_le (Nat.pow_le_pow_right hp.pos (by lia))
        dsimp [k]
        lia
    rw [hfilt, Finset.card_singleton]
  exact ⟨k, hk0, hkN, hmk, (kummer_valuation hp hkN.le).trans hborrow⟩

private lemma one_one_lt_witness {m N p : ℕ} (hm : 3 ≤ m) (hp : p.Prime)
    (hpm : (p : ℤ) ≡ -1 [ZMOD m]) (hmp : m < p)
    (hAB : (evenDigitSum p N, oddDigitSum p N) = (1, 1)) :
    ∃ k, 0 < k ∧ k < N ∧ m ∣ k ∧ padicValNat p (N.choose k) = 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨hev1, hodd1⟩ := Prod.mk.inj hAB
  obtain ⟨s, t, hst, hpar, hN_eq⟩ := eq_pow_add_pow_of_digitSums_eq_one_one hp2 N hev1 hodd1
  have ht1 : 1 ≤ t := by lia
  let k := (m - 1) * p ^ (t - 1) + p ^ s
  have hk0 : 0 < k := by positivity
  have hk_lt_pt : k < p ^ t := by
    have hps_le : p ^ s ≤ p ^ (t - 1) := Nat.pow_le_pow_right hp.pos (by lia)
    have h1 : k ≤ m * p ^ (t - 1) := by
      have hm_eq : m * p ^ (t - 1) = (m - 1) * p ^ (t - 1) + p ^ (t - 1) := by
        rw [← add_one_mul, Nat.sub_add_cancel (by lia)]
      dsimp [k]
      lia
    have h2 : m * p ^ (t - 1) < p * p ^ (t - 1) :=
      Nat.mul_lt_mul_of_pos_right hmp (Nat.pow_pos hp.pos)
    have h3 : p * p ^ (t - 1) = p ^ t := by
      conv_rhs => rw [show t = (t - 1) + 1 by lia, pow_succ']
    exact h1.trans_lt (h2.trans_eq h3)
  have hkN : k < N := by
    rw [hN_eq]
    lia
  have hmk : m ∣ k := by
    rw [← Int.natCast_dvd_natCast]
    apply int_dvd_of_zmodeq_zero
    have hm1 : 1 ≤ m := by lia
    have hk_z : (k : ℤ) = ((m : ℤ) - 1) * (p : ℤ) ^ (t - 1) + (p : ℤ) ^ s := by
      dsimp [k]
      zify [hm1]
    have h1 : ((m : ℤ) - 1 : ℤ) ≡ -1 [ZMOD m] := by
      rw [Int.ModEq]
      have : ((m : ℤ) - 1) = (m : ℤ) * 1 + (-1 : ℤ) := by ring
      rw [this, Int.mul_add_emod_self_left]
    have h2 : ((m : ℤ) - 1) * (p : ℤ) ^ (t - 1) ≡ (-1 : ℤ) * (-1 : ℤ) ^ (t - 1) [ZMOD m] :=
      h1.mul (hpm.pow (t - 1))
    have h3 : (-1 : ℤ) * (-1 : ℤ) ^ (t - 1) = (-1 : ℤ) ^ t := by
      conv_rhs => rw [show t = (t - 1) + 1 by lia, pow_succ']
    have h4 : (p : ℤ) ^ s ≡ (-1 : ℤ) ^ s [ZMOD m] := hpm.pow s
    have hsum : (-1 : ℤ) ^ t + (-1 : ℤ) ^ s = 0 := by
      rcases Nat.even_or_odd t with ht | ht
      · have hs : Odd s := Nat.not_even_iff_odd.mp (fun hse ↦ hpar.mp hse ht)
        rw [ht.neg_one_pow, hs.neg_one_pow]
        ring
      · have hs : Even s := hpar.mpr (Nat.not_even_iff_odd.mpr ht)
        rw [ht.neg_one_pow, hs.neg_one_pow]
        ring
    have hadd := h2.add h4
    rw [← hk_z, h3, hsum] at hadd
    exact hadd
  have hborrow : borrowCount p N k = 1 := by
    rw [borrowCount_def, hN_eq, log_pow_add_pow hp2 hst]
    have hfilt : (Finset.Ico 1 (t + 1)).filter
        (fun i ↦ (p ^ s + p ^ t) % p ^ i < k % p ^ i) = {t} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hi1, hit1⟩, hlt_i⟩
        by_contra hne_t
        have hit : i < t := by lia
        rcases le_or_gt i s with his | hsi
        · have hdvd_N : p ^ i ∣ p ^ s + p ^ t :=
            dvd_add (Nat.pow_dvd_pow p his) (Nat.pow_dvd_pow p (by lia))
          have hdvd_k : p ^ i ∣ k := by
            dsimp [k]
            exact dvd_add (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by lia)) (m - 1))
              (Nat.pow_dvd_pow p his)
          rw [Nat.dvd_iff_mod_eq_zero.mp hdvd_N, Nat.dvd_iff_mod_eq_zero.mp hdvd_k] at hlt_i
          lia
        · have hps_lt : p ^ s < p ^ i := Nat.pow_lt_pow_right hp.one_lt hsi
          have hN_mod : (p ^ s + p ^ t) % p ^ i = p ^ s := by
            obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p hit.le
            rw [hc, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hps_lt]
          have hk_mod : k % p ^ i = p ^ s := by
            dsimp [k]
            obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p (show i ≤ t - 1 by lia)
            rw [hc, mul_left_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hps_lt]
          rw [hN_mod, hk_mod] at hlt_i
          lia
      · intro hi_eq
        rw [hi_eq]
        refine ⟨⟨ht1, Nat.lt_succ_self t⟩, ?_⟩
        have hps_lt : p ^ s < p ^ t := Nat.pow_lt_pow_right hp.one_lt hst
        have hN_mod : (p ^ s + p ^ t) % p ^ t = p ^ s := by
          rw [add_comm]
          conv_lhs => arg 1; arg 1; rw [← mul_one (p ^ t)]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hps_lt]
        have hk_mod : k % p ^ t = k := Nat.mod_eq_of_lt hk_lt_pt
        rw [hN_mod, hk_mod]
        have hm1 : 0 < (m - 1) * p ^ (t - 1) := Nat.mul_pos (by lia) (Nat.pow_pos hp.pos)
        dsimp [k]
        lia
    rw [hfilt, Finset.card_singleton]
  exact ⟨k, hk0, hkN, hmk, (kummer_valuation hp hkN.le).trans hborrow⟩

private lemma one_one_sub_one_witness {m N p : ℕ} (hm : 3 ≤ m) (hlt : m < N) (hp : p.Prime)
    (hpm : (p : ℤ) ≡ -1 [ZMOD m]) (hp_eq : p = m - 1)
    (hAB : (evenDigitSum p N, oddDigitSum p N) = (1, 1)) :
    ∃ k, 0 < k ∧ k < N ∧ m ∣ k ∧ padicValNat p (N.choose k) = 2 := by
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨hev1, hodd1⟩ := Prod.mk.inj hAB
  obtain ⟨s, t, hst, hpar, hN_eq⟩ := eq_pow_add_pow_of_digitSums_eq_one_one hp2 N hev1 hodd1
  have ht2 : 2 ≤ t := by
    by_contra ht1
    have hs0 : s = 0 := by lia
    have ht1' : t = 1 := by lia
    rw [hs0, ht1', pow_zero, pow_one] at hN_eq
    lia
  let k := p ^ (t - 1) + p ^ (t - 2)
  have hk0 : 0 < k := by positivity
  have hk_lt_pt : k < p ^ t := by
    have hpt2_lt : p ^ (t - 2) < p ^ (t - 1) := Nat.pow_lt_pow_right hp.one_lt (by lia)
    have h1 : k < 2 * p ^ (t - 1) := by dsimp [k]; lia
    have h2 : 2 * p ^ (t - 1) ≤ p * p ^ (t - 1) := Nat.mul_le_mul_right _ hp2
    have h3 : p * p ^ (t - 1) = p ^ t := by
      conv_rhs => rw [show t = (t - 1) + 1 by lia, pow_succ']
    exact h1.trans_le (h2.trans_eq h3)
  have hkN : k < N := by
    rw [hN_eq]
    lia
  have hmk : m ∣ k := by
    rw [← Int.natCast_dvd_natCast]
    apply int_dvd_of_zmodeq_zero
    apply zmodeq_neg_one_pow_add hpm
    have hsucc : t - 1 = (t - 2) + 1 := by lia
    rw [hsucc, Nat.even_add_one]
  have hborrow : borrowCount p N k = 2 := by
    rw [borrowCount_def, hN_eq, log_pow_add_pow hp2 hst]
    have hfilt : (Finset.Ico 1 (t + 1)).filter
        (fun i ↦ (p ^ s + p ^ t) % p ^ i < k % p ^ i) = {t - 1, t} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hi1, hit1⟩, hlt_i⟩
        by_contra hne
        have hi_le : i ≤ t - 2 := by lia
        have hdvd_k : p ^ i ∣ k := by
          dsimp [k]
          exact dvd_add (Nat.pow_dvd_pow p (by lia)) (Nat.pow_dvd_pow p hi_le)
        rw [Nat.dvd_iff_mod_eq_zero.mp hdvd_k] at hlt_i
        lia
      · rintro (hi_eq | hi_eq)
        · rw [hi_eq]
          refine ⟨⟨by lia, by lia⟩, ?_⟩
          have hpt2_lt : p ^ (t - 2) < p ^ (t - 1) := Nat.pow_lt_pow_right hp.one_lt (by lia)
          have hk_mod : k % p ^ (t - 1) = p ^ (t - 2) := by
            dsimp [k]
            conv_lhs => arg 1; arg 1; rw [← mul_one (p ^ (t - 1))]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hpt2_lt]
          rw [hk_mod]
          by_cases hs_eq : s = t - 1
          · have hdvd_N : p ^ (t - 1) ∣ p ^ s + p ^ t :=
              dvd_add (Nat.pow_dvd_pow p (by lia)) (Nat.pow_dvd_pow p (by lia))
            rw [Nat.dvd_iff_mod_eq_zero.mp hdvd_N]
            exact Nat.pow_pos hp.pos
          · have hs_ne_t2 : s ≠ t - 2 := by
              intro hs2
              have hev_eq : Even s ↔ Even t := by
                have ht_eq : t = (t - 2) + 2 := by lia
                rw [hs2]
                conv_rhs => rw [ht_eq]
                rw [Nat.even_add]
                simp
              rcases Nat.even_or_odd t with ht | ht
              · exact hpar.mp (hev_eq.mpr ht) ht
              · have hnt : ¬ Even t := Nat.not_even_iff_odd.mpr ht
                exact hnt (hev_eq.mp (hpar.mpr hnt))
            have hs_le : s ≤ t - 3 := by lia
            have hps_lt_t2 : p ^ s < p ^ (t - 2) := Nat.pow_lt_pow_right hp.one_lt (by lia)
            have hps_lt_t1 : p ^ s < p ^ (t - 1) := hps_lt_t2.trans hpt2_lt
            have hN_mod : (p ^ s + p ^ t) % p ^ (t - 1) = p ^ s := by
              obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p (show t - 1 ≤ t by lia)
              rw [hc, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hps_lt_t1]
            rwa [hN_mod]
        · rw [hi_eq]
          refine ⟨⟨by lia, Nat.lt_succ_self t⟩, ?_⟩
          have hps_lt : p ^ s < p ^ t := Nat.pow_lt_pow_right hp.one_lt hst
          have hN_mod : (p ^ s + p ^ t) % p ^ t = p ^ s := by
            rw [add_comm]
            conv_lhs => arg 1; arg 1; rw [← mul_one (p ^ t)]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hps_lt]
          have hk_mod : k % p ^ t = k := Nat.mod_eq_of_lt hk_lt_pt
          rw [hN_mod, hk_mod]
          have hps_le : p ^ s ≤ p ^ (t - 1) := Nat.pow_le_pow_right hp.pos (by lia)
          have hpos : 0 < p ^ (t - 2) := Nat.pow_pos hp.pos
          dsimp [k]
          lia
    rw [hfilt, Finset.card_pair (by lia)]
  exact ⟨k, hk0, hkN, hmk, (kummer_valuation hp hkN.le).trans hborrow⟩

private lemma one_one_sub_one_lower {m N p : ℕ} (hm : 3 ≤ m) (hlt : m < N) (hp : p.Prime)
    (hpm : (p : ℤ) ≡ -1 [ZMOD m]) (hp_eq : p = m - 1)
    (hAB : (evenDigitSum p N, oddDigitSum p N) = (1, 1))
    (hmin : ¬ ∃ ab, IsProperSignedZeroSumBelow m (evenDigitSum p N, oddDigitSum p N) ab) :
    ∀ k, 0 < k → k < N → m ∣ k → 2 ≤ padicValNat p (N.choose k) := by
  intro k hk0 hkN hmk
  have hge1 : 1 ≤ padicValNat p (N.choose k) :=
    one_le_padicValNat_choose_of_not_exists_proper hm hlt hp hpm hmin hk0 hkN hmk
  by_contra hlt2
  have hval1 : padicValNat p (N.choose k) = 1 := by lia
  have hcarry1 : carryCount p N k = 1 := (kummer_valuation_carry hp hkN.le).symm.trans hval1
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨hev1, hodd1⟩ := Prod.mk.inj hAB
  obtain ⟨s, t, hst, hpar, hN_eq⟩ := eq_pow_add_pow_of_digitSums_eq_one_one hp2 N hev1 hodd1
  have hlog : Nat.log p N = t := by
    rw [hN_eq]
    exact log_pow_add_pow hp2 hst
  rw [carryCount_def, hlog, Finset.card_eq_one] at hcarry1
  obtain ⟨b, hb_eq⟩ := hcarry1
  have hb_mem : b ∈ Finset.Ico 1 (t + 1) := by
    have hmem : b ∈ (Finset.Ico 1 (t + 1)).filter
        (fun i ↦ p ^ i ≤ k % p ^ i + (N - k) % p ^ i) := by
      rw [hb_eq]
      exact Finset.mem_singleton_self b
    exact (Finset.mem_filter.mp hmem).1
  have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb_mem).1
  have hbt : b ≤ t := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hb_mem).2
  have hcarry_iff : ∀ j, p ^ j ≤ k % p ^ j + (N - k) % p ^ j ↔ j = b := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [pow_zero, Nat.mod_one, add_zero]
      constructor
      · intro h; lia
      · intro h; lia
    · by_cases hjt : j ≤ t
      · have hj_mem : j ∈ Finset.Ico 1 (t + 1) := Finset.mem_Ico.mpr ⟨hj0, by lia⟩
        have hmem_iff : j ∈ (Finset.Ico 1 (t + 1)).filter
            (fun i ↦ p ^ i ≤ k % p ^ i + (N - k) % p ^ i) ↔ j = b := by
          rw [hb_eq, Finset.mem_singleton]
        rw [Finset.mem_filter] at hmem_iff
        exact ⟨fun h ↦ hmem_iff.mp ⟨hj_mem, h⟩, fun h ↦ (hmem_iff.mpr h).2⟩
      · have htj : t < j := Nat.not_le.mp hjt
        have hN_lt_pj : N < p ^ j := by
          have h1 : N < p ^ (t + 1) := by
            rw [hN_eq]
            have hps_lt : p ^ s < p ^ t := Nat.pow_lt_pow_right hp.one_lt hst
            have h2 : p ^ s + p ^ t < 2 * p ^ t := by lia
            have h3 : 2 * p ^ t ≤ p * p ^ t := Nat.mul_le_mul_right _ hp2
            rw [pow_succ']
            exact h2.trans_le h3
          exact h1.trans_le (Nat.pow_le_pow_right hp.pos htj)
        have hk_lt_pj : k < p ^ j := hkN.trans hN_lt_pj
        have hNk_lt_pj : N - k < p ^ j := (Nat.sub_le N k).trans_lt hN_lt_pj
        rw [Nat.mod_eq_of_lt hk_lt_pj, Nat.mod_eq_of_lt hNk_lt_pj,
          Nat.add_sub_cancel' hkN.le]
        constructor
        · intro h; lia
        · intro h; lia
  let c : ℕ → ℕ := fun j ↦ if j = b then 1 else 0
  have hmod_sum : ∀ j, k % p ^ j + (N - k) % p ^ j = N % p ^ j + p ^ j * c j := by
    intro j
    have hpow_pos : 0 < p ^ j := Nat.pow_pos hp.pos
    have hN_mod : N % p ^ j = (k % p ^ j + (N - k) % p ^ j) % p ^ j := by
      conv_lhs => rw [← Nat.add_sub_cancel' hkN.le, Nat.add_mod]
    have hS_lt : k % p ^ j + (N - k) % p ^ j < 2 * p ^ j := by
      have := Nat.mod_lt k hpow_pos
      have := Nat.mod_lt (N - k) hpow_pos
      lia
    by_cases hjb : j = b
    · have hc1 : c j = 1 := ite_eq_left hjb
      have hle : p ^ j ≤ k % p ^ j + (N - k) % p ^ j := (hcarry_iff j).mpr hjb
      have hdiv : (k % p ^ j + (N - k) % p ^ j) / p ^ j = 1 := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpow_pos).mpr (by lia))
        · exact (Nat.le_div_iff_mul_le hpow_pos).mpr (by lia)
      have hdm := (Nat.div_add_mod (k % p ^ j + (N - k) % p ^ j) (p ^ j)).symm
      rw [hdiv, mul_one, ← hN_mod] at hdm
      rw [hc1, mul_one, hdm, add_comm]
    · have hc0 : c j = 0 := ite_eq_right hjb
      have hlt : k % p ^ j + (N - k) % p ^ j < p ^ j :=
        Nat.not_le.mp (fun h ↦ hjb ((hcarry_iff j).mp h))
      rw [hc0, mul_zero, add_zero, hN_mod, Nat.mod_eq_of_lt hlt]
  have hrec : ∀ j, (Nat.digits p k).getD j 0 + (Nat.digits p (N - k)).getD j 0 + c j =
      (Nat.digits p N).getD j 0 + p * c (j + 1) := by
    intro j
    have hpow_pos : 0 < p ^ j := Nat.pow_pos hp.pos
    rw [Nat.getD_digits k j hp2, Nat.getD_digits (N - k) j hp2, Nat.getD_digits N j hp2]
    apply Nat.eq_of_mul_eq_mul_left hpow_pos
    have hcalc : p ^ j * (k / p ^ j % p + (N - k) / p ^ j % p + c j) + N % p ^ j =
        p ^ j * (N / p ^ j % p + p * c (j + 1)) + N % p ^ j := by
      calc
        p ^ j * (k / p ^ j % p + (N - k) / p ^ j % p + c j) + N % p ^ j
            = p ^ j * (k / p ^ j % p) + p ^ j * ((N - k) / p ^ j % p) +
                (N % p ^ j + p ^ j * c j) := by ring
        _ = (p ^ j * (k / p ^ j % p) + k % p ^ j) +
              (p ^ j * ((N - k) / p ^ j % p) + (N - k) % p ^ j) := by
            rw [← hmod_sum j]; ring
        _ = k % p ^ (j + 1) + (N - k) % p ^ (j + 1) := by
            rw [← mod_pow_succ_eq hp.pos k j, ← mod_pow_succ_eq hp.pos (N - k) j]
        _ = N % p ^ (j + 1) + p ^ (j + 1) * c (j + 1) := hmod_sum (j + 1)
        _ = (p ^ j * (N / p ^ j % p) + N % p ^ j) + p ^ (j + 1) * c (j + 1) := by
            rw [mod_pow_succ_eq hp.pos N j]
        _ = p ^ j * (N / p ^ j % p + p * c (j + 1)) + N % p ^ j := by
            rw [pow_succ']; ring
    exact Nat.add_right_cancel hcalc
  have hdigN : ∀ j, (Nat.digits p N).getD j 0 =
      (if j = s then 1 else 0) + (if j = t then 1 else 0) := by
    intro j
    rw [hN_eq]
    exact digits_getD_pow_add_pow hp2 hst
  have hrec_b := hrec b
  have hcb : c b = 1 := ite_eq_left rfl
  have hcb1 : c (b + 1) = 0 := ite_eq_right (by lia)
  rw [hcb, hcb1, mul_zero, add_zero] at hrec_b
  have hdb_ge1 : 1 ≤ (Nat.digits p N).getD b 0 := by lia
  have hb_st : b = s ∨ b = t := by
    rw [hdigN b] at hdb_ge1
    by_contra hnot
    simp only [not_or] at hnot
    rw [ite_eq_right hnot.1, ite_eq_right hnot.2] at hdb_ge1
    lia
  have hdb_eq1 : (Nat.digits p N).getD b 0 = 1 := by
    rw [hdigN b]
    rcases hb_st with rfl | rfl <;> split_ifs <;> lia
  have hdk_b : (Nat.digits p k).getD b 0 = 0 := by lia
  let u := if b = s then t else s
  have hbu_ne : b ≠ u := by
    dsimp [u]
    rcases hb_st with rfl | rfl <;> split_ifs <;> lia
  have hpar_bu : Even b ↔ ¬ Even u := by
    by_cases hbs : b = s
    · have hu : u = t := ite_eq_left hbs
      rw [hbs, hu]
      exact hpar
    · have hbt' : b = t := hb_st.resolve_left hbs
      have hu : u = s := ite_eq_right hbs
      rw [hbt', hu]
      constructor
      · intro ht hs
        exact hpar.mp hs ht
      · intro hns
        by_contra hnt
        exact hns (hpar.mpr hnt)
  have hdigN_iff : ∀ j, (Nat.digits p N).getD j 0 =
      (if j = b then 1 else 0) + (if j = u then 1 else 0) := by
    intro j
    rw [hdigN j]
    by_cases hbs : b = s
    · have hu : u = t := ite_eq_left hbs
      rw [hbs, hu]
    · have hbt' : b = t := hb_st.resolve_left hbs
      have hu : u = s := ite_eq_right hbs
      rw [hbt', hu, add_comm]
  have hdu_eq1 : (Nat.digits p N).getD u 0 = 1 := by
    rw [hdigN_iff u, ite_eq_right hbu_ne.symm, ite_eq_left rfl]
  have hrec_prev := hrec (b - 1)
  have hc_prev : c (b - 1) = 0 := ite_eq_right (by lia)
  have hc_prev_succ : c (b - 1 + 1) = 1 := by
    have hsucc : b - 1 + 1 = b := by lia
    rw [hsucc, hcb]
  rw [hc_prev, add_zero, hc_prev_succ, mul_one] at hrec_prev
  have hdk_prev_lt : (Nat.digits p k).getD (b - 1) 0 < p := digit_getD_lt hp2
  have hdNk_prev_lt : (Nat.digits p (N - k)).getD (b - 1) 0 < p := digit_getD_lt hp2
  have hdk_zero_of_outside : ∀ j, j ≠ b - 1 → j ≠ u → (Nat.digits p k).getD j 0 = 0 := by
    intro j hjb1 hju
    by_cases hjb : j = b
    · exact hjb ▸ hdk_b
    · have hrec_j := hrec j
      have hcj : c j = 0 := ite_eq_right hjb
      have hcj1 : c (j + 1) = 0 := ite_eq_right (by lia)
      have hdjN : (Nat.digits p N).getD j 0 = 0 := by
        rw [hdigN_iff j, ite_eq_right hjb, ite_eq_right hju]
      rw [hcj, hcj1, hdjN, add_zero, mul_zero, add_zero] at hrec_j
      lia
  have hsz_k : IsSignedZeroSum m (evenDigitSum p k, oddDigitSum p k) :=
    (dvd_iff_isSignedZeroSum_digitSums hpm).mp hmk
  rw [isSignedZeroSum_iff] at hsz_k
  by_cases hub : u = b - 1
  · have hdk_prev_pos : 0 < (Nat.digits p k).getD (b - 1) 0 := by
      rw [← hub, hdu_eq1] at hrec_prev
      lia
    have hsupp : ∀ j, j ≠ b - 1 → (Nat.digits p k).getD j 0 = 0 := by
      intro j hj
      exact hdk_zero_of_outside j hj (hub ▸ hj)
    have hsums := digitSums_of_support_singleton (p := p) (x := k) (j₀ := b - 1) hsupp
    have hm_dvd_digit : m ∣ (Nat.digits p k).getD (b - 1) 0 := by
      rcases Nat.even_or_odd (b - 1) with hev | hodd
      · obtain ⟨he_eq, ho_eq⟩ := hsums.1 hev
        rw [he_eq, ho_eq, Int.natCast_zero, sub_zero] at hsz_k
        exact Int.ofNat_dvd.mp hsz_k
      · obtain ⟨he_eq, ho_eq⟩ := hsums.2 hodd
        rw [he_eq, ho_eq, Int.natCast_zero, zero_sub] at hsz_k
        exact Int.ofNat_dvd.mp (dvd_neg.mp hsz_k)
    have hm_le := Nat.le_of_dvd hdk_prev_pos hm_dvd_digit
    lia
  · have hdN_prev : (Nat.digits p N).getD (b - 1) 0 = 0 := by
      rw [hdigN_iff (b - 1), ite_eq_right (by lia), ite_eq_right (Ne.symm hub)]
    rw [hdN_prev, zero_add] at hrec_prev
    have hdk_prev_pos : 0 < (Nat.digits p k).getD (b - 1) 0 := by lia
    have hrec_u := hrec u
    have hcu : c u = 0 := ite_eq_right hbu_ne.symm
    have hcu1 : c (u + 1) = 0 := ite_eq_right (by lia)
    rw [hcu, add_zero, hcu1, mul_zero, add_zero, hdu_eq1] at hrec_u
    have hdk_u_le1 : (Nat.digits p k).getD u 0 ≤ 1 := by lia
    have hpar_prev_u : Even (b - 1) ↔ Even u := by
      obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by lia⟩
      rw [hb', Nat.add_sub_cancel]
      rw [hb', Nat.even_add_one] at hpar_bu
      exact not_iff_not.mp hpar_bu
    have hsums := digitSums_of_support_pair_same_parity (p := p) (x := k) (j₁ := b - 1) (j₂ := u)
      (Ne.symm hub) hpar_prev_u hdk_zero_of_outside
    let dsum := (Nat.digits p k).getD (b - 1) 0 + (Nat.digits p k).getD u 0
    have hdsum_pos : 0 < dsum := by dsimp [dsum]; lia
    have hdsum_le_p : dsum ≤ p := by dsimp [dsum]; lia
    have hm_dvd_dsum : m ∣ dsum := by
      dsimp [dsum]
      rcases Nat.even_or_odd (b - 1) with hev | hodd
      · obtain ⟨he_eq, ho_eq⟩ := hsums.1 hev
        rw [he_eq, ho_eq, Int.natCast_zero, sub_zero] at hsz_k
        exact Int.ofNat_dvd.mp hsz_k
      · obtain ⟨he_eq, ho_eq⟩ := hsums.2 hodd
        rw [he_eq, ho_eq, Int.natCast_zero, zero_sub] at hsz_k
        exact Int.ofNat_dvd.mp (dvd_neg.mp hsz_k)
    have hm_le := Nat.le_of_dvd hdsum_pos hm_dvd_dsum
    lia

/-! ### 4. Main Minus-One Valuation Theorems -/

/-- The minus-one valuation formula: for $m \ge 3$, $m \mid N$, $m < N$, and prime
$p \equiv -1 \pmod m$, the $p$-adic valuation of $G(N; m)$ equals `minusOneFormula m p N`. -/
theorem minus_one_valuation {m N p : ℕ} (hm : 3 ≤ m) (hN : m ∣ N) (hlt : m < N) (hp : p.Prime)
    (hpm : (p : ℤ) ≡ -1 [ZMOD m]) :
    padicValNat p (restrictedBinomGcd N m) = minusOneFormula m p N := by
  have hm0 : 0 < m := by lia
  have hN0 : 0 < N := by lia
  by_cases hprop : ∃ ab, IsProperSignedZeroSumBelow m (evenDigitSum p N, oddDigitSum p N) ab
  · have hval0 : padicValNat p (restrictedBinomGcd N m) = 0 :=
      (padicValNat_restrictedBinomGcd_eq_zero_iff hm hlt hp hpm).mpr hprop
    have hnot_min : ¬ ((evenDigitSum p N, oddDigitSum p N) = (1, 1) ∨
        (evenDigitSum p N, oddDigitSum p N) = (m, 0) ∨
        (evenDigitSum p N, oddDigitSum p N) = (0, m)) := by
      rw [← minimal_isSignedZeroSum_iff hm (evenDigitSum p N, oddDigitSum p N)]
      exact fun ⟨_, _, hno⟩ ↦ hno hprop
    push Not at hnot_min
    rw [hval0, minusOneFormula_of_ne hnot_min.1 hnot_min.2.1 hnot_min.2.2]
  · have hsz : IsSignedZeroSum m (evenDigitSum p N, oddDigitSum p N) :=
      (dvd_iff_isSignedZeroSum_digitSums hpm).mp hN
    have hne0 : (evenDigitSum p N, oddDigitSum p N) ≠ (0, 0) :=
      digitSums_ne_zero_of_pos hN0
    have hmin_shape := eq_of_minimal_isSignedZeroSum hm hsz hne0 hprop
    have hlow1 : ∀ k, 0 < k → k < N → m ∣ k → 1 ≤ padicValNat p (N.choose k) :=
      fun k hk0 hkN hmk ↦
        one_le_padicValNat_choose_of_not_exists_proper hm hlt hp hpm hprop hk0 hkN hmk
    have hdich := eq_sub_one_or_lt_of_prime_zmodeq_neg_one hm hp hpm
    rcases hmin_shape with h11 | hm0' | h0m
    · rcases hdich with hp_eq | hmp
      · rw [minusOneFormula_of_one_one_sub_one h11 hp_eq]
        refine padicValNat_restrictedBinomGcd_eq_of_le_of_exists hp hm0 hlt ?_ ?_
        · exact one_one_sub_one_lower hm hlt hp hpm hp_eq h11 hprop
        · obtain ⟨k, hk0, hkN, hmk, hk2⟩ := one_one_sub_one_witness hm hlt hp hpm hp_eq h11
          exact ⟨k, hk0, hkN, hmk, hk2.le⟩
      · rw [minusOneFormula_of_one_one_lt h11 hmp]
        refine padicValNat_restrictedBinomGcd_eq_of_le_of_exists hp hm0 hlt hlow1 ?_
        obtain ⟨k, hk0, hkN, hmk, hk1⟩ := one_one_lt_witness hm hp hpm hmp h11
        exact ⟨k, hk0, hkN, hmk, hk1.le⟩
    · have hpar : (evenDigitSum p N, oddDigitSum p N) = (m, 0) ∨
          (evenDigitSum p N, oddDigitSum p N) = (0, m) := Or.inl hm0'
      rw [minusOneFormula_of_one_parity hpar]
      refine padicValNat_restrictedBinomGcd_eq_of_le_of_exists hp hm0 hlt hlow1 ?_
      rcases hdich with hp_eq | hmp
      · obtain ⟨k, hk0, hkN, hmk, hk1⟩ := one_parity_sub_one_witness hm hp hpm hp_eq hpar
        exact ⟨k, hk0, hkN, hmk, hk1.le⟩
      · obtain ⟨k, hk0, hkN, hmk, hk1⟩ := one_parity_lt_witness hm hN hlt hp hpm hmp hpar
        exact ⟨k, hk0, hkN, hmk, hk1.le⟩
    · have hpar : (evenDigitSum p N, oddDigitSum p N) = (m, 0) ∨
          (evenDigitSum p N, oddDigitSum p N) = (0, m) := Or.inr h0m
      rw [minusOneFormula_of_one_parity hpar]
      refine padicValNat_restrictedBinomGcd_eq_of_le_of_exists hp hm0 hlt hlow1 ?_
      rcases hdich with hp_eq | hmp
      · obtain ⟨k, hk0, hkN, hmk, hk1⟩ := one_parity_sub_one_witness hm hp hpm hp_eq hpar
        exact ⟨k, hk0, hkN, hmk, hk1.le⟩
      · obtain ⟨k, hk0, hkN, hmk, hk1⟩ := one_parity_lt_witness hm hN hlt hp hpm hmp hpar
        exact ⟨k, hk0, hkN, hmk, hk1.le⟩

/-- The minus-one valuation formula stated with the modular congruence condition
$p \bmod m = m - 1$. -/
theorem minus_one_valuation_mod {m N p : ℕ} (hm : 3 ≤ m) (hN : m ∣ N) (hlt : m < N)
    (hp : p.Prime) (hpm : p % m = m - 1) :
    padicValNat p (restrictedBinomGcd N m) = minusOneFormula m p N :=
  minus_one_valuation hm hN hlt hp ((zmodeq_neg_one_iff_mod_eq (by lia)).mpr hpm)

end Papers.arxiv_2609_37754

