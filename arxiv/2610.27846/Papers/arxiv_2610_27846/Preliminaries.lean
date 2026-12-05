module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter P. Pálfy, Alex D. Simonyi, "Finite
   groups with large sum of element orders compared to cyclic groups", arXiv:2610.27846,
   https://arxiv.org/abs/2610.27846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27846.Defs

import PaperLib.GroupTheory.ElementOrderSum.SpecificGroups
import Mathlib.Tactic.Positivity

/-!
# Preliminaries, Identities, and Odd-Order Ratio Bounds for `arXiv:2610.27846`

Foundational arithmetic identities, element-order sum inequalities, Lemmas 1 and 2, odd-order
cyclic ratio bounds, and the exact dihedral $\psi'$ formula (including the sharp Table 1 Row 12
repair at $m = 15$) for Pálfy--Simonyi (`arXiv:2610.27846`).

## Main declarations

* `Papers.arxiv_2610_27846.cast_cyclicElementOrderSum_eq_prod_primeFactors`,
  `Papers.arxiv_2610_27846.div_mul_sq_lt_cyclicElementOrderSum_prod`: Eq. `(1)`
  expressing $\psi(n)$ as a prime-factor product and bounding it strictly below by
  $n^2 \prod_{p \mid n} \frac{p}{p + 1}$.
* `Papers.arxiv_2610_27846.cyclicElementOrderSum_mul_ge`,
  `Papers.arxiv_2610_27846.mul_totient_le_cyclicElementOrderSum`,
  `Papers.arxiv_2610_27846.cyclicElementOrderSum_subgroup_div_le`: supermultiplicativity
  $\psi(nm) \ge \psi(n)\psi(m)$, totient lower bound $\psi(n) \ge n\varphi(n)$, and subgroup
  coset-quotient ratio bound.
* `Papers.arxiv_2610_27846.lemma1_pred`, `Papers.arxiv_2610_27846.lemma1_pred_two`:
  Lemma 1, ratios $\psi(p^{k-1})/\psi(p^k)$ and $\psi(p^{k-2})/\psi(p^k)$.
* `Papers.arxiv_2610_27846.elementOrderSum_zmod_prime_pow_prod_prime`,
  `Papers.arxiv_2610_27846.lemma2_normalized_zmod_prime_pow_prod_prime`:
  Lemma 2, exact element-order sum and normalized ratio for
  $C_{p^{k-1}} \times C_p$.
* `Papers.arxiv_2610_27846.odd_div_cyclicElementOrderSum_le_three_div_seven`,
  `Papers.arxiv_2610_27846.odd_div_cyclicElementOrderSum_le_five_div_twentyone`,
  `Papers.arxiv_2610_27846.odd_div_cyclicElementOrderSum_le_seven_div_fortythree`,
  `Papers.arxiv_2610_27846.odd_div_cyclicElementOrderSum_lt_one_div_twelve`,
  `Papers.arxiv_2610_27846.odd_div_cyclicElementOrderSum_le_five_div_fortynine`:
  sharp rational bounds on $m / \psi(m)$ for odd $m$.
* `Papers.arxiv_2610_27846.dihedral_normalizedElementOrderSum_of_odd`,
  `Papers.arxiv_2610_27846.dihedral_fifteen_normalizedElementOrderSum_eq`,
  `Papers.arxiv_2610_27846.dihedral_fifteen_normalizedElementOrderSum_gt`,
  `Papers.arxiv_2610_27846.dihedral_normalizedElementOrderSum_le_sharp`:
  exact $\psi'(D_{2m})$ formula for odd $m$, counterexample $D_{30}$ refuting the $133/333$
  upper bound in Table 1 Row 12, and sharp upper bound $59/147$.

## Source correspondence

Citing `Largesum.tex` (`arXiv:2610.27846`):

* Lines 99--101 (Eq. `\label{psi(n)}`): `cast_cyclicElementOrderSum_eq_prod_primeFactors`,
  `div_mul_sq_lt_cyclicElementOrderSum_prod`.
* Lines 171 (Table 1 Row 12): `dihedral_normalizedElementOrderSum_of_odd`,
  `dihedral_fifteen_normalizedElementOrderSum_gt`, `dihedral_normalizedElementOrderSum_le_sharp`.
* Lines 253--262: `lemma1_pred`, `lemma1_pred_two`.
* Lines 264--278: `elementOrderSum_zmod_prime_pow_prod_prime`,
  `lemma2_normalized_zmod_prime_pow_prod_prime`.
* Line 377: `cyclicElementOrderSum_mul_ge`, `mul_totient_le_cyclicElementOrderSum`.

## Formalization Notes

Table 1 Row 12 (`Largesum.tex:171`) states $\psi'(D_{2m}) \in (1/3, 133/333]$ for odd $m \ge 11$,
which fails at $m = 15$ ($D_{30}$): $\psi'(D_{30}) = 59/147 > 133/333$ (disproved by
`dihedral_fifteen_normalizedElementOrderSum_gt`; sharp bound $59/147$ proved in
`dihedral_normalizedElementOrderSum_le_sharp`).
-/

public section

namespace Papers.arxiv_2610_27846

/-! ### Equation (1) and Basic Cyclic Order-Sum Bounds -/

section EqOneAndBounds

private lemma one_le_factorization_of_mem {n p : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors) :
    1 ≤ n.factorization p :=
  (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
    (Nat.dvd_of_mem_primeFactors hp)

private lemma factorization_eq_zero_of_not_mem {n p : ℕ} (_hn : 0 < n) (hp : p ∉ n.primeFactors) :
    n.factorization p = 0 :=
  Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization n])

/-- Equation `(1)` (`\label{psi(n)}`, `Largesum.tex:100`): for $n > 0$,
$\psi(n) = \prod_{p \in \pi(n)} \frac{p^{2e_p + 1} + 1}{p + 1}$. -/
theorem cast_cyclicElementOrderSum_eq_prod_primeFactors {n : ℕ} (hn : 0 < n) :
    (Nat.cyclicElementOrderSum n : ℚ) =
      ∏ p ∈ n.primeFactors,
        (((p : ℚ) ^ (2 * n.factorization p + 1) + 1) / ((p : ℚ) + 1)) := by
  rw [Nat.cyclicElementOrderSum_eq_prod_primeFactors hn, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  exact (Nat.prime_of_mem_primeFactors hp).cast_cyclicElementOrderSum_pow (n.factorization p)

/-- Equation `(1)` inequality (`\label{psi(n)}`, `Largesum.tex:100`): for $n > 1$,
$n^2 \prod_{p \in \pi(n)} \frac{p}{p + 1} < \psi(n)$. -/
theorem div_mul_sq_lt_cyclicElementOrderSum_prod {n : ℕ} (hn : 1 < n) :
    (n : ℚ) ^ 2 * ∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) + 1)) <
      (Nat.cyclicElementOrderSum n : ℚ) := by
  have hs : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  have hfac_sq :
      (n : ℚ) ^ 2 = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) ^ 2 := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)]
    rw [Nat.cast_prod, Finset.prod_pow]
  have hterm_lt : ∀ p ∈ n.primeFactors,
      ((p : ℚ) / ((p : ℚ) + 1)) * ((p ^ n.factorization p : ℕ) : ℚ) ^ 2 <
        (Nat.cyclicElementOrderSum (p ^ n.factorization p) : ℚ) := fun p hp ↦ by
    rw [(Nat.prime_of_mem_primeFactors hp).cast_cyclicElementOrderSum_pow, div_mul_eq_mul_div]
    have heq : (p : ℚ) * ((p ^ n.factorization p : ℕ) : ℚ) ^ 2 =
        (p : ℚ) ^ (2 * n.factorization p + 1) := by
      push_cast; rw [pow_add, pow_one, ← pow_mul, mul_comm (n.factorization p) 2]; ring
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  calc
    (n : ℚ) ^ 2 * ∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) + 1))
        = ∏ p ∈ n.primeFactors,
            ((p : ℚ) / ((p : ℚ) + 1)) * ((p ^ n.factorization p : ℕ) : ℚ) ^ 2 := by
          rw [mul_comm, hfac_sq, Finset.prod_mul_distrib]
    _ < ∏ p ∈ n.primeFactors, (Nat.cyclicElementOrderSum (p ^ n.factorization p) : ℚ) :=
          Finset.prod_lt_prod_of_nonempty₀ (fun p hp ↦ by
            have := (Nat.prime_of_mem_primeFactors hp).pos; positivity) hterm_lt hs
    _ = (Nat.cyclicElementOrderSum n : ℚ) := by
          rw [Nat.cyclicElementOrderSum_eq_prod_primeFactors (by omega), Nat.cast_prod]

private lemma prime_pow_cyclicElementOrderSum_mul_le {p a b : ℕ} (hp : p.Prime) :
    Nat.cyclicElementOrderSum (p ^ a) * Nat.cyclicElementOrderSum (p ^ b) ≤
      Nat.cyclicElementOrderSum (p ^ (a + b)) := by
  have hp_pos : 0 < (p + 1) * (p + 1) := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hp_pos
  have h1 : (p + 1) * (p + 1) *
      (Nat.cyclicElementOrderSum (p ^ a) * Nat.cyclicElementOrderSum (p ^ b)) =
      ((p + 1) * Nat.cyclicElementOrderSum (p ^ a)) *
        ((p + 1) * Nat.cyclicElementOrderSum (p ^ b)) := by ring
  have h2 : (p + 1) * (p + 1) * Nat.cyclicElementOrderSum (p ^ (a + b)) =
      (p + 1) * ((p + 1) * Nat.cyclicElementOrderSum (p ^ (a + b))) := by ring
  rw [h1, h2, hp.add_one_mul_cyclicElementOrderSum_pow a,
    hp.add_one_mul_cyclicElementOrderSum_pow b,
    hp.add_one_mul_cyclicElementOrderSum_pow (a + b)]
  zify
  have hA : (1 : ℤ) ≤ (p : ℤ) ^ (2 * a) := one_le_pow₀ (by exact_mod_cast hp.pos)
  have hB : (1 : ℤ) ≤ (p : ℤ) ^ (2 * b) := one_le_pow₀ (by exact_mod_cast hp.pos)
  have hpZ : (1 : ℤ) ≤ p := by exact_mod_cast hp.pos
  have hpow_ab : (p : ℤ) ^ (2 * (a + b) + 1) =
      (p : ℤ) * (p : ℤ) ^ (2 * a) * (p : ℤ) ^ (2 * b) := by
    rw [show 2 * (a + b) + 1 = 1 + 2 * a + 2 * b by omega, pow_add, pow_add, pow_one]
  have hpow_a : (p : ℤ) ^ (2 * a + 1) = (p : ℤ) * (p : ℤ) ^ (2 * a) := by
    rw [pow_succ']
  have hpow_b : (p : ℤ) ^ (2 * b + 1) = (p : ℤ) * (p : ℤ) ^ (2 * b) := by
    rw [pow_succ']
  rw [hpow_ab, hpow_a, hpow_b]
  nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]

/-- Supermultiplicativity $\psi(n) \psi(m) \le \psi(n m)$ for all $n, m > 0$
(`Largesum.tex:377`). -/
theorem cyclicElementOrderSum_mul_ge {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Nat.cyclicElementOrderSum n * Nat.cyclicElementOrderSum m ≤
      Nat.cyclicElementOrderSum (n * m) := by
  have hnm : 0 < n * m := mul_pos hn hm
  rw [Nat.cyclicElementOrderSum_eq_prod_primeFactors hn,
    Nat.cyclicElementOrderSum_eq_prod_primeFactors hm,
    Nat.cyclicElementOrderSum_eq_prod_primeFactors hnm]
  have hn_sub : n.primeFactors ⊆ (n * m).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_right n m) hnm.ne'
  have hm_sub : m.primeFactors ⊆ (n * m).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left m n) hnm.ne'
  have hfn :
      ∏ p ∈ n.primeFactors, Nat.cyclicElementOrderSum (p ^ n.factorization p) =
      ∏ p ∈ (n * m).primeFactors, Nat.cyclicElementOrderSum (p ^ n.factorization p) := by
    refine Finset.prod_subset hn_sub fun p _ hnot ↦ ?_
    simp [factorization_eq_zero_of_not_mem hn hnot]
  have hfm :
      ∏ p ∈ m.primeFactors, Nat.cyclicElementOrderSum (p ^ m.factorization p) =
      ∏ p ∈ (n * m).primeFactors, Nat.cyclicElementOrderSum (p ^ m.factorization p) := by
    refine Finset.prod_subset hm_sub fun p _ hnot ↦ ?_
    simp [factorization_eq_zero_of_not_mem hm hnot]
  rw [hfn, hfm, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  rw [Nat.factorization_mul hn.ne' hm.ne', Finsupp.add_apply]
  exact prime_pow_cyclicElementOrderSum_mul_le (Nat.prime_of_mem_primeFactors hp)

/-- Totient lower bound $n \varphi(n) \le \psi(n)$ for $n > 0$ (`Largesum.tex:377`). -/
theorem mul_totient_le_cyclicElementOrderSum {n : ℕ} (hn : 0 < n) :
    n * n.totient ≤ Nat.cyclicElementOrderSum n := by
  rw [Nat.cyclicElementOrderSum_eq_sum_divisors hn]
  exact Finset.single_le_sum (f := fun d ↦ d * d.totient) (fun _ _ ↦ Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩)

/-- Coset-quotient ratio inequality for subgroups: for any subgroup $K \le H$ of a finite group
$H$, $\psi(|K|) / \psi(|H|) \le 1 / \psi(|H/K|)$ (`Largesum.tex:378, 381-382`). -/
theorem cyclicElementOrderSum_subgroup_div_le {H : Type*} [Group H] [Finite H]
    (K : Subgroup H) :
    (Nat.cyclicElementOrderSum (Nat.card K) : ℚ) /
        (Nat.cyclicElementOrderSum (Nat.card H) : ℚ) ≤
      1 / (Nat.cyclicElementOrderSum (Nat.card (H ⧸ K)) : ℚ) := by
  have hmul : Nat.card K * Nat.card (H ⧸ K) = Nat.card H := by
    rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
  have hle : Nat.cyclicElementOrderSum (Nat.card K) *
      Nat.cyclicElementOrderSum (Nat.card (H ⧸ K)) ≤
      Nat.cyclicElementOrderSum (Nat.card H) := by
    rw [← hmul]
    exact cyclicElementOrderSum_mul_ge Nat.card_pos Nat.card_pos
  have hHpos : (0 : ℚ) < Nat.cyclicElementOrderSum (Nat.card H) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos)
  have hQpos : (0 : ℚ) < Nat.cyclicElementOrderSum (Nat.card (H ⧸ K)) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos)
  rw [div_le_div_iff₀ hHpos hQpos, one_mul]
  exact_mod_cast hle

end EqOneAndBounds

/-! ### Lemma 1 and Lemma 2 -/

section Lemma1AndLemma2

/-- **Lemma 1**, first identity (`\label{L1}`, `Largesum.tex:256`): for a prime $p$ and $k \ge 1$,
$\psi(p^{k-1}) / \psi(p^k) = \frac{1}{p^2} + \frac{p-1}{p^2} \frac{1}{\psi(p^k)}$. -/
theorem lemma1_pred {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (Nat.cyclicElementOrderSum (p ^ (k - 1)) : ℚ) /
        (Nat.cyclicElementOrderSum (p ^ k) : ℚ) =
      1 / (p : ℚ) ^ 2 +
        ((p : ℚ) - 1) / (p : ℚ) ^ 2 * (1 / (Nat.cyclicElementOrderSum (p ^ k) : ℚ)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  rw [hp.cast_cyclicElementOrderSum_pow (k - 1), hp.cast_cyclicElementOrderSum_pow k]
  have hk_pow : (p : ℚ) ^ (2 * k + 1) = (p : ℚ) ^ 2 * (p : ℚ) ^ (2 * (k - 1) + 1) := by
    rw [← pow_add, show 2 + (2 * (k - 1) + 1) = 2 * k + 1 by omega]
  have hden : ((p : ℚ) ^ (2 * k + 1) + 1) / ((p : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hp0, hp1, hden]
  rw [hk_pow]
  ring

/-- **Lemma 1**, second identity (`\label{L1}`, `Largesum.tex:260`): for a prime $p$ and $k \ge 2$,
$\psi(p^{k-2}) / \psi(p^k) = \frac{1}{p^4} + \frac{(p^2+1)(p-1)}{p^4} \frac{1}{\psi(p^k)}$. -/
theorem lemma1_pred_two {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    (Nat.cyclicElementOrderSum (p ^ (k - 2)) : ℚ) /
        (Nat.cyclicElementOrderSum (p ^ k) : ℚ) =
      1 / (p : ℚ) ^ 4 +
        ((p : ℚ) ^ 2 + 1) * ((p : ℚ) - 1) / (p : ℚ) ^ 4 *
          (1 / (Nat.cyclicElementOrderSum (p ^ k) : ℚ)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  rw [hp.cast_cyclicElementOrderSum_pow (k - 2), hp.cast_cyclicElementOrderSum_pow k]
  have hk_pow : (p : ℚ) ^ (2 * k + 1) = (p : ℚ) ^ 4 * (p : ℚ) ^ (2 * (k - 2) + 1) := by
    rw [← pow_add, show 4 + (2 * (k - 2) + 1) = 2 * k + 1 by omega]
  have hden : ((p : ℚ) ^ (2 * k + 1) + 1) / ((p : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hp0, hp1, hden]
  rw [hk_pow]
  ring

private lemma orderOf_multiplicative_prod_prime_pow {p k : ℕ} (hp : p.Prime) (_hk : 2 ≤ k)
    (x : Multiplicative (ZMod (p ^ (k - 1)))) (y : Multiplicative (ZMod p)) :
    orderOf (x, y) = if x = 1 then orderOf y else orderOf x := by
  have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Prod.orderOf_mk]
  split_ifs with hx
  · rw [hx, orderOf_one, Nat.lcm_one_left]
  · have hx_dvd : orderOf x ∣ p ^ (k - 1) := by
      simpa [Nat.card_eq_fintype_card] using orderOf_dvd_natCard x
    obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp hx_dvd
    have hr0 : r ≠ 0 := fun h0 ↦ hx (orderOf_eq_one_iff.mp (by rw [hr, h0, pow_zero]))
    have hp_dvd_x : p ∣ orderOf x := hr ▸ dvd_pow_self p hr0
    have hy_dvd : orderOf y ∣ p := by
      simpa [Nat.card_eq_fintype_card] using orderOf_dvd_natCard y
    rcases (Nat.dvd_prime hp).mp hy_dvd with h1 | hp_y
    · rw [h1, Nat.lcm_one_right]
    · rw [hp_y, Nat.lcm_eq_left hp_dvd_x]

/-- Intermediate sum formula in the proof of **Lemma 2** (`Largesum.tex:275`): for $p$ prime and
$k \ge 2$, $\psi(C_{p^{k-1}} \times C_p) = (\psi(p^{k-1}) - 1) p + (p^2 - p + 1)$. -/
theorem elementOrderSum_zmod_prime_pow_prod_prime {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    Monoid.elementOrderSum (Multiplicative (ZMod (p ^ (k - 1))) × Multiplicative (ZMod p)) =
      (Nat.cyclicElementOrderSum (p ^ (k - 1)) - 1) * p + (p ^ 2 - p + 1) := by
  have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1_le : 1 ≤ Nat.cyclicElementOrderSum (p ^ (k - 1)) :=
    Nat.cyclicElementOrderSum_pos (pow_pos hp.pos (k - 1))
  have hp_le : p ≤ p ^ 2 := by nlinarith [hp.pos]
  have hpsi_p : Nat.cyclicElementOrderSum p = p ^ 2 - p + 1 := by
    have hmul := hp.add_one_mul_cyclicElementOrderSum_pow 1
    rw [pow_one] at hmul
    have hpow3 : p ^ (2 * 1 + 1) + 1 = (p + 1) * (p ^ 2 - p + 1) := by
      zify [hp_le]
      ring
    rw [hpow3] at hmul
    exact Nat.mul_left_cancel (Nat.succ_pos p) hmul
  rw [Monoid.elementOrderSum_eq_sum, Fintype.sum_prod_type]
  have hrow : ∀ x : Multiplicative (ZMod (p ^ (k - 1))),
      ∑ y : Multiplicative (ZMod p), orderOf (x, y) =
        if x = 1 then Nat.cyclicElementOrderSum p else p * orderOf x := fun x ↦ by
    simp_rw [orderOf_multiplicative_prod_prime_pow hp hk]
    split_ifs with hx
    · simp only [Nat.cyclicElementOrderSum_def, Monoid.elementOrderSum_eq_sum]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card,
        smul_eq_mul]
  simp_rw [hrow]
  classical
  rw [← Finset.add_sum_erase Finset.univ
    (fun x : Multiplicative (ZMod (p ^ (k - 1))) ↦
      if x = 1 then Nat.cyclicElementOrderSum p else p * orderOf x)
    (Finset.mem_univ (1 : Multiplicative (ZMod (p ^ (k - 1))))),
    ite_eq_left rfl]
  have herase :
      ∑ x ∈ Finset.univ.erase (1 : Multiplicative (ZMod (p ^ (k - 1)))),
          (if x = 1 then Nat.cyclicElementOrderSum p else p * orderOf x) =
        p * (Nat.cyclicElementOrderSum (p ^ (k - 1)) - 1) := by
    have hcongr :
        ∑ x ∈ Finset.univ.erase (1 : Multiplicative (ZMod (p ^ (k - 1)))),
            (if x = 1 then Nat.cyclicElementOrderSum p else p * orderOf x) =
          p * ∑ x ∈ Finset.univ.erase (1 : Multiplicative (ZMod (p ^ (k - 1)))),
            orderOf x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [ite_eq_right (Finset.mem_erase.mp hx).1]
    have hsplit :
        1 + ∑ x ∈ Finset.univ.erase (1 : Multiplicative (ZMod (p ^ (k - 1)))),
            orderOf x = Nat.cyclicElementOrderSum (p ^ (k - 1)) := by
      rw [Nat.cyclicElementOrderSum_def, Monoid.elementOrderSum_eq_sum,
        ← Finset.add_sum_erase Finset.univ (fun x : Multiplicative (ZMod (p ^ (k - 1))) ↦
          orderOf x) (Finset.mem_univ 1), orderOf_one]
    have hsub_eq :
        ∑ x ∈ Finset.univ.erase (1 : Multiplicative (ZMod (p ^ (k - 1)))), orderOf x =
          Nat.cyclicElementOrderSum (p ^ (k - 1)) - 1 := by omega
    rw [hcongr, hsub_eq]
  rw [herase, hpsi_p]
  ring

/-- **Lemma 2** (`\label{L2}`, `Largesum.tex:264-268`): for a prime $p$ and $k \ge 2$,
$\psi'(C_{p^{k-1}} \times C_p) =
\frac{1}{p} + \frac{(p^2 - p + 1)(p - 1)}{p} \frac{1}{\psi(p^k)}$. -/
theorem lemma2_normalized_zmod_prime_pow_prod_prime {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    Group.normalizedElementOrderSum
        (Multiplicative (ZMod (p ^ (k - 1))) × Multiplicative (ZMod p)) =
      1 / (p : ℚ) +
        (((p : ℚ) ^ 2 - (p : ℚ) + 1) * ((p : ℚ) - 1)) / (p : ℚ) *
          (1 / (Nat.cyclicElementOrderSum (p ^ k) : ℚ)) := by
  have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard :
      Nat.card (Multiplicative (ZMod (p ^ (k - 1))) × Multiplicative (ZMod p)) = p ^ k := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, Fintype.card_multiplicative, ZMod.card, ZMod.card,
      ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [Group.normalizedElementOrderSum_def, hcard, elementOrderSum_zmod_prime_pow_prod_prime hp hk]
  have h1_le : 1 ≤ Nat.cyclicElementOrderSum (p ^ (k - 1)) :=
    Nat.cyclicElementOrderSum_pos (pow_pos hp.pos (k - 1))
  have hp_le : p ≤ p ^ 2 := by nlinarith [hp.pos]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1_le, Nat.cast_add, Nat.cast_sub hp_le]
  push_cast
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  rw [hp.cast_cyclicElementOrderSum_pow (k - 1), hp.cast_cyclicElementOrderSum_pow k]
  have hk_pow : (p : ℚ) ^ (2 * k + 1) = (p : ℚ) ^ 2 * (p : ℚ) ^ (2 * (k - 1) + 1) := by
    rw [← pow_add, show 2 + (2 * (k - 1) + 1) = 2 * k + 1 by omega]
  have hden : ((p : ℚ) ^ (2 * k + 1) + 1) / ((p : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hp0, hp1, hden]
  rw [hk_pow]
  ring

end Lemma1AndLemma2

/-! ### Odd-$m$ Ratio Bounds and Dihedral Formulas -/

section OddBoundsAndDihedral

private lemma prime_pow_div_cyclic_antitone {p k : ℕ} (hp : p.Prime) :
    ((p ^ (k + 1) : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (p ^ (k + 1)) : ℚ) ≤
      ((p ^ k : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (p ^ k) : ℚ) := by
  have h1 : (0 : ℚ) < Nat.cyclicElementOrderSum (p ^ (k + 1)) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos hp.pos _))
  have h0 : (0 : ℚ) < Nat.cyclicElementOrderSum (p ^ k) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos hp.pos _))
  rw [div_le_div_iff₀ h1 h0, hp.cast_cyclicElementOrderSum_pow k,
    hp.cast_cyclicElementOrderSum_pow (k + 1), mul_div_assoc', mul_div_assoc',
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hpk : (1 : ℚ) ≤ (p : ℚ) ^ k := one_le_pow₀ (by linarith)
  have hpk2 : (1 : ℚ) ≤ ((p : ℚ) ^ k) ^ 2 := by nlinarith
  have hpow1 : ((p ^ (k + 1) : ℕ) : ℚ) = (p : ℚ) * (p : ℚ) ^ k := by push_cast; rw [pow_succ']
  have hpow0 : ((p ^ k : ℕ) : ℚ) = (p : ℚ) ^ k := by push_cast; rfl
  have hpow_k : (p : ℚ) ^ (2 * k + 1) = (p : ℚ) * ((p : ℚ) ^ k) ^ 2 := by
    rw [pow_add, pow_one, ← pow_mul, mul_comm 2 k]; ring
  have hpow_succ : (p : ℚ) ^ (2 * (k + 1) + 1) = (p : ℚ) ^ 3 * ((p : ℚ) ^ k) ^ 2 := by
    rw [show 2 * (k + 1) + 1 = 3 + 2 * k by omega, pow_add, ← pow_mul, mul_comm 2 k]
  rw [hpow1, hpow0, hpow_k, hpow_succ]
  have hdiff :
      (p : ℚ) ^ k * ((p : ℚ) ^ 3 * ((p : ℚ) ^ k) ^ 2 + 1) * ((p : ℚ) + 1) -
        (p : ℚ) * (p : ℚ) ^ k * ((p : ℚ) * ((p : ℚ) ^ k) ^ 2 + 1) * ((p : ℚ) + 1) =
      (p : ℚ) ^ k * ((p : ℚ) + 1) * ((p : ℚ) - 1) *
        ((p : ℚ) ^ 2 * ((p : ℚ) ^ k) ^ 2 - 1) := by ring
  have hnonneg :
      0 ≤ (p : ℚ) ^ k * ((p : ℚ) + 1) * ((p : ℚ) - 1) *
        ((p : ℚ) ^ 2 * ((p : ℚ) ^ k) ^ 2 - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by linarith))
      (by nlinarith)
  linarith

private lemma prime_pow_div_cyclic_le_of_le {p a b : ℕ} (hp : p.Prime) (hab : a ≤ b) :
    ((p ^ b : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (p ^ b) : ℚ) ≤
      ((p ^ a : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (p ^ a) : ℚ) := by
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (prime_pow_div_cyclic_antitone hp).trans (ih (Nat.lt_succ_iff.mp hlt))

private lemma prime_pow_div_cyclic_le_one {p k : ℕ} (hp : p.Prime) :
    ((p ^ k : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (p ^ k) : ℚ) ≤ 1 := by
  simpa using prime_pow_div_cyclic_le_of_le hp (Nat.zero_le k)

private lemma nat_div_cyclic_eq_prod_primeFactors {m : ℕ} (hm : 0 < m) :
    (m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ) =
      ∏ p ∈ m.primeFactors,
        ((p ^ m.factorization p : ℕ) : ℚ) /
          (Nat.cyclicElementOrderSum (p ^ m.factorization p) : ℚ) := by
  rw [Nat.cyclicElementOrderSum_eq_prod_primeFactors hm]
  nth_rewrite 1 [Nat.prod_primeFactors_pow_factorization hm.ne']
  rw [Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]

private lemma nat_div_cyclic_le_prime_pow_factor {m p : ℕ} (hm : 0 < m)
    (hp : p ∈ m.primeFactors) :
    (m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ) ≤
      ((p ^ m.factorization p : ℕ) : ℚ) /
        (Nat.cyclicElementOrderSum (p ^ m.factorization p) : ℚ) := by
  rw [nat_div_cyclic_eq_prod_primeFactors hm, ← Finset.mul_prod_erase _ _ hp]
  have hrest :
      ∏ q ∈ m.primeFactors.erase p,
          ((q ^ m.factorization q : ℕ) : ℚ) /
            (Nat.cyclicElementOrderSum (q ^ m.factorization q) : ℚ) ≤ 1 := by
    refine Finset.prod_le_one₀ ?_ ?_
    · intro q hq
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
      have := Nat.cyclicElementOrderSum_pos (pow_pos hqp.pos (m.factorization q))
      positivity
    · intro q hq
      exact prime_pow_div_cyclic_le_one
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))
  have hterm0 : (0 : ℚ) ≤ ((p ^ m.factorization p : ℕ) : ℚ) /
      (Nat.cyclicElementOrderSum (p ^ m.factorization p) : ℚ) := by positivity
  exact (mul_le_mul_of_nonneg_left hrest hterm0).trans_eq (mul_one _)

private lemma prime_div_cyclic_lt_one_div_twelve {p k : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p)
    (hk : 1 ≤ k) :
    ((p ^ k : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (p ^ k) : ℚ) < 1 / 12 := by
  refine lt_of_le_of_lt (prime_pow_div_cyclic_le_of_le hp hk) ?_
  have hp_cast : ((p ^ 1 : ℕ) : ℚ) = (p : ℚ) := by simp
  rw [hp_cast, hp.cast_cyclicElementOrderSum_pow 1, div_div_eq_mul_div]
  have h1 : (0 : ℚ) < (p : ℚ) ^ (2 * 1 + 1) + 1 := by positivity
  rw [div_lt_div_iff₀ h1 (by norm_num : (0 : ℚ) < 12)]
  have hpQ : (13 : ℚ) ≤ p := by exact_mod_cast hp13
  have hring : (p : ℚ) ^ (2 * 1 + 1) + 1 = ((p : ℚ) + 1) * ((p : ℚ) ^ 2 - p + 1) := by ring
  rw [hring]
  nlinarith

private lemma odd_factorization_pos_ge_three {m p : ℕ} (hodd : Odd m)
    (hp : p ∈ m.primeFactors) : 3 ≤ p := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun h2 ↦
    (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ Nat.dvd_of_mem_primeFactors hp))
  have := hp_prime.two_le
  omega

/-- For every odd $m \ge 3$, $m / \psi(m) \le 3 / 7$. -/
theorem odd_div_cyclicElementOrderSum_le_three_div_seven {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    (m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ) ≤ 3 / 7 := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hm1
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 < p := by have := odd_factorization_pos_ge_three hodd hp; omega
  have hfac : 1 ≤ m.factorization p := one_le_factorization_of_mem hm0 hp
  exact (nat_div_cyclic_le_prime_pow_factor hm0 hp).trans
    (hp_prime.pow_div_cyclicElementOrderSum_le hp2 hfac)

/-- For every odd $m \ge 5$, $m / \psi(m) \le 5 / 21$. -/
theorem odd_div_cyclicElementOrderSum_le_five_div_twentyone {m : ℕ} (hm : 5 ≤ m) (hodd : Odd m) :
    (m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ) ≤ 5 / 21 := by
  have hm0 : 0 < m := by omega
  by_cases h3 : 3 ∣ m
  · have hm3 : m ≠ 3 := by omega
    have h9_or : 9 ∣ m ∨ ∃ q, q.Prime ∧ 5 ≤ q ∧ q ∣ m := by
      by_cases h9 : 9 ∣ m
      · exact Or.inl h9
      · obtain ⟨k, hk⟩ := h3
        have hk2 : 1 < k := by nlinarith
        have hk_odd : Odd k := by
          obtain ⟨t, ht⟩ := hodd
          by_contra hev
          obtain ⟨s, rfl⟩ := Nat.not_odd_iff_even.mp hev
          omega
        let q := k.minFac
        have hq : q.Prime := Nat.minFac_prime hk2.ne'
        have hqk : q ∣ k := Nat.minFac_dvd k
        have hq3 : 3 ≤ q := by
          have := hq.two_le
          have hq2 : q ≠ 2 := fun h2 ↦
            (Nat.not_even_iff_odd.mpr hk_odd) (even_iff_two_dvd.mpr (h2 ▸ hqk))
          omega
        have hq_ne3 : q ≠ 3 := fun h3q ↦ h9 (hk ▸ mul_dvd_mul_left 3 (h3q ▸ hqk))
        have hq_ne4 : q ≠ 4 := fun h4q ↦ absurd (h4q ▸ hq) (by decide)
        exact Or.inr ⟨q, hq, by omega, hk ▸ dvd_mul_of_dvd_right hqk 3⟩
    rcases h9_or with h9 | ⟨q, hq, hq5, hqm⟩
    · have hp3 : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hm0.ne'⟩
      have h2f : 2 ≤ m.factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization hm0.ne').mp h9
      refine (nat_div_cyclic_le_prime_pow_factor hm0 hp3).trans
        ((prime_pow_div_cyclic_le_of_le Nat.prime_three h2f).trans ?_)
      rw [Nat.prime_three.cast_cyclicElementOrderSum_pow 2]
      norm_num
    · have hp3 : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hm0.ne'⟩
      have hpq : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqm, hm0.ne'⟩
      have hne : q ≠ 3 := by omega
      rw [nat_div_cyclic_eq_prod_primeFactors hm0, ← Finset.mul_prod_erase _ _ hp3]
      have hq_mem : q ∈ m.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨hne, hpq⟩
      rw [← Finset.mul_prod_erase _ _ hq_mem]
      have hrest :
          ∏ r ∈ (m.primeFactors.erase 3).erase q,
              ((r ^ m.factorization r : ℕ) : ℚ) /
                (Nat.cyclicElementOrderSum (r ^ m.factorization r) : ℚ) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun r _ ↦ by positivity) fun r hr ↦ ?_
        exact prime_pow_div_cyclic_le_one (Nat.prime_of_mem_primeFactors
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))
      have h1_3 : 1 ≤ m.factorization 3 := one_le_factorization_of_mem hm0 hp3
      have h1_q : 1 ≤ m.factorization q := one_le_factorization_of_mem hm0 hpq
      have hle3 : ((3 ^ m.factorization 3 : ℕ) : ℚ) /
          (Nat.cyclicElementOrderSum (3 ^ m.factorization 3) : ℚ) ≤ 3 / 7 := by
        simpa [Nat.cyclicElementOrderSum_three] using
          prime_pow_div_cyclic_le_of_le Nat.prime_three h1_3
      have hleq : ((q ^ m.factorization q : ℕ) : ℚ) /
          (Nat.cyclicElementOrderSum (q ^ m.factorization q) : ℚ) ≤ 5 / 21 := by
        refine (prime_pow_div_cyclic_le_of_le hq h1_q).trans ?_
        have hq_cast : ((q ^ 1 : ℕ) : ℚ) = (q : ℚ) := by simp
        rw [hq_cast, hq.cast_cyclicElementOrderSum_pow 1, div_div_eq_mul_div,
          div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 21)]
        have hqQ : (5 : ℚ) ≤ q := by exact_mod_cast hq5
        have hring : (q : ℚ) ^ (2 * 1 + 1) + 1 = ((q : ℚ) + 1) * ((q : ℚ) ^ 2 - q + 1) := by ring
        rw [hring]; nlinarith
      have hmul1 : ((3 ^ m.factorization 3 : ℕ) : ℚ) /
          (Nat.cyclicElementOrderSum (3 ^ m.factorization 3) : ℚ) *
            (((q ^ m.factorization q : ℕ) : ℚ) /
              (Nat.cyclicElementOrderSum (q ^ m.factorization q) : ℚ)) ≤ (3 / 7) * (5 / 21) :=
        mul_le_mul hle3 hleq (by positivity) (by norm_num)
      calc
        ((3 ^ m.factorization 3 : ℕ) : ℚ) /
            (Nat.cyclicElementOrderSum (3 ^ m.factorization 3) : ℚ) *
          (((q ^ m.factorization q : ℕ) : ℚ) /
            (Nat.cyclicElementOrderSum (q ^ m.factorization q) : ℚ) *
            ∏ r ∈ (m.primeFactors.erase 3).erase q,
              ((r ^ m.factorization r : ℕ) : ℚ) /
                (Nat.cyclicElementOrderSum (r ^ m.factorization r) : ℚ))
            = (((3 ^ m.factorization 3 : ℕ) : ℚ) /
                (Nat.cyclicElementOrderSum (3 ^ m.factorization 3) : ℚ) *
                (((q ^ m.factorization q : ℕ) : ℚ) /
                  (Nat.cyclicElementOrderSum (q ^ m.factorization q) : ℚ))) *
              ∏ r ∈ (m.primeFactors.erase 3).erase q,
                ((r ^ m.factorization r : ℕ) : ℚ) /
                  (Nat.cyclicElementOrderSum (r ^ m.factorization r) : ℚ) := by ring
        _ ≤ (((3 ^ m.factorization 3 : ℕ) : ℚ) /
              (Nat.cyclicElementOrderSum (3 ^ m.factorization 3) : ℚ) *
              (((q ^ m.factorization q : ℕ) : ℚ) /
                (Nat.cyclicElementOrderSum (q ^ m.factorization q) : ℚ))) * 1 :=
          mul_le_mul_of_nonneg_left hrest (by positivity)
        _ ≤ (3 / 7) * (5 / 21) := by linarith
        _ ≤ 5 / 21 := by norm_num
  · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < m)
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp3 : 3 ≤ p := odd_factorization_pos_ge_three hodd hp
    have hp_ne3 : p ≠ 3 := fun h ↦ h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hp_ne4 : p ≠ 4 := fun h ↦ absurd (h ▸ hp_prime) (by decide)
    have hp5 : (5 : ℚ) ≤ p := by exact_mod_cast (by omega : 5 ≤ p)
    have h1p : 1 ≤ m.factorization p := one_le_factorization_of_mem hm0 hp
    refine (nat_div_cyclic_le_prime_pow_factor hm0 hp).trans
      ((prime_pow_div_cyclic_le_of_le hp_prime h1p).trans ?_)
    have hp_cast : ((p ^ 1 : ℕ) : ℚ) = (p : ℚ) := by simp
    rw [hp_cast, hp_prime.cast_cyclicElementOrderSum_pow 1, div_div_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 21)]
    have hring : (p : ℚ) ^ (2 * 1 + 1) + 1 = ((p : ℚ) + 1) * ((p : ℚ) ^ 2 - p + 1) := by ring
    rw [hring]; nlinarith

/-- If every prime factor of odd $m > 0$ lies in $\{3, 5, 7, 11\}$, decompose $m$ into prime
powers of $3, 5, 7, 11$. -/
private lemma odd_small_primes_eq {m : ℕ} (hm : 0 < m)
    (hsub : ∀ p ∈ m.primeFactors, p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11) :
    m = 3 ^ m.factorization 3 * 5 ^ m.factorization 5 * 7 ^ m.factorization 7 *
      11 ^ m.factorization 11 := by
  have hm_eq : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
    Nat.prod_primeFactors_pow_factorization hm.ne'
  have heq :
      ∏ p ∈ m.primeFactors, p ^ m.factorization p =
        ∏ p ∈ ({3, 5, 7, 11} : Finset ℕ), p ^ m.factorization p := by
    refine Finset.prod_subset (fun p hp ↦ ?_) fun p _ hnot ↦ ?_
    · rcases hsub p hp with rfl | rfl | rfl | rfl <;> simp
    · simp [factorization_eq_zero_of_not_mem hm hnot]
  conv_lhs =>
    rw [hm_eq, heq, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

private lemma ratio_three_val (a : ℕ) (ha : a ≤ 2) :
    ((3 ^ a : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (3 ^ a) : ℚ) =
      if a = 0 then 1 else if a = 1 then 3 / 7 else 9 / 61 := by
  interval_cases a
  · simp
  · norm_num [Nat.cyclicElementOrderSum_three]
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    rw [Nat.prime_three.cast_cyclicElementOrderSum_pow 2]
    norm_num

private lemma ratio_prime_le_one_val (p b : ℕ) (hp : p.Prime) (hb : b ≤ 1) :
    ((p ^ b : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (p ^ b) : ℚ) =
      if b = 0 then 1 else (p : ℚ) / (((p : ℚ) ^ 3 + 1) / ((p : ℚ) + 1)) := by
  interval_cases b
  · simp
  · simp only [Nat.one_ne_zero, ↓reduceIte, pow_one]
    have h := hp.cast_cyclicElementOrderSum_pow 1
    rw [pow_one] at h
    rw [h]

private lemma cast_cyclic_prime_one {p : ℕ} (hp : p.Prime) :
    (Nat.cyclicElementOrderSum p : ℚ) = ((p : ℚ) ^ 3 + 1) / ((p : ℚ) + 1) := by
  have h := hp.cast_cyclicElementOrderSum_pow 1
  simpa using h

/-- For every odd $m \ge 1$ with $m \notin \{1, 3, 5, 7, 9, 11, 15\}$, $m / \psi(m) < 1 / 12$. -/
theorem odd_div_cyclicElementOrderSum_lt_one_div_twelve {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m)
    (hne1 : m ≠ 1) (hne3 : m ≠ 3) (hne5 : m ≠ 5) (hne7 : m ≠ 7) (hne9 : m ≠ 9)
    (hne11 : m ≠ 11) (hne15 : m ≠ 15) :
    (m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ) < 1 / 12 := by
  by_cases hbig : ∃ p ∈ m.primeFactors, 13 ≤ p
  · obtain ⟨p, hp, hp13⟩ := hbig
    have hfac : 1 ≤ m.factorization p := one_le_factorization_of_mem hm hp
    exact (nat_div_cyclic_le_prime_pow_factor hm hp).trans_lt
      (prime_div_cyclic_lt_one_div_twelve (Nat.prime_of_mem_primeFactors hp) hp13 hfac)
  · push Not at hbig
    have hsub : ∀ p ∈ m.primeFactors, p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := fun p hp ↦ by
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp3 := odd_factorization_pos_ge_three hodd hp
      have hp12 := hbig p hp
      interval_cases p <;> first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl))
        | exact absurd hp_prime (by decide)
    set a := m.factorization 3; set b := m.factorization 5
    set c := m.factorization 7; set d := m.factorization 11
    have hmeq : m = 3 ^ a * 5 ^ b * 7 ^ c * 11 ^ d := odd_small_primes_eq hm hsub
    have hcop35 : (3 ^ a).Coprime (5 ^ b) :=
      ((by decide : Nat.Coprime 3 5)).pow a b
    have hcop357 : (3 ^ a * 5 ^ b).Coprime (7 ^ c) :=
      (((by decide : Nat.Coprime 3 7)).pow a c).mul_left (((by decide : Nat.Coprime 5 7)).pow b c)
    have hcop35711 : (3 ^ a * 5 ^ b * 7 ^ c).Coprime (11 ^ d) :=
      ((((by decide : Nat.Coprime 3 11)).pow a d).mul_left
        (((by decide : Nat.Coprime 5 11)).pow b d)).mul_left
        (((by decide : Nat.Coprime 7 11)).pow c d)
    have hprod_div :
        (m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ) =
          (((3 ^ a : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (3 ^ a) : ℚ)) *
          (((5 ^ b : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (5 ^ b) : ℚ)) *
          (((7 ^ c : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (7 ^ c) : ℚ)) *
          (((11 ^ d : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (11 ^ d) : ℚ)) := by
      conv_lhs => rw [hmeq]
      rw [hcop35711.cyclicElementOrderSum_mul, hcop357.cyclicElementOrderSum_mul,
        hcop35.cyclicElementOrderSum_mul]
      push_cast; ring
    have ha_bnd : a ≥ 3 → ((3 ^ a : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (3 ^ a) : ℚ) < 1 / 12 :=
      fun ha3 ↦ by
        refine (prime_pow_div_cyclic_le_of_le Nat.prime_three ha3).trans_lt ?_
        rw [Nat.prime_three.cast_cyclicElementOrderSum_pow 3]; norm_num
    have hb_bnd : b ≥ 2 → ((5 ^ b : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (5 ^ b) : ℚ) < 1 / 12 :=
      fun hb2 ↦ by
        refine (prime_pow_div_cyclic_le_of_le (by decide : Nat.Prime 5) hb2).trans_lt ?_
        rw [(by decide : Nat.Prime 5).cast_cyclicElementOrderSum_pow 2]; norm_num
    have hc_bnd : c ≥ 2 → ((7 ^ c : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (7 ^ c) : ℚ) < 1 / 12 :=
      fun hc2 ↦ by
        refine (prime_pow_div_cyclic_le_of_le (by decide : Nat.Prime 7) hc2).trans_lt ?_
        rw [(by decide : Nat.Prime 7).cast_cyclicElementOrderSum_pow 2]; norm_num
    have hd_bnd : d ≥ 2 →
        ((11 ^ d : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (11 ^ d) : ℚ) < 1 / 12 := fun hd2 ↦ by
      refine (prime_pow_div_cyclic_le_of_le (by decide : Nat.Prime 11) hd2).trans_lt ?_
      rw [(by decide : Nat.Prime 11).cast_cyclicElementOrderSum_pow 2]; norm_num
    have hle1_3 : ((3 ^ a : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (3 ^ a) : ℚ) ≤ 1 :=
      prime_pow_div_cyclic_le_one Nat.prime_three
    have hle1_5 : ((5 ^ b : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (5 ^ b) : ℚ) ≤ 1 :=
      prime_pow_div_cyclic_le_one (by decide : Nat.Prime 5)
    have hle1_7 : ((7 ^ c : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (7 ^ c) : ℚ) ≤ 1 :=
      prime_pow_div_cyclic_le_one (by decide : Nat.Prime 7)
    have hle1_11 : ((11 ^ d : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (11 ^ d) : ℚ) ≤ 1 :=
      prime_pow_div_cyclic_le_one (by decide : Nat.Prime 11)
    have hn_3 : (0 : ℚ) ≤ ((3 ^ a : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (3 ^ a) : ℚ) := by
      positivity
    have hn_5 : (0 : ℚ) ≤ ((5 ^ b : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (5 ^ b) : ℚ) := by
      positivity
    have hn_7 : (0 : ℚ) ≤ ((7 ^ c : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (7 ^ c) : ℚ) := by
      positivity
    have hn_11 : (0 : ℚ) ≤ ((11 ^ d : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (11 ^ d) : ℚ) := by
      positivity
    rw [hprod_div]
    by_cases ha3 : 3 ≤ a
    · have := ha_bnd ha3
      nlinarith [mul_le_mul_of_nonneg_right hle1_5 hn_7, mul_nonneg hn_5 hn_7,
        mul_le_mul_of_nonneg_left hle1_11 (mul_nonneg hn_5 hn_7)]
    · by_cases hb2 : 2 ≤ b
      · have := hb_bnd hb2
        nlinarith [mul_nonneg hn_3 hn_7, mul_le_mul_of_nonneg_left hle1_7 hn_3,
          mul_le_mul_of_nonneg_left hle1_11 (mul_nonneg hn_3 hn_7)]
      · by_cases hc2 : 2 ≤ c
        · have := hc_bnd hc2
          nlinarith [mul_nonneg hn_3 hn_5, mul_le_mul_of_nonneg_left hle1_5 hn_3,
            mul_le_mul_of_nonneg_left hle1_11 (mul_nonneg hn_3 hn_5)]
        · by_cases hd2 : 2 ≤ d
          · have := hd_bnd hd2
            nlinarith [mul_nonneg hn_3 hn_5, mul_le_mul_of_nonneg_left hle1_5 hn_3,
              mul_le_mul_of_nonneg_left hle1_7 (mul_nonneg hn_3 hn_5)]
          · rw [ratio_three_val a (by omega),
              ratio_prime_le_one_val 5 b (by decide) (by omega),
              ratio_prime_le_one_val 7 c (by decide) (by omega),
              ratio_prime_le_one_val 11 d (by decide) (by omega)]
            interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
              simp_all <;> norm_num

/-- For every odd $m \ge 7$, $m / \psi(m) \le 7 / 43$. -/
theorem odd_div_cyclicElementOrderSum_le_seven_div_fortythree {m : ℕ} (hm : 7 ≤ m) (hodd : Odd m) :
    (m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ) ≤ 7 / 43 := by
  have h5 : (Nat.cyclicElementOrderSum 5 : ℚ) = 21 := by
    rw [cast_cyclic_prime_one (by decide : Nat.Prime 5)]; norm_num
  have h7 : (Nat.cyclicElementOrderSum 7 : ℚ) = 43 := by
    rw [cast_cyclic_prime_one (by decide : Nat.Prime 7)]; norm_num
  have h9 : (Nat.cyclicElementOrderSum 9 : ℚ) = 61 := by
    rw [show (9 : ℕ) = 3 ^ 2 from rfl, Nat.prime_three.cast_cyclicElementOrderSum_pow 2]; norm_num
  have h11 : (Nat.cyclicElementOrderSum 11 : ℚ) = 111 := by
    rw [cast_cyclic_prime_one (by decide : Nat.Prime 11)]; norm_num
  by_cases he7 : m = 7
  · subst he7; rw [h7]; norm_num
  · by_cases he9 : m = 9
    · subst he9; rw [h9]; norm_num
    · by_cases he11 : m = 11
      · subst he11; rw [h11]; norm_num
      · by_cases he15 : m = 15
        · subst he15
          rw [show (15 : ℕ) = 3 * 5 from rfl,
            (by decide : (3 : ℕ).Coprime 5).cyclicElementOrderSum_mul]
          push_cast
          rw [h5, show (Nat.cyclicElementOrderSum 3 : ℚ) = 7 by norm_num]
          norm_num
        · exact (odd_div_cyclicElementOrderSum_lt_one_div_twelve (by omega) hodd (by omega)
            (by omega) (by omega) he7 he9 he11 he15).le.trans (by norm_num)

/-- For every odd $m \ge 11$, $m / \psi(m) \le 5 / 49$ (achieved uniquely at $m = 15$). -/
theorem odd_div_cyclicElementOrderSum_le_five_div_fortynine {m : ℕ} (hm : 11 ≤ m) (hodd : Odd m) :
    (m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ) ≤ 5 / 49 := by
  have h5 : (Nat.cyclicElementOrderSum 5 : ℚ) = 21 := by
    rw [cast_cyclic_prime_one (by decide : Nat.Prime 5)]; norm_num
  have h11 : (Nat.cyclicElementOrderSum 11 : ℚ) = 111 := by
    rw [cast_cyclic_prime_one (by decide : Nat.Prime 11)]; norm_num
  by_cases he11 : m = 11
  · subst he11; rw [h11]; norm_num
  · by_cases he15 : m = 15
    · subst he15
      rw [show (15 : ℕ) = 3 * 5 from rfl,
        (by decide : (3 : ℕ).Coprime 5).cyclicElementOrderSum_mul]
      push_cast
      rw [h5, show (Nat.cyclicElementOrderSum 3 : ℚ) = 7 by norm_num]
      norm_num
    · exact (odd_div_cyclicElementOrderSum_lt_one_div_twelve (by omega) hodd (by omega)
        (by omega) (by omega) (by omega) (by omega) he11 he15).le.trans (by norm_num)

/-- Exact normalized element-order sum for dihedral groups $D_{2m}$ of order $2m$ with $m$ odd:
$\psi'(D_{2m}) = \frac{1}{3} + \frac{2}{3} \frac{m}{\psi(m)}$ (`Largesum.tex:171`). -/
theorem dihedral_normalizedElementOrderSum_of_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    Group.normalizedElementOrderSum (DihedralGroup m) =
      1 / 3 + 2 / 3 * ((m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)) := by
  have h2cop : (2 : ℕ).Coprime m := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h))
  have hcard : Nat.card (DihedralGroup m) = 2 * m := by
    rw [DihedralGroup.nat_card, mul_comm]
  rw [Group.normalizedElementOrderSum_def, DihedralGroup.elementOrderSum m, hcard,
    h2cop.cyclicElementOrderSum_mul, Nat.cyclicElementOrderSum_two]
  have hm_pos : (0 : ℚ) < Nat.cyclicElementOrderSum m :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos hm)
  push_cast
  field_simp [hm_pos.ne']

/-- For every odd $m \ge 1$, $\psi'(D_{2m}) > 1 / 3$. -/
theorem dihedral_normalizedElementOrderSum_gt_one_div_three {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    1 / 3 < Group.normalizedElementOrderSum (DihedralGroup m) := by
  rw [dihedral_normalizedElementOrderSum_of_odd hm hodd]
  have hm_pos : (0 : ℚ) < Nat.cyclicElementOrderSum m :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos hm)
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  nlinarith [div_pos hmQ hm_pos]

/-- Exact evaluation $\psi'(D_{30}) = 59 / 147$. -/
theorem dihedral_fifteen_normalizedElementOrderSum_eq :
    Group.normalizedElementOrderSum (DihedralGroup 15) = 59 / 147 := by
  have h5 : (Nat.cyclicElementOrderSum 5 : ℚ) = 21 := by
    rw [cast_cyclic_prime_one (by decide : Nat.Prime 5)]; norm_num
  rw [dihedral_normalizedElementOrderSum_of_odd (by omega) (by decide : Odd 15),
    show (15 : ℕ) = 3 * 5 from rfl,
    (by decide : (3 : ℕ).Coprime 5).cyclicElementOrderSum_mul]
  push_cast
  rw [h5, show (Nat.cyclicElementOrderSum 3 : ℚ) = 7 by norm_num]
  norm_num

/-- **Erratum counterexample** (`Largesum.tex:171`, Table 1 Row 12):
$D_{30} = \mathrm{DihedralGroup}\ 15$ has $m = 15 \ge 11$ odd and
$\psi'(D_{30}) = 59 / 147 > 133 / 333$, refuting the upper bound $133/333$ claimed in
Table 1 Row 12. -/
theorem dihedral_fifteen_normalizedElementOrderSum_gt :
    133 / 333 < Group.normalizedElementOrderSum (DihedralGroup 15) := by
  rw [dihedral_fifteen_normalizedElementOrderSum_eq]
  norm_num

/-- **Sharp Table 1 Row 12 upper bound**: for all odd $m \ge 11$, $\psi'(D_{2m}) \le 59 / 147$. -/
theorem dihedral_normalizedElementOrderSum_le_sharp {m : ℕ} (hm : 11 ≤ m) (hodd : Odd m) :
    Group.normalizedElementOrderSum (DihedralGroup m) ≤ 59 / 147 := by
  rw [dihedral_normalizedElementOrderSum_of_odd (by omega) hodd]
  have hle := odd_div_cyclicElementOrderSum_le_five_div_fortynine hm hodd
  linarith

end OddBoundsAndDihedral

/-! ### Shared Subgroup and Action Helpers -/

section SharedGroupHelpers

/-- Every finite cyclic group $C$ contains a subgroup of any divisor $d \mid |C|$. -/
theorem exists_subgroup_card_eq_of_isCyclic {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {d : ℕ} (hd : d ∣ Nat.card C) : ∃ K : Subgroup C, Nat.card K = d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd Nat.card_pos
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp ‹IsCyclic C›
  refine ⟨Subgroup.zpowers (g ^ (Nat.card C / d)), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow, hg]
  have hdiv : Nat.card C / d ∣ Nat.card C := Nat.div_dvd_of_dvd hd
  rw [Nat.gcd_eq_right hdiv, Nat.div_div_self hd (Nat.card_pos (α := C)).ne']

/-- Evaluation of `zmodTwoInvAction` at the nontrivial element of `Multiplicative (ZMod 2)`. -/
theorem zmodTwoInvAction_of_ne_one (m : ℕ) {y : Multiplicative (ZMod 2)} (hy : y ≠ 1) :
    zmodTwoInvAction m y = zmodInvAut m := by
  fin_cases y
  · exact absurd rfl hy
  · exact zmodTwoInvAction_ofAdd_one m

end SharedGroupHelpers

end Papers.arxiv_2610_27846
