module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bidushi Sharma and Dhiren Kumar Basnet,
   "On Consecutive Non-primitive Elements over Finite Fields", arXiv:2608.27318v1,
   https://arxiv.org/abs/2608.27318v1. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Tactic.NormNum.Prime
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Totient Proportions, Non-primitive Elements, and Non-trivial $\ell$-th Powers over Finite Fields

Foundational definitions and Section 1 results for Bidushi Sharma and Dhiren Kumar Basnet,
*On Consecutive Non-primitive Elements over Finite Fields*
(`main.tex`).

## Main declarations

- `FiniteField.totientRatio`: the proportion $\theta_q = \varphi(q - 1) / (q - 1) \in \mathbb{Q}$,
  with Euler product representation, monotonicity on divisor sets, characterizations
  $\theta_q = 1 \iff q = 2$, $\theta_q = (q - 2) / (q - 1) \iff (q - 1)\text{ prime}$,
  $\theta_q = 2 / 3 \iff q = 4$, $\theta_q = 6 / 7 \iff q = 8$, and $\theta_q \ne 8 / 9$.
- `FiniteField.even_card_iff_exists_two_pow`, `FiniteField.even_card_iff_ringChar_eq_two`:
  characteristic-$2$ and $2^k$-order characterizations of even-cardinality finite fields.
- `FiniteField.IsNonPrimitive`, `FiniteField.primitiveFinset`,
  `FiniteField.nonPrimitiveFinset`, `FiniteField.IsNPPair`, `FiniteField.npPairFinset`:
  non-primitive elements of $\mathbb{F}_q^\times$ (excluding $0$, which is neither primitive nor
  non-primitive), consecutive non-primitive pairs $(\beta, \beta + 1)$, proportion lower bounds for
  $\theta_q < 2 / 3$, and characteristic-two symmetry giving at least two NP pairs whenever one
  exists.
- `FiniteField.IsNontrivialPow`, `FiniteField.IsNTLPair`, `FiniteField.ntlSet`,
  `FiniteField.ntlPairFinset`: non-trivial $\ell$-th powers in $\mathbb{F}_q \setminus \{0, 1\}$,
  consecutive $\mathrm{NT}\ell$ pairs, the set $M_\ell(q)$, the implication
  $\mathrm{NT}\ell \implies \mathrm{NP}$ for prime $\ell \mid q - 1$, and `RingEquiv` transport
  identities across isomorphic finite fields.

## Source correspondence

- Abstract & Section 1 (lines 60–101): `FiniteField.totientRatio`, `FiniteField.IsNonPrimitive`,
  `FiniteField.IsNPPair`, `FiniteField.npPairFinset`, `FiniteField.IsNontrivialPow`,
  `FiniteField.IsNTLPair`, `FiniteField.ntlSet`, `FiniteField.isNTLPair_imp_isNPPair`,
  `FiniteField.two_le_card_npPairFinset_of_nonempty`,
  `FiniteField.totientRatio_eq_one_iff`, `FiniteField.totientRatio_eq_sub_two_div_sub_one_iff`,
  `FiniteField.two_mul_card_isNonPrimitive_gt_of_totientRatio_lt`,
  `FiniteField.totientRatio_eq_two_thirds_iff`, `FiniteField.totientRatio_eq_six_sevenths_iff`,
  `FiniteField.totientRatio_ne_eight_ninths`.
- Section 2 (`M_\ell(q)`, line 105): `FiniteField.ntlSet`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2608_27318

namespace FiniteField

/-! ### 1. Euler's totient proportion $\theta_q$ -/

section TotientRatio

/-- The proportion $\theta_q = \varphi(q - 1) / (q - 1) \in \mathbb{Q}$ of primitive elements in
$\mathbb{F}_q^\times$, well-defined and positive for every $q \ge 2$ (and in particular every prime
power). -/
def totientRatio (q : ℕ) : ℚ :=
  (Nat.totient (q - 1) : ℚ) / ((q - 1 : ℕ) : ℚ)

/-- Definitional formula for `FiniteField.totientRatio`. -/
theorem totientRatio_def (q : ℕ) :
    totientRatio q = (Nat.totient (q - 1) : ℚ) / ((q - 1 : ℕ) : ℚ) :=
  rfl

/-- For every `q ≥ 2`, `0 < totientRatio q`. -/
theorem totientRatio_pos {q : ℕ} (hq : 2 ≤ q) : 0 < totientRatio q := by
  have hq1 : 0 < q - 1 := by omega
  have hphi : 0 < Nat.totient (q - 1) := Nat.totient_pos.mpr hq1
  rw [totientRatio_def]
  positivity

/-- For all `q : ℕ`, `totientRatio q ≤ 1`. -/
theorem totientRatio_le_one (q : ℕ) : totientRatio q ≤ 1 := by
  rw [totientRatio_def]
  rcases le_or_gt q 1 with hq | hq
  · have hsub : q - 1 = 0 := by omega
    simp [hsub]
  · have hq1 : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < q - 1)
    rw [div_le_one hq1]
    exact_mod_cast Nat.totient_le (q - 1)

/-- Euler product formula for `totientRatio q`: for `q ≥ 2`,
`totientRatio q = ∏ p ∈ (q - 1).primeFactors, (1 - (p : ℚ)⁻¹)`. -/
theorem totientRatio_eq_prod_primeFactors {q : ℕ} (hq : 2 ≤ q) :
    totientRatio q = ∏ p ∈ (q - 1).primeFactors, (1 - (p : ℚ)⁻¹) := by
  have hne : ((q - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : q - 1 ≠ 0)
  rw [totientRatio_def, Nat.totient_eq_mul_prod_factors (q - 1), mul_div_cancel_left₀ _ hne]

/-- Every subset `S` of `(q - 1).primeFactors` upper-bounds `totientRatio q` by the partial
Euler product over `S`. -/
theorem totientRatio_le_prod_of_subset {q : ℕ} (hq : 2 ≤ q) {S : Finset ℕ}
    (hS : S ⊆ (q - 1).primeFactors) :
    totientRatio q ≤ ∏ p ∈ S, (1 - (p : ℚ)⁻¹) := by
  rw [totientRatio_eq_prod_primeFactors hq, ← Finset.prod_sdiff hS]
  have hnonneg : 0 ≤ ∏ p ∈ S, (1 - (p : ℚ)⁻¹) := by
    refine Finset.prod_nonneg fun p hp ↦ ?_
    have hp1 : (1 : ℚ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (hS hp)).one_lt.le
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ hp1
  have hle_one : 0 ≤ ∏ p ∈ (q - 1).primeFactors \ S, (1 - (p : ℚ)⁻¹) ∧
      ∏ p ∈ (q - 1).primeFactors \ S, (1 - (p : ℚ)⁻¹) ≤ 1 := by
    refine Finset.prod_induction _ (fun x : ℚ ↦ 0 ≤ x ∧ x ≤ 1)
      (fun a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦
        ⟨mul_nonneg ha0 hb0, (mul_le_mul_of_nonneg_right ha1 hb0).trans ((one_mul b).symm ▸ hb1)⟩)
      ⟨zero_le_one, le_rfl⟩ fun p hp ↦ ?_
    have hp1 : (1 : ℚ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)).one_lt.le
    have hp0 : (0 : ℚ) ≤ (p : ℚ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
    exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1), by linarith⟩
  exact mul_le_of_le_one_left hnonneg hle_one.2

@[simp]
theorem totientRatio_two : totientRatio 2 = 1 := by
  norm_num [totientRatio]

@[simp]
theorem totientRatio_four : totientRatio 4 = 2 / 3 := by
  have h3 : Nat.totient 3 = 2 := by decide
  norm_num [totientRatio, h3]

@[simp]
theorem totientRatio_eight : totientRatio 8 = 6 / 7 := by
  have h7 : Nat.totient 7 = 6 := by decide
  norm_num [totientRatio, h7]

@[simp]
theorem totientRatio_sixteen : totientRatio 16 = 8 / 15 := by
  have h15 : Nat.totient 15 = 8 := by decide
  norm_num [totientRatio, h15]

/-- For `q ≥ 2`, `totientRatio q = 1` if and only if `q = 2`. -/
theorem totientRatio_eq_one_iff {q : ℕ} (hq : 2 ≤ q) : totientRatio q = 1 ↔ q = 2 := by
  constructor
  · intro h
    have hq1 : ((q - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : q - 1 ≠ 0)
    rw [totientRatio_def, div_eq_one_iff_eq hq1] at h
    have hnat : Nat.totient (q - 1) = q - 1 := by exact_mod_cast h
    have hle : q - 1 ≤ 1 := by
      by_contra hgt
      exact (Nat.totient_lt (q - 1) (by omega)).ne hnat
    omega
  · rintro rfl
    exact totientRatio_two

/-- For `q ≥ 3`, `totientRatio q = (q - 2) / (q - 1)` if and only if `q - 1` is prime. -/
theorem totientRatio_eq_sub_two_div_sub_one_iff {q : ℕ} (hq : 3 ≤ q) :
    totientRatio q = ((q : ℚ) - 2) / ((q : ℚ) - 1) ↔ (q - 1).Prime := by
  have hq1_pos : 0 < q - 1 := by omega
  have hden : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hne : (q : ℚ) - 1 ≠ 0 := by
    have : (3 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  rw [totientRatio_def, hden, div_eq_div_iff hne hne, mul_eq_mul_right_iff, or_iff_left hne]
  have hnum : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hiff : ((Nat.totient (q - 1) : ℚ) = (q : ℚ) - 2) ↔ Nat.totient (q - 1) = q - 2 := by
    rw [← hnum]
    exact Nat.cast_inj
  rw [hiff, show q - 2 = (q - 1) - 1 by omega]
  exact Nat.totient_eq_iff_prime hq1_pos

private lemma exists_mem_dvd_of_prime_dvd_prod {p : ℕ} (hp : p.Prime) {s : Finset ℕ}
    (hdvd : p ∣ ∏ q ∈ s, q) : ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨q, hqs, hq⟩ := ih hps
      exact ⟨q, Finset.mem_insert_of_mem hqs, hq⟩

private lemma not_prime_sq_dvd_prod_of_primes {p : ℕ} (hp : p.Prime) {s : Finset ℕ}
    (hs : ∀ q ∈ s, q.Prime) : ¬ p * p ∣ ∏ q ∈ s, q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    intro h
    exact hp.not_dvd_one ((Nat.dvd_mul_right p p).trans h)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs_p : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    intro h
    have hp_dvd : p ∣ a * ∏ q ∈ s, q := (Nat.dvd_mul_right p p).trans h
    rcases hp.dvd_mul.mp hp_dvd with hpa | hps
    · have haeq : a = p := (ha_p.dvd_iff_eq hp.ne_one).mp hpa
      subst haeq
      have h_cancel : a ∣ ∏ q ∈ s, q := by
        obtain ⟨k, hk⟩ := h
        refine ⟨k, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
        calc a * ∏ q ∈ s, q = a * a * k := hk
          _ = a * (a * k) := mul_assoc a a k
      obtain ⟨q, hqs, hpq⟩ := exists_mem_dvd_of_prime_dvd_prod hp h_cancel
      have hq_p : q.Prime := hs_p q hqs
      have hqeq : q = a := (hq_p.dvd_iff_eq hp.ne_one).mp hpq
      exact ha (hqeq ▸ hqs)
    · have hnot_pa : ¬ p ∣ a := by
        intro hpa
        have haeq : a = p := (ha_p.dvd_iff_eq hp.ne_one).mp hpa
        subst haeq
        exact exists_mem_dvd_of_prime_dvd_prod hp hps |>.elim fun q ⟨hqs, hpq⟩ ↦
          ha (((hs_p q hqs).dvd_iff_eq hp.ne_one).mp hpq ▸ hqs)
      have hcop : Nat.Coprime (p * p) a :=
        (hp.coprime_iff_not_dvd.mpr hnot_pa).mul_left (hp.coprime_iff_not_dvd.mpr hnot_pa)
      exact ih hs_p (hcop.dvd_of_dvd_mul_left h)

/-- No natural number `q` (and in particular no prime power) satisfies `totientRatio q = 8 / 9`. -/
theorem totientRatio_ne_eight_ninths (q : ℕ) : totientRatio q ≠ 8 / 9 := by
  intro h
  rcases le_or_gt q 1 with hq | hq
  · have hq1 : q - 1 = 0 := by omega
    rw [totientRatio_def, hq1] at h
    norm_num at h
  · have hq1 : ((q - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : q - 1 ≠ 0)
    rw [totientRatio_def, div_eq_div_iff hq1 (by norm_num)] at h
    have hnat : Nat.totient (q - 1) * 9 = 8 * (q - 1) := by exact_mod_cast h
    have hmul := Nat.totient_mul_prod_primeFactors (q - 1)
    set P : ℕ := ∏ p ∈ (q - 1).primeFactors, p
    set Q : ℕ := ∏ p ∈ (q - 1).primeFactors, (p - 1)
    have h89 : 8 * (q - 1) * P = 9 * (q - 1) * Q := by
      calc 8 * (q - 1) * P
          = (Nat.totient (q - 1) * 9) * P := by rw [hnat]
        _ = 9 * (Nat.totient (q - 1) * P) := by ring
        _ = 9 * ((q - 1) * Q) := by rw [hmul]
        _ = 9 * (q - 1) * Q := by ring
    have hq1_pos : 0 < q - 1 := by omega
    have hPQ : 8 * P = 9 * Q :=
      Nat.eq_of_mul_eq_mul_left hq1_pos (by linear_combination h89)
    have h9dvd : 9 ∣ 8 * P := ⟨Q, hPQ⟩
    have h9dvdP : 9 ∣ P := Nat.Coprime.dvd_of_dvd_mul_left (by decide) h9dvd
    have h3sq : 3 * 3 ∣ P := by simpa using h9dvdP
    exact not_prime_sq_dvd_prod_of_primes (by decide : Nat.Prime 3)
      (fun _ hq ↦ Nat.prime_of_mem_primeFactors hq) h3sq

private lemma eq_pow_of_primeFactors_eq_singleton {m r : ℕ} (hm : m ≠ 0)
    (hpf : m.primeFactors = {r}) : ∃ a : ℕ, 0 < a ∧ m = r ^ a := by
  have hm_prod := Nat.prod_factorization_pow_eq_self hm
  have hsupp : m.factorization.support = {r} := by
    rw [Nat.support_factorization, hpf]
  have hval : m = r ^ m.factorization r := by
    conv_lhs => rw [← hm_prod]
    rw [Finsupp.prod, hsupp, Finset.prod_singleton]
  have hr_mem : r ∈ m.primeFactors := by rw [hpf]; exact Finset.mem_singleton_self r
  have ha_pos : 0 < m.factorization r :=
    Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hr_mem) hm
      (Nat.dvd_of_mem_primeFactors hr_mem)
  exact ⟨m.factorization r, ha_pos, hval⟩

private lemma primeFactors_eq_singleton_of_totientRatio_eq {q r : ℕ}
    (hq : 2 ≤ q) (hr : r.Prime) (hfrac : totientRatio q = ((r : ℚ) - 1) / (r : ℚ)) :
    (q - 1).primeFactors = {r} := by
  have hr_pos : 0 < r := hr.pos
  have hr_ne : (r : ℚ) ≠ 0 := by exact_mod_cast hr_pos.ne'
  have hq1 : ((q - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : q - 1 ≠ 0)
  have hfrac_copy := hfrac
  rw [totientRatio_def, div_eq_div_iff hq1 hr_ne] at hfrac
  have hr_pred : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
    rw [Nat.cast_sub hr.one_lt.le, Nat.cast_one]
  rw [← hr_pred] at hfrac
  have hnat : Nat.totient (q - 1) * r = (r - 1) * (q - 1) := by exact_mod_cast hfrac
  have hmul := Nat.totient_mul_prod_primeFactors (q - 1)
  set P : ℕ := ∏ p ∈ (q - 1).primeFactors, p
  set Q : ℕ := ∏ p ∈ (q - 1).primeFactors, (p - 1)
  have hPQ_q1 : (r - 1) * (q - 1) * P = r * (q - 1) * Q := by
    calc (r - 1) * (q - 1) * P
        = (Nat.totient (q - 1) * r) * P := by rw [hnat]
      _ = r * (Nat.totient (q - 1) * P) := by ring
      _ = r * ((q - 1) * Q) := by rw [hmul]
      _ = r * (q - 1) * Q := by ring
  have hPQ : (r - 1) * P = r * Q :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) (by linear_combination hPQ_q1)
  have hcop : Nat.Coprime r (r - 1) := by
    have h1 : 1 * r - (r - 1) = 1 := by omega
    exact Nat.coprime_of_dvd fun p hp hpr hpr1 ↦
      hp.not_dvd_one (h1 ▸ Nat.dvd_sub (dvd_mul_of_dvd_right hpr 1) hpr1)
  have hrdvdP : r ∣ P := hcop.dvd_of_dvd_mul_left ⟨Q, hPQ⟩
  obtain ⟨p₀, hp₀_mem, hp₀_dvd⟩ := exists_mem_dvd_of_prime_dvd_prod hr hrdvdP
  have hp₀_prime : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_mem
  have hr_eq : p₀ = r := (hp₀_prime.dvd_iff_eq hr.ne_one).mp hp₀_dvd
  have hrmem : r ∈ (q - 1).primeFactors := hr_eq ▸ hp₀_mem
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hrmem, fun s hs ↦ ?_⟩
  by_contra hsne
  have hs_prime : s.Prime := Nat.prime_of_mem_primeFactors hs
  have hsub : ({r, s} : Finset ℕ) ⊆ (q - 1).primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hbound := totientRatio_le_prod_of_subset hq hsub
  rw [Finset.prod_pair (Ne.symm hsne)] at hbound
  have h1r : (0 : ℚ) < 1 - (r : ℚ)⁻¹ := by
    have : (1 : ℚ) < r := by exact_mod_cast hr.one_lt
    rw [sub_pos]
    exact inv_lt_one_of_one_lt₀ this
  have hs1 : (1 : ℚ) < s := by exact_mod_cast hs_prime.one_lt
  have hs_inv_pos : (0 : ℚ) < (s : ℚ)⁻¹ := inv_pos.mpr (by linarith)
  have h1s : 1 - (s : ℚ)⁻¹ < 1 := by linarith
  have heq : 1 - (r : ℚ)⁻¹ = ((r : ℚ) - 1) / (r : ℚ) := by field_simp
  have hprod_lt : (1 - (r : ℚ)⁻¹) * (1 - (s : ℚ)⁻¹) < ((r : ℚ) - 1) / (r : ℚ) := by
    calc (1 - (r : ℚ)⁻¹) * (1 - (s : ℚ)⁻¹)
        < (1 - (r : ℚ)⁻¹) * 1 := mul_lt_mul_of_pos_left h1s h1r
      _ = ((r : ℚ) - 1) / (r : ℚ) := by rw [mul_one, heq]
  linarith

private lemma two_pow_sub_one_eq_prime_pow_implies_even {q r a : ℕ}
    (hq : IsPrimePow q) (hr : Odd r) (hqa : q - 1 = r ^ a) :
    ∃ k : ℕ, 1 ≤ k ∧ q = 2 ^ k := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have hp_nat : p.Prime := hp
  rcases hp_nat.eq_two_or_odd with rfl | hp_odd
  · exact ⟨k, hk, rfl⟩
  · have hpow_odd : Odd (p ^ k) := (Nat.odd_iff.mpr hp_odd).pow
    have hq_ge : 2 ≤ p ^ k := hq.two_le
    have hsub_even : Even (p ^ k - 1) := by
      have : p ^ k = (p ^ k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      rcases Nat.even_or_odd (p ^ k - 1) with he | ho
      · exact he
      · exfalso
        have h1 : Even (p ^ k) := this ▸ Odd.add_odd ho odd_one
        exact (Nat.not_even_iff_odd.mpr hpow_odd) h1
    have hodd_rhs : Odd (r ^ a) := hr.pow
    rw [hqa] at hsub_even
    exact absurd hsub_even (Nat.not_even_iff_odd.mpr hodd_rhs)

/-- For any prime power `q`, `totientRatio q = 2 / 3` if and only if `q = 4`. -/
theorem totientRatio_eq_two_thirds_iff {q : ℕ} (hq : IsPrimePow q) :
    totientRatio q = 2 / 3 ↔ q = 4 := by
  constructor
  · intro h
    have hq2 : 2 ≤ q := hq.two_le
    have hpf := primeFactors_eq_singleton_of_totientRatio_eq hq2 (by decide : Nat.Prime 3)
      (by rw [h]; norm_num)
    have hq1_ne : q - 1 ≠ 0 := by omega
    obtain ⟨a, ha_pos, ha⟩ := eq_pow_of_primeFactors_eq_singleton hq1_ne hpf
    obtain ⟨k, hk, rfl⟩ := two_pow_sub_one_eq_prime_pow_implies_even hq (by decide : Odd 3) ha
    rcases lt_trichotomy a 1 with ha0 | rfl | ha2
    · omega
    · omega
    · exfalso
      have hk4 : 4 ≤ k := by
        have h9 : 9 ≤ 3 ^ a := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha2
        have h10 : 10 ≤ 2 ^ k := by omega
        by_contra hlt
        have hk3 : k ≤ 3 := by omega
        have h8 : 2 ^ k ≤ 8 := by
          calc 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hk3
            _ = 8 := by norm_num
        omega
      have h8dvd : 8 ∣ 2 ^ k := by
        rw [show 8 = 2 ^ 3 by norm_num]
        exact Nat.pow_dvd_pow 2 (by omega)
      have hmod8 : (2 ^ k) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8dvd
      have h3pow_mod : ∀ n : ℕ, 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rcases ih with h1 | h3
          · right; omega
          · left; omega
      have hpow_eq : 2 ^ k = 3 ^ a + 1 := by omega
      rcases h3pow_mod a with h1 | h3 <;> omega
  · rintro rfl
    exact totientRatio_four

private lemma not_seven_dvd_two_pow_sub_one_of_not_three_dvd {n : ℕ} (h3 : ¬ 3 ∣ n) :
    ¬ 7 ∣ 2 ^ n - 1 := by
  intro hdvd
  have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hpow : (2 : ZMod 7) ^ n = 1 := by
    have h0 : ((2 ^ n - 1 : ℕ) : ZMod 7) = 0 := (ZMod.natCast_eq_zero_iff _ 7).mpr hdvd
    rw [Nat.cast_sub (Nat.one_le_pow n 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hdiv : (2 : ZMod 7) ^ n = (2 : ZMod 7) ^ (n % 3 + 3 * (n / 3)) := by
    rw [Nat.mod_add_div n 3]
  rw [pow_add, pow_mul, (by decide : (2 : ZMod 7) ^ 3 = 1), one_pow, mul_one] at hdiv
  rw [hdiv] at hpow
  rcases hmod with h1 | h2
  · rw [h1] at hpow; exact absurd hpow (by decide)
  · rw [h2] at hpow; exact absurd hpow (by decide)

/-- For any prime power `q`, `totientRatio q = 6 / 7` if and only if `q = 8`. -/
theorem totientRatio_eq_six_sevenths_iff {q : ℕ} (hq : IsPrimePow q) :
    totientRatio q = 6 / 7 ↔ q = 8 := by
  constructor
  · intro h
    have hq2 : 2 ≤ q := hq.two_le
    have hpf := primeFactors_eq_singleton_of_totientRatio_eq hq2 (by decide : Nat.Prime 7)
      (by rw [h]; norm_num)
    have hq1_ne : q - 1 ≠ 0 := by omega
    obtain ⟨a, ha_pos, ha⟩ := eq_pow_of_primeFactors_eq_singleton hq1_ne hpf
    obtain ⟨k, hk, rfl⟩ := two_pow_sub_one_eq_prime_pow_implies_even hq (by decide : Odd 7) ha
    have hk3 : 3 ∣ k := by
      by_contra hndvd
      have h7 : 7 ∣ 2 ^ k - 1 := ha ▸ dvd_pow_self 7 ha_pos.ne'
      exact not_seven_dvd_two_pow_sub_one_of_not_three_dvd hndvd h7
    obtain ⟨n, rfl⟩ := hk3
    have hn_pos : 1 ≤ n := by
      by_contra hn0
      have : n = 0 := by omega
      subst this
      omega
    rcases eq_or_lt_of_le hn_pos with rfl | hn2
    · norm_num
    · exfalso
      have hpow_fac : 2 ^ (3 * n) - 1 = (2 ^ n - 1) * (2 ^ (2 * n) + 2 ^ n + 1) := by
        zify [Nat.one_le_pow (3 * n) 2 (by decide), Nat.one_le_pow n 2 (by decide)]
        ring
      have ha_eq : 7 ^ a = (2 ^ n - 1) * (2 ^ (2 * n) + 2 ^ n + 1) := by
        rw [← ha, hpow_fac]
      have hfac1_gt : 1 < 2 ^ n - 1 := by
        have : 4 ≤ 2 ^ n := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
        omega
      have hfac2_gt : 1 < 2 ^ (2 * n) + 2 ^ n + 1 := by
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
        have h2 : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow (2 * n) 2 (by decide)
        omega
      by_cases hn3 : 3 ∣ n
      · have hdvd2 : (2 ^ (2 * n) + 2 ^ n + 1) ∣ 7 ^ a := ⟨2 ^ n - 1, by linarith⟩
        have hp2_mem : (2 ^ (2 * n) + 2 ^ n + 1).minFac ∈ (7 ^ a).primeFactors := by
          rw [Nat.mem_primeFactors]
          exact ⟨Nat.minFac_prime (by omega), (Nat.minFac_dvd _).trans hdvd2,
            pow_ne_zero a (by decide)⟩
        rw [Nat.primeFactors_prime_pow ha_pos.ne' (by decide), Finset.mem_singleton] at hp2_mem
        have h7dvd2 : 7 ∣ 2 ^ (2 * n) + 2 ^ n + 1 := hp2_mem ▸ Nat.minFac_dvd _
        obtain ⟨m, rfl⟩ := hn3
        have hmod : (2 : ZMod 7) ^ (2 * (3 * m)) + (2 : ZMod 7) ^ (3 * m) + 1 = 0 := by
          have h0 := (ZMod.natCast_eq_zero_iff _ 7).mpr h7dvd2
          push_cast at h0
          exact h0
        have h23 : (2 : ZMod 7) ^ 3 = 1 := by decide
        have hp1 : (2 : ZMod 7) ^ (3 * m) = 1 := by rw [pow_mul, h23, one_pow]
        have hp2 : (2 : ZMod 7) ^ (2 * (3 * m)) = 1 := by
          rw [mul_comm 2 (3 * m), pow_mul, hp1, one_pow]
        rw [hp1, hp2] at hmod
        exact absurd hmod (by decide)
      · have hdvd1 : (2 ^ n - 1) ∣ 7 ^ a := ⟨2 ^ (2 * n) + 2 ^ n + 1, by linarith⟩
        have hp1_mem : (2 ^ n - 1).minFac ∈ (7 ^ a).primeFactors := by
          rw [Nat.mem_primeFactors]
          exact ⟨Nat.minFac_prime (by omega), (Nat.minFac_dvd _).trans hdvd1,
            pow_ne_zero a (by decide)⟩
        rw [Nat.primeFactors_prime_pow ha_pos.ne' (by decide), Finset.mem_singleton] at hp1_mem
        have h7dvd1 : 7 ∣ 2 ^ n - 1 := hp1_mem ▸ Nat.minFac_dvd _
        exact not_seven_dvd_two_pow_sub_one_of_not_three_dvd hn3 h7dvd1
  · rintro rfl
    exact totientRatio_eight

end TotientRatio

/-! ### 2. Characteristic two and even-order finite fields -/

section EvenFiniteField

/-- A finite field has even cardinality if and only if its cardinality is `2 ^ k` for some
`k ≥ 1`. -/
theorem even_card_iff_exists_two_pow {F : Type*} [Field F] [Fintype F] :
    Even (Fintype.card F) ↔ ∃ k : ℕ, 1 ≤ k ∧ Fintype.card F = 2 ^ k := by
  constructor
  · intro heven
    obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
    have h2 : ringChar F = 2 := by
      rcases hp.eq_two_or_odd with h | hodd
      · exact h
      · exfalso
        have hodd_card : Odd (Fintype.card F) := hcard ▸ (Nat.odd_iff.mpr hodd).pow
        exact (Nat.not_even_iff_odd.mpr hodd_card) heven
    rw [h2] at hcard
    exact ⟨n, n.pos, hcard⟩
  · rintro ⟨k, hk, hcard⟩
    rw [hcard, Nat.even_pow]
    exact ⟨even_two, by omega⟩

/-- A finite field has even cardinality if and only if its characteristic is `2`. -/
theorem even_card_iff_ringChar_eq_two {F : Type*} [Field F] [Fintype F] :
    Even (Fintype.card F) ↔ ringChar F = 2 := by
  rw [Nat.even_iff, _root_.FiniteField.even_card_iff_char_two]

/-- In a finite field of even cardinality, addition equals subtraction. -/
theorem add_eq_sub_of_even_card {F : Type*} [Field F] [Fintype F]
    (hq : Even (Fintype.card F)) (a b : F) : a + b = a - b := by
  have hchar : ringChar F = 2 := even_card_iff_ringChar_eq_two.mp hq
  have h2 : (2 : F) = 0 := by
    rw [← Nat.cast_two, ringChar.spec, hchar]
  have hneg : -b = b := eq_of_sub_eq_zero (by linear_combination -b * h2)
  rw [sub_eq_add_neg, hneg]

end EvenFiniteField

/-! ### 3. Primitive, non-primitive elements, and NP pairs -/

section NonPrimitive

variable {F : Type*} [Field F] [Fintype F]

/-- An element `x : F` is **non-primitive** if `x ≠ 0` and `x` is not a primitive `(q - 1)`-th
root of unity (i.e. not a generator of `Fˣ`). Zero is neither primitive nor non-primitive. -/
def IsNonPrimitive (x : F) : Prop :=
  x ≠ 0 ∧ ¬ IsPrimitiveRoot x (Fintype.card F - 1)

/-- Definitional equality for `FiniteField.IsNonPrimitive`. -/
theorem isNonPrimitive_def (x : F) :
    IsNonPrimitive x = (x ≠ 0 ∧ ¬ IsPrimitiveRoot x (Fintype.card F - 1)) :=
  rfl

/-- Characterization of `FiniteField.IsNonPrimitive`. -/
@[simp, grind =]
theorem isNonPrimitive_iff (x : F) :
    IsNonPrimitive x ↔ x ≠ 0 ∧ ¬ IsPrimitiveRoot x (Fintype.card F - 1) :=
  Iff.rfl

/-- Zero is not a non-primitive element. -/
theorem not_isNonPrimitive_zero : ¬ IsNonPrimitive (0 : F) :=
  fun h ↦ h.1 rfl

/-- Zero is not a primitive element of `F`. -/
theorem not_isPrimitiveRoot_zero : ¬ IsPrimitiveRoot (0 : F) (Fintype.card F - 1) := by
  have hne : Fintype.card F - 1 ≠ 0 := by have := Fintype.one_lt_card (α := F); omega
  exact fun h ↦ h.ne_zero hne rfl

/-- `1 : F` is non-primitive if and only if `2 < Fintype.card F`. -/
theorem isNonPrimitive_one_iff : IsNonPrimitive (1 : F) ↔ 2 < Fintype.card F := by
  rw [isNonPrimitive_iff, and_iff_right one_ne_zero, IsPrimitiveRoot.one_left_iff]
  have := Fintype.one_lt_card (α := F)
  omega

/-- Every nonzero element of `F` is either primitive or non-primitive. -/
theorem isPrimitiveRoot_or_isNonPrimitive {x : F} (hx : x ≠ 0) :
    IsPrimitiveRoot x (Fintype.card F - 1) ∨ IsNonPrimitive x := by
  by_cases hp : IsPrimitiveRoot x (Fintype.card F - 1)
  · exact Or.inl hp
  · exact Or.inr ⟨hx, hp⟩

/-- No element is both primitive and non-primitive. -/
theorem not_isPrimitiveRoot_of_isNonPrimitive {x : F} (hx : IsNonPrimitive x) :
    ¬ IsPrimitiveRoot x (Fintype.card F - 1) :=
  hx.2

/-- Any nonzero `x : F` satisfying `x ^ d = 1` for some `0 < d < Fintype.card F - 1` is
non-primitive. -/
theorem isNonPrimitive_of_pow_eq_one {x : F} (hx : x ≠ 0) {d : ℕ} (hd_pos : 0 < d)
    (hd_lt : d < Fintype.card F - 1) (hpow : x ^ d = 1) :
    IsNonPrimitive x := by
  refine ⟨hx, fun hprim ↦ ?_⟩
  exact hprim.pow_ne_one_of_pos_of_lt hd_pos.ne' hd_lt hpow

variable (F) in
/-- The finite set of all primitive elements of `F`. -/
noncomputable def primitiveFinset : Finset F := by
  classical
  exact Finset.univ.filter fun x : F ↦ IsPrimitiveRoot x (Fintype.card F - 1)

/-- Membership characterization for `FiniteField.primitiveFinset`. -/
@[simp, grind =]
theorem mem_primitiveFinset {x : F} :
    x ∈ primitiveFinset F ↔ IsPrimitiveRoot x (Fintype.card F - 1) := by
  classical
  simp [primitiveFinset]

variable (F) in
/-- The finite set of all non-primitive elements of `Fˣ`. -/
noncomputable def nonPrimitiveFinset : Finset F := by
  classical
  exact Finset.univ.filter fun x : F ↦ IsNonPrimitive x

/-- Membership characterization for `FiniteField.nonPrimitiveFinset`. -/
@[simp, grind =]
theorem mem_nonPrimitiveFinset {x : F} :
    x ∈ nonPrimitiveFinset F ↔ IsNonPrimitive x := by
  classical
  simp [nonPrimitiveFinset]

/-- Exact count of primitive elements in a finite field `F`: `φ(|F| - 1)`. -/
theorem card_primitiveFinset :
    (primitiveFinset F).card = Nat.totient (Fintype.card F - 1) := by
  classical
  have h1 : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hprim_ex : ∃ ζ : F, IsPrimitiveRoot ζ (Fintype.card F - 1) :=
    TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one
      (Nat.card_eq_fintype_card (α := F) ▸ dvd_rfl)
  obtain ⟨ζ, hζ⟩ := hprim_ex
  have hset : primitiveFinset F = primitiveRoots (Fintype.card F - 1) F := by
    ext x
    rw [mem_primitiveFinset, mem_primitiveRoots h1]
  rw [hset, hζ.card_primitiveRoots]

/-- Exact count of non-primitive elements in `Fˣ`: `(|F| - 1) - φ(|F| - 1)`. -/
theorem card_nonPrimitiveFinset :
    (nonPrimitiveFinset F).card =
      (Fintype.card F - 1) - Nat.totient (Fintype.card F - 1) := by
  classical
  let U : Finset F := Finset.univ.erase 0
  have hPU : primitiveFinset F ⊆ U := fun x hx ↦ Finset.mem_erase.mpr
    ⟨fun h0 ↦ not_isPrimitiveRoot_zero (h0 ▸ mem_primitiveFinset.mp hx), Finset.mem_univ x⟩
  have hNPU : nonPrimitiveFinset F = U \ primitiveFinset F := by
    ext x
    simp only [U, mem_nonPrimitiveFinset, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
      true_and, mem_primitiveFinset, isNonPrimitive_iff, and_comm]
  rw [hNPU, Finset.card_sdiff_of_subset hPU]
  have hU_card : U.card = Fintype.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
  rw [hU_card, card_primitiveFinset]

/-- `F` has zero non-primitive elements if and only if `Fintype.card F = 2`. -/
theorem card_nonPrimitiveFinset_eq_zero_iff :
    (nonPrimitiveFinset F).card = 0 ↔ Fintype.card F = 2 := by
  rw [card_nonPrimitiveFinset, Nat.sub_eq_zero_iff_le]
  have hle : Nat.totient (Fintype.card F - 1) ≤ Fintype.card F - 1 := Nat.totient_le _
  constructor
  · intro h
    have heq : Nat.totient (Fintype.card F - 1) = Fintype.card F - 1 := le_antisymm hle h
    have hq1 : Fintype.card F - 1 ≤ 1 := by
      by_contra hgt
      exact (Nat.totient_lt (Fintype.card F - 1) (by omega)).ne heq
    have := Fintype.one_lt_card (α := F)
    omega
  · intro h
    rw [h]
    decide

/-- When `|F| - 1` is prime, every non-identity element `x ∈ Fˣ \ {1}` is primitive. -/
theorem isPrimitiveRoot_of_prime_sub_one (hp : (Fintype.card F - 1).Prime) {x : F}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) : IsPrimitiveRoot x (Fintype.card F - 1) := by
  classical
  have hdvd : orderOf (Units.mk0 x hx0) ∣ Fintype.card F - 1 := by
    rw [← Fintype.card_units]
    exact orderOf_dvd_card
  rw [show x = ((Units.mk0 x hx0 : Fˣ) : F) from rfl, IsPrimitiveRoot.coe_units_iff,
    IsPrimitiveRoot.iff_orderOf]
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq
  · exfalso
    have hu1 : Units.mk0 x hx0 = 1 := orderOf_eq_one_iff.mp h1
    exact hx1 (congrArg Units.val hu1)
  · exact heq

/-- Counterexample over `GaloisField 2 2` (of order `4`):
`totientRatio 4 = (4 - 2) / (4 - 1)` and `4 - 1 = 3` is prime, yet `1 : GaloisField 2 2` is
nonzero and non-primitive (`IsNonPrimitive (1 : GaloisField 2 2)`). -/
theorem isNonPrimitive_four_one_counterexample :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let F4 := GaloisField 2 2
    let _ : Fintype F4 := Fintype.ofFinite F4
    totientRatio (Fintype.card F4) = ((Fintype.card F4 : ℚ) - 2) / ((Fintype.card F4 : ℚ) - 1) ∧
      (Fintype.card F4 - 1).Prime ∧
      (1 : F4) ≠ 0 ∧ IsNonPrimitive (1 : F4) := by
  intro _ F4 _
  have hcard : Fintype.card F4 = 4 := by
    have h := GaloisField.card 2 2 (by norm_num)
    rwa [Nat.card_eq_fintype_card] at h
  refine ⟨?_, ?_, one_ne_zero, ?_⟩
  · rw [hcard, totientRatio_four]; norm_num
  · rw [hcard]; decide
  · rw [isNonPrimitive_one_iff, hcard]; decide

/-- If `totientRatio (Fintype.card F) < 2 / 3`, then the number of non-primitive elements exceeds
`(|F| - 1) / 3` and strictly exceeds half the number of primitive elements. -/
theorem two_mul_card_isNonPrimitive_gt_of_totientRatio_lt
    (htheta : totientRatio (Fintype.card F) < 2 / 3) :
    3 * (nonPrimitiveFinset F).card > Fintype.card F - 1 ∧
      2 * (nonPrimitiveFinset F).card > (primitiveFinset F).card := by
  have hq1_pos : (0 : ℚ) < ((Fintype.card F - 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt Fintype.one_lt_card
  rw [totientRatio_def, div_lt_div_iff₀ hq1_pos (by norm_num)] at htheta
  have hnat : Nat.totient (Fintype.card F - 1) * 3 < 2 * (Fintype.card F - 1) := by
    exact_mod_cast htheta
  rw [card_nonPrimitiveFinset, card_primitiveFinset]
  have hle : Nat.totient (Fintype.card F - 1) ≤ Fintype.card F - 1 := Nat.totient_le _
  omega

/-- A pair `(a, b) : F × F` is an **NP pair** (consecutive non-primitive elements) if `b = a + 1`
and both `a` and `b` are non-primitive. -/
def IsNPPair (a b : F) : Prop :=
  b = a + 1 ∧ IsNonPrimitive a ∧ IsNonPrimitive b

/-- Definitional equality for `FiniteField.IsNPPair`. -/
theorem isNPPair_def (a b : F) :
    IsNPPair a b = (b = a + 1 ∧ IsNonPrimitive a ∧ IsNonPrimitive b) :=
  rfl

/-- Characterization of `FiniteField.IsNPPair`. -/
@[simp, grind =]
theorem isNPPair_iff (a b : F) :
    IsNPPair a b ↔ b = a + 1 ∧ IsNonPrimitive a ∧ IsNonPrimitive b :=
  Iff.rfl

variable (F) in
/-- The finite set of all NP pairs `(a, b) ∈ F × F`. -/
noncomputable def npPairFinset : Finset (F × F) := by
  classical
  exact Finset.univ.filter fun p : F × F ↦ IsNPPair p.1 p.2

/-- Membership characterization for `FiniteField.npPairFinset`. -/
@[simp, grind =]
theorem mem_npPairFinset {p : F × F} : p ∈ npPairFinset F ↔ IsNPPair p.1 p.2 := by
  classical
  simp [npPairFinset]

/-- Existence of an NP pair is equivalent to `npPairFinset F` being nonempty. -/
theorem npPairFinset_nonempty_iff :
    (npPairFinset F).Nonempty ↔ ∃ a b : F, IsNPPair a b := by
  simp only [Finset.Nonempty, mem_npPairFinset, Prod.exists]

/-- Existence of an NP pair is equivalent to existence of `β : F` such that `β` and `β + 1` are
both non-primitive. -/
theorem exists_isNPPair_iff_exists_add_one :
    (∃ a b : F, IsNPPair a b) ↔ ∃ β : F, IsNonPrimitive β ∧ IsNonPrimitive (β + 1) :=
  ⟨fun ⟨a, _, hba, ha, hb⟩ ↦ ⟨a, ha, hba ▸ hb⟩, fun ⟨β, h1, h2⟩ ↦ ⟨β, β + 1, rfl, h1, h2⟩⟩

/-- In characteristic `2`, swapping an NP pair `(a, b)` gives a distinct NP pair `(b, a)`. -/
theorem IsNPPair.swap_of_even_card (hq : Even (Fintype.card F)) {a b : F}
    (h : IsNPPair a b) : IsNPPair b a ∧ a ≠ b := by
  rcases h with ⟨rfl, ha, hb⟩
  have h2 : (2 : F) = 0 := by
    rw [← Nat.cast_two, ringChar.spec, even_card_iff_ringChar_eq_two.mp hq]
  have hab : a + 1 + 1 = a := by linear_combination h2
  have hne : a ≠ a + 1 := fun heq ↦ one_ne_zero (by linear_combination -heq)
  exact ⟨⟨hab.symm, hb, ha⟩, hne⟩

/-- In characteristic `2`, whenever an NP pair exists, there are at least two distinct NP pairs. -/
theorem two_le_card_npPairFinset_of_nonempty (hq : Even (Fintype.card F))
    (hne : (npPairFinset F).Nonempty) : 2 ≤ (npPairFinset F).card := by
  classical
  obtain ⟨⟨a, b⟩, hab⟩ := hne
  have hpair : IsNPPair a b := mem_npPairFinset.mp hab
  obtain ⟨hswap, hne_ab⟩ := hpair.swap_of_even_card hq
  have hsub : ({(a, b), (b, a)} : Finset (F × F)) ⊆ npPairFinset F := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hab
    · exact mem_npPairFinset.mpr hswap
  have hpair_ne : (a, b) ≠ (b, a) := fun heq ↦ hne_ab (congrArg Prod.fst heq)
  simpa [Finset.card_pair hpair_ne] using Finset.card_le_card hsub

end NonPrimitive

/-! ### 4. Non-trivial $\ell$-th powers ($\mathrm{NT}\ell$) and $\mathrm{NT}\ell$ pairs -/

section NontrivialPowDef

variable {F : Type*} [Field F]

variable (F) in
/-- An element `x : F` is a **non-trivial `ℓ`-th power** (`NTℓ`) if `x ∈ F \ {0, 1}` and `x` is
an `ℓ`-th power in `F`. -/
def IsNontrivialPow (ℓ : ℕ) (x : F) : Prop :=
  x ≠ 0 ∧ x ≠ 1 ∧ ∃ y : F, y ^ ℓ = x

variable (F) in
/-- Definitional equality for `FiniteField.IsNontrivialPow`. -/
theorem isNontrivialPow_def (ℓ : ℕ) (x : F) :
    IsNontrivialPow F ℓ x = (x ≠ 0 ∧ x ≠ 1 ∧ ∃ y : F, y ^ ℓ = x) :=
  rfl

/-- Characterization of `FiniteField.IsNontrivialPow`. -/
@[simp, grind =]
theorem isNontrivialPow_iff (ℓ : ℕ) (x : F) :
    IsNontrivialPow F ℓ x ↔ x ≠ 0 ∧ x ≠ 1 ∧ ∃ y : F, y ^ ℓ = x :=
  Iff.rfl

variable (F) in
/-- A pair `(a, b) : F × F` is an **`NTℓ` pair** if `b = a + 1` and both `a` and `b` are
non-trivial `ℓ`-th powers. -/
def IsNTLPair (ℓ : ℕ) (a b : F) : Prop :=
  b = a + 1 ∧ IsNontrivialPow F ℓ a ∧ IsNontrivialPow F ℓ b

variable (F) in
/-- Definitional equality for `FiniteField.IsNTLPair`. -/
theorem isNTLPair_def (ℓ : ℕ) (a b : F) :
    IsNTLPair F ℓ a b = (b = a + 1 ∧ IsNontrivialPow F ℓ a ∧ IsNontrivialPow F ℓ b) :=
  rfl

/-- Characterization of `FiniteField.IsNTLPair`. -/
@[simp, grind =]
theorem isNTLPair_iff (ℓ : ℕ) (a b : F) :
    IsNTLPair F ℓ a b ↔ b = a + 1 ∧ IsNontrivialPow F ℓ a ∧ IsNontrivialPow F ℓ b :=
  Iff.rfl

end NontrivialPowDef

section NontrivialPowFinset

variable {F : Type*} [Field F] [Fintype F]

variable (F) in
/-- The set $M_\ell(q) = \{\beta \in \mathbb{F}_q \mid \beta \text{ and } \beta + 1 \text{ are
both } \mathrm{NT}\ell\}$. -/
noncomputable def ntlSet (ℓ : ℕ) : Finset F := by
  classical
  exact Finset.univ.filter fun β : F ↦ IsNontrivialPow F ℓ β ∧ IsNontrivialPow F ℓ (β + 1)

/-- Membership characterization for `FiniteField.ntlSet`. -/
@[simp, grind =]
theorem mem_ntlSet {ℓ : ℕ} {β : F} :
    β ∈ ntlSet F ℓ ↔ IsNontrivialPow F ℓ β ∧ IsNontrivialPow F ℓ (β + 1) := by
  classical
  simp [ntlSet]

variable (F) in
/-- The finite set of all `NTℓ` pairs `(a, b) ∈ F × F`. -/
noncomputable def ntlPairFinset (ℓ : ℕ) : Finset (F × F) := by
  classical
  exact Finset.univ.filter fun p : F × F ↦ IsNTLPair F ℓ p.1 p.2

/-- Membership characterization for `FiniteField.ntlPairFinset`. -/
@[simp, grind =]
theorem mem_ntlPairFinset {ℓ : ℕ} {p : F × F} :
    p ∈ ntlPairFinset F ℓ ↔ IsNTLPair F ℓ p.1 p.2 := by
  classical
  simp [ntlPairFinset]

/-- The cardinality of `ntlPairFinset F ℓ` equals `(ntlSet F ℓ).card`. -/
theorem card_ntlPairFinset_eq_card_ntlSet (ℓ : ℕ) :
    (ntlPairFinset F ℓ).card = (ntlSet F ℓ).card := by
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun β hβ ↦ ?_)
  · obtain ⟨hba, ha, hb⟩ := mem_ntlPairFinset.mp hp
    exact mem_ntlSet.mpr ⟨ha, hba ▸ hb⟩
  · obtain ⟨h1, _, _⟩ := mem_ntlPairFinset.mp hp₁
    obtain ⟨h2, _, _⟩ := mem_ntlPairFinset.mp hp₂
    exact Prod.ext h (by rw [h1, h2, h])
  · obtain ⟨h1, h2⟩ := mem_ntlSet.mp hβ
    exact ⟨(β, β + 1), mem_ntlPairFinset.mpr ⟨rfl, h1, h2⟩, rfl⟩

/-- `ntlSet F ℓ` is nonempty if and only if `F` contains an `NTℓ` pair. -/
theorem ntlSet_nonempty_iff_exists_isNTLPair (ℓ : ℕ) :
    (ntlSet F ℓ).Nonempty ↔ ∃ a b : F, IsNTLPair F ℓ a b := by
  simp only [Finset.Nonempty, mem_ntlSet]
  exact ⟨fun ⟨β, h1, h2⟩ ↦ ⟨β, β + 1, rfl, h1, h2⟩, fun ⟨a, _, hba, ha, hb⟩ ↦ ⟨a, ha, hba ▸ hb⟩⟩

/-- For any prime divisor `ℓ` of `|F| - 1`, every non-trivial `ℓ`-th power is non-primitive. -/
theorem isNontrivialPow_imp_isNonPrimitive {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ Fintype.card F - 1) {x : F} (hx : IsNontrivialPow F ℓ x) :
    IsNonPrimitive x := by
  rcases hx with ⟨hx0, _, y, rfl⟩
  have hy0 : y ≠ 0 := fun h0 ↦ hx0 (by rw [h0, zero_pow hℓ.ne_zero])
  have hq1 : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hd_pos : 0 < (Fintype.card F - 1) / ℓ :=
    Nat.div_pos (Nat.le_of_dvd hq1 hdvd) hℓ.pos
  have hd_lt : (Fintype.card F - 1) / ℓ < Fintype.card F - 1 :=
    Nat.div_lt_self hq1 hℓ.one_lt
  have hpow : (y ^ ℓ) ^ ((Fintype.card F - 1) / ℓ) = 1 := by
    rw [← pow_mul, Nat.mul_div_cancel' hdvd]
    exact _root_.FiniteField.pow_card_sub_one_eq_one y hy0
  exact isNonPrimitive_of_pow_eq_one hx0 hd_pos hd_lt hpow

/-- For any prime divisor `ℓ` of `|F| - 1`, every `NTℓ` pair is an NP pair. -/
theorem isNTLPair_imp_isNPPair {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ Fintype.card F - 1) {a b : F} (h : IsNTLPair F ℓ a b) :
    IsNPPair a b :=
  ⟨h.1, isNontrivialPow_imp_isNonPrimitive hℓ hdvd h.2.1,
    isNontrivialPow_imp_isNonPrimitive hℓ hdvd h.2.2⟩

end NontrivialPowFinset

end FiniteField

/-! ### 5. Transport across field isomorphisms -/

section RingEquivTransportField

open _root_.Papers.arxiv_2608_27318.FiniteField

variable {F F' : Type*} [Field F] [Field F']

/-- `FiniteField.IsNontrivialPow` is preserved by ring equivalences. -/
theorem RingEquiv.isNontrivialPow_map_iff (e : F ≃+* F') (ℓ : ℕ) (x : F) :
    IsNontrivialPow F' ℓ (e x) ↔ IsNontrivialPow F ℓ x := by
  simp only [isNontrivialPow_iff, RingEquiv.map_ne_zero_iff]
  have hne1 : e x ≠ 1 ↔ x ≠ 1 := by
    rw [← map_one e]
    exact e.injective.ne_iff
  rw [hne1]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, e.injective ?_⟩
    rw [map_pow, e.apply_symm_apply, hy]
  · rintro ⟨y, rfl⟩
    exact ⟨e y, (map_pow e y ℓ).symm⟩

/-- `FiniteField.IsNTLPair` is preserved by ring equivalences. -/
theorem RingEquiv.isNTLPair_map_iff (e : F ≃+* F') (ℓ : ℕ) (a b : F) :
    IsNTLPair F' ℓ (e a) (e b) ↔ IsNTLPair F ℓ a b := by
  rw [isNTLPair_iff, isNTLPair_iff, ← map_one e, ← map_add e, e.injective.eq_iff,
    RingEquiv.isNontrivialPow_map_iff, RingEquiv.isNontrivialPow_map_iff]

end RingEquivTransportField

section RingEquivTransportFintype

open _root_.Papers.arxiv_2608_27318.FiniteField

variable {F F' : Type*} [Field F] [Fintype F] [Field F'] [Fintype F']

/-- Primitive roots of order `|F| - 1` are preserved by ring equivalences. -/
theorem RingEquiv.isPrimitiveRoot_card_sub_one_map_iff (e : F ≃+* F') (x : F) :
    IsPrimitiveRoot (e x) (Fintype.card F' - 1) ↔
      IsPrimitiveRoot x (Fintype.card F - 1) := by
  have hcard : Fintype.card F' = Fintype.card F := (Fintype.card_congr e.toEquiv).symm
  rw [hcard]
  exact IsPrimitiveRoot.map_iff_of_injective e.injective

/-- `FiniteField.IsNonPrimitive` is preserved by ring equivalences. -/
theorem RingEquiv.isNonPrimitive_map_iff (e : F ≃+* F') (x : F) :
    IsNonPrimitive (e x) ↔ IsNonPrimitive x := by
  simp only [isNonPrimitive_iff, RingEquiv.map_ne_zero_iff,
    RingEquiv.isPrimitiveRoot_card_sub_one_map_iff]

/-- `FiniteField.IsNPPair` is preserved by ring equivalences. -/
theorem RingEquiv.isNPPair_map_iff (e : F ≃+* F') (a b : F) :
    IsNPPair (e a) (e b) ↔ IsNPPair a b := by
  rw [isNPPair_iff, isNPPair_iff, ← map_one e, ← map_add e, e.injective.eq_iff,
    RingEquiv.isNonPrimitive_map_iff, RingEquiv.isNonPrimitive_map_iff]

/-- `FiniteField.npPairFinset` cardinality is invariant under ring equivalences. -/
theorem RingEquiv.card_npPairFinset_eq (e : F ≃+* F') :
    (npPairFinset F).card = (npPairFinset F').card := by
  refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ h ↦ Prod.ext (e.injective (congrArg Prod.fst h))
      (e.injective (congrArg Prod.snd h)))
    (fun q hq ↦ ⟨(e.symm q.1, e.symm q.2), ?_, by simp⟩)
  · exact mem_npPairFinset.mpr ((RingEquiv.isNPPair_map_iff e p.1 p.2).mpr (mem_npPairFinset.mp hp))
  · rw [mem_npPairFinset, ← RingEquiv.isNPPair_map_iff e, e.apply_symm_apply, e.apply_symm_apply]
    exact mem_npPairFinset.mp hq

/-- `FiniteField.ntlSet` cardinality is invariant under ring equivalences. -/
theorem RingEquiv.card_ntlSet_eq (e : F ≃+* F') (ℓ : ℕ) :
    (ntlSet F ℓ).card = (ntlSet F' ℓ).card := by
  refine Finset.card_bij (fun β _ ↦ e β) (fun β hβ ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun γ hγ ↦ ⟨e.symm γ, ?_, e.apply_symm_apply γ⟩)
  · obtain ⟨h1, h2⟩ := mem_ntlSet.mp hβ
    exact mem_ntlSet.mpr ⟨(RingEquiv.isNontrivialPow_map_iff e ℓ β).mpr h1,
      by rw [← map_one e, ← map_add]; exact (RingEquiv.isNontrivialPow_map_iff e ℓ (β + 1)).mpr h2⟩
  · obtain ⟨h1, h2⟩ := mem_ntlSet.mp hγ
    refine mem_ntlSet.mpr ⟨(RingEquiv.isNontrivialPow_map_iff e ℓ (e.symm γ)).mp
        (by simpa using h1), ?_⟩
    rw [← RingEquiv.isNontrivialPow_map_iff e, map_add, map_one, e.apply_symm_apply]
    exact h2

end RingEquivTransportFintype

end Papers.arxiv_2608_27318
