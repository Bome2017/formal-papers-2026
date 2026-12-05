module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Bachman, "On Heights and Diameters
   of Ternary Cyclotomic and Inclusion-Exclusion Polynomials", arXiv:2602.07727,
   https://arxiv.org/abs/2602.07727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07727.MainTheorem
public import Papers.arxiv_2602_07727.LaishramShorey
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Zify

/-!
# Heights and Diameters of Ternary Cyclotomic Polynomials (Theorem 2, Example 2, Corollaries 5–8)

This module formalizes Section 1 (**Theorem 2** and **Conjecture 1** link), Section 2
(**Corollary 5**, **Example 2**, and **Corollaries 6–8**), and Section 3 (*Proofs of Corollaries*)
of Gennady Bachman's *On Heights and Diameters of Ternary Cyclotomic and Inclusion-Exclusion
Polynomials* (`arXiv:2602.07727`, `main.tex:112-120`, `229-333`).

## Main declarations

- `corollary5_general`, `corollary5`: **Corollary 5** (`main.tex:231-237`, `291-295`), proving
  solubility of $A(p, q, r) = h$ in arbitrarily large primes $q < r$ for $h = 1$ and for all
  $h$ with $\gcd(h - 1, p) = 1$ in the ranges $2 \le h \le (p + 1)/2$ ($p$ odd) and
  $h = 2k$, $1 \le k \le l$ ($p = 4l$ or $4l + 2$).
- `theorem2`, `le_ternaryCyclotomicMaxHeight_half`, `theorem2_toward_conjecture`:
  **Theorem 2** (`main.tex:117-120`, `239`) and the lower bound $(p + 1)/2 \le M(p)$ toward
  `Polynomial.TernaryCyclotomicHeightConjecture` (Bachman–Bao–Wu **Conjecture 1**,
  `main.tex:112-116`).
- `example2_a`, `example2_b`, `example2_c`, `example2_d`, `example2_d_neg`: **Example 2**
  (`main.tex:260-268`), solving $D(pqr) = 2, p, 3$ for every odd prime $p$ and proving that
  $D(pqr) = 4$ cannot arise from Theorem 3 under either `(6)` or `(7)`.
- `corollary6`: **Corollary 6** (`main.tex:273-275`, `296-311`), showing that for every fixed
  odd prime $p$, $D(pqr) = d$ is soluble in arbitrarily large primes $q < r$ for at least
  $(p + 1)/2$ distinct values $d \in [2, p]$.
- `corollary7_even`, `corollary7_odd`, `corollary7`: **Corollary 7** (`main.tex:279-281`,
  `312-323`), establishing solubility of $D(pqr) = 2$ and $D(pqr) = 2h$ ($3 \le h < \sqrt{p}$),
  as well as $D(pqr) = p$ and $D(pqr) = p - 2k$ ($1 \le k < \sqrt{p}/2 - 1$), in arbitrarily
  large primes $q < r$.
- `corollary8`: **Corollary 8** (`main.tex:284-286`, `324-332`), proving via Lemma 9
  (`laishramShorey_exists_witness`) that every odd integer $d \ge 3$ occurs as $D(pqr)$ for
  some prime $p$ and arbitrarily large primes $q < r$.

## Source correspondence

- `main.tex` (`arXiv:2602.07727`):
  - Section 1 (`main.tex:112-120`): Conjecture 1 (`TernaryCyclotomicHeightConjecture`), Theorem 2.
  - Section 2 (`main.tex:229-287`): Corollary 5, Example 2, Corollaries 6–8.
  - Section 3 (`main.tex:290-333`): Proofs of Corollaries 5–8 (via Dirichlet's theorem and Lemma 9).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement discrepancies.
-/

public section

namespace Papers.arxiv_2602_07727

open Polynomial

section DirichletAndParameters

private theorem exists_primes_satisfying_hyp6 {p t : ℕ} (hp : 3 ≤ p) (ht1 : 1 ≤ t)
    (htp : t ≤ p - 1) (ht_cop : t.Coprime p) (N : ℕ) :
    ∃ q r : ℕ, N < q ∧ q < r ∧ p ^ 2 < q ∧ q.Prime ∧ r.Prime ∧
      q ≡ t [MOD p] ∧ r * t ≡ 1 [MOD p * q] := by
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max N (p ^ 2)) (by omega : p ≠ 0) ht_cop
  have hp2q : p ^ 2 < q := lt_of_le_of_lt (le_max_right N (p ^ 2)) hq_gt
  have hNq : N < q := lt_of_le_of_lt (le_max_left N (p ^ 2)) hq_gt
  have htp_lt_q : t < q :=
    lt_of_le_of_lt (by omega) (lt_of_le_of_lt (Nat.le_self_pow (by decide) p) hp2q)
  have htq_cop : t.Coprime q :=
    (hq_prime.coprime_iff_not_dvd.2 fun h ↦ by
      have hle := Nat.le_of_dvd (by omega) h
      omega).symm
  have htpq_cop : t.Coprime (p * q) := ht_cop.mul_right htq_cop
  have hpq_ne : p * q ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have : NeZero (p * q) := ⟨hpq_ne⟩
  let a₀ : ℕ := ((t : ZMod (p * q))⁻¹).val
  have ha₀_mul : a₀ * t ≡ 1 [MOD p * q] := by
    rw [Nat.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hmul : (((t : ZMod (p * q))⁻¹).val : ZMod (p * q)) * (t : ZMod (p * q)) = 1 :=
      ZMod.val_inv_mul htpq_cop
    rw [hmul, sub_self]
  have ha₀_cop : a₀.Coprime (p * q) := by
    have hg := ha₀_mul.gcd_eq
    rw [Nat.gcd_one_left] at hg
    exact Nat.Coprime.coprime_dvd_left (dvd_mul_right a₀ t) hg
  obtain ⟨r, hr_gt, hr_prime, hr_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max N q) hpq_ne ha₀_cop
  have hqr : q < r := lt_of_le_of_lt (le_max_right N q) hr_gt
  have hrt_mod : r * t ≡ 1 [MOD p * q] := (hr_mod.mul_right t).trans ha₀_mul
  exact ⟨q, r, hNq, hqr, hp2q, hq_prime, hr_prime, hq_mod, hrt_mod⟩

private theorem height_and_diameter_of_primes {p t q r : ℕ} (hp_prime : p.Prime)
    (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1) (hp2q : p ^ 2 < q) (hqr : q < r)
    (hq_prime : q.Prime) (hr_prime : r.Prime)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    cyclotomicHeight (p * q * r) = usParam p t + 1 ∧
      (cyclotomicDiameter (p * q * r) : ℤ) =
        (if usParam p t < utParam p t then 2 * (usParam p t : ℤ) + 2
          else 2 * (usParam p t : ℤ) + 1) := by
  have hie := inclusionExclusionTernary_prime hp_prime hq_prime hr_prime ℤ
  obtain ⟨hht, hdiam⟩ := theorem3_height_and_diameter_of_gt_one hp ht2 htp hp2q hqr hq_mod hrt_mod
  rw [cyclotomicHeight_def, natCast_cyclotomicDiameter, ← hie]
  exact ⟨hht, hdiam⟩

private theorem sParam_inv_self {p t : ℕ} (hp : 3 ≤ p) (ht1 : 1 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) : sParam p (sParam p t) = t := by
  have hmod : t * sParam p t ≡ 1 [MOD p] := by
    rw [mul_comm]; exact sParam_mul_modEq ht_cop
  exact (sParam_unique hp (sParam_coprime ht_cop) ht1 htp hmod).symm

private theorem coprime_sub_of_coprime {p a : ℕ} (hap : a ≤ p) (h : a.Coprime p) :
    (p - a).Coprime p := by
  refine Nat.coprime_of_dvd' fun d _ hd1 hd2 ↦ ?_
  have hds : d ∣ a :=
    (Nat.dvd_add_iff_right hd1).2 ((show p = (p - a) + a by omega) ▸ hd2)
  have hg : d ∣ a.gcd p := Nat.dvd_gcd hds hd2
  rwa [h] at hg

private theorem sParam_sub_self {p t : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) : sParam p (p - t) = p - sParam p t := by
  have hs1 := one_le_sParam hp ht_cop
  have hslt := sParam_lt hp t
  have htc : (p - t).Coprime p := coprime_sub_of_coprime (by omega) ht_cop
  have hmod : (p - sParam p t : ℤ) * (p - t : ℕ) ≡ 1 [ZMOD p] := by
    have hst : (sParam p t : ℤ) * t ≡ 1 [ZMOD p] :=
      Int.natCast_modEq_iff.2 (sParam_mul_modEq ht_cop)
    rw [Nat.cast_sub (by omega)]
    have heq : ((p : ℤ) - sParam p t) * ((p : ℤ) - t) =
        (sParam p t : ℤ) * t + p * (p - sParam p t - t) := by ring
    rw [heq]
    exact (Int.modEq_iff_dvd.2 ⟨-(p - sParam p t - t), by ring⟩).trans hst
  have hmod_nat : (p - sParam p t) * (p - t) ≡ 1 [MOD p] := by
    rw [← Int.natCast_modEq_iff]
    simpa [Nat.cast_sub hslt.le] using hmod
  exact (sParam_unique hp htc (by omega) (by omega) hmod_nat).symm

private theorem inv_of_lt_half {p a : ℕ} (hp : 3 ≤ p) (ha2 : 2 ≤ a) (ha_lt : 2 * a < p)
    (ha_cop : a.Coprime p) :
    ∃ t : ℕ, 2 ≤ t ∧ t ≤ p - 1 ∧ t.Coprime p ∧ sParam p t = a ∧ usParam p t = a := by
  let t : ℕ := sParam p a
  have ht1 : 1 ≤ t := one_le_sParam hp ha_cop
  have htp : t ≤ p - 1 := by have := sParam_lt hp a; omega
  have ht_cop : t.Coprime p := sParam_coprime ha_cop
  have hs_eq : sParam p t = a := sParam_inv_self hp (by omega) (by omega) ha_cop
  have ht_ne1 : t ≠ 1 := by
    intro ht1'
    have h1 := sParam_mul_modEq ha_cop
    change t * a ≡ 1 [MOD p] at h1
    rw [ht1', one_mul, Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega
  have hus : usParam p t = a := by
    rw [usParam_def, hs_eq]
    exact min_eq_left (by omega)
  exact ⟨t, by omega, htp, ht_cop, hs_eq, hus⟩

end DirichletAndParameters

section Corollary5AndTheorem2

/-- **Corollary 5**, unified formulation (`main.tex:231-237`, `291-295`): for fixed $p \ge 3$,
the equation $A(p, q, r) = h$ has solutions in arbitrarily large primes $q < r$ whenever $h = 1$
or both $2 \le h$, $2(h - 1) < p$, and $\gcd(h - 1, p) = 1$. -/
theorem corollary5_general {p h : ℕ} (hp : 3 ≤ p)
    (hh : h = 1 ∨ (2 ≤ h ∧ 2 * (h - 1) < p ∧ (h - 1).Coprime p)) (N : ℕ) :
    ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧
      (inclusionExclusionTernary p q r ℤ).coeffHeight = h := by
  rcases hh with rfl | ⟨hh2, hh_lt, hh_cop⟩
  · obtain ⟨q, r, hNq, hqr, hp2q, hq_prime, hr_prime, hq_mod, hrt_mod⟩ :=
      exists_primes_satisfying_hyp6 hp le_rfl (by omega) (Nat.coprime_one_left p) N
    obtain ⟨_, _, _, hht, _⟩ := theorem3_part_i hp hp2q hqr hq_mod hrt_mod
    exact ⟨q, r, hNq, hqr, hq_prime, hr_prime, hht⟩
  · rcases eq_or_lt_of_le hh2 with rfl | hh3
    · let t : ℕ := p - 1
      have ht_cop : t.Coprime p := coprime_sub_of_coprime (by omega) (Nat.coprime_one_left p)
      have hs_eq : sParam p t = p - 1 := by
        simpa [t, sParam_one hp] using
          sParam_sub_self hp (t := 1) (by omega) (Nat.coprime_one_left p)
      have hus_eq : usParam p t = 1 := by rw [usParam_def, hs_eq]; omega
      obtain ⟨q, r, hNq, hqr, hp2q, hq_prime, hr_prime, hq_mod, hrt_mod⟩ :=
        exists_primes_satisfying_hyp6 hp (by omega) (by dsimp [t]; omega) ht_cop N
      obtain ⟨hht, _⟩ :=
        theorem3_height_and_diameter_of_gt_one hp (by dsimp [t]; omega) (by dsimp [t]; omega)
          hp2q hqr hq_mod hrt_mod
      rw [hus_eq] at hht
      exact ⟨q, r, hNq, hqr, hq_prime, hr_prime, hht⟩
    · obtain ⟨t, ht2, htp, ht_cop, _, hus⟩ :=
        inv_of_lt_half hp (by omega) hh_lt hh_cop
      obtain ⟨q, r, hNq, hqr, hp2q, hq_prime, hr_prime, hq_mod, hrt_mod⟩ :=
        exists_primes_satisfying_hyp6 hp (by omega) htp ht_cop N
      obtain ⟨hht, _⟩ :=
        theorem3_height_and_diameter_of_gt_one hp ht2 htp hp2q hqr hq_mod hrt_mod
      rw [hus] at hht
      exact ⟨q, r, hNq, hqr, hq_prime, hr_prime, by omega⟩

/-- **Corollary 5** (`main.tex:231-237`, `291-295`): for fixed $p \ge 3$, $A(p, q, r) = h$
is soluble in arbitrarily large primes $q < r$ for $h = 1$ and for all $h$ with
$\gcd(h - 1, p) = 1$ satisfying either $2 \le h \le (p + 1)/2$ ($p$ odd) or
$h = 2k$ with $1 \le k \le l$ ($p = 4l$ or $p = 4l + 2$). -/
theorem corollary5 {p h : ℕ} (hp : 3 ≤ p)
    (hh : h = 1 ∨
      ((h - 1).Coprime p ∧
        ((Odd p ∧ 2 ≤ h ∧ h ≤ (p + 1) / 2) ∨
          (∃ l k : ℕ, (p = 4 * l ∨ p = 4 * l + 2) ∧ 1 ≤ k ∧ k ≤ l ∧ h = 2 * k))))
    (N : ℕ) :
    ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧
      (inclusionExclusionTernary p q r ℤ).coeffHeight = h := by
  rcases hh with rfl | ⟨hh_cop, hodd | ⟨l, k, hp_even, hk1, hkl, rfl⟩⟩
  · exact corollary5_general hp (Or.inl rfl) N
  · rcases hodd with ⟨⟨m, rfl⟩, hh2, hh_le⟩
    exact corollary5_general hp (Or.inr ⟨hh2, by omega, hh_cop⟩) N
  · refine corollary5_general hp (Or.inr ⟨by omega, ?_, hh_cop⟩) N
    rcases hp_even with rfl | rfl <;> omega

/-- **Theorem 2** (`main.tex:117-120`, `239`): for every odd prime $p$ and every integer
$1 \le h \le (p + 1)/2$, there exist arbitrarily large primes $q < r$ such that $A(pqr) = h$. -/
theorem theorem2 {p h : ℕ} (hp_prime : p.Prime) (hp_odd : 2 < p)
    (hh1 : 1 ≤ h) (hh_le : h ≤ (p + 1) / 2) (N : ℕ) :
    ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧ cyclotomicHeight (p * q * r) = h := by
  have hh_case : h = 1 ∨ (2 ≤ h ∧ 2 * (h - 1) < p ∧ (h - 1).Coprime p) := by
    rcases eq_or_lt_of_le hh1 with rfl | hh2
    · exact Or.inl rfl
    · right
      have hlt : h - 1 < p := by omega
      have hcop : (h - 1).Coprime p :=
        (hp_prime.coprime_iff_not_dvd.2 fun hdvd ↦
          by have := Nat.le_of_dvd (by omega) hdvd; omega).symm
      exact ⟨hh2, by omega, hcop⟩
  obtain ⟨q, r, hNq, hqr, hq_prime, hr_prime, hht⟩ := corollary5_general hp_odd hh_case (max N p)
  have hlt_q : N < q := lt_of_le_of_lt (le_max_left N p) hNq
  have hie := inclusionExclusionTernary_prime hp_prime hq_prime hr_prime ℤ
  refine ⟨q, r, hlt_q, hqr, hq_prime, hr_prime, ?_⟩
  rw [cyclotomicHeight_def, ← hie, hht]

/-- Lower bound toward **Conjecture 1** (`TernaryCyclotomicHeightConjecture`,
`main.tex:112-119`): for every odd prime $p$, $(p + 1)/2 \le M(p)$. -/
theorem le_ternaryCyclotomicMaxHeight_half {p : ℕ} (hp_prime : p.Prime) (hp_odd : 2 < p) :
    (p + 1) / 2 ≤ ternaryCyclotomicMaxHeight p := by
  obtain ⟨q, r, hpq, hqr, hq_prime, hr_prime, hht⟩ :=
    theorem2 hp_prime hp_odd (by omega : 1 ≤ (p + 1) / 2) le_rfl p
  exact hht ▸ le_ternaryCyclotomicMaxHeight hp_prime hq_prime hr_prime hpq hqr

/-- Partial step toward **Conjecture 1** (`TernaryCyclotomicHeightConjecture`,
`main.tex:112-119`): the conjecture's conclusion holds unconditionally throughout the range
$1 \le h \le (p + 1)/2$. -/
theorem theorem2_toward_conjecture :
    ∀ p : ℕ, p.Prime → 2 < p → ∀ h : ℕ, 1 ≤ h → h ≤ (p + 1) / 2 →
      ∀ N : ℕ, ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧ cyclotomicHeight (p * q * r) = h :=
  fun _ hp hp2 _ hh1 hh_le N ↦ theorem2 hp hp2 hh1 hh_le N

end Corollary5AndTheorem2

section Example2AndCorollaries6To8

/-- **Example 2(a)** (`main.tex:263`): Theorem 3(i) solves $D(pqr) = 2$ in arbitrarily large
primes $q < r$ for every odd prime $p$. -/
theorem example2_a {p : ℕ} (hp_prime : p.Prime) (hp_odd : 2 < p) (N : ℕ) :
    ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧ cyclotomicDiameter (p * q * r) = 2 := by
  obtain ⟨q, r, hNq, hqr, hp2q, hq_prime, hr_prime, hq_mod, hrt_mod⟩ :=
    exists_primes_satisfying_hyp6 hp_odd le_rfl (by omega) (Nat.coprime_one_left p) (max N p)
  obtain ⟨_, _, _, _, hdiam⟩ := theorem3_part_i hp_odd hp2q hqr hq_mod hrt_mod
  have hie := inclusionExclusionTernary_prime hp_prime hq_prime hr_prime ℤ
  have hdiam_nat : cyclotomicDiameter (p * q * r) = 2 := by
    apply Int.ofNat.inj
    change (cyclotomicDiameter (p * q * r) : ℤ) = (2 : ℤ)
    rw [natCast_cyclotomicDiameter, ← hie, hdiam]
  exact ⟨q, r, lt_of_le_of_lt (le_max_left N p) hNq, hqr, hq_prime, hr_prime, hdiam_nat⟩

/-- **Example 2(b)** (`main.tex:264`): taking $t = 2$ (for which $s = (p + 1)/2$, hence
$(\underline{t}, \underline{s}) = (2, (p - 1)/2)$ for $p \ge 5$ and $(1, 1)$ for $p = 3$) solves
$D(pqr) = p$ in arbitrarily large primes $q < r$ for every odd prime $p$. -/
theorem example2_b {p : ℕ} (hp_prime : p.Prime) (hp_odd : 2 < p) (N : ℕ) :
    ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧ cyclotomicDiameter (p * q * r) = p := by
  have hp_odd_nat : Odd p := hp_prime.odd_of_ne_two (by omega)
  obtain ⟨m, rfl⟩ := hp_odd_nat
  have hm1 : 1 ≤ m := by omega
  have ht_cop : (2 : ℕ).Coprime (2 * m + 1) := by simp
  have hs_val : sParam (2 * m + 1) 2 = m + 1 :=
    (sParam_unique (p := 2 * m + 1) (t := 2) (s' := m + 1) (by omega) ht_cop
      (by omega) (by omega) (Nat.modEq_iff_dvd.2 ⟨-1, by push_cast; ring⟩)).symm
  have hus_val : usParam (2 * m + 1) 2 = m := by
    rw [usParam_def, hs_val]; omega
  have hut_le : utParam (2 * m + 1) 2 ≤ usParam (2 * m + 1) 2 := by
    rw [utParam_def, hus_val]; omega
  obtain ⟨q, r, hNq, hqr, hp2q, hq_prime, hr_prime, hq_mod, hrt_mod⟩ :=
    exists_primes_satisfying_hyp6 (by omega : 3 ≤ 2 * m + 1) (by omega) (by omega) ht_cop
      (max N (2 * m + 1))
  obtain ⟨_, hdiam⟩ := height_and_diameter_of_primes hp_prime (by omega) le_rfl (by omega)
    hp2q hqr hq_prime hr_prime hq_mod hrt_mod
  rw [ite_eq_right (not_lt.2 hut_le), hus_val] at hdiam
  have hdiam_nat : cyclotomicDiameter ((2 * m + 1) * q * r) = 2 * m + 1 := by omega
  exact ⟨q, r, lt_of_le_of_lt (le_max_left N (2 * m + 1)) hNq, hqr, hq_prime, hr_prime, hdiam_nat⟩

/-- **Example 2(c)** (`main.tex:265`): Theorem 3(iii) with $t = s = p - 1$ ($\underline{t} =
\underline{s} = 1$) solves $D(pqr) = 3$ in arbitrarily large primes $q < r$ for every odd
prime $p$. -/
theorem example2_c {p : ℕ} (hp_prime : p.Prime) (hp_odd : 2 < p) (N : ℕ) :
    ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧ cyclotomicDiameter (p * q * r) = 3 := by
  have ht_cop : (p - 1).Coprime p :=
    coprime_sub_of_coprime (by omega : 1 ≤ p) (Nat.coprime_one_left p)
  have hs_val : sParam p (p - 1) = p - 1 := by
    have := sParam_sub_self hp_odd (by omega) (Nat.coprime_one_left p)
    rwa [sParam_one hp_odd] at this
  have hut_val : utParam p (p - 1) = 1 := by rw [utParam_def]; omega
  have hus_val : usParam p (p - 1) = 1 := by rw [usParam_def, hs_val]; omega
  obtain ⟨q, r, hNq, hqr, hp2q, hq_prime, hr_prime, hq_mod, hrt_mod⟩ :=
    exists_primes_satisfying_hyp6 hp_odd (by omega) le_rfl ht_cop (max N p)
  have hie := inclusionExclusionTernary_prime hp_prime hq_prime hr_prime ℤ
  obtain ⟨_, _, _, hdiam⟩ := theorem3_part_iii hp_odd (by omega) le_rfl hp2q hqr hq_mod hrt_mod
    (by omega : utParam p (p - 1) ≤ usParam p (p - 1))
    (Or.inr ⟨by omega, by omega⟩)
  rw [hus_val] at hdiam
  have hdiam_nat : cyclotomicDiameter (p * q * r) = 3 := by
    apply Int.ofNat.inj
    change (cyclotomicDiameter (p * q * r) : ℤ) = (3 : ℤ)
    rw [natCast_cyclotomicDiameter, ← hie, hdiam]; norm_num
  exact ⟨q, r, lt_of_le_of_lt (le_max_left N p) hNq, hqr, hq_prime, hr_prime, hdiam_nat⟩

/-- **Example 2(d)** (`main.tex:266`): no triple satisfying Theorem 3's hypothesis `(6)`
has diameter $4$. -/
theorem example2_d {p t q r : ℕ} (hp : 3 ≤ p) (ht1 : 1 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hqr : q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    (inclusionExclusionTernary p q r ℤ).coeffDiameter ≠ 4 := by
  have ht_cop := coprime_tp_of_hyp hrt_mod
  rcases eq_or_lt_of_le ht1 with rfl | ht2
  · obtain ⟨_, _, _, _, hdiam⟩ := theorem3_part_i hp hp2q hqr hq_mod hrt_mod
    omega
  · obtain ⟨_, hdiam⟩ :=
      theorem3_height_and_diameter_of_gt_one hp ht2 htp hp2q hqr hq_mod hrt_mod
    split_ifs at hdiam with hlt
    · intro heq
      have hus1 : usParam p t = 1 := by omega
      have hus_cases : usParam p t = sParam p t ∨ usParam p t = p - sParam p t := by
        rw [usParam_def]; exact min_choice (sParam p t) (p - sParam p t)
      have hs1 := one_le_sParam hp ht_cop
      have hslt := sParam_lt hp t
      have hut2 : 2 ≤ utParam p t := by omega
      rcases hus_cases with hs_eq | hs_eq
      · have hs : sParam p t = 1 := by omega
        have ht_eq : t = 1 := by
          have := sParam_inv_self hp (by omega) htp ht_cop
          rw [hs, sParam_one hp] at this
          exact this.symm
        omega
      · have hs : sParam p t = p - 1 := by omega
        have ht_eq : t = p - 1 := by
          have h1 := sParam_inv_self hp (by omega) htp ht_cop
          have h2 := sParam_sub_self hp (by omega) (Nat.coprime_one_left p)
          rw [sParam_one hp] at h2
          rw [hs, h2] at h1
          exact h1.symm
        rw [utParam_def, ht_eq] at hut2
        omega
    · omega

/-- **Example 2(d)**, negative congruence case (`main.tex:266`, `(7)`): no triple satisfying
Theorem 3's hypothesis `(7)` has diameter $4$. -/
theorem example2_d_neg {p t q r' : ℕ} (hp : 3 ≤ p) (ht1 : 1 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hqr' : q < r') (hq_mod : q ≡ t [MOD p])
    (hr't_mod : (r' : ℤ) * t ≡ -1 [ZMOD (p * q : ℕ)]) :
    (inclusionExclusionTernary p q r' ℤ).coeffDiameter ≠ 4 := by
  have hq_pos : 0 < q := by nlinarith only [hp, hp2q]
  have hpq_ge3 : 3 ≤ p * q := by nlinarith only [hp, hq_pos]
  let r : ℕ := (r' + q + 1) * (p * q) - r'
  have hmul_gt : r' + q < (r' + q + 1) * (p * q) := by nlinarith only [hpq_ge3]
  have hqr : q < r := by dsimp [r]; omega
  have hrt_mod : r * t ≡ 1 [MOD p * q] := by
    rw [← Int.natCast_modEq_iff]
    have hr_z : (r : ℤ) = ((r' : ℤ) + q + 1) * ((p * q : ℕ) : ℤ) - r' := by
      dsimp [r]
      rw [Nat.cast_sub (by omega : r' ≤ (r' + q + 1) * (p * q)), Nat.cast_mul]
      push_cast
      ring
    have hmod_r : (r : ℤ) ≡ -(r' : ℤ) [ZMOD (p * q : ℕ)] := by
      rw [hr_z, Int.modEq_iff_dvd]
      refine ⟨-((r' : ℤ) + q + 1), ?_⟩
      ring
    have hmul : (r : ℤ) * t ≡ -((r' : ℤ) * t) [ZMOD (p * q : ℕ)] := by
      simpa [neg_mul] using hmod_r.mul_right (t : ℤ)
    simpa using hmul.trans hr't_mod.neg
  have hdiam_eq := (theorem3_neg_coeffSet hp hp2q hqr hqr' hq_mod hrt_mod hr't_mod).2.2.2.2
  rw [hdiam_eq]
  exact example2_d hp ht1 htp hp2q hqr hq_mod hrt_mod

private noncomputable def diamVal (p t : ℕ) : ℕ :=
  if t = 1 then 2
  else if usParam p t < utParam p t then 2 * usParam p t + 2 else 2 * usParam p t + 1

private theorem diamVal_eq_two_or_ge_three {p t : ℕ} (hp : 3 ≤ p) (ht_cop : t.Coprime p) :
    (t = 1 → diamVal p t = 2) ∧ (2 ≤ t → 3 ≤ diamVal p t ∧ diamVal p t ≤ p) := by
  constructor
  · intro ht; rw [diamVal, ite_eq_left ht]
  · intro ht2
    rw [diamVal, ite_eq_right (by omega)]
    have hs1 := one_le_sParam hp ht_cop
    have hslt := sParam_lt hp t
    have hus1 : 1 ≤ usParam p t := by rw [usParam_def]; omega
    have hus_lt : 2 * usParam p t < p := by
      have hs_cop := sParam_coprime ht_cop
      by_contra hge
      have hus_le : 2 * usParam p t ≤ p := by rw [usParam_def]; omega
      have heq : 2 * usParam p t = p := by omega
      have hdvd : usParam p t ∣ p := ⟨2, by omega⟩
      have hcop : (usParam p t).Coprime p := by
        rw [usParam_def]
        rcases min_choice (sParam p t) (p - sParam p t) with h | h <;> rw [h]
        · exact hs_cop
        · exact coprime_sub_of_coprime hslt.le hs_cop
      have := hcop.eq_one_of_dvd hdvd
      omega
    have hut_le : 2 * utParam p t ≤ p := by rw [utParam_def]; omega
    split_ifs with hlt
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩

private theorem diamVal_usParam {p t : ℕ} (ht2 : 2 ≤ t) :
    (diamVal p t - 1) / 2 = usParam p t := by
  rw [diamVal, ite_eq_right (by omega)]
  split_ifs <;> omega

private theorem diamVal_fiber_le_two {p : ℕ} (hp_prime : p.Prime) (hp_odd : 2 < p)
    (d : ℕ) :
    ((Finset.Icc 2 (p - 1)).filter (fun t ↦ diamVal p t = d)).card ≤ 2 := by
  classical
  set F := (Finset.Icc 2 (p - 1)).filter (fun t ↦ diamVal p t = d)
  by_cases hne : F.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have hsub : F ⊆ ({t₀, p - t₀} : Finset ℕ) := by
      intro t ht
      simp only [F, Finset.mem_filter, Finset.mem_Icc] at ht ht₀
      have hcop : t.Coprime p :=
        (hp_prime.coprime_iff_not_dvd.2 fun hd ↦
          by have := Nat.le_of_dvd (by omega) hd; omega).symm
      have hcop₀ : t₀.Coprime p :=
        (hp_prime.coprime_iff_not_dvd.2 fun hd ↦
          by have := Nat.le_of_dvd (by omega) hd; omega).symm
      have hus : usParam p t = usParam p t₀ := by
        rw [← diamVal_usParam ht.1.1, ← diamVal_usParam ht₀.1.1, ht.2, ht₀.2]
      have hmin : sParam p t = sParam p t₀ ∨ sParam p t = p - sParam p t₀ := by
        rw [usParam_def, usParam_def] at hus
        rcases min_choice (sParam p t) (p - sParam p t) with h | h <;>
          rcases min_choice (sParam p t₀) (p - sParam p t₀) with h₀ | h₀ <;>
          rw [h, h₀] at hus
        · left; exact hus
        · right; exact hus
        · right
          have := sParam_lt hp_odd t
          have := sParam_lt hp_odd t₀
          omega
        · left
          have h1 := sParam_lt hp_odd t
          have h2 := sParam_lt hp_odd t₀
          omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hmin with h | h
      · left
        have h1 := sParam_inv_self hp_odd (by omega) ht.1.2 hcop
        have h2 := sParam_inv_self hp_odd (by omega) ht₀.1.2 hcop₀
        rw [h] at h1
        exact h1.symm.trans h2
      · right
        have h1 := sParam_inv_self hp_odd (by omega) ht.1.2 hcop
        have h2 := sParam_sub_self hp_odd ht₀.1.2 hcop₀
        have h3 := sParam_inv_self hp_odd (by omega) (by omega : p - t₀ ≤ p - 1)
          (coprime_sub_of_coprime (by omega) hcop₀)
        rw [h2, ← h] at h3
        exact h1.symm.trans h3
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    omega

/-- **Corollary 6** (`main.tex:273-275`, `296-311`): for every fixed odd prime $p$, the equation
$D(pqr) = d$ is soluble in arbitrarily large primes $q < r$ for at least $(p + 1)/2$ distinct
values $2 \le d \le p$. -/
theorem corollary6 {p : ℕ} (hp_prime : p.Prime) (hp_odd : 2 < p) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 2 p ∧ (p + 1) / 2 ≤ S.card ∧
      ∀ d ∈ S, ∀ N : ℕ, ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧
        cyclotomicDiameter (p * q * r) = d := by
  classical
  let A := Finset.Icc 2 (p - 1)
  let B := A.image (diamVal p)
  let S := insert 2 B
  have h2_not_mem : 2 ∉ B := by
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨t, ht, hdt⟩ := hmem
    rw [Finset.mem_Icc] at ht
    have hcop : t.Coprime p :=
      (hp_prime.coprime_iff_not_dvd.2 fun hd ↦
        by have := Nat.le_of_dvd (by omega) hd; omega).symm
    have hb := (diamVal_eq_two_or_ge_three hp_odd hcop).2 ht.1
    omega
  have hfib : A.card ≤ 2 * B.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := diamVal p) fun t ht ↦
      Finset.mem_image_of_mem _ ht]
    calc
      ∑ d ∈ B, (A.filter (fun t ↦ diamVal p t = d)).card
          ≤ ∑ _d ∈ B, 2 := Finset.sum_le_sum fun d _ ↦ diamVal_fiber_le_two hp_prime hp_odd d
      _ = 2 * B.card := by simp [mul_comm]
  have hA_card : A.card = p - 2 := by
    dsimp only [A]; rw [Nat.card_Icc]; omega
  have hp_odd_nat : Odd p := hp_prime.odd_of_ne_two (by omega)
  obtain ⟨m, rfl⟩ := hp_odd_nat
  have hm1 : 1 ≤ m := by omega
  have hB_ge : m ≤ B.card := by omega
  have hS_card : (2 * m + 1 + 1) / 2 ≤ S.card := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem h2_not_mem]
    omega
  have hS_sub : S ⊆ Finset.Icc 2 (2 * m + 1) := by
    intro d hd
    dsimp only [S] at hd
    rw [Finset.mem_insert] at hd
    rcases hd with rfl | hdB
    · exact Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    · rw [Finset.mem_image] at hdB
      obtain ⟨t, ht, rfl⟩ := hdB
      rw [Finset.mem_Icc] at ht
      have hcop : t.Coprime (2 * m + 1) :=
        (hp_prime.coprime_iff_not_dvd.2 fun hdv ↦
          by have := Nat.le_of_dvd (by omega) hdv; omega).symm
      have hb := (diamVal_eq_two_or_ge_three hp_odd hcop).2 ht.1
      exact Finset.mem_Icc.2 ⟨by omega, hb.2⟩
  have hS_sol : ∀ d ∈ S, ∀ N : ℕ, ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧
      cyclotomicDiameter ((2 * m + 1) * q * r) = d := by
    intro d hd N
    dsimp only [S] at hd
    rw [Finset.mem_insert] at hd
    rcases hd with rfl | hdB
    · exact example2_a hp_prime hp_odd N
    · rw [Finset.mem_image] at hdB
      obtain ⟨t, ht, rfl⟩ := hdB
      rw [Finset.mem_Icc] at ht
      have hcop : t.Coprime (2 * m + 1) :=
        (hp_prime.coprime_iff_not_dvd.2 fun hdv ↦
          by have := Nat.le_of_dvd (by omega) hdv; omega).symm
      obtain ⟨q, r, hNq, hqr, hp2q, hq_prime, hr_prime, hq_mod, hrt_mod⟩ :=
        exists_primes_satisfying_hyp6 hp_odd (by omega) ht.2 hcop (max N (2 * m + 1))
      obtain ⟨_, hdiam⟩ := height_and_diameter_of_primes hp_prime hp_odd ht.1 ht.2 hp2q hqr
        hq_prime hr_prime hq_mod hrt_mod
      have hd_eq : diamVal (2 * m + 1) t =
          if usParam (2 * m + 1) t < utParam (2 * m + 1) t then
            2 * usParam (2 * m + 1) t + 2
          else 2 * usParam (2 * m + 1) t + 1 := by
        rw [diamVal, ite_eq_right (by omega)]
      have hdiam_nat : cyclotomicDiameter ((2 * m + 1) * q * r) = diamVal (2 * m + 1) t := by
        rw [hd_eq]; split_ifs at hdiam ⊢ <;> omega
      exact ⟨q, r, lt_of_le_of_lt (le_max_left N (2 * m + 1)) hNq, hqr, hq_prime, hr_prime,
        hdiam_nat⟩
  exact ⟨S, hS_sub, hS_card, hS_sol⟩

/-- **Corollary 7**, even diameters (`main.tex:279-281`, `312-315`): for any odd prime $p$ and any
$3 \le h < \sqrt{p}$, there exist arbitrarily large primes $q < r$ with $D(pqr) = 2h$. -/
theorem corollary7_even {p h : ℕ} (hp_prime : p.Prime) (hp_odd : 2 < p)
    (hh3 : 3 ≤ h) (hh_sqrt : (h : ℝ) < Real.sqrt p) (N : ℕ) :
    ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧ cyclotomicDiameter (p * q * r) = 2 * h := by
  have hsq : h ^ 2 < p := by
    exact_mod_cast (Real.lt_sqrt (by positivity : (0 : ℝ) ≤ h)).1 hh_sqrt
  let a : ℕ := h - 1
  have ha2 : 2 ≤ a := by omega
  have ha_sq : a ^ 2 + 2 * a + 1 < p := by
    have : (a + 1) ^ 2 < p := by simpa [a, Nat.sub_add_cancel (by omega : 1 ≤ h)] using hsq
    nlinarith only [this]
  have ha_lt_p : a < p := by nlinarith only [ha2, ha_sq]
  have ha_cop : a.Coprime p :=
    (hp_prime.coprime_iff_not_dvd.2 fun hd ↦
      by have := Nat.le_of_dvd (by omega) hd; omega).symm
  obtain ⟨t, ht2, htp, ht_cop, hs_eq, hus_eq⟩ :=
    inv_of_lt_half hp_odd ha2 (by nlinarith only [ha2, ha_sq]) ha_cop
  let b : ℕ := utParam p t
  have hb1 : 1 ≤ b := by
    dsimp only [b]; rw [utParam_def]; omega
  have hba_lt : a < b := by
    have hprod_ge : p - 1 ≤ a * b := by
      have hmod : sParam p t * t ≡ 1 [MOD p] := sParam_mul_modEq ht_cop
      rw [hs_eq] at hmod
      have hb_cases : b = t ∨ b = p - t := by
        change utParam p t = t ∨ utParam p t = p - t
        rw [utParam_def]
        exact min_choice t (p - t)
      rcases hb_cases with hb | hb
      · have hpos : 0 < a * b := by positivity
        have hdv : p ∣ a * b - 1 := by
          rw [← Int.natCast_dvd_natCast, Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_one]
          exact Int.modEq_iff_dvd.1 (Int.natCast_modEq_iff.2
            (by rw [hb]; exact hmod)).symm
        rcases eq_or_lt_of_le (Nat.zero_le (a * b - 1)) with heq | hlt
        · have : a * b = 1 := by omega
          have := Nat.eq_one_of_mul_eq_one_right this
          omega
        · have hle' := Nat.le_of_dvd hlt hdv
          omega
      · have hmod_neg : (a : ℤ) * b ≡ -1 [ZMOD p] := by
          have hz := Int.natCast_modEq_iff.2 hmod
          have hbe : (b : ℤ) = (p : ℤ) - t := by
            rw [hb, Nat.cast_sub (by omega : t ≤ p)]
          rw [hbe, show (a : ℤ) * ((p : ℤ) - t) = (a : ℤ) * p - t * a by ring, Int.modEq_iff_dvd]
          have hzd : (p : ℤ) ∣ 1 - (a : ℤ) * t := by
            simpa [Nat.cast_mul, Nat.cast_one] using Int.modEq_iff_dvd.1 hz
          obtain ⟨k, hk⟩ := hzd
          refine ⟨-k - a, ?_⟩
          rw [show (-1 : ℤ) - ((a : ℤ) * p - t * a) = -(1 - (a : ℤ) * t) - p * a by ring, hk]
          ring
        have hdv : (p : ℤ) ∣ (a : ℤ) * b + 1 := Int.modEq_iff_dvd.1 hmod_neg.symm
        have hpos : (0 : ℤ) < (a : ℤ) * b + 1 := by positivity
        have hle := Int.le_of_dvd hpos hdv
        omega
    have ha_sq_lt1 : a ^ 2 + 1 < p := by nlinarith only [ha2, ha_sq]
    have ha_sq_lt : a ^ 2 < p - 1 := by omega
    nlinarith only [hprod_ge, ha_sq_lt]
  have hus_lt : usParam p t < utParam p t := by rwa [hus_eq]
  obtain ⟨q, r, hNq, hqr, hp2q, hq_prime, hr_prime, hq_mod, hrt_mod⟩ :=
    exists_primes_satisfying_hyp6 hp_odd (by omega) htp ht_cop (max N p)
  obtain ⟨_, hdiam⟩ := height_and_diameter_of_primes hp_prime hp_odd ht2 htp hp2q hqr
    hq_prime hr_prime hq_mod hrt_mod
  rw [ite_eq_left hus_lt, hus_eq] at hdiam
  exact ⟨q, r, lt_of_le_of_lt (le_max_left N p) hNq, hqr, hq_prime, hr_prime, by omega⟩

/-- **Corollary 7**, odd diameters (`main.tex:279-281`, `316-322`): for any odd prime $p$ and any
$1 \le k < \sqrt{p}/2 - 1$, there exist arbitrarily large primes $q < r$ with $D(pqr) = p - 2k$. -/
theorem corollary7_odd {p k : ℕ} (hp_prime : p.Prime) (hp_odd : 2 < p)
    (hk1 : 1 ≤ k) (hk_sqrt : (k : ℝ) < Real.sqrt p / 2 - 1) (N : ℕ) :
    ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧ cyclotomicDiameter (p * q * r) = p - 2 * k := by
  have hk_sq : (2 * k + 2) ^ 2 < p := by
    have hlt : (2 * (k : ℝ) + 2) < Real.sqrt p := by linarith
    exact_mod_cast (Real.lt_sqrt (by positivity : (0 : ℝ) ≤ 2 * k + 2)).1 hlt
  have hp17 : 17 ≤ p := by
    have : 4 ^ 2 ≤ (2 * k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hp_odd_nat : Odd p := hp_prime.odd_of_ne_two (by omega)
  obtain ⟨m, rfl⟩ := hp_odd_nat
  have hkm : k + 2 ≤ m := by nlinarith only [hk1, hk_sq]
  let b : ℕ := m - k
  have hb2 : 2 ≤ b := by omega
  have hbp : 2 * b < 2 * m + 1 := by omega
  have hb_cop : b.Coprime (2 * m + 1) :=
    (hp_prime.coprime_iff_not_dvd.2 fun hd ↦
      by have := Nat.le_of_dvd (by omega) hd; omega).symm
  obtain ⟨t, ht2, htp, ht_cop, hs_eq, hus_eq⟩ := inv_of_lt_half hp_odd hb2 hbp hb_cop
  let a : ℕ := utParam (2 * m + 1) t
  have ha1 : 1 ≤ a := by dsimp only [a]; rw [utParam_def]; omega
  have ham : a ≤ m := by dsimp only [a]; rw [utParam_def]; omega
  let l : ℕ := m - a
  have hl_eq : a = m - l := by omega
  have hlk : k ≤ l := by
    by_contra hlt
    have hlk_le : l + 1 ≤ k := by omega
    have hprod_lt : (2 * (l : ℤ) + 1) * (2 * k + 1) < (2 * m + 1 : ℤ) - 4 := by
      have h1 : (l : ℤ) + 1 ≤ k := Int.ofNat_le.2 hlk_le
      have h2 : (1 : ℤ) ≤ k := Int.ofNat_le.2 hk1
      have h3 : (2 * (k : ℤ) + 2) ^ 2 < 2 * m + 1 := by exact_mod_cast hk_sq
      nlinarith only [h1, h2, h3]
    have hmod_pm : (a : ℤ) * b ≡ 1 [ZMOD (2 * m + 1)] ∨
        (a : ℤ) * b ≡ -1 [ZMOD (2 * m + 1)] := by
      have hst : (sParam (2 * m + 1) t : ℤ) * t ≡ 1 [ZMOD (2 * m + 1)] :=
        Int.natCast_modEq_iff.2 (sParam_mul_modEq ht_cop)
      rw [hs_eq] at hst
      have ha_cases : a = t ∨ a = 2 * m + 1 - t := by
        change utParam (2 * m + 1) t = t ∨ utParam (2 * m + 1) t = 2 * m + 1 - t
        rw [utParam_def]
        exact min_choice t (2 * m + 1 - t)
      rcases ha_cases with h | h
      · left; rw [h, mul_comm (t : ℤ) b]; exact hst
      · right
        rw [h, Nat.cast_sub (by omega : t ≤ 2 * m + 1),
          show (((2 * m + 1 : ℕ) : ℤ) - t) * b = ((2 * m + 1 : ℕ) : ℤ) * b - b * t by ring,
          Int.modEq_iff_dvd]
        have hzd : ((2 * m + 1 : ℕ) : ℤ) ∣ 1 - (b : ℤ) * t := by
          simpa [Nat.cast_mul, Nat.cast_one] using Int.modEq_iff_dvd.1 hst
        obtain ⟨c, hc⟩ := hzd
        refine ⟨-c - b, ?_⟩
        push_cast at hc ⊢
        rw [show (-1 : ℤ) - ((2 * (m : ℤ) + 1) * b - b * t) =
          -(1 - (b : ℤ) * t) - (2 * m + 1) * b by ring, hc]
        ring
    have h4mod : ((2 * l + 1 : ℤ) * (2 * k + 1)) ≡ 4 [ZMOD (2 * m + 1)] ∨
        ((2 * l + 1 : ℤ) * (2 * k + 1)) ≡ -4 [ZMOD (2 * m + 1)] := by
      have ha_z : (2 * (a : ℤ)) = (2 * m + 1 : ℕ) - (2 * l + 1) := by push_cast; omega
      have hb_z : (2 * (b : ℤ)) = (2 * m + 1 : ℕ) - (2 * k + 1) := by push_cast; omega
      have hid : (2 * (l : ℤ) + 1) * (2 * k + 1) - 4 * ((a : ℤ) * b) =
          (2 * m + 1 : ℕ) * ((2 * (l : ℤ) + 1) + (2 * k + 1) - (2 * m + 1 : ℕ)) := by
        nlinarith only [ha_z, hb_z]
      have hcong : ((2 * l + 1 : ℤ) * (2 * k + 1)) ≡ 4 * ((a : ℤ) * b) [ZMOD (2 * m + 1)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-((2 * (l : ℤ) + 1) + (2 * k + 1) - (2 * m + 1 : ℕ)), ?_⟩
        push_cast at hid ⊢
        linarith only [hid]
      rcases hmod_pm with h1 | h1
      · left; exact hcong.trans (by simpa using h1.mul_left 4)
      · right; exact hcong.trans (by simpa using h1.mul_left 4)
    have hpz : (2 * m + 1 - 4 : ℤ) ≤ (2 * l + 1) * (2 * k + 1) := by
      have hp17z : (17 : ℤ) ≤ 2 * m + 1 := by exact_mod_cast hp17
      rcases h4mod with hpos | hneg
      · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.1 hpos.symm
        have hpos_val : (0 : ℤ) < (2 * l + 1) * (2 * k + 1) := by positivity
        have hq0 : 0 ≤ q := by nlinarith only [hq, hpos_val, hp17z]
        rcases eq_or_lt_of_le hq0 with rfl | hq1
        · have heq4 : (2 * l + 1) * (2 * k + 1) = 4 := by exact_mod_cast (by omega :
            (2 * (l : ℤ) + 1) * (2 * k + 1) = 4)
          have hmod2 : ((2 * l + 1) * (2 * k + 1)) % 2 = 1 := by simp [Nat.mul_mod]
          rw [heq4] at hmod2
          omega
        · nlinarith only [hq, hq1, hp17z]
      · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.1 hneg.symm
        have hpos_val : (0 : ℤ) < (2 * l + 1) * (2 * k + 1) + 4 := by positivity
        have hq1 : 1 ≤ q := by nlinarith only [hq, hpos_val, hp17z]
        nlinarith only [hq, hq1]
    omega
  have hut_le_us : utParam (2 * m + 1) t ≤ usParam (2 * m + 1) t := by
    rw [hus_eq]; change a ≤ b; omega
  obtain ⟨q, r, hNq, hqr, hp2q, hq_prime, hr_prime, hq_mod, hrt_mod⟩ :=
    exists_primes_satisfying_hyp6 hp_odd (by omega) htp ht_cop (max N (2 * m + 1))
  obtain ⟨_, hdiam⟩ := height_and_diameter_of_primes hp_prime hp_odd ht2 htp hp2q hqr
    hq_prime hr_prime hq_mod hrt_mod
  rw [ite_eq_right (not_lt.2 hut_le_us), hus_eq] at hdiam
  exact ⟨q, r, lt_of_le_of_lt (le_max_left N (2 * m + 1)) hNq, hqr, hq_prime, hr_prime, by omega⟩

/-- **Corollary 7** (`main.tex:279-281`, `312-323`): for any odd prime $p$, $D(pqr) = 2$ and
$D(pqr) = 2h$ ($3 \le h < \sqrt{p}$), as well as $D(pqr) = p$ and $D(pqr) = p - 2k$
($1 \le k < \sqrt{p}/2 - 1$), are soluble in arbitrarily large primes $q < r$. -/
theorem corollary7 {p : ℕ} (hp_prime : p.Prime) (hp_odd : 2 < p) :
    (∀ N : ℕ, ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧ cyclotomicDiameter (p * q * r) = 2) ∧
    (∀ h : ℕ, 3 ≤ h → (h : ℝ) < Real.sqrt p →
      ∀ N : ℕ, ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧
        cyclotomicDiameter (p * q * r) = 2 * h) ∧
    (∀ N : ℕ, ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧ cyclotomicDiameter (p * q * r) = p) ∧
    (∀ k : ℕ, 1 ≤ k → (k : ℝ) < Real.sqrt p / 2 - 1 →
      ∀ N : ℕ, ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧
        cyclotomicDiameter (p * q * r) = p - 2 * k) :=
  ⟨example2_a hp_prime hp_odd,
   fun _ hh3 hh_sqrt N ↦ corollary7_even hp_prime hp_odd hh3 hh_sqrt N,
   example2_b hp_prime hp_odd,
   fun _ hk1 hk_sqrt N ↦ corollary7_odd hp_prime hp_odd hk1 hk_sqrt N⟩

/-- **Corollary 8** (`main.tex:284-286`, `324-332`): for every odd integer $d \ge 3$, there
exists a prime $p$ (and arbitrarily large primes $q < r$) such that $D(pqr) = d$. -/
theorem corollary8 {d : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ ∀ N : ℕ,
      ∃ q r : ℕ, N < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧ cyclotomicDiameter (p * q * r) = d := by
  by_cases hd9 : d < 9
  · have hd_prime : d.Prime := by
      rcases hd_odd with ⟨m, rfl⟩
      have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl <;> decide
    exact ⟨d, hd_prime, by omega, fun N ↦ example2_b hd_prime (by omega) N⟩
  · obtain ⟨m, rfl⟩ := hd_odd
    have hm4 : 4 ≤ m := by omega
    obtain ⟨a, ha_mem, p, hp_prime, hp_gt, hdvd⟩ := laishramShorey_exists_witness hm4
    rw [Finset.mem_Icc] at ha_mem
    have hp_odd : 2 < p := by omega
    have ha2 : 2 ≤ a := by
      by_contra ha1
      have ha_eq : a = 1 := by omega
      rw [ha_eq, one_mul] at hdvd
      have hle := Nat.le_of_dvd (by positivity) hdvd
      omega
    let t : ℕ := p - a
    have ht2 : 2 ≤ t := by omega
    have htp : t ≤ p - 1 := by omega
    have ht_cop : t.Coprime p :=
      (hp_prime.coprime_iff_not_dvd.2 fun hd ↦
        by have := Nat.le_of_dvd (by omega) hd; omega).symm
    have hs_eq : sParam p t = m := by
      have hmod : (m : ℤ) * t ≡ 1 [ZMOD p] := by
        have hpa : (m : ℤ) * ((p : ℤ) - a) = (m : ℤ) * p + 1 - (1 + (a : ℤ) * m) := by ring
        have hp_dvd : (p : ℤ) ∣ (1 + (a : ℤ) * m) := by exact_mod_cast hdvd
        rw [Nat.cast_sub (by omega)]
        rw [hpa]
        refine Int.modEq_iff_dvd.2 ?_
        obtain ⟨k, hk⟩ := hp_dvd
        refine ⟨k - m, ?_⟩
        rw [show (1 : ℤ) - ((m : ℤ) * p + 1 - (1 + (a : ℤ) * m)) =
          (1 + (a : ℤ) * m) - p * m by ring, hk]
        ring
      exact (sParam_unique hp_odd ht_cop (by omega) (by omega) (Int.natCast_modEq_iff.1 hmod)).symm
    have hus_eq : usParam p t = m := by
      rw [usParam_def, hs_eq]; exact min_eq_left (by omega)
    have hut_le_us : utParam p t ≤ usParam p t := by
      rw [utParam_def, hus_eq]; omega
    refine ⟨p, hp_prime, hp_odd, fun N ↦ ?_⟩
    obtain ⟨q, r, hNq, hqr, hp2q, hq_prime, hr_prime, hq_mod, hrt_mod⟩ :=
      exists_primes_satisfying_hyp6 hp_odd (by omega) htp ht_cop (max N p)
    obtain ⟨_, hdiam⟩ := height_and_diameter_of_primes hp_prime hp_odd ht2 htp hp2q hqr
      hq_prime hr_prime hq_mod hrt_mod
    rw [ite_eq_right (not_lt.2 hut_le_us), hus_eq] at hdiam
    exact ⟨q, r, lt_of_le_of_lt (le_max_left N p) hNq, hqr, hq_prime, hr_prime, by omega⟩

end Example2AndCorollaries6To8

end Papers.arxiv_2602_07727
