module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago, "Optimal Lower Bounds for
   Symmetric Modular Circuits", arXiv:2604.04760, https://arxiv.org/abs/2604.04760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04760.Defs

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Binomial Coefficient Periodicity Modulo `m` and Aperiodicity of `AND_n`

Formalizes Section 2.3 (`thm:binomialPeriod`, `lem:ANDnotPeriodic`), Section 3
(`claim:periodOfBinomialCoefficient`), and Section 4 (`lem:nestedBlockPeriodNotAnd`) of
`arXiv:2604.04760`, including a complete unconditional proof of Laugier–Saikia Theorem 2.3
under standard Lean axioms.

## Main results

- `choose_add_periodBound_modEq`: `Nat.choose (n + periodBound m x) x ≡ Nat.choose n x [MOD m]`.
- `binomialPeriod_minimal` (`thm:binomialPeriod`): for `m ≥ 1` and `x ≥ 1`, `periodBound m x`
  is the exact minimal positive period of `n ↦ Nat.choose n x % m`.
- `periodBound_le_mul_pow`: for `s ≥ 1`, `periodBound m s ≤ m * s ^ m.primeFactors.card`.
- `andFun_not_periodic` (`lem:ANDnotPeriodic`): `AND_n` has no period `1 ≤ ℓ ≤ n`.
- `nestedBlockPeriod_not_andFun` (`lem:nestedBlockPeriodNotAnd`): no `B`-periodic function with
  period `1 ≤ ℓ ≤ |B|` equals `AND_n`.
- `choose_prod_period` (`claim:periodOfBinomialCoefficient`): periodicity of
  `w ↦ C(w, k₁) * C(N - w, k₀) * λ mod m` with period `periodBound m s`.
-/

public section

namespace Papers.arxiv_2604_04760

/-! ### Basic properties of `periodBound` -/

theorem periodBound_pos {m : ℕ} (hm : 0 < m) (s : ℕ) : 0 < periodBound m s := by
  rw [periodBound_eq_mul_prod]
  apply Nat.mul_pos hm
  apply Nat.pos_of_ne_zero
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem periodBound_dvd_of_le {m s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    periodBound m s₁ ∣ periodBound m s₂ := by
  rw [periodBound_eq_mul_prod, periodBound_eq_mul_prod]
  apply mul_dvd_mul_left
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  exact pow_dvd_pow p (Nat.log_mono_right hs)

theorem periodBound_le_mul_pow {m s : ℕ} (hs : 1 ≤ s) :
    periodBound m s ≤ m * s ^ m.primeFactors.card := by
  rw [periodBound_eq_mul_prod]
  apply Nat.mul_le_mul_left
  calc ∏ p ∈ m.primeFactors, p ^ Nat.log p s
      ≤ ∏ _p ∈ m.primeFactors, s :=
        Finset.prod_le_prod (fun p _ ↦ Nat.pow_log_le_self p (by omega))
    _ = s ^ m.primeFactors.card := by simp

/-! ### Prime-power periodicity and minimality (`thm:binomialPeriod`) -/

private theorem prime_pow_dvd_choose_of_fact_le {p e a j : ℕ} (hp : p.Prime)
    (hj0 : 1 ≤ j) (hfact : j.factorization p + e ≤ a) :
    p ^ e ∣ Nat.choose (p ^ a) j := by
  have hmul : j * Nat.choose (p ^ a) j = p ^ a * Nat.choose (p ^ a - 1) (j - 1) := by
    have hpos : 0 < p ^ a := pow_pos hp.pos a
    have h1 := Nat.add_one_mul_choose_eq (p ^ a - 1) (j - 1)
    rw [Nat.sub_add_cancel hpos, Nat.sub_add_cancel hj0] at h1
    linarith
  have hjne : j ≠ 0 := by omega
  by_cases h0 : Nat.choose (p ^ a) j = 0
  · simp [h0]
  · have hne : j * Nat.choose (p ^ a) j ≠ 0 := mul_ne_zero hjne h0
    have hdvd : p ^ a ∣ j * Nat.choose (p ^ a) j := ⟨_, hmul⟩
    rw [hp.pow_dvd_iff_le_factorization hne, Nat.factorization_mul hjne h0] at hdvd
    have hce : e ≤ (Nat.choose (p ^ a) j).factorization p := by
      simp only [Finsupp.coe_add, Pi.add_apply] at hdvd
      omega
    exact (hp.pow_dvd_iff_le_factorization h0).mpr hce

private theorem prime_pow_dvd_choose_of_le {p e d j : ℕ} (hp : p.Prime)
    (hj0 : 1 ≤ j) (hjd : j < p ^ (d + 1)) :
    p ^ e ∣ Nat.choose (p ^ (e + d)) j := by
  apply prime_pow_dvd_choose_of_fact_le hp hj0
  have hpow : p ^ j.factorization p ∣ j := Nat.ordProj_dvd j p
  have hle : p ^ j.factorization p ≤ j := Nat.le_of_dvd (by omega) hpow
  have hlt : p ^ j.factorization p < p ^ (d + 1) := lt_of_le_of_lt hle hjd
  have hlt' : j.factorization p < d + 1 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  omega

/-- Prime-power periodicity of binomial coefficients:
`C(n + p^(e + log_p x), x) ≡ C(n, x) [MOD p^e]`. -/
theorem choose_add_prime_pow_modEq {p e x : ℕ} (hp : p.Prime) (n : ℕ) :
    Nat.choose (n + p ^ (e + Nat.log p x)) x ≡ Nat.choose n x [MOD p ^ e] := by
  rw [Nat.add_choose_eq, Nat.ModEq]
  have hmem : (x, 0) ∈ Finset.antidiagonal x := by simp
  rw [← Finset.add_sum_erase _ _ hmem]
  have hrest : p ^ e ∣ ∑ ij ∈ (Finset.antidiagonal x).erase (x, 0),
      Nat.choose n ij.1 * Nat.choose (p ^ (e + Nat.log p x)) ij.2 := by
    apply Finset.dvd_sum
    intro ij hij
    have hne : ij ≠ (x, 0) := (Finset.mem_erase.mp hij).1
    have hadd : ij.1 + ij.2 = x := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hij).2
    have hjpos : 1 ≤ ij.2 := by
      by_contra h0
      have hj0 : ij.2 = 0 := by omega
      have hi : ij.1 = x := by omega
      exact hne (Prod.ext hi hj0)
    have hjlt : ij.2 < p ^ (Nat.log p x + 1) :=
      lt_of_le_of_lt (by omega : ij.2 ≤ x) (Nat.lt_pow_succ_log_self hp.one_lt x)
    exact dvd_mul_of_dvd_right (prime_pow_dvd_choose_of_le hp hjpos hjlt) _
  rcases hrest with ⟨t, ht⟩
  rw [ht, Nat.add_mul_mod_self_left, Nat.choose_zero_right, mul_one]

private theorem modEq_add_mul_of_modEq_add {f : ℕ → ℕ} {d k : ℕ}
    (hf : ∀ n, f (n + d) ≡ f n [MOD k]) (t n : ℕ) :
    f (n + t * d) ≡ f n [MOD k] := by
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    have h1 : n + (t + 1) * d = (n + t * d) + d := by ring
    rw [h1]
    exact (hf (n + t * d)).trans ih

private theorem modEq_finset_prod_of_pairwise_coprime {ι : Type*}
    {s : Finset ι} {g : ι → ℕ} {a b : ℕ}
    (hcop : (s : Set ι).Pairwise (fun i j ↦ Nat.Coprime (g i) (g j)))
    (hmod : ∀ i ∈ s, a ≡ b [MOD g i]) :
    a ≡ b [MOD ∏ i ∈ s, g i] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hcop_s : (s : Set ι).Pairwise (fun x y ↦ Nat.Coprime (g x) (g y)) :=
      hcop.mono (by simp)
    have ih' := ih hcop_s (fun j hj ↦ hmod j (Finset.mem_insert_of_mem hj))
    have hgi : a ≡ b [MOD g i] := hmod i (Finset.mem_insert_self i s)
    have hcop_prod : Nat.Coprime (g i) (∏ j ∈ s, g j) := by
      apply Nat.Coprime.prod_right
      intro j hj
      exact hcop (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
        (fun h ↦ hi (h ▸ hj))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_prod).mp ⟨hgi, ih'⟩

private theorem prod_dvd_of_pairwise_coprime {ι : Type*}
    {s : Finset ι} {g : ι → ℕ} {z : ℕ}
    (hcop : (s : Set ι).Pairwise (fun i j ↦ Nat.Coprime (g i) (g j)))
    (hdvd : ∀ i ∈ s, g i ∣ z) :
    (∏ i ∈ s, g i) ∣ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hcop_s : (s : Set ι).Pairwise (fun x y ↦ Nat.Coprime (g x) (g y)) :=
      hcop.mono (by simp)
    have ih' := ih hcop_s (fun j hj ↦ hdvd j (Finset.mem_insert_of_mem hj))
    have hgi : g i ∣ z := hdvd i (Finset.mem_insert_self i s)
    have hcop_prod : Nat.Coprime (g i) (∏ j ∈ s, g j) := by
      apply Nat.Coprime.prod_right
      intro j hj
      exact hcop (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
        (fun h ↦ hi (h ▸ hj))
    exact hcop_prod.mul_dvd_of_dvd_of_dvd hgi ih'

private theorem prod_primeFactors_pow_factorization {m : ℕ} (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
  have h := Nat.prod_factorization_pow_eq_self hm
  simpa [Finsupp.prod, Nat.support_factorization] using h

/-- Periodicity of `n ↦ C(n, x) mod m` with period `periodBound m x` (forward direction of
`thm:binomialPeriod`). -/
theorem choose_add_periodBound_modEq {m x : ℕ} (hm : 0 < m) (n : ℕ) :
    Nat.choose (n + periodBound m x) x ≡ Nat.choose n x [MOD m] := by
  have hmne : m ≠ 0 := by omega
  have hprod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    prod_primeFactors_pow_factorization hmne
  have hgoal : Nat.choose (n + periodBound m x) x ≡
      Nat.choose n x [MOD ∏ p ∈ m.primeFactors, p ^ m.factorization p] := by
    apply modEq_finset_prod_of_pairwise_coprime
    · intro p hp q hq hpq
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq |>.pow _ _
    · intro p hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ^ (m.factorization p + Nat.log p x) ∣ periodBound m x := by
        rw [periodBound_eq_mul_prod, pow_add]
        exact mul_dvd_mul (Nat.ordProj_dvd m p) (Finset.dvd_prod_of_mem _ hp)
      rcases hdvd with ⟨t, ht⟩
      rw [ht, mul_comm]
      exact modEq_add_mul_of_modEq_add (f := fun k ↦ Nat.choose k x)
        (choose_add_prime_pow_modEq hprime) t n
  rwa [hprod] at hgoal

/-- Stronger multiple periodicity: `C(n + periodBound m s, x) ≡ C(n, x) [MOD m]` for all `x ≤ s`. -/
theorem choose_add_periodBound_modEq_of_le {m s x : ℕ} (hm : 0 < m) (hx : x ≤ s) (n : ℕ) :
    Nat.choose (n + periodBound m s) x ≡ Nat.choose n x [MOD m] := by
  rcases periodBound_dvd_of_le (m := m) hx with ⟨t, ht⟩
  rw [ht, mul_comm]
  exact modEq_add_mul_of_modEq_add (f := fun k ↦ Nat.choose k x)
    (choose_add_periodBound_modEq hm) t n

private theorem prime_not_dvd_choose_sub_one_pow {p a k : ℕ} (hp : p.Prime) (hk : k < p ^ a) :
    ¬ p ∣ Nat.choose (p ^ a - 1) k := by
  have hpa : p ^ a - 1 < p ^ a := Nat.sub_lt (pow_pos hp.pos a) Nat.one_pos
  have hlucas : Nat.choose (p ^ a - 1) k ≡
      ∏ i ∈ Finset.range a, Nat.choose ((p ^ a - 1) / p ^ i % p) (k / p ^ i % p) [MOD p] := by
    have : Fact p.Prime := ⟨hp⟩
    exact Choose.choose_modEq_prod_range_choose_nat hpa hk
  intro hdvd
  have h0 : Nat.choose (p ^ a - 1) k ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd
  have hprod0 : p ∣ ∏ i ∈ Finset.range a,
      Nat.choose ((p ^ a - 1) / p ^ i % p) (k / p ^ i % p) :=
    Nat.modEq_zero_iff_dvd.mp (hlucas.symm.trans h0)
  rw [hp.prime.dvd_finsetProd_iff] at hprod0
  rcases hprod0 with ⟨i, hi, hidvd⟩
  have hlt : i < a := Finset.mem_range.mp hi
  have hdigit : (p ^ a - 1) / p ^ i % p = p - 1 := by
    have hsplit : p ^ a = p ^ (a - i) * p ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
    have hpos_pi : 0 < p ^ i := pow_pos hp.pos i
    have hpos_pa : 0 < p ^ (a - i) := pow_pos hp.pos (a - i)
    have hdiv : (p ^ a - 1) / p ^ i = p ^ (a - i) - 1 := by
      apply Nat.div_eq_of_lt_le
      · rw [hsplit]
        have h1 : (p ^ (a - i) - 1) * p ^ i + p ^ i = p ^ (a - i) * p ^ i := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hpos_pa]
        omega
      · rw [hsplit, Nat.sub_add_cancel hpos_pa]
        omega
    rw [hdiv]
    have hp_dvd : p ∣ p ^ (a - i) := dvd_pow_self p (by omega)
    rcases hp_dvd with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra hq0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    have hrew : p ^ (a - i) - 1 = (q - 1) * p + (p - 1) := by
      have hp1 : 1 ≤ p := hp.one_le
      rw [hq]
      calc p * q - 1 = p * ((q - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hq_pos]
        _ = (q - 1) * p + (p - 1) := by ring_nf; omega
    rw [hrew, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.sub_lt hp.pos Nat.one_pos)]
  rw [hdigit] at hidvd
  have hle : k / p ^ i % p ≤ p - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hp.pos)
  have hfact : p ∣ (p - 1).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hle
    have h2 : p ∣ Nat.choose (p - 1) (k / p ^ i % p) * (k / p ^ i % p).factorial *
        (p - 1 - k / p ^ i % p).factorial :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hidvd _) _
    rwa [h1] at h2
  have hnot : ¬ p ∣ (p - 1).factorial := by
    rw [Nat.Prime.dvd_factorial hp]
    have hppos : 0 < p := hp.pos
    omega
  exact hnot hfact

private theorem choose_not_modEq_prime_pow_pred {p e x : ℕ} (hp : p.Prime)
    (he : 1 ≤ e) (hx : 1 ≤ x) :
    ∃ n : ℕ, ¬ (Nat.choose (n + p ^ (e + Nat.log p x - 1)) x ≡ Nat.choose n x [MOD p ^ e]) := by
  set d := Nat.log p x
  have hpd_le : p ^ d ≤ x := Nat.pow_log_le_self p (by omega)
  have hx_lt : x < p ^ (d + 1) := Nat.lt_pow_succ_log_self hp.one_lt x
  by_cases he1 : e = 1
  · subst he1
    refine ⟨x - p ^ d, ?_⟩
    have hadd : x - p ^ d + p ^ (1 + d - 1) = x := by
      have : 1 + d - 1 = d := by omega
      rw [this, Nat.sub_add_cancel hpd_le]
    rw [hadd, Nat.choose_self]
    have hlt : x - p ^ d < x := Nat.sub_lt (by omega) (pow_pos hp.pos d)
    rw [Nat.choose_eq_zero_of_lt hlt, pow_one]
    intro hmod
    have hdvd : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp hmod
    exact hp.not_dvd_one hdvd
  · have he2 : 2 ≤ e := by omega
    set a₀ := x / p ^ d
    have ha₀_pos : 1 ≤ a₀ := Nat.div_pos hpd_le (pow_pos hp.pos d)
    set L := p ^ (e + d - 1)
    set n := x - a₀ * p ^ d
    have ha₀_le : a₀ * p ^ d ≤ x := Nat.div_mul_le_self x (p ^ d)
    have ha₀_pos' : 0 < a₀ * p ^ d := Nat.mul_pos ha₀_pos (pow_pos hp.pos d)
    have hn_lt : n < x := Nat.sub_lt (by omega) ha₀_pos'
    refine ⟨n, ?_⟩
    rw [Nat.choose_eq_zero_of_lt hn_lt, Nat.modEq_zero_iff_dvd]
    rw [Nat.add_choose_eq]
    have hmem : (n, a₀ * p ^ d) ∈ Finset.antidiagonal x := by
      simp only [Finset.mem_antidiagonal]
      exact Nat.sub_add_cancel ha₀_le
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : p ^ e ∣ ∑ ij ∈ (Finset.antidiagonal x).erase (n, a₀ * p ^ d),
        Nat.choose n ij.1 * Nat.choose L ij.2 := by
      apply Finset.dvd_sum
      intro ij hij
      have hne : ij ≠ (n, a₀ * p ^ d) := (Finset.mem_erase.mp hij).1
      have hadd : ij.1 + ij.2 = x := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hij).2
      by_cases hjlt : ij.2 < a₀ * p ^ d
      · have hilt : n < ij.1 := by omega
        rw [Nat.choose_eq_zero_of_lt hilt, zero_mul]
        exact dvd_zero _
      · have hjgt : a₀ * p ^ d < ij.2 := by
          by_contra hle
          have hj_eq : ij.2 = a₀ * p ^ d := by omega
          have hi_eq : ij.1 = n := by omega
          exact hne (Prod.ext hi_eq hj_eq)
        have hnotdvd : ¬ p ^ d ∣ ij.2 := by
          intro hdv
          rcases hdv with ⟨q, hq⟩
          have hqgt : a₀ < q := by
            by_contra hqle
            have : q * p ^ d ≤ a₀ * p ^ d := Nat.mul_le_mul_right _ (by omega)
            rw [mul_comm] at hq
            omega
          have hqge : (a₀ + 1) * p ^ d ≤ ij.2 := by
            have : (a₀ + 1) * p ^ d ≤ q * p ^ d := Nat.mul_le_mul_right _ (by omega)
            rw [mul_comm] at hq
            omega
          have hrem : x < (a₀ + 1) * p ^ d := by
            have hlt_div := Nat.lt_div_mul_add (a := x) (b := p ^ d) (pow_pos hp.pos d)
            have hadd_mul : (a₀ + 1) * p ^ d = x / p ^ d * p ^ d + p ^ d := by
              dsimp only [a₀]; ring
            omega
          omega
        have hfact_lt : ij.2.factorization p < d := by
          by_contra hge
          have hdvd_d : p ^ d ∣ ij.2 := by
            rw [hp.pow_dvd_iff_le_factorization (by omega)]
            omega
          exact hnotdvd hdvd_d
        apply dvd_mul_of_dvd_right
        apply prime_pow_dvd_choose_of_fact_le hp (by omega)
        omega
    rw [Nat.choose_self, one_mul]
    intro hdvd_sum
    have hdvd_main : p ^ e ∣ Nat.choose L (a₀ * p ^ d) :=
      (Nat.dvd_add_left hrest).mp hdvd_sum
    have hmul : (a₀ * p ^ d) * Nat.choose L (a₀ * p ^ d) =
        L * Nat.choose (L - 1) (a₀ * p ^ d - 1) := by
      have hposL : 0 < L := pow_pos hp.pos _
      have h1 := Nat.add_one_mul_choose_eq (L - 1) (a₀ * p ^ d - 1)
      rw [Nat.sub_add_cancel hposL, Nat.sub_add_cancel ha₀_pos'] at h1
      linarith
    have hlt_L : a₀ * p ^ d < L := by
      calc a₀ * p ^ d ≤ x := ha₀_le
        _ < p ^ (d + 1) := hx_lt
        _ ≤ L := Nat.pow_le_pow_right hp.pos (by omega)
    have hlt_L' : a₀ * p ^ d - 1 < L := lt_of_le_of_lt (Nat.sub_le _ _) hlt_L
    have hnot_p : ¬ p ∣ Nat.choose (L - 1) (a₀ * p ^ d - 1) :=
      prime_not_dvd_choose_sub_one_pow hp hlt_L'
    have hdvd_lhs : p ^ (e + d) ∣ (a₀ * p ^ d) * Nat.choose L (a₀ * p ^ d) := by
      rw [pow_add, mul_comm (p ^ e)]
      exact mul_dvd_mul (dvd_mul_left _ _) hdvd_main
    rw [hmul] at hdvd_lhs
    have hsplit : p ^ (e + d) = L * p := by
      change p ^ (e + d) = p ^ (e + d - 1) * p
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hsplit] at hdvd_lhs
    have hp_dvd : p ∣ Nat.choose (L - 1) (a₀ * p ^ d - 1) :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hdvd_lhs
    exact hnot_p hp_dvd

private theorem gcd_is_period_of_periods {f : ℕ → ℕ} {a b m : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hfa : ∀ n, f (n + a) ≡ f n [MOD m])
    (hfb : ∀ n, f (n + b) ≡ f n [MOD m]) :
    ∀ n, f (n + Nat.gcd a b) ≡ f n [MOD m] := by
  intro n
  set g := Nat.gcd a b
  have hbez : (g : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b :=
    Nat.gcd_eq_gcd_ab a b
  set k : ℕ := (Nat.gcdA a b).natAbs + (Nat.gcdB a b).natAbs + 1
  set u : ℕ := (Nat.gcdA a b + (k : ℤ) * (b : ℤ)).toNat
  set v : ℕ := ((k : ℤ) * (a : ℤ) - Nat.gcdB a b).toNat
  have hu_pos : 0 ≤ Nat.gcdA a b + (k : ℤ) * (b : ℤ) := by
    have h1 : -((Nat.gcdA a b).natAbs : ℤ) ≤ Nat.gcdA a b := by omega
    have h2 : ((Nat.gcdA a b).natAbs : ℤ) ≤ (k : ℤ) * (b : ℤ) := by
      have hk1 : (Nat.gcdA a b).natAbs ≤ k := by omega
      exact_mod_cast le_trans hk1 (Nat.le_mul_of_pos_right k hb)
    linarith
  have hv_pos : 0 ≤ (k : ℤ) * (a : ℤ) - Nat.gcdB a b := by
    have h1 : Nat.gcdB a b ≤ ((Nat.gcdB a b).natAbs : ℤ) := Int.le_natAbs
    have h2 : ((Nat.gcdB a b).natAbs : ℤ) ≤ (k : ℤ) * (a : ℤ) := by
      have hk1 : (Nat.gcdB a b).natAbs ≤ k := by omega
      exact_mod_cast le_trans hk1 (Nat.le_mul_of_pos_right k ha)
    linarith
  have heq_int : (g : ℤ) + (v : ℤ) * (b : ℤ) = (u : ℤ) * (a : ℤ) := by
    have hu : (u : ℤ) = Nat.gcdA a b + (k : ℤ) * (b : ℤ) := Int.toNat_of_nonneg hu_pos
    have hv : (v : ℤ) = (k : ℤ) * (a : ℤ) - Nat.gcdB a b := Int.toNat_of_nonneg hv_pos
    rw [hu, hv, hbez]
    ring
  have heq : g + v * b = u * a := by exact_mod_cast heq_int
  have h1 : f (n + g + v * b) ≡ f (n + g) [MOD m] :=
    modEq_add_mul_of_modEq_add hfb v (n + g)
  have h2 : f (n + u * a) ≡ f n [MOD m] :=
    modEq_add_mul_of_modEq_add hfa u n
  rw [add_assoc, heq] at h1
  exact h1.symm.trans h2

/-- Theorem `thm:binomialPeriod` (Laugier–Saikia Theorem 2.3): for `m ≥ 1` and `x ≥ 1`,
`periodBound m x` is the exact minimal positive period of `n ↦ C(n, x) mod m`, in the strong
sense that `periodBound m x` is a period and divides every positive period `ℓ`. -/
theorem binomialPeriod_minimal {m x : ℕ} (hm : 0 < m) (hx : 1 ≤ x) :
    (∀ n, Nat.choose (n + periodBound m x) x ≡ Nat.choose n x [MOD m]) ∧
    (∀ ℓ : ℕ, 0 < ℓ → (∀ n, Nat.choose (n + ℓ) x ≡ Nat.choose n x [MOD m]) →
      periodBound m x ∣ ℓ) := by
  refine ⟨choose_add_periodBound_modEq hm, ?_⟩
  intro ℓ hℓ hper
  have hmne : m ≠ 0 := by omega
  have hpb_eq : periodBound m x =
      ∏ p ∈ m.primeFactors, p ^ (m.factorization p + Nat.log p x) := by
    calc periodBound m x = m * ∏ p ∈ m.primeFactors, p ^ Nat.log p x := rfl
      _ = (∏ p ∈ m.primeFactors, p ^ m.factorization p) *
            ∏ p ∈ m.primeFactors, p ^ Nat.log p x := by
          rw [prod_primeFactors_pow_factorization hmne]
      _ = ∏ p ∈ m.primeFactors, (p ^ m.factorization p * p ^ Nat.log p x) := by
          rw [Finset.prod_mul_distrib]
      _ = ∏ p ∈ m.primeFactors, p ^ (m.factorization p + Nat.log p x) := by
          apply Finset.prod_congr rfl
          intro p _
          rw [pow_add]
  rw [hpb_eq]
  apply prod_dvd_of_pairwise_coprime
  · intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq |>.pow _ _
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have he_pos : 1 ≤ m.factorization p := by
      have := Nat.Prime.dvd_iff_one_le_factorization hprime hmne
      exact this.mp (Nat.dvd_of_mem_primeFactors hp)
    have hper_p : ∀ n, Nat.choose (n + ℓ) x ≡ Nat.choose n x [MOD p ^ m.factorization p] := by
      intro n
      exact (hper n).of_dvd (Nat.ordProj_dvd m p)
    have hper_pp : ∀ n, Nat.choose (n + p ^ (m.factorization p + Nat.log p x)) x ≡
        Nat.choose n x [MOD p ^ m.factorization p] :=
      choose_add_prime_pow_modEq hprime
    have hgcd_per := gcd_is_period_of_periods (f := fun r ↦ Nat.choose r x)
      hℓ (pow_pos hprime.pos _) hper_p hper_pp
    have hgcd_dvd : Nat.gcd ℓ (p ^ (m.factorization p + Nat.log p x)) ∣
        p ^ (m.factorization p + Nat.log p x) := Nat.gcd_dvd_right _ _
    rw [Nat.dvd_prime_pow hprime] at hgcd_dvd
    rcases hgcd_dvd with ⟨k, hkle, hkeq⟩
    by_contra hnot
    have hklt : k < m.factorization p + Nat.log p x := by
      by_contra hge
      have hke : k = m.factorization p + Nat.log p x := by omega
      rw [hke] at hkeq
      exact hnot (hkeq ▸ Nat.gcd_dvd_left _ _)
    have hdvd_pred : p ^ k ∣ p ^ (m.factorization p + Nat.log p x - 1) :=
      pow_dvd_pow p (by omega)
    rcases hdvd_pred with ⟨t, ht⟩
    have hpred_per : ∀ n, Nat.choose (n + p ^ (m.factorization p + Nat.log p x - 1)) x ≡
        Nat.choose n x [MOD p ^ m.factorization p] := by
      intro n
      rw [ht, mul_comm]
      exact modEq_add_mul_of_modEq_add (f := fun r ↦ Nat.choose r x)
        (fun r ↦ hkeq ▸ hgcd_per r) t n
    rcases choose_not_modEq_prime_pow_pred hprime he_pos hx with ⟨n₀, hn₀⟩
    exact hn₀ (hpred_per n₀)

/-! ### Periodicity of forward–backward binomial products (`claim:periodOfBinomialCoefficient`) -/

/-- Claim `claim:periodOfBinomialCoefficient`: for `k₁, k₀ ≤ s` and any `N, λ, m` (`m > 0`),
the product `w ↦ C(w, k₁) * C(N - w, k₀) * λ mod m` is periodic with period `periodBound m s`
on `{0, ..., N}`. -/
theorem choose_prod_period {m s k₁ k₀ N c w : ℕ} (hm : 0 < m)
    (hk₁ : k₁ ≤ s) (hk₀ : k₀ ≤ s) (hw : w + periodBound m s ≤ N) :
    Nat.choose (w + periodBound m s) k₁ * Nat.choose (N - (w + periodBound m s)) k₀ * c ≡
      Nat.choose w k₁ * Nat.choose (N - w) k₀ * c [MOD m] := by
  have h1 : Nat.choose (w + periodBound m s) k₁ ≡ Nat.choose w k₁ [MOD m] :=
    choose_add_periodBound_modEq_of_le hm hk₁ w
  have h2 : Nat.choose (N - w) k₀ ≡ Nat.choose (N - (w + periodBound m s)) k₀ [MOD m] := by
    have hsub : N - w = (N - (w + periodBound m s)) + periodBound m s := by omega
    rw [hsub]
    exact choose_add_periodBound_modEq_of_le hm hk₀ (N - (w + periodBound m s))
  exact (h1.mul h2.symm).mul_right c

/-! ### Aperiodicity of `AND_n` (`lem:ANDnotPeriodic` and `lem:nestedBlockPeriodNotAnd`) -/

/-- Lemma `lem:ANDnotPeriodic`: the `Sym_n`-symmetric Boolean function `AND_n` does not have a
period of any length `1 ≤ ℓ ≤ n`. -/
theorem andFun_not_periodic {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    ¬ IsSymPeriodic (andFun n) ℓ := by
  rw [isSymPeriodic_iff]
  rintro ⟨hℓ_pos, hper⟩
  let x : Fin n → Bool := fun i ↦ decide (ℓ ≤ i.val)
  let y : Fin n → Bool := fun _ ↦ true
  have hwy : hammingWeight y = n := by
    rw [hammingWeight_eq_card_filter]
    simp [y]
  have hwx : hammingWeight x = n - ℓ := by
    rw [hammingWeight_eq_card_filter]
    dsimp only [x]
    have hcard : (Finset.univ.filter (fun i : Fin n ↦ decide (ℓ ≤ i.val) = true)).card =
        (Finset.Ico ℓ n).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
        exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
      · intro i _ j _ hij
        exact Fin.ext hij
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
        refine ⟨⟨k, hk2⟩, ?_, rfl⟩
        simp [hk1]
    rw [hcard, Nat.card_Ico]
  have hshift : hammingWeight y = hammingWeight x + ℓ := by
    rw [hwy, hwx]
    omega
  have heq := hper x y hshift
  have hy_val : andFun n y = true := (andFun_eq_true_iff y).mpr (fun _ ↦ rfl)
  have hx_val : andFun n x = false := by
    rw [Bool.eq_false_iff]
    intro ht
    rw [andFun_eq_true_iff] at ht
    have h0 := ht ⟨0, by omega⟩
    simp [x] at h0
    omega
  rw [hy_val, hx_val] at heq
  cases heq

/-- Every node in `T_n^k` has at least one descendant leaf when all branching factors are
positive. -/
theorem subtreeLeaves_nonempty {h : ℕ} {k : Fin h → ℕ} (hk : ∀ j : Fin h, 0 < k j)
    (v : TreeNode k) : (subtreeLeaves v).Nonempty := by
  let w : TreeLeaf k := fun j ↦
    if hle : v.1.val ≤ j.val then v.2 ⟨j, hle⟩ else ⟨0, hk j⟩
  refine ⟨treeLeafEquiv k w, ?_⟩
  rw [mem_subtreeLeaves_iff, Equiv.symm_apply_apply, leafInSubtree_iff]
  intro j
  simp [w, j.2]

/-- Two distinct nodes in the same block `B` have disjoint descendant leaf sets. -/
theorem subtreeLeaves_disjoint {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    {c₁ c₂ : Fin (k B.level)} (hne : c₁ ≠ c₂) :
    Disjoint (subtreeLeaves (B.node c₁)) (subtreeLeaves (B.node c₂)) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_subtreeLeaves_iff, leafInSubtree_iff] at hi₁ hi₂
  have h1 := hi₁ ⟨B.level, (treeBlock_node_fst B c₁).le⟩
  have h2 := hi₂ ⟨B.level, (treeBlock_node_fst B c₂).le⟩
  have heq : (B.node c₁).2 ⟨B.level, (treeBlock_node_fst B c₁).le⟩ =
      (B.node c₂).2 ⟨B.level, (treeBlock_node_fst B c₂).le⟩ :=
    h1.symm.trans h2
  rw [treeBlock_node_snd_self B c₁ (treeBlock_node_fst B c₁).le,
    treeBlock_node_snd_self B c₂ (treeBlock_node_fst B c₂).le] at heq
  exact hne heq

/-- Lemma `lem:nestedBlockPeriodNotAnd`: if all branching factors are positive and `f` has a
`B`-period of length `1 ≤ ℓ ≤ |B|`, then `f ≠ AND_n`. -/
theorem nestedBlockPeriod_not_andFun {h : ℕ} {k : Fin h → ℕ} (hk : ∀ j : Fin h, 0 < k j)
    (B : TreeBlock k) {f : (Fin (treeLeafCount k) → Bool) → Bool} {ℓ : ℕ}
    (hℓ : ℓ ≤ k B.level) (hper : IsBlockPeriodic B f ℓ) :
    f ≠ andFun (treeLeafCount k) := by
  intro hf
  subst hf
  rw [isBlockPeriodic_iff] at hper
  rcases hper with ⟨hℓ_pos, hper⟩
  let w₀ : Fin (k B.level) → Bool := fun c ↦ decide (ℓ ≤ c.val)
  let β : Fin (treeLeafCount k) → Bool := liftBlockAssign B true w₀
  let β' : Fin (treeLeafCount k) → Bool := fun _ ↦ true
  have hβ_on : ∀ (c : Fin (k B.level)) (i : Fin (treeLeafCount k)),
      i ∈ subtreeLeaves (B.node c) → β i = w₀ c := fun c i hi ↦
    liftBlockAssign_eq_of_mem B true w₀ hi (fun _ _ hne ↦ subtreeLeaves_disjoint B hne)
  have hβ_out : ∀ i, i ∉ blockLeaves B → β i = true := fun i hi ↦
    liftBlockAssign_eq_of_not_mem B true w₀ hi
  have hconst_β : IsBlockConstant B β := by
    rw [isBlockConstant_iff]
    refine ⟨?_, ?_⟩
    · intro c i j hi hj
      rw [hβ_on c i hi, hβ_on c j hj]
    · intro i j hi hj
      rw [hβ_out i hi, hβ_out j hj]
  have hconst_β' : IsBlockConstant B β' := by
    rw [isBlockConstant_iff]
    exact ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  have hagree : ∀ i, i ∉ blockLeaves B → β i = β' i := fun i hi ↦ hβ_out i hi
  have hwβ' : blockWeight B β' = k B.level := by
    rw [blockWeight_eq_card]
    simp [β']
  have hwβ : blockWeight B β = k B.level - ℓ := by
    rw [blockWeight_eq_card]
    have hfilt : (Finset.univ.filter fun c : Fin (k B.level) ↦
        ∀ i ∈ subtreeLeaves (B.node c), β i = true) =
        Finset.univ.filter (fun c : Fin (k B.level) ↦ ℓ ≤ c.val) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hall
        rcases subtreeLeaves_nonempty hk (B.node c) with ⟨i, hi⟩
        have h1 := hall i hi
        rw [hβ_on c i hi] at h1
        simpa [w₀] using h1
      · intro hle i hi
        rw [hβ_on c i hi]
        simp [w₀, hle]
    rw [hfilt]
    have hcard : (Finset.univ.filter (fun c : Fin (k B.level) ↦ ℓ ≤ c.val)).card =
        (Finset.Ico ℓ (k B.level)).card := by
      refine Finset.card_bij (fun c _ ↦ c.val) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact Finset.mem_Ico.mpr ⟨hc, c.isLt⟩
      · intro a _ b _ hab
        exact Fin.ext hab
      · intro m hm
        rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩
        refine ⟨⟨m, h2⟩, ?_, rfl⟩
        simp [h1]
    rw [hcard, Nat.card_Ico]
  have hshift : blockWeight B β' = blockWeight B β + ℓ := by
    rw [hwβ', hwβ]
    omega
  have heq := hper β β' hconst_β hconst_β' hagree hshift
  have hβ'_val : andFun (treeLeafCount k) β' = true := (andFun_eq_true_iff β').mpr (fun _ ↦ rfl)
  have hβ_val : andFun (treeLeafCount k) β = false := by
    rw [Bool.eq_false_iff]
    intro ht
    rw [andFun_eq_true_iff] at ht
    let c0 : Fin (k B.level) := ⟨0, by omega⟩
    rcases subtreeLeaves_nonempty hk (B.node c0) with ⟨i0, hi0⟩
    have h1 := ht i0
    rw [hβ_on c0 i0 hi0] at h1
    simp [w₀, c0] at h1
    omega
  rw [hβ'_val, hβ_val] at heq
  cases heq

end Papers.arxiv_2604_04760

end
