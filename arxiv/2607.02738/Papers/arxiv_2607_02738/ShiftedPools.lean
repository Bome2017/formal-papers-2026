module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wright, "$(a,a)$-Carmichael numbers
   and greatest common divisors of $p-a$", arXiv:2607.02738 (v2),
   https://arxiv.org/abs/2607.02738. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2607_02738.Defs
public import Papers.arxiv_2607_02738.SmoothModuli

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted-Prime Pools $\mathcal{P}_k(L, z)$ and Unified Pigeonhole Lower Bounds

This module defines the fixed-omega divisor set `fixedOmegaDivisors` and the shifted-prime pool
`shiftedPrimePool`, and proves the reusable CRT-assisted pigeonhole lower bound and asymptotic
element size bounds under `HeathBrownWeakBoundAt` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_02738.fixedOmegaDivisors`,
  `Papers.arxiv_2607_02738.shiftedPrimePool`: $\{d \mid L : \omega(d) = z\}$ and
  $\{p \text{ prime} : p = d k \nu + a,\, d \mid L,\, \omega(d) = z\}$, with `_def` and
  `@[simp, grind =]` membership characterizations.
- `Papers.arxiv_2607_02738.shiftedPrimePool_zero_eq_empty`: counterexample showing that
  `shiftedPrimePool L z k ν 0 = ∅` whenever `2 ≤ z`.
- `Papers.arxiv_2607_02738.not_isCoprime_shifted_modulus_witness`: counterexample witnessing the
  non-coprime residue `a + d₂ * ν (mod d₂ * ν^2 * k₁)` in Section 6 Lemma 5.
- `Papers.arxiv_2607_02738.shiftedPrimePool_element_bounds`: two-sided asymptotic size bounds
  for primes `p ∈ shiftedPrimePool (L z) z (Ksel z) ν a`.
- `Papers.arxiv_2607_02738.eventually_exists_k_card_shiftedPrimePool_ge`: unified conditional
  pigeonhole lower bound producing `k` coprime to
  `m₀ * Kprev z * (ν * modulusL₁ A z * modulusL₂ A z)` with
  `|(shiftedPrimePool (L z) z k ν a)| ≥ z ^ (z * log z - (2 + ε) * z * log (log z))`.

## Source correspondence

`aa_carm_with_fixed_GCD_7_final_copy.tex` (`arXiv:2607.02738v2`):
- Section 5 (*"The Set $\mathcal{P}_{k_1}$"*, lines 337--395) and Section 6 (*"The Set
  $\mathcal{P}_{k_2}$"*, lines 398--443): unified pigeonhole and size estimates for shifted-prime
  pools $\mathcal{P}_k^i$.

## Formalization notes

- Section 5 Lemma 4 (`\label{P1bound}`, lines 366--369) and Section 6 Lemma 5 (`\label{P2bound}`,
  lines 405--409) require `a ≠ 0` (`shiftedPrimePool_zero_eq_empty`).
- Section 6 Lemma 5 (`\label{P2bound}`, lines 414--420) assumes `p ≡ a + d₂ * ν (mod d₂ * ν² * k₁)`
  produces coprime moduli, which fails when an odd prime divisor `r ∣ k₁` divides `a + d₂ * ν`
  (`not_isCoprime_shifted_modulus_witness`); the formalization selects `c` via CRT avoiding
  `r ∣ a + d₂ * ν * c`.
-/

public section

namespace Papers.arxiv_2607_02738

/-! ### 1. Fixed-Omega Divisors and Shifted-Prime Pools -/

/-- The finite set $\{d \mid L : \omega(d) = z\}$ of divisors of `L` with exactly `z` distinct
prime factors (empty when `L = 0`). -/
def fixedOmegaDivisors (L z : ℕ) : Finset ℕ :=
  L.divisors.filter fun d ↦ d.primeFactors.card = z

/-- Definitional equality for `fixedOmegaDivisors`. -/
theorem fixedOmegaDivisors_def (L z : ℕ) :
    fixedOmegaDivisors L z = L.divisors.filter (fun d ↦ d.primeFactors.card = z) := by rfl

/-- Membership characterization for `fixedOmegaDivisors`. -/
@[simp, grind =]
theorem mem_fixedOmegaDivisors_iff {L z d : ℕ} :
    d ∈ fixedOmegaDivisors L z ↔ d ∣ L ∧ L ≠ 0 ∧ d.primeFactors.card = z := by
  simp only [fixedOmegaDivisors, Finset.mem_filter, Nat.mem_divisors]; tauto

/-- Every divisor in `fixedOmegaDivisors L z` is strictly positive. -/
theorem pos_of_mem_fixedOmegaDivisors {L z d : ℕ} (hd : d ∈ fixedOmegaDivisors L z) : 0 < d :=
  Nat.pos_of_dvd_of_pos (mem_fixedOmegaDivisors_iff.mp hd).1
    (Nat.pos_of_ne_zero (mem_fixedOmegaDivisors_iff.mp hd).2.1)

/-- When `L` is squarefree, every `d ∈ fixedOmegaDivisors L z` is squarefree. -/
theorem squarefree_of_mem_fixedOmegaDivisors {L z d : ℕ} (hL : Squarefree L)
    (hd : d ∈ fixedOmegaDivisors L z) : Squarefree d :=
  hL.squarefree_of_dvd (mem_fixedOmegaDivisors_iff.mp hd).1

/-- When `L` is squarefree, every `d ∈ fixedOmegaDivisors L z` equals the product of its prime
factors. -/
theorem prod_primeFactors_of_mem_fixedOmegaDivisors {L z d : ℕ} (hL : Squarefree L)
    (hd : d ∈ fixedOmegaDivisors L z) : ∏ q ∈ d.primeFactors, q = d :=
  Nat.prod_primeFactors_of_squarefree (squarefree_of_mem_fixedOmegaDivisors hL hd)

/-- The prime factors of any `d ∈ fixedOmegaDivisors L z` form a subset of `L.primeFactors`. -/
theorem primeFactors_subset_of_mem_fixedOmegaDivisors {L z d : ℕ}
    (hd : d ∈ fixedOmegaDivisors L z) : d.primeFactors ⊆ L.primeFactors :=
  Nat.primeFactors_mono (mem_fixedOmegaDivisors_iff.mp hd).1
    (mem_fixedOmegaDivisors_iff.mp hd).2.1

/-- Exact binomial cardinality formula for `fixedOmegaDivisors L z` when `L` is squarefree. -/
theorem card_fixedOmegaDivisors {L z : ℕ} (hL : Squarefree L) :
    (fixedOmegaDivisors L z).card = L.primeFactors.card.choose z := by
  have hL0 : L ≠ 0 := hL.ne_zero
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun d _ ↦ d.primeFactors)
    (fun d hd ↦ Finset.mem_powersetCard.mpr
      ⟨primeFactors_subset_of_mem_fixedOmegaDivisors hd, (mem_fixedOmegaDivisors_iff.mp hd).2.2⟩)
    (fun d₁ hd₁ d₂ hd₂ hEq ↦ by
      rw [← prod_primeFactors_of_mem_fixedOmegaDivisors hL hd₁,
        ← prod_primeFactors_of_mem_fixedOmegaDivisors hL hd₂, hEq])
    (fun T hT ↦ ?_)
  rw [Finset.mem_powersetCard] at hT
  have hTp : ∀ q ∈ T, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors (hT.1 hq)
  refine ⟨∏ q ∈ T, q, ?_, Nat.primeFactors_prod hTp⟩
  rw [mem_fixedOmegaDivisors_iff, Nat.primeFactors_prod hTp, hT.2]
  exact ⟨by rw [← Nat.prod_primeFactors_of_squarefree hL]
            exact Finset.prod_dvd_prod_of_subset _ _ _ hT.1, hL0, rfl⟩

/-- The shifted-prime pool $\{p \text{ prime} : p = d k \nu + a,\, d \mid L,\, \omega(d) = z\}$. -/
def shiftedPrimePool (L z k ν : ℕ) (a : ℤ) : Finset ℕ :=
  (fixedOmegaDivisors L z).biUnion fun d ↦
    let m : ℤ := (d : ℤ) * (k : ℤ) * (ν : ℤ) + a
    if 0 ≤ m ∧ m.toNat.Prime then {m.toNat} else ∅

/-- Definitional equality for `shiftedPrimePool`. -/
theorem shiftedPrimePool_def (L z k ν : ℕ) (a : ℤ) :
    shiftedPrimePool L z k ν a =
      (fixedOmegaDivisors L z).biUnion (fun d ↦
        let m : ℤ := (d : ℤ) * (k : ℤ) * (ν : ℤ) + a
        if 0 ≤ m ∧ m.toNat.Prime then {m.toNat} else ∅) := by rfl

/-- Membership characterization for `shiftedPrimePool`. -/
@[simp, grind =]
theorem mem_shiftedPrimePool_iff {L z k ν : ℕ} {a : ℤ} {p : ℕ} :
    p ∈ shiftedPrimePool L z k ν a ↔
      p.Prime ∧ ∃ d ∈ fixedOmegaDivisors L z, (p : ℤ) = (d : ℤ) * (k : ℤ) * (ν : ℤ) + a := by
  simp only [shiftedPrimePool, Finset.mem_biUnion]
  constructor
  · rintro ⟨d, hd, hp⟩; split_ifs at hp with h
    · rw [Finset.mem_singleton] at hp; subst hp; exact ⟨h.2, d, hd, Int.toNat_of_nonneg h.1⟩
    · exact absurd hp (Finset.notMem_empty _)
  · rintro ⟨hp, d, hd, hpeq⟩; refine ⟨d, hd, ?_⟩
    have hm_nn : 0 ≤ (d : ℤ) * (k : ℤ) * (ν : ℤ) + a := by rw [← hpeq]; exact Int.natCast_nonneg p
    have hm_nat : ((d : ℤ) * (k : ℤ) * (ν : ℤ) + a).toNat = p := by
      rw [← hpeq]; exact Int.toNat_natCast p
    split_ifs with h
    · exact Finset.mem_singleton.mpr hm_nat.symm
    · exact False.elim (h ⟨hm_nn, hm_nat ▸ hp⟩)

/-- Every element of `shiftedPrimePool L z k ν a` is prime. -/
theorem prime_of_mem_shiftedPrimePool {L z k ν : ℕ} {a : ℤ} {p : ℕ}
    (hp : p ∈ shiftedPrimePool L z k ν a) : p.Prime := (mem_shiftedPrimePool_iff.mp hp).1

/-- Every `p ∈ shiftedPrimePool L z k ν a` satisfies `(p : ℤ) - a = d * k * ν` for some
`d ∈ fixedOmegaDivisors L z`. -/
theorem sub_eq_of_mem_shiftedPrimePool {L z k ν : ℕ} {a : ℤ} {p : ℕ}
    (hp : p ∈ shiftedPrimePool L z k ν a) :
    ∃ d ∈ fixedOmegaDivisors L z, (p : ℤ) - a = (d : ℤ) * (k : ℤ) * (ν : ℤ) := by
  obtain ⟨_, d, hd, hpeq⟩ := mem_shiftedPrimePool_iff.mp hp; exact ⟨d, hd, by linarith⟩

/-- `(ν : ℤ)` divides `(p : ℤ) - a` for every `p ∈ shiftedPrimePool L z k ν a`. -/
theorem dvd_sub_of_mem_shiftedPrimePool {L z k ν : ℕ} {a : ℤ} {p : ℕ}
    (hp : p ∈ shiftedPrimePool L z k ν a) : (ν : ℤ) ∣ (p : ℤ) - a := by
  obtain ⟨d, _, hsub⟩ := sub_eq_of_mem_shiftedPrimePool hp
  exact ⟨(d : ℤ) * (k : ℤ), by rw [hsub]; ring⟩

/-- `(p : ℤ) - a` divides `(L : ℤ) * (k : ℤ) * (ν : ℤ)` for every
`p ∈ shiftedPrimePool L z k ν a`. -/
theorem sub_dvd_of_mem_shiftedPrimePool {L z k ν : ℕ} {a : ℤ} {p : ℕ}
    (hp : p ∈ shiftedPrimePool L z k ν a) :
    (p : ℤ) - a ∣ (L : ℤ) * (k : ℤ) * (ν : ℤ) := by
  obtain ⟨d, hd, hsub⟩ := sub_eq_of_mem_shiftedPrimePool hp
  obtain ⟨m, hm⟩ := (mem_fixedOmegaDivisors_iff.mp hd).1
  refine ⟨(m : ℤ), ?_⟩; rw [hsub, hm]; push_cast; ring

/-- Counterexample for `a = 0`: when `2 ≤ z`, `shiftedPrimePool L z k ν 0` is always empty for
every `L, k, ν`, because any divisor `d ∈ fixedOmegaDivisors L z` has at least two distinct prime
factors and therefore cannot equal `1` or a prime `p`. -/
theorem shiftedPrimePool_zero_eq_empty {L z k ν : ℕ} (hz : 2 ≤ z) :
    shiftedPrimePool L z k ν 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
  obtain ⟨hp_prime, d, hd, hpeq⟩ := mem_shiftedPrimePool_iff.mp hp
  have hcard : d.primeFactors.card = z := (mem_fixedOmegaDivisors_iff.mp hd).2.2
  have hpeqN : p = d * k * ν := by exact_mod_cast hpeq
  have hdp : d ∣ p := ⟨k * ν, by simpa [mul_assoc] using hpeqN⟩
  rcases hp_prime.eq_one_or_self_of_dvd d hdp with rfl | rfl
  · simp at hcard; omega
  · rw [hp_prime.primeFactors, Finset.card_singleton] at hcard; omega

/-- Non-coprime shifted residue witness: at `a = 1`, `ν = 2`, `k₁ = 3`, and `d₂ = 7`, all standing
and coprimality hypotheses hold (`1 ≤ ν`, `IsCoprime a (ν : ℤ)`, `OppositeParity a ν`, `Odd k₁`,
`Nat.Coprime k₁ (d₂ * ν)`), yet `a + d₂ * ν = 15` shares factor `3` with `d₂ * ν ^ 2 * k₁ = 84`. -/
theorem not_isCoprime_shifted_modulus_witness :
    let a : ℤ := 1
    let ν : ℕ := 2
    let k₁ : ℕ := 3
    let d₂ : ℕ := 7
    1 ≤ ν ∧ IsCoprime a (ν : ℤ) ∧ OppositeParity a ν ∧ Odd k₁ ∧ Nat.Coprime k₁ (d₂ * ν) ∧
      ¬ IsCoprime (a + (d₂ : ℤ) * (ν : ℤ)) ((d₂ * ν ^ 2 * k₁ : ℕ) : ℤ) := by
  refine ⟨by decide, isCoprime_one_left, oppositeParity_iff.mpr (Or.inr ⟨odd_one, even_two⟩),
    by decide, by decide, ?_⟩
  intro hcop
  have hdvd : (3 : ℤ) ∣ 1 := by
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : (3 : ℤ) ∣ (1 : ℤ) + (7 : ℕ) * (2 : ℕ) := by norm_num
    have h2 : (3 : ℤ) ∣ ((7 * 2 ^ 2 * 3 : ℕ) : ℤ) := by norm_num
    exact huv ▸ dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 v)
  omega

/-! ### 2. CRT Shift Selection and Asymptotic Helpers -/

private lemma one_lt_log_of_three_le {z : ℕ} (hz : 3 ≤ z) : 1 < Real.log (z : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have h3 : (2.7182818286 : ℝ) < (3 : ℝ) := by norm_num
  exact (Real.exp_one_lt_d9.trans h3).trans_le (by exact_mod_cast hz)

private lemma isCoprime_int_natCast_of_forall_prime {x : ℤ} {m : ℕ}
    (h : ∀ r : ℕ, r.Prime → r ∣ m → ¬ (r : ℤ) ∣ x) : IsCoprime x (m : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]; by_contra hne
  obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hne
  exact h r hr (hrdvd.trans (Nat.gcd_dvd_right _ _))
    (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (hrdvd.trans (Nat.gcd_dvd_left _ _))))

private lemma exists_crt_shift {a : ℤ} {d ν m₀ k₁ : ℕ}
    (hν : 1 ≤ ν) (hm₀ : 1 ≤ m₀) (hk₁_odd : Odd k₁)
    (hk₁_cop : Nat.Coprime k₁ (ν * m₀)) (hd_cop : Nat.Coprime d k₁) :
    ∃ c : ℕ, 1 ≤ c ∧ c < 2 * ν * m₀ * k₁ ∧ c ≡ 1 [MOD 2 * ν * m₀] ∧ Nat.Coprime c k₁ ∧
      IsCoprime (a + (d : ℤ) * (ν : ℤ) * (c : ℤ)) (k₁ : ℤ) := by
  classical
  have hk₁_pos : 0 < k₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hk₁_odd)
  let s : ℕ → ℕ := fun i ↦ if i = 0 then 2 * ν * m₀ else i
  let t : Finset ℕ := insert 0 k₁.primeFactors
  let aFn : ℕ → ℕ := fun i ↦ if i = 0 then 1 else if (i : ℤ) ∣ a + (d : ℤ) * (ν : ℤ) then 2 else 1
  have hs0 : s 0 = 2 * ν * m₀ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hs_val : ∀ x, x ≠ 0 → s x = x := fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hs_ne : ∀ i ∈ t, s i ≠ 0 := fun i hi ↦ by
    simp only [t, Finset.mem_insert, Nat.mem_primeFactors] at hi
    rcases hi with rfl | ⟨hp, _, _⟩
    · rw [hs0]; positivity
    · rw [hs_val i hp.ne_zero]; exact hp.ne_zero
  have hcop_2νm : ∀ {j : ℕ}, j.Prime → j ∣ k₁ → Nat.Coprime (2 * ν * m₀) j := fun {j} hpj hdj ↦ by
    have h2j : Nat.Coprime 2 j := (hpj.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hpj Nat.prime_two).mp hdvd
      exact Nat.not_even_iff_odd.mpr hk₁_odd (even_iff_two_dvd.mpr hdj)).symm
    rw [mul_assoc]; exact h2j.mul_left (hk₁_cop.coprime_dvd_left hdj).symm
  have hs_pp : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime s) := fun i hi j hj hij ↦ by
    simp only [t, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
      Nat.mem_primeFactors] at hi hj
    rcases hi with rfl | ⟨hpi, hdi, _⟩ <;> rcases hj with rfl | ⟨hpj, hdj, _⟩
    · exact absurd rfl hij
    · dsimp only [Function.onFun]; rw [hs0, hs_val j hpj.ne_zero]; exact hcop_2νm hpj hdj
    · dsimp only [Function.onFun]; rw [hs_val i hpi.ne_zero, hs0]; exact (hcop_2νm hpi hdi).symm
    · dsimp only [Function.onFun]; rw [hs_val i hpi.ne_zero, hs_val j hpj.ne_zero]
      exact (Nat.coprime_primes hpi hpj).mpr hij
  let cRes := Nat.chineseRemainderOfFinset aFn s t hs_ne hs_pp
  let c : ℕ := cRes.1
  have hc_mod : ∀ i ∈ t, c ≡ aFn i [MOD s i] := cRes.2
  have hc0 : c ≡ 1 [MOD 2 * ν * m₀] := by simpa [s, aFn] using hc_mod 0 (Finset.mem_insert_self 0 _)
  have hc1 : 1 ≤ c := by
    by_contra h0; have hc_eq0 : c = 0 := by omega
    rw [hc_eq0, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by nlinarith : 1 < 2 * ν * m₀)] at hc0
    omega
  have hc_lt : c < 2 * ν * m₀ * k₁ :=
    (Nat.chineseRemainderOfFinset_lt_prod aFn s hs_ne hs_pp).trans_le (by
      rw [Finset.prod_insert (by simp : 0 ∉ k₁.primeFactors), hs0,
        Finset.prod_congr rfl fun r hr ↦ hs_val r (Nat.prime_of_mem_primeFactors hr).ne_zero]
      exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hk₁_pos (Nat.prod_primeFactors_dvd k₁)))
  have hc_mod_p : ∀ {r : ℕ}, r.Prime → r ∣ k₁ → c ≡ aFn r [MOD r] := fun {r} hr hrk ↦ by
    simpa [s, hr.ne_zero] using hc_mod r
      (Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hr, hrk, hk₁_pos.ne'⟩))
  have hc_cop : Nat.Coprime c k₁ := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hne
    have hdr_a : r ∣ aFn r := (Nat.ModEq.dvd_iff (hc_mod_p hr (hrdvd.trans (Nat.gcd_dvd_right _ _)))
      (dvd_refl r)).mp (hrdvd.trans (Nat.gcd_dvd_left _ _))
    rcases (by dsimp only [aFn]; split_ifs <;> simp : aFn r = 1 ∨ aFn r = 2) with ha1 | ha2
    · rw [ha1] at hdr_a
      exact absurd (Nat.le_of_dvd zero_lt_one hdr_a) (by have := hr.two_le; omega)
    · rw [ha2] at hdr_a
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdr_a
      exact Nat.not_even_iff_odd.mpr hk₁_odd
        (even_iff_two_dvd.mpr (hrdvd.trans (Nat.gcd_dvd_right _ _)))
  have hc_copZ : IsCoprime (a + (d : ℤ) * (ν : ℤ) * (c : ℤ)) (k₁ : ℤ) := by
    refine isCoprime_int_natCast_of_forall_prime fun r hr hrk hrdvd ↦ ?_
    have hdvd_aFn : (r : ℤ) ∣ a + (d : ℤ) * (ν : ℤ) * (aFn r : ℤ) := by
      obtain ⟨q, hq⟩ := (Int.natCast_modEq_iff.mpr (hc_mod_p hr hrk)).symm.dvd
      have heq : a + (d : ℤ) * (ν : ℤ) * (aFn r : ℤ) =
          (a + (d : ℤ) * (ν : ℤ) * (c : ℤ)) - (d : ℤ) * (ν : ℤ) * (r : ℤ) * q := by
        linear_combination -((d : ℤ) * (ν : ℤ) * hq)
      rw [heq]; exact dvd_sub hrdvd ⟨(d : ℤ) * (ν : ℤ) * q, by ring⟩
    simp only [aFn] at hdvd_aFn; split_ifs at hdvd_aFn with hr0 hdvd1
    · exact absurd hr0 hr.ne_zero
    · have hdvd_diff : (r : ℤ) ∣ (d : ℤ) * (ν : ℤ) := by
        have : (d : ℤ) * (ν : ℤ) =
            (a + (d : ℤ) * (ν : ℤ) * ((2 : ℕ) : ℤ)) - (a + (d : ℤ) * (ν : ℤ)) := by push_cast; ring
        rw [this]; exact dvd_sub hdvd_aFn hdvd1
      rcases hr.dvd_mul.mp (Int.ofNat_dvd.mp hdvd_diff) with hrd | hrν
      · exact (hr.coprime_iff_not_dvd.mp (hd_cop.coprime_dvd_right hrk).symm) hrd
      · exact (hr.coprime_iff_not_dvd.mp (hk₁_cop.coprime_dvd_left hrk))
          (dvd_mul_of_dvd_left hrν m₀)
    · exact hdvd1 (by simpa using hdvd_aFn)
  exact ⟨c, hc1, hc_lt, hc0, hc_cop, hc_copZ⟩

private lemma tendsto_log_natCast_atTop :
    Filter.Tendsto (fun z : ℕ ↦ Real.log (z : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_natCast_atTop :
    Filter.Tendsto (fun z : ℕ ↦ Real.log (Real.log (z : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop

private lemma tendsto_log_div_self_real :
    Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) / (Real.log x) ^ (1 : ℝ))
      Filter.atTop Filter.atTop := by
    refine ((tendsto_exp_mul_div_rpow_atTop 1 1 one_pos).comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp [Function.comp_apply, Real.rpow_def_of_pos hx]
  refine h.inv_tendsto_atTop.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with _ _; simp [inv_div]

private lemma tendsto_log_log_div_log_natCast :
    Filter.Tendsto (fun z : ℕ ↦ Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))
      Filter.atTop (nhds 0) := tendsto_log_div_self_real.comp tendsto_log_natCast_atTop

private lemma tendsto_inv_log_natCast :
    Filter.Tendsto (fun z : ℕ ↦ (Real.log (z : ℝ))⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_log_natCast_atTop

private lemma tendsto_inv_z_natCast :
    Filter.Tendsto (fun z : ℕ ↦ ((z : ℝ))⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_div_z_natCast :
    Filter.Tendsto (fun z : ℕ ↦ Real.log (z : ℝ) / (z : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_log_div_self_real.comp tendsto_natCast_atTop_atTop

private lemma eventually_const_mul_rpow_lt_rpow_div_six (C e : ℝ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      C * (z : ℝ) ^ e * (Real.log (z : ℝ)) ^ (2 * e) < ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) := by
  set C' : ℝ := max C 1
  have h1 : Filter.Tendsto (fun z : ℕ ↦ Real.log C' / Real.log (z : ℝ)) Filter.atTop (nhds 0) := by
    have hm := tendsto_inv_log_natCast.const_mul (Real.log C')
    rw [mul_zero] at hm; refine hm.congr' ?_; filter_upwards with z; ring
  have h3 : Filter.Tendsto
      (fun z : ℕ ↦ 2 * |e| * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)))
      Filter.atTop (nhds 0) := by
    have hm := tendsto_log_log_div_log_natCast.const_mul (2 * |e|); rwa [mul_zero] at hm
  have hsmall := ((h1.add (tendsto_const_nhds (x := e))).add h3).add
    (tendsto_const_nhds (x := Real.log 6))
  rw [zero_add, add_zero] at hsmall
  filter_upwards
    [hsmall.eventually (Iic_mem_nhds (by linarith : e + Real.log 6 < e + Real.log 6 + 1)),
    tendsto_log_natCast_atTop.eventually (Filter.eventually_gt_atTop (e + Real.log 6 + 1)),
    Filter.eventually_ge_atTop 12] with z hle hlog_gt hz12
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le (by omega)
  have h1_le : C * (z : ℝ) ^ e * (Real.log (z : ℝ)) ^ (2 * e) ≤
      C' * (z : ℝ) ^ e * (Real.log (z : ℝ)) ^ (2 * |e|) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hlog1.le (by linarith only [le_abs_self e]))
      (by positivity) (by positivity)
  have hleft : Real.log (C' * (z : ℝ) ^ e * (Real.log (z : ℝ)) ^ (2 * |e|)) =
      Real.log C' + e * Real.log (z : ℝ) + 2 * |e| * Real.log (Real.log (z : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hz_pos, Real.log_rpow (zero_lt_one.trans hlog1)]
  have hright : Real.log (((z : ℝ) / 6) ^ (Real.log (z : ℝ))) =
      Real.log (z : ℝ) * (Real.log (z : ℝ) - Real.log 6) := by
    rw [Real.log_rpow (by linarith), Real.log_div hz_pos.ne' (by norm_num)]
  have hmul_pos := mul_pos (zero_lt_one.trans hlog1) (by linarith only [hle, hlog_gt] :
    0 < Real.log (z : ℝ) - (Real.log C' / Real.log (z : ℝ) + e +
      2 * |e| * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) + Real.log 6))
  have halg : Real.log (z : ℝ) * (Real.log (z : ℝ) - (Real.log C' / Real.log (z : ℝ) + e +
      2 * |e| * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) + Real.log 6)) =
      Real.log (z : ℝ) * (Real.log (z : ℝ) - Real.log 6) -
        (Real.log C' + e * Real.log (z : ℝ) + 2 * |e| * Real.log (Real.log (z : ℝ))) := by
    field_simp [(zero_lt_one.trans hlog1).ne']; ring
  exact h1_le.trans_lt ((Real.log_lt_log_iff (by positivity) (by positivity)).mp
    (by linarith only [hleft, hright, hmul_pos, halg]))

private lemma eventually_lt_half_rpow_div_six (C : ℝ) :
    ∀ᶠ z : ℕ in Filter.atTop, C < ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 := by
  filter_upwards [eventually_const_mul_rpow_lt_rpow_div_six (2 * C + 2) 0,
    Filter.eventually_ge_atTop 12] with z hz hz12
  simp only [mul_zero, Real.rpow_zero, mul_one] at hz
  have hz6 : (1 : ℝ) ≤ (z : ℝ) / 6 := by
    have : (12 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz12
    linarith only [this]
  have hlog_le : Real.log (z : ℝ) ≤ (z : ℝ) * Real.log (z : ℝ) :=
    le_mul_of_one_le_left (Real.log_nonneg (by linarith only [hz6]))
      (Nat.one_le_cast.mpr (by omega))
  linarith only [hz, Real.rpow_le_rpow_of_exponent_le hz6 hlog_le]

private lemma log_div_mul_rpow_tendsto_zero (C e : ℝ) :
    Filter.Tendsto (fun z : ℕ ↦
      (Real.log (max C 1) + e * Real.log (z : ℝ) + 2 * e * Real.log (Real.log (z : ℝ))) /
        ((z : ℝ) * (Real.log (z : ℝ)) ^ 2))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun z : ℕ ↦ Real.log (max C 1) / ((z : ℝ) * (Real.log (z : ℝ)) ^ 2))
      Filter.atTop (nhds 0) := by
    have hm := (tendsto_inv_z_natCast.mul (tendsto_inv_log_natCast.pow 2)).const_mul
      (Real.log (max C 1))
    rw [zero_pow two_ne_zero, mul_zero, mul_zero] at hm
    refine hm.congr' ?_; filter_upwards with z; ring
  have h2 : Filter.Tendsto (fun z : ℕ ↦ e * Real.log (z : ℝ) / ((z : ℝ) * (Real.log (z : ℝ)) ^ 2))
      Filter.atTop (nhds 0) := by
    have hm := (tendsto_inv_z_natCast.mul tendsto_inv_log_natCast).const_mul e
    rw [mul_zero, mul_zero] at hm
    refine hm.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 3] with z hz
    field_simp [(zero_lt_one.trans (one_lt_log_of_three_le hz)).ne']
  have h3 : Filter.Tendsto
      (fun z : ℕ ↦ 2 * e * Real.log (Real.log (z : ℝ)) / ((z : ℝ) * (Real.log (z : ℝ)) ^ 2))
      Filter.atTop (nhds 0) := by
    have hm := (tendsto_inv_z_natCast.mul
      (tendsto_log_log_div_log_natCast.mul tendsto_inv_log_natCast)).const_mul (2 * e)
    rw [mul_zero, mul_zero, mul_zero] at hm; refine hm.congr' ?_; filter_upwards with z; ring
  have hsum := (h1.add h2).add h3; rw [add_zero, add_zero] at hsum
  refine hsum.congr' ?_; filter_upwards with z; ring

private lemma tendsto_err_div_z_ll (c₁ c₂ e : ℝ) :
    Filter.Tendsto (fun z : ℕ ↦
      c₁ / Real.log (Real.log (z : ℝ)) +
        (c₂ + e * Real.log (z : ℝ) + 2 * e * Real.log (Real.log (z : ℝ))) /
          ((z : ℝ) * Real.log (Real.log (z : ℝ))))
      Filter.atTop (nhds 0) := by
  have hinv_ll := tendsto_inv_atTop_zero.comp tendsto_log_log_natCast_atTop
  have h1 : Filter.Tendsto (fun z : ℕ ↦ c₁ / Real.log (Real.log (z : ℝ)))
      Filter.atTop (nhds 0) := by
    have hm := hinv_ll.const_mul c₁; rw [mul_zero] at hm
    refine hm.congr' ?_; filter_upwards with z; simp only [Function.comp_apply]; ring
  have h2 : Filter.Tendsto (fun z : ℕ ↦ c₂ / ((z : ℝ) * Real.log (Real.log (z : ℝ))))
      Filter.atTop (nhds 0) := by
    have hm := (tendsto_inv_z_natCast.mul hinv_ll).const_mul c₂; rw [mul_zero, mul_zero] at hm
    refine hm.congr' ?_; filter_upwards with z; simp only [Function.comp_apply]; ring
  have h3 : Filter.Tendsto
      (fun z : ℕ ↦ e * Real.log (z : ℝ) / ((z : ℝ) * Real.log (Real.log (z : ℝ))))
      Filter.atTop (nhds 0) := by
    have hm := (tendsto_log_div_z_natCast.mul hinv_ll).const_mul e; rw [mul_zero, mul_zero] at hm
    refine hm.congr' ?_; filter_upwards with z; simp only [Function.comp_apply]; ring
  have h4 : Filter.Tendsto
      (fun z : ℕ ↦ 2 * e * Real.log (Real.log (z : ℝ)) / ((z : ℝ) * Real.log (Real.log (z : ℝ))))
      Filter.atTop (nhds 0) := by
    have hm := tendsto_inv_z_natCast.const_mul (2 * e); rw [mul_zero] at hm
    refine hm.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 12] with z hz
    have hz3 : 3 ≤ z := by omega
    field_simp [(Real.log_pos (one_lt_log_of_three_le hz3)).ne']
  have hsum := h1.add ((h2.add h3).add h4); rw [add_zero, add_zero, add_zero] at hsum
  refine hsum.congr' ?_; filter_upwards with z; ring

private lemma tendsto_log2_ll_div_log_sq (c₀ c₁ : ℝ) :
    Filter.Tendsto (fun z : ℕ ↦
      (c₀ + c₁ * Real.log (Real.log (z : ℝ))) / (Real.log (z : ℝ)) ^ 2)
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun z : ℕ ↦ c₀ / (Real.log (z : ℝ)) ^ 2) Filter.atTop (nhds 0) := by
    have hm := (tendsto_inv_log_natCast.pow 2).const_mul c₀
    rw [zero_pow two_ne_zero, mul_zero] at hm; refine hm.congr' ?_; filter_upwards with z; ring
  have h2 : Filter.Tendsto (fun z : ℕ ↦ c₁ * Real.log (Real.log (z : ℝ)) / (Real.log (z : ℝ)) ^ 2)
      Filter.atTop (nhds 0) := by
    have hm := (tendsto_log_log_div_log_natCast.mul tendsto_inv_log_natCast).const_mul c₁
    rw [mul_zero, mul_zero] at hm; refine hm.congr' ?_; filter_upwards with z; ring
  have hsum := h1.add h2; rw [add_zero] at hsum; refine hsum.congr' ?_; filter_upwards with z; ring

private lemma fixedOmegaDivisors_modulus_bounds {A : ℝ} {z : ℕ} {Q : Finset ℕ} {L d : ℕ}
    (hz : 12 ≤ z) (hA : 0 ≤ A) (hL_sqf : Squarefree L) (hL_pf : L.primeFactors = Q)
    (hQ_sub : Q ⊆ smoothPrimeSet z (chosenShift A z))
    (hd : d ∈ fixedOmegaDivisors L z) :
    ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) ≤ (d : ℝ) ∧
      (d : ℝ) ≤ (2 * (z : ℝ) ^ (Real.log (z : ℝ)) * (Real.log (z : ℝ)) ^ (2 * A)) ^ z := by
  have hd_prod : ∏ q ∈ d.primeFactors, q = d :=
    prod_primeFactors_of_mem_fixedOmegaDivisors hL_sqf hd
  have hd_sub : d.primeFactors ⊆ Q := by
    rw [← hL_pf]; exact primeFactors_subset_of_mem_fixedOmegaDivisors hd
  have hd_card : d.primeFactors.card = z := (mem_fixedOmegaDivisors_iff.mp hd).2.2
  have hq_bounds : ∀ q ∈ d.primeFactors, ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ 2 * (z : ℝ) ^ (Real.log (z : ℝ)) * (Real.log (z : ℝ)) ^ (2 * A) := fun q hq ↦
    qbound_of_mem_smoothPrimeSet (by omega) (one_le_chosenShift A z)
      (chosenShift_le_rpow hA (by omega)) (hQ_sub (hd_sub hq))
  constructor
  · calc ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ))
        = (((z : ℝ) / 6) ^ (Real.log (z : ℝ))) ^ (z : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; ring_nf
      _ = (((z : ℝ) / 6) ^ (Real.log (z : ℝ))) ^ z := Real.rpow_natCast _ z
      _ = ∏ _q ∈ d.primeFactors, ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) := by
          rw [Finset.prod_const, hd_card]
      _ ≤ ∏ q ∈ d.primeFactors, (q : ℝ) := by gcongr with q hq; exact (hq_bounds q hq).1
      _ = (d : ℝ) := by rw [← Nat.cast_prod, hd_prod]
  · calc (d : ℝ) = ∏ q ∈ d.primeFactors, (q : ℝ) := by rw [← Nat.cast_prod, hd_prod]
      _ ≤ ∏ _q ∈ d.primeFactors,
          (2 * (z : ℝ) ^ (Real.log (z : ℝ)) * (Real.log (z : ℝ)) ^ (2 * A)) := by
          gcongr with q hq; exact (hq_bounds q hq).2
      _ = (2 * (z : ℝ) ^ (Real.log (z : ℝ)) * (Real.log (z : ℝ)) ^ (2 * A)) ^ z := by
          rw [Finset.prod_const, hd_card]

/-! ### 3. Asymptotic Element Size Bounds and Unified Pigeonhole Lower Bound -/

/-- Two-sided eventual size bounds for primes `p ∈ shiftedPrimePool (L z) z (Ksel z) ν a`
whenever `Ksel z ≤ C_sel * z ^ e_sel * (log z) ^ (2 * e_sel)`. -/
theorem shiftedPrimePool_element_bounds {A : ℝ} {ν : ℕ} {a : ℤ}
    (hA : 0 ≤ A) (hν : 1 ≤ ν) (Q : ℕ → Finset ℕ) (L : ℕ → ℕ)
    (hL_sqf : ∀ z, Squarefree (L z)) (hL_pf : ∀ z, (L z).primeFactors = Q z)
    (hQ_sub : ∀ z, Q z ⊆ smoothPrimeSet z (chosenShift A z))
    (Ksel : ℕ → ℕ) (C_sel e_sel : ℝ) (hC_sel : 0 < C_sel) (hKsel_pos : ∀ z, 1 ≤ Ksel z)
    (hKsel_le : ∀ᶠ z : ℕ in Filter.atTop,
      (Ksel z : ℝ) ≤ C_sel * (z : ℝ) ^ e_sel * (Real.log (z : ℝ)) ^ (2 * e_sel))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop, ∀ p ∈ shiftedPrimePool (L z) z (Ksel z) ν a,
      ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 ≤ (p : ℝ) ∧
        (p : ℝ) ≤ (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) +
          (2 * A + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) := by
  have herr := tendsto_err_div_z_ll (Real.log 2) (Real.log (2 * C_sel * (ν : ℝ))) e_sel
  filter_upwards [hKsel_le, eventually_lt_half_rpow_div_six (2 * (a.natAbs : ℝ) + 2),
    herr.eventually (Iic_mem_nhds hε), Filter.eventually_ge_atTop 12] with z hKs ha_lt herr_le hz12
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le (by omega)
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans hlog1
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := Real.log_pos hlog1
  intro p hp
  obtain ⟨hp_prime, d, hd, hp_eq⟩ := mem_shiftedPrimePool_iff.mp hp
  have hd_bnds := fixedOmegaDivisors_modulus_bounds hz12 hA (hL_sqf z) (hL_pf z) (hQ_sub z) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (pos_of_mem_fixedOmegaDivisors hd)
  have hk_pos : (0 : ℝ) < (Ksel z : ℝ) := Nat.cast_pos.mpr (hKsel_pos z)
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have ha_abs_le : (a : ℝ) ≤ (a.natAbs : ℝ) ∧ -(a.natAbs : ℝ) ≤ (a : ℝ) := by
    have h2' := abs_le.mp (le_of_eq (Int.abs_eq_natAbs a))
    exact ⟨by simpa using (Int.cast_le (R := ℝ)).mpr h2'.2,
      by simpa using (Int.cast_le (R := ℝ)).mpr h2'.1⟩
  have ha_le : (a.natAbs : ℝ) ≤ ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 := by
    linarith only [ha_lt]
  have hprod_ge_d : (d : ℝ) ≤ (d : ℝ) * (Ksel z : ℝ) * (ν : ℝ) :=
    (le_mul_of_one_le_right hd_pos.le (Nat.one_le_cast.mpr (hKsel_pos z))).trans
      (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hν))
  have hp_cast : (p : ℝ) = (d : ℝ) * (Ksel z : ℝ) * (ν : ℝ) + (a : ℝ) := by exact_mod_cast hp_eq
  refine ⟨by linarith only [hd_bnds.1, ha_le, ha_abs_le.2, hprod_ge_d, hp_cast], ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hlog_d : Real.log (d : ℝ) ≤
      (z : ℝ) * (Real.log 2 + (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) := by
    have h1' := Real.log_le_log hd_pos hd_bnds.2
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul two_ne_zero (by positivity), Real.log_rpow hz_pos, Real.log_rpow hlog_pos] at h1'
    linarith only [h1']
  have hlog_Kν : Real.log ((Ksel z : ℝ) * (ν : ℝ)) ≤
      Real.log (C_sel * (ν : ℝ)) + e_sel * Real.log (z : ℝ) +
        2 * e_sel * Real.log (Real.log (z : ℝ)) := by
    have h1' := Real.log_le_log (mul_pos hk_pos hν_pos) (by
      linarith only [mul_le_mul_of_nonneg_right hKs hν_pos.le] :
      (Ksel z : ℝ) * (ν : ℝ) ≤
        ((C_sel * (ν : ℝ)) * (z : ℝ) ^ e_sel) * (Real.log (z : ℝ)) ^ (2 * e_sel))
    rw [Real.log_mul (mul_pos (mul_pos hC_sel hν_pos) (Real.rpow_pos_of_pos hz_pos _)).ne'
        (Real.rpow_pos_of_pos hlog_pos _).ne',
      Real.log_mul (mul_pos hC_sel hν_pos).ne' (Real.rpow_pos_of_pos hz_pos _).ne',
      Real.log_rpow hz_pos, Real.log_rpow hlog_pos] at h1'
    exact h1'
  have hlog_p :
      Real.log (p : ℝ) ≤ Real.log 2 + Real.log (d : ℝ) + Real.log ((Ksel z : ℝ) * (ν : ℝ)) := by
    have h1' : Real.log (p : ℝ) ≤ Real.log (2 * (d : ℝ) * ((Ksel z : ℝ) * (ν : ℝ))) :=
      Real.log_le_log hp_pos (by linarith only [hd_bnds.1, ha_le, ha_abs_le.1, hprod_ge_d, hp_cast])
    rwa [Real.log_mul (mul_pos two_pos hd_pos).ne' (mul_pos hk_pos hν_pos).ne',
      Real.log_mul two_ne_zero hd_pos.ne'] at h1'
  have hzll_pos : 0 < (z : ℝ) * Real.log (Real.log (z : ℝ)) := by positivity
  have herr_mul : Real.log 2 * (z : ℝ) + Real.log (2 * C_sel * (ν : ℝ)) +
      e_sel * Real.log (z : ℝ) + 2 * e_sel * Real.log (Real.log (z : ℝ)) ≤
      ε * ((z : ℝ) * Real.log (Real.log (z : ℝ))) := by
    have hmul' := mul_le_mul_of_nonneg_right herr_le hzll_pos.le
    have halg : (Real.log 2 / Real.log (Real.log (z : ℝ)) +
        (Real.log (2 * C_sel * (ν : ℝ)) + e_sel * Real.log (z : ℝ) +
          2 * e_sel * Real.log (Real.log (z : ℝ))) / ((z : ℝ) * Real.log (Real.log (z : ℝ)))) *
        ((z : ℝ) * Real.log (Real.log (z : ℝ))) =
        Real.log 2 * (z : ℝ) + Real.log (2 * C_sel * (ν : ℝ)) +
        e_sel * Real.log (z : ℝ) + 2 * e_sel * Real.log (Real.log (z : ℝ)) := by
      field_simp [hz_pos.ne', hll_pos.ne']; ring
    linarith only [hmul', halg]
  have hlog_rhs : Real.log ((z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) +
      (2 * A + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) =
      (z : ℝ) * (Real.log (z : ℝ)) ^ 2 + 2 * A * (z : ℝ) * Real.log (Real.log (z : ℝ)) +
        ε * ((z : ℝ) * Real.log (Real.log (z : ℝ))) := by
    rw [Real.log_rpow hz_pos]; field_simp [hlog_pos.ne']; ring
  have hlog_le_rhs : Real.log (p : ℝ) ≤ Real.log ((z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) +
      (2 * A + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) := by
    have h2eq : Real.log 2 + Real.log (C_sel * (ν : ℝ)) = Real.log (2 * C_sel * (ν : ℝ)) := by
      rw [← Real.log_mul two_ne_zero (mul_pos hC_sel hν_pos).ne']; congr 1; ring
    have hdz :
        (z : ℝ) * (Real.log 2 + (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) =
        Real.log 2 * (z : ℝ) + (z : ℝ) * (Real.log (z : ℝ)) ^ 2 +
          2 * A * (z : ℝ) * Real.log (Real.log (z : ℝ)) := by ring
    linarith only [hlog_p, hlog_d, hlog_Kν, herr_mul, hlog_rhs, h2eq, hdz]
  exact (Real.log_le_log_iff hp_pos (Real.rpow_pos_of_pos hz_pos _)).mp hlog_le_rhs

private lemma shiftedPrimePool_exists_k_for_d {A : ℝ} {l₀ ν m₀ : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν) (hm₀ : 1 ≤ m₀)
    (ha : a ≠ 0) (haν : Nat.Coprime a.natAbs ν) (ha_par : a % 2 ≠ (ν : ℤ) % 2)
    (hm₀_dvd : m₀ ∣ a.natAbs) {z : ℕ} (hz12 : 12 ≤ z) {Q : Finset ℕ} {L : ℕ}
    (hL_sqf : Squarefree L) (hL_pf : L.primeFactors = Q)
    (hQ_sub : Q ⊆ smoothPrimeSet z (chosenShift A z))
    {Kprev : ℕ} {C_prev e_prev C_cand e_cand δ : ℝ} (hC_prev : 0 < C_prev)
    (hKprev_pos : 1 ≤ Kprev) (hKprev_odd : Odd Kprev) (hKprev_cop : Nat.Coprime Kprev (ν * m₀))
    (hKp : (Kprev : ℝ) ≤ C_prev * (z : ℝ) ^ e_prev * (Real.log (z : ℝ)) ^ (2 * e_prev))
    (hKp_lt : C_prev * (z : ℝ) ^ e_prev * (Real.log (z : ℝ)) ^ (2 * e_prev) <
      ((z : ℝ) / 6) ^ (Real.log (z : ℝ)))
    (hδ_pos : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ_bound : 2 * (ν : ℝ) * (m₀ : ℝ) * C_prev * (1 + δ) ^ A + δ ≤ C_cand)
    (he_prev_A : 0 ≤ e_prev + A) (he_cand : e_prev + A ≤ e_cand)
    (hCc_lt : C_cand * (z : ℝ) ^ e_cand * (Real.log (z : ℝ)) ^ (2 * e_cand) <
      ((z : ℝ) / 6) ^ (Real.log (z : ℝ)))
    (hq_gt : ((max a.natAbs 2 : ℕ) + 1 : ℝ) < ((z : ℝ) / 6) ^ (Real.log (z : ℝ)))
    (hD_half : (l₀ : ℝ) + (a.natAbs : ℝ) / δ + 2 <
      ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2)
    (hlogl_err : (Real.log (max (2 * (ν : ℝ) ^ 2 * (m₀ : ℝ) * C_prev) 1) +
        e_prev * Real.log (z : ℝ) + 2 * e_prev * Real.log (Real.log (z : ℝ))) /
        ((z : ℝ) * (Real.log (z : ℝ)) ^ 2) +
      (Real.log 2 + 2 * A * Real.log (Real.log (z : ℝ))) / (Real.log (z : ℝ)) ^ 2 ≤ δ)
    {d : ℕ} (hd : d ∈ fixedOmegaDivisors L z) :
    ∃ k ∈ (Finset.Icc 1
        ⌊C_cand * (z : ℝ) ^ e_cand * (Real.log (z : ℝ)) ^ (2 * e_cand)⌋₊).filter
        (fun k ↦ Odd k ∧ Nat.Coprime k (m₀ * Kprev * (ν * modulusL₁ A z * modulusL₂ A z))),
      ∃ p ∈ shiftedPrimePool L z k ν a, (p : ℤ) = (d : ℤ) * (k : ℤ) * (ν : ℤ) + a := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le (by omega)
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans hlog1
  set B_cand : ℝ := C_cand * (z : ℝ) ^ e_cand * (Real.log (z : ℝ)) ^ (2 * e_cand)
  have hC_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ (e_prev + A) * (Real.log (z : ℝ)) ^ (2 * (e_prev + A)) := by
    have h1z := Real.one_le_rpow (Nat.one_le_cast.mpr (by omega : 1 ≤ z)) he_prev_A
    have h1l := Real.one_le_rpow hlog1.le (by linarith only [he_prev_A] : 0 ≤ 2 * (e_prev + A))
    nlinarith only [h1z, h1l]
  have hd_bnds :=
    fixedOmegaDivisors_modulus_bounds hz12 (by linarith only [hA]) hL_sqf hL_pf hQ_sub hd
  have hq_d : ∀ r : ℕ, r.Prime → r ∣ d → ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) ≤ (r : ℝ) := by
    intro r hr hrd
    have hr_mem : r ∈ Q := by
      rw [← hL_pf]; exact primeFactors_subset_of_mem_fixedOmegaDivisors hd
        (Nat.mem_primeFactors.mpr ⟨hr, hrd, (pos_of_mem_fixedOmegaDivisors hd).ne'⟩)
    exact (qbound_of_mem_smoothPrimeSet (by omega) (one_le_chosenShift A z)
      (chosenShift_le_rpow (by linarith only [hA]) (by omega)) (hQ_sub hr_mem)).1
  have hd_cop_Kp : Nat.Coprime d Kprev := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hne
    have hr_lt : (r : ℝ) < ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) :=
      (Nat.cast_le.mpr (Nat.le_of_dvd hKprev_pos
        (hrdvd.trans (Nat.gcd_dvd_right _ _)))).trans_lt (hKp.trans_lt hKp_lt)
    exact absurd (hq_d r hr (hrdvd.trans (Nat.gcd_dvd_left _ _))) hr_lt.not_ge
  have hd_cop_a : Nat.Coprime d a.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hne
    have hr_le : (r : ℝ) ≤ (max a.natAbs 2 : ℕ) := by
      exact_mod_cast (Nat.le_of_dvd (Int.natAbs_pos.mpr ha)
        (hrdvd.trans (Nat.gcd_dvd_right _ _))).trans (le_max_left _ _)
    linarith only [hr_le, hq_gt, hq_d r hr (hrdvd.trans (Nat.gcd_dvd_left _ _))]
  have hd_odd : Odd d := by
    rw [Nat.odd_iff]; by_contra hne
    have h2_le : (2 : ℝ) ≤ (max a.natAbs 2 : ℕ) := by exact_mod_cast le_max_right a.natAbs 2
    linarith only [h2_le, hq_gt, hq_d 2 Nat.prime_two (Nat.dvd_of_mod_eq_zero (by omega))]
  obtain ⟨c, hc1, hc_lt, hc0, hc_cop, hc_copZ⟩ :=
    exists_crt_shift hν hm₀ hKprev_odd hKprev_cop hd_cop_Kp
  set l : ℕ := d * (2 * ν ^ 2 * m₀ * Kprev)
  have hl_ge : l₀ ≤ l := by
    have h0a : (0 : ℝ) ≤ (a.natAbs : ℝ) / δ := by positivity
    have h0z : (0 : ℝ) ≤ ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) := by positivity
    have hdlR : (l₀ : ℝ) ≤ (d : ℝ) := by linarith only [hd_bnds.1, hD_half, h0a, h0z]
    have hdl : l₀ ≤ d := by exact_mod_cast hdlR
    exact hdl.trans (Nat.le_mul_of_pos_right d (by positivity))
  set b : ℤ := a + (d : ℤ) * (ν : ℤ) * (c : ℤ)
  have hb_cop : IsCoprime b (l : ℤ) := by
    refine isCoprime_int_natCast_of_forall_prime fun r hr hrl hrb ↦ ?_
    have hdvd_d : r ∣ d → ¬ (r : ℤ) ∣ b := fun hrd hrb' ↦ by
      have hra : (r : ℤ) ∣ a := by
        have : a = b - (d : ℤ) * (ν : ℤ) * (c : ℤ) := by dsimp [b]; ring
        rw [this]; exact dvd_sub hrb' (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hrd) _) _)
      exact (hr.coprime_iff_not_dvd.mp (hd_cop_a.coprime_dvd_left hrd))
        (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hra))
    have hdvd_ν : r ∣ ν → ¬ (r : ℤ) ∣ b := fun hrν hrb' ↦ by
      have hra : (r : ℤ) ∣ a := by
        have : a = b - (d : ℤ) * (ν : ℤ) * (c : ℤ) := by dsimp [b]; ring
        rw [this]; exact dvd_sub hrb' (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hrν) _) _)
      exact (hr.coprime_iff_not_dvd.mp (haν.coprime_dvd_right hrν).symm)
        (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hra))
    rcases hr.dvd_mul.mp hrl with hrd | hr1; · exact hdvd_d hrd hrb
    rcases hr.dvd_mul.mp hr1 with hr2 | hrK
    · rcases hr.dvd_mul.mp hr2 with hr3 | hrm
      · rcases hr.dvd_mul.mp hr3 with hr2' | hrνsq
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2'
          have hc_odd : (c : ℤ) % 2 = 1 := by
            exact_mod_cast hc0.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right 2 ν) m₀)
          have hd_mod2 : (d : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hd_odd
          have h2b : b % 2 = 0 := Int.emod_eq_zero_of_dvd hrb
          rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1 <;>
            rcases Int.emod_two_eq_zero_or_one (ν : ℤ) with hν0 | hν1
          · exact ha_par (by omega)
          · have : b % 2 = 1 := by
              dsimp [b]; simp [Int.add_emod, Int.mul_emod, ha0, hd_mod2, hν1, hc_odd]
            omega
          · have : b % 2 = 1 := by dsimp [b]; simp [Int.add_emod, Int.mul_emod, ha1, hν0]
            omega
          · exact ha_par (by omega)
        · exact hdvd_ν (hr.dvd_of_dvd_pow hrνsq) hrb
      · have hra_nat : r ∣ a.natAbs := hrm.trans hm₀_dvd
        have hr_dνc : (r : ℤ) ∣ (d : ℤ) * (ν : ℤ) * (c : ℤ) := by
          have : (d : ℤ) * (ν : ℤ) * (c : ℤ) = b - a := by dsimp [b]; ring
          rw [this]; exact dvd_sub hrb (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hra_nat))
        rcases hr.dvd_mul.mp (Int.ofNat_dvd.mp hr_dνc) with hrdν | hrc
        · rcases hr.dvd_mul.mp hrdν with hrd | hrν
          · exact (hr.coprime_iff_not_dvd.mp (hd_cop_a.coprime_dvd_left hrd)) hra_nat
          · exact (hr.coprime_iff_not_dvd.mp (haν.coprime_dvd_right hrν).symm) hra_nat
        · have : r ∣ 1 := (Nat.ModEq.dvd_iff (hc0.of_dvd (dvd_mul_of_dvd_right hrm _))
            (dvd_refl r)).mp hrc
          exact absurd (Nat.le_of_dvd zero_lt_one this) (by have := hr.two_le; omega)
    · obtain ⟨u, v, huv⟩ := hc_copZ
      have hr1 : (r : ℤ) ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right hrb u)
        (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hrK) v)
      exact absurd (Int.le_of_dvd zero_lt_one hr1) (by have := hr.two_le; omega)
  obtain ⟨p, hp_prime, hp_mod, hp_lt⟩ := heathBrownWeakBoundAt_iff.mp hHB l hl_ge b hb_cop
  obtain ⟨q_int, hq_int⟩ := hp_mod.symm.dvd
  set k_int : ℤ := 2 * (ν : ℤ) * (m₀ : ℤ) * (Kprev : ℤ) * q_int + (c : ℤ)
  have hp_eqZ : (p : ℤ) = (d : ℤ) * (ν : ℤ) * k_int + a := by
    have h1 : (p : ℤ) - b = (l : ℤ) * q_int := by linarith only [hq_int]
    dsimp [b, l, k_int] at h1 ⊢; linarith only [h1]
  have ha_lt_dδ : (a.natAbs : ℝ) < (d : ℝ) * δ := by
    have h1 : (a.natAbs : ℝ) / δ + 2 < (d : ℝ) := by linarith only [hD_half, hd_bnds.1]
    have h2 : δ * ((a.natAbs : ℝ) / δ + 2) < δ * (d : ℝ) := mul_lt_mul_of_pos_left h1 hδ_pos
    have h3 : (a.natAbs : ℝ) ≤ δ * ((a.natAbs : ℝ) / δ + 2) := by
      rw [mul_add, mul_div_cancel₀ _ hδ_pos.ne']; linarith only [mul_pos hδ_pos two_pos]
    exact (h3.trans_lt h2).trans_eq (mul_comm _ _)
  have hk_int_pos : 1 ≤ k_int := by
    by_contra hk_le0; have hk_le : k_int ≤ 0 := by omega
    rcases eq_or_lt_of_le hk_le with hk0 | hk_neg
    · have h2cZ : (2 : ℤ) ∣ (c : ℤ) :=
        ⟨-((ν : ℤ) * (m₀ : ℤ) * (Kprev : ℤ) * q_int),
          by dsimp [k_int] at hk0; linarith only [hk0]⟩
      have h21 : 2 ∣ 1 := (Nat.ModEq.dvd_iff
        (hc0.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right 2 ν) m₀)) (dvd_refl 2)).mp
        (Int.ofNat_dvd.mp h2cZ)
      omega
    · have hd_pos := pos_of_mem_fixedOmegaDivisors hd
      have hdv1 : (d : ℤ) ≤ (d : ℤ) * (ν : ℤ) :=
        le_mul_of_one_le_right (by positivity) (by exact_mod_cast hν)
      have hdv_k : (d : ℤ) * (ν : ℤ) * k_int ≤ -((d : ℤ) * (ν : ℤ)) := by
        have hpos : 0 ≤ (d : ℤ) * (ν : ℤ) := by positivity
        nlinarith only [hpos, hk_neg]
      have ha_lt_d : a < (d : ℤ) := by
        have h4 : (d : ℝ) * δ ≤ (d : ℝ) := mul_le_of_le_one_right (by positivity) hδ1
        have : (a.natAbs : ℤ) < (d : ℤ) := by exact_mod_cast ha_lt_dδ.trans_le h4
        linarith only [this, le_trans (le_abs_self a) (by rw [Int.abs_eq_natAbs])]
      linarith only [show (0 : ℤ) < (p : ℤ) by exact_mod_cast hp_prime.pos,
        hp_eqZ, hdv1, hdv_k, ha_lt_d]
  set k : ℕ := k_int.toNat
  have hk_eqZ : (k : ℤ) = k_int := Int.toNat_of_nonneg (by omega)
  have hk1 : 1 ≤ k := by omega
  have hk_mod_c : k ≡ c [MOD 2 * ν * m₀ * Kprev] := by
    rw [← Int.natCast_modEq_iff, hk_eqZ, Int.ModEq]
    have : k_int = (c : ℤ) + (2 * (ν : ℤ) * (m₀ : ℤ) * (Kprev : ℤ)) * q_int := by
      dsimp [k_int]; ring
    rw [this]; push_cast; simp [Int.add_mul_emod_self_left]
  have hk_mod_2νm : k ≡ 1 [MOD 2 * ν * m₀] := (hk_mod_c.of_dvd (dvd_mul_right _ _)).trans hc0
  have hk_odd : Odd k := by
    rw [Nat.odd_iff]
    simpa [Nat.ModEq] using hk_mod_2νm.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right 2 ν) m₀)
  have hk_cop_mν : Nat.Coprime k (m₀ * ν) := by
    rw [Nat.coprime_iff_gcd_eq_one, (hk_mod_2νm.of_dvd ⟨2, by ring⟩).gcd_eq, Nat.gcd_one_left]
  have hk_cop_Kp : Nat.Coprime k Kprev := by
    rw [Nat.coprime_iff_gcd_eq_one,
      (hk_mod_c.of_dvd (dvd_mul_left _ _)).gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
    exact hc_cop
  have hl_pos : (0 : ℝ) < (l : ℝ) := by
    have hd_pos := pos_of_mem_fixedOmegaDivisors hd; positivity
  have hlog_l_gt1 : 1 < Real.log (l : ℝ) := by
    have hl_ge3 : 3 ≤ l := by
      have h0l : (0 : ℝ) ≤ (l₀ : ℝ) + (a.natAbs : ℝ) / δ := by positivity
      have h0z : (0 : ℝ) ≤ ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 := by positivity
      have hd2R : (2 : ℝ) ≤ (d : ℝ) := by linarith only [hd_bnds.1, hD_half, h0l, h0z]
      have hd2 : 2 ≤ d := by exact_mod_cast hd2R
      have : 2 ≤ 2 * ν ^ 2 * m₀ * Kprev := by nlinarith [Nat.one_le_pow 2 ν (by omega)]
      dsimp [l]; nlinarith only [hd2, this]
    rw [Real.lt_log_iff_exp_lt hl_pos]
    exact (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le
      (by exact_mod_cast hl_ge3)
  have hlog_l_le : Real.log (l : ℝ) ≤ (1 + δ) * (z : ℝ) * (Real.log (z : ℝ)) ^ 2 := by
    set K2 := 2 * (ν : ℝ) ^ 2 * (m₀ : ℝ) * C_prev
    have hK2_pos : 0 < K2 := by positivity
    have h1 : (l : ℝ) = (d : ℝ) * (2 * (ν : ℝ) ^ 2 * (m₀ : ℝ) * (Kprev : ℝ)) := by
      dsimp [l]; push_cast; ring
    have h3 : 2 * (ν : ℝ) ^ 2 * (m₀ : ℝ) * (Kprev : ℝ) ≤
        K2 * (z : ℝ) ^ e_prev * (Real.log (z : ℝ)) ^ (2 * e_prev) := by
      dsimp [K2]
      linarith only [mul_le_mul_of_nonneg_left hKp (by positivity : 0 ≤ 2 * (ν : ℝ) ^ 2 * (m₀ : ℝ))]
    have h_mul_le : (l : ℝ) ≤ (K2 * (z : ℝ) ^ e_prev * (Real.log (z : ℝ)) ^ (2 * e_prev)) *
        (2 * (z : ℝ) ^ (Real.log (z : ℝ)) * (Real.log (z : ℝ)) ^ (2 * A)) ^ z :=
      h1 ▸ (mul_le_mul hd_bnds.2 h3 (by positivity) (by positivity)).trans_eq (mul_comm _ _)
    have hlog_l0 := Real.log_le_log hl_pos h_mul_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hK2_pos.ne' (by positivity), Real.log_pow,
      Real.log_mul (mul_pos two_pos (Real.rpow_pos_of_pos hz_pos _)).ne'
        (Real.rpow_pos_of_pos hlog_pos _).ne',
      Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hz_pos _).ne',
      Real.log_rpow hz_pos, Real.log_rpow hlog_pos, Real.log_rpow hz_pos,
      Real.log_rpow hlog_pos] at hlog_l0
    have hlogK2 := Real.log_le_log hK2_pos (le_max_left K2 1)
    have hmul_err := mul_le_mul_of_nonneg_right hlogl_err
      (by positivity : 0 ≤ (z : ℝ) * (Real.log (z : ℝ)) ^ 2)
    have halg : ((Real.log (max K2 1) + e_prev * Real.log (z : ℝ) +
          2 * e_prev * Real.log (Real.log (z : ℝ))) / ((z : ℝ) * (Real.log (z : ℝ)) ^ 2) +
        (Real.log 2 + 2 * A * Real.log (Real.log (z : ℝ))) / (Real.log (z : ℝ)) ^ 2) *
        ((z : ℝ) * (Real.log (z : ℝ)) ^ 2) =
        Real.log (max K2 1) + e_prev * Real.log (z : ℝ) +
          2 * e_prev * Real.log (Real.log (z : ℝ)) +
          (z : ℝ) * (Real.log 2 + 2 * A * Real.log (Real.log (z : ℝ))) := by
      field_simp [hz_pos.ne', hlog_pos.ne']
    have hsq1 : (z : ℝ) * (Real.log (z : ℝ) * Real.log (z : ℝ)) =
        (z : ℝ) * (Real.log (z : ℝ)) ^ 2 := by ring
    have hsq2 : (1 + δ) * (z : ℝ) * (Real.log (z : ℝ)) ^ 2 =
        (z : ℝ) * (Real.log (z : ℝ)) ^ 2 + δ * ((z : ℝ) * (Real.log (z : ℝ)) ^ 2) := by ring
    linarith only [hlog_l0, hlogK2, hmul_err, halg, hsq1, hsq2]
  have hk_le_B : (k : ℝ) ≤ B_cand := by
    have hp_eqR : (p : ℝ) = (d : ℝ) * (ν : ℝ) * (k : ℝ) + (a : ℝ) := by
      exact_mod_cast (by rw [hk_eqZ]; exact hp_eqZ : (p : ℤ) = (d : ℤ) * (ν : ℤ) * (k : ℤ) + a)
    have hlog_pow : (Real.log (l : ℝ)) ^ A ≤
        ((1 + δ) ^ A) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) := by
      have h1 := Real.rpow_le_rpow (by positivity) hlog_l_le (by linarith only [hA] : 0 ≤ A)
      rw [Real.mul_rpow (mul_nonneg (by linarith only [hδ_pos]) hz_pos.le) (by positivity),
        Real.mul_rpow (by linarith only [hδ_pos]) hz_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hlog_pos.le] at h1
      have h2exp : ((2 : ℕ) : ℝ) * A = 2 * A := by norm_num
      rwa [h2exp] at h1
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast pos_of_mem_fixedOmegaDivisors hd
    have hdn_pos : (0 : ℝ) < (d : ℝ) * (ν : ℝ) := by positivity
    have h_l_le : (l : ℝ) * (Real.log (l : ℝ)) ^ A ≤ (d : ℝ) * (ν : ℝ) *
        (2 * (ν : ℝ) * (m₀ : ℝ) * C_prev * (1 + δ) ^ A *
          (z : ℝ) ^ (e_prev + A) * (Real.log (z : ℝ)) ^ (2 * (e_prev + A))) := by
      have hl_eqR : (l : ℝ) = (d : ℝ) * (ν : ℝ) * (2 * (ν : ℝ) * (m₀ : ℝ) * (Kprev : ℝ)) := by
        dsimp [l]; push_cast; ring
      have hKp_bound : 2 * (ν : ℝ) * (m₀ : ℝ) * (Kprev : ℝ) ≤
          2 * (ν : ℝ) * (m₀ : ℝ) * C_prev * (z : ℝ) ^ e_prev *
            (Real.log (z : ℝ)) ^ (2 * e_prev) := by
        have h := mul_le_mul_of_nonneg_left hKp (by positivity : 0 ≤ 2 * (ν : ℝ) * (m₀ : ℝ))
        linarith only [h]
      have h1 : (l : ℝ) * (Real.log (l : ℝ)) ^ A ≤
          ((d : ℝ) * (ν : ℝ)) * (2 * (ν : ℝ) * (m₀ : ℝ) * C_prev * (z : ℝ) ^ e_prev *
            (Real.log (z : ℝ)) ^ (2 * e_prev)) *
          (((1 + δ) ^ A) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)) := by
        calc (l : ℝ) * (Real.log (l : ℝ)) ^ A
            ≤ ((d : ℝ) * (ν : ℝ) * (2 * (ν : ℝ) * (m₀ : ℝ) * C_prev * (z : ℝ) ^ e_prev *
                (Real.log (z : ℝ)) ^ (2 * e_prev))) * (Real.log (l : ℝ)) ^ A :=
              mul_le_mul_of_nonneg_right
                (hl_eqR ▸ mul_le_mul_of_nonneg_left hKp_bound hdn_pos.le) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      refine h1.trans_eq ?_
      rw [Real.rpow_add hz_pos, show (2 : ℝ) * (e_prev + A) = 2 * e_prev + 2 * A by ring,
        Real.rpow_add hlog_pos]; ring
    have ha_abs_le_d : (a.natAbs : ℝ) ≤ (d : ℝ) * (ν : ℝ) *
        (δ * (z : ℝ) ^ (e_prev + A) * (Real.log (z : ℝ)) ^ (2 * (e_prev + A))) := by
      have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
      have hdδ_le : (d : ℝ) * δ ≤ (d : ℝ) * (ν : ℝ) * δ := by
        calc (d : ℝ) * δ = (d : ℝ) * 1 * δ := by ring
          _ ≤ (d : ℝ) * (ν : ℝ) * δ := by gcongr
      calc (a.natAbs : ℝ) ≤ (d : ℝ) * δ := ha_lt_dδ.le
        _ ≤ (d : ℝ) * (ν : ℝ) * δ := hdδ_le
        _ ≤ _ := by simpa [mul_assoc] using
          le_mul_of_one_le_right (by positivity : 0 ≤ (d : ℝ) * (ν : ℝ) * δ) hC_ge1
    have hneg_a : -(a : ℝ) ≤ (a.natAbs : ℝ) := by
      have h2' := abs_le.mp (le_of_eq (Int.abs_eq_natAbs a))
      linarith only [show -(a.natAbs : ℝ) ≤ (a : ℝ) by simpa using (Int.cast_le (R := ℝ)).mpr h2'.1]
    have hdn_k : (d : ℝ) * (ν : ℝ) * (k : ℝ) ≤ (d : ℝ) * (ν : ℝ) *
        (C_cand * (z : ℝ) ^ (e_prev + A) * (Real.log (z : ℝ)) ^ (2 * (e_prev + A))) := by
      have hC_posR : 0 ≤ (d : ℝ) * (ν : ℝ) *
          ((z : ℝ) ^ (e_prev + A) * (Real.log (z : ℝ)) ^ (2 * (e_prev + A))) := by positivity
      have h_alg : (d : ℝ) * (ν : ℝ) * (2 * (ν : ℝ) * (m₀ : ℝ) * C_prev * (1 + δ) ^ A *
            (z : ℝ) ^ (e_prev + A) * (Real.log (z : ℝ)) ^ (2 * (e_prev + A))) +
          (d : ℝ) * (ν : ℝ) * (δ * (z : ℝ) ^ (e_prev + A) *
            (Real.log (z : ℝ)) ^ (2 * (e_prev + A))) =
          (d : ℝ) * (ν : ℝ) * ((2 * (ν : ℝ) * (m₀ : ℝ) * C_prev * (1 + δ) ^ A + δ) *
            (z : ℝ) ^ (e_prev + A) * (Real.log (z : ℝ)) ^ (2 * (e_prev + A))) := by ring
      calc (d : ℝ) * (ν : ℝ) * (k : ℝ) = (p : ℝ) - (a : ℝ) := by linarith only [hp_eqR]
        _ ≤ (l : ℝ) * (Real.log (l : ℝ)) ^ A + (a.natAbs : ℝ) := by
            linarith only [hp_lt, hneg_a]
        _ ≤ (d : ℝ) * (ν : ℝ) * ((2 * (ν : ℝ) * (m₀ : ℝ) * C_prev * (1 + δ) ^ A + δ) *
              (z : ℝ) ^ (e_prev + A) * (Real.log (z : ℝ)) ^ (2 * (e_prev + A))) := by
            linarith only [h_l_le, ha_abs_le_d, h_alg]
        _ ≤ _ := by gcongr
    have hk_le_prev := le_of_mul_le_mul_left hdn_k hdn_pos
    have hz_mono :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1 ≤ z)) he_cand
    have hl_mono := Real.rpow_le_rpow_of_exponent_le hlog1.le
      (by linarith only [he_cand] : 2 * (e_prev + A) ≤ 2 * e_cand)
    have hC_nn : 0 ≤ C_cand := by
      have h0 : 0 ≤ 2 * (ν : ℝ) * (m₀ : ℝ) * C_prev * (1 + δ) ^ A + δ := by positivity
      linarith only [h0, hδ_bound]
    have hCz_nn : 0 ≤ C_cand * (z : ℝ) ^ e_cand := by positivity
    exact hk_le_prev.trans (by dsimp [B_cand]; gcongr)
  have hk_cop_L : Nat.Coprime k (modulusL₁ A z * modulusL₂ A z) := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hne
    have hr_lt : (r : ℝ) < ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) :=
      (Nat.cast_le.mpr (Nat.le_of_dvd hk1 (hrdvd.trans (Nat.gcd_dvd_left _ _)))).trans_lt
        (hk_le_B.trans_lt hCc_lt)
    exact absurd (rpow_div_six_le_of_prime_dvd_modulusL_mul (by omega) (by linarith only [hA]) hr
      (hrdvd.trans (Nat.gcd_dvd_right _ _))) hr_lt.not_ge
  have hk_cop_all : Nat.Coprime k (m₀ * Kprev * (ν * modulusL₁ A z * modulusL₂ A z)) := by
    rw [mul_assoc ν (modulusL₁ A z) (modulusL₂ A z)]
    exact ((hk_cop_mν.coprime_dvd_right (dvd_mul_right m₀ ν)).mul_right hk_cop_Kp).mul_right
      ((hk_cop_mν.coprime_dvd_right (dvd_mul_left ν m₀)).mul_right hk_cop_L)
  have hpeq_comm : (p : ℤ) = (d : ℤ) * (k : ℤ) * (ν : ℤ) + a := by
    rw [hk_eqZ, hp_eqZ]; ring
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor hk_le_B⟩,
    hk_odd, hk_cop_all⟩, p, mem_shiftedPrimePool_iff.mpr ⟨hp_prime, d, hd, hpeq_comm⟩, hpeq_comm⟩

/-- Unified conditional pigeonhole lower bound for `shiftedPrimePool`: given a modulus sequence
`L z` with squarefree prime factors `Q z ⊆ smoothPrimeSet z (chosenShift A z)` of size
`subsetTargetCard z`, a prior multiplier sequence `Kprev z` bounded by
`C_prev * z ^ e_prev * (log z) ^ (2 * e_prev)`, and any `C_cand > 2 * ν * m₀ * C_prev`,
`e_cand ≥ e_prev + A`, eventually there exists `k ≤ C_cand * z ^ e_cand * (log z) ^ (2 * e_cand)`
odd and coprime to `m₀ * Kprev z * (ν * L₁ * L₂)` with
`|(shiftedPrimePool (L z) z k ν a)| ≥ z ^ (z * log z - (2 + ε) * z * log (log z))`. -/
theorem eventually_exists_k_card_shiftedPrimePool_ge {A : ℝ} {l₀ ν m₀ : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν) (hm₀ : 1 ≤ m₀)
    (ha : a ≠ 0) (haν : Nat.Coprime a.natAbs ν) (ha_par : a % 2 ≠ (ν : ℤ) % 2)
    (hm₀_dvd : m₀ ∣ a.natAbs) (Q : ℕ → Finset ℕ) (L : ℕ → ℕ)
    (hL_sqf : ∀ z, Squarefree (L z)) (hL_pf : ∀ z, (L z).primeFactors = Q z)
    (hQ_sub : ∀ z, Q z ⊆ smoothPrimeSet z (chosenShift A z))
    (hQ_card : ∀ᶠ z : ℕ in Filter.atTop, (Q z).card = subsetTargetCard z)
    (Kprev : ℕ → ℕ) (C_prev e_prev : ℝ) (hC_prev : 0 < C_prev) (he_prev : 0 ≤ e_prev)
    (hKprev_pos : ∀ z, 1 ≤ Kprev z) (hKprev_odd : ∀ z, Odd (Kprev z))
    (hKprev_cop : ∀ z, Nat.Coprime (Kprev z) (ν * m₀))
    (hKprev_le : ∀ᶠ z : ℕ in Filter.atTop,
      (Kprev z : ℝ) ≤ C_prev * (z : ℝ) ^ e_prev * (Real.log (z : ℝ)) ^ (2 * e_prev))
    {C_cand e_cand : ℝ} (hC_cand : 0 < C_cand)
    (hC_rel : 2 * (ν : ℝ) * (m₀ : ℝ) * C_prev < C_cand) (he_cand : e_prev + A ≤ e_cand)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      ∃ k : ℕ, 1 ≤ k ∧ Odd k ∧
        Nat.Coprime k (m₀ * Kprev z * (ν * modulusL₁ A z * modulusL₂ A z)) ∧
        (k : ℝ) ≤ C_cand * (z : ℝ) ^ e_cand * (Real.log (z : ℝ)) ^ (2 * e_cand) ∧
        (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
          (2 + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
          ((shiftedPrimePool (L z) z k ν a).card : ℝ) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ 2 * (ν : ℝ) * (m₀ : ℝ) * C_prev * (1 + t) ^ A + t) 0 :=
    ((ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id)
      (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))).const_mul _).add continuousAt_id
  obtain ⟨δ₀, hδ₀, hδ₀_le⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (Iic_mem_nhds (by simpa using hC_rel)))
  set δ : ℝ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) one_pos
  have hδ_bound : 2 * (ν : ℝ) * (m₀ : ℝ) * C_prev * (1 + δ) ^ A + δ ≤ C_cand :=
    hδ₀_le (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
               exact (min_le_left _ _).trans_lt (half_lt_self hδ₀))
  have hratio_small : Filter.Tendsto
      (fun z : ℕ ↦ (2 + ε / 4) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) +
        2 * (Real.log (z : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    have h := (tendsto_log_log_div_log_natCast.const_mul (2 + ε / 4)).add
      (tendsto_inv_log_natCast.const_mul 2)
    rwa [mul_zero, mul_zero, add_zero] at h
  have h_logl_err :=
    (log_div_mul_rpow_tendsto_zero (2 * (ν : ℝ) ^ 2 * (m₀ : ℝ) * C_prev) e_prev).add
      (tendsto_log2_ll_div_log_sq (Real.log 2) (2 * A))
  rw [add_zero] at h_logl_err
  filter_upwards [hQ_card, hKprev_le,
    eventually_subsetTargetCard_bounds (by positivity : 0 < ε / 4),
    eventually_const_mul_rpow_lt_rpow_div_six C_prev e_prev,
    eventually_const_mul_rpow_lt_rpow_div_six C_cand e_cand,
    eventually_const_mul_rpow_lt_rpow_div_six ((max a.natAbs 2 : ℕ) + 1 : ℝ) 0,
    eventually_lt_half_rpow_div_six ((l₀ : ℝ) + (a.natAbs : ℝ) / δ + 2),
    hratio_small.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    h_logl_err.eventually (Iic_mem_nhds hδ_pos),
    (tendsto_err_div_z_ll 1 (Real.log (max C_cand 1)) e_cand).eventually
      (Iic_mem_nhds (by linarith only [hε] : 0 < ε / 2)),
    Filter.eventually_ge_atTop 12]
    with z hQc hKp hW hKp_lt hCc_lt hq_gt hD_gt hrat hlogl_err hcard_err hz12
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le (by omega)
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans hlog1
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := Real.log_pos hlog1
  simp only [mul_zero, Real.rpow_zero, mul_one] at hq_gt
  set B_cand : ℝ := C_cand * (z : ℝ) ^ e_cand * (Real.log (z : ℝ)) ^ (2 * e_cand)
  let S_cand : Finset ℕ := (Finset.Icc 1 ⌊B_cand⌋₊).filter fun k ↦
    Odd k ∧ Nat.Coprime k (m₀ * Kprev z * (ν * modulusL₁ A z * modulusL₂ A z))
  have h_inj_img : ∀ d ∈ fixedOmegaDivisors (L z) z,
      ∃ k ∈ S_cand, ∃ p ∈ shiftedPrimePool (L z) z k ν a,
        (p : ℤ) = (d : ℤ) * (k : ℤ) * (ν : ℤ) + a :=
    fun d hd ↦ shiftedPrimePool_exists_k_for_d hA hHB hν hm₀ ha haν ha_par hm₀_dvd hz12
      (hL_sqf z) (hL_pf z) (hQ_sub z) hC_prev (hKprev_pos z) (hKprev_odd z) (hKprev_cop z)
      hKp hKp_lt hδ_pos (min_le_right _ _) hδ_bound (by linarith only [he_prev, hA]) he_cand
      hCc_lt hq_gt hD_gt hlogl_err hd
  choose kOf hkOf pOf hpOf hpeqOf using h_inj_img
  set W_low : ℝ := (z : ℝ) ^ (Real.log (z : ℝ) - (2 + ε / 4) * Real.log (Real.log (z : ℝ)))
  have hz_le_W : (z : ℝ) ≤ W_low := by
    have h1 : (2 + ε / 4) * Real.log (Real.log (z : ℝ)) ≤ 1 / 2 * Real.log (z : ℝ) := by
      rw [← div_le_iff₀ hlog_pos, mul_div_assoc]
      linarith only [hrat, show 0 ≤ 2 * (Real.log (z : ℝ))⁻¹ by positivity]
    have h4_le : 4 ≤ Real.log (z : ℝ) := by
      have h2_le : 2 * (Real.log (z : ℝ))⁻¹ ≤ 1 / 2 := by
        linarith only [hrat,
          show 0 ≤ (2 + ε / 4) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) by positivity]
      have : 2 ≤ (1 / 2 : ℝ) * Real.log (z : ℝ) := by
        calc (2 : ℝ) = (2 * (Real.log (z : ℝ))⁻¹) * Real.log (z : ℝ) := by
              field_simp [hlog_pos.ne']
          _ ≤ (1 / 2 : ℝ) * Real.log (z : ℝ) := by gcongr
      linarith only [this]
    have hlog_eq : Real.log W_low =
        Real.log (z : ℝ) * (Real.log (z : ℝ) - (2 + ε / 4) * Real.log (Real.log (z : ℝ))) := by
      dsimp [W_low]; rw [Real.log_rpow hz_pos]; ring
    exact (Real.log_le_log_iff hz_pos (Real.rpow_pos_of_pos hz_pos _)).mp
      ((by nlinarith only [hlog_pos, h4_le, h1] :
        Real.log (z : ℝ) ≤ Real.log (z : ℝ) *
          (Real.log (z : ℝ) - (2 + ε / 4) * Real.log (Real.log (z : ℝ)))).trans_eq hlog_eq.symm)
  have hz_le_Q : z ≤ (Q z).card := by
    have h1' : (z : ℝ) ≤ ((Q z).card : ℝ) := hz_le_W.trans (by rw [hQc]; exact hW.1)
    exact_mod_cast h1'
  have hD_card_ge : ((W_low / (z : ℝ)) ^ z : ℝ) ≤ ((fixedOmegaDivisors (L z) z).card : ℝ) := by
    rw [card_fixedOmegaDivisors (hL_sqf z), hL_pf z]
    have hWQ : W_low ≤ ((Q z).card : ℝ) := by rw [hQc]; exact hW.1
    exact (by gcongr : (W_low / (z : ℝ)) ^ z ≤ (((Q z).card : ℝ) / (z : ℝ)) ^ z).trans
      (rpow_div_le_choose hz_le_Q)
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp (by
    exact_mod_cast (one_le_pow₀ ((one_le_div hz_pos).mpr hz_le_W)).trans hD_card_ge :
      1 ≤ (fixedOmegaDivisors (L z) z).card)
  have hS_ne : S_cand.Nonempty := ⟨kOf d₀ hd₀, hkOf d₀ hd₀⟩
  have hcard_inj : (fixedOmegaDivisors (L z) z).card ≤
      ∑ k ∈ S_cand, (shiftedPrimePool (L z) z k ν a).card := by
    rw [← Finset.card_sigma]
    let phi : ℕ → Σ _k : ℕ, ℕ := fun d ↦
      if hd : d ∈ fixedOmegaDivisors (L z) z then ⟨kOf d hd, pOf d hd⟩ else ⟨0, 0⟩
    refine Finset.card_le_card_of_injOn phi (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_)
    · simp only [Finset.mem_coe] at hd; simp only [phi, hd, ↓reduceDIte]
      exact Finset.mem_sigma.mpr ⟨hkOf d hd, hpOf d hd⟩
    · simp only [Finset.mem_coe] at hd₁ hd₂
      simp only [phi, hd₁, hd₂, ↓reduceDIte, Sigma.mk.inj_iff] at heq
      rcases heq with ⟨hk_eq, hp_heq⟩
      have hp_eq : pOf d₁ hd₁ = pOf d₂ hd₂ := eq_of_heq hp_heq
      have h1 := hpeqOf d₁ hd₁; have h2 := hpeqOf d₂ hd₂; rw [hp_eq, hk_eq] at h1
      have hkν_pos : ((kOf d₂ hd₂ : ℤ) * (ν : ℤ)) ≠ 0 := by
        have : 1 ≤ kOf d₂ hd₂ := by
          rw [← hk_eq]; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hkOf d₁ hd₁)).1).1
        positivity
      exact_mod_cast mul_right_cancel₀ hkν_pos
        (by linarith only [h1, h2] : (d₁ : ℤ) * ((kOf d₂ hd₂ : ℤ) * (ν : ℤ)) =
          (d₂ : ℤ) * ((kOf d₂ hd₂ : ℤ) * (ν : ℤ)))
  obtain ⟨k_max, hk_max_mem, hk_max_ge⟩ :=
    S_cand.exists_max_image (fun k ↦ (shiftedPrimePool (L z) z k ν a).card) hS_ne
  have hsum_le : ∑ k ∈ S_cand, (shiftedPrimePool (L z) z k ν a).card ≤
      S_cand.card * (shiftedPrimePool (L z) z k_max ν a).card :=
    (Finset.sum_le_sum fun k hk ↦ hk_max_ge k hk).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hk_filt := Finset.mem_filter.mp hk_max_mem
  have hk_icc := Finset.mem_Icc.mp hk_filt.1
  have hB_pos : 0 < B_cand := by dsimp [B_cand]; positivity
  have hk_le_R : (k_max : ℝ) ≤ B_cand :=
    (Nat.cast_le.mpr hk_icc.2).trans (Nat.floor_le hB_pos.le)
  have hS_card_le : (S_cand.card : ℝ) ≤ B_cand :=
    (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by simp [Nat.card_Icc]))).trans (Nat.floor_le hB_pos.le)
  refine ⟨k_max, hk_icc.1, hk_filt.2.1, hk_filt.2.2, hk_le_R, ?_⟩
  have hpool_pos : (0 : ℝ) < ((shiftedPrimePool (L z) z k_max ν a).card : ℝ) := by
    have hD_pos : 0 < S_cand.card * (shiftedPrimePool (L z) z k_max ν a).card :=
      lt_of_lt_of_le (Finset.card_pos.mpr ⟨d₀, hd₀⟩) (hcard_inj.trans hsum_le)
    exact_mod_cast Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hD_pos; omega)
  have hprod_ge : ((W_low / (z : ℝ)) ^ z : ℝ) ≤
      B_cand * ((shiftedPrimePool (L z) z k_max ν a).card : ℝ) := by
    have h1' : ((fixedOmegaDivisors (L z) z).card : ℝ) ≤
        (S_cand.card : ℝ) * ((shiftedPrimePool (L z) z k_max ν a).card : ℝ) := by
      exact_mod_cast hcard_inj.trans hsum_le
    exact hD_card_ge.trans (h1'.trans (mul_le_mul_of_nonneg_right hS_card_le (Nat.cast_nonneg _)))
  have hlog_lhs_le : Real.log ((z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
      (2 + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ)))) + Real.log B_cand ≤
      Real.log ((W_low / (z : ℝ)) ^ z) := by
    have hnum_nn : 0 ≤ Real.log (max C_cand 1) + e_cand * Real.log (z : ℝ) +
        2 * e_cand * Real.log (Real.log (z : ℝ)) := by
      have h1 := Real.log_nonneg (le_max_right C_cand 1)
      have h2 : 0 ≤ e_cand := by linarith only [he_prev, hA, he_cand]
      positivity
    have hB_log : Real.log B_cand ≤ Real.log (max C_cand 1) + e_cand * Real.log (z : ℝ) +
        2 * e_cand * Real.log (Real.log (z : ℝ)) := by
      dsimp [B_cand]; rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul hC_cand.ne' (by positivity), Real.log_rpow hz_pos, Real.log_rpow hlog_pos]
      linarith only [Real.log_le_log hC_cand (le_max_left C_cand 1)]
    have hW_log : Real.log ((W_low / (z : ℝ)) ^ z) = (z : ℝ) * (Real.log (z : ℝ)) ^ 2 -
        (2 + ε / 4) * (z : ℝ) * Real.log (z : ℝ) * Real.log (Real.log (z : ℝ)) -
        (z : ℝ) * Real.log (z : ℝ) := by
      dsimp [W_low]; rw [Real.log_pow, Real.log_div (Real.rpow_pos_of_pos hz_pos _).ne' hz_pos.ne',
        Real.log_rpow hz_pos]; ring
    have h1 : (Real.log (max C_cand 1) + e_cand * Real.log (z : ℝ) +
        2 * e_cand * Real.log (Real.log (z : ℝ))) /
        ((z : ℝ) * Real.log (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
        (Real.log (max C_cand 1) + e_cand * Real.log (z : ℝ) +
          2 * e_cand * Real.log (Real.log (z : ℝ))) / ((z : ℝ) * Real.log (Real.log (z : ℝ))) := by
      refine div_le_div_of_nonneg_left hnum_nn (by positivity) ?_
      have h_mul := mul_le_mul_of_nonneg_left hlog1.le hz_pos.le
      rw [mul_one] at h_mul
      exact mul_le_mul_of_nonneg_right h_mul hll_pos.le
    have hmul' := mul_le_mul_of_nonneg_right ((add_le_add_right h1 _).trans hcard_err)
      (by positivity : 0 ≤ (z : ℝ) * Real.log (z : ℝ) * Real.log (Real.log (z : ℝ)))
    have halg : (1 / Real.log (Real.log (z : ℝ)) +
        (Real.log (max C_cand 1) + e_cand * Real.log (z : ℝ) +
          2 * e_cand * Real.log (Real.log (z : ℝ))) /
          ((z : ℝ) * Real.log (z : ℝ) * Real.log (Real.log (z : ℝ)))) *
        ((z : ℝ) * Real.log (z : ℝ) * Real.log (Real.log (z : ℝ))) =
        (z : ℝ) * Real.log (z : ℝ) + (Real.log (max C_cand 1) + e_cand * Real.log (z : ℝ) +
          2 * e_cand * Real.log (Real.log (z : ℝ))) := by
      field_simp [hz_pos.ne', hlog_pos.ne', hll_pos.ne']
    rw [Real.log_rpow hz_pos, hW_log]
    set T := (z : ℝ) * Real.log (z : ℝ) * Real.log (Real.log (z : ℝ))
    have hT_nn : 0 ≤ T := by positivity
    have hL_exp : Real.log (z : ℝ) *
        ((z : ℝ) * Real.log (z : ℝ) - (2 + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ))) =
        (z : ℝ) * (Real.log (z : ℝ)) ^ 2 - (2 + ε) * T := by dsimp [T]; ring
    have hW_exp : (z : ℝ) * (Real.log (z : ℝ)) ^ 2 -
        (2 + ε / 4) * (z : ℝ) * Real.log (z : ℝ) * Real.log (Real.log (z : ℝ)) -
        (z : ℝ) * Real.log (z : ℝ) =
        (z : ℝ) * (Real.log (z : ℝ)) ^ 2 - (2 + ε / 4) * T - (z : ℝ) * Real.log (z : ℝ) := by
      dsimp [T]; ring
    have h_step1 : (z : ℝ) * Real.log (z : ℝ) + Real.log B_cand ≤ ε / 2 * T := by
      linarith only [hmul', halg, hB_log]
    have h_step3 : -(2 + ε) * T + ε / 2 * T ≤ -(2 + ε / 4) * T := by
      nlinarith only [hε, hT_nn]
    linarith only [hL_exp, hW_exp, h_step1, h_step3]
  have hlog_cmp : Real.log ((z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
      (2 + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ)))) ≤
      Real.log ((shiftedPrimePool (L z) z k_max ν a).card : ℝ) := by
    have hlog_prod := Real.log_le_log (by positivity) hprod_ge
    rw [Real.log_mul hB_pos.ne' hpool_pos.ne'] at hlog_prod
    linarith only [hlog_prod, hlog_lhs_le]
  exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hz_pos _) hpool_pos).mp hlog_cmp

end Papers.arxiv_2607_02738

end
