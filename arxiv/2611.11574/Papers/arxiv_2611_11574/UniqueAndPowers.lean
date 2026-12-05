module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franco Golfieri and Victor N. Schv\"ollner,
   "On the $\Delta$-primitive squares conjecture", arXiv:2611.11574 (v1),
   https://arxiv.org/abs/2611.11574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11574.Preliminaries

import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Unique Triples and Powers in $\mathbb{N}(\Delta)$

This module formalizes Section 3 (`lem:rho-sigma` through `conj:unique`) and Section 4
(`sec:n-and-square`) of Franco Golfieri and Victor N. Schvöllner, *On the $\Delta$-primitive
squares conjecture* (`arXiv:2611.11574v1`).

## Main declarations

* `Papers.«arxiv-2611.11574».rhoK_sq_sub_three_mul_sigmaK_sq`,
  `Papers.«arxiv-2611.11574».rho_sigma_eq_iff_exists`,
  `Papers.«arxiv-2611.11574».two_mul_pellT_sub_one_eq_rhoK_sq`,
  `Papers.«arxiv-2611.11574».two_mul_pellT_add_one_eq_three_mul_sigmaK_sq`,
  `Papers.«arxiv-2611.11574».pellV_eq_rhoK_mul_sigmaK`,
  `Papers.«arxiv-2611.11574».pellN_eq_three_mul_pellT_mul_rhoK_mul_sigmaK`,
  `Papers.«arxiv-2611.11574».isDeltaTriple_pellN_sq`,
  `Papers.«arxiv-2611.11574».coprime_pellT_rhoK_sigmaK`: properties of $(\rho_k, \sigma_k)$ and
  the $\Delta$-triple $(t_k, \rho_k^2, 3\sigma_k^2)$ for $N_k^2$ (`lem:rho-sigma`).
* `Papers.«arxiv-2611.11574».isDeltaPrimitive_sq_of_no_common_prime_factor`,
  `Papers.«arxiv-2611.11574».isDeltaPrimitive_pellN_sq_of_coprime_triples`,
  `Papers.«arxiv-2611.11574».isDeltaPrimitive_pellN_sq_of_unique_triple`,
  `Papers.«arxiv-2611.11574».primeIndexPrimitiveAllConjecture_of_uniqueTriple`,
  `Papers.«arxiv-2611.11574».primeIndexPrimitiveInfiniteConjecture_of_uniqueTriple`: common-factor
  criterion (`prop:common-factor`) and conditional primitivity of $N_p^2$
  (`cor:unique-primitive`, `conj:unique`).
* `Papers.«arxiv-2611.11574».hasDeltaProperty_pow_of_sq`,
  `Papers.«arxiv-2611.11574».hasDeltaProperty_iff_forall_pow`,
  `Papers.«arxiv-2611.11574».sixty_hasDeltaProperty_and_sq`,
  `Papers.«arxiv-2611.11574».least_hasDeltaProperty_and_sq`: numbers whose powers all lie in
  $\mathbb{N}(\Delta)$.
* `Papers.«arxiv-2611.11574».dirichlet_primes_modEq`,
  `Papers.«arxiv-2611.11574».infinite_deltaPrimitive_with_sq`,
  `Papers.«arxiv-2611.11574».F1_683_spec`, `Papers.«arxiv-2611.11574».why_455_mod`,
  `Papers.«arxiv-2611.11574».isDeltaPrimitive_84_and_sq`,
  `Papers.«arxiv-2611.11574».isDeltaPrimitive_585_and_sq`: infinitely many $\Delta$-primitive
  numbers $n$ with $n^2 \in \mathbb{N}(\Delta)$ (`thm:n-and-square`, `rem:why-455`) and
  doubly-$\Delta$-primitive examples $84$ and $585$.
-/

public section

namespace Papers.arxiv_2611_11574

/-! ### The sequence $(\rho_k, \sigma_k)$ (`lem:rho-sigma`) -/

private lemma rhoSigmaPair_sq_eq (m : ℕ) :
    ((rhoSigmaPair m).1 : ℤ) ^ 2 - 3 * ((rhoSigmaPair m).2 : ℤ) ^ 2 = -2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rhoSigmaPair_succ]
    push_cast
    linear_combination ih

private lemma rhoSigmaPair_pos (m : ℕ) :
    1 ≤ (rhoSigmaPair m).1 ∧ 1 ≤ (rhoSigmaPair m).2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rhoSigmaPair_succ]
    omega

/-- `lem:rho-sigma` (part 1a): For odd $k$, $\rho_k^2 - 3 \sigma_k^2 = -2$. -/
theorem rhoK_sq_sub_three_mul_sigmaK_sq {k : ℕ} (hk : Odd k) :
    (rhoK k : ℤ) ^ 2 - 3 * (sigmaK k : ℤ) ^ 2 = -2 := by
  rcases hk with ⟨m, rfl⟩
  rw [rhoK_def, sigmaK_def, show (2 * m + 1 - 1) / 2 = m by omega]
  exact rhoSigmaPair_sq_eq m

/-- `lem:rho-sigma` (part 1b): The positive integer solutions of $\rho^2 - 3\sigma^2 = -2$ are
precisely the pairs $(\rho_k, \sigma_k)$ for odd $k$. -/
theorem rho_sigma_eq_iff_exists {ρ σ : ℕ} (hρ : 1 ≤ ρ) (hσ : 1 ≤ σ) :
    (ρ : ℤ) ^ 2 - 3 * (σ : ℤ) ^ 2 = -2 ↔
      ∃ k : ℕ, Odd k ∧ ρ = rhoK k ∧ σ = sigmaK k := by
  constructor
  · intro heq
    induction ρ using Nat.strong_induction_on generalizing σ with
    | ind ρ ih =>
      rcases eq_or_lt_of_le hσ with rfl | hσ2
      · have hρ1 : ρ = 1 := by
          have hZ : (ρ : ℤ) ^ 2 = 1 := by norm_num at heq; linarith
          nlinarith
        subst hρ1
        exact ⟨1, odd_one, rfl, rfl⟩
      · have hlt1 : 3 * σ < 2 * ρ := by
          have h1 : (2 * (ρ : ℤ)) ^ 2 - (3 * (σ : ℤ)) ^ 2 = 3 * (σ : ℤ) ^ 2 - 8 := by
            linear_combination 4 * heq
          have hσ2Z : (2 : ℤ) ≤ σ := by exact_mod_cast hσ2
          have : (3 * (σ : ℤ)) ^ 2 < (2 * (ρ : ℤ)) ^ 2 := by nlinarith
          nlinarith
        have hlt2 : ρ < 2 * σ := by
          have h2 : (2 * (σ : ℤ)) ^ 2 - (ρ : ℤ) ^ 2 = (σ : ℤ) ^ 2 + 2 := by
            linear_combination -heq
          have : (ρ : ℤ) ^ 2 < (2 * (σ : ℤ)) ^ 2 := by nlinarith
          nlinarith
        have hlt3 : 2 * ρ - 3 * σ < ρ := by
          have h3 : (3 * (σ : ℤ)) ^ 2 - (ρ : ℤ) ^ 2 = 6 * (σ : ℤ) ^ 2 + 2 := by
            linear_combination -heq
          have : (ρ : ℤ) ^ 2 < (3 * (σ : ℤ)) ^ 2 := by nlinarith
          have hlt3' : ρ < 3 * σ := by nlinarith
          omega
        let ρ' := 2 * ρ - 3 * σ
        let σ' := 2 * σ - ρ
        have hρ'1 : 1 ≤ ρ' := by omega
        have hσ'1 : 1 ≤ σ' := by omega
        have heq' : (ρ' : ℤ) ^ 2 - 3 * (σ' : ℤ) ^ 2 = -2 := by
          have hρ'Z : (ρ' : ℤ) = 2 * ρ - 3 * σ := by exact_mod_cast Int.ofNat_sub hlt1.le
          have hσ'Z : (σ' : ℤ) = 2 * σ - ρ := by exact_mod_cast Int.ofNat_sub hlt2.le
          rw [hρ'Z, hσ'Z]
          linear_combination heq
        obtain ⟨k, hk_odd, hρ'k, hσ'k⟩ := ih ρ' hlt3 hρ'1 hσ'1 heq'
        refine ⟨k + 2, hk_odd.add_even (by decide), ?_, ?_⟩
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk_odd
          have hdiv : (k + 2 - 1) / 2 = (k - 1) / 2 + 1 := by omega
          rw [rhoK_def, hdiv, rhoSigmaPair_succ, ← rhoK_def, ← sigmaK_def, ← hρ'k, ← hσ'k]
          omega
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk_odd
          have hdiv : (k + 2 - 1) / 2 = (k - 1) / 2 + 1 := by omega
          rw [sigmaK_def, hdiv, rhoSigmaPair_succ, ← rhoK_def,
            ← sigmaK_def, ← hρ'k, ← hσ'k]
          omega
  · rintro ⟨k, hk, rfl, rfl⟩
    exact rhoK_sq_sub_three_mul_sigmaK_sq hk

private lemma rhoSigmaPair_mul_eq_pell (m : ℕ) :
    (rhoSigmaPair m).1 ^ 2 + 3 * (rhoSigmaPair m).2 ^ 2 = 2 * pellU (2 * m + 1) ∧
      (rhoSigmaPair m).1 * (rhoSigmaPair m).2 = pellV (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hu : pellU (2 * (m + 1) + 1) = 7 * pellU (2 * m + 1) + 12 * pellV (2 * m + 1) := by
      have h1 : pellU (2 * m + 2) = 2 * pellU (2 * m + 1) + 3 * pellV (2 * m + 1) := pellU_succ _
      have h2 : pellV (2 * m + 2) = pellU (2 * m + 1) + 2 * pellV (2 * m + 1) := pellV_succ _
      have h3 : pellU (2 * m + 3) = 2 * pellU (2 * m + 2) + 3 * pellV (2 * m + 2) := pellU_succ _
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, h3, h1, h2]
      ring
    have hv : pellV (2 * (m + 1) + 1) = 4 * pellU (2 * m + 1) + 7 * pellV (2 * m + 1) := by
      have h1 : pellU (2 * m + 2) = 2 * pellU (2 * m + 1) + 3 * pellV (2 * m + 1) := pellU_succ _
      have h2 : pellV (2 * m + 2) = pellU (2 * m + 1) + 2 * pellV (2 * m + 1) := pellV_succ _
      have h3 : pellV (2 * m + 3) = pellU (2 * m + 2) + 2 * pellV (2 * m + 2) := pellV_succ _
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, h3, h1, h2]
      ring
    rw [rhoSigmaPair_succ, hu, hv]
    constructor
    · linear_combination 7 * ih1 + 24 * ih2
    · linear_combination 2 * ih1 + 7 * ih2

private lemma two_mul_pellT_eq_pellU {k : ℕ} (hk : Odd k) : 2 * pellT k = pellU k := by
  have heven : Even (pellU k) := (pellU_even_iff_odd k).mpr hk
  rcases heven with ⟨t, ht⟩
  rw [pellT_def, ht]
  omega

/-- `lem:rho-sigma` (part 2a): For odd $k$, $2 t_k - 1 = \rho_k^2$. -/
theorem two_mul_pellT_sub_one_eq_rhoK_sq {k : ℕ} (hk : Odd k) :
    2 * pellT k - 1 = (rhoK k) ^ 2 := by
  rcases hk with ⟨m, rfl⟩
  have hk_odd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
  have h1 := (rhoSigmaPair_mul_eq_pell m).1
  have h2 := rhoSigmaPair_sq_eq m
  have ht := two_mul_pellT_eq_pellU hk_odd
  have h4t : 4 * pellT (2 * m + 1) = (rhoK (2 * m + 1)) ^ 2 + 3 * (sigmaK (2 * m + 1)) ^ 2 := by
    rw [rhoK_def, sigmaK_def, hdiv, h1, ← ht]
    ring
  have hZ : 2 * (2 * (pellT (2 * m + 1) : ℤ) - 1) = 2 * (rhoK (2 * m + 1) : ℤ) ^ 2 := by
    have h4tZ : 4 * (pellT (2 * m + 1) : ℤ) =
        (rhoK (2 * m + 1) : ℤ) ^ 2 + 3 * (sigmaK (2 * m + 1) : ℤ) ^ 2 := by
      exact_mod_cast h4t
    have h2' : (rhoK (2 * m + 1) : ℤ) ^ 2 - 3 * (sigmaK (2 * m + 1) : ℤ) ^ 2 = -2 := by
      rw [rhoK_def, sigmaK_def, hdiv]
      exact h2
    linarith
  have ht1 : 1 ≤ 2 * pellT (2 * m + 1) := by
    have hu : 1 ≤ pellU (2 * m + 1) := pellU_pos _
    have hev : Even (pellU (2 * m + 1)) := (pellU_even_iff_odd _).mpr hk_odd
    rcases hev with ⟨t, ht'⟩
    omega
  have hZ' : ((2 * pellT (2 * m + 1) - 1 : ℕ) : ℤ) = ((rhoK (2 * m + 1) ^ 2 : ℕ) : ℤ) := by
    rw [Int.ofNat_sub ht1]
    push_cast
    linarith
  exact_mod_cast hZ'

/-- `lem:rho-sigma` (part 2b): For odd $k$, $2 t_k + 1 = 3 \sigma_k^2$. -/
theorem two_mul_pellT_add_one_eq_three_mul_sigmaK_sq {k : ℕ} (hk : Odd k) :
    2 * pellT k + 1 = 3 * (sigmaK k) ^ 2 := by
  have h1 : 2 * pellT k - 1 = (rhoK k) ^ 2 := two_mul_pellT_sub_one_eq_rhoK_sq hk
  have h2 := rhoK_sq_sub_three_mul_sigmaK_sq hk
  have ht1 : 1 ≤ 2 * pellT k := by
    have hu : 1 ≤ pellU k := pellU_pos k
    have ht := two_mul_pellT_eq_pellU hk
    omega
  have hZ : ((2 * pellT k + 1 : ℕ) : ℤ) = ((3 * (sigmaK k) ^ 2 : ℕ) : ℤ) := by
    have h1Z : ((2 * pellT k - 1 : ℕ) : ℤ) = ((rhoK k ^ 2 : ℕ) : ℤ) := by exact_mod_cast h1
    rw [Int.ofNat_sub ht1] at h1Z
    push_cast at h1Z ⊢
    linarith
  exact_mod_cast hZ

/-- `lem:rho-sigma` (part 2c): For odd $k$, $v_k = \rho_k \sigma_k$. -/
theorem pellV_eq_rhoK_mul_sigmaK {k : ℕ} (hk : Odd k) :
    pellV k = rhoK k * sigmaK k := by
  rcases hk with ⟨m, rfl⟩
  have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
  rw [rhoK_def, sigmaK_def, hdiv]
  exact (rhoSigmaPair_mul_eq_pell m).2.symm

/-- `lem:rho-sigma` (part 2d): For odd $k$, $N_k = 3 t_k \rho_k \sigma_k$. -/
theorem pellN_eq_three_mul_pellT_mul_rhoK_mul_sigmaK {k : ℕ} (hk : Odd k) :
    pellN k = 3 * pellT k * rhoK k * sigmaK k := by
  rw [pellN_def, pellV_eq_rhoK_mul_sigmaK hk]
  ring

/-- `lem:rho-sigma` (part 2e): For odd $k \ge 3$, $(t_k, \rho_k^2, 3\sigma_k^2)$ is a
$\Delta$-triple for $N_k^2$. -/
theorem isDeltaTriple_pellN_sq {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) :
    IsDeltaTriple ((pellN k) ^ 2) (pellT k) ((rhoK k) ^ 2) (3 * (sigmaK k) ^ 2) := by
  have hu3 : 26 ≤ pellU k := by
    have h26 : pellU 3 = 26 := rfl
    rw [← h26]
    exact pellU_strictMono.monotone hk3
  have ht2 : 2 ≤ pellT k := by
    have := two_mul_pellT_eq_pellU hk
    omega
  have htri := isDeltaTriple_n1 ht2
  have hn1 : n1 (pellT k) = (pellN k) ^ 2 := by
    rw [n1_eq_sq_of_pellU (two_mul_pellT_eq_pellU hk), pellN_def]
  rw [hn1, two_mul_pellT_sub_one_eq_rhoK_sq hk,
    two_mul_pellT_add_one_eq_three_mul_sigmaK_sq hk] at htri
  exact htri

/-- `lem:rho-sigma` (part 3): For odd $k$, $t_k, \rho_k, \sigma_k$ are pairwise coprime,
$3 \nmid t_k$, $3 \nmid \rho_k$, and if $3 \nmid k$ then $3 \nmid \sigma_k$. -/
theorem coprime_pellT_rhoK_sigmaK {k : ℕ} (hk : Odd k) :
    (pellT k).Coprime (rhoK k) ∧ (pellT k).Coprime (sigmaK k) ∧
      (rhoK k).Coprime (sigmaK k) ∧ ¬ 3 ∣ pellT k ∧ ¬ 3 ∣ rhoK k ∧
        (¬ 3 ∣ k → ¬ 3 ∣ sigmaK k) := by
  have h1 := two_mul_pellT_sub_one_eq_rhoK_sq hk
  have h2 := two_mul_pellT_add_one_eq_three_mul_sigmaK_sq hk
  have ht1 : 1 ≤ 2 * pellT k := by
    have := pellU_pos k
    have := two_mul_pellT_eq_pellU hk
    omega
  have h1' : 2 * pellT k = (rhoK k) ^ 2 + 1 := by omega
  have htr : (pellT k).Coprime (rhoK k) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd (pellT k) (rhoK k) ∣ 2 * pellT k :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
    have hd2 : Nat.gcd (pellT k) (rhoK k) ∣ (rhoK k) ^ 2 :=
      dvd_pow (Nat.gcd_dvd_right _ _) two_ne_zero
    have hd : Nat.gcd (pellT k) (rhoK k) ∣ 1 := by
      rw [h1'] at hd1
      exact (Nat.dvd_add_right hd2).mp hd1
    exact Nat.dvd_one.mp hd
  have hts : (pellT k).Coprime (sigmaK k) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd (pellT k) (sigmaK k) ∣ 2 * pellT k :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
    have hd2 : Nat.gcd (pellT k) (sigmaK k) ∣ 3 * (sigmaK k) ^ 2 :=
      dvd_mul_of_dvd_right (dvd_pow (Nat.gcd_dvd_right _ _) two_ne_zero) 3
    have hd : Nat.gcd (pellT k) (sigmaK k) ∣ 1 := by
      rw [← h2] at hd2
      exact (Nat.dvd_add_right hd1).mp hd2
    exact Nat.dvd_one.mp hd
  have hrho_odd : Odd (rhoK k) := by
    have hsq_odd : Odd ((rhoK k) ^ 2) := ⟨pellT k - 1, by omega⟩
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    exact Nat.not_odd_iff_even.mpr (hev.pow_of_ne_zero two_ne_zero) hsq_odd
  have hrs : (rhoK k).Coprime (sigmaK k) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdiff : (rhoK k) ^ 2 + 2 = 3 * (sigmaK k) ^ 2 := by omega
    have hd1 : Nat.gcd (rhoK k) (sigmaK k) ∣ (rhoK k) ^ 2 :=
      dvd_pow (Nat.gcd_dvd_left _ _) two_ne_zero
    have hd2 : Nat.gcd (rhoK k) (sigmaK k) ∣ 3 * (sigmaK k) ^ 2 :=
      dvd_mul_of_dvd_right (dvd_pow (Nat.gcd_dvd_right _ _) two_ne_zero) 3
    have hd : Nat.gcd (rhoK k) (sigmaK k) ∣ 2 := by
      rw [← hdiff] at hd2
      exact (Nat.dvd_add_right hd1).mp hd2
    have hodd_g : Odd (Nat.gcd (rhoK k) (sigmaK k)) :=
      hrho_odd.of_dvd_nat (Nat.gcd_dvd_left _ _)
    have hle := Nat.le_of_dvd (by decide) hd
    have hne2 : Nat.gcd (rhoK k) (sigmaK k) ≠ 2 := by
      intro h2g
      rw [h2g] at hodd_g
      exact Nat.not_odd_iff_even.mpr even_two hodd_g
    have hpos : 0 < Nat.gcd (rhoK k) (sigmaK k) :=
      Nat.gcd_pos_of_pos_left _ (by
        rw [rhoK_def]
        exact (rhoSigmaPair_pos _).1)
    omega
  have h3t : ¬ 3 ∣ pellT k := by
    intro h3
    have hd1 : 3 ∣ 2 * pellT k := dvd_mul_of_dvd_right h3 2
    have hd2 : 3 ∣ 2 * pellT k + 1 := by
      rw [h2]
      exact dvd_mul_right 3 _
    have : 3 ∣ 1 := (Nat.dvd_add_right hd1).mp hd2
    omega
  have h3r : ¬ 3 ∣ rhoK k := by
    intro h3
    have hdiff : (rhoK k) ^ 2 + 2 = 3 * (sigmaK k) ^ 2 := by omega
    have hd1 : 3 ∣ (rhoK k) ^ 2 := dvd_pow h3 two_ne_zero
    have hd2 : 3 ∣ (rhoK k) ^ 2 + 2 := by
      rw [hdiff]
      exact dvd_mul_right 3 _
    have : 3 ∣ 2 := (Nat.dvd_add_right hd1).mp hd2
    omega
  have h3s : ¬ 3 ∣ k → ¬ 3 ∣ sigmaK k := by
    intro h3k h3sig
    have hcop_k3 : Nat.gcd k 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3k).symm.gcd_eq_one
    have hgcd : Nat.gcd (pellV k) (pellV 3) = 1 := by
      rw [gcd_pellV, hcop_k3]
      rfl
    have h3v3 : 3 ∣ pellV 3 := by decide
    have h3vk : 3 ∣ pellV k := by
      rw [pellV_eq_rhoK_mul_sigmaK hk]
      exact dvd_mul_of_dvd_right h3sig _
    have h3g : 3 ∣ Nat.gcd (pellV k) (pellV 3) := Nat.dvd_gcd h3vk h3v3
    rw [hgcd] at h3g
    omega
  exact ⟨htr, hts, hrs, h3t, h3r, h3s⟩

/-! ### Common-factor primitivity criterion (`prop:common-factor`, `cor:unique-primitive`) -/

private lemma exists_prime_dvd_hasDeltaProperty_div_sq {N : ℕ}
    (hN2 : HasDeltaProperty (N ^ 2)) (hnot : ¬ IsDeltaPrimitive (N ^ 2)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ HasDeltaProperty ((N / q) ^ 2) := by
  rw [isDeltaPrimitive_def] at hnot
  have hex : ∃ α m : ℕ,
      2 ≤ α ∧ 2 ≤ m ∧ N ^ 2 = α ^ 2 * m ∧ HasDeltaProperty m := by
    by_contra hnone
    exact hnot ⟨hN2, hnone⟩
  rcases hex with ⟨α, m, hα, hm2, heq, hm⟩
  have hα_dvd : α ∣ N := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨m, heq⟩
  rcases hα_dvd with ⟨d, hd⟩
  have hm_eq : m = d ^ 2 := by
    have hmul : α ^ 2 * m = α ^ 2 * d ^ 2 := by
      rw [← heq, hd]
      ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) 2) hmul
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : α ≠ 1)
  rcases hq_dvd with ⟨β, rfl⟩
  have hβ : 1 ≤ β := by
    by_contra hlt
    have : β = 0 := by omega
    subst this
    omega
  have hq_dvd_N : q ∣ N := ⟨β * d, by rw [hd]; ring⟩
  have hdiv_eq : N / q = β * d := by
    rw [hd, show q * β * d = q * (β * d) by ring]
    exact Nat.mul_div_cancel_left (β * d) hq_prime.pos
  refine ⟨q, hq_prime, hq_dvd_N, ?_⟩
  rw [hdiv_eq, show (β * d) ^ 2 = β ^ 2 * d ^ 2 by ring, ← hm_eq]
  exact hm.mul_sq hβ

/-- `prop:common-factor`: Let $N \in \mathcal{S}$. If no $\Delta$-triple for $N^2$ has its
three components divisible by a common prime factor of $N$, then $N^2$ is $\Delta$-primitive. -/
theorem isDeltaPrimitive_sq_of_no_common_prime_factor {N : ℕ} (hN : N ∈ deltaSquareSet)
    (h : ∀ q : ℕ, q.Prime → q ∣ N →
      ¬ ∃ x y z : ℕ, IsDeltaTriple (N ^ 2) x y z ∧ q ∣ x ∧ q ∣ y ∧ q ∣ z) :
    IsDeltaPrimitive (N ^ 2) := by
  rw [mem_deltaSquareSet_iff] at hN
  by_contra hnot
  obtain ⟨q, hq_prime, hq_dvd, hNq⟩ :=
    exists_prime_dvd_hasDeltaProperty_div_sq hN.2 hnot
  obtain ⟨x', y', z', htri⟩ := hasDeltaProperty_iff_exists_isDeltaTriple.mp hNq
  rw [isDeltaTriple_def] at htri
  rcases htri with ⟨hx', hxy', hyz', hz2', hx'd, hy'd, hz'd, heq'⟩
  have hN_eq : N = q * (N / q) := (Nat.mul_div_cancel' hq_dvd).symm
  have hN2_eq : N ^ 2 = q ^ 2 * (N / q) ^ 2 := by
    conv_lhs => rw [hN_eq]
    ring
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hdiv : ∀ d : ℕ, 1 ≤ d → d ∣ (N / q) ^ 2 →
      N ^ 2 / (q * d) = q * ((N / q) ^ 2 / d) := by
    intro d hd ⟨r, hr⟩
    have hr' : (N / q) ^ 2 / d = r := by
      rw [hr]
      exact Nat.mul_div_cancel_left r (by omega)
    rw [hr', hN2_eq, hr, show q ^ 2 * (d * r) = (q * d) * (q * r) by ring]
    exact Nat.mul_div_cancel_left (q * r) (by positivity)
  have hx'_le : x' ≤ (N / q) ^ 2 / x' := by
    rcases hx'd with ⟨r, hr⟩
    have hr' : (N / q) ^ 2 / x' = r := by rw [hr]; exact Nat.mul_div_cancel_left r (by omega)
    have hx'2 : x' ^ 2 < (N / q) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hz2'
    nlinarith
  have hy'_le : y' ≤ (N / q) ^ 2 / y' := by
    rcases hy'd with ⟨r, hr⟩
    have hr' : (N / q) ^ 2 / y' = r := by rw [hr]; exact Nat.mul_div_cancel_left r (by omega)
    have hy'2 : y' ^ 2 < (N / q) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left hyz' 2) hz2'
    nlinarith
  have hz'_le : z' ≤ (N / q) ^ 2 / z' := by
    rcases hz'd with ⟨r, hr⟩
    have hr' : (N / q) ^ 2 / z' = r := by rw [hr]; exact Nat.mul_div_cancel_left r (by omega)
    nlinarith
  refine h q hq_prime hq_dvd ⟨q * x', q * y', q * z', ?_,
    dvd_mul_right q x', dvd_mul_right q y', dvd_mul_right q z'⟩
  rw [isDeltaTriple_def]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, ?_, ?_, ?_, ?_⟩
  · calc (q * z') ^ 2 = q ^ 2 * z' ^ 2 := by ring
      _ < q ^ 2 * (N / q) ^ 2 := Nat.mul_lt_mul_of_pos_left hz2' (by positivity)
      _ = N ^ 2 := hN2_eq.symm
  · rcases hx'd with ⟨r, hr⟩
    exact ⟨q * r, by rw [hN2_eq, hr]; ring⟩
  · rcases hy'd with ⟨r, hr⟩
    exact ⟨q * r, by rw [hN2_eq, hr]; ring⟩
  · rcases hz'd with ⟨r, hr⟩
    exact ⟨q * r, by rw [hN2_eq, hr]; ring⟩
  · rw [hdiv x' (by omega) hx'd, hdiv y' (by omega) hy'd, hdiv z' (by omega) hz'd,
      ← Nat.mul_sub, ← Nat.mul_sub, ← Nat.mul_sub, ← Nat.mul_add, heq']

/-- `cor:unique-primitive` (part 1): For odd $k \ge 3$, if every $\Delta$-triple for $N_k^2$ has
coprime components, then $N_k^2$ is $\Delta$-primitive. -/
theorem isDeltaPrimitive_pellN_sq_of_coprime_triples {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    (h : ∀ x y z : ℕ, IsDeltaTriple ((pellN k) ^ 2) x y z → Nat.gcd x (Nat.gcd y z) = 1) :
    IsDeltaPrimitive ((pellN k) ^ 2) := by
  have hk1 : 1 ≤ k := by omega
  have hN1 : 1 ≤ pellN k := by
    have hu3 : 26 ≤ pellU k := by
      have h26 : pellU 3 = 26 := rfl
      rw [← h26]
      exact pellU_strictMono.monotone hk3
    have ht1 : 1 ≤ pellT k := by
      have := two_mul_pellT_eq_pellU hk
      omega
    have hv1 : 1 ≤ pellV k := pellV_pos hk1
    rw [pellN_def]
    nlinarith
  have hmem : pellN k ∈ deltaSquareSet := by
    rw [mem_deltaSquareSet_iff]
    exact ⟨hN1, HasDeltaProperty.of_isDeltaTriple (isDeltaTriple_pellN_sq hk hk3)⟩
  refine isDeltaPrimitive_sq_of_no_common_prime_factor hmem ?_
  rintro q hq _ ⟨x, y, z, htri, hqx, hqy, hqz⟩
  have hgcd : q ∣ Nat.gcd x (Nat.gcd y z) := Nat.dvd_gcd hqx (Nat.dvd_gcd hqy hqz)
  rw [h x y z htri] at hgcd
  exact hq.not_dvd_one hgcd

/-- `cor:unique-primitive` (part 2): For odd $k \ge 3$, if $(t_k, \rho_k^2, 3\sigma_k^2)$ is the
only $\Delta$-triple for $N_k^2$, then $N_k^2$ is $\Delta$-primitive. -/
theorem isDeltaPrimitive_pellN_sq_of_unique_triple {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    (h : ∀ x y z : ℕ, IsDeltaTriple ((pellN k) ^ 2) x y z →
      (x, y, z) = (pellT k, (rhoK k) ^ 2, 3 * (sigmaK k) ^ 2)) :
    IsDeltaPrimitive ((pellN k) ^ 2) := by
  refine isDeltaPrimitive_pellN_sq_of_coprime_triples hk hk3 ?_
  intro x y z htri
  have heq := h x y z htri
  injection heq with hx heq'
  injection heq' with hy hz
  subst hx hy hz
  have hcop : (pellT k).Coprime ((rhoK k) ^ 2) :=
    (coprime_pellT_rhoK_sigmaK hk).1.pow_right 2
  rw [← Nat.gcd_assoc, hcop.gcd_eq_one, Nat.gcd_one_left]

/-- `conj:unique` implies the universal part of `prob:prime-index`. -/
theorem primeIndexPrimitiveAllConjecture_of_uniqueTriple :
    UniqueTriplePrimeIndexConjecture → PrimeIndexPrimitiveAllConjecture := by
  rw [uniqueTriplePrimeIndexConjecture_def, primeIndexPrimitiveAllConjecture_def]
  intro h p hp_prime hp_odd
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hne2 : p ≠ 2 := fun h2 ↦ by
    rw [h2] at hp_odd
    exact Nat.not_odd_iff_even.mpr even_two hp_odd
  exact isDeltaPrimitive_pellN_sq_of_unique_triple hp_odd (by omega) (h p hp_prime hp_odd)

/-- `conj:unique` implies the infinitude part of `prob:prime-index`. -/
theorem primeIndexPrimitiveInfiniteConjecture_of_uniqueTriple :
    UniqueTriplePrimeIndexConjecture → PrimeIndexPrimitiveInfiniteConjecture := by
  intro h
  have hall := primeIndexPrimitiveAllConjecture_of_uniqueTriple h
  rw [primeIndexPrimitiveAllConjecture_def] at hall
  rw [primeIndexPrimitiveInfiniteConjecture_def]
  refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n + 3)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  exact ⟨p, ⟨hp, hp_odd, hall p hp hp_odd⟩, by omega⟩

/-! ### Numbers whose powers all lie in $\mathbb{N}(\Delta)$ (`sec:n-and-square`) -/

/-- If $n \in \mathbb{N}(\Delta)$ and $n^2 \in \mathbb{N}(\Delta)$, then $n^k \in
\mathbb{N}(\Delta)$ for all $k \ge 1$. -/
theorem hasDeltaProperty_pow_of_sq {n : ℕ} (hn : HasDeltaProperty n)
    (hn2 : HasDeltaProperty (n ^ 2)) {k : ℕ} (hk : 1 ≤ k) :
    HasDeltaProperty (n ^ k) := by
  have hn1 : 1 ≤ n := (hasDeltaProperty_def n).mp hn |>.1
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hj : 1 ≤ j := by omega
    have hj' : j + j = 2 * (j - 1) + 2 := by omega
    rw [hj', pow_add, pow_mul']
    exact hn2.mul_sq (one_le_pow₀ hn1)
  · rw [pow_add, pow_one, pow_mul']
    exact hn.mul_sq (one_le_pow₀ hn1)

/-- $n$ and $n^2$ lie in $\mathbb{N}(\Delta)$ if and only if $n^k \in \mathbb{N}(\Delta)$ for
every $k \ge 1$. -/
theorem hasDeltaProperty_iff_forall_pow {n : ℕ} :
    (HasDeltaProperty n ∧ HasDeltaProperty (n ^ 2)) ↔
      ∀ k : ℕ, 1 ≤ k → HasDeltaProperty (n ^ k) := by
  constructor
  · rintro ⟨hn, hn2⟩ k hk
    exact hasDeltaProperty_pow_of_sq hn hn2 hk
  · intro h
    refine ⟨?_, h 2 (by decide)⟩
    have h1 := h 1 le_rfl
    rwa [pow_one] at h1

/-- $60 \in \mathbb{N}(\Delta)$ and $60^2 \in \mathbb{N}(\Delta)$, via the $\Delta$-triples
$(2, 3, 4)$ and $(18, 20, 50)$. -/
theorem sixty_hasDeltaProperty_and_sq : HasDeltaProperty 60 ∧ HasDeltaProperty (60 ^ 2) := by
  refine ⟨HasDeltaProperty.of_isDeltaTriple (x := 2) (y := 3) (z := 4) ?_,
    HasDeltaProperty.of_isDeltaTriple (x := 18) (y := 20) (z := 50) ?_⟩
  · rw [isDeltaTriple_def]; decide
  · rw [isDeltaTriple_def]; decide

private def smallDivsBound (n b : ℕ) : List ℕ :=
  (List.range b).filter fun d ↦ 1 < d && d ^ 2 < n && n % d == 0

private lemma mem_smallDivsBound_iff {n b d : ℕ} :
    d ∈ smallDivsBound n b ↔ d < b ∧ 1 < d ∧ d ^ 2 < n ∧ d ∣ n := by
  simp only [smallDivsBound, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
  tauto

private def hasDeltaBound (n b : ℕ) : Bool :=
  let ds := smallDivsBound n b
  ds.any fun z ↦
    ds.any fun y ↦
      y ≤ z && ds.any fun x ↦
        x < y && n / x - x == (n / y - y) + (n / z - z)

private lemma hasDeltaBound_eq_true_of_hasDeltaProperty {n b : ℕ} (hb : n ≤ b ^ 2)
    (hn : HasDeltaProperty n) : hasDeltaBound n b = true := by
  rw [hasDeltaProperty_iff_exists_isDeltaTriple] at hn
  rcases hn with ⟨x, y, z, htri⟩
  rw [isDeltaTriple_def] at htri
  rcases htri with ⟨hx1, hxy, hyz, hz2, hxn, hyn, hzn, heq⟩
  have hz_lt_b : z < b := by
    by_contra hle
    push Not at hle
    have : b ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hx2 : x ^ 2 < n := lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hz2
  have hy2 : y ^ 2 < n := lt_of_le_of_lt (Nat.pow_le_pow_left hyz 2) hz2
  simp only [hasDeltaBound, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    mem_smallDivsBound_iff]
  exact ⟨z, ⟨hz_lt_b, by omega, hz2, hzn⟩, y, ⟨by omega, by omega, hy2, hyn⟩, hyz,
    x, ⟨by omega, hx1, hx2, hxn⟩, hxy, heq⟩

private lemma not_hasDeltaProperty_of_hasDeltaBound_eq_false {n b : ℕ} (hb : n ≤ b ^ 2)
    (h : hasDeltaBound n b = false) : ¬ HasDeltaProperty n := by
  intro hn
  have := hasDeltaBound_eq_true_of_hasDeltaProperty hb hn
  rw [h] at this
  contradiction

/-- $60$ is the least positive integer $n$ such that $n, n^2 \in \mathbb{N}(\Delta)$. -/
theorem least_hasDeltaProperty_and_sq :
    ∀ n : ℕ, HasDeltaProperty n → HasDeltaProperty (n ^ 2) → 60 ≤ n := by
  intro n hn hn2
  by_contra hlt
  push Not at hlt
  have hcheck : (List.range 60).all
      (fun m ↦ !(hasDeltaBound m 8 && hasDeltaBound (m ^ 2) 60)) = true := by
    decide
  rw [List.all_eq_true] at hcheck
  have hm := hcheck n (List.mem_range.mpr hlt)
  have hm1 : hasDeltaBound n 8 = true :=
    hasDeltaBound_eq_true_of_hasDeltaProperty (by nlinarith) hn
  have hm2 : hasDeltaBound (n ^ 2) 60 = true :=
    hasDeltaBound_eq_true_of_hasDeltaProperty (by nlinarith) hn2
  rw [hm1, hm2] at hm
  simp at hm

/-! ### Infinitely many $\Delta$-primitive $n$ with $n^2 \in \mathbb{N}(\Delta)$
(`tool:dirichlet`, `thm:n-and-square`, `rem:why-455`) -/

/-- `tool:dirichlet`: If $a$ and $q$ are coprime positive integers, there are infinitely many
primes $p \equiv a \pmod q$. -/
theorem dirichlet_primes_modEq {a q : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q) :
    Set.Infinite {p : ℕ | p.Prime ∧ p ≡ a [MOD q]} :=
  Nat.infinite_setOfPred_prime_and_modEq (by omega) hcop

private lemma isDeltaTriple_455_sq : IsDeltaTriple (455 ^ 2) 49 65 169 := by
  rw [isDeltaTriple_def]
  decide

private lemma four_five_five_mem_deltaSquareSet : 455 ∈ deltaSquareSet := by
  rw [mem_deltaSquareSet_iff]
  exact ⟨by decide, HasDeltaProperty.of_isDeltaTriple isDeltaTriple_455_sq⟩

private lemma not_sq_dvd_F1_of_mod {p : ℕ} (hmod : p ≡ 228 [MOD 455 ^ 2]) :
    ∀ ℓ : ℕ, ℓ ∈ ([5, 7, 13] : List ℕ) → ℓ ∣ F1 p ∧ ¬ ℓ ^ 2 ∣ F1 p := by
  have hp_mod : p % 455 ^ 2 = 228 := hmod
  let j := p / 455 ^ 2
  have hp_eq : p = 455 ^ 2 * j + 228 := by
    have := Nat.div_add_mod p (455 ^ 2)
    omega
  have hp2 : 2 ≤ p := by omega
  have h2p1 : 2 * p - 1 = 455 * (1 + 910 * j) := by omega
  have h3p2 : 3 * p - 2 = 3 * 455 ^ 2 * j + 682 := by omega
  intro ℓ hℓ
  have hℓ_prime : ℓ.Prime := by
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · exact by decide
    · rcases List.mem_cons.mp hℓ' with rfl | hℓ''
      · exact by decide
      · rcases List.mem_singleton.mp hℓ'' with rfl
        exact by decide
  have hℓ_dvd_455 : ℓ ∣ 455 := by
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · exact ⟨91, rfl⟩
    · rcases List.mem_cons.mp hℓ' with rfl | hℓ''
      · exact ⟨65, rfl⟩
      · rcases List.mem_singleton.mp hℓ'' with rfl
        exact ⟨35, rfl⟩
  have hℓ_dvd_2p1 : ℓ ∣ 2 * p - 1 := by
    rw [h2p1]
    exact dvd_mul_of_dvd_left hℓ_dvd_455 _
  have hℓ_dvd_F1 : ℓ ∣ F1 p := by
    rw [F1_apply]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓ_dvd_2p1 p) _
  have hℓ_not_sq_2p1 : ¬ ℓ ^ 2 ∣ 2 * p - 1 := by
    intro hsq
    have hrem : ¬ ℓ ∣ 1 + 910 * j := by
      have hℓ_dvd_910 : ℓ ∣ 910 := dvd_trans hℓ_dvd_455 ⟨2, rfl⟩
      intro hd
      have h1 : ℓ ∣ 1 := (Nat.dvd_add_left (dvd_mul_of_dvd_left hℓ_dvd_910 j)).mp hd
      exact hℓ_prime.not_dvd_one h1
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · have : 5 ^ 2 ∣ 5 * (7 * 13 * (1 + 910 * j)) := by
        rwa [h2p1, show 455 * (1 + 910 * j) = 5 * (7 * 13 * (1 + 910 * j)) by ring] at hsq
      have h5 : 5 ∣ 7 * 13 * (1 + 910 * j) := by
        rw [sq] at this
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp this
      rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h5 with h713 | hrem'
      · norm_num at h713
      · exact hrem hrem'
    · rcases List.mem_cons.mp hℓ' with rfl | hℓ''
      · have : 7 ^ 2 ∣ 7 * (5 * 13 * (1 + 910 * j)) := by
          rwa [h2p1, show 455 * (1 + 910 * j) = 7 * (5 * 13 * (1 + 910 * j)) by ring] at hsq
        have h7 : 7 ∣ 5 * 13 * (1 + 910 * j) := by
          rw [sq] at this
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 7)).mp this
        rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 7)).mp h7 with h513 | hrem'
        · norm_num at h513
        · exact hrem hrem'
      · rcases List.mem_singleton.mp hℓ'' with rfl
        have : 13 ^ 2 ∣ 13 * (5 * 7 * (1 + 910 * j)) := by
          rwa [h2p1, show 455 * (1 + 910 * j) = 13 * (5 * 7 * (1 + 910 * j)) by ring] at hsq
        have h13 : 13 ∣ 5 * 7 * (1 + 910 * j) := by
          rw [sq] at this
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 13)).mp this
        rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 13)).mp h13 with h57 | hrem'
        · norm_num at h57
        · exact hrem hrem'
  have hℓ_not_p : ¬ ℓ ∣ p := by
    intro hd
    have h455_2 : ℓ ∣ 455 ^ 2 := dvd_pow hℓ_dvd_455 two_ne_zero
    have h228 : ℓ ∣ 228 := by
      rw [hp_eq] at hd
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h455_2 j)).mp hd
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · norm_num at h228
    · rcases List.mem_cons.mp hℓ' with rfl | hℓ''
      · norm_num at h228
      · rcases List.mem_singleton.mp hℓ'' with rfl
        norm_num at h228
  have hℓ_not_3p2 : ¬ ℓ ∣ 3 * p - 2 := by
    intro hd
    have h455_2 : ℓ ∣ 3 * 455 ^ 2 * j :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hℓ_dvd_455 two_ne_zero) 3) j
    have h682 : ℓ ∣ 682 := by
      rw [h3p2] at hd
      exact (Nat.dvd_add_right h455_2).mp hd
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · norm_num at h682
    · rcases List.mem_cons.mp hℓ' with rfl | hℓ''
      · norm_num at h682
      · rcases List.mem_singleton.mp hℓ'' with rfl
        norm_num at h682
  refine ⟨hℓ_dvd_F1, fun hsq ↦ ?_⟩
  rw [F1_apply] at hsq
  have hsq' : ℓ ^ 2 ∣ (2 * p - 1) * (p * (3 * p - 2)) := by
    rwa [show p * (2 * p - 1) * (3 * p - 2) = (2 * p - 1) * (p * (3 * p - 2)) by ring] at hsq
  have hcop : Nat.Coprime (ℓ ^ 2) (p * (3 * p - 2)) := by
    have hp_cop : ℓ.Coprime p := hℓ_prime.coprime_iff_not_dvd.mpr hℓ_not_p
    have h3_cop : ℓ.Coprime (3 * p - 2) := hℓ_prime.coprime_iff_not_dvd.mpr hℓ_not_3p2
    exact (hp_cop.mul_right h3_cop).pow_left 2
  exact hℓ_not_sq_2p1 (hcop.dvd_of_dvd_mul_right hsq')

/-- `thm:n-and-square`: There are infinitely many $\Delta$-primitive numbers $n$ such that
$n^2 \in \mathbb{N}(\Delta)$. -/
theorem infinite_deltaPrimitive_with_sq :
    Set.Infinite {n : ℕ | IsDeltaPrimitive n ∧ HasDeltaProperty (n ^ 2)} := by
  have hdir := dirichlet_primes_modEq (a := 228) (q := 455 ^ 2) (by decide) (by decide)
  refine Set.infinite_of_forall_exists_gt fun B ↦ ?_
  obtain ⟨p, ⟨hp_prime, hp_mod⟩, hBp⟩ := hdir.exists_gt (B + 228)
  have hp_eq : p = 455 ^ 2 * (p / 455 ^ 2) + 228 := by
    have h1 := Nat.div_add_mod p (455 ^ 2)
    have h2 : p % 455 ^ 2 = 228 := hp_mod
    omega
  have hp2 : 2 ≤ p := by omega
  have hF1 : HasDeltaProperty (F1 p) := hasDeltaProperty_F1 hp2
  obtain ⟨α, m, hα1, hF1_eq, hm_prim⟩ :
      ∃ α m : ℕ, 1 ≤ α ∧ F1 p = α ^ 2 * m ∧ IsDeltaPrimitive m := by
    rcases exists_isDeltaPrimitive_mul_sq hF1 with hprim | ⟨α, m, hα2, heq, hm⟩
    · exact ⟨1, F1 p, le_rfl, by ring, hprim⟩
    · exact ⟨α, m, by omega, heq, hm⟩
  have hm_dvd_of : ∀ q : ℕ, q.Prime → q ∣ F1 p → ¬ q ^ 2 ∣ F1 p → q ∣ m := by
    intro q hq hqd hqnsq
    have hq_not_α : ¬ q ∣ α := fun hqα ↦ by
      have : q ^ 2 ∣ F1 p := by
        rw [hF1_eq]
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hqα 2) m
      exact hqnsq this
    have hq_cop : q.Coprime (α ^ 2) := (hq.coprime_iff_not_dvd.mpr hq_not_α).pow_right 2
    rw [hF1_eq] at hqd
    exact hq_cop.dvd_of_dvd_mul_left hqd
  have h5713 := not_sq_dvd_F1_of_mod hp_mod
  have h5m : 5 ∣ m := hm_dvd_of 5 (by decide) (h5713 5 (by simp)).1 (h5713 5 (by simp)).2
  have h7m : 7 ∣ m := hm_dvd_of 7 (by decide) (h5713 7 (by simp)).1 (h5713 7 (by simp)).2
  have h13m : 13 ∣ m := hm_dvd_of 13 (by decide) (h5713 13 (by simp)).1 (h5713 13 (by simp)).2
  have h455_m : 455 ∣ m := by
    have h35 : 35 ∣ m := (by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5m h7m
    have h455' : 35 * 13 ∣ m := (by decide : Nat.Coprime 35 13).mul_dvd_of_dvd_of_dvd h35 h13m
    simpa using h455'
  have hp_not_2p1 : ¬ p ∣ 2 * p - 1 := by
    intro hd
    have hd' : p ∣ 2 * p - (2 * p - 1) := Nat.dvd_sub (dvd_mul_left p 2) hd
    have h1 : 2 * p - (2 * p - 1) = 1 := by omega
    rw [h1] at hd'
    exact hp_prime.not_dvd_one hd'
  have hp_not_3p2 : ¬ p ∣ 3 * p - 2 := by
    intro hd
    have hd' : p ∣ 3 * p - (3 * p - 2) := Nat.dvd_sub (dvd_mul_left p 3) hd
    have h2 : 3 * p - (3 * p - 2) = 2 := by omega
    rw [h2] at hd'
    have := Nat.le_of_dvd (by decide) hd'
    omega
  have hp_not_sq_F1 : ¬ p ^ 2 ∣ F1 p := by
    intro hsq
    rw [F1_apply, mul_assoc] at hsq
    have hcop : (p ^ 2).Coprime ((2 * p - 1) * (3 * p - 2)) := by
      have hc1 : p.Coprime (2 * p - 1) := hp_prime.coprime_iff_not_dvd.mpr hp_not_2p1
      have hc2 : p.Coprime (3 * p - 2) := hp_prime.coprime_iff_not_dvd.mpr hp_not_3p2
      exact (hc1.mul_right hc2).pow_left 2
    have hp2_dvd_p := hcop.dvd_of_dvd_mul_right hsq
    have := Nat.le_of_dvd hp_prime.pos hp2_dvd_p
    nlinarith
  have hp_m : p ∣ m := by
    have hp_F1 : p ∣ F1 p := by rw [F1_apply]; exact ⟨(2 * p - 1) * (3 * p - 2), by ring⟩
    exact hm_dvd_of p hp_prime hp_F1 hp_not_sq_F1
  have hm_pos : 0 < m := by
    rw [isDeltaPrimitive_def] at hm_prim
    exact (hasDeltaProperty_def m).mp hm_prim.1 |>.1
  have hpm : p ≤ m := Nat.le_of_dvd hm_pos hp_m
  rcases h455_m with ⟨r, rfl⟩
  have hr1 : 1 ≤ r := by
    by_contra hlt
    have : r = 0 := by omega
    subst this
    omega
  have hm2_delta : HasDeltaProperty ((455 * r) ^ 2) := by
    rw [show (455 * r) ^ 2 = r ^ 2 * 455 ^ 2 by ring]
    exact ((mem_deltaSquareSet_iff.mp four_five_five_mem_deltaSquareSet).2).mul_sq hr1
  exact ⟨455 * r, ⟨hm_prim, hm2_delta⟩, by omega⟩

/-- Concrete witness from Section 4 (`L506`): $F_1(683) = 3 \cdot 5 \cdot 7 \cdot 13 \cdot 23
\cdot 89 \cdot 683$ is $\Delta$-primitive and its square lies in $\mathbb{N}(\Delta)$. -/
theorem F1_683_spec :
    F1 683 = 3 * 5 * 7 * 13 * 23 * 89 * 683 ∧
      IsDeltaPrimitive (F1 683) ∧ HasDeltaProperty ((F1 683) ^ 2) := by
  have hfac : F1 683 = 3 * 5 * 7 * 13 * 23 * 89 * 683 := by decide
  have hdelta : HasDeltaProperty (F1 683) := hasDeltaProperty_F1 (by decide)
  have hprim : IsDeltaPrimitive (F1 683) := by
    rw [isDeltaPrimitive_def]
    refine ⟨hdelta, ?_⟩
    rintro ⟨α, m, hα2, hm2, heq, _⟩
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : α ≠ 1)
    have hq2_dvd : q ^ 2 ∣ F1 683 := by
      rw [heq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hq_dvd 2) m
    rw [hfac] at hq2_dvd
    have hq_mem : q ∈ ([3, 5, 7, 13, 23, 89, 683] : List ℕ) := by
      have h1 : q ∣ 3 * 5 * 7 * 13 * 23 * 89 * 683 :=
        dvd_trans (dvd_pow_self q two_ne_zero) hq2_dvd
      have hq3 : Nat.Prime 3 := by decide
      have hq5 : Nat.Prime 5 := by decide
      have hq7 : Nat.Prime 7 := by decide
      have hq13 : Nat.Prime 13 := by decide
      have hq23 : Nat.Prime 23 := by decide
      have hq89 : Nat.Prime 89 := by decide
      have hq683 : Nat.Prime 683 := by norm_num
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hq_prime.dvd_mul.mp h1 with h1 | h683'
      · rcases hq_prime.dvd_mul.mp h1 with h1 | h89'
        · rcases hq_prime.dvd_mul.mp h1 with h1 | h23'
          · rcases hq_prime.dvd_mul.mp h1 with h1 | h13'
            · rcases hq_prime.dvd_mul.mp h1 with h1 | h7'
              · rcases hq_prime.dvd_mul.mp h1 with h3' | h5'
                · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime hq3).mp h3')
                · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime hq5).mp h5'))
              · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime hq7).mp h7')))
            · exact Or.inr (Or.inr (Or.inr (Or.inl
                ((Nat.prime_dvd_prime_iff_eq hq_prime hq13).mp h13'))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ((Nat.prime_dvd_prime_iff_eq hq_prime hq23).mp h23')))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ((Nat.prime_dvd_prime_iff_eq hq_prime hq89).mp h89'))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ((Nat.prime_dvd_prime_iff_eq hq_prime hq683).mp h683'))))))
    rcases List.mem_cons.mp hq_mem with rfl | hq'
    · norm_num at hq2_dvd
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · norm_num at hq2_dvd
      · rcases List.mem_cons.mp hq' with rfl | hq'
        · norm_num at hq2_dvd
        · rcases List.mem_cons.mp hq' with rfl | hq'
          · norm_num at hq2_dvd
          · rcases List.mem_cons.mp hq' with rfl | hq'
            · norm_num at hq2_dvd
            · rcases List.mem_cons.mp hq' with rfl | hq'
              · norm_num at hq2_dvd
              · rcases List.mem_singleton.mp hq' with rfl
                norm_num at hq2_dvd
  have hsq : HasDeltaProperty ((F1 683) ^ 2) := by
    have h455_dvd : F1 683 = 455 * (3 * 23 * 89 * 683) := by rw [hfac]
    rw [h455_dvd, show (455 * (3 * 23 * 89 * 683)) ^ 2 =
      (3 * 23 * 89 * 683) ^ 2 * 455 ^ 2 by ring]
    exact ((mem_deltaSquareSet_iff.mp four_five_five_mem_deltaSquareSet).2).mul_sq (by decide)
  exact ⟨hfac, hprim, hsq⟩

/-- `rem:why-455` (modular part): $455 = 5 \cdot 7 \cdot 13$, $228$ is the inverse of $2$
modulo $455$, $683 \equiv 228 \pmod{455}$, and $683 \not\equiv 228 \pmod{455^2}$. -/
theorem why_455_mod :
    455 = 5 * 7 * 13 ∧ 2 * 228 ≡ 1 [MOD 455] ∧ 683 ≡ 228 [MOD 455] ∧
      ¬ 683 ≡ 228 [MOD 455 ^ 2] := by
  decide

/-- Doubly-$\Delta$-primitive witness (`sec:n-and-square`, L515): both $84$ and $84^2$ are
$\Delta$-primitive. -/
theorem isDeltaPrimitive_84_and_sq : IsDeltaPrimitive 84 ∧ IsDeltaPrimitive (84 ^ 2) := by
  have h84 : HasDeltaProperty 84 :=
    HasDeltaProperty.of_isDeltaTriple (x := 3) (y := 4) (z := 6)
      (by rw [isDeltaTriple_def]; decide)
  have h84_sq : HasDeltaProperty (84 ^ 2) :=
    HasDeltaProperty.of_isDeltaTriple (x := 7) (y := 12) (z := 16)
      (by rw [isDeltaTriple_def]; decide)
  have hprim84 : IsDeltaPrimitive 84 := by
    rw [isDeltaPrimitive_def]
    refine ⟨h84, ?_⟩
    rintro ⟨α, m, hα2, hm2, heq, hm⟩
    have hα_le : α ≤ 9 := by nlinarith
    have hnot : (List.range 10).all
        (fun a ↦ !(2 ≤ a && 84 % a ^ 2 == 0 && hasDeltaBound (84 / a ^ 2) 10)) = true := by
      decide
    rw [List.all_eq_true] at hnot
    have ha := hnot α (List.mem_range.mpr (by omega))
    have hdvd : 84 % α ^ 2 = 0 := Nat.mod_eq_zero_of_dvd ⟨m, heq⟩
    have hm_eq : m = 84 / α ^ 2 := by
      rw [heq, Nat.mul_div_cancel_left m (by positivity)]
    rw [← hm_eq] at ha
    have hm_le : m ≤ 10 ^ 2 := by nlinarith
    have hhm : hasDeltaBound m 10 = true :=
      hasDeltaBound_eq_true_of_hasDeltaProperty hm_le hm
    simp [hα2, hdvd, hhm] at ha
  have hprim84_sq : IsDeltaPrimitive (84 ^ 2) := by
    by_contra hnot
    obtain ⟨q, hq_prime, hq_dvd, hNq⟩ :=
      exists_prime_dvd_hasDeltaProperty_div_sq h84_sq hnot
    have hq_mem : q ∈ ([2, 3, 7] : List ℕ) := by
      have h84_fac : 84 = 2 ^ 2 * 3 * 7 := by decide
      rw [h84_fac] at hq_dvd
      have h2 : Nat.Prime 2 := by decide
      have h3 : Nat.Prime 3 := by decide
      have h7 : Nat.Prime 7 := by decide
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hq_prime.dvd_mul.mp hq_dvd with h1 | h7'
      · rcases hq_prime.dvd_mul.mp h1 with h2' | h3'
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime h2).mp (hq_prime.dvd_of_dvd_pow h2'))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime h3).mp h3'))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq_prime h7).mp h7'))
    rcases List.mem_cons.mp hq_mem with rfl | hq'
    · exact not_hasDeltaProperty_of_hasDeltaBound_eq_false (by decide)
        (by decide : hasDeltaBound ((84 / 2) ^ 2) 42 = false) hNq
    · rcases List.mem_cons.mp hq' with rfl | hq''
      · exact not_hasDeltaProperty_of_hasDeltaBound_eq_false (by decide)
          (by decide : hasDeltaBound ((84 / 3) ^ 2) 28 = false) hNq
      · rcases List.mem_singleton.mp hq'' with rfl
        exact not_hasDeltaProperty_of_hasDeltaBound_eq_false (by decide)
          (by decide : hasDeltaBound ((84 / 7) ^ 2) 12 = false) hNq
  exact ⟨hprim84, hprim84_sq⟩

/-- Doubly-$\Delta$-primitive witness (`sec:n-and-square`, L515): both $585$ and $585^2$ are
$\Delta$-primitive. -/
theorem isDeltaPrimitive_585_and_sq : IsDeltaPrimitive 585 ∧ IsDeltaPrimitive (585 ^ 2) := by
  have h585 : HasDeltaProperty 585 :=
    HasDeltaProperty.of_isDeltaTriple (x := 9) (y := 13) (z := 15)
      (by rw [isDeltaTriple_def]; decide)
  have h585_sq : HasDeltaProperty (585 ^ 2) := by
    have h585_eq : pellN 3 = 585 := rfl
    rw [← h585_eq]
    exact HasDeltaProperty.of_isDeltaTriple (isDeltaTriple_pellN_sq (by decide) le_rfl)
  have hprim585 : IsDeltaPrimitive 585 := by
    rw [isDeltaPrimitive_def]
    refine ⟨h585, ?_⟩
    rintro ⟨α, m, hα2, hm2, heq, hm⟩
    have hα_le : α ≤ 24 := by nlinarith
    have hnot : (List.range 25).all
        (fun a ↦ !(2 ≤ a && 585 % a ^ 2 == 0 && hasDeltaBound (585 / a ^ 2) 25)) = true := by
      decide
    rw [List.all_eq_true] at hnot
    have ha := hnot α (List.mem_range.mpr (by omega))
    have hdvd : 585 % α ^ 2 = 0 := Nat.mod_eq_zero_of_dvd ⟨m, heq⟩
    have hm_eq : m = 585 / α ^ 2 := by
      rw [heq, Nat.mul_div_cancel_left m (by positivity)]
    rw [← hm_eq] at ha
    have hm_le : m ≤ 25 ^ 2 := by nlinarith
    have hhm : hasDeltaBound m 25 = true :=
      hasDeltaBound_eq_true_of_hasDeltaProperty hm_le hm
    simp [hα2, hdvd, hhm] at ha
  have hprim585_sq : IsDeltaPrimitive (585 ^ 2) := by
    by_contra hnot
    obtain ⟨q, hq_prime, hq_dvd, hNq⟩ :=
      exists_prime_dvd_hasDeltaProperty_div_sq h585_sq hnot
    have hq_mem : q ∈ ([3, 5, 13] : List ℕ) := by
      have h585_fac : 585 = 3 ^ 2 * 5 * 13 := by decide
      rw [h585_fac] at hq_dvd
      have h3 : Nat.Prime 3 := by decide
      have h5 : Nat.Prime 5 := by decide
      have h13 : Nat.Prime 13 := by decide
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hq_prime.dvd_mul.mp hq_dvd with h1 | h13'
      · rcases hq_prime.dvd_mul.mp h1 with h3' | h5'
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime h3).mp (hq_prime.dvd_of_dvd_pow h3'))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime h5).mp h5'))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq_prime h13).mp h13'))
    rcases List.mem_cons.mp hq_mem with rfl | hq'
    · exact not_hasDeltaProperty_of_hasDeltaBound_eq_false (by decide)
        (by decide : hasDeltaBound ((585 / 3) ^ 2) 195 = false) hNq
    · rcases List.mem_cons.mp hq' with rfl | hq''
      · exact not_hasDeltaProperty_of_hasDeltaBound_eq_false (by decide)
          (by decide : hasDeltaBound ((585 / 5) ^ 2) 117 = false) hNq
      · rcases List.mem_singleton.mp hq'' with rfl
        exact not_hasDeltaProperty_of_hasDeltaBound_eq_false (by decide)
          (by decide : hasDeltaBound ((585 / 13) ^ 2) 45 = false) hNq
  exact ⟨hprim585, hprim585_sq⟩

end Papers.arxiv_2611_11574
