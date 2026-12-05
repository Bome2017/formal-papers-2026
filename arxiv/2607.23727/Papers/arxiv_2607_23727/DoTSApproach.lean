module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Alonso, Colomán Samprón, Jacobo
   Veiga, Andrés Gómez, "Can PCE solve the factorisation problem via optimisation?",
   arXiv:2607.23727, https://arxiv.org/abs/2607.23727. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Factoring.PollardRho
public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2607_23727.BasicApproach
public import Papers.arxiv_2607_23727.Defs

import CslibFrontier.Foundations.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Difference of Two Squares (DoTS) PCE Factorisation Formulation

This module formalizes Section 4.2 (`main.tex:541-671`) and the congruence periodicity /
solution-multiplicity discussion of Section 6 (`main.tex:823-837`) in Alonso, Samprón, Veiga,
and Gómez, *Can PCE solve the factorisation problem via optimisation?* (`arXiv:2607.23727`).

## Main results

* `Papers.arxiv_2607_23727.sq_modEq_sq_iff` and
  `Papers.arxiv_2607_23727.sq_modEq_sq_iff_dvd`: Equivalence between `a^2 ≡ b^2 (mod N)` and
  `N ∣ (a - b)(a + b)` (`main.tex:548-555`).
* `Papers.arxiv_2607_23727.dotsFactorP_eq_of_modEq` and
  `Papers.arxiv_2607_23727.dotsFactorQ_eq_of_modEq_neg`: Trivial congruence cases `a ≡ ±b (mod N)`
  (`main.tex:570-581`).
* `Papers.arxiv_2607_23727.literal_nat_quotient_counterexample` and
  `Papers.arxiv_2607_23727.exists_int_quotient_remainder_gcd`: Counterexample to `γ ∈ ℕ` in
  `a - b = γ N + r` (`main.tex:589-591`) and repaired Euclidean decomposition with `γ ∈ ℤ`.
* `Papers.arxiv_2607_23727.dotsFactor_nontrivial_of_sq_modEq` and
  `Papers.arxiv_2607_23727.dots_recovers_semiprime_factors`: Recovery of non-trivial prime
  factors `(p, q)` via `gcd(a - b, N)` and `gcd(a + b, N)` (`main.tex:556-561, 583-601`).
* `Papers.arxiv_2607_23727.dotsLoss_eq_zero_iff_of_semiprime`,
  `Papers.arxiv_2607_23727.exists_dots_global_minimizer_of_odd_semiprime`, and
  `Papers.arxiv_2607_23727.no_nontrivial_dots_of_two_mul_odd_prime`: Exact zero-loss
  characterization, global minimizer existence on `{0, 1}^{2 l_N}` for odd semiprimes, and
  sharpness exclusion for `N = 2 p` (`p` odd prime).
* `Papers.arxiv_2607_23727.dots_periodic_congruence`,
  `Papers.arxiv_2607_23727.dotsLoss_eq_zero_periodic_iff`, and
  `Papers.arxiv_2607_23727.card_dots_solutions_distinct_odd_primes`: Congruence periodicity
  (`main.tex:823-837`) and exact multiplicity `2 (p - 1)(q - 1)` of global minimizers in
  `[0, N)^2` for distinct odd primes `p, q`.
-/

public section

namespace Papers.arxiv_2607_23727

open Cslib

/-! ### Difference-of-Squares Congruence Arithmetic (§4.2 `main.tex:546-607`) -/

/-- Algebraic reformulation of `a^2 ≡ b^2 (mod N)` (`main.tex:548-555`):
`a^2 ≡ b^2 [ZMOD N] ↔ (a - b) * (a + b) ≡ 0 [ZMOD N]`. -/
theorem sq_modEq_sq_iff (N : ℕ) (a b : ℤ) :
    a ^ 2 ≡ b ^ 2 [ZMOD (N : ℤ)] ↔ (a - b) * (a + b) ≡ 0 [ZMOD (N : ℤ)] := by
  rw [Int.modEq_iff_dvd, Int.modEq_zero_iff_dvd]
  have hfac : b ^ 2 - a ^ 2 = -((a - b) * (a + b)) := by ring
  rw [hfac, dvd_neg]

/-- Divisibility characterization of `a^2 ≡ b^2 (mod N)` (`main.tex:556`):
`a^2 ≡ b^2 [ZMOD N] ↔ (N : ℤ) ∣ (a - b) * (a + b)`. -/
theorem sq_modEq_sq_iff_dvd (N : ℕ) (a b : ℤ) :
    a ^ 2 ≡ b ^ 2 [ZMOD (N : ℤ)] ↔ (N : ℤ) ∣ (a - b) * (a + b) := by
  rw [sq_modEq_sq_iff, Int.modEq_zero_iff_dvd]

/-- First trivial congruence case (`main.tex:578`): if `a ≡ b (mod N)`, then `N ∣ (a - b)` and
`gcd(a - b, N) = N`. -/
theorem dotsFactorP_eq_of_modEq {N : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (N : ℤ)]) :
    (N : ℤ) ∣ (a - b) ∧ dotsFactorP N a b = N := by
  have hdvd : (N : ℤ) ∣ (a - b) := by
    have := Int.modEq_iff_dvd.mp h
    have hneg : a - b = -(b - a) := by ring
    rw [hneg, dvd_neg]
    exact this
  refine ⟨hdvd, ?_⟩
  rw [dotsFactorP_eq, Int.gcd]
  have hnat : N ∣ (a - b).natAbs := Int.natCast_dvd.mp hdvd
  simpa [Int.natAbs_natCast] using Nat.gcd_eq_right hnat

/-- Second trivial congruence case (`main.tex:580`): if `a ≡ -b (mod N)`, then `N ∣ (a + b)` and
`gcd(a + b, N) = N`. -/
theorem dotsFactorQ_eq_of_modEq_neg {N : ℕ} {a b : ℤ} (h : a ≡ -b [ZMOD (N : ℤ)]) :
    (N : ℤ) ∣ (a + b) ∧ dotsFactorQ N a b = N := by
  have hdvd : (N : ℤ) ∣ (a + b) := by
    have := Int.modEq_iff_dvd.mp h
    have hneg : a + b = -(-b - a) := by ring
    rw [hneg, dvd_neg]
    exact this
  refine ⟨hdvd, ?_⟩
  rw [dotsFactorQ_eq, Int.gcd]
  have hnat : N ∣ (a + b).natAbs := Int.natCast_dvd.mp hdvd
  simpa [Int.natAbs_natCast] using Nat.gcd_eq_right hnat

/-- Counterexample showing `γ ∈ ℕ` in `(a - b) = γ N + r` with `1 ≤ r < N` (`main.tex:589-591`)
fails when `a < b`: for `N = 15`, `a = 1`, `b = 4`, `(1, 4)` is a valid non-trivial DoTS solution
in `[0, 15)^2`, yet no `γ : ℕ` and `1 ≤ r < 15` satisfy `1 - 4 = γ * 15 + r`. -/
theorem literal_nat_quotient_counterexample :
    (0 : ℤ) ≤ 1 ∧ (1 : ℤ) < 15 ∧ (0 : ℤ) ≤ 4 ∧ (4 : ℤ) < 15 ∧
      (1 : ℤ) ^ 2 ≡ (4 : ℤ) ^ 2 [ZMOD (15 : ℤ)] ∧
      ¬ ((1 : ℤ) ≡ 4 [ZMOD (15 : ℤ)]) ∧ ¬ ((1 : ℤ) ≡ -4 [ZMOD (15 : ℤ)]) ∧
      ¬ ∃ (γ : ℕ) (r : ℤ), 1 ≤ r ∧ r < 15 ∧ (1 : ℤ) - 4 = (γ : ℤ) * 15 + r := by
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · rintro ⟨γ, r, hr1, _, heq⟩
    omega

/-- Repaired Euclidean remainder decomposition (`main.tex:589-594`): for `0 < N` and
`a ≢ b (mod N)`, there exist unique `γ ∈ ℤ` and `1 ≤ r < N` such that `a - b = γ N + r`, and
`gcd(a - b, N) = gcd(r, N)`. -/
theorem exists_int_quotient_remainder_gcd {N : ℕ} (hN : 0 < N) {a b : ℤ}
    (hne : ¬ a ≡ b [ZMOD (N : ℤ)]) :
    ∃ (γ r : ℤ), 1 ≤ r ∧ r < N ∧ a - b = γ * N + r ∧
      dotsFactorP N a b = Int.gcd r (N : ℤ) ∧
      ∀ γ' r' : ℤ, 1 ≤ r' → r' < N → a - b = γ' * N + r' → γ' = γ ∧ r' = r := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  let γ : ℤ := (a - b) / (N : ℤ)
  let r : ℤ := (a - b) % (N : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg (a - b) (ne_of_gt hNpos)
  have hr_lt : r < N := Int.emod_lt_of_pos (a - b) hNpos
  have hr_ne_zero : r ≠ 0 := by
    intro h0
    have hdvd : (N : ℤ) ∣ a - b := Int.dvd_of_emod_eq_zero h0
    apply hne
    rw [Int.modEq_iff_dvd]
    have : b - a = -(a - b) := by ring
    rw [this, dvd_neg]
    exact hdvd
  have hdecomp : a - b = γ * N + r := by
    dsimp only [γ, r]
    linarith [Int.mul_ediv_add_emod (a - b) (N : ℤ)]
  refine ⟨γ, r, by omega, hr_lt, hdecomp, ?_, fun γ' r' hr'1 hr'lt hdecomp' ↦ ?_⟩
  · rw [dotsFactorP_eq, Int.gcd_emod]
  · have hdiff : (γ' - γ) * (N : ℤ) = r - r' := by linarith
    have hγeq : γ' = γ := by
      by_contra hneγ
      rcases lt_or_gt_of_ne hneγ with hlt | hgt
      · have hle : (γ' - γ) * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
        omega
      · have hge : (N : ℤ) ≤ (γ' - γ) * (N : ℤ) := by nlinarith
        omega
    exact ⟨hγeq, by rw [hγeq] at hdecomp'; linarith⟩

/-- For ANY integer `N > 1`, every non-trivial solution of `a^2 ≡ b^2 (mod N)` (`a ≢ ±b (mod N)`)
yields non-trivial factors `1 < gcd(a - b, N) < N` and `1 < gcd(a + b, N) < N`. In particular,
the trivial branch `gcd(r, N) = 1` of `main.tex:598` cannot occur for solutions of
`a^2 ≡ b^2 (mod N)` with `a ≢ ±b (mod N)`. -/
theorem dotsFactor_nontrivial_of_sq_modEq {N : ℕ} (hN : 1 < N) {a b : ℤ}
    (hsq : a ^ 2 ≡ b ^ 2 [ZMOD (N : ℤ)])
    (hne_sub : ¬ a ≡ b [ZMOD (N : ℤ)]) (hne_add : ¬ a ≡ -b [ZMOD (N : ℤ)]) :
    Crypto.IsNontrivialFactor N (dotsFactorP N a b) ∧
      Crypto.IsNontrivialFactor N (dotsFactorQ N a b) := by
  have hdvd_prod : (N : ℤ) ∣ (a - b) * (a + b) := (sq_modEq_sq_iff_dvd N a b).mp hsq
  have hndvd_sub : ¬ (N : ℤ) ∣ (a - b) := by
    intro h
    apply hne_sub
    rw [Int.modEq_iff_dvd]
    have : b - a = -(a - b) := by ring
    rw [this, dvd_neg]
    exact h
  have hndvd_add : ¬ (N : ℤ) ∣ (a + b) := by
    intro h
    apply hne_add
    rw [Int.modEq_iff_dvd]
    have : -b - a = -(a + b) := by ring
    rw [this, dvd_neg]
    exact h
  have hp_dvd : dotsFactorP N a b ∣ N := dotsFactorP_dvd N a b
  have hq_dvd : dotsFactorQ N a b ∣ N := dotsFactorQ_dvd N a b
  have hp_lt : dotsFactorP N a b < N := by
    have hle := dotsFactorP_le (by omega : 0 < N) a b
    by_contra hge
    have heq : dotsFactorP N a b = N := by omega
    have hdvd_sub : (N : ℤ) ∣ (a - b) := by
      rw [← heq, dotsFactorP_eq]
      exact Int.gcd_dvd_left (a - b) (N : ℤ)
    exact hndvd_sub hdvd_sub
  have hq_lt : dotsFactorQ N a b < N := by
    have hle := dotsFactorQ_le (by omega : 0 < N) a b
    by_contra hge
    have heq : dotsFactorQ N a b = N := by omega
    have hdvd_add : (N : ℤ) ∣ (a + b) := by
      rw [← heq, dotsFactorQ_eq]
      exact Int.gcd_dvd_left (a + b) (N : ℤ)
    exact hndvd_add hdvd_add
  have hp_pos : 0 < dotsFactorP N a b := Nat.pos_of_dvd_of_pos hp_dvd (by omega)
  have hq_pos : 0 < dotsFactorQ N a b := Nat.pos_of_dvd_of_pos hq_dvd (by omega)
  have hp_gt1 : 1 < dotsFactorP N a b := by
    by_contra hle1
    have hcop : IsCoprime (N : ℤ) (a - b) := by
      have hg : Int.gcd (N : ℤ) (a - b) = 1 := by
        rw [Int.gcd_comm, ← dotsFactorP_eq]
        omega
      exact Int.isCoprime_iff_gcd_eq_one.mpr hg
    exact hndvd_add (hcop.dvd_of_dvd_mul_left hdvd_prod)
  have hq_gt1 : 1 < dotsFactorQ N a b := by
    by_contra hle1
    have hcop : IsCoprime (N : ℤ) (a + b) := by
      have hg : Int.gcd (N : ℤ) (a + b) = 1 := by
        rw [Int.gcd_comm, ← dotsFactorQ_eq]
        omega
      exact Int.isCoprime_iff_gcd_eq_one.mpr hg
    exact hndvd_sub (hcop.dvd_of_dvd_mul_right hdvd_prod)
  exact ⟨⟨hp_dvd, hp_gt1, hp_lt⟩, ⟨hq_dvd, hq_gt1, hq_lt⟩⟩

/-- Main Semiprime DoTS Factor Recovery Theorem (`main.tex:556-561, 583-586`): for ANY semiprime
`N = p * q` (distinct or equal primes `p, q`), every non-trivial congruence solution
`a^2 ≡ b^2 (mod N)` with `a ≢ ±b (mod N)` recovers both prime factors via `x_p = gcd(a - b, N)`
and `x_q = gcd(a + b, N)`, with `x_p * x_q = N`. -/
theorem dots_recovers_semiprime_factors {N p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hN : N = p * q) {a b : ℤ}
    (hsq : a ^ 2 ≡ b ^ 2 [ZMOD (N : ℤ)])
    (hne_sub : ¬ a ≡ b [ZMOD (N : ℤ)]) (hne_add : ¬ a ≡ -b [ZMOD (N : ℤ)]) :
    ((dotsFactorP N a b = p ∧ dotsFactorQ N a b = q) ∨
      (dotsFactorP N a b = q ∧ dotsFactorQ N a b = p)) ∧
      dotsFactorP N a b * dotsFactorQ N a b = N := by
  have hN1 : 1 < N := (isSemiprime_composite (isSemiprime_iff_exists_prime_mul.mpr
    ⟨p, q, hp, hq, hN⟩)).1
  have ⟨hnt_p, hnt_q⟩ := dotsFactor_nontrivial_of_sq_modEq hN1 hsq hne_sub hne_add
  have hxp_cases : dotsFactorP N a b = p ∨ dotsFactorP N a b = q :=
    Crypto.eq_prime_of_isNontrivialFactor_mul hp hq (hN ▸ hnt_p)
  have hxq_cases : dotsFactorQ N a b = p ∨ dotsFactorQ N a b = q :=
    Crypto.eq_prime_of_isNontrivialFactor_mul hp hq (hN ▸ hnt_q)
  have hdvd_prod : (N : ℤ) ∣ (a - b) * (a + b) := (sq_modEq_sq_iff_dvd N a b).mp hsq
  have hcases : (dotsFactorP N a b = p ∧ dotsFactorQ N a b = q) ∨
      (dotsFactorP N a b = q ∧ dotsFactorQ N a b = p) := by
    by_cases hpq : p = q
    · subst hpq
      rcases hxp_cases with h1 | h1 <;> rcases hxq_cases with h2 | h2 <;> exact Or.inl ⟨h1, h2⟩
    · rcases hxp_cases with h1 | h1 <;> rcases hxq_cases with h2 | h2
      · exfalso
        have hq_dvd_N : (q : ℤ) ∣ (N : ℤ) := by
          rw [hN, Nat.cast_mul]
          exact dvd_mul_left _ _
        have hq_prime_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
        rcases hq_prime_int.dvd_or_dvd (hq_dvd_N.trans hdvd_prod) with hq_sub | hq_add
        · have hq_dvd_gcd : q ∣ dotsFactorP N a b := by
            rw [dotsFactorP_eq]
            exact Int.dvd_gcd hq_sub hq_dvd_N
          rw [h1] at hq_dvd_gcd
          exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd_gcd).symm
        · have hq_dvd_gcd : q ∣ dotsFactorQ N a b := by
            rw [dotsFactorQ_eq]
            exact Int.dvd_gcd hq_add hq_dvd_N
          rw [h2] at hq_dvd_gcd
          exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd_gcd).symm
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exfalso
        have hp_dvd_N : (p : ℤ) ∣ (N : ℤ) := by
          rw [hN, Nat.cast_mul]
          exact dvd_mul_right _ _
        have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hp_prime_int.dvd_or_dvd (hp_dvd_N.trans hdvd_prod) with hp_sub | hp_add
        · have hp_dvd_gcd : p ∣ dotsFactorP N a b := by
            rw [dotsFactorP_eq]
            exact Int.dvd_gcd hp_sub hp_dvd_N
          rw [h1] at hp_dvd_gcd
          exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hp_dvd_gcd)
        · have hp_dvd_gcd : p ∣ dotsFactorQ N a b := by
            rw [dotsFactorQ_eq]
            exact Int.dvd_gcd hp_add hp_dvd_N
          rw [h2] at hp_dvd_gcd
          exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hp_dvd_gcd)
  refine ⟨hcases, ?_⟩
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, hN]
  · rw [h1, h2, mul_comm, hN]

/-! ### Reduction to `[0, N)` and Variable Count (§4.2 `main.tex:610-636`) -/

/-- Variable count `m = 2 l_N` for the DoTS approach (`main.tex:627`). -/
theorem dotsNumVars_eq (N : ℕ) : dotsNumVars N = 2 * bitLength N := by
  change bitLength N + bitLength N = 2 * bitLength N
  ring

/-- `N` fits strictly within `dotsBitWidth N = 2 l_N` bits. -/
theorem lt_two_pow_dotsBitWidth (N : ℕ) : N < 2 ^ dotsBitWidth N := by
  rw [dotsBitWidth_eq]
  exact (lt_two_pow_bitLength N).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- Every candidate product `x_p · x_q` in DoTS fits strictly within `dotsBitWidth N = 2 l_N` bits
for `0 < N`. -/
theorem dotsFactor_prod_lt_two_pow {N : ℕ} (hN : 0 < N) (a b : ℤ) :
    dotsFactorP N a b * dotsFactorQ N a b < 2 ^ dotsBitWidth N := by
  rw [dotsBitWidth_eq, two_mul, pow_add]
  have hp := (dotsFactorP_le hN a b).trans_lt (lt_two_pow_bitLength N)
  have hq := (dotsFactorQ_le hN a b).trans_lt (lt_two_pow_bitLength N)
  exact Nat.mul_lt_mul'' hp hq

/-- Residue-class reduction (`main.tex:610-617`): reducing `(a, b)` modulo `N` to representatives
`a % N, b % N ∈ [0, N)` preserves the DoTS congruence, non-triviality, and recovered GCD
factors. -/
theorem dots_mod_reduction {N : ℕ} (hN : 0 < N) (a b : ℤ) :
    0 ≤ a % (N : ℤ) ∧ a % (N : ℤ) < N ∧ 0 ≤ b % (N : ℤ) ∧ b % (N : ℤ) < N ∧
      ((a % (N : ℤ)) ^ 2 ≡ (b % (N : ℤ)) ^ 2 [ZMOD (N : ℤ)] ↔ a ^ 2 ≡ b ^ 2 [ZMOD (N : ℤ)]) ∧
      (a % (N : ℤ) ≡ b % (N : ℤ) [ZMOD (N : ℤ)] ↔ a ≡ b [ZMOD (N : ℤ)]) ∧
      (a % (N : ℤ) ≡ -(b % (N : ℤ)) [ZMOD (N : ℤ)] ↔ a ≡ -b [ZMOD (N : ℤ)]) ∧
      dotsFactorP N (a % (N : ℤ)) (b % (N : ℤ)) = dotsFactorP N a b ∧
      dotsFactorQ N (a % (N : ℤ)) (b % (N : ℤ)) = dotsFactorQ N a b := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have ha_mod : a % (N : ℤ) ≡ a [ZMOD (N : ℤ)] := Int.mod_modEq a (N : ℤ)
  have hb_mod : b % (N : ℤ) ≡ b [ZMOD (N : ℤ)] := Int.mod_modEq b (N : ℤ)
  refine ⟨Int.emod_nonneg a (ne_of_gt hNpos), Int.emod_lt_of_pos a hNpos,
    Int.emod_nonneg b (ne_of_gt hNpos), Int.emod_lt_of_pos b hNpos, ?_, ?_, ?_, ?_, ?_⟩
  · have ha2 : (a % (N : ℤ)) ^ 2 ≡ a ^ 2 [ZMOD (N : ℤ)] := ha_mod.pow 2
    have hb2 : (b % (N : ℤ)) ^ 2 ≡ b ^ 2 [ZMOD (N : ℤ)] := hb_mod.pow 2
    exact ⟨fun h ↦ ha2.symm.trans (h.trans hb2), fun h ↦ ha2.trans (h.trans hb2.symm)⟩
  · exact ⟨fun h ↦ ha_mod.symm.trans (h.trans hb_mod), fun h ↦ ha_mod.trans (h.trans hb_mod.symm)⟩
  · have hnb : -(b % (N : ℤ)) ≡ -b [ZMOD (N : ℤ)] := hb_mod.neg
    exact ⟨fun h ↦ ha_mod.symm.trans (h.trans hnb), fun h ↦ ha_mod.trans (h.trans hnb.symm)⟩
  · rw [dotsFactorP_eq, dotsFactorP_eq, ← Int.gcd_emod (a % (N : ℤ) - b % (N : ℤ)),
      ← Int.gcd_emod (a - b)]
    congr 1
    exact ha_mod.sub hb_mod
  · rw [dotsFactorQ_eq, dotsFactorQ_eq, ← Int.gcd_emod (a % (N : ℤ) + b % (N : ℤ)),
      ← Int.gcd_emod (a + b)]
    congr 1
    exact ha_mod.add hb_mod

/-! ### DoTS Cost Function Characterization (`main.tex:637-670`) -/

/-- Soundness of the DoTS cost function (`main.tex:645-670`): for any `N > 1`, `0 < lam`, and
`s ≥ 2 l_N`, if `dotsLoss s N lam a b = 0`, then `(a, b)` is a non-trivial DoTS congruence
solution recovering non-trivial factors `x_p * x_q = N`. -/
theorem dotsLoss_eq_zero_implies_nontrivial {s N lam : ℕ} (hN : 1 < N) (hlam : 0 < lam)
    (hs : dotsBitWidth N ≤ s) {a b : ℤ} (hloss : dotsLoss s N lam a b = 0) :
    a ^ 2 ≡ b ^ 2 [ZMOD (N : ℤ)] ∧
      ¬ a ≡ b [ZMOD (N : ℤ)] ∧ ¬ a ≡ -b [ZMOD (N : ℤ)] ∧
      dotsFactorP N a b * dotsFactorQ N a b = N ∧
      Crypto.IsNontrivialFactor N (dotsFactorP N a b) ∧
      Crypto.IsNontrivialFactor N (dotsFactorQ N a b) := by
  have ⟨hAB, hPQ⟩ := (dotsLoss_eq_zero_iff_parts a b).mp hloss
  have ⟨hmod_sq, _, _, _, hmod_sub⟩ := (dotsLossAB_eq_zero_iff hlam a b).mp hAB
  have hNs : N < 2 ^ s :=
    (lt_two_pow_dotsBitWidth N).trans_le (Nat.pow_le_pow_right (by decide) hs)
  have hprod : dotsFactorP N a b * dotsFactorQ N a b < 2 ^ s :=
    (dotsFactor_prod_lt_two_pow (by omega) a b).trans_le (Nat.pow_le_pow_right (by decide) hs)
  rw [dotsLossPQ_eq, basicLoss_eq_zero_iff hN hlam hNs hprod] at hPQ
  have hsq : a ^ 2 ≡ b ^ 2 [ZMOD (N : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hdvd : (N : ℤ) ∣ a ^ 2 - b ^ 2 := Int.dvd_of_emod_eq_zero hmod_sq
    have hneg : b ^ 2 - a ^ 2 = -(a ^ 2 - b ^ 2) := by ring
    rw [hneg, dvd_neg]
    exact hdvd
  have hne_sub : ¬ a ≡ b [ZMOD (N : ℤ)] := by
    intro h
    have hdvd := (dotsFactorP_eq_of_modEq h).1
    exact hmod_sub (Int.emod_eq_zero_of_dvd hdvd)
  have hne_add : ¬ a ≡ -b [ZMOD (N : ℤ)] := by
    intro h
    have hqN : dotsFactorQ N a b = N := (dotsFactorQ_eq_of_modEq_neg h).2
    have hq_lt := hPQ.2.2.2.2
    omega
  exact ⟨hsq, hne_sub, hne_add, hPQ.1, hPQ.2.1, hPQ.2.2⟩

/-- Exact zero-loss characterization of the DoTS cost function for semiprimes
(`main.tex:637-670`): for `N = p * q` (`p, q` prime), `0 < lam`, and `s ≥ 2 l_N`,
`dotsLoss s N lam a b = 0` iff `a^2 ≡ b^2 (mod N)` and `a ≢ ±b (mod N)`. -/
theorem dotsLoss_eq_zero_iff_of_semiprime {s N lam p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hN : N = p * q) (hlam : 0 < lam)
    (hs : dotsBitWidth N ≤ s) (a b : ℤ) :
    dotsLoss s N lam a b = 0 ↔
      a ^ 2 ≡ b ^ 2 [ZMOD (N : ℤ)] ∧ ¬ a ≡ b [ZMOD (N : ℤ)] ∧ ¬ a ≡ -b [ZMOD (N : ℤ)] := by
  have hN1 : 1 < N := (isSemiprime_composite (isSemiprime_iff_exists_prime_mul.mpr
    ⟨p, q, hp, hq, hN⟩)).1
  constructor
  · intro hloss
    have h := dotsLoss_eq_zero_implies_nontrivial hN1 hlam hs hloss
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · rintro ⟨hsq, hne_sub, hne_add⟩
    rw [dotsLoss_eq_zero_iff_parts]
    have hrec := dots_recovers_semiprime_factors hp hq hN hsq hne_sub hne_add
    constructor
    · rw [dotsLossAB_eq_zero_iff hlam]
      have hsq_dvd : (N : ℤ) ∣ a ^ 2 - b ^ 2 := by
        have hfac : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
        rw [hfac]
        exact (sq_modEq_sq_iff_dvd N a b).mp hsq
      have hab : a ≠ b := fun h ↦ hne_sub (by rw [h])
      have hanb : a ≠ -b := fun h ↦ hne_add (by rw [h])
      have hsq_ne : a ^ 2 - b ^ 2 ≠ 0 := by
        intro h0
        have hfac : (a - b) * (a + b) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact hab (sub_eq_zero.mp h1)
        · exact hanb (eq_neg_of_add_eq_zero_left h2)
      have hsub_mod_ne : (a - b) % (N : ℤ) ≠ 0 := by
        intro h0
        apply hne_sub
        rw [Int.modEq_iff_dvd]
        have hdvd := Int.dvd_of_emod_eq_zero h0
        have : b - a = -(a - b) := by ring
        rw [this, dvd_neg]
        exact hdvd
      exact ⟨Int.emod_eq_zero_of_dvd hsq_dvd, hab, hanb, hsq_ne, hsub_mod_ne⟩
    · have hNs : N < 2 ^ s :=
        (lt_two_pow_dotsBitWidth N).trans_le (Nat.pow_le_pow_right (by decide) hs)
      have hprod : dotsFactorP N a b * dotsFactorQ N a b < 2 ^ s :=
        (dotsFactor_prod_lt_two_pow (by omega) a b).trans_le (Nat.pow_le_pow_right (by decide) hs)
      rw [dotsLossPQ_eq, basicLoss_eq_zero_iff_semiprime_factors hp hq hN hlam hNs hprod]
      exact hrec.1

/-- Existence of a global minimizer in the DoTS bit-string domain `{0, 1}^{2 l_N}`
(`main.tex:610-670`) for every odd semiprime `N = p * q` and `0 < lam`. -/
theorem exists_dots_global_minimizer_of_odd_semiprime {N p q lam : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hodd_p : Odd p) (hodd_q : Odd q)
    (hN : N = p * q) (hlam : 0 < lam) :
    ∃ x : BitString (dotsNumVars N),
      dotsCandidateA N x < N ∧ dotsCandidateB N x < N ∧
        dotsLoss (dotsBitWidth N) N lam (dotsCandidateA N x) (dotsCandidateB N x) = 0 ∧
        ((dotsFactorP N (dotsCandidateA N x) (dotsCandidateB N x) = p ∧
            dotsFactorQ N (dotsCandidateA N x) (dotsCandidateB N x) = q) ∨
          (dotsFactorP N (dotsCandidateA N x) (dotsCandidateB N x) = q ∧
            dotsFactorQ N (dotsCandidateA N x) (dotsCandidateB N x) = p)) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hodd_p with ⟨k, rfl⟩
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    rcases hodd_q with ⟨k, rfl⟩
    omega
  have hex_nat : ∃ a b : ℕ, a < N ∧ b < N ∧
      (a : ℤ) ^ 2 ≡ (b : ℤ) ^ 2 [ZMOD (N : ℤ)] ∧
      ¬ ((a : ℤ) ≡ (b : ℤ) [ZMOD (N : ℤ)]) ∧
      ¬ ((a : ℤ) ≡ -(b : ℤ) [ZMOD (N : ℤ)]) := by
    by_cases hpq : p = q
    · refine ⟨p, 0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hN, hpq]; nlinarith
      · rw [hN]; nlinarith
      · rw [sq_modEq_sq_iff_dvd, hN, hpq]
        simp
      · intro h
        have hdvd := (dotsFactorP_eq_of_modEq h).1
        rw [Nat.cast_zero, sub_zero, hN, hpq] at hdvd
        have hnat : q * q ∣ q := Int.natCast_dvd_natCast.mp hdvd
        have hle := Nat.le_of_dvd (by omega) hnat
        nlinarith
      · intro h
        have hdvd := (dotsFactorQ_eq_of_modEq_neg h).1
        rw [Nat.cast_zero, add_zero, hN, hpq] at hdvd
        have hnat : q * q ∣ q := Int.natCast_dvd_natCast.mp hdvd
        have hle := Nat.le_of_dvd (by omega) hnat
        nlinarith
    · rcases lt_or_gt_of_ne hpq with hlt | hgt
      · rcases hodd_p with ⟨kp, rfl⟩
        rcases hodd_q with ⟨kq, rfl⟩
        refine ⟨kp + kq + 1, kq - kp, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hN]; nlinarith
        · have : kq - kp ≤ kq := Nat.sub_le kq kp
          rw [hN]; nlinarith
        · rw [sq_modEq_sq_iff_dvd, hN]
          have hsub : ((kp + kq + 1 : ℕ) : ℤ) - ((kq - kp : ℕ) : ℤ) = (2 * kp + 1 : ℤ) := by
            omega
          have hadd : ((kp + kq + 1 : ℕ) : ℤ) + ((kq - kp : ℕ) : ℤ) = (2 * kq + 1 : ℤ) := by
            omega
          rw [hsub, hadd]
          exact ⟨1, by push_cast; ring⟩
        · intro h
          have hdvd := (dotsFactorP_eq_of_modEq h).1
          have hsub : ((kp + kq + 1 : ℕ) : ℤ) - ((kq - kp : ℕ) : ℤ) = (2 * kp + 1 : ℤ) := by
            omega
          rw [hsub, hN] at hdvd
          have hnat : (2 * kp + 1) * (2 * kq + 1) ∣ (2 * kp + 1) := by exact_mod_cast hdvd
          have hle := Nat.le_of_dvd (by omega) hnat
          nlinarith
        · intro h
          have hdvd := (dotsFactorQ_eq_of_modEq_neg h).1
          have hadd : ((kp + kq + 1 : ℕ) : ℤ) + ((kq - kp : ℕ) : ℤ) = (2 * kq + 1 : ℤ) := by
            omega
          rw [hadd, hN] at hdvd
          have hnat : (2 * kp + 1) * (2 * kq + 1) ∣ (2 * kq + 1) := by exact_mod_cast hdvd
          have hle := Nat.le_of_dvd (by omega) hnat
          nlinarith
      · rcases hodd_p with ⟨kp, rfl⟩
        rcases hodd_q with ⟨kq, rfl⟩
        refine ⟨kp + kq + 1, kp - kq, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hN]; nlinarith
        · have : kp - kq ≤ kp := Nat.sub_le kp kq
          rw [hN]; nlinarith
        · rw [sq_modEq_sq_iff_dvd, hN]
          have hsub : ((kp + kq + 1 : ℕ) : ℤ) - ((kp - kq : ℕ) : ℤ) = (2 * kq + 1 : ℤ) := by
            omega
          have hadd : ((kp + kq + 1 : ℕ) : ℤ) + ((kp - kq : ℕ) : ℤ) = (2 * kp + 1 : ℤ) := by
            omega
          rw [hsub, hadd]
          exact ⟨1, by push_cast; ring⟩
        · intro h
          have hdvd := (dotsFactorP_eq_of_modEq h).1
          have hsub : ((kp + kq + 1 : ℕ) : ℤ) - ((kp - kq : ℕ) : ℤ) = (2 * kq + 1 : ℤ) := by
            omega
          rw [hsub, hN] at hdvd
          have hnat : (2 * kp + 1) * (2 * kq + 1) ∣ (2 * kq + 1) := by exact_mod_cast hdvd
          have hle := Nat.le_of_dvd (by omega) hnat
          nlinarith
        · intro h
          have hdvd := (dotsFactorQ_eq_of_modEq_neg h).1
          have hadd : ((kp + kq + 1 : ℕ) : ℤ) + ((kp - kq : ℕ) : ℤ) = (2 * kp + 1 : ℤ) := by
            omega
          rw [hadd, hN] at hdvd
          have hnat : (2 * kp + 1) * (2 * kq + 1) ∣ (2 * kp + 1) := by exact_mod_cast hdvd
          have hle := Nat.le_of_dvd (by omega) hnat
          nlinarith
  rcases hex_nat with ⟨a, b, haN, hbN, hsq, hne_sub, hne_add⟩
  have ha_lt : a < 2 ^ bitLength N := haN.trans (lt_two_pow_bitLength N)
  have hb_lt : b < 2 ^ bitLength N := hbN.trans (lt_two_pow_bitLength N)
  let x : BitString (dotsNumVars N) := Fin.append (natToBitString (bitLength N) a)
    (natToBitString (bitLength N) b)
  have hxa : dotsCandidateA N x = a := by
    simp only [x, dotsCandidateA_append]
    exact bitStringToNat_natToBitString ha_lt
  have hxb : dotsCandidateB N x = b := by
    simp only [x, dotsCandidateB_append]
    exact bitStringToNat_natToBitString hb_lt
  refine ⟨x, hxa ▸ haN, hxb ▸ hbN, ?_, ?_⟩
  · rw [hxa, hxb, dotsLoss_eq_zero_iff_of_semiprime hp hq hN hlam (le_refl _)]
    exact ⟨hsq, hne_sub, hne_add⟩
  · rw [hxa, hxb]
    exact (dots_recovers_semiprime_factors hp hq hN hsq hne_sub hne_add).1

/-- Sharpness boundary for DoTS: when `N = 2 * p` with `p` an odd prime, no non-trivial solution
of `a^2 ≡ b^2 (mod 2 p)` exists, so `dotsLoss` is strictly positive everywhere. -/
theorem no_nontrivial_dots_of_two_mul_odd_prime {p s lam : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hlam : 0 < lam) (hs : dotsBitWidth (2 * p) ≤ s) (a b : ℤ) :
    ¬ (a ^ 2 ≡ b ^ 2 [ZMOD ((2 * p : ℕ) : ℤ)] ∧
        ¬ a ≡ b [ZMOD ((2 * p : ℕ) : ℤ)] ∧ ¬ a ≡ -b [ZMOD ((2 * p : ℕ) : ℤ)]) ∧
      0 < dotsLoss s (2 * p) lam a b := by
  have hno : ¬ (a ^ 2 ≡ b ^ 2 [ZMOD ((2 * p : ℕ) : ℤ)] ∧
      ¬ a ≡ b [ZMOD ((2 * p : ℕ) : ℤ)] ∧ ¬ a ≡ -b [ZMOD ((2 * p : ℕ) : ℤ)]) := by
    rintro ⟨hsq, hne_sub, hne_add⟩
    have hdvd : ((2 * p : ℕ) : ℤ) ∣ (a - b) * (a + b) :=
      (sq_modEq_sq_iff_dvd (2 * p) a b).mp hsq
    have h2dvd : (2 : ℤ) ∣ (a - b) * (a + b) :=
      dvd_trans ⟨(p : ℤ), by push_cast; ring⟩ hdvd
    have h2_both : (2 : ℤ) ∣ (a - b) ∧ (2 : ℤ) ∣ (a + b) := by
      have h2prime : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
      rcases h2prime.dvd_or_dvd h2dvd with h2sub | h2add
      · exact ⟨h2sub, by
          have : a + b = (a - b) + 2 * b := by ring
          rw [this]
          exact dvd_add h2sub (dvd_mul_right 2 b)⟩
      · exact ⟨by
          have : a - b = (a + b) - 2 * b := by ring
          rw [this]
          exact dvd_sub h2add (dvd_mul_right 2 b), h2add⟩
    have hpdvd : (p : ℤ) ∣ (a - b) * (a + b) :=
      dvd_trans ⟨(2 : ℤ), by push_cast; ring⟩ hdvd
    have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hcop_nat : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hodd
      simpa [Int.gcd] using hcop_nat
    rcases hp_prime.dvd_or_dvd hpdvd with hpsub | hpadd
    · have h2p : ((2 * p : ℕ) : ℤ) ∣ (a - b) := by
        simpa [Nat.cast_mul] using hcop.mul_dvd h2_both.1 hpsub
      apply hne_sub
      rw [Int.modEq_iff_dvd]
      have : b - a = -(a - b) := by ring
      rw [this, dvd_neg]
      exact h2p
    · have h2p : ((2 * p : ℕ) : ℤ) ∣ (a + b) := by
        simpa [Nat.cast_mul] using hcop.mul_dvd h2_both.2 hpadd
      apply hne_add
      rw [Int.modEq_iff_dvd]
      have : -b - a = -(a + b) := by ring
      rw [this, dvd_neg]
      exact h2p
  refine ⟨hno, ?_⟩
  by_contra h0
  have hzero : dotsLoss s (2 * p) lam a b = 0 := by omega
  exact hno ((dotsLoss_eq_zero_iff_of_semiprime Nat.prime_two hp rfl hlam hs a b).mp hzero)

/-! ### Periodicity & Exact Solution Multiplicity (§6 `main.tex:823-837`) -/

/-- Congruence periodicity of DoTS solutions (`main.tex:829-835`): shifting `a` and `b` by
arbitrary integer multiples of `N` preserves squares modulo `N` and preserves `a^2 ≡ b^2 (mod N)`.
-/
theorem dots_periodic_congruence (N : ℕ) (a b k l : ℤ) :
    (a + k * N) ^ 2 ≡ a ^ 2 [ZMOD (N : ℤ)] ∧
      (b + l * N) ^ 2 ≡ b ^ 2 [ZMOD (N : ℤ)] ∧
      (a ^ 2 ≡ b ^ 2 [ZMOD (N : ℤ)] → (a + k * N) ^ 2 ≡ (b + l * N) ^ 2 [ZMOD (N : ℤ)]) := by
  have ha : a + k * N ≡ a [ZMOD (N : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-k, by ring⟩
  have hb : b + l * N ≡ b [ZMOD (N : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-l, by ring⟩
  have ha2 : (a + k * N) ^ 2 ≡ a ^ 2 [ZMOD (N : ℤ)] := ha.pow 2
  have hb2 : (b + l * N) ^ 2 ≡ b ^ 2 [ZMOD (N : ℤ)] := hb.pow 2
  exact ⟨ha2, hb2, fun h ↦ ha2.trans (h.trans hb2.symm)⟩

/-- Shifting `(a, b)` by multiples of `N` leaves the recovered GCD factors invariant. -/
theorem dots_periodic_factors (N : ℕ) (a b k l : ℤ) :
    dotsFactorP N (a + k * N) (b + l * N) = dotsFactorP N a b ∧
      dotsFactorQ N (a + k * N) (b + l * N) = dotsFactorQ N a b := by
  constructor
  · rw [dotsFactorP_eq, dotsFactorP_eq]
    have hsub : (a + k * N) - (b + l * N) = (a - b) + (k - l) * N := by ring
    rw [hsub, ← Int.gcd_emod, Int.add_mul_emod_self_right, Int.gcd_emod]
  · rw [dotsFactorQ_eq, dotsFactorQ_eq]
    have hadd : (a + k * N) + (b + l * N) = (a + b) + (k + l) * N := by ring
    rw [hadd, ← Int.gcd_emod, Int.add_mul_emod_self_right, Int.gcd_emod]

/-- Full `(N ℤ × N ℤ)`-periodicity of the zero-loss set of `dotsLoss` for semiprimes
(`main.tex:823-837`). -/
theorem dotsLoss_eq_zero_periodic_iff {s N lam p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hN : N = p * q) (hlam : 0 < lam)
    (hs : dotsBitWidth N ≤ s) (a b k l : ℤ) :
    dotsLoss s N lam (a + k * N) (b + l * N) = 0 ↔ dotsLoss s N lam a b = 0 := by
  rw [dotsLoss_eq_zero_iff_of_semiprime hp hq hN hlam hs,
    dotsLoss_eq_zero_iff_of_semiprime hp hq hN hlam hs]
  have ha : a + k * N ≡ a [ZMOD (N : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-k, by ring⟩
  have hb : b + l * N ≡ b [ZMOD (N : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-l, by ring⟩
  have ha2 : (a + k * N) ^ 2 ≡ a ^ 2 [ZMOD (N : ℤ)] := ha.pow 2
  have hb2 : (b + l * N) ^ 2 ≡ b ^ 2 [ZMOD (N : ℤ)] := hb.pow 2
  have hnb : -(b + l * N) ≡ -b [ZMOD (N : ℤ)] := hb.neg
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨ha2.symm.trans (h1.trans hb2),
      fun h ↦ h2 (ha.trans (h.trans hb.symm)),
      fun h ↦ h3 (ha.trans (h.trans hnb.symm))⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨ha2.trans (h1.trans hb2.symm),
      fun h ↦ h2 (ha.symm.trans (h.trans hb)),
      fun h ↦ h3 (ha.symm.trans (h.trans hnb))⟩

/-- Helper: in `ZMod p` for an odd prime `p`, `x = -x ↔ x = 0`. -/
private theorem zmod_eq_neg_iff_zero {p : ℕ} (hp : p.Prime) (hodd : Odd p) (x : ZMod p) :
    x = -x ↔ x = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    have h2x : (2 : ZMod p) * x = 0 := by
      have : x + x = 0 := by
        calc x + x = x + -x := by nth_rw 2 [h]
          _ = 0 := add_neg_cancel x
      simpa [two_mul] using this
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      have h2 := hp.two_le
      have hle := Nat.le_of_dvd (by decide) hdvd
      rcases hodd with ⟨k, rfl⟩
      omega
    exact (mul_eq_zero.mp h2x).resolve_left h2ne
  · rintro rfl
    simp

/-- Helper: in `ZMod p` for an odd prime `p`, `a^2 = b^2` holds iff `a = b ∨ a = -b`. -/
private theorem zmod_sq_eq_sq_iff {p : ℕ} (hp : p.Prime) (a b : ZMod p) :
    a ^ 2 = b ^ 2 ↔ a = b ∨ a = -b := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← sub_eq_zero, sq_sub_sq, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  exact or_comm

/-- Exact multiplicity of DoTS global minimizers in `[0, N)^2` (`main.tex:823-837`): for any
semiprime `N = p * q` of distinct odd primes `p ≠ q`, there are exactly `2 (p - 1) (q - 1)` pairs
`(a, b) ∈ Fin N × Fin N` achieving `dotsLoss s N lam a b = 0`, in contrast to at most `2` global
minimizers in the Basic approach. -/
theorem card_dots_solutions_distinct_odd_primes {s N lam p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hodd_p : Odd p) (hodd_q : Odd q)
    (hne : p ≠ q) (hN : N = p * q) (hlam : 0 < lam) (hs : dotsBitWidth N ≤ s) :
    (Finset.univ.filter fun ab : Fin N × Fin N ↦
      dotsLoss s N lam (ab.1 : ℤ) (ab.2 : ℤ) = 0).card = 2 * (p - 1) * (q - 1) := by
  subst hN
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  let crt : ZMod (p * q) ≃+* ZMod p × ZMod q := ZMod.chineseRemainder hcop
  let toZMod : Fin (p * q) ≃ ZMod (p * q) := (ZMod.finEquiv (p * q)).toEquiv
  let Φ : Fin (p * q) × Fin (p * q) ≃ (ZMod p × ZMod q) × (ZMod p × ZMod q) :=
    (toZMod.trans crt.toEquiv).prodCongr (toZMod.trans crt.toEquiv)
  let P_dom : Fin (p * q) × Fin (p * q) → Prop :=
    fun ab ↦ dotsLoss s (p * q) lam (ab.1 : ℤ) (ab.2 : ℤ) = 0
  let P_cod : (ZMod p × ZMod q) × (ZMod p × ZMod q) → Prop :=
    fun u ↦ (u.1.1 = u.2.1 ∧ u.2.1 ≠ 0 ∧ u.1.2 = -u.2.2 ∧ u.2.2 ≠ 0) ∨
      (u.1.1 = -u.2.1 ∧ u.2.1 ≠ 0 ∧ u.1.2 = u.2.2 ∧ u.2.2 ≠ 0)
  have hiff : ∀ ab : Fin (p * q) × Fin (p * q), P_dom ab ↔ P_cod (Φ ab) := by
    intro ⟨a, b⟩
    dsimp only [P_dom, P_cod, Φ, Equiv.prodCongr_apply, Equiv.trans_apply, toZMod,
      RingEquiv.toEquiv_eq_coe, Equiv.coe_fn_mk]
    rw [dotsLoss_eq_zero_iff_of_semiprime hp hq rfl hlam hs]
    have ha_cast : ((a : ℤ) : ZMod (p * q)) = ZMod.finEquiv (p * q) a := by
      have hval : (((a : ℕ) : ZMod (p * q))).val = (ZMod.finEquiv (p * q) a).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, ZMod.val_finEquiv]
      simpa using ZMod.val_injective (p * q) hval
    have hb_cast : ((b : ℤ) : ZMod (p * q)) = ZMod.finEquiv (p * q) b := by
      have hval : (((b : ℕ) : ZMod (p * q))).val = (ZMod.finEquiv (p * q) b).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt, ZMod.val_finEquiv]
      simpa using ZMod.val_injective (p * q) hval
    have hsq_zmod : (a : ℤ) ^ 2 ≡ (b : ℤ) ^ 2 [ZMOD ((p * q : ℕ) : ℤ)] ↔
        (ZMod.finEquiv (p * q) a) ^ 2 = (ZMod.finEquiv (p * q) b) ^ 2 := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_pow, ha_cast, hb_cast]
    have hsub_zmod : (a : ℤ) ≡ (b : ℤ) [ZMOD ((p * q : ℕ) : ℤ)] ↔
        ZMod.finEquiv (p * q) a = ZMod.finEquiv (p * q) b := by
      rw [← ZMod.intCast_eq_intCast_iff, ha_cast, hb_cast]
    have hadd_zmod : (a : ℤ) ≡ -(b : ℤ) [ZMOD ((p * q : ℕ) : ℤ)] ↔
        ZMod.finEquiv (p * q) a = -(ZMod.finEquiv (p * q) b) := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_neg, ha_cast, hb_cast]
    rw [hsq_zmod, hsub_zmod, hadd_zmod]
    set za : ZMod (p * q) := ZMod.finEquiv (p * q) a
    set zb : ZMod (p * q) := ZMod.finEquiv (p * q) b
    have h1 : za ^ 2 = zb ^ 2 ↔ (crt za).1 ^ 2 = (crt zb).1 ^ 2 ∧ (crt za).2 ^ 2 = (crt zb).2 ^ 2 :=
      by
      constructor
      · intro h
        have h' := congrArg crt h
        rw [map_pow, map_pow] at h'
        exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
      · rintro ⟨hp', hq'⟩
        apply crt.injective
        rw [map_pow, map_pow]
        exact Prod.ext hp' hq'
    have h2 : za = zb ↔ (crt za).1 = (crt zb).1 ∧ (crt za).2 = (crt zb).2 := by
      constructor
      · intro h; rw [h]; exact ⟨rfl, rfl⟩
      · rintro ⟨hp', hq'⟩; exact crt.injective (Prod.ext hp' hq')
    have h3 : za = -zb ↔ (crt za).1 = -(crt zb).1 ∧ (crt za).2 = -(crt zb).2 := by
      constructor
      · intro h
        have h' := congrArg crt h
        rw [map_neg] at h'
        exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
      · rintro ⟨hp', hq'⟩
        apply crt.injective
        rw [map_neg]
        exact Prod.ext hp' hq'
    rw [h1, h2, h3, zmod_sq_eq_sq_iff hp, zmod_sq_eq_sq_iff hq]
    set ap := (crt za).1; set aq := (crt za).2
    set bp := (crt zb).1; set bq := (crt zb).2
    have hneg_p : bp = -bp ↔ bp = 0 := zmod_eq_neg_iff_zero hp hodd_p bp
    have hneg_q : bq = -bq ↔ bq = 0 := zmod_eq_neg_iff_zero hq hodd_q bq
    change ((ap = bp ∨ ap = -bp) ∧ (aq = bq ∨ aq = -bq)) ∧
      ¬(ap = bp ∧ aq = bq) ∧ ¬(ap = -bp ∧ aq = -bq) ↔
      (ap = bp ∧ bp ≠ 0 ∧ aq = -bq ∧ bq ≠ 0) ∨ (ap = -bp ∧ bp ≠ 0 ∧ aq = bq ∧ bq ≠ 0)
    constructor
    · rintro ⟨⟨hap | hap, haq | haq⟩, hne1, hne2⟩
      · exact absurd ⟨hap, haq⟩ hne1
      · left
        refine ⟨hap, fun h0 ↦ hne2 ⟨by rw [hap, h0, neg_zero], haq⟩, haq,
          fun h0 ↦ hne1 ⟨hap, by rw [haq, h0, neg_zero]⟩⟩
      · right
        refine ⟨hap, fun h0 ↦ hne1 ⟨by rw [hap, h0, neg_zero], haq⟩, haq,
          fun h0 ↦ hne2 ⟨hap, by rw [haq, h0, neg_zero]⟩⟩
      · exact absurd ⟨hap, haq⟩ hne2
    · rintro (⟨hap, hbp, haq, hbq⟩ | ⟨hap, hbp, haq, hbq⟩)
      · refine ⟨⟨Or.inl hap, Or.inr haq⟩, ?_, ?_⟩
        · rintro ⟨_, hqeq⟩
          exact hbq (hneg_q.mp (hqeq.symm.trans haq))
        · rintro ⟨hpeq, _⟩
          exact hbp (hneg_p.mp (hap.symm.trans hpeq))
      · refine ⟨⟨Or.inr hap, Or.inl haq⟩, ?_, ?_⟩
        · rintro ⟨hpeq, _⟩
          exact hbp (hneg_p.mp (hpeq.symm.trans hap))
        · rintro ⟨_, hqeq⟩
          exact hbq (hneg_q.mp (haq.symm.trans hqeq))
  classical
  have hcard_eq :
      (Finset.univ.filter P_dom).card = (Finset.univ.filter P_cod).card := by
    refine Finset.card_bij (fun ab _ ↦ Φ ab) ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      exact (hiff ab).mp hab
    · intro ab₁ _ ab₂ _ heq
      exact Φ.injective heq
    · intro u hu
      refine ⟨Φ.symm u, ?_, Φ.apply_symm_apply u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (hiff (Φ.symm u)).mpr (by simpa using hu)
  rw [hcard_eq]
  let A := Finset.univ.filter fun u : (ZMod p × ZMod q) × (ZMod p × ZMod q) ↦
    u.1.1 = u.2.1 ∧ u.2.1 ≠ 0 ∧ u.1.2 = -u.2.2 ∧ u.2.2 ≠ 0
  let B := Finset.univ.filter fun u : (ZMod p × ZMod q) × (ZMod p × ZMod q) ↦
    u.1.1 = -u.2.1 ∧ u.2.1 ≠ 0 ∧ u.1.2 = u.2.2 ∧ u.2.2 ≠ 0
  have hunion : Finset.univ.filter P_cod = A ∪ B := by
    ext u
    simp [P_cod, A, B]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u huA huB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at huA huB
    have heq : u.2.1 = -u.2.1 := huA.1.symm.trans huB.1
    exact huA.2.1 ((zmod_eq_neg_iff_zero hp hodd_p u.2.1).mp heq)
  let NzP := Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0)
  let NzQ := Finset.univ.filter (fun y : ZMod q ↦ y ≠ 0)
  have hNzP : NzP.card = p - 1 := by
    have hcompl : NzP = Finset.univ.erase (0 : ZMod p) := by
      ext x; simp [NzP]
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hNzQ : NzQ.card = q - 1 := by
    have hcompl : NzQ = Finset.univ.erase (0 : ZMod q) := by
      ext y; simp [NzQ]
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hcardA : A.card = (p - 1) * (q - 1) := by
    have hbij : A.card = (NzP ×ˢ NzQ).card := by
      refine Finset.card_bij (fun u _ ↦ (u.2.1, u.2.2)) ?_ ?_ ?_
      · intro u hu
        simp only [A, NzP, NzQ, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hu ⊢
        exact ⟨hu.2.1, hu.2.2.2⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        have h21 : u₁.2.1 = u₂.2.1 := congrArg Prod.fst heq
        have h22 : u₁.2.2 = u₂.2.2 := congrArg Prod.snd heq
        exact Prod.ext (Prod.ext (by rw [hu₁.1, h21, ← hu₂.1])
          (by rw [hu₁.2.2.1, h22, ← hu₂.2.2.1])) (Prod.ext h21 h22)
      · intro ⟨x, y⟩ hxy
        simp only [NzP, NzQ, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hxy
        refine ⟨((x, -y), (x, y)), ?_, rfl⟩
        simp [A, hxy.1, hxy.2]
    rw [hbij, Finset.card_product, hNzP, hNzQ]
  have hcardB : B.card = (p - 1) * (q - 1) := by
    have hbij : B.card = (NzP ×ˢ NzQ).card := by
      refine Finset.card_bij (fun u _ ↦ (u.2.1, u.2.2)) ?_ ?_ ?_
      · intro u hu
        simp only [B, NzP, NzQ, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hu ⊢
        exact ⟨hu.2.1, hu.2.2.2⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        have h21 : u₁.2.1 = u₂.2.1 := congrArg Prod.fst heq
        have h22 : u₁.2.2 = u₂.2.2 := congrArg Prod.snd heq
        exact Prod.ext (Prod.ext (by rw [hu₁.1, h21, ← hu₂.1])
          (by rw [hu₁.2.2.1, h22, ← hu₂.2.2.1])) (Prod.ext h21 h22)
      · intro ⟨x, y⟩ hxy
        simp only [NzP, NzQ, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hxy
        refine ⟨((-x, y), (x, y)), ?_, rfl⟩
        simp [B, hxy.1, hxy.2]
    rw [hbij, Finset.card_product, hNzP, hNzQ]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcardA, hcardB]
  ring

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-degenerate intended-domain witness for the DoTS approach on `N = 15 = 5 * 3` (`l_N = 4`,
`m = 8`, `λ = 15`): `(a, b) = (4, 1)` recovers `x_p = 3` and `x_q = 5` with zero loss, and there
are exactly `16 = 2 * (5 - 1) * (3 - 1)` global minimizers in `[0, 15)^2`. -/
theorem dots_nonvacuity_witness_15 :
    dotsNumVars 15 = 8 ∧
      dotsFactorP 15 4 1 = 3 ∧ dotsFactorQ 15 4 1 = 5 ∧
      dotsLoss (dotsBitWidth 15) 15 15 4 1 = 0 ∧
      (Finset.univ.filter fun ab : Fin 15 × Fin 15 ↦
        dotsLoss (dotsBitWidth 15) 15 15 (ab.1 : ℤ) (ab.2 : ℤ) = 0).card = 16 := by
  have h15 : bitLength 15 = 4 := by
    rw [bitLength_eq_size (by decide)]
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [dotsNumVars_eq, h15]
  · rw [dotsFactorP_eq]; decide
  · rw [dotsFactorQ_eq]; decide
  · rw [dotsLoss_eq_zero_iff_of_semiprime (p := 5) (q := 3) (by decide) (by decide) rfl
      (by decide) (le_refl _)]
    exact ⟨by decide, by decide, by decide⟩
  · have h := card_dots_solutions_distinct_odd_primes (s := dotsBitWidth 15) (N := 15) (lam := 15)
      (p := 5) (q := 3) (by decide) (by decide) ⟨2, rfl⟩ ⟨1, rfl⟩ (by decide) rfl (by decide)
      (le_refl _)
    simpa using h

end Papers.arxiv_2607_23727
