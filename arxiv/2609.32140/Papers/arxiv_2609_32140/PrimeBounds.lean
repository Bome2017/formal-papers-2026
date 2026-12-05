module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "Unit fractions with semiprime
   denominators: an elementary proof of Erdős Problem #306", arXiv:2609.32140,
   https://arxiv.org/abs/2609.32140. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Bertrand

/-!
# Prime Number Bounds for Erdős Problem #306

This module formalizes the prime-number estimates and absolute constants from Section 2
(`sec:inputs`) and Section 3 (`sec:reduction`) of Shisheng Li, *Unit fractions with semiprime
denominators: an elementary proof of Erdős Problem #306* (`arXiv:2609.32140`).

## Main declarations

- `cU`, `cU_def`: the reciprocal prime sum threshold `1 / 50` for primes in `(y^8, y^9]`.
- `eta`, `eta_def`, `eta_eq`: the small-target threshold `min (1 / 4) ((1 / 8) * cU) = 1 / 400`.
- `primorial_le_four_pow_nat`, `primorial_floor_le_four_rpow`: Erdős' primorial upper bound
  `∏_{p ≤ x} p ≤ 4^x`.
- `theta_two_mul_sub_theta_ge`: elementary lower bound on `θ(2n) - θ(n)` via central binomial
  coefficients.
- `eventually_div_log_le_primeCounting_sub`, `exists_primeCounting_sub_half_ge`, `chebyshev_bounds`:
  dyadic prime-counting lower bound `x / (7 log x) ≤ π(x) - π(x / 2)` for sufficiently large `x`,
  proved unconditionally under standard Lean axioms.
- `chebyshev_dyadic_of_ramanujan`: direct deduction of the dyadic prime-counting bound from
  Ramanujan's inequality `θ(x) - θ(x / 2) > x / 6 - 3 √x` for `x > 300`.
- `exists_sum_primes_Ioc_pow_eight_pow_nine_ge`: dyadic Mertens-type lower bound
  `∑_{y^8 < p ≤ y^9} 1 / p ≥ cU` for all sufficiently large `y`.

## Source correspondence

- `primorial_le_four_pow_nat`, `primorial_floor_le_four_rpow`,
  `eventually_div_log_le_primeCounting_sub`, `exists_primeCounting_sub_half_ge`,
  `chebyshev_bounds`, and `chebyshev_dyadic_of_ramanujan` formalize Lemma `\ref{lem:cheb}`
  (`sec:inputs`). The paper derives the dyadic `π(x) - π(x / 2)` bound from Ramanujan's
  inequality; `chebyshev_dyadic_of_ramanujan` captures that exact implication, while
  `chebyshev_bounds` and `exists_primeCounting_sub_half_ge` establish the same bound
  unconditionally via Erdős' central binomial factorization argument.
- `cU`, `cU_def`, and `exists_sum_primes_Ioc_pow_eight_pow_nine_ge` formalize Corollary
  `\ref{cor:mertens}` (`sec:inputs`).
- `eta`, `eta_def`, and `eta_eq` formalize the constant `η` defined at the start of Section 3
  (`sec:reduction`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32140

open Finset

/-- The reciprocal-sum lower bound constant `c_U = 1 / 50` for primes in `(y^8, y^9]`. -/
noncomputable def cU : ℝ := 1 / 50

/-- Definitional unfolding lemma for `cU`. -/
theorem cU_def : cU = 1 / 50 := rfl

/-- The small-target threshold `η = min (1 / 4) ((1 / 8) * cU)`. -/
noncomputable def eta : ℝ := min (1 / 4) ((1 / 8) * cU)

/-- Definitional unfolding lemma for `eta`. -/
theorem eta_def : eta = min (1 / 4) ((1 / 8) * cU) := rfl

/-- Evaluation of the small-target threshold `η = 1 / 400`. -/
theorem eta_eq : eta = 1 / 400 := by
  rw [eta_def, cU_def]
  norm_num

/-- Erdős' primorial bound for natural numbers: the product of primes up to `n` is at most
`4 ^ n`. -/
theorem primorial_le_four_pow_nat (n : ℕ) : primorial n ≤ 4 ^ n :=
  primorial_le_four_pow n

/-- Erdős' primorial bound for real numbers `x ≥ 2`: the product of primes up to `x` is at most
`4 ^ x`. -/
theorem primorial_floor_le_four_rpow {x : ℝ} (hx : 2 ≤ x) :
    (primorial ⌊x⌋₊ : ℝ) ≤ (4 : ℝ) ^ x := by
  calc
    (primorial ⌊x⌋₊ : ℝ)
        ≤ ((4 ^ ⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast primorial_le_four_pow ⌊x⌋₊
    _ = (4 : ℝ) ^ (⌊x⌋₊ : ℝ) := by norm_num [Real.rpow_natCast]
    _ ≤ (4 : ℝ) ^ x :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))

private lemma sum_primes_Ioc_log_eq_theta_sub {a b : ℕ} (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) =
      Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) := by
  have hθ : ∀ m : ℕ,
      Chebyshev.theta (m : ℝ) = ∑ p ∈ (Finset.Ioc 0 m).filter Nat.Prime, Real.log (p : ℝ) := by
    intro m
    rw [Chebyshev.theta, Nat.floor_natCast]
  rw [hθ b, hθ a]
  have hunion : Finset.Ioc 0 b = Finset.Ioc 0 a ∪ Finset.Ioc a b :=
    (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab).symm
  have hdisj : Disjoint ((Finset.Ioc 0 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) :=
    Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)
  rw [hunion, Finset.filter_union, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma card_primes_Ioc_eq_primeCounting_sub {a b : ℕ} (hab : a ≤ b) :
    (#((Finset.Ioc a b).filter Nat.Prime) : ℝ) =
      ((b.primeCounting : ℝ) - (a.primeCounting : ℝ)) := by
  have hpi : ∀ m : ℕ, m.primeCounting = #((Finset.Ioc 0 m).filter Nat.Prime) := by
    intro m
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]
  have hunion : Finset.Ioc 0 b = Finset.Ioc 0 a ∪ Finset.Ioc a b :=
    (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab).symm
  have hdisj : Disjoint ((Finset.Ioc 0 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) :=
    Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)
  have hnat : b.primeCounting = a.primeCounting + #((Finset.Ioc a b).filter Nat.Prime) := by
    rw [hpi b, hpi a, hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  have hle : a.primeCounting ≤ b.primeCounting := Nat.monotone_primeCounting hab
  have hsub : #((Finset.Ioc a b).filter Nat.Prime) = b.primeCounting - a.primeCounting := by
    omega
  rw [hsub, Nat.cast_sub hle]

private lemma theta_sub_theta_le {u v : ℝ} (huv : u ≤ v) (hv : 1 ≤ v) :
    Chebyshev.theta v - Chebyshev.theta u ≤
      ((Nat.floor v).primeCounting - (Nat.floor u).primeCounting : ℝ) * Real.log v := by
  have hfl : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono huv
  rw [Chebyshev.theta_eq_theta_coe_floor v, Chebyshev.theta_eq_theta_coe_floor u,
    ← sum_primes_Ioc_log_eq_theta_sub hfl, ← card_primes_Ioc_eq_primeCounting_sub hfl,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  have hpv : (p : ℝ) ≤ v := (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le (by linarith))
  exact Real.log_le_log (Nat.cast_pos.mpr hp.2.pos) hpv

private lemma centralBinom_le_prod_primes_Ioc {n : ℕ} (hn : 3 ≤ n) :
    n.centralBinom ≤
      (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) *
        (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have hn2 : 2 < n := by omega
  have hn_pos : 0 < n := by omega
  have h2n_pos : 0 < 2 * n := by omega
  let f : ℕ → ℕ := fun p => p ^ n.centralBinom.factorization p
  let P : Finset ℕ := (Finset.range (2 * n + 1)).filter Nat.Prime
  have hprodP : n.centralBinom = ∏ p ∈ P, f p := by
    rw [← n.prod_pow_factorization_centralBinom]
    refine (Finset.prod_filter_of_ne fun p _ hp => ?_).symm
    contrapose hp
    change p ^ n.centralBinom.factorization p = 1
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hp, pow_zero]
  rw [hprodP, ← Finset.prod_filter_mul_prod_filter_not P (n < ·)]
  have hhi : ∏ p ∈ P.filter (n < ·), f p ≤
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
    have hset : P.filter (n < ·) = (Finset.Ioc n (2 * n)).filter Nat.Prime := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h3, by omega⟩, h2⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by omega, h3⟩, h1⟩⟩
    rw [hset]
    refine Finset.prod_le_prod fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpsq : 2 * n < p ^ 2 := by
      calc
        2 * n < n * n := by nlinarith
        _ < p * p := Nat.mul_lt_mul'' hp.1.1 hp.1.1
        _ = p ^ 2 := (sq p).symm
    have hfac : n.centralBinom.factorization p ≤ 1 :=
      Nat.factorization_choose_le_one hpsq
    exact (Nat.pow_le_pow_right hp.2.pos hfac).trans (pow_one p).le
  let Q : Finset ℕ := (P.filter (fun p => ¬ n < p)).filter (· ≤ 2 * n / 3)
  have hlo_eq : ∏ p ∈ P.filter (fun p => ¬ n < p), f p = ∏ p ∈ Q, f p := by
    refine (Finset.prod_subset (Finset.filter_subset _ _) fun p hp hnp => ?_).symm
    simp only [P, Finset.mem_filter, Finset.mem_range, not_and] at hp hnp
    have hle_div : ¬ p ≤ 2 * n / 3 := fun h => hnp hp h
    have hlt : 2 * n < 3 * p := by omega
    have hle : p ≤ n := by omega
    change p ^ n.centralBinom.factorization p = 1
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn2 hle hlt, pow_zero]
  rw [hlo_eq, ← Finset.prod_filter_mul_prod_filter_not Q (· ≤ Nat.sqrt (2 * n))]
  have hsmall : ∏ p ∈ Q.filter (· ≤ Nat.sqrt (2 * n)), f p ≤ (2 * n) ^ Nat.sqrt (2 * n) := by
    have hterm : ∀ p ∈ Q.filter (· ≤ Nat.sqrt (2 * n)), f p ≤ 2 * n := fun p _ =>
      Nat.pow_factorization_choose_le h2n_pos
    refine (Finset.prod_le_prod hterm).trans ?_
    rw [Finset.prod_const]
    have hcard : #(Q.filter (· ≤ Nat.sqrt (2 * n))) ≤ Nat.sqrt (2 * n) := by
      have hsub : Q.filter (· ≤ Nat.sqrt (2 * n)) ⊆ Finset.Icc 1 (Nat.sqrt (2 * n)) := by
        intro p hp
        simp only [Q, P, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1.1.1.2.pos, hp.2⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact Nat.pow_le_pow_right h2n_pos hcard
  have hmid : ∏ p ∈ Q.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n)), f p ≤ 4 ^ (2 * n / 3) := by
    refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    have hterm : ∀ p ∈ Q.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n)), f p ≤ p := by
      intro p hp
      simp only [Q, P, Finset.mem_filter, Finset.mem_range] at hp
      have hpsq : 2 * n < p ^ 2 := Nat.sqrt_lt'.mp (not_le.mp hp.2)
      have hfac : n.centralBinom.factorization p ≤ 1 := Nat.factorization_choose_le_one hpsq
      exact (Nat.pow_le_pow_right hp.1.1.1.2.pos hfac).trans (pow_one p).le
    refine (Finset.prod_le_prod hterm).trans ?_
    rw [primorial]
    refine Finset.prod_le_prod_of_subset_of_one_le ?_ fun p hp _ =>
      (Finset.mem_filter.mp hp).2.one_lt.le
    intro p hp
    simp only [Q, P, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨Nat.lt_succ_of_le hp.1.2, hp.1.1.1.2⟩
  calc
    (∏ p ∈ P.filter (n < ·), f p) *
        ((∏ p ∈ Q.filter (· ≤ Nat.sqrt (2 * n)), f p) *
          (∏ p ∈ Q.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n)), f p))
        ≤ (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) *
            ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) :=
          Nat.mul_le_mul hhi (Nat.mul_le_mul hsmall hmid)
    _ = (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) *
          (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by ring

/-- Lower bound on `θ(2n) - θ(n)` for `n ≥ 3` via Erdős' central binomial estimate. -/
theorem theta_two_mul_sub_theta_ge {n : ℕ} (hn : 3 ≤ n) :
    (2 * Real.log 2 / 3) * (n : ℝ) - Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) -
      Real.log (n : ℝ) ≤ Chebyshev.theta (2 * (n : ℝ)) - Chebyshev.theta (n : ℝ) := by
  obtain h3 | hn4 := eq_or_lt_of_le hn
  · subst h3
    norm_num
    have hθ : 0 ≤ Chebyshev.theta 6 - Chebyshev.theta 3 :=
      sub_nonneg.mpr (Chebyshev.theta_mono (by norm_num))
    have h1 : 2 * Real.log 2 = Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    have h2 : Real.log 4 ≤ Real.log 6 :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h3 : Real.log 6 ≤ Real.sqrt 6 * Real.log 6 :=
      le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) (Real.one_le_sqrt.mpr (by norm_num))
    have h4 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  have hcb_lt : 4 ^ n < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n hn4
  have hcb_le := centralBinom_le_prod_primes_Ioc hn
  have hnat : 4 ^ n <
      n * ((∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) *
        (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) :=
    lt_of_lt_of_le hcb_lt (Nat.mul_le_mul_left n hcb_le)
  have hreal : ((4 ^ n : ℕ) : ℝ) <
      ((n * ((∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) *
        (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hnat
  push_cast at hreal
  have hlog : Real.log ((4 : ℝ) ^ n) <
      Real.log ((n : ℝ) * ((∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, (p : ℝ)) *
        (2 * (n : ℝ)) ^ Nat.sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3))) :=
    Real.log_lt_log (by positivity) hreal
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hprod_ne : (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, (p : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp =>
      Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  have hpow1_ne : (2 * (n : ℝ)) ^ Nat.sqrt (2 * n) ≠ 0 := by positivity
  have hpow2_ne : (4 : ℝ) ^ (2 * n / 3) ≠ 0 := by positivity
  rw [Real.log_pow, Real.log_mul hn_ne (mul_ne_zero (mul_ne_zero hprod_ne hpow1_ne) hpow2_ne),
    Real.log_mul (mul_ne_zero hprod_ne hpow1_ne) hpow2_ne,
    Real.log_mul hprod_ne hpow1_ne, Real.log_pow, Real.log_pow] at hlog
  have hprod_log : Real.log (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, (p : ℝ)) =
      Chebyshev.theta (2 * (n : ℝ)) - Chebyshev.theta (n : ℝ) := by
    rw [Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero]
    have h := sum_primes_Ioc_log_eq_theta_sub (show n ≤ 2 * n by omega)
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  have hsqrt_le : (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) ≤
      Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) := by
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast Real.nat_sqrt_le_real_sqrt) ?_
    refine Real.log_nonneg ?_
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hdiv_le : ((2 * n / 3 : ℕ) : ℝ) * Real.log 4 ≤ (2 * (n : ℝ) / 3) * Real.log 4 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.cast_div_le) (Real.log_nonneg (by norm_num))
  rw [hprod_log] at hlog
  rw [hlog4] at hlog hdiv_le
  linarith

private lemma log_le_four_mul_rpow_quarter {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
  have hu : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht _
  have h1 : Real.log (t ^ (1 / 4 : ℝ)) ≤ t ^ (1 / 4 : ℝ) - 1 := Real.log_le_sub_one_of_pos hu
  rw [Real.log_rpow ht] at h1
  linarith

private lemma div_log_le_primeCounting_sub_of_large {x : ℝ} (hx : (2 : ℝ) ^ 32 ≤ x) :
    x / (7 * Real.log x) ≤
      ((Nat.floor x).primeCounting : ℝ) - ((Nat.floor (x / 2)).primeCounting : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx8 : 8 ≤ x := le_trans (by norm_num) hx
  set n : ℕ := ⌊x / 2⌋₊
  have hn_ge : 4 ≤ n := by
    rw [Nat.le_floor_iff (by positivity)]
    linarith
  have hn_lt : x / 2 - 1 < (n : ℝ) := Nat.sub_one_lt_floor (x / 2)
  have hn_le : (n : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
  have h2n_le_x : 2 * (n : ℝ) ≤ x := by linarith
  have hn_le_x : (n : ℝ) ≤ x := by linarith
  have hθ_ge := theta_two_mul_sub_theta_ge (by omega : 3 ≤ n)
  have hθ_le : Chebyshev.theta (2 * (n : ℝ)) - Chebyshev.theta (n : ℝ) ≤
      (((2 * n).primeCounting : ℝ) - (n.primeCounting : ℝ)) * Real.log (2 * (n : ℝ)) := by
    have h1 : (n : ℝ) ≤ 2 * (n : ℝ) := by linarith
    have h2 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge
      linarith
    have h := theta_sub_theta_le h1 h2
    have hfl1 : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
    have hfl2 : ⌊2 * (n : ℝ)⌋₊ = 2 * n := by
      rw [show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    rwa [hfl1, hfl2] at h
  have h2n_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge
    linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge
    linarith
  have hlog2n_pos : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg h2n_ge1
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpi_diff : ((2 * n).primeCounting : ℝ) - (n.primeCounting : ℝ) ≤
      ((Nat.floor x).primeCounting : ℝ) - ((Nat.floor (x / 2)).primeCounting : ℝ) := by
    have h2n_fl : 2 * n ≤ ⌊x⌋₊ := by
      rw [Nat.le_floor_iff hx_pos.le]
      exact_mod_cast h2n_le_x
    have hmono : (2 * n).primeCounting ≤ ⌊x⌋₊.primeCounting :=
      Nat.monotone_primeCounting h2n_fl
    have hmono_cast : ((2 * n).primeCounting : ℝ) ≤ (⌊x⌋₊.primeCounting : ℝ) :=
      Nat.cast_le.mpr hmono
    change ((2 * n).primeCounting : ℝ) - (n.primeCounting : ℝ) ≤
      (⌊x⌋₊.primeCounting : ℝ) - (n.primeCounting : ℝ)
    linarith
  have hpi_nonneg : 0 ≤ ((2 * n).primeCounting : ℝ) - (n.primeCounting : ℝ) := by
    have : n.primeCounting ≤ (2 * n).primeCounting :=
      Nat.monotone_primeCounting (by omega)
    have : (n.primeCounting : ℝ) ≤ ((2 * n).primeCounting : ℝ) := Nat.cast_le.mpr this
    linarith
  have hθ_le_x : Chebyshev.theta (2 * (n : ℝ)) - Chebyshev.theta (n : ℝ) ≤
      (((Nat.floor x).primeCounting : ℝ) - ((Nat.floor (x / 2)).primeCounting : ℝ)) *
        Real.log x := by
    calc
      Chebyshev.theta (2 * (n : ℝ)) - Chebyshev.theta (n : ℝ)
          ≤ (((2 * n).primeCounting : ℝ) - (n.primeCounting : ℝ)) * Real.log (2 * (n : ℝ)) := hθ_le
      _ ≤ (((Nat.floor x).primeCounting : ℝ) - ((Nat.floor (x / 2)).primeCounting : ℝ)) *
            Real.log (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hpi_diff hlog2n_pos
      _ ≤ (((Nat.floor x).primeCounting : ℝ) - ((Nat.floor (x / 2)).primeCounting : ℝ)) *
            Real.log x := by
          refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2n_le_x) ?_
          linarith
  have hmain_term : (Real.log 2 / 3) * x - 2 * Real.log 2 / 3 ≤
      (2 * Real.log 2 / 3) * (n : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith
  have hsqrt_term : Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) ≤
      Real.sqrt x * Real.log x :=
    mul_le_mul (Real.sqrt_le_sqrt h2n_le_x) (Real.log_le_log (by positivity) h2n_le_x)
      hlog2n_pos (Real.sqrt_nonneg x)
  have hlogn_term : Real.log (n : ℝ) ≤ Real.log x :=
    Real.log_le_log (by positivity) hn_le_x
  set u : ℝ := x ^ (1 / 4 : ℝ)
  have hu_ge : (256 : ℝ) ≤ u := by
    calc
      (256 : ℝ) = ((2 : ℝ) ^ 32) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hx (by norm_num)
  have hu_pos : 0 < u := by linarith
  have hu4 : u ^ 4 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hsqrt_u : Real.sqrt x = u ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hlogx_u : Real.log x ≤ 4 * u := log_le_four_mul_rpow_quarter hx_pos
  have herr_bound : Real.sqrt x * Real.log x + Real.log x + 2 * Real.log 2 / 3 ≤
      (1 / 12 : ℝ) * x := by
    have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have h1 : Real.sqrt x * Real.log x ≤ u ^ 2 * (4 * u) := by
      rw [hsqrt_u]
      exact mul_le_mul_of_nonneg_left hlogx_u (by positivity)
    have h2 : u ^ 2 * (4 * u) + 4 * u + 2 * Real.log 2 / 3 ≤ 6 * u ^ 3 := by
      nlinarith
    have h3 : 6 * u ^ 3 ≤ (1 / 12 : ℝ) * u ^ 4 := by
      nlinarith
    have h4 : (1 / 12 : ℝ) * u ^ 4 = (1 / 12 : ℝ) * x := by rw [hu4]
    linarith
  have hc_ge : (1 / 7 + 1 / 12 : ℝ) ≤ Real.log 2 / 3 := by
    have := Real.log_two_gt_d9
    linarith
  have hx7 : x / 7 ≤
      (((Nat.floor x).primeCounting : ℝ) - ((Nat.floor (x / 2)).primeCounting : ℝ)) *
        Real.log x := by
    have h1 : (1 / 7 + 1 / 12 : ℝ) * x ≤ (Real.log 2 / 3) * x :=
      mul_le_mul_of_nonneg_right hc_ge hx_pos.le
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- For all sufficiently large `x`, `x / (7 log x) ≤ π(x) - π(x / 2)`. -/
theorem eventually_div_log_le_primeCounting_sub :
    ∀ᶠ x : ℝ in Filter.atTop,
      x / (7 * Real.log x) ≤
        ((Nat.floor x).primeCounting : ℝ) - ((Nat.floor (x / 2)).primeCounting : ℝ) :=
  Filter.eventually_atTop.mpr ⟨(2 : ℝ) ^ 32, fun _ hx => div_log_le_primeCounting_sub_of_large hx⟩

/-- Existence of an explicit threshold `X₀ ≥ 2` beyond which `x / (7 log x) ≤ π(x) - π(x / 2)`. -/
theorem exists_primeCounting_sub_half_ge :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        x / (7 * Real.log x) ≤
          ((Nat.floor x).primeCounting : ℝ) - ((Nat.floor (x / 2)).primeCounting : ℝ) :=
  ⟨(2 : ℝ) ^ 32, by norm_num, fun _ hx => div_log_le_primeCounting_sub_of_large hx⟩

/-- Combined Chebyshev-type prime bounds used in the construction. -/
theorem chebyshev_bounds :
    (∀ x : ℝ, 2 ≤ x → (primorial ⌊x⌋₊ : ℝ) ≤ (4 : ℝ) ^ x) ∧
      (∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
        x / (7 * Real.log x) ≤
          ((Nat.floor x).primeCounting : ℝ) - ((Nat.floor (x / 2)).primeCounting : ℝ)) :=
  ⟨fun _ hx => primorial_floor_le_four_rpow hx,
    let ⟨X₀, _, hX₀⟩ := exists_primeCounting_sub_half_ge
    ⟨X₀, hX₀⟩⟩

/-- Deduction of the dyadic prime-counting lower bound directly from Ramanujan's inequality
`θ(x) - θ(x / 2) > x / 6 - 3 √x` for `x > 300`. -/
theorem chebyshev_dyadic_of_ramanujan
    (hRam : ∀ x : ℝ, 300 < x →
      x / 6 - 3 * Real.sqrt x < Chebyshev.theta x - Chebyshev.theta (x / 2)) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      x / (7 * Real.log x) ≤
        ((Nat.floor x).primeCounting : ℝ) - ((Nat.floor (x / 2)).primeCounting : ℝ) := by
  refine ⟨16000, fun x hx => ?_⟩
  have h300 : 300 < x := by linarith
  have hr : x / 6 - 3 * Real.sqrt x < Chebyshev.theta x - Chebyshev.theta (x / 2) := hRam x h300
  have hsqrt : 126 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  have hquad : 3 * Real.sqrt x ≤ x / 42 := by nlinarith
  have hθ_ge : x / 7 ≤ Chebyshev.theta x - Chebyshev.theta (x / 2) := by linarith
  have hθ_le : Chebyshev.theta x - Chebyshev.theta (x / 2) ≤
      ((Nat.floor x).primeCounting - (Nat.floor (x / 2)).primeCounting : ℝ) * Real.log x :=
    theta_sub_theta_le (by linarith) (by linarith)
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma log_div_succ_le_inv {j : ℕ} (hj : 1 ≤ j) :
    Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ≤ (1 : ℝ) / j := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hdiv_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) / (j : ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos hdiv_pos
  rw [Real.log_div (by positivity) hj_pos.ne'] at h
  have h_eq : ((j + 1 : ℕ) : ℝ) / (j : ℝ) - 1 = (1 : ℝ) / j := by
    push_cast
    field_simp
    ring
  linarith

private lemma sum_inv_Icc_ge_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ ∑ j ∈ Finset.Icc a b, (1 : ℝ) / j := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  rw [Real.log_div (by positivity) ha_pos.ne']
  have htel :
      ∑ j ∈ Finset.Icc a b, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
        Real.log ((b + 1 : ℕ) : ℝ) - Real.log (a : ℝ) :=
    Finset.sum_Icc_sub hab (fun k => Real.log (k : ℝ))
  rw [← htel]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  exact log_div_succ_le_inv (le_trans ha hj.1)

/-- Dyadic Mertens-type lower bound: for all sufficiently large integers `y`, the sum of `1 / p`
over primes `p ∈ (y^8, y^9]` is at least `cU = 1 / 50`. -/
theorem exists_sum_primes_Ioc_pow_eight_pow_nine_ge :
    ∃ y₀ : ℕ, 2 ≤ y₀ ∧
      ∀ y : ℕ, y₀ ≤ y →
        cU ≤ ∑ p ∈ (Finset.Ioc (y ^ 8) (y ^ 9)).filter Nat.Prime, (1 : ℝ) / p := by
  obtain ⟨X₀, _, hX₀⟩ := exists_primeCounting_sub_half_ge
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt X₀ (by norm_num : (1 : ℝ) < 2)
  refine ⟨max (2 ^ 20) (2 ^ K), le_trans (by norm_num) (le_max_left _ _), fun y hy => ?_⟩
  have hy20 : 2 ^ 20 ≤ y := le_trans (le_max_left _ _) hy
  have hyK : 2 ^ K ≤ y := le_trans (le_max_right _ _) hy
  have hy2 : 2 ≤ y := le_trans (by norm_num) hy20
  have hy_pos : 0 < y := by omega
  set J₁ : ℕ := Nat.log 2 (2 * y ^ 8) + 1
  set J₂ : ℕ := Nat.log 2 (y ^ 9)
  have hJ₁_ge1 : 1 ≤ J₁ := Nat.le_add_left 1 _
  have hKJ₁ : K ≤ J₁ := by
    have hpow : 2 ^ K ≤ 2 * y ^ 8 := by
      calc
        2 ^ K ≤ y := hyK
        _ ≤ y ^ 8 := Nat.le_self_pow (by norm_num) y
        _ ≤ 2 * y ^ 8 := Nat.le_mul_of_pos_left _ zero_lt_two
    exact le_trans (Nat.le_log_of_pow_le one_lt_two hpow) (Nat.le_add_right _ 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hy_real_pos : (0 : ℝ) < y := Nat.cast_pos.mpr hy_pos
  have hL_ge : (20 : ℝ) ≤ Real.log (y : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow_real : (2 : ℝ) ^ 20 ≤ (y : ℝ) := by exact_mod_cast hy20
    have hlog_pow := Real.log_le_log (by norm_num) hpow_real
    rw [Real.log_pow] at hlog_pow
    simpa using hlog_pow
  have hJ₁_ub : (J₁ : ℝ) ≤ 8 * (Real.log (y : ℝ) / Real.log 2) + 2 := by
    have hpow : 2 ^ Nat.log 2 (2 * y ^ 8) ≤ 2 * y ^ 8 :=
      Nat.pow_log_le_self 2 (by positivity)
    have hpow_r : (2 : ℝ) ^ Nat.log 2 (2 * y ^ 8) ≤ 2 * (y : ℝ) ^ 8 := by exact_mod_cast hpow
    have hlog_le := Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_le
    norm_num at hlog_le
    have hmul_eq : (1 + 8 * (Real.log (y : ℝ) / Real.log 2)) * Real.log 2 =
        Real.log 2 + 8 * Real.log (y : ℝ) := by
      rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hlog2_pos.ne']
    have hmul_le : (Nat.log 2 (2 * y ^ 8) : ℝ) * Real.log 2 ≤
        (1 + 8 * (Real.log (y : ℝ) / Real.log 2)) * Real.log 2 := by
      linarith
    have hdiv : (Nat.log 2 (2 * y ^ 8) : ℝ) ≤ 1 + 8 * (Real.log (y : ℝ) / Real.log 2) :=
      le_of_mul_le_mul_right hmul_le hlog2_pos
    have hJ₁_cast : (J₁ : ℝ) = (Nat.log 2 (2 * y ^ 8) : ℝ) + 1 := by push_cast [J₁]; ring
    linarith
  have hJ₂_lb : 9 * (Real.log (y : ℝ) / Real.log 2) < ((J₂ + 1 : ℕ) : ℝ) := by
    have hpow : y ^ 9 < 2 ^ (J₂ + 1) := Nat.lt_pow_succ_log_self one_lt_two (y ^ 9)
    have hpow_r : (y : ℝ) ^ 9 < (2 : ℝ) ^ (J₂ + 1) := by exact_mod_cast hpow
    have hlog_lt := Real.log_lt_log (by positivity) hpow_r
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    have hmul_lt : (9 * (Real.log (y : ℝ) / Real.log 2)) * Real.log 2 <
        ((J₂ + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [mul_assoc, div_mul_cancel₀ _ hlog2_pos.ne']
      exact_mod_cast hlog_lt
    exact lt_of_mul_lt_mul_right hmul_lt hlog2_pos.le
  have hratio_ineq : 10 * (J₁ : ℝ) < 9 * ((J₂ + 1 : ℕ) : ℝ) := by
    nlinarith
  have hJ₁_le_J₂ : J₁ ≤ J₂ := by
    have h9 : 9 * (J₁ : ℝ) < 9 * ((J₂ + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < J₁ := Nat.cast_pos.mpr hJ₁_ge1
      linarith
    have hlt_r : (J₁ : ℝ) < ((J₂ + 1 : ℕ) : ℝ) := lt_of_mul_lt_mul_left h9 (by norm_num)
    have hlt_n : J₁ < J₂ + 1 := by exact_mod_cast hlt_r
    omega
  let B : ℕ → Finset ℕ := fun j => (Finset.Ioc (2 ^ (j - 1)) (2 ^ j)).filter Nat.Prime
  have hB_sub : ∀ j ∈ Finset.Icc J₁ J₂, B j ⊆ (Finset.Ioc (y ^ 8) (y ^ 9)).filter Nat.Prime := by
    intro j hj p hp
    rw [Finset.mem_Icc] at hj
    simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    refine ⟨⟨?_, ?_⟩, hp.2⟩
    · have hlt : 2 * y ^ 8 < 2 ^ (Nat.log 2 (2 * y ^ 8) + 1) :=
        Nat.lt_pow_succ_log_self one_lt_two (2 * y ^ 8)
      have hj1 : Nat.log 2 (2 * y ^ 8) ≤ j - 1 := by omega
      have hpow_le : 2 ^ Nat.log 2 (2 * y ^ 8) ≤ 2 ^ (j - 1) :=
        Nat.pow_le_pow_right (by norm_num) hj1
      have h2_eq : 2 ^ (Nat.log 2 (2 * y ^ 8) + 1) = 2 * 2 ^ Nat.log 2 (2 * y ^ 8) := by
        rw [pow_succ']
      have hy8_lt : y ^ 8 < 2 ^ (j - 1) := by omega
      exact lt_trans hy8_lt hp.1.1
    · have hpow_le1 : 2 ^ j ≤ 2 ^ J₂ := Nat.pow_le_pow_right (by norm_num) hj.2
      have hpow_le2 : 2 ^ J₂ ≤ y ^ 9 := Nat.pow_log_le_self 2 (by positivity)
      exact le_trans hp.1.2 (le_trans hpow_le1 hpow_le2)
  have hB_disj : Set.PairwiseDisjoint (Finset.Icc J₁ J₂ : Set ℕ) B := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : 2 ^ j₁ ≤ 2 ^ (j₂ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le hle)
    · have hle : 2 ^ j₂ ≤ 2 ^ (j₁ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact (Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le hle)).symm
  have hsum_blocks :
      ∑ j ∈ Finset.Icc J₁ J₂, ∑ p ∈ B j, (1 : ℝ) / p ≤
        ∑ p ∈ (Finset.Ioc (y ^ 8) (y ^ 9)).filter Nat.Prime, (1 : ℝ) / p := by
    rw [← Finset.sum_biUnion hB_disj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hB_sub) ?_
    intro p _ _
    positivity
  have hblock_lb : ∀ j ∈ Finset.Icc J₁ J₂,
      (1 / (7 * Real.log 2)) * ((1 : ℝ) / j) ≤ ∑ p ∈ B j, (1 : ℝ) / p := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 : 1 ≤ j := le_trans hJ₁_ge1 hj.1
    have hpow_le : 2 ^ (j - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcard : (#(B j) : ℝ) = ((2 ^ j).primeCounting : ℝ) - ((2 ^ (j - 1)).primeCounting : ℝ) :=
      card_primes_Ioc_eq_primeCounting_sub hpow_le
    have hKj : K ≤ j := le_trans hKJ₁ hj.1
    have hx_ge : X₀ ≤ ((2 ^ j : ℕ) : ℝ) := by
      have h1 : X₀ ≤ (2 : ℝ) ^ K := hK.le
      have h2 : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num) hKj
      exact_mod_cast le_trans h1 h2
    have hpi_lb := hX₀ ((2 ^ j : ℕ) : ℝ) hx_ge
    have hfl1 : ⌊((2 ^ j : ℕ) : ℝ)⌋₊ = 2 ^ j := Nat.floor_natCast _
    have hfl2 : ⌊((2 ^ j : ℕ) : ℝ) / 2⌋₊ = 2 ^ (j - 1) := by
      have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
      have hdiv : ((2 ^ j : ℕ) : ℝ) / 2 = ((2 ^ (j - 1) : ℕ) : ℝ) := by
        rw [h2j]
        push_cast
        ring
      rw [hdiv, Nat.floor_natCast]
    rw [hfl1, hfl2, ← hcard] at hpi_lb
    have hterm_lb : ∀ p ∈ B j, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ (1 : ℝ) / p := by
      intro p hp
      simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.2.pos
      have hp_le : (p : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := Nat.cast_le.mpr hp.1.2
      exact one_div_le_one_div_of_le hp_pos hp_le
    have hsum_ge : (#(B j) : ℝ) * ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) ≤ ∑ p ∈ B j, (1 : ℝ) / p := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hterm_lb
    have hlog_eq : Real.log ((2 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
      push_cast
      rw [Real.log_pow]
    have h2j_ne : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
    have hcalc : (1 / (7 * Real.log 2)) * ((1 : ℝ) / j) ≤
        (#(B j) : ℝ) * ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by
      have h1 : (((2 ^ j : ℕ) : ℝ) / (7 * Real.log ((2 ^ j : ℕ) : ℝ))) *
          ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) = (1 / (7 * Real.log 2)) * ((1 : ℝ) / j) := by
        rw [hlog_eq]
        field_simp
      rw [← h1]
      exact mul_le_mul_of_nonneg_right hpi_lb (by positivity)
    exact le_trans hcalc hsum_ge
  have htel_ge : Real.log (10 / 9 : ℝ) ≤ ∑ j ∈ Finset.Icc J₁ J₂, (1 : ℝ) / j := by
    have hratio : (10 / 9 : ℝ) ≤ ((J₂ + 1 : ℕ) : ℝ) / (J₁ : ℝ) := by
      have hJ₁_pos : (0 : ℝ) < J₁ := Nat.cast_pos.mpr hJ₁_ge1
      rw [div_le_div_iff₀ (by norm_num) hJ₁_pos]
      linarith
    have hlog_mono : Real.log (10 / 9 : ℝ) ≤ Real.log (((J₂ + 1 : ℕ) : ℝ) / (J₁ : ℝ)) :=
      Real.log_le_log (by norm_num) hratio
    exact le_trans hlog_mono (sum_inv_Icc_ge_log_div hJ₁_ge1 hJ₁_le_J₂)
  have hlog10_9 : (1 / 10 : ℝ) ≤ Real.log (10 / 9 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 10)
    have hinv : Real.log (10 / 9 : ℝ) = - Real.log (9 / 10 : ℝ) := by
      rw [← Real.log_inv]
      norm_num
    linarith
  have hconst : cU ≤ (1 / (7 * Real.log 2)) * (1 / 10 : ℝ) := by
    rw [cU_def]
    have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hdenom : 7 * Real.log 2 < 49 / 10 := by linarith
    have h7log_pos : 0 < 7 * Real.log 2 := by positivity
    have h1 : (1 / (49 / 10 : ℝ)) ≤ 1 / (7 * Real.log 2) :=
      one_div_le_one_div_of_le h7log_pos hdenom.le
    linarith
  calc
    cU ≤ (1 / (7 * Real.log 2)) * (1 / 10 : ℝ) := hconst
    _ ≤ (1 / (7 * Real.log 2)) * (∑ j ∈ Finset.Icc J₁ J₂, (1 : ℝ) / j) :=
        mul_le_mul_of_nonneg_left (le_trans hlog10_9 htel_ge) (by positivity)
    _ = ∑ j ∈ Finset.Icc J₁ J₂, (1 / (7 * Real.log 2)) * ((1 : ℝ) / j) := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.Icc J₁ J₂, ∑ p ∈ B j, (1 : ℝ) / p := Finset.sum_le_sum hblock_lb
    _ ≤ ∑ p ∈ (Finset.Ioc (y ^ 8) (y ^ 9)).filter Nat.Prime, (1 : ℝ) / p := hsum_blocks

end Papers.arxiv_2609_32140
