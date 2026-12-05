module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Classifying Groups of
   Certain Orders", arXiv:2606.25230 (v1), https://arxiv.org/abs/2606.25230. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.GroupEnumeration
public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2606_25230.HolderFormula

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
import PaperLib.NumberTheory.Sieve.TwoStepPrime

/-!
# Prime Sieve and Hölder Lower Bounds for Squarefree Group Enumeration

This module isolates the analytic number theory and sieve bounds used in the lower-bound half of
the Erdős–Murty–Murty theorem in Section 7 of *Classifying Groups of Certain Orders* by Shihan
Kanungo (`arXiv:2606.25230v1`, lines 560–562), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Totient-ratio tail bounds**: logarithmic upper bounds on `∑_{d ≤ M} (d / φ(d))^2 / d` and
   `∑_{a ≤ A} (2a / φ(2a))^2 / a`.
2. **Two-step prime sieve bound (`badLargeFactor_sum_le`)**: upper bound on primes
   `q ∈ (x^{1-α}, x]` such that `q - 1` has a prime factor `r > x^{1-α}`.
3. **Brun–Titchmarsh prime-power bounds (`badLargeSq_sum_le`, `badSmallPow_sum_le`)**: upper bounds
   on primes `q ≤ x` with `p^2 ∣ q - 1` (`p > P₀`) or `p^e ∣ q - 1` (`p ≤ P₀`, `p^e > B₀`).
4. **Prime Number Theorem interval count (`exists_prime_interval_card_ge`)** and **Hölder product
   lower bound (`holder_lower_bound_of_prime_set`)**.

## Main declarations

- `Papers.arxiv_2606_25230.badLargeFactor_sum_le`: two-step prime sieve bound on large factors
  of `q - 1`.
- `Papers.arxiv_2606_25230.badLargeSq_sum_le`: Brun–Titchmarsh and divisor bound on large prime
  squares dividing `q - 1`.
- `Papers.arxiv_2606_25230.badSmallPow_sum_le`: Brun–Titchmarsh bound on small prime powers
  exceeding `B₀` dividing `q - 1`.
- `Papers.arxiv_2606_25230.exists_prime_interval_card_ge`: asymptotic lower bound
  `(3 / 4) * (x / log x)` for primes in `(x^{1-α}, x]`.
- `Papers.arxiv_2606_25230.holder_lower_bound_of_prime_set`: squarefreeness and logarithmic lower
  bound on `Group.numGroups (P * M)` from Hölder's formula.

## Source correspondence

- `groups.tex` Section 7 (`\section{Further Results and
  Conjectures}`, lines 560–562): prime-counting and sieve ingredients for the Erdős–Murty–Murty
  theorem `M = 1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_25230

/-! ### Analytic Tail Estimates for Bad Primes -/

/-- Logarithmic bound `∑_{d=1}^M (d / φ(d))^2 / d ≤ 3 C_{1/10}^3 (log M + 1)` for `M ≥ 1`. -/
private lemma sum_Icc_div_totient_sq_div_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, ((d : ℝ) / (d.totient : ℝ)) ^ 2 / (d : ℝ) ≤
      3 * (Nat.divisorRpowBoundConst (1 / 10)) ^ 3 * (Real.log (M : ℝ) + 1) := by
  have h1 : ∑ d ∈ Finset.Icc 1 M, ((d : ℝ) / (d.totient : ℝ)) ^ 2 / (d : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 M, ∑ a ∈ d.divisors,
        ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) * (1 / ((a * (d / a) : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    calc ((d : ℝ) / (d.totient : ℝ)) ^ 2 / (d : ℝ)
        ≤ (∑ a ∈ d.divisors, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) / (d : ℝ) :=
          div_le_div_of_nonneg_right (Nat.div_totient_sq_le_sum_divisors hd_pos.ne')
            (Nat.cast_nonneg d)
      _ = ∑ a ∈ d.divisors,
            ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) * (1 / ((a * (d / a) : ℕ) : ℝ)) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha), one_div]
  rw [Nat.sum_Icc_sum_divisors M (fun a q ↦
    ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) * (1 / ((a * q : ℕ) : ℝ)))] at h1
  let f : ℕ → ℝ := fun a ↦ (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2
  have h2 : ∑ a ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 (M / a),
      ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) * (1 / ((a * q : ℕ) : ℝ)) ≤
      (∑ a ∈ Finset.Icc 1 M, f a) * (∑ q ∈ Finset.Icc 1 M, 1 / (q : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    calc ∑ q ∈ Finset.Icc 1 (M / a),
          ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) * (1 / ((a * q : ℕ) : ℝ))
        = f a * ∑ q ∈ Finset.Icc 1 (M / a), 1 / (q : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          dsimp [f]; push_cast; ring
      _ ≤ f a * ∑ q ∈ Finset.Icc 1 M, 1 / (q : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.div_le_self M a)) fun _ _ _ ↦ by positivity)
            (by dsimp [f]; positivity)
  set C := Nat.divisorRpowBoundConst (1 / 10)
  have hC_pos : 0 < C := Nat.divisorRpowBoundConst_pos (by norm_num)
  have hf_sum : ∑ a ∈ Finset.Icc 1 M, f a ≤ 3 * C ^ 3 := by
    calc ∑ a ∈ Finset.Icc 1 M, f a
        ≤ ∑ a ∈ Finset.Icc 1 M, C ^ 3 * (1 / ((a : ℝ) * Real.sqrt a)) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
          have h8 : (8 : ℝ) ^ a.primeFactors.card ≤ (a.divisors.card : ℝ) ^ 3 := by
            calc (8 : ℝ) ^ a.primeFactors.card = ((2 : ℝ) ^ a.primeFactors.card) ^ 3 := by
                  rw [← pow_mul, mul_comm, pow_mul]; norm_num
              _ ≤ (a.divisors.card : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity)
                  (by exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors (by omega)) 3
          have hdiv3 : (a.divisors.card : ℝ) ^ 3 ≤ C ^ 3 * Real.sqrt a := by
            have hpow3 := pow_le_pow_left₀ (Nat.cast_nonneg _)
              (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow
                (by norm_num : (0 : ℝ) < 1 / 10) a) 3
            rw [mul_pow, ← Real.rpow_natCast ((a : ℝ) ^ (1 / 10 : ℝ)) 3,
              ← Real.rpow_mul ha_pos.le] at hpow3
            have hrpow_le : (a : ℝ) ^ ((1 / 10 : ℝ) * (3 : ℕ)) ≤ Real.sqrt a := by
              rw [Real.sqrt_eq_rpow]
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha1) (by norm_num)
            exact hpow3.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
          dsimp [f]
          calc (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2
              ≤ (a.divisors.card : ℝ) ^ 3 / (a : ℝ) ^ 2 := by gcongr
            _ ≤ (C ^ 3 * Real.sqrt a) / (a : ℝ) ^ 2 := by gcongr
            _ = C ^ 3 * (1 / ((a : ℝ) * Real.sqrt a)) := by
                have hsp : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
                field_simp [ha_pos.ne', hsp.ne']; nlinarith [Real.mul_self_sqrt ha_pos.le]
      _ = C ^ 3 * ∑ a ∈ Finset.Icc 1 M, 1 / ((a : ℝ) * Real.sqrt a) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C ^ 3 * 3 :=
          mul_le_mul_of_nonneg_left (Real.sum_Icc_one_inv_mul_sqrt_le M) (by positivity)
      _ = 3 * C ^ 3 := by ring
  have hmul := mul_le_mul hf_sum (Nat.sum_Icc_inv_le_log_add_one hM)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  exact h1.trans (h2.trans (by simpa only [one_div] using hmul))

/-- Even-indexed totient-ratio sum bound
`∑_{a=1}^A (2a / φ(2a))^2 / a ≤ 6 C_{1/10}^3 (log(2A) + 1)`. -/
private lemma sum_Icc_two_mul_div_totient_sq_div_le {A : ℕ} (hA : 1 ≤ A) :
    ∑ a ∈ Finset.Icc 1 A, ((2 * (a : ℝ)) / ((2 * a).totient : ℝ)) ^ 2 * (1 / (a : ℝ)) ≤
      6 * (Nat.divisorRpowBoundConst (1 / 10)) ^ 3 * (Real.log ((2 * A : ℕ) : ℝ) + 1) := by
  have hrew : ∑ a ∈ Finset.Icc 1 A,
      ((2 * (a : ℝ)) / ((2 * a).totient : ℝ)) ^ 2 * (1 / (a : ℝ)) =
      2 * ∑ a ∈ Finset.Icc 1 A,
        ((((2 * a : ℕ) : ℝ) / ((2 * a).totient : ℝ)) ^ 2 / ((2 * a : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
    have htot_ne : (((2 * a).totient : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.mul_pos (by decide) ha1)).ne'
    push_cast; field_simp [ha_pos.ne', htot_ne]
  have hsub : (Finset.Icc 1 A).image (fun a ↦ 2 * a) ⊆ Finset.Icc 1 (2 * A) := by
    intro d hd; rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
    rcases Finset.mem_Icc.mp ha with ⟨ha1, haA⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun a : ℕ ↦ 2 * a) (Finset.Icc 1 A) :=
    fun _ _ _ _ h ↦ Nat.mul_left_cancel (by decide : 0 < 2) h
  have hsum_le : ∑ a ∈ Finset.Icc 1 A,
      ((((2 * a : ℕ) : ℝ) / ((2 * a).totient : ℝ)) ^ 2 / ((2 * a : ℕ) : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 (2 * A), ((d : ℝ) / (d.totient : ℝ)) ^ 2 / (d : ℝ) := by
    rw [← Finset.sum_image (f := fun d : ℕ ↦ ((d : ℝ) / (d.totient : ℝ)) ^ 2 / (d : ℝ))
      (g := fun a : ℕ ↦ 2 * a) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  rw [hrew]
  calc 2 * ∑ a ∈ Finset.Icc 1 A,
        ((((2 * a : ℕ) : ℝ) / ((2 * a).totient : ℝ)) ^ 2 / ((2 * a : ℕ) : ℝ))
      ≤ 2 * ∑ d ∈ Finset.Icc 1 (2 * A), ((d : ℝ) / (d.totient : ℝ)) ^ 2 / (d : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ ≤ 2 * (3 * (Nat.divisorRpowBoundConst (1 / 10)) ^ 3 * (Real.log ((2 * A : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_div_totient_sq_div_le (by omega)) (by norm_num)
    _ = 6 * (Nat.divisorRpowBoundConst (1 / 10)) ^ 3 * (Real.log ((2 * A : ℕ) : ℝ) + 1) := by ring

/-- Telescoping step `1 / (a + 1)^2 ≤ 1 / a - 1 / (a + 1)` for `a ≥ 1`. -/
private lemma inv_sq_succ_le_inv_sub {a : ℕ} (ha : 1 ≤ a) :
    1 / (((a + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
  have hdiff : 1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ) = 1 / ((a : ℝ) * ((a + 1 : ℕ) : ℝ)) := by
    push_cast; field_simp [ha_pos.ne', ha1_pos.ne']; ring
  rw [hdiff]; refine one_div_le_one_div_of_le (mul_pos ha_pos ha1_pos) ?_
  push_cast; nlinarith

/-- Telescoping tail bound `∑_{k = A + 1}^B 1 / k^2 ≤ 1 / A` for `A ≥ 1`. -/
private lemma sum_Icc_inv_sq_tail_le {A : ℕ} (hA : 1 ≤ A) (B : ℕ) :
    ∑ k ∈ Finset.Icc (A + 1) B, (1 / ((k : ℝ) ^ 2)) ≤ 1 / (A : ℝ) := by
  rcases lt_or_ge B (A + 1) with hlt | hge
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hstrong : ∀ m : ℕ,
        ∑ k ∈ Finset.Icc (A + 1) (A + 1 + m), (1 / ((k : ℝ) ^ 2)) ≤
          1 / (A : ℝ) - 1 / ((A + 1 + m : ℕ) : ℝ) := by
      intro m; induction m with
      | zero => simpa using inv_sq_succ_le_inv_sub hA
      | succ m ih =>
        rw [show A + 1 + (m + 1) = (A + 1 + m) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
        linarith [inv_sq_succ_le_inv_sub (by omega : 1 ≤ A + 1 + m)]
    exact (hstrong m).trans (by linarith [show (0 : ℝ) ≤ 1 / ((A + 1 + m : ℕ) : ℝ) by positivity])

/-- Two-step prime sieve bound for primes `q ≤ x` such that `q - 1` has a prime factor
`r > x ^ (1 - α)`. -/
theorem badLargeFactor_sum_le {x α : ℝ} (hx : 16 ≤ x) (hα0 : 0 < α) (hα_le : α ≤ 1 / 4)
    (hxα2 : 2 ≤ x ^ α) (hlogx_α : 1 ≤ α * Real.log x) :
    ((((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime).filter
      (fun q ↦ ∃ r ∈ (q - 1).primeFactors, ⌊x ^ (1 - α)⌋₊ < r)).card : ℝ) ≤
      (2 ^ 16 * (16 / 9 : ℝ) * 18 * (Nat.divisorRpowBoundConst (1 / 10)) ^ 3 * α) *
        (x / Real.log x) := by
  classical
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsub : ((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime).filter
      (fun q ↦ ∃ r ∈ (q - 1).primeFactors, ⌊x ^ (1 - α)⌋₊ < r) ⊆
      (Finset.Icc 1 ⌊x ^ α⌋₊).biUnion (fun a ↦
        ((Finset.Ioc 0 ⌊x / (a : ℝ)⌋₊).filter (Nat.IsTwoStepPrime a 1)).image
          (fun r ↦ a * r + 1)) := by
    intro q hq; rcases Finset.mem_filter.mp hq with ⟨hqA, r, hr_pf, hr_gt_fl⟩
    have hr_gt : x ^ (1 - α) < (r : ℝ) :=
      (Nat.floor_lt (Real.rpow_nonneg hx_pos.le _)).mp hr_gt_fl
    rcases Finset.mem_filter.mp hqA with ⟨hqI, hq_prime⟩
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_pf
    have hq2 := hq_prime.two_le; let a : ℕ := (q - 1) / r
    have har : a * r = q - 1 := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hr_pf)
    have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun ha0 ↦ by rw [ha0, zero_mul] at har; omega
    have hq_le_x : (q : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Ioc.mp hqI).2
    have h1a_pos : 0 < x ^ (1 - α) := Real.rpow_pos_of_pos hx_pos (1 - α)
    have ha_le : (a : ℝ) ≤ x ^ α := by
      have har_lt : (a : ℝ) * x ^ (1 - α) < x := by
        have har_eq : ((a * r : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [har, Nat.cast_sub (by omega), Nat.cast_one]
        have har_lt_r : (a : ℝ) * x ^ (1 - α) < (a : ℝ) * (r : ℝ) :=
          mul_lt_mul_of_pos_left hr_gt (Nat.cast_pos.mpr ha_pos)
        push_cast at har_eq; linarith
      have hdiv : x / x ^ (1 - α) = x ^ α := by
        conv_lhs => arg 1; rw [← Real.rpow_one x]
        rw [← Real.rpow_sub hx_pos]; congr 1; ring
      rw [← hdiv, le_div_iff₀ h1a_pos]; exact har_lt.le
    have hr_le_div : (r : ℝ) ≤ x / (a : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr ha_pos)]
      have har_le_q : ((a * r : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : a * r ≤ q)
      push_cast at har_le_q; linarith
    have h2step : Nat.IsTwoStepPrime a 1 r := by
      rw [Nat.isTwoStepPrime_iff]
      have hq_eq : (a : ℤ) * (r : ℤ) + 1 = (q : ℤ) := by exact_mod_cast (by omega : a * r + 1 = q)
      exact ⟨hr_prime, by rw [hq_eq]; exact_mod_cast hq_prime.pos,
        by rw [hq_eq, Int.natAbs_natCast]; exact hq_prime⟩
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha_pos,
      (Nat.le_floor_iff (Real.rpow_nonneg hx_pos.le α)).mpr ha_le⟩,
      Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨hr_prime.pos, (Nat.le_floor_iff (by positivity)).mpr hr_le_div⟩, h2step⟩, by omega⟩⟩
  have hcard_nat : (((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime).filter
      (fun q ↦ ∃ r ∈ (q - 1).primeFactors, ⌊x ^ (1 - α)⌋₊ < r)).card ≤
      ∑ a ∈ Finset.Icc 1 ⌊x ^ α⌋₊, Nat.twoStepPrimeCount a 1 (x / (a : ℝ)) := by
    calc (((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime).filter
          (fun q ↦ ∃ r ∈ (q - 1).primeFactors, ⌊x ^ (1 - α)⌋₊ < r)).card
        ≤ ((Finset.Icc 1 ⌊x ^ α⌋₊).biUnion (fun a ↦
            ((Finset.Ioc 0 ⌊x / (a : ℝ)⌋₊).filter (Nat.IsTwoStepPrime a 1)).image
              (fun r ↦ a * r + 1))).card := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ Finset.Icc 1 ⌊x ^ α⌋₊,
            (((Finset.Ioc 0 ⌊x / (a : ℝ)⌋₊).filter (Nat.IsTwoStepPrime a 1)).image
              (fun r ↦ a * r + 1)).card := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ Finset.Icc 1 ⌊x ^ α⌋₊, Nat.twoStepPrimeCount a 1 (x / (a : ℝ)) :=
          Finset.sum_le_sum fun a _ ↦ by rw [Nat.twoStepPrimeCount_def]; exact Finset.card_image_le
  have hA1 : 1 ≤ ⌊x ^ α⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ x ^ α))
  have hsplit_X : x = x ^ (1 - α) * x ^ α := by
    rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
  have hX1a_ge : x ^ (3 / 4 : ℝ) ≤ x ^ (1 - α) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hX34_ge4 : 4 ≤ x ^ (3 / 4 : ℝ) := by
    have h16_34 : (4 : ℝ) ≤ (16 : ℝ) ^ (3 / 4 : ℝ) := by
      calc (4 : ℝ) = ((4 : ℝ) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (16 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity)
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (4 / 3 : ℝ) ≤ 2)).trans
              (by norm_num)) (by norm_num)
    linarith [Real.rpow_le_rpow (by norm_num) hx (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have hsum1 : ∑ a ∈ Finset.Icc 1 ⌊x ^ α⌋₊, (Nat.twoStepPrimeCount a 1 (x / (a : ℝ)) : ℝ) ≤
      2 ^ 16 * (x / ((3 / 4 : ℝ) * Real.log x) ^ 2) *
        ∑ a ∈ Finset.Icc 1 ⌊x ^ α⌋₊,
          ((2 * (a : ℝ)) / ((2 * a).totient : ℝ)) ^ 2 * (1 / (a : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha ↦ ?_
    rcases Finset.mem_Icc.mp ha with ⟨ha1, haA⟩
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
    have ha_le : (a : ℝ) ≤ x ^ α := (Nat.le_floor_iff (Real.rpow_nonneg hx_pos.le α)).mp haA
    have hxa_ge : x ^ (1 - α) ≤ x / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      calc x ^ (1 - α) * (a : ℝ) ≤ x ^ (1 - α) * x ^ α :=
            mul_le_mul_of_nonneg_left ha_le (Real.rpow_nonneg hx_pos.le _)
        _ = x := hsplit_X.symm
    have hlog_xa : (3 / 4 : ℝ) * Real.log x ≤ Real.log (x / (a : ℝ)) :=
      (Real.log_rpow hx_pos (3 / 4 : ℝ)).symm.trans_le
        (Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) (hX1a_ge.trans hxa_ge))
    have h2step := Nat.twoStepPrimeCount_le (k := a) ha1 (r := 1) one_ne_zero
      (by linarith : (3 : ℝ) ≤ x / (a : ℝ))
    simp only [Int.natAbs_one, mul_one, Nat.cast_mul, Nat.cast_ofNat] at h2step
    have hden : ((3 / 4 : ℝ) * Real.log x) ^ 2 ≤ (Real.log (x / (a : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlog_xa 2
    calc (Nat.twoStepPrimeCount a 1 (x / (a : ℝ)) : ℝ)
        ≤ (2 : ℝ) ^ 16 * ((2 * (a : ℝ)) / ((2 * a).totient : ℝ)) ^ 2 *
            ((x / (a : ℝ)) / (Real.log (x / (a : ℝ))) ^ 2) := h2step
      _ ≤ (2 : ℝ) ^ 16 * ((2 * (a : ℝ)) / ((2 * a).totient : ℝ)) ^ 2 *
            ((x / (a : ℝ)) / ((3 / 4 : ℝ) * Real.log x) ^ 2) := by gcongr
      _ = 2 ^ 16 * (x / ((3 / 4 : ℝ) * Real.log x) ^ 2) *
            (((2 * (a : ℝ)) / ((2 * a).totient : ℝ)) ^ 2 * (1 / (a : ℝ))) := by ring
  have hlog2A : Real.log ((2 * ⌊x ^ α⌋₊ : ℕ) : ℝ) + 1 ≤ 3 * α * Real.log x := by
    have h2A_le : ((2 * ⌊x ^ α⌋₊ : ℕ) : ℝ) ≤ x ^ (2 * α) := by
      have hfl : (⌊x ^ α⌋₊ : ℝ) ≤ x ^ α := Nat.floor_le (Real.rpow_nonneg hx_pos.le α)
      calc ((2 * ⌊x ^ α⌋₊ : ℕ) : ℝ) = 2 * (⌊x ^ α⌋₊ : ℝ) := by push_cast; ring
        _ ≤ x ^ α * x ^ α := by nlinarith
        _ = x ^ (2 * α) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
    have h1 : Real.log ((2 * ⌊x ^ α⌋₊ : ℕ) : ℝ) ≤ 2 * α * Real.log x :=
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * ⌊x ^ α⌋₊)) h2A_le).trans_eq
        (Real.log_rpow hx_pos (2 * α))
    linarith
  have hC_nn : 0 ≤ Nat.divisorRpowBoundConst (1 / 10) :=
    (Nat.divisorRpowBoundConst_pos (by norm_num)).le
  calc ((((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime).filter
        (fun q ↦ ∃ r ∈ (q - 1).primeFactors, ⌊x ^ (1 - α)⌋₊ < r)).card : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 ⌊x ^ α⌋₊, (Nat.twoStepPrimeCount a 1 (x / (a : ℝ)) : ℝ) := by
        exact_mod_cast hcard_nat
    _ ≤ 2 ^ 16 * (x / ((3 / 4 : ℝ) * Real.log x) ^ 2) *
          (6 * (Nat.divisorRpowBoundConst (1 / 10)) ^ 3 * (3 * α * Real.log x)) :=
        hsum1.trans (mul_le_mul_of_nonneg_left
          ((sum_Icc_two_mul_div_totient_sq_div_le hA1).trans
            (mul_le_mul_of_nonneg_left hlog2A (by positivity))) (by positivity))
    _ = (2 ^ 16 * (16 / 9 : ℝ) * 18 * (Nat.divisorRpowBoundConst (1 / 10)) ^ 3 * α) *
          (x / Real.log x) := by field_simp [hlogx_pos.ne']; ring

/-- Brun–Titchmarsh and trivial multiple bound for primes `q ≤ x` with `p ^ 2 ∣ q - 1` for some
prime `p > P₀`. -/
theorem badLargeSq_sum_le {x α : ℝ} (hx : 16 ≤ x) {P₀ : ℕ} (hP₀ : 10 ≤ P₀)
    (hP₀_x4 : (P₀ : ℝ) + 4 ≤ x ^ (1 / 4 : ℝ)) :
    ((((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime).filter
      (fun q ↦ ∃ p ∈ (q - 1).primeFactors, P₀ < p ∧ p ^ 2 ∣ q - 1)).card : ℝ) ≤
      (36 / (P₀ : ℝ)) * (x / Real.log x) + 2 * x ^ (3 / 4 : ℝ) := by
  classical
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let S := ((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime).filter
    (fun q ↦ ∃ p ∈ (q - 1).primeFactors, P₀ < p ∧ p ^ 2 ∣ q - 1)
  let S₁ := S.filter
    (fun q ↦ ∃ p ∈ (q - 1).primeFactors, P₀ < p ∧ (p : ℝ) ≤ x ^ (1 / 4 : ℝ) ∧ p ^ 2 ∣ q - 1)
  let S₂ := S.filter
    (fun (q : ℕ) ↦ ∃ p ∈ (q - 1).primeFactors, x ^ (1 / 4 : ℝ) < (p : ℝ) ∧ p ^ 2 ∣ q - 1)
  have hcov : S ⊆ S₁ ∪ S₂ := by
    intro q hq; rcases Finset.mem_filter.mp hq with ⟨hqA, p, hp_pf, hpP₀, hp2⟩
    rcases le_or_gt (p : ℝ) (x ^ (1 / 4 : ℝ)) with hle | hgt
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, p, hp_pf, hpP₀, hle, hp2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, p, hp_pf, hgt, hp2⟩)
  have hS₁_sub : S₁ ⊆ ((Finset.Icc (P₀ + 1) ⌊x ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime).biUnion
      (fun p ↦ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun q ↦ q.Prime ∧ (q : ℤ) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)])) := by
    intro q hq; rcases Finset.mem_filter.mp hq with ⟨hqS, p, hp_pf, hpP₀, hpx4, hp2⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hqS).1 with ⟨hqI, hq_prime⟩
    have hq2 := hq_prime.two_le
    have hmod : (q : ℤ) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
      change (q : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)]
      rw [Int.natCast_modEq_iff]; exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr hp2).symm
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨by omega, (Nat.le_floor_iff (Real.rpow_nonneg hx_pos.le _)).mpr hpx4⟩, hp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_prime.pos, (Finset.mem_Ioc.mp hqI).2⟩,
        hq_prime, hmod⟩⟩
  have hS₂_sub : S₂ ⊆ (Finset.Icc (⌊x ^ (1 / 4 : ℝ)⌋₊ + 1) ⌊x ^ (1 / 2 : ℝ)⌋₊).biUnion
      (fun p ↦ ((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ p ^ 2 ∣ m)).image (fun m ↦ m + 1)) := by
    intro q hq; rcases Finset.mem_filter.mp hq with ⟨hqS, p, hp_pf, hpx4, hp2⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hqS).1 with ⟨hqI, hq_prime⟩
    have hq2 := hq_prime.two_le
    have hq_le_x : (q : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Ioc.mp hqI).2
    have hp2_le_x : ((p ^ 2 : ℕ) : ℝ) ≤ x :=
      (Nat.cast_le.mpr ((Nat.le_of_dvd (by omega) hp2).trans (by omega))).trans hq_le_x
    have hp_le_sqrt : (p : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_sq (Nat.cast_nonneg p)).symm.trans_le
        (Real.sqrt_le_sqrt (by simpa using hp2_le_x))
    have hp_lo : ⌊x ^ (1 / 4 : ℝ)⌋₊ + 1 ≤ p := by
      have : ⌊x ^ (1 / 4 : ℝ)⌋₊ < p := (Nat.floor_lt (Real.rpow_nonneg hx_pos.le _)).mpr hpx4; omega
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr
      ⟨hp_lo, (Nat.le_floor_iff (Real.rpow_nonneg hx_pos.le _)).mpr hp_le_sqrt⟩,
      Finset.mem_image.mpr ⟨q - 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, (by omega : q - 1 ≤ q).trans (Finset.mem_Ioc.mp hqI).2⟩,
          hp2⟩, by omega⟩⟩
  have hA4 : 1 ≤ ⌊x ^ (1 / 4 : ℝ)⌋₊ :=
    Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ x ^ (1 / 4 : ℝ)))
  have hsum2a : (S₁.card : ℝ) ≤ (36 / (P₀ : ℝ)) * (x / Real.log x) := by
    have hS₁_nat : S₁.card ≤
        ∑ p ∈ (Finset.Icc (P₀ + 1) ⌊x ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime,
          Nat.primeCountingMod x (p ^ 2) 1 := by
      simp_rw [Nat.primeCountingMod_def]
      exact (Finset.card_le_card hS₁_sub).trans Finset.card_biUnion_le
    have hpt : ∀ p ∈ (Finset.Icc (P₀ + 1) ⌊x ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime,
        (Nat.primeCountingMod x (p ^ 2) 1 : ℝ) ≤
          36 * (x / Real.log x) * (1 / ((p : ℝ) ^ 2)) := by
      intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
      have hp_le : (p : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
        (Nat.le_floor_iff (Real.rpow_nonneg hx_pos.le _)).mp (Finset.mem_Icc.mp hpI).2
      have hp2_le : ((p ^ 2 : ℕ) : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
        calc ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) ^ 2 := by push_cast; ring
          _ ≤ (x ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2
          _ = x ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hx_pos.le]; norm_num
      have hp2_lt : ((p ^ 2 : ℕ) : ℝ) < x := by
        have h1 : x ^ (1 / 2 : ℝ) < x ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
        rw [Real.rpow_one] at h1; linarith
      have htot_ge : (1 / 2 : ℝ) * (p : ℝ) ^ 2 ≤ (((p ^ 2).totient : ℕ) : ℝ) := by
        rw [Nat.totient_prime_pow hp_pr (by decide : 1 ≤ 2)]
        have hp2_ge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
        rw [Nat.cast_mul, Nat.cast_pow, pow_one, Nat.cast_sub hp_pr.one_le, Nat.cast_one]
        nlinarith
      have hlog_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / ((p ^ 2 : ℕ) : ℝ)) := by
        have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp_pr.pos 2)
        have hdiv_ge : x ^ (1 / 2 : ℝ) ≤ x / ((p ^ 2 : ℕ) : ℝ) := by
          rw [le_div_iff₀ hp2_pos]
          calc x ^ (1 / 2 : ℝ) * ((p ^ 2 : ℕ) : ℝ)
              ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left hp2_le (Real.rpow_nonneg hx_pos.le _)
            _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
        exact (Real.log_rpow hx_pos (1 / 2 : ℝ)).symm.trans_le
          (Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hdiv_ge)
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
      calc (Nat.primeCountingMod x (p ^ 2) 1 : ℝ)
          ≤ 9 * (x / ((((p ^ 2).totient : ℕ) : ℝ) *
              Real.log (x / ((p ^ 2 : ℕ) : ℝ)))) :=
            Nat.primeCountingMod_le_nine_mul_div (n := p ^ 2)
              (Nat.one_le_pow 2 p hp_pr.pos) 1 hp2_lt
        _ ≤ 9 * (x / (((1 / 2 : ℝ) * (p : ℝ) ^ 2) * ((1 / 2 : ℝ) * Real.log x))) := by gcongr
        _ = 36 * (x / Real.log x) * (1 / ((p : ℝ) ^ 2)) := by
            field_simp [hp_pos.ne', hlogx_pos.ne']; ring
    calc (S₁.card : ℝ)
        ≤ ∑ p ∈ (Finset.Icc (P₀ + 1) ⌊x ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime,
            (Nat.primeCountingMod x (p ^ 2) 1 : ℝ) := by exact_mod_cast hS₁_nat
      _ ≤ ∑ p ∈ (Finset.Icc (P₀ + 1) ⌊x ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime,
            36 * (x / Real.log x) * (1 / ((p : ℝ) ^ 2)) := Finset.sum_le_sum hpt
      _ ≤ ∑ p ∈ Finset.Icc (P₀ + 1) ⌊x ^ (1 / 4 : ℝ)⌋₊,
            36 * (x / Real.log x) * (1 / ((p : ℝ) ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = 36 * (x / Real.log x) *
            ∑ p ∈ Finset.Icc (P₀ + 1) ⌊x ^ (1 / 4 : ℝ)⌋₊, (1 / ((p : ℝ) ^ 2)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 36 * (x / Real.log x) * (1 / (P₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_tail_le (by omega) _) (by positivity)
      _ = (36 / (P₀ : ℝ)) * (x / Real.log x) := by ring
  have hsum2b : (S₂.card : ℝ) ≤ 2 * x ^ (3 / 4 : ℝ) := by
    have hS₂_nat : S₂.card ≤
        ∑ p ∈ Finset.Icc (⌊x ^ (1 / 4 : ℝ)⌋₊ + 1) ⌊x ^ (1 / 2 : ℝ)⌋₊,
          ((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ p ^ 2 ∣ m)).card :=
      (Finset.card_le_card hS₂_sub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))
    have hfl_ge : (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) ≤ (⌊x ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by
      have h1 : x ^ (1 / 4 : ℝ) - 1 < (⌊x ^ (1 / 4 : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _; linarith
    calc (S₂.card : ℝ)
        ≤ ∑ p ∈ Finset.Icc (⌊x ^ (1 / 4 : ℝ)⌋₊ + 1) ⌊x ^ (1 / 2 : ℝ)⌋₊,
            (((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ p ^ 2 ∣ m)).card : ℝ) := by exact_mod_cast hS₂_nat
      _ ≤ ∑ p ∈ Finset.Icc (⌊x ^ (1 / 4 : ℝ)⌋₊ + 1) ⌊x ^ (1 / 2 : ℝ)⌋₊,
            x / ((p ^ 2 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (by have := (Finset.mem_Icc.mp hp).1; omega)
          exact Nat.card_filter_dvd_Icc_le hp1 hx_pos.le
      _ = x * ∑ p ∈ Finset.Icc (⌊x ^ (1 / 4 : ℝ)⌋₊ + 1) ⌊x ^ (1 / 2 : ℝ)⌋₊,
            (1 / ((p : ℝ) ^ 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; push_cast; ring
      _ ≤ x * (1 / (⌊x ^ (1 / 4 : ℝ)⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_tail_le hA4 _) hx_pos.le
      _ ≤ x * (1 / ((1 / 2 : ℝ) * x ^ (1 / 4 : ℝ))) := by gcongr
      _ = 2 * (x / x ^ (1 / 4 : ℝ)) := by ring
      _ = 2 * x ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_one_sub' hx_pos.le (by norm_num : (1 : ℝ) - 1 / 4 ≠ 0)]; norm_num
  have hS_card : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le S₁ S₂)
  linarith

/-- Brun–Titchmarsh bound for primes `q ≤ x` where some prime `p ≤ P₀` satisfies
`p ^ (Nat.log p B₀ + 1) ∣ q - 1`. -/
theorem badSmallPow_sum_le {x α : ℝ} (hx : 16 ≤ x) {P₀ B₀ : ℕ}
    (hB₀ : 10 ≤ B₀) (hPB_x2 : (P₀ : ℝ) * (B₀ : ℝ) + 4 ≤ x ^ (1 / 2 : ℝ)) :
    ((((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime).filter
      (fun q ↦ ∃ p ∈ Nat.primesLE P₀, p ^ (Nat.log p B₀ + 1) ∣ q - 1)).card : ℝ) ≤
      (36 * (P₀ : ℝ) / (B₀ : ℝ)) * (x / Real.log x) := by
  classical
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hB₀_pos : (0 : ℝ) < (B₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : ((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime).filter
      (fun q ↦ ∃ p ∈ Nat.primesLE P₀, p ^ (Nat.log p B₀ + 1) ∣ q - 1) ⊆
      (Nat.primesLE P₀).biUnion (fun p ↦ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun q ↦ q.Prime ∧ (q : ℤ) ≡ 1 [ZMOD ((p ^ (Nat.log p B₀ + 1) : ℕ) : ℤ)])) := by
    intro q hq; rcases Finset.mem_filter.mp hq with ⟨hqA, p, hpP₀, hpe₀⟩
    rcases Finset.mem_filter.mp hqA with ⟨hqI, hq_prime⟩
    have hq2 := hq_prime.two_le
    have hmod : (q : ℤ) ≡ 1 [ZMOD ((p ^ (Nat.log p B₀ + 1) : ℕ) : ℤ)] := by
      change (q : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD ((p ^ (Nat.log p B₀ + 1) : ℕ) : ℤ)]
      rw [Int.natCast_modEq_iff]; exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr hpe₀).symm
    exact Finset.mem_biUnion.mpr ⟨p, hpP₀, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hq_prime.pos, (Finset.mem_Ioc.mp hqI).2⟩, hq_prime, hmod⟩⟩
  have hnat : (((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime).filter
      (fun q ↦ ∃ p ∈ Nat.primesLE P₀, p ^ (Nat.log p B₀ + 1) ∣ q - 1)).card ≤
      ∑ p ∈ Nat.primesLE P₀, Nat.primeCountingMod x (p ^ (Nat.log p B₀ + 1)) 1 := by
    simp_rw [Nat.primeCountingMod_def]
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hpt : ∀ p ∈ Nat.primesLE P₀,
      (Nat.primeCountingMod x (p ^ (Nat.log p B₀ + 1)) 1 : ℝ) ≤
        (36 / (B₀ : ℝ)) * (x / Real.log x) := by
    intro p hp; have hp_pr : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_le_P₀ : p ≤ P₀ := (Nat.mem_primesLE.mp hp).1
    set e := Nat.log p B₀ + 1
    have he1 : 1 ≤ e := Nat.succ_le_succ (Nat.zero_le _)
    have hpe_gt : B₀ < p ^ e := Nat.lt_pow_succ_log_self hp_pr.one_lt B₀
    have hpe_le : ((p ^ e : ℕ) : ℝ) ≤ (P₀ : ℝ) * (B₀ : ℝ) := by
      have hnat_pe : p ^ e ≤ B₀ * P₀ :=
        (pow_succ p (Nat.log p B₀)).trans_le
          (Nat.mul_le_mul (Nat.pow_log_le_self p (by omega)) hp_le_P₀)
      exact_mod_cast (hnat_pe.trans (mul_comm B₀ P₀).le)
    have hpe_lt : ((p ^ e : ℕ) : ℝ) < x := by
      have h1 : x ^ (1 / 2 : ℝ) < x ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      rw [Real.rpow_one] at h1; linarith
    have htot_ge : (B₀ : ℝ) / 2 ≤ (((p ^ e).totient : ℕ) : ℝ) := by
      rw [Nat.totient_prime_pow hp_pr he1]
      have hp2 := hp_pr.two_le
      have hnat_b : B₀ ≤ 2 * (p ^ (e - 1) * (p - 1)) := by
        calc B₀ ≤ p ^ e := hpe_gt.le
          _ = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he1]
          _ ≤ p ^ (e - 1) * (2 * (p - 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (p ^ (e - 1) * (p - 1)) := by ring
      have hcast : (B₀ : ℝ) ≤ ((2 * (p ^ (e - 1) * (p - 1)) : ℕ) : ℝ) := by exact_mod_cast hnat_b
      rw [Nat.cast_mul, Nat.cast_ofNat] at hcast; linarith
    have hlog_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / ((p ^ e : ℕ) : ℝ)) := by
      have hpe_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp_pr.pos e)
      have hdiv_ge : x ^ (1 / 2 : ℝ) ≤ x / ((p ^ e : ℕ) : ℝ) := by
        rw [le_div_iff₀ hpe_pos]
        calc x ^ (1 / 2 : ℝ) * ((p ^ e : ℕ) : ℝ)
            ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx_pos.le _)
          _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
      exact (Real.log_rpow hx_pos (1 / 2 : ℝ)).symm.trans_le
        (Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hdiv_ge)
    calc (Nat.primeCountingMod x (p ^ e) 1 : ℝ)
        ≤ 9 * (x / ((((p ^ e).totient : ℕ) : ℝ) *
            Real.log (x / ((p ^ e : ℕ) : ℝ)))) :=
          Nat.primeCountingMod_le_nine_mul_div (n := p ^ e) (Nat.one_le_pow e p hp_pr.pos) 1 hpe_lt
      _ ≤ 9 * (x / (((B₀ : ℝ) / 2) * ((1 / 2 : ℝ) * Real.log x))) := by gcongr
      _ = (36 / (B₀ : ℝ)) * (x / Real.log x) := by
          field_simp [hB₀_pos.ne', hlogx_pos.ne']; ring
  have hcard_P₀ : ((Nat.primesLE P₀).card : ℝ) ≤ (P₀ : ℝ) := by
    have hnat_P₀ : (Nat.primesLE P₀).card ≤ P₀ := by
      rw [Nat.primesLE_eq_filter_Icc_one]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    exact_mod_cast hnat_P₀
  calc ((((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime).filter
        (fun q ↦ ∃ p ∈ Nat.primesLE P₀, p ^ (Nat.log p B₀ + 1) ∣ q - 1)).card : ℝ)
      ≤ ∑ p ∈ Nat.primesLE P₀, (Nat.primeCountingMod x (p ^ (Nat.log p B₀ + 1)) 1 : ℝ) := by
        exact_mod_cast hnat
    _ ≤ ∑ _p ∈ Nat.primesLE P₀, (36 / (B₀ : ℝ)) * (x / Real.log x) := Finset.sum_le_sum hpt
    _ = ((Nat.primesLE P₀).card : ℝ) * ((36 / (B₀ : ℝ)) * (x / Real.log x)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P₀ : ℝ) * ((36 / (B₀ : ℝ)) * (x / Real.log x)) :=
        mul_le_mul_of_nonneg_right hcard_P₀ (by positivity)
    _ = (36 * (P₀ : ℝ) / (B₀ : ℝ)) * (x / Real.log x) := by ring

/-! ### Prime Number Theorem Count and Hölder Product Lower Bound -/

/-- Prime count lower bound `|(Ioc ⌊x^(1-α)⌋₊ ⌊x⌋₊).filter Nat.Prime| ≥ (3 / 4) * (x / log x)` for
all sufficiently large `x`, derived from `Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log`. -/
theorem exists_prime_interval_card_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      (3 / 4 : ℝ) * (x / Real.log x) ≤
        (((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) := by
  obtain ⟨c, C, hc, hC, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  let U₁ : ℝ := max 4 ((Real.log (8 * C) / c) ^ 2 + 1)
  let X₁ : ℝ := Real.exp U₁
  let X₂ : ℝ := (8 * Real.log 4 + 1) ^ (1 / α) + 16
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hX₂_ge16 : 16 ≤ X₂ := by
    have hnn : 0 ≤ (8 * Real.log 4 + 1) ^ (1 / α) := Real.rpow_nonneg (by linarith) _
    dsimp only [X₂]; linarith
  refine ⟨max X₁ X₂, hX₂_ge16.trans (le_max_right X₁ X₂), fun x hx ↦ ?_⟩
  have hx16 : 16 ≤ x := hX₂_ge16.trans ((le_max_right X₁ X₂).trans hx)
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have htheta_err : C * x * Real.exp (-c * Real.sqrt (Real.log x)) ≤ (1 / 8 : ℝ) * x := by
    have hU : U₁ ≤ Real.log x := by
      have h1 := Real.log_le_log (Real.exp_pos U₁) ((le_max_left X₁ X₂).trans hx)
      rwa [Real.log_exp] at h1
    have hsqrt_ge : max 0 (Real.log (8 * C) / c) ≤ Real.sqrt (Real.log x) := by
      refine max_le (Real.sqrt_nonneg _) ?_
      rcases le_or_gt (Real.log (8 * C) / c) 0 with hle | hgt
      · exact hle.trans (Real.sqrt_nonneg _)
      · have hsq : (Real.log (8 * C) / c) ^ 2 ≤ Real.log x := by
          have : (Real.log (8 * C) / c) ^ 2 + 1 ≤ U₁ := le_max_right _ _; linarith
        exact (Real.sqrt_sq hgt.le).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hexp_le : Real.exp (-c * Real.sqrt (Real.log x)) ≤ 1 / (8 * C) := by
      have h1 : Real.log (8 * C) ≤ c * Real.sqrt (Real.log x) := by
        have := (div_le_iff₀ hc).mp ((le_max_right 0 _).trans hsqrt_ge); linarith
      have h2 := Real.exp_le_exp.mpr (by linarith : -c * Real.sqrt (Real.log x) ≤ -Real.log (8 * C))
      rw [Real.exp_neg, Real.exp_log (by positivity)] at h2; simpa [one_div] using h2
    calc C * x * Real.exp (-c * Real.sqrt (Real.log x))
        ≤ C * x * (1 / (8 * C)) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (1 / 8 : ℝ) * x := by field_simp [hC.ne']
  have htheta_x : (7 / 8 : ℝ) * x ≤ Chebyshev.theta x := by
    have habs := abs_sub_le_iff.mp (htheta x (by linarith)); linarith
  have htheta_sub : Chebyshev.theta (x ^ (1 - α)) ≤ (1 / 8 : ℝ) * x := by
    have hxα_ge : 8 * Real.log 4 + 1 ≤ x ^ α := by
      have h1 : (8 * Real.log 4 + 1) ^ (1 / α) ≤ x := by
        have := (le_max_right X₁ X₂).trans hx; dsimp only [X₂] at this; linarith
      calc 8 * Real.log 4 + 1 = ((8 * Real.log 4 + 1) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hα0.ne', Real.rpow_one]
        _ ≤ x ^ α := Real.rpow_le_rpow (by positivity) h1 hα0.le
    have hsplit : x = x ^ (1 - α) * x ^ α := by
      rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
    calc Chebyshev.theta (x ^ (1 - α))
        ≤ Real.log 4 * x ^ (1 - α) := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx_pos.le _)
      _ ≤ (1 / 8 : ℝ) * (x ^ (1 - α) * x ^ α) := by nlinarith
      _ = (1 / 8 : ℝ) * x := by rw [← hsplit]
  have hsum_eq : ∑ q ∈ (Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log (q : ℝ) =
      Chebyshev.theta x - Chebyshev.theta (x ^ (1 - α)) := by
    have hfl_le : ⌊x ^ (1 - α)⌋₊ ≤ ⌊x⌋₊ :=
      Nat.floor_mono (Real.rpow_le_self_of_one_le (by linarith) (by linarith))
    have hdisj : Disjoint ((Finset.Icc 0 ⌊x ^ (1 - α)⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro q hq1 hq2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
    have hunion : ((Finset.Icc 0 ⌊x ^ (1 - α)⌋₊).filter Nat.Prime) ∪
        ((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime) =
        (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
        zero_le, true_and]
      refine ⟨?_, fun ⟨hq, hp⟩ ↦ (le_or_gt q ⌊x ^ (1 - α)⌋₊).elim
        (fun hle ↦ Or.inl ⟨hle, hp⟩) (fun hgt ↦ Or.inr ⟨⟨hgt, hq⟩, hp⟩)⟩
      rintro (⟨hq, hp⟩ | ⟨⟨_, hq⟩, hp⟩)
      · exact ⟨hq.trans hfl_le, hp⟩
      · exact ⟨hq, hp⟩
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, ← hunion,
      Finset.sum_union hdisj, add_sub_cancel_left]
  have hsum_le : ∑ q ∈ (Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log (q : ℝ) ≤
      (((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) * Real.log x := by
    calc ∑ q ∈ (Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log (q : ℝ)
        ≤ ∑ _q ∈ (Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log x := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rcases Finset.mem_filter.mp hq with ⟨hqI, hq_prime⟩
          exact Real.log_le_log (Nat.cast_pos.mpr hq_prime.pos)
            ((Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Ioc.mp hqI).2)
      _ = (((Finset.Ioc ⌊x ^ (1 - α)⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) * Real.log x := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [mul_div_assoc', div_le_iff₀ hlogx_pos]
  linarith

/-- Squarefreeness and Hölder lower bound for `n = P * M`, where `M = ∏ q ∈ 𝒬, q` consists of
primes `q > ⌊y⌋₊` whose prime factors `p ∣ q - 1` satisfy `p ≤ ⌊y⌋₊`, with `e_p(q - 1) = 1` for
`p > P₀` and `p ^ e_p(q - 1) ≤ B₀` for `p ≤ P₀`. -/
theorem holder_lower_bound_of_prime_set {y : ℝ} (hy : 2 ≤ y) {P₀ B₀ : ℕ}
    {𝒬 : Finset ℕ} (h𝒬_ne : 𝒬.Nonempty)
    (h𝒬_prime : ∀ q ∈ 𝒬, q.Prime ∧ ⌊y⌋₊ < q)
    (h𝒬_smooth : ∀ q ∈ 𝒬, ∀ r ∈ (q - 1).primeFactors, r ≤ ⌊y⌋₊)
    (h𝒬_sq : ∀ q ∈ 𝒬, ∀ p : ℕ, p.Prime → P₀ < p → ¬ p ^ 2 ∣ q - 1)
    (h𝒬_pow : ∀ q ∈ 𝒬, ∀ p ∈ Nat.primesLE P₀, ∀ e : ℕ, B₀ < p ^ e → ¬ p ^ e ∣ q - 1) :
    let M : ℕ := ∏ q ∈ 𝒬, q
    let P : ℕ := ∏ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p ↦ 1 ≤ congrOnePrimeCount M p), p
    Squarefree (P * M) ∧ 2 ≤ P * M ∧
      Real.log (M : ℝ) - (𝒬.card : ℝ) * (1 + (P₀ : ℝ) * Real.log (B₀ : ℝ)) -
        Real.log 4 * y ≤ Real.log (Group.numGroups (P * M) : ℝ) := by
  intro M P
  let S_P : Finset ℕ := (Nat.primesLE ⌊y⌋₊).filter (fun p ↦ 1 ≤ congrOnePrimeCount M p)
  have hS_P_prime : ∀ p ∈ S_P, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have h𝒬_pr : ∀ q ∈ 𝒬, q.Prime := fun q hq ↦ (h𝒬_prime q hq).1
  have hdisj : Disjoint S_P 𝒬 := by
    rw [Finset.disjoint_left]; intro p hpP hpQ
    have h1 := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hpP).1).1
    have h2 := (h𝒬_prime p hpQ).2; omega
  have hsq_PM : Squarefree (P * M) := by
    rw [(Finset.prod_union hdisj).symm]
    exact Finset.squarefree_prod_of_pairwise_isCoprime
      (fun a ha b hb hne ↦ Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        ((Finset.mem_union.mp ha).elim (hS_P_prime a) (h𝒬_pr a))
        ((Finset.mem_union.mp hb).elim (hS_P_prime b) (h𝒬_pr b))).mpr hne))
      (fun a ha ↦ ((Finset.mem_union.mp ha).elim (hS_P_prime a) (h𝒬_pr a)).squarefree)
  have hP_pos : 1 ≤ P := Finset.one_le_prod fun p hp ↦ (hS_P_prime p hp).pos
  have hM_ge2 : 2 ≤ M := by
    obtain ⟨q₀, hq₀⟩ := h𝒬_ne
    have hM_pos : 0 < M := Finset.prod_pos fun q hq ↦ (h𝒬_pr q hq).pos
    exact (h𝒬_pr q₀ hq₀).two_le.trans (Nat.le_of_dvd hM_pos (Finset.dvd_prod_of_mem id hq₀))
  have hPM_ge2 : 2 ≤ P * M := by nlinarith
  have hP_pf : P.primeFactors = S_P := Nat.primeFactors_prod hS_P_prime
  have hM_pf : M.primeFactors = 𝒬 := Nat.primeFactors_prod h𝒬_pr
  have hM_pos : 0 < M := by omega
  have hdiv_M : P * M / M = P := Nat.mul_div_cancel P hM_pos
  have hterm_ge : ∏ p ∈ S_P, p ^ (congrOnePrimeCount M p - 1) ≤ holderTerm (P * M) M := by
    rw [holderTerm_def, hdiv_M, hP_pf]
    refine Finset.prod_le_prod fun p hp ↦ ?_
    have hp_pr : p.Prime := hS_P_prime p hp
    have hc1 : 1 ≤ congrOnePrimeCount M p := (Finset.mem_filter.mp hp).2
    rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp_pr.one_lt)]
    have hmul_eq : p ^ (congrOnePrimeCount M p - 1) * (p - 1) =
        p ^ congrOnePrimeCount M p - p ^ (congrOnePrimeCount M p - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ, Nat.sub_add_cancel hc1]
    have hpow_ge1 : 1 ≤ p ^ (congrOnePrimeCount M p - 1) := Nat.one_le_pow _ p hp_pr.pos
    omega
  have hterm_pos : 1 ≤ ∏ p ∈ S_P, p ^ (congrOnePrimeCount M p - 1) :=
    Finset.one_le_prod fun p hp ↦ Nat.one_le_pow _ p (hS_P_prime p hp).pos
  have hnum_ge : ∏ p ∈ S_P, p ^ (congrOnePrimeCount M p - 1) ≤ Group.numGroups (P * M) := by
    rw [numGroups_eq_holderFormula hsq_PM, holderFormula_def]
    have hM_mem : M ∈ (P * M).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_left M P, by omega⟩
    exact hterm_ge.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hM_mem)
  have hlog_num : ∑ p ∈ S_P, ((congrOnePrimeCount M p : ℝ) - 1) * Real.log (p : ℝ) ≤
      Real.log (Group.numGroups (P * M) : ℝ) := by
    have h1 : Real.log ((∏ p ∈ S_P, p ^ (congrOnePrimeCount M p - 1) : ℕ) : ℝ) ≤
        Real.log (Group.numGroups (P * M) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hterm_pos) (by exact_mod_cast hnum_ge)
    have h2 : Real.log ((∏ p ∈ S_P, p ^ (congrOnePrimeCount M p - 1) : ℕ) : ℝ) =
        ∑ p ∈ S_P, ((congrOnePrimeCount M p : ℝ) - 1) * Real.log (p : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod fun p hp ↦
        Nat.cast_ne_zero.mpr (pow_ne_zero _ (hS_P_prime p hp).ne_zero)]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_sub (Finset.mem_filter.mp hp).2, Nat.cast_one]
    linarith
  have hsum_all : ∑ p ∈ S_P, (congrOnePrimeCount M p : ℝ) * Real.log (p : ℝ) =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, (congrOnePrimeCount M p : ℝ) * Real.log (p : ℝ) := by
    dsimp only [S_P]
    rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊y⌋₊)
      (fun p ↦ 1 ≤ congrOnePrimeCount M p)]
    have hzero : ∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p ↦ ¬ 1 ≤ congrOnePrimeCount M p),
        (congrOnePrimeCount M p : ℝ) * Real.log (p : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hc0 : congrOnePrimeCount M p = 0 := by have := (Finset.mem_filter.mp hp).2; omega
      simp [hc0]
    linarith
  have hdouble : ∑ p ∈ Nat.primesLE ⌊y⌋₊, (congrOnePrimeCount M p : ℝ) * Real.log (p : ℝ) =
      ∑ q ∈ 𝒬, ∑ p ∈ (q - 1).primeFactors, Real.log (p : ℝ) := by
    have hterm_c : ∀ p ∈ Nat.primesLE ⌊y⌋₊,
        (congrOnePrimeCount M p : ℝ) * Real.log (p : ℝ) =
          ∑ q ∈ 𝒬, if p ∈ (q - 1).primeFactors then Real.log (p : ℝ) else 0 := by
      intro p hp; have hp_pr : p.Prime := Nat.prime_of_mem_primesLE hp
      rw [congrOnePrimeCount_def, hM_pf, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq2 := (h𝒬_pr q hq).two_le; have hq1 : 1 ≤ q := by omega
      have hiff : q ≡ 1 [MOD p] ↔ p ∈ (q - 1).primeFactors := by
        rw [Nat.mem_primeFactors]
        refine ⟨fun hm ↦ ⟨hp_pr, (Nat.modEq_iff_dvd' hq1).mp hm.symm, by omega⟩,
          fun ⟨_, hd, _⟩ ↦ ((Nat.modEq_iff_dvd' hq1).mpr hd).symm⟩
      by_cases hmod : q ≡ 1 [MOD p]
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmod)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hiff.mp hmod))), Nat.cast_one, one_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmod h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hmod (hiff.mpr h))), Nat.cast_zero, zero_mul]
    rw [Finset.sum_congr rfl hterm_c, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [← Finset.sum_filter]
    have hflt : (Nat.primesLE ⌊y⌋₊).filter (fun p ↦ p ∈ (q - 1).primeFactors) =
        (q - 1).primeFactors := by
      ext p; simp only [Finset.mem_filter, Nat.mem_primesLE]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h𝒬_smooth q hq p h, Nat.prime_of_mem_primeFactors h⟩, h⟩⟩
    rw [hflt]
  have hq_lower : ∀ q ∈ 𝒬,
      Real.log (q : ℝ) - (1 + (P₀ : ℝ) * Real.log (B₀ : ℝ)) ≤
        ∑ p ∈ (q - 1).primeFactors, Real.log (p : ℝ) := by
    intro q hq; have hq_pr : q.Prime := h𝒬_pr q hq
    have hq3 : 3 ≤ q := by
      have h1 := (h𝒬_prime q hq).2
      have h2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; exact hy)
      omega
    have hq1_ne : q - 1 ≠ 0 := by omega
    have hfac : ∏ p ∈ (q - 1).primeFactors, p ^ (q - 1).factorization p = q - 1 :=
      Nat.prod_factorization_pow_eq_self hq1_ne
    have hlog_q1 : Real.log ((q - 1 : ℕ) : ℝ) =
        ∑ p ∈ (q - 1).primeFactors, ((q - 1).factorization p : ℝ) * Real.log (p : ℝ) := by
      conv_lhs => rw [← hfac]
      rw [Nat.cast_prod, Real.log_prod fun p hp ↦
        Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]
    have hlog_q_diff : Real.log (q : ℝ) ≤ Real.log ((q - 1 : ℕ) : ℝ) + 1 := by
      have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_le2 : (q : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hq1_pos, Nat.cast_sub (by omega), Nat.cast_one]
        have : (3 : ℝ) ≤ q := by exact_mod_cast hq3
        linarith
      have hlog2 := (Real.log_le_log (by positivity) hdiv_le2).trans Real.log_two_le_one
      rw [Real.log_div (Nat.cast_ne_zero.mpr hq_pr.ne_zero) hq1_pos.ne'] at hlog2; linarith
    have hexcess : ∑ p ∈ (q - 1).primeFactors,
        (((q - 1).factorization p : ℝ) - 1) * Real.log (p : ℝ) ≤
        (P₀ : ℝ) * Real.log (B₀ : ℝ) := by
      have hterm_le : ∀ p ∈ (q - 1).primeFactors,
          (((q - 1).factorization p : ℝ) - 1) * Real.log (p : ℝ) ≤
            if p ∈ Nat.primesLE P₀ then Real.log (B₀ : ℝ) else 0 := by
        intro p hp; have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
        set e : ℕ := (q - 1).factorization p
        have he1 : 1 ≤ e := hp_pr.factorization_pos_of_dvd hq1_ne (Nat.dvd_of_mem_primeFactors hp)
        have hpe_dvd : p ^ e ∣ q - 1 := Nat.ordProj_dvd (q - 1) p
        by_cases hpP₀ : p ≤ P₀
        · have hp_mem : p ∈ Nat.primesLE P₀ := Nat.mem_primesLE.mpr ⟨hpP₀, hp_pr⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp_mem))]
          have hpe_le : p ^ e ≤ B₀ := by
            by_contra hgt; exact h𝒬_pow q hq p hp_mem e (by omega) hpe_dvd
          have hlog_pe1 : Real.log ((p ^ (e - 1) : ℕ) : ℝ) ≤ Real.log (B₀ : ℝ) :=
            Real.log_le_log (by exact_mod_cast Nat.one_le_pow (e - 1) p hp_pr.pos)
              (by exact_mod_cast (Nat.pow_le_pow_right hp_pr.pos (by omega)).trans hpe_le)
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_sub he1, Nat.cast_one] at hlog_pe1
          exact hlog_pe1
        · have hp_not : p ∉ Nat.primesLE P₀ := fun hm ↦ hpP₀ (Nat.mem_primesLE.mp hm).1
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hp_not h))]
          have he_lt2 : e < 2 := by
            by_contra hge2
            exact h𝒬_sq q hq p hp_pr (by omega)
              ((Nat.pow_dvd_pow p (by omega : 2 ≤ e)).trans hpe_dvd)
          have he_eq1 : e = 1 := by omega
          simp [he_eq1]
      calc ∑ p ∈ (q - 1).primeFactors, (((q - 1).factorization p : ℝ) - 1) * Real.log (p : ℝ)
          ≤ ∑ p ∈ (q - 1).primeFactors,
              if p ∈ Nat.primesLE P₀ then Real.log (B₀ : ℝ) else 0 := Finset.sum_le_sum hterm_le
        _ = ∑ _p ∈ (q - 1).primeFactors ∩ Nat.primesLE P₀, Real.log (B₀ : ℝ) := by
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext p; simp [and_comm]
        _ = (((q - 1).primeFactors ∩ Nat.primesLE P₀).card : ℝ) * Real.log (B₀ : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P₀ : ℝ) * Real.log (B₀ : ℝ) := by
            have hcard_le : ((q - 1).primeFactors ∩ Nat.primesLE P₀).card ≤ P₀ := by
              rw [Nat.primesLE_eq_filter_Icc_one]
              exact (Finset.card_le_card Finset.inter_subset_right).trans
                ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le)
              (Real.log_natCast_nonneg B₀)
    have hsplit_sum : ∑ p ∈ (q - 1).primeFactors, ((q - 1).factorization p : ℝ) * Real.log (p : ℝ) =
        (∑ p ∈ (q - 1).primeFactors, (((q - 1).factorization p : ℝ) - 1) * Real.log (p : ℝ)) +
          ∑ p ∈ (q - 1).primeFactors, Real.log (p : ℝ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ by ring
    linarith
  have hlog_M : Real.log (M : ℝ) = ∑ q ∈ 𝒬, Real.log (q : ℝ) := by
    dsimp only [M]
    rw [Nat.cast_prod, Real.log_prod fun q hq ↦ Nat.cast_ne_zero.mpr (h𝒬_pr q hq).ne_zero]
  have hlog_P : ∑ p ∈ S_P, Real.log (p : ℝ) ≤ Real.log 4 * y := by
    calc ∑ p ∈ S_P, Real.log (p : ℝ)
        ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Real.log_natCast_nonneg _
      _ = Chebyshev.theta (⌊y⌋₊ : ℝ) := (Chebyshev.theta_eq_sum_primesLE_log ⌊y⌋₊).symm
      _ ≤ Real.log 4 * (⌊y⌋₊ : ℝ) := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
      _ ≤ Real.log 4 * y :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (Real.log_nonneg (by norm_num))
  have hsub_split : ∑ p ∈ S_P, ((congrOnePrimeCount M p : ℝ) - 1) * Real.log (p : ℝ) =
      (∑ p ∈ S_P, (congrOnePrimeCount M p : ℝ) * Real.log (p : ℝ)) -
        ∑ p ∈ S_P, Real.log (p : ℝ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hQ_sum : Real.log (M : ℝ) - (𝒬.card : ℝ) * (1 + (P₀ : ℝ) * Real.log (B₀ : ℝ)) ≤
      ∑ q ∈ 𝒬, ∑ p ∈ (q - 1).primeFactors, Real.log (p : ℝ) := by
    calc Real.log (M : ℝ) - (𝒬.card : ℝ) * (1 + (P₀ : ℝ) * Real.log (B₀ : ℝ))
        = ∑ q ∈ 𝒬, (Real.log (q : ℝ) - (1 + (P₀ : ℝ) * Real.log (B₀ : ℝ))) := by
          rw [Finset.sum_sub_distrib, hlog_M, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ 𝒬, ∑ p ∈ (q - 1).primeFactors, Real.log (p : ℝ) := Finset.sum_le_sum hq_lower
  exact ⟨hsq_PM, hPM_ge2, by linarith⟩

end Papers.arxiv_2606_25230

end
