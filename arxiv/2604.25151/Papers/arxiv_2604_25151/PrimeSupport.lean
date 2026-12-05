module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rivin, "Linear recurrences and
   rational Lambert series", arXiv:2604.25151v1, https://arxiv.org/abs/2604.25151v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25151.RationalSeries

import PaperLib.Algebra.LinearRecurrence.Closure
import PaperLib.Algebra.LinearRecurrence.Decimation
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Prime-Index Vanishing and Proper-Power Decompositions of Rational Power Series

This module formalizes the first consequence of the Skolem–Mahler–Lech theorem from Section 3 of
Igor Rivin, *Zero coefficients of rational power series and rational Lambert series*
(`arXiv:2604.25151`), together with its single-exponent counterexample.

If a rational formal power series `∑ a_n z^n` over a characteristic-zero field satisfies `a_p = 0`
for all sufficiently large primes `p`, then after subtracting a polynomial it decomposes as a
finite sum of rational functions in proper powers `z^{d_j}` (`d_j > 1`), although in general not
a single proper power `z^d` (witnessed by `z^4 / (1 - z^2) + z^9 / (1 - z^3)`).

## Main declarations

* `Papers.«arxiv-2604.25151».IsRegularAtZero.add`,
  `Papers.«arxiv-2604.25151».IsRegularAtZero.sub`,
  `Papers.«arxiv-2604.25151».IsRegularAtZero.mul`,
  `Papers.«arxiv-2604.25151».IsRegularAtZero.pow`,
  `Papers.«arxiv-2604.25151».isRegularAtZero_substXPow_iff`,
  `Papers.«arxiv-2604.25151».substXPow_substXPow`: ring and substitution API for `IsRegularAtZero`
  and `substXPow`.
* `Papers.«arxiv-2604.25151».exists_gcd_gt_one_of_isCFinite_prime_eq_zero`,
  `Papers.«arxiv-2604.25151».exists_gcd_gt_one_of_isEventuallyRecurrent_prime_eq_zero`: eventual
  non-coprime support modulus for recurrent sequences vanishing on cofinite primes.
* `IsRationalSeries.exists_eq_coe_add_sum_expand_of_eventually_prime_eq_zero`,
  `IsRationalSeries.exists_eq_coe_add_sum_expand_complex`,
  `exists_isRegularAtZero_and_eq_algebraMap_add_sum_substXPow`,
  `exists_eq_algebraMap_add_sum_substXPow_of_eventually_prime_eq_zero`,
  `exists_eq_algebraMap_add_sum_substXPow_complex`,
  `exists_eq_algebraMap_add_sum_substXPow_of_forall_prime_ge_complex`:
  proper-power rational decompositions from prime-index vanishing.
* `Papers.«arxiv-2604.25151».exampleSingleDFalse`,
  `Papers.«arxiv-2604.25151».isRegularAtZero_exampleSingleDFalse`,
  `Papers.«arxiv-2604.25151».coeff_toPowerSeriesAtZero_exampleSingleDFalse_prime`,
  `Papers.«arxiv-2604.25151».not_exists_eq_algebraMap_add_substXPow_exampleSingleDFalse`,
  `Papers.«arxiv-2604.25151».exists_prime_eq_zero_and_not_exists_single_substXPow`:
  refutation of single-exponent proper-power decompositions.

## Source correspondence

* `\label{prop:prime-support}`: `exists_gcd_gt_one_of_isEventuallyRecurrent_prime_eq_zero`,
  `IsRationalSeries.exists_eq_coe_add_sum_expand_of_eventually_prime_eq_zero`,
  `IsRationalSeries.exists_eq_coe_add_sum_expand_complex`,
  `exists_isRegularAtZero_and_eq_algebraMap_add_sum_substXPow`,
  `exists_eq_algebraMap_add_sum_substXPow_of_eventually_prime_eq_zero`,
  `exists_eq_algebraMap_add_sum_substXPow_complex`,
  `exists_eq_algebraMap_add_sum_substXPow_of_forall_prime_ge_complex`
* `\label{ex:single-d-false}`: `exampleSingleDFalse`, `isRegularAtZero_exampleSingleDFalse`,
  `coeff_toPowerSeriesAtZero_exampleSingleDFalse`,
  `coeff_toPowerSeriesAtZero_exampleSingleDFalse_prime`,
  `not_exists_eq_algebraMap_add_substXPow_exampleSingleDFalse`,
  `exists_prime_eq_zero_and_not_exists_single_substXPow`
-/

public section

namespace Papers.arxiv_2604_25151

open Finset LinearRecurrence Polynomial
open scoped PowerSeries LaurentSeries RatFunc

/-! ### 1. Regularity at `0` and proper-power substitution on `RatFunc` -/

private lemma expand_expand {R : Type*} [CommRing R] (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (F : R⟦X⟧) :
    PowerSeries.expand d₁ hd₁ (PowerSeries.expand d₂ hd₂ F) =
      PowerSeries.expand (d₁ * d₂) (mul_ne_zero hd₁ hd₂) F := by
  ext n
  rw [PowerSeries.coeff_expand, PowerSeries.coeff_expand]
  by_cases h1 : d₁ ∣ n
  · rw [ite_eq_left h1, PowerSeries.coeff_expand]
    obtain ⟨m, rfl⟩ := h1
    rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hd₁)]
    by_cases h2 : d₂ ∣ m
    · obtain ⟨q, rfl⟩ := h2
      have hdvd : d₁ * d₂ ∣ d₁ * (d₂ * q) := ⟨q, by ring⟩
      rw [ite_eq_left ⟨q, rfl⟩, ite_eq_left hdvd,
        Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hd₂), ← mul_assoc,
        Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero (mul_ne_zero hd₁ hd₂))]
    · have hndvd : ¬ d₁ * d₂ ∣ d₁ * m := fun ⟨q, hq⟩ ↦ h2
        ⟨q, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd₁) (by linarith)⟩
      rw [ite_eq_right h2, ite_eq_right hndvd]
  · have hndvd : ¬ d₁ * d₂ ∣ n := fun ⟨q, hq⟩ ↦ h1 ⟨d₂ * q, by linarith⟩
    rw [ite_eq_right h1, PowerSeries.coeff_expand, ite_eq_right hndvd]

private lemma coeff_X_pow_mul_expand_mk {R : Type*} [CommRing R] {b : ℕ → R} {k r : ℕ}
    (hk : 0 < k) (hr : r < k) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.X ^ r * PowerSeries.expand k hk.ne' (PowerSeries.mk fun q ↦ b (k * q + r))) =
      if n % k = r then b n else 0 := by
  by_cases hle : r ≤ n
  · have hn_split : n = (n - r) + r := (Nat.sub_add_cancel hle).symm
    rw [hn_split, mul_comm (PowerSeries.X ^ r), PowerSeries.coeff_mul_X_pow,
      PowerSeries.coeff_expand, ← hn_split]
    by_cases hmod : n % k = r
    · have hdiv := Nat.mod_add_div n k
      have hdvd : k ∣ n - r := ⟨n / k, by omega⟩
      rw [ite_eq_left hdvd, ite_eq_left hmod, PowerSeries.coeff_mk]
      have hsub : n - r = k * (n / k) := by omega
      rw [hsub, Nat.mul_div_cancel_left _ hk]
      exact congrArg b (by omega)
    · have hndvd : ¬ k ∣ n - r := by
        rintro ⟨q, hq⟩
        have hn_eq : n = r + k * q := by omega
        exact hmod (by rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr])
      rw [ite_eq_right hndvd, ite_eq_right hmod]
  · have hlt : n < r := not_le.mp hle
    have hmod_ne : n % k ≠ r := by rw [Nat.mod_eq_of_lt (hlt.trans hr)]; omega
    rw [ite_eq_right hmod_ne, PowerSeries.coeff_X_pow_mul', ite_eq_right hle]

section Field

variable {K : Type*} [Field K]

private lemma coe_injective_laurent {R₁ R₂ : RatFunc K} (h : (R₁ : K⸨X⸩) = (R₂ : K⸨X⸩)) :
    R₁ = R₂ :=
  (algebraMap (RatFunc K) K⸨X⸩).injective h

private lemma isRegularAtZero_and_toPowerSeriesAtZero_add {R₁ R₂ : RatFunc K}
    (h₁ : IsRegularAtZero R₁) (h₂ : IsRegularAtZero R₂) :
    IsRegularAtZero (R₁ + R₂) ∧
      toPowerSeriesAtZero (R₁ + R₂) = toPowerSeriesAtZero R₁ + toPowerSeriesAtZero R₂ := by
  refine coe_powerSeries_eq_coe_iff_toPowerSeriesAtZero_eq.mp ?_
  rw [PowerSeries.coe_add, h₁.coe_toPowerSeriesAtZero, h₂.coe_toPowerSeriesAtZero]
  exact (map_add (algebraMap (RatFunc K) K⸨X⸩) R₁ R₂).symm

/-- The sum of two rational functions regular at `0` is regular at `0`. -/
theorem IsRegularAtZero.add {R₁ R₂ : RatFunc K} (h₁ : IsRegularAtZero R₁)
    (h₂ : IsRegularAtZero R₂) : IsRegularAtZero (R₁ + R₂) :=
  (isRegularAtZero_and_toPowerSeriesAtZero_add h₁ h₂).1

/-- When `R₁` and `R₂` are regular at `0`, `toPowerSeriesAtZero` preserves addition. -/
theorem IsRegularAtZero.toPowerSeriesAtZero_add {R₁ R₂ : RatFunc K} (h₁ : IsRegularAtZero R₁)
    (h₂ : IsRegularAtZero R₂) :
    toPowerSeriesAtZero (R₁ + R₂) = toPowerSeriesAtZero R₁ + toPowerSeriesAtZero R₂ :=
  (isRegularAtZero_and_toPowerSeriesAtZero_add h₁ h₂).2

/-- The difference of two rational functions regular at `0` is regular at `0`. -/
theorem IsRegularAtZero.sub {R₁ R₂ : RatFunc K} (h₁ : IsRegularAtZero R₁)
    (h₂ : IsRegularAtZero R₂) : IsRegularAtZero (R₁ - R₂) := by
  refine (coe_powerSeries_eq_coe_iff_toPowerSeriesAtZero_eq
    (F := toPowerSeriesAtZero R₁ - toPowerSeriesAtZero R₂)).mp ?_ |>.1
  rw [PowerSeries.coe_sub, h₁.coe_toPowerSeriesAtZero, h₂.coe_toPowerSeriesAtZero]
  exact (map_sub (algebraMap (RatFunc K) K⸨X⸩) R₁ R₂).symm

private lemma isRegularAtZero_and_toPowerSeriesAtZero_mul {R₁ R₂ : RatFunc K}
    (h₁ : IsRegularAtZero R₁) (h₂ : IsRegularAtZero R₂) :
    IsRegularAtZero (R₁ * R₂) ∧
      toPowerSeriesAtZero (R₁ * R₂) = toPowerSeriesAtZero R₁ * toPowerSeriesAtZero R₂ := by
  refine coe_powerSeries_eq_coe_iff_toPowerSeriesAtZero_eq.mp ?_
  rw [PowerSeries.coe_mul, h₁.coe_toPowerSeriesAtZero, h₂.coe_toPowerSeriesAtZero]
  exact (map_mul (algebraMap (RatFunc K) K⸨X⸩) R₁ R₂).symm

/-- The product of two rational functions regular at `0` is regular at `0`. -/
theorem IsRegularAtZero.mul {R₁ R₂ : RatFunc K} (h₁ : IsRegularAtZero R₁)
    (h₂ : IsRegularAtZero R₂) : IsRegularAtZero (R₁ * R₂) :=
  (isRegularAtZero_and_toPowerSeriesAtZero_mul h₁ h₂).1

/-- When `R₁` and `R₂` are regular at `0`, `toPowerSeriesAtZero` preserves multiplication. -/
theorem IsRegularAtZero.toPowerSeriesAtZero_mul {R₁ R₂ : RatFunc K} (h₁ : IsRegularAtZero R₁)
    (h₂ : IsRegularAtZero R₂) :
    toPowerSeriesAtZero (R₁ * R₂) = toPowerSeriesAtZero R₁ * toPowerSeriesAtZero R₂ :=
  (isRegularAtZero_and_toPowerSeriesAtZero_mul h₁ h₂).2

private lemma isRegularAtZero_and_toPowerSeriesAtZero_pow {R : RatFunc K} (h : IsRegularAtZero R)
    (n : ℕ) :
    IsRegularAtZero (R ^ n) ∧ toPowerSeriesAtZero (R ^ n) = toPowerSeriesAtZero R ^ n := by
  refine coe_powerSeries_eq_coe_iff_toPowerSeriesAtZero_eq.mp ?_
  rw [PowerSeries.coe_pow, h.coe_toPowerSeriesAtZero]
  exact (map_pow (algebraMap (RatFunc K) K⸨X⸩) R n).symm

/-- Natural-number powers preserve regularity at `0`. -/
theorem IsRegularAtZero.pow {R : RatFunc K} (h : IsRegularAtZero R) (n : ℕ) :
    IsRegularAtZero (R ^ n) :=
  (isRegularAtZero_and_toPowerSeriesAtZero_pow h n).1

/-- When `R` is regular at `0`, `toPowerSeriesAtZero` commutes with natural-number powers. -/
theorem IsRegularAtZero.toPowerSeriesAtZero_pow {R : RatFunc K} (h : IsRegularAtZero R) (n : ℕ) :
    toPowerSeriesAtZero (R ^ n) = toPowerSeriesAtZero R ^ n :=
  (isRegularAtZero_and_toPowerSeriesAtZero_pow h n).2

@[simp]
theorem toPowerSeriesAtZero_X :
    toPowerSeriesAtZero (RatFunc.X : RatFunc K) = PowerSeries.X := by
  rw [← RatFunc.algebraMap_X, toPowerSeriesAtZero_algebraMap, Polynomial.coe_X]

/-- For `d ≠ 0`, `substXPow d hd G` is regular at `0` if and only if `G` is regular at `0`. -/
@[grind =]
theorem isRegularAtZero_substXPow_iff {d : ℕ} (hd : d ≠ 0) {G : RatFunc K} :
    IsRegularAtZero (substXPow d hd G) ↔ IsRegularAtZero G := by
  refine ⟨fun hsub ↦ ?_, fun hG ↦ hG.map_substXPow d hd⟩
  rw [isRegularAtZero_iff]
  intro hden0
  have hnum0 : G.num.coeff 0 ≠ 0 := fun hn0 ↦
    Polynomial.not_isUnit_X (G.isCoprime_num_denom.isUnit_of_dvd'
      (Polynomial.X_dvd_iff.mpr hn0) (Polynomial.X_dvd_iff.mpr hden0))
  set F : K⟦X⟧ := toPowerSeriesAtZero (substXPow d hd G)
  have hsub_eq : substXPow d hd G =
      algebraMap K[X] (RatFunc K) (Polynomial.expand K d G.num) /
        algebraMap K[X] (RatFunc K) (Polynomial.expand K d G.denom) := by
    conv_lhs => rw [← G.num_div_denom]
    exact substXPow_div d hd G.num G.denom
  have hQ_ne : Polynomial.expand K d G.denom ≠ 0 :=
    (Polynomial.expand_ne_zero (Nat.pos_of_ne_zero hd)).mpr G.denom_ne_zero
  have hQ_laurent_ne : (((Polynomial.expand K d G.denom : K[X]) : K⟦X⟧) : K⸨X⸩) ≠ 0 := fun h0 ↦ by
    rw [← PowerSeries.coe_zero] at h0
    exact hQ_ne (Polynomial.coe_eq_zero_iff.mp (HahnSeries.ofPowerSeries_injective h0))
  have hcoe_ps :
      ((((Polynomial.expand K d G.denom : K[X]) : K⟦X⟧) * F : K⟦X⟧) : K⸨X⸩) =
        (((Polynomial.expand K d G.num : K[X]) : K⟦X⟧) : K⸨X⸩) := by
    rw [PowerSeries.coe_mul, mul_comm, ← eq_div_iff hQ_laurent_ne, hsub.coe_toPowerSeriesAtZero,
      hsub_eq]
    change algebraMap (RatFunc K) K⸨X⸩ _ = _
    rw [map_div₀, ← RatFunc.coePolynomial_eq_algebraMap,
      ← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe, ← RatFunc.coe_coe]
  have hmul_ps := HahnSeries.ofPowerSeries_injective hcoe_ps
  have hc := congrArg (PowerSeries.constantCoeff (R := K)) hmul_ps
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  rw [map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe,
    Polynomial.coeff_expand hd_pos, Polynomial.coeff_expand hd_pos, ite_eq_left (dvd_zero d),
    Nat.zero_div, hden0, zero_mul] at hc
  exact hnum0 hc.symm

/-- Composition law for proper-power substitutions on `RatFunc K`. -/
theorem substXPow_substXPow (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (H : RatFunc K) :
    substXPow d₁ hd₁ (substXPow d₂ hd₂ H) =
      substXPow (d₁ * d₂) (mul_ne_zero hd₁ hd₂) H := by
  have hexp (P : K[X]) :
      Polynomial.expand K d₁ (Polynomial.expand K d₂ P) = Polynomial.expand K (d₁ * d₂) P := by
    apply Polynomial.coe_inj.mp
    rw [← powerSeries_expand_coe d₁ hd₁, ← powerSeries_expand_coe d₂ hd₂,
      ← powerSeries_expand_coe (d₁ * d₂) (mul_ne_zero hd₁ hd₂), expand_expand]
  conv_lhs => rw [← H.num_div_denom]
  conv_rhs => rw [← H.num_div_denom]
  rw [substXPow_div, substXPow_div, substXPow_div, hexp, hexp]

end Field

/-! ### 2. Prime-index vanishing and proper-power decompositions -/

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

/-- If a C-finite sequence `u : ℕ → K` over a characteristic-zero field vanishes at all
sufficiently large primes, then there exist a positive modulus `k > 0` and a threshold `N₀` such
that every index `n ≥ N₀` with `u n ≠ 0` satisfies `1 < Nat.gcd n k`. -/
theorem exists_gcd_gt_one_of_isCFinite_prime_eq_zero {u : ℕ → K}
    (hu : IsCFinite u) (hp : ∀ᶠ p in Filter.atTop, Nat.Prime p → u p = 0) :
    ∃ k N₀ : ℕ, 0 < k ∧ ∀ n ≥ N₀, u n ≠ 0 → 1 < Nat.gcd n k := by
  obtain ⟨k, N₀, hk_pos, hdich⟩ := hu.exists_common_modulus_dichotomy
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hp
  refine ⟨k, N₀, hk_pos, fun n hn hne ↦ ?_⟩
  let r : ℕ := n % k
  let q : ℕ := n / k
  have hr_lt : r < k := Nat.mod_lt n hk_pos
  have hn_eq : r + k * q = n := Nat.mod_add_div n k
  have hall_nz : ∀ m : ℕ, N₀ ≤ r + k * m → u (r + k * m) ≠ 0 :=
    (hdich r hr_lt).resolve_left fun hall_z ↦ hne (hn_eq ▸ hall_z q (hn_eq.symm ▸ hn))
  have hgcd_pos : 0 < Nat.gcd r k := Nat.gcd_pos_of_pos_right r hk_pos
  have hnot_cop : ¬ Nat.Coprime r k := fun hcop ↦ by
    obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (max N₀ N₁) hk_pos.ne' hcop
    have hp_eq : r + k * (p / k) = p := by
      have hp_rem : p % k = r := by rw [hp_mod, Nat.mod_eq_of_lt hr_lt]
      rw [← hp_rem]
      exact Nat.mod_add_div p k
    have hpN₀ : N₀ ≤ r + k * (p / k) := hp_eq.symm ▸ (le_max_left N₀ N₁).trans hp_gt.le
    have hpN₁ : N₁ ≤ p := (le_max_right N₀ N₁).trans hp_gt.le
    exact hall_nz (p / k) hpN₀ (hp_eq.symm ▸ hN₁ p hpN₁ hp_prime)
  have hgcd_gt_r : 1 < Nat.gcd r k := by rw [Nat.Coprime] at hnot_cop; omega
  have hgcd_eq : Nat.gcd n k = Nat.gcd r k := by
    rw [← hn_eq, show r + k * q = q * k + r by ring, Nat.gcd_mul_right_add_left]
  rwa [hgcd_eq]

/-- If an eventually linearly recurrent sequence `u : ℕ → K` over a characteristic-zero field
vanishes at all sufficiently large primes, then there exist `k > 0` and `N₀ : ℕ` such that every
`n ≥ N₀` with `u n ≠ 0` satisfies `1 < Nat.gcd n k`. -/
theorem exists_gcd_gt_one_of_isEventuallyRecurrent_prime_eq_zero {u : ℕ → K}
    (hu : IsEventuallyRecurrent u) (hp : ∀ᶠ p in Filter.atTop, Nat.Prime p → u p = 0) :
    ∃ k N₀ : ℕ, 0 < k ∧ ∀ n ≥ N₀, u n ≠ 0 → 1 < Nat.gcd n k :=
  exists_gcd_gt_one_of_isCFinite_prime_eq_zero (isEventuallyRecurrent_iff_isCFinite.mp hu) hp

/-- **Prime-support decomposition for rational formal power series.** Over a field `K` of
characteristic zero, if `PowerSeries.mk a` is a rational power series and `a p = 0` for all
sufficiently large primes `p`, then there exist a polynomial `P : K[X]`, a natural number `m`,
exponents `d : Fin m → ℕ` with `1 < d j`, and rational functions `H : Fin m → RatFunc K` regular
at `0` such that
`PowerSeries.mk a = (P : K⟦X⟧) + ∑ j, PowerSeries.expand (d j) _ (toPowerSeriesAtZero (H j))`. -/
theorem IsRationalSeries.exists_eq_coe_add_sum_expand_of_eventually_prime_eq_zero {a : ℕ → K}
    (ha : IsRationalSeries (PowerSeries.mk a))
    (hp : ∀ᶠ p in Filter.atTop, Nat.Prime p → a p = 0) :
    ∃ (P : K[X]) (m : ℕ) (d : Fin m → ℕ) (hd : ∀ j, 1 < d j) (H : Fin m → RatFunc K),
      (∀ j, IsRegularAtZero (H j)) ∧
        PowerSeries.mk a =
          (P : K⟦X⟧) +
            ∑ j : Fin m,
              PowerSeries.expand (d j) (by have := hd j; omega) (toPowerSeriesAtZero (H j)) := by
  classical
  have hcf : IsCFinite a :=
    isEventuallyRecurrent_iff_isCFinite.mp ((isRationalSeries_mk_iff_isEventuallyRecurrent a).mp ha)
  obtain ⟨k, N₀, hk_pos, hgcd⟩ := exists_gcd_gt_one_of_isCFinite_prime_eq_zero hcf hp
  let N : ℕ := max N₀ k
  let b : ℕ → K := fun n ↦ if n < N then 0 else a n
  have hb_cf : IsCFinite b :=
    isEventuallyRecurrent_iff_isCFinite.mp <|
      ((isRationalSeries_mk_iff_isEventuallyRecurrent a).mp ha).congr_of_forall_ge (N₀ := N)
        fun n hn ↦ by simp [b, not_lt.mpr hn]
  have hdec_rat (r : ℕ) :
      ∃ G : RatFunc K, IsRegularAtZero G ∧
        toPowerSeriesAtZero G = PowerSeries.mk fun q ↦ b (k * q + r) := by
    have hrat : IsRationalSeries (PowerSeries.mk fun q ↦ b (k * q + r)) :=
      (isRationalSeries_mk_iff_isEventuallyRecurrent _).mpr
        (isEventuallyRecurrent_iff_isCFinite.mpr (hb_cf.decimate k r))
    obtain ⟨G, hG⟩ := (isRationalSeries_iff _).mp hrat
    exact ⟨G, (coe_powerSeries_eq_coe_iff_toPowerSeriesAtZero_eq.mp hG).1,
      (coe_powerSeries_eq_coe_iff_toPowerSeriesAtZero_eq.mp hG).2⟩
  choose G hG_reg hG_ps using hdec_rat
  let S : Finset ℕ := (Finset.range k).filter fun r ↦ 1 < Nat.gcd r k
  let e : Fin S.card ≃ S := S.equivFin.symm
  let d : Fin S.card → ℕ := fun j ↦ Nat.gcd (e j).1 k
  have hd : ∀ j : Fin S.card, 1 < d j := fun j ↦ (Finset.mem_filter.mp (e j).2).2
  have hk'_ne (j : Fin S.card) : k / d j ≠ 0 := fun h0 ↦ by
    have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_right (e j).1 k)
    rw [h0, mul_zero] at hmul
    omega
  let H : Fin S.card → RatFunc K := fun j ↦
    RatFunc.X ^ ((e j).1 / d j) * substXPow (k / d j) (hk'_ne j) (G (e j).1)
  have hH_reg : ∀ j : Fin S.card, IsRegularAtZero (H j) := fun j ↦
    (isRegularAtZero_X.pow _).mul ((hG_reg (e j).1).map_substXPow _ (hk'_ne j))
  refine ⟨PowerSeries.trunc N (PowerSeries.mk a), S.card, d, hd, H, hH_reg, ?_⟩
  have hterm (j : Fin S.card) :
      PowerSeries.expand (d j) (by have := hd j; omega) (toPowerSeriesAtZero (H j)) =
        PowerSeries.X ^ (e j).1 *
          PowerSeries.expand k hk_pos.ne' (PowerSeries.mk fun q ↦ b (k * q + (e j).1)) := by
    have hr_mul : d j * ((e j).1 / d j) = (e j).1 :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left (e j).1 k)
    have hk_mul : d j * (k / d j) = k :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right (e j).1 k)
    dsimp only [H]
    rw [(isRegularAtZero_X.pow _).toPowerSeriesAtZero_mul
      ((hG_reg (e j).1).map_substXPow _ (hk'_ne j)),
      isRegularAtZero_X.toPowerSeriesAtZero_pow, toPowerSeriesAtZero_X,
      (hG_reg (e j).1).toPowerSeriesAtZero_substXPow, hG_ps (e j).1,
      map_mul, map_pow, PowerSeries.expand_X, ← pow_mul, hr_mul, expand_expand]
    congr 1
    ext m
    rw [PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    simp only [hk_mul]
  ext n
  rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_mk, map_sum]
  have hsum_eq :
      ∑ j : Fin S.card,
          PowerSeries.coeff n
            (PowerSeries.expand (d j) (by have := hd j; omega) (toPowerSeriesAtZero (H j))) =
        b n := by
    simp_rw [hterm]
    have hbij :
        ∑ j : Fin S.card,
            PowerSeries.coeff n
              (PowerSeries.X ^ (e j).1 *
                PowerSeries.expand k hk_pos.ne' (PowerSeries.mk fun q ↦ b (k * q + (e j).1))) =
          ∑ r ∈ S, (if n % k = r then b n else 0) := by
      trans ∑ r ∈ S, PowerSeries.coeff n
        (PowerSeries.X ^ r *
          PowerSeries.expand k hk_pos.ne' (PowerSeries.mk fun q ↦ b (k * q + r)))
      · rw [← Finset.sum_coe_sort S]
        exact Equiv.sum_comp e fun r : S ↦ PowerSeries.coeff n
          (PowerSeries.X ^ r.1 *
            PowerSeries.expand k hk_pos.ne' (PowerSeries.mk fun q ↦ b (k * q + r.1)))
      · exact Finset.sum_congr rfl fun r hrS ↦
          coeff_X_pow_mul_expand_mk hk_pos (Finset.mem_range.mp (Finset.mem_filter.mp hrS).1) n
    rw [hbij]
    by_cases hbn0 : b n = 0
    · simp [hbn0]
    · have hnN : N ≤ n := by
        by_contra hlt
        exact hbn0 (by simp [b, not_le.mp hlt])
      have han0 : a n ≠ 0 := by simpa [b, not_lt.mpr hnN] using hbn0
      have hgcd_n : 1 < Nat.gcd n k := hgcd n ((le_max_left N₀ k).trans hnN) han0
      have hgcd_mod : 1 < Nat.gcd (n % k) k := by
        have hdiv := Nat.mod_add_div n k
        have heq : Nat.gcd n k = Nat.gcd (n % k) k := by
          conv_lhs => rw [← hdiv]
          rw [show n % k + k * (n / k) = (n / k) * k + n % k by ring,
            Nat.gcd_mul_right_add_left]
        rwa [← heq]
      have hmemS : n % k ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hk_pos), hgcd_mod⟩
      rw [Finset.sum_eq_single (n % k)]
      · simp
      · intro r _ hne
        exact ite_eq_right hne.symm
      · intro hnot
        exact (hnot hmemS).elim
  rw [hsum_eq]
  dsimp only [b]
  by_cases hlt : n < N <;> simp [hlt]

/-- Complex specialization of the prime-support decomposition for rational formal power series. -/
theorem IsRationalSeries.exists_eq_coe_add_sum_expand_complex {a : ℕ → ℂ}
    (ha : IsRationalSeries (PowerSeries.mk a))
    (hp : ∀ᶠ p in Filter.atTop, Nat.Prime p → a p = 0) :
    ∃ (P : ℂ[X]) (m : ℕ) (d : Fin m → ℕ) (hd : ∀ j, 1 < d j) (H : Fin m → RatFunc ℂ),
      (∀ j, IsRegularAtZero (H j)) ∧
        PowerSeries.mk a =
          (P : ℂ⟦X⟧) +
            ∑ j : Fin m,
              PowerSeries.expand (d j) (by have := hd j; omega) (toPowerSeriesAtZero (H j)) :=
  ha.exists_eq_coe_add_sum_expand_of_eventually_prime_eq_zero hp

/-- Over a characteristic-zero field `K`, if `PowerSeries.mk a` represents `F : RatFunc K` in
`K⸨X⸩` and `a p = 0` for all sufficiently large primes `p`, then `F` decomposes as a polynomial
plus a finite sum of proper-power substitutions `substXPow (d j) _ (H j)` with `1 < d j` and
`IsRegularAtZero (H j)`. -/
theorem exists_isRegularAtZero_and_eq_algebraMap_add_sum_substXPow {a : ℕ → K} {F : RatFunc K}
    (hF : ((PowerSeries.mk a : K⟦X⟧) : K⸨X⸩) = (F : K⸨X⸩))
    (hp : ∀ᶠ p in Filter.atTop, Nat.Prime p → a p = 0) :
    ∃ (P : K[X]) (m : ℕ) (d : Fin m → ℕ) (hd : ∀ j, 1 < d j) (H : Fin m → RatFunc K),
      (∀ j, IsRegularAtZero (H j)) ∧
        F = algebraMap K[X] (RatFunc K) P +
          ∑ j : Fin m, substXPow (d j) (by have := hd j; omega) (H j) := by
  have ha : IsRationalSeries (PowerSeries.mk a) := (isRationalSeries_iff _).mpr ⟨F, hF⟩
  obtain ⟨P, m, d, hd, H, hH_reg, hps⟩ :=
    ha.exists_eq_coe_add_sum_expand_of_eventually_prime_eq_zero hp
  refine ⟨P, m, d, hd, H, hH_reg, coe_injective_laurent ?_⟩
  rw [← hF, hps, PowerSeries.coe_add, RatFunc.coe_coe, RatFunc.coePolynomial_eq_algebraMap,
    map_add (algebraMap (RatFunc K) K⸨X⸩), map_sum (algebraMap (RatFunc K) K⸨X⸩),
    map_sum (HahnSeries.ofPowerSeries ℤ K)]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦
    coe_expand_eq_coe_substXPow (d j) (by have := hd j; omega) (hH_reg j).coe_toPowerSeriesAtZero

/-- Over a characteristic-zero field `K`, if `PowerSeries.mk a` represents `F : RatFunc K` in
`K⸨X⸩` and `a p = 0` for all sufficiently large primes `p`, then `F` decomposes as a polynomial
plus a finite sum of proper-power rational functions `H_j(X ^ {d_j})` with `1 < d_j`. -/
theorem exists_eq_algebraMap_add_sum_substXPow_of_eventually_prime_eq_zero {a : ℕ → K}
    {F : RatFunc K} (hF : ((PowerSeries.mk a : K⟦X⟧) : K⸨X⸩) = (F : K⸨X⸩))
    (hp : ∀ᶠ p in Filter.atTop, Nat.Prime p → a p = 0) :
    ∃ (P : K[X]) (m : ℕ) (d : Fin m → ℕ) (hd : ∀ j, 1 < d j) (H : Fin m → RatFunc K),
      F = algebraMap K[X] (RatFunc K) P +
        ∑ j : Fin m, substXPow (d j) (by have := hd j; omega) (H j) := by
  obtain ⟨P, m, d, hd, H, -, hEq⟩ :=
    exists_isRegularAtZero_and_eq_algebraMap_add_sum_substXPow hF hp
  exact ⟨P, m, d, hd, H, hEq⟩

end CharZeroField

/-- **Prime-support decomposition for complex rational power series.** If `F : RatFunc ℂ` has
power-series expansion `∑ a_n X^n` at `0` and `a_p = 0` for all sufficiently large primes `p`, then
there exist a polynomial `P : ℂ[X]`, `m : ℕ`, exponents `d : Fin m → ℕ` with `1 < d j`, and
rational functions `H : Fin m → RatFunc ℂ` such that
`F = P + ∑ j : Fin m, H_j(X ^ {d_j})`. -/
theorem exists_eq_algebraMap_add_sum_substXPow_complex {a : ℕ → ℂ} {F : RatFunc ℂ}
    (hF : ((PowerSeries.mk a : ℂ⟦X⟧) : ℂ⸨X⸩) = (F : ℂ⸨X⸩))
    (hp : ∀ᶠ p in Filter.atTop, Nat.Prime p → a p = 0) :
    ∃ (P : ℂ[X]) (m : ℕ) (d : Fin m → ℕ) (hd : ∀ j, 1 < d j) (H : Fin m → RatFunc ℂ),
      F = algebraMap ℂ[X] (RatFunc ℂ) P +
        ∑ j : Fin m, substXPow (d j) (by have := hd j; omega) (H j) :=
  exists_eq_algebraMap_add_sum_substXPow_of_eventually_prime_eq_zero hF hp

/-- Explicit threshold form of the complex prime-support decomposition: if `a p = 0` for every
prime `p ≥ N`, then `F` is a polynomial plus a finite sum of proper-power rational functions. -/
theorem exists_eq_algebraMap_add_sum_substXPow_of_forall_prime_ge_complex {a : ℕ → ℂ}
    {F : RatFunc ℂ} (hF : ((PowerSeries.mk a : ℂ⟦X⟧) : ℂ⸨X⸩) = (F : ℂ⸨X⸩)) {N : ℕ}
    (hp : ∀ p ≥ N, Nat.Prime p → a p = 0) :
    ∃ (P : ℂ[X]) (m : ℕ) (d : Fin m → ℕ) (hd : ∀ j, 1 < d j) (H : Fin m → RatFunc ℂ),
      F = algebraMap ℂ[X] (RatFunc ℂ) P +
        ∑ j : Fin m, substXPow (d j) (by have := hd j; omega) (H j) :=
  exists_eq_algebraMap_add_sum_substXPow_complex hF (Filter.eventually_atTop.mpr ⟨N, hp⟩)

/-! ### 3. Failure of single-exponent proper-power decomposition -/

private lemma coe_mk_geom_pow {K : Type*} [Field K] (α : K) :
    ((PowerSeries.mk (fun n ↦ α ^ n) : K⟦X⟧) : K⸨X⸩) =
      (((1 - RatFunc.C α * RatFunc.X)⁻¹ : RatFunc K) : K⸨X⸩) := by
  let Q : K[X] := 1 - Polynomial.C α * Polynomial.X
  have hQ0 : Q.coeff 0 = 1 := by simp [Q]
  have hmul : (Q : K⟦X⟧) * PowerSeries.mk (fun n ↦ α ^ n) = (1 : K⟦X⟧) := by
    ext n
    cases n with
    | zero => simp [Q]
    | succ m =>
      have hcoe : (Q : K⟦X⟧) = 1 - PowerSeries.C α * PowerSeries.X := by simp [Q]
      rw [hcoe, sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), pow_succ', sub_self]
  have hQ_ne : Q ≠ 0 := fun h ↦ one_ne_zero (α := K) (by simpa [h] using hQ0.symm)
  have hQ_laurent : ((Q : K⟦X⟧) : K⸨X⸩) ≠ 0 := fun h0 ↦ by
    rw [← PowerSeries.coe_zero] at h0
    exact hQ_ne (Polynomial.coe_eq_zero_iff.mp (HahnSeries.ofPowerSeries_injective h0))
  have hR_eq : ((1 - RatFunc.C α * RatFunc.X)⁻¹ : RatFunc K) =
      algebraMap K[X] (RatFunc K) 1 / algebraMap K[X] (RatFunc K) Q := by simp [Q, one_div]
  rw [hR_eq]
  change (PowerSeries.mk (fun n ↦ α ^ n) : K⸨X⸩) = algebraMap (RatFunc K) K⸨X⸩ _
  rw [map_div₀, ← RatFunc.coePolynomial_eq_algebraMap,
    ← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe, ← RatFunc.coe_coe,
    eq_div_iff hQ_laurent, mul_comm, ← PowerSeries.coe_mul, hmul, Polynomial.coe_one]

private lemma coeff_X_pow_sq_mul_expand_one {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.X ^ (d ^ 2) *
          PowerSeries.expand d hd (PowerSeries.mk fun _ : ℕ ↦ (1 : ℂ))) =
      if d ^ 2 ≤ n ∧ d ∣ n then 1 else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hle : d ^ 2 ≤ n
  · rw [ite_eq_left hle, PowerSeries.coeff_expand]
    have hdvd_iff : (d ∣ n - d ^ 2) ↔ (d ∣ n) := by
      constructor
      · rintro ⟨q, hq⟩
        have hn : n = d * q + d ^ 2 := by omega
        exact ⟨q + d, by rw [hn, sq]; ring⟩
      · rintro ⟨q, rfl⟩
        exact ⟨q - d, by rw [Nat.mul_sub_left_distrib, ← sq]⟩
    by_cases hdvd : d ∣ n
    · rw [ite_eq_left (hdvd_iff.mpr hdvd), ite_eq_left ⟨hle, hdvd⟩, PowerSeries.coeff_mk]
    · rw [ite_eq_right (mt hdvd_iff.mp hdvd), ite_eq_right fun h ↦ hdvd h.2]
  · rw [ite_eq_right hle, ite_eq_right fun h ↦ hle h.1]

/-- The rational function `X ^ 4 / (1 - X ^ 2) + X ^ 9 / (1 - X ^ 3) ∈ RatFunc ℂ`, whose power
series coefficients vanish at every prime index while admitting no single-exponent decomposition
`P(X) + G(X ^ d)` with `d > 1`. -/
noncomputable def exampleSingleDFalse : RatFunc ℂ :=
  RatFunc.X ^ 4 / (1 - RatFunc.X ^ 2) + RatFunc.X ^ 9 / (1 - RatFunc.X ^ 3)

/-- Definitional unfolding of `exampleSingleDFalse`. -/
theorem exampleSingleDFalse_def :
    exampleSingleDFalse =
      RatFunc.X ^ 4 / (1 - RatFunc.X ^ 2) + RatFunc.X ^ 9 / (1 - RatFunc.X ^ 3) := by
  rfl

private lemma exampleSingleDFalse_eq_substXPow :
    exampleSingleDFalse =
      RatFunc.X ^ 4 * substXPow 2 (by omega) ((1 - RatFunc.X)⁻¹) +
        RatFunc.X ^ 9 * substXPow 3 (by omega) ((1 - RatFunc.X)⁻¹) := by
  rw [exampleSingleDFalse_def, map_inv₀, map_sub, map_one, substXPow_X, map_inv₀, map_sub,
    map_one, substXPow_X, div_eq_mul_inv, div_eq_mul_inv]

/-- `exampleSingleDFalse` is regular at `0`. -/
theorem isRegularAtZero_exampleSingleDFalse : IsRegularAtZero exampleSingleDFalse := by
  have h1 : IsRegularAtZero ((1 - RatFunc.X : RatFunc ℂ)⁻¹) := by
    have hcoe := coe_mk_geom_pow (1 : ℂ)
    simp only [map_one, one_mul, one_pow] at hcoe
    exact (coe_powerSeries_eq_coe_iff_toPowerSeriesAtZero_eq.mp hcoe).1
  rw [exampleSingleDFalse_eq_substXPow]
  exact ((isRegularAtZero_X.pow 4).mul (h1.map_substXPow 2 (by omega))).add
    ((isRegularAtZero_X.pow 9).mul (h1.map_substXPow 3 (by omega)))

/-- Explicit power-series coefficient formula at `0` for `exampleSingleDFalse`. -/
theorem coeff_toPowerSeriesAtZero_exampleSingleDFalse (n : ℕ) :
    PowerSeries.coeff n (toPowerSeriesAtZero exampleSingleDFalse) =
      (if 4 ≤ n ∧ 2 ∣ n then 1 else 0) + (if 9 ≤ n ∧ 3 ∣ n then 1 else 0) := by
  have hcoe1 : ((PowerSeries.mk (fun _ : ℕ ↦ (1 : ℂ)) : ℂ⟦X⟧) : ℂ⸨X⸩) =
      (((1 - RatFunc.X)⁻¹ : RatFunc ℂ) : ℂ⸨X⸩) := by simpa using coe_mk_geom_pow (1 : ℂ)
  obtain ⟨hreg1, hps1⟩ := coe_powerSeries_eq_coe_iff_toPowerSeriesAtZero_eq.mp hcoe1
  have hsub2 := hreg1.map_substXPow 2 (by omega)
  have hsub3 := hreg1.map_substXPow 3 (by omega)
  rw [exampleSingleDFalse_eq_substXPow,
    ((isRegularAtZero_X.pow 4).mul hsub2).toPowerSeriesAtZero_add
      ((isRegularAtZero_X.pow 9).mul hsub3),
    (isRegularAtZero_X.pow 4).toPowerSeriesAtZero_mul hsub2,
    (isRegularAtZero_X.pow 9).toPowerSeriesAtZero_mul hsub3,
    isRegularAtZero_X.toPowerSeriesAtZero_pow, isRegularAtZero_X.toPowerSeriesAtZero_pow,
    toPowerSeriesAtZero_X, hreg1.toPowerSeriesAtZero_substXPow,
    hreg1.toPowerSeriesAtZero_substXPow, hps1, map_add]
  simpa only [show (4 : ℕ) = 2 ^ 2 by norm_num, show (9 : ℕ) = 3 ^ 2 by norm_num] using
    congrArg₂ (· + ·) (coeff_X_pow_sq_mul_expand_one (d := 2) (by omega) n)
      (coeff_X_pow_sq_mul_expand_one (d := 3) (by omega) n)

/-- Every prime-index power-series coefficient of `exampleSingleDFalse` vanishes. -/
theorem coeff_toPowerSeriesAtZero_exampleSingleDFalse_prime {p : ℕ} (hp : p.Prime) :
    PowerSeries.coeff p (toPowerSeriesAtZero exampleSingleDFalse) = 0 := by
  rw [coeff_toPowerSeriesAtZero_exampleSingleDFalse]
  have h2 : ¬ (4 ≤ p ∧ 2 ∣ p) := fun ⟨h4, hd2⟩ ↦ by
    rcases (Nat.dvd_prime hp).mp hd2 with h | h <;> omega
  have h3 : ¬ (9 ≤ p ∧ 3 ∣ p) := fun ⟨h9, hd3⟩ ↦ by
    rcases (Nat.dvd_prime hp).mp hd3 with h | h <;> omega
  rw [ite_eq_right h2, ite_eq_right h3, add_zero]

/-- `exampleSingleDFalse` cannot be written as `P(X) + G(X ^ d)` for any polynomial `P` and
single exponent `d > 1`. -/
theorem not_exists_eq_algebraMap_add_substXPow_exampleSingleDFalse :
    ¬ ∃ (P : ℂ[X]) (d : ℕ) (hd : 1 < d) (G : RatFunc ℂ),
        exampleSingleDFalse =
          algebraMap ℂ[X] (RatFunc ℂ) P + substXPow d (by omega) G := by
  rintro ⟨P, d, hd, G, hEq⟩
  have hd_ne : d ≠ 0 := by omega
  have hsub_reg : IsRegularAtZero (substXPow d hd_ne G) := by
    rw [eq_sub_of_add_eq' hEq.symm]
    exact isRegularAtZero_exampleSingleDFalse.sub (isRegularAtZero_algebraMap P)
  have hG_reg : IsRegularAtZero G := (isRegularAtZero_substXPow_iff hd_ne).mp hsub_reg
  have hps_eq : toPowerSeriesAtZero exampleSingleDFalse =
      (P : ℂ⟦X⟧) + PowerSeries.expand d hd_ne (toPowerSeriesAtZero G) := by
    have hps := congrArg toPowerSeriesAtZero hEq
    rwa [(isRegularAtZero_algebraMap P).toPowerSeriesAtZero_add hsub_reg,
      toPowerSeriesAtZero_algebraMap, hG_reg.toPowerSeriesAtZero_substXPow] at hps
  let k : ℕ := P.natDegree + 2
  have hk_lt_pow2 : P.natDegree < 2 ^ k := (by omega : P.natDegree < k).trans k.lt_two_pow_self
  have hk_lt_pow3 : P.natDegree < 3 ^ k :=
    hk_lt_pow2.trans_le (Nat.pow_le_pow_left (by omega) k)
  have hd_dvd_2 : d ∣ 2 ^ k := by
    by_contra hndvd
    have hc := congrArg (PowerSeries.coeff (2 ^ k)) hps_eq
    rw [map_add, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hk_lt_pow2,
      zero_add, PowerSeries.coeff_expand, ite_eq_right hndvd,
      coeff_toPowerSeriesAtZero_exampleSingleDFalse] at hc
    have h4 : 4 ≤ 2 ^ k := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega)
      (by omega))
    have hnd3 : ¬ (9 ≤ 2 ^ k ∧ 3 ∣ 2 ^ k) := fun ⟨_, h3⟩ ↦ by
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3; omega
    rw [ite_eq_left ⟨h4, dvd_pow_self 2 (by omega)⟩, ite_eq_right hnd3, add_zero] at hc
    exact one_ne_zero hc
  have hd_dvd_3 : d ∣ 3 ^ k := by
    by_contra hndvd
    have hc := congrArg (PowerSeries.coeff (3 ^ k)) hps_eq
    rw [map_add, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hk_lt_pow3,
      zero_add, PowerSeries.coeff_expand, ite_eq_right hndvd,
      coeff_toPowerSeriesAtZero_exampleSingleDFalse] at hc
    have h9 : 9 ≤ 3 ^ k := le_trans (by norm_num : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by omega)
      (by omega))
    have hnd2 : ¬ (4 ≤ 3 ^ k ∧ 2 ∣ 3 ^ k) := fun ⟨_, h2⟩ ↦ by
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2; omega
    rw [ite_eq_right hnd2, ite_eq_left ⟨h9, dvd_pow_self 3 (by omega)⟩, zero_add] at hc
    exact one_ne_zero hc
  have hcop : Nat.Coprime (2 ^ k) (3 ^ k) :=
    ((by decide : Nat.Coprime 2 3).pow_left k).pow_right k
  have hd_dvd_1 : d ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hd_dvd_2 hd_dvd_3
  have := Nat.le_of_dvd zero_lt_one hd_dvd_1
  omega

/-- There exists a complex rational power series whose prime-index coefficients all vanish, yet
which is not of the form `P(X) + G(X ^ d)` for any polynomial `P` and single exponent `d > 1`. -/
theorem exists_prime_eq_zero_and_not_exists_single_substXPow :
    ∃ (a : ℕ → ℂ) (F : RatFunc ℂ),
      ((PowerSeries.mk a : ℂ⟦X⟧) : ℂ⸨X⸩) = (F : ℂ⸨X⸩) ∧
        (∀ p : ℕ, p.Prime → a p = 0) ∧
        ¬ ∃ (P : ℂ[X]) (d : ℕ) (hd : 1 < d) (G : RatFunc ℂ),
            F = algebraMap ℂ[X] (RatFunc ℂ) P + substXPow d (by omega) G := by
  let a : ℕ → ℂ := fun n ↦ PowerSeries.coeff n (toPowerSeriesAtZero exampleSingleDFalse)
  have hmk : PowerSeries.mk a = toPowerSeriesAtZero exampleSingleDFalse := by
    ext n; exact PowerSeries.coeff_mk n a
  refine ⟨a, exampleSingleDFalse, ?_,
    fun p hp ↦ coeff_toPowerSeriesAtZero_exampleSingleDFalse_prime hp,
    not_exists_eq_algebraMap_add_substXPow_exampleSingleDFalse⟩
  rw [hmk]
  exact isRegularAtZero_exampleSingleDFalse.coe_toPowerSeriesAtZero

end Papers.arxiv_2604_25151

end
