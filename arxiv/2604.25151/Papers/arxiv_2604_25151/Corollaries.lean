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

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2604_25151.DominantPoles
public import Papers.arxiv_2604_25151.LambertRigidity
public import Papers.arxiv_2604_25151.PrimeSupport

/-!
# Further Corollaries and Examples for Rational Lambert Series

This module formalizes Section 6 (*Further corollaries and examples*) of Igor Rivin,
*Zero coefficients of rational power series and rational Lambert series* (`arXiv:2604.25151`).

## Main declarations

* `Papers.«arxiv-2604.25151».isEventuallyRecurrent_divisorSum_sub_self_sub_one`,
  `Papers.«arxiv-2604.25151».divisorSum_sub_self_sub_one_prime`,
  `Papers.«arxiv-2604.25151».exists_eq_algebraMap_add_sum_substXPow_primeSquare`,
  `Papers.«arxiv-2604.25151».eventually_prime_eq_zero_and_divisorSum_eq_one`,
  `Papers.«arxiv-2604.25151».prime_and_primeSquare_coefficients_complex`:
  prime and prime-square coefficient rigidity via the prime-support decomposition.
* `Papers.«arxiv-2604.25151».lambertOperator`,
  `Papers.«arxiv-2604.25151».hasSum_lambertOperator`,
  `Papers.«arxiv-2604.25151».tsum_lambertOperator`,
  `Papers.«arxiv-2604.25151».lambertOperator_toPowerSeriesAtZero_X_div_one_sub_X`,
  `Papers.«arxiv-2604.25151».finite_posSupport_of_isRationalSeries_lambertOperator_X_div_one_sub_X`,
  `Papers.«arxiv-2604.25151».finite_posSupport_of_lambertOperator_maps_rootOfUnity_poles_complex`:
  formal operator `(T_γ G)(z) = ∑_{n ≥ 1} γ_n G(z^n)` and its rigidity on the single test function
  `z / (1 - z)` and on rational functions with poles at roots of unity.
* `Papers.«arxiv-2604.25151».eq_zero_of_periodic_of_isRationalSeries_lambertSeries`,
  `Papers.«arxiv-2604.25151».eq_zero_of_pos_periodic_of_isRationalSeries_lambertSeries_complex`:
  periodic sequences with rational Lambert series vanish identically.
* `Papers.«arxiv-2604.25151».isRecurrentFromStart_fib`,
  `Papers.«arxiv-2604.25151».not_isRationalSeries_lambertSeries_fib_complex`:
  irrationality of the Fibonacci Lambert series `∑_{n ≥ 1} F_n z^n / (1 - z^n)`.

## Source correspondence

* `\label{prop:prime-primesquare}`: `isEventuallyRecurrent_divisorSum_sub_self_sub_one`,
  `divisorSum_sub_self_sub_one_prime`, `exists_eq_algebraMap_add_sum_substXPow_primeSquare`,
  `eventually_prime_eq_zero_and_divisorSum_eq_one`,
  `eventually_prime_eq_zero_and_divisorSum_eq_zero_of_eq_zero`,
  `prime_and_primeSquare_coefficients_complex`
* `\label{cor:operator}`: `lambertOperator`, `hasSum_lambertOperator`,
  `lambertOperator_toPowerSeriesAtZero_X_div_one_sub_X`,
  `finite_posSupport_of_isRationalSeries_lambertOperator_X_div_one_sub_X_complex`,
  `finite_posSupport_of_lambertOperator_maps_rootOfUnity_poles_complex`
* Section 6 Corollary (periodic coefficients):
  `eq_zero_of_periodic_of_isRationalSeries_lambertSeries`,
  `eq_zero_of_periodic_of_isRationalSeries_lambertSeries_complex`,
  `eq_zero_of_pos_periodic_of_isRationalSeries_lambertSeries_complex`
* Section 6 Corollary (Fibonacci example):
  `isRecurrentFromStart_fib`, `not_isRationalSeries_lambertSeries_fib`,
  `not_isRationalSeries_lambertSeries_fib_complex`
-/

public section

namespace Papers.arxiv_2604_25151

open Finset LinearRecurrence Polynomial
open scoped PowerSeries LaurentSeries RatFunc PowerSeries.WithPiTopology

/-! ### 1. Prime and prime-square coefficients (Proposition 6.1) -/

section PrimePrimeSquare

variable {K : Type*} [Field K]

/-- If both `γ : ℕ → K` and its divisor-sum sequence `b n = ∑ d ∈ n.divisors, γ d` are eventually
linearly recurrent, then `c n = b n - γ n - γ 1` is eventually linearly recurrent. -/
theorem isEventuallyRecurrent_divisorSum_sub_self_sub_one {γ : ℕ → K}
    (hγ : IsEventuallyRecurrent γ)
    (hb : IsEventuallyRecurrent (fun n ↦ ∑ d ∈ n.divisors, γ d)) :
    IsEventuallyRecurrent (fun n ↦ (∑ d ∈ n.divisors, γ d) - γ n - γ 1) :=
  (hb.sub hγ).sub (IsEventuallyRecurrent.const (γ 1))

/-- For every prime `p`, the adjusted divisor sum `(∑ d ∈ p.divisors, γ d) - γ p - γ 1` vanishes. -/
theorem divisorSum_sub_self_sub_one_prime {R : Type*} [AddCommGroup R] (γ : ℕ → R) {p : ℕ}
    (hp : p.Prime) :
    (∑ d ∈ p.divisors, γ d) - γ p - γ 1 = 0 := by
  have hp_div : ∑ d ∈ p.divisors, γ d = γ 1 + γ p := by
    have hp1 : p = p ^ 1 := (pow_one p).symm
    conv_lhs => rw [hp1]
    rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
      pow_one]
  rw [hp_div]
  abel

private lemma divisorSum_sub_self_sub_one_prime_sq {R : Type*} [AddCommGroup R] (γ : ℕ → R)
    {p : ℕ} (hp : p.Prime) :
    (∑ d ∈ (p ^ 2).divisors, γ d) - γ (p ^ 2) - γ 1 = γ p := by
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  abel

section CharZeroField

variable [CharZero K]

/-- Over a characteristic-zero field `K`, if `γ` and `b n = ∑ d ∈ n.divisors, γ d` are eventually
linearly recurrent, then the positive-index generating function of `c n = b n - γ n - γ 1`
represents a rational function `F : RatFunc K` decomposing as a polynomial plus a finite sum of
proper-power rational functions `H_j(X ^ {d_j})` with `1 < d_j`. -/
theorem exists_eq_algebraMap_add_sum_substXPow_primeSquare {γ : ℕ → K}
    (hγ : IsEventuallyRecurrent γ)
    (hb : IsEventuallyRecurrent (fun n ↦ ∑ d ∈ n.divisors, γ d)) :
    let c : ℕ → K := fun n ↦ (∑ d ∈ n.divisors, γ d) - γ n - γ 1
    ∃ (F : RatFunc K) (P : K[X]) (m : ℕ) (d : Fin m → ℕ) (hd : ∀ j, 1 < d j)
      (H : Fin m → RatFunc K),
      (((PowerSeries.mk c).properPart : K⟦X⟧) : K⸨X⸩) = (F : K⸨X⸩) ∧
        (∀ j, IsRegularAtZero (H j)) ∧
        F = algebraMap K[X] (RatFunc K) P +
          ∑ j : Fin m, substXPow (d j) (by have := hd j; omega) (H j) := by
  intro c
  have hc_rec : IsEventuallyRecurrent c := isEventuallyRecurrent_divisorSum_sub_self_sub_one hγ hb
  have hc_rat : IsRationalSeries (PowerSeries.mk c).properPart :=
    (isRationalSeries_properPart_mk_iff_isEventuallyRecurrent c).mpr hc_rec
  obtain ⟨F, hF⟩ := (isRationalSeries_iff _).mp hc_rat
  let c' : ℕ → K := fun n ↦ if n = 0 then 0 else c n
  have hmk : PowerSeries.mk c' = (PowerSeries.mk c).properPart := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_properPart, PowerSeries.coeff_mk]
  have hF' : ((PowerSeries.mk c' : K⟦X⟧) : K⸨X⸩) = (F : K⸨X⸩) := hmk.symm ▸ hF
  have hp' : ∀ᶠ p in Filter.atTop, Nat.Prime p → c' p = 0 :=
    Filter.Eventually.of_forall fun p hp ↦ by
      dsimp only [c']
      rw [ite_eq_right hp.ne_zero]
      exact divisorSum_sub_self_sub_one_prime γ hp
  obtain ⟨P, m, d, hd, H, hH_reg, hEq⟩ :=
    exists_isRegularAtZero_and_eq_algebraMap_add_sum_substXPow hF' hp'
  exact ⟨F, P, m, d, hd, H, hF, hH_reg, hEq⟩

/-- Direct proof of the prime-index vanishing consequence in Proposition 6.1 via the prime-support
modulus (`exists_gcd_gt_one_of_isEventuallyRecurrent_prime_eq_zero`) and the prime-square identity
`c (p ^ 2) = γ p`: if both `γ` and `b n = ∑ d ∈ n.divisors, γ d` are eventually linearly recurrent
over a characteristic-zero field `K`, then `γ p = 0` and `b p = γ 1` for all sufficiently large
primes `p`. -/
theorem eventually_prime_eq_zero_and_divisorSum_eq_one {γ : ℕ → K}
    (hγ : IsEventuallyRecurrent γ)
    (hb : IsEventuallyRecurrent (fun n ↦ ∑ d ∈ n.divisors, γ d)) :
    ∀ᶠ p in Filter.atTop, Nat.Prime p → γ p = 0 ∧ (∑ d ∈ p.divisors, γ d) = γ 1 := by
  let c : ℕ → K := fun n ↦ (∑ d ∈ n.divisors, γ d) - γ n - γ 1
  have hc_rec : IsEventuallyRecurrent c := isEventuallyRecurrent_divisorSum_sub_self_sub_one hγ hb
  have hc_prime : ∀ᶠ p in Filter.atTop, Nat.Prime p → c p = 0 :=
    Filter.Eventually.of_forall fun p hp ↦ divisorSum_sub_self_sub_one_prime γ hp
  obtain ⟨k, N₀, hk_pos, hgcd⟩ :=
    exists_gcd_gt_one_of_isEventuallyRecurrent_prime_eq_zero hc_rec hc_prime
  refine Filter.eventually_atTop.mpr ⟨max (k + 1) N₀, fun p hp_ge hp ↦ ?_⟩
  have hpk : k < p := lt_of_lt_of_le (Nat.lt_succ_self k) ((le_max_left _ _).trans hp_ge)
  have hpN₀ : N₀ ≤ p := (le_max_right _ _).trans hp_ge
  have hndvd : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk_pos hpk
  have hcop : Nat.Coprime (p ^ 2) k := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left 2
  have hp2_ge : N₀ ≤ p ^ 2 := hpN₀.trans (by nlinarith [hp.one_le])
  have hcp2 : c (p ^ 2) = 0 := by
    by_contra hne
    have hgt : 1 < Nat.gcd (p ^ 2) k := hgcd (p ^ 2) hp2_ge hne
    rw [hcop.gcd_eq_one] at hgt
    omega
  have hγp : γ p = 0 := by
    rw [← divisorSum_sub_self_sub_one_prime_sq γ hp]
    exact hcp2
  have hbp : ∑ d ∈ p.divisors, γ d = γ 1 := by
    have h0 := divisorSum_sub_self_sub_one_prime γ hp
    rw [hγp, sub_zero, sub_eq_zero] at h0
    exact h0
  exact ⟨hγp, hbp⟩

/-- If `γ 1 = 0` in Proposition 6.1, then both `γ p = 0` and `∑ d ∈ p.divisors, γ d = 0` for all
sufficiently large primes `p`. -/
theorem eventually_prime_eq_zero_and_divisorSum_eq_zero_of_eq_zero {γ : ℕ → K}
    (hγ : IsEventuallyRecurrent γ)
    (hb : IsEventuallyRecurrent (fun n ↦ ∑ d ∈ n.divisors, γ d)) (hγ1 : γ 1 = 0) :
    ∀ᶠ p in Filter.atTop, Nat.Prime p → γ p = 0 ∧ (∑ d ∈ p.divisors, γ d) = 0 := by
  filter_upwards [eventually_prime_eq_zero_and_divisorSum_eq_one hγ hb] with p hp hprime
  simpa [hγ1] using hp hprime

end CharZeroField

/-- **Proposition 6.1 (prime and prime-square coefficients) over `ℂ`.** If `γ : ℕ → ℂ` and its
divisor-sum sequence `b n = ∑ d ∈ n.divisors, γ d` are eventually linearly recurrent and
`c n = b n - γ n - γ 1`, then `c` is eventually linearly recurrent, `c p = 0` for every prime `p`,
the positive-index generating function `∑_{n ≥ 1} c_n z^n` decomposes as a polynomial plus a finite
sum of proper-power rational functions `H_j(z ^ {d_j})` (`d_j > 1`), and for all sufficiently large
primes `p`, `γ p = 0` and `b p = γ 1`. -/
theorem prime_and_primeSquare_coefficients_complex {γ : ℕ → ℂ}
    (hγ : IsEventuallyRecurrent γ)
    (hb : IsEventuallyRecurrent (fun n ↦ ∑ d ∈ n.divisors, γ d)) :
    let c : ℕ → ℂ := fun n ↦ (∑ d ∈ n.divisors, γ d) - γ n - γ 1
    IsEventuallyRecurrent c ∧
      (∀ p : ℕ, p.Prime → c p = 0) ∧
      (∃ (F : RatFunc ℂ) (P : ℂ[X]) (m : ℕ) (d : Fin m → ℕ) (hd : ∀ j, 1 < d j)
        (H : Fin m → RatFunc ℂ),
        (((PowerSeries.mk c).properPart : ℂ⟦X⟧) : ℂ⸨X⸩) = (F : ℂ⸨X⸩) ∧
          (∀ j, IsRegularAtZero (H j)) ∧
          F = algebraMap ℂ[X] (RatFunc ℂ) P +
            ∑ j : Fin m, substXPow (d j) (by have := hd j; omega) (H j)) ∧
      (∀ᶠ p in Filter.atTop, Nat.Prime p → γ p = 0 ∧ (∑ d ∈ p.divisors, γ d) = γ 1) :=
  ⟨isEventuallyRecurrent_divisorSum_sub_self_sub_one hγ hb,
    fun _ hp ↦ divisorSum_sub_self_sub_one_prime γ hp,
    exists_eq_algebraMap_add_sum_substXPow_primeSquare hγ hb,
    eventually_prime_eq_zero_and_divisorSum_eq_one hγ hb⟩

end PrimePrimeSquare

/-! ### 2. The formal Lambert operator `T_γ` and Corollary 6.3 -/

section LambertOperator

/-- The formal Lambert-type operator `(T_γ G)(z) = ∑_{n ≥ 1} γ_n G(z^n)` acting on formal power
series `G : R⟦X⟧` (with `constantCoeff G = 0`), defined coefficientwise by the Dirichlet
convolution `m ↦ if m = 0 then 0 else ∑ d ∈ m.divisors, γ d * coeff (m / d) G`. -/
noncomputable def lambertOperator {R : Type*} [Semiring R] (γ : ℕ → R) (G : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦
    if m = 0 then 0 else ∑ d ∈ m.divisors, γ d * PowerSeries.coeff (m / d) G

/-- Definitional unfolding of `lambertOperator`. -/
theorem lambertOperator_def {R : Type*} [Semiring R] (γ : ℕ → R) (G : R⟦X⟧) :
    lambertOperator γ G = PowerSeries.mk fun m ↦
      if m = 0 then 0 else ∑ d ∈ m.divisors, γ d * PowerSeries.coeff (m / d) G := by
  rfl

/-- Coefficient formula for `lambertOperator γ G`. -/
@[simp, grind =]
theorem coeff_lambertOperator {R : Type*} [Semiring R] (γ : ℕ → R) (G : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (lambertOperator γ G) =
      if m = 0 then 0 else ∑ d ∈ m.divisors, γ d * PowerSeries.coeff (m / d) G := by
  rw [lambertOperator_def, PowerSeries.coeff_mk]

/-- The constant term of `lambertOperator γ G` is `0`. -/
@[simp]
theorem constantCoeff_lambertOperator {R : Type*} [Semiring R] (γ : ℕ → R) (G : R⟦X⟧) :
    PowerSeries.constantCoeff (lambertOperator γ G) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_lambertOperator]
  simp

/-- In the coefficientwise product topology (`PowerSeries.WithPiTopology`), whenever `G : R⟦X⟧`
has zero constant term (`PowerSeries.constantCoeff G = 0`), the formal series
`∑_{n ≥ 1} γ_n G(X^n)` converges to `lambertOperator γ G`. -/
theorem hasSum_lambertOperator {R : Type*} [CommRing R] [TopologicalSpace R]
    (γ : ℕ → R) {G : R⟦X⟧} (hG0 : PowerSeries.constantCoeff G = 0) :
    HasSum (fun n : ℕ ↦ PowerSeries.C (γ (n + 1)) * PowerSeries.expand (n + 1) (Nat.succ_ne_zero n)
      G) (lambertOperator γ G) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R]
  intro m
  have hterm (n : ℕ) :
      PowerSeries.coeff m
          (PowerSeries.C (γ (n + 1)) * PowerSeries.expand (n + 1) (Nat.succ_ne_zero n) G) =
        if n + 1 ∣ m then γ (n + 1) * PowerSeries.coeff (m / (n + 1)) G else 0 := by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_expand]
    split_ifs <;> simp
  rcases eq_or_ne m 0 with rfl | hm0
  · have hzero : ∀ n : ℕ,
        PowerSeries.coeff 0
          (PowerSeries.C (γ (n + 1)) * PowerSeries.expand (n + 1) (Nat.succ_ne_zero n) G) = 0 := by
      intro n
      rw [hterm n, ite_eq_left (dvd_zero _), Nat.zero_div,
        PowerSeries.coeff_zero_eq_constantCoeff, hG0, mul_zero]
    rw [coeff_lambertOperator, ite_eq_left rfl]
    simp_rw [hzero]
    exact hasSum_zero
  · have hvanish : ∀ n ∉ Finset.range m,
        PowerSeries.coeff m
          (PowerSeries.C (γ (n + 1)) * PowerSeries.expand (n + 1) (Nat.succ_ne_zero n) G) = 0 := by
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      rw [hterm n, ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm0) (by omega))]
    have hfin : ∑ n ∈ Finset.range m,
        PowerSeries.coeff m
          (PowerSeries.C (γ (n + 1)) * PowerSeries.expand (n + 1) (Nat.succ_ne_zero n) G) =
          PowerSeries.coeff m (lambertOperator γ G) := by
      rw [coeff_lambertOperator, ite_eq_right hm0]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn_lt, hdvd⟩ := Finset.mem_filter.mp hn
        exact Nat.mem_divisors.mpr ⟨hdvd, hm0⟩
      · intro d hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hd_le : d ≤ m := Nat.divisor_le hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel hd_pos]
        exact Nat.dvd_of_mem_divisors hd
      · intro _ _; omega
      · intro d hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        omega
      · intro _ _; rfl
    exact hfin ▸ hasSum_sum_of_ne_finset_zero hvanish

/-- Over a Hausdorff topological commutative ring `R`, the topological sum
`∑'_{n ≥ 0} C (γ (n + 1)) * expand (n + 1) _ G` equals `lambertOperator γ G` whenever
`constantCoeff G = 0`. -/
theorem tsum_lambertOperator {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (γ : ℕ → R) {G : R⟦X⟧} (hG0 : PowerSeries.constantCoeff G = 0) :
    (∑' n : ℕ, PowerSeries.C (γ (n + 1)) * PowerSeries.expand (n + 1) (Nat.succ_ne_zero n) G) =
      lambertOperator γ G :=
  (hasSum_lambertOperator γ hG0).tsum_eq

section OperatorField

variable {K : Type*} [Field K]

private lemma coe_X_mul_mk_one_eq_X_div_one_sub_X :
    ((PowerSeries.X * PowerSeries.mk (1 : ℕ → K) : K⟦X⟧) : K⸨X⸩) =
      ((RatFunc.X / (1 - RatFunc.X) : RatFunc K) : K⸨X⸩) := by
  have h1 := coe_lambertTerm_eq_div (K := K) 1 1 (m := 1) le_rfl
  simp only [pow_one, map_one, one_mul] at h1
  have hterm :
      lambertTerm (1 : K) 1 1 = PowerSeries.X * PowerSeries.mk (1 : ℕ → K) := by
    ext n
    rw [coeff_lambertTerm]
    cases n with
    | zero => simp
    | succ m =>
      simp [PowerSeries.coeff_succ_X_mul]
  rwa [← hterm]

/-- The rational test function `X / (1 - X) ∈ RatFunc K` is regular at `0`. -/
theorem isRegularAtZero_X_div_one_sub_X :
    IsRegularAtZero (RatFunc.X / (1 - RatFunc.X) : RatFunc K) :=
  (coe_powerSeries_eq_coe_iff_toPowerSeriesAtZero_eq.mp
    coe_X_mul_mk_one_eq_X_div_one_sub_X).1

/-- The formal power series expansion at `0` of `X / (1 - X)` is `X * ∑ X^n = ∑_{k ≥ 1} X^k`. -/
theorem toPowerSeriesAtZero_X_div_one_sub_X :
    toPowerSeriesAtZero (RatFunc.X / (1 - RatFunc.X) : RatFunc K) =
      PowerSeries.X * PowerSeries.mk (1 : ℕ → K) :=
  (coe_powerSeries_eq_coe_iff_toPowerSeriesAtZero_eq.mp
    coe_X_mul_mk_one_eq_X_div_one_sub_X).2

/-- The test function `X / (1 - X)` has zero constant term at `0`. -/
theorem constantCoeff_toPowerSeriesAtZero_X_div_one_sub_X :
    PowerSeries.constantCoeff (toPowerSeriesAtZero (RatFunc.X / (1 - RatFunc.X) : RatFunc K)) =
      0 := by
  rw [toPowerSeriesAtZero_X_div_one_sub_X, map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- The finite pole set of `X / (1 - X) ∈ RatFunc K` is `{1}`. -/
theorem poleSet_X_div_one_sub_X :
    poleSet (RatFunc.X / (1 - RatFunc.X) : RatFunc K) = {1} := by
  set F : RatFunc K := RatFunc.X / (1 - RatFunc.X)
  have hden_ne : (1 - RatFunc.X : RatFunc K) ≠ 0 := by
    intro h0
    have h1 : (algebraMap K[X] (RatFunc K) (1 - Polynomial.X) : RatFunc K) = 0 := by
      simpa using h0
    have hpoly : (1 - Polynomial.X : K[X]) = 0 :=
      (map_eq_zero_iff _ (RatFunc.algebraMap_injective K)).mp h1
    have hc := congrArg (fun p : K[X] ↦ p.coeff 0) hpoly
    simp at hc
  have hF_alg : F = algebraMap K[X] (RatFunc K) Polynomial.X /
      algebraMap K[X] (RatFunc K) (1 - Polynomial.X) := by
    simp [F]
  have hF_denom_alg : algebraMap K[X] (RatFunc K) F.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr F.denom_ne_zero
  have hD_alg : algebraMap K[X] (RatFunc K) (1 - Polynomial.X) ≠ 0 := by
    simpa using hden_ne
  have hcross : F.num * (1 - Polynomial.X) = Polynomial.X * F.denom := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_mul, ← div_eq_div_iff hF_denom_alg hD_alg, F.num_div_denom, hF_alg]
  ext z
  rw [mem_poleSet_iff, Set.mem_singleton_iff]
  have hcross_z : F.num.eval z * (1 - z) = z * F.denom.eval z := by
    have hev := congrArg (Polynomial.eval z) hcross
    simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X] using hev
  constructor
  · intro hden_z
    have hnum_nz : F.num.eval z ≠ 0 := fun hnum_z ↦ by
      obtain ⟨u, v, huv⟩ := F.isCoprime_num_denom
      have hev := congrArg (Polynomial.eval z) huv
      simp [hnum_z, hden_z] at hev
    rw [hden_z, mul_zero] at hcross_z
    have h1z : 1 - z = 0 := (mul_eq_zero.mp hcross_z).resolve_left hnum_nz
    exact (sub_eq_zero.mp h1z).symm
  · rintro rfl
    rw [sub_self, mul_zero, one_mul] at hcross_z
    exact hcross_z.symm

/-- Every pole of `X / (1 - X) ∈ RatFunc K` is a root of unity (`IsOfFinOrder`). -/
theorem forall_poleSet_isOfFinOrder_X_div_one_sub_X :
    ∀ p ∈ poleSet (RatFunc.X / (1 - RatFunc.X) : RatFunc K), IsOfFinOrder p := by
  intro p hp
  rw [poleSet_X_div_one_sub_X, Set.mem_singleton_iff] at hp
  subst hp
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, zero_lt_one, one_pow 1⟩

/-- Evaluating the formal operator `T_γ` on `z / (1 - z)` recovers the Lambert series `L_γ(z)`. -/
theorem lambertOperator_toPowerSeriesAtZero_X_div_one_sub_X (γ : ℕ → K) :
    lambertOperator γ (toPowerSeriesAtZero (RatFunc.X / (1 - RatFunc.X) : RatFunc K)) =
      lambertSeries γ := by
  ext m
  rw [coeff_lambertOperator, coeff_lambertSeries, toPowerSeriesAtZero_X_div_one_sub_X]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rw [ite_eq_right hm0]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hq_pos : 0 < m / d := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
    have hcoeff : PowerSeries.coeff (m / d) (PowerSeries.X * PowerSeries.mk (1 : ℕ → K)) = 1 := by
      have hsub : m / d = (m / d - 1) + 1 := by omega
      rw [hsub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      rfl
    rw [hcoeff, mul_one]

/-- **Corollary 6.3 (first part).** Over any field `K`, if `γ` is eventually linearly recurrent and
`T_γ(X / (1 - X))` is rational, then `{n : ℕ | 1 ≤ n ∧ γ n ≠ 0}` is finite. -/
theorem finite_posSupport_of_isRationalSeries_lambertOperator_X_div_one_sub_X {γ : ℕ → K}
    (hγ : IsEventuallyRecurrent γ)
    (hT : IsRationalSeries
      (lambertOperator γ (toPowerSeriesAtZero (RatFunc.X / (1 - RatFunc.X) : RatFunc K)))) :
    {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite := by
  rw [lambertOperator_toPowerSeriesAtZero_X_div_one_sub_X] at hT
  exact (isRationalSeries_lambertSeries_iff_finite_posSupport
    ((isRationalSeries_mk_iff_isEventuallyRecurrent γ).mpr hγ)).mp hT

/-- **Corollary 6.3 (second part).** Over any field `K`, if `γ` is eventually linearly recurrent
and `T_γ` sends every rational function regular at `0` with vanishing constant term whose poles are
all roots of unity to a rational formal power series, then `{n : ℕ | 1 ≤ n ∧ γ n ≠ 0}` is finite. -/
theorem finite_posSupport_of_lambertOperator_maps_rootOfUnity_poles {γ : ℕ → K}
    (hγ : IsEventuallyRecurrent γ)
    (hT : ∀ G : RatFunc K, IsRegularAtZero G →
      PowerSeries.constantCoeff (toPowerSeriesAtZero G) = 0 →
      (∀ p ∈ poleSet G, IsOfFinOrder p) →
      IsRationalSeries (lambertOperator γ (toPowerSeriesAtZero G))) :
    {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite :=
  finite_posSupport_of_isRationalSeries_lambertOperator_X_div_one_sub_X hγ
    (hT (RatFunc.X / (1 - RatFunc.X)) isRegularAtZero_X_div_one_sub_X
      constantCoeff_toPowerSeriesAtZero_X_div_one_sub_X
      forall_poleSet_isOfFinOrder_X_div_one_sub_X)

end OperatorField

/-- Complex specialization of Corollary 6.3 (first part): if `γ : ℕ → ℂ` is eventually linearly
recurrent and `T_γ(z / (1 - z))` is rational, then `γ` is finitely supported. -/
theorem finite_posSupport_of_isRationalSeries_lambertOperator_X_div_one_sub_X_complex {γ : ℕ → ℂ}
    (hγ : IsEventuallyRecurrent γ)
    (hT : IsRationalSeries
      (lambertOperator γ (toPowerSeriesAtZero (RatFunc.X / (1 - RatFunc.X) : RatFunc ℂ)))) :
    {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite :=
  finite_posSupport_of_isRationalSeries_lambertOperator_X_div_one_sub_X hγ hT

/-- Complex specialization of Corollary 6.3 (second part): if `γ : ℕ → ℂ` is eventually linearly
recurrent and `T_γ` sends every rational function regular at `0` with vanishing constant term whose
poles are all roots of unity to a rational power series, then `γ` is finitely supported. -/
theorem finite_posSupport_of_lambertOperator_maps_rootOfUnity_poles_complex {γ : ℕ → ℂ}
    (hγ : IsEventuallyRecurrent γ)
    (hT : ∀ G : RatFunc ℂ, IsRegularAtZero G →
      PowerSeries.constantCoeff (toPowerSeriesAtZero G) = 0 →
      (∀ p ∈ poleSet G, IsOfFinOrder p) →
      IsRationalSeries (lambertOperator γ (toPowerSeriesAtZero G))) :
    {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite :=
  finite_posSupport_of_lambertOperator_maps_rootOfUnity_poles hγ hT

end LambertOperator

/-! ### 3. Periodic coefficients (Section 6 Corollary) -/

section PeriodicCoefficients

variable {K : Type*} [Field K]

/-- Over any field `K`, if `γ : ℕ → K` is `T`-periodic (`0 < T`) on `ℕ` and
`lambertSeries γ` is rational, then `γ` is identically zero. -/
theorem eq_zero_of_periodic_of_isRationalSeries_lambertSeries {γ : ℕ → K} {T : ℕ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (hL : IsRationalSeries (lambertSeries γ)) :
    γ = 0 := by
  have hrec : IsEventuallyRecurrent γ := IsEventuallyRecurrent.of_periodic hT hper
  have hfin : {n : ℕ | 1 ≤ n ∧ γ n ≠ 0}.Finite :=
    (isRationalSeries_lambertSeries_iff_finite_posSupport
      ((isRationalSeries_mk_iff_isEventuallyRecurrent γ).mpr hrec)).mp hL
  ext n
  by_contra hne
  have hinf : {m : ℕ | 1 ≤ m ∧ γ m ≠ 0}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ n + (k + 1) * T)
      (fun a b h ↦ by
        dsimp only at h
        have h1 : (a + 1) * T = (b + 1) * T := Nat.add_left_cancel h
        have h2 : a + 1 = b + 1 := Nat.eq_of_mul_eq_mul_right hT h1
        omega) fun k ↦ ⟨by nlinarith, ?_⟩
    have heq : γ (n + (k + 1) * T) = γ n := by
      have hmul := hper.nat_mul (k + 1) n
      simpa only [Nat.cast_id] using hmul
    rwa [heq]
  exact hinf hfin

/-- Over any field `K`, if `γ : ℕ → K` is `T`-periodic (`0 < T`) on positive indices `n ≥ 1` and
`lambertSeries γ` is rational, then `γ n = 0` for all `n ≥ 1`. -/
theorem eq_zero_of_pos_periodic_of_isRationalSeries_lambertSeries {γ : ℕ → K} {T : ℕ} (hT : 0 < T)
    (hper : ∀ n ≥ 1, γ (n + T) = γ n) (hL : IsRationalSeries (lambertSeries γ)) :
    ∀ n ≥ 1, γ n = 0 := by
  let γ' : ℕ → K := fun n ↦ if n = 0 then γ T else γ n
  have hper' : Function.Periodic γ' T := fun n ↦ by
    dsimp only [γ']
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hT.ne']
    · rw [ite_eq_right (by omega), ite_eq_right hn0]
      exact hper n (Nat.pos_of_ne_zero hn0)
  have hL' : lambertSeries γ' = lambertSeries γ := by
    ext m
    rw [coeff_lambertSeries, coeff_lambertSeries]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    dsimp only [γ']
    exact ite_eq_right (Nat.pos_of_mem_divisors hd).ne'
  have hzero := eq_zero_of_periodic_of_isRationalSeries_lambertSeries hT hper' (hL'.symm ▸ hL)
  intro n hn
  have h0 := congrFun hzero n
  simpa [γ', Nat.one_le_iff_ne_zero.mp hn] using h0

end PeriodicCoefficients

/-- Complex specialization (Section 6 Corollary): if `γ : ℕ → ℂ` is periodic (`0 < T`) and its
Lambert series is rational, then `γ = 0`. -/
theorem eq_zero_of_periodic_of_isRationalSeries_lambertSeries_complex {γ : ℕ → ℂ} {T : ℕ}
    (hT : 0 < T) (hper : Function.Periodic γ T)
    (hL : IsRationalSeries (lambertSeries γ)) :
    γ = 0 :=
  eq_zero_of_periodic_of_isRationalSeries_lambertSeries hT hper hL

/-- Complex specialization (1-indexed form): if `γ : ℕ → ℂ` is periodic on positive indices
`n ≥ 1` (`0 < T`) and its Lambert series is rational, then `γ n = 0` for all `n ≥ 1`. -/
theorem eq_zero_of_pos_periodic_of_isRationalSeries_lambertSeries_complex {γ : ℕ → ℂ} {T : ℕ}
    (hT : 0 < T) (hper : ∀ n ≥ 1, γ (n + T) = γ n)
    (hL : IsRationalSeries (lambertSeries γ)) :
    ∀ n ≥ 1, γ n = 0 :=
  eq_zero_of_pos_periodic_of_isRationalSeries_lambertSeries hT hper hL

/-! ### 4. Fibonacci Lambert series example (Section 6 Corollary) -/

/-- Over any nontrivial commutative ring `R`, the Fibonacci sequence `n ↦ (Nat.fib n : R)` is
linearly recurrent from the start via `F_{n+2} = F_{n+1} + F_n`. -/
theorem isRecurrentFromStart_fib {R : Type*} [CommRing R] [Nontrivial R] :
    IsRecurrentFromStart (fun n ↦ (Nat.fib n : R)) := by
  rw [isRecurrentFromStart_iff]
  refine ⟨⟨2, ![1, 1]⟩, Nat.le_succ 1, by simp, fun n ↦ ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_one, one_mul, add_zero]
  rw [Nat.fib_add_two (n := n), Nat.cast_add]

/-- Over any characteristic-zero field `K`, the Fibonacci Lambert series
`∑_{n ≥ 1} F_n X^n / (1 - X^n)` is not a rational formal power series. -/
theorem not_isRationalSeries_lambertSeries_fib {K : Type*} [Field K] [CharZero K] :
    ¬ IsRationalSeries (lambertSeries (fun n ↦ (Nat.fib n : K))) := by
  have hΓ : IsRationalSeries (PowerSeries.mk fun n ↦ (Nat.fib n : K)) :=
    (isRationalSeries_mk_iff_isEventuallyRecurrent _).mpr
      isRecurrentFromStart_fib.isEventuallyRecurrent
  rw [isRationalSeries_lambertSeries_iff_finite_posSupport hΓ]
  refine Set.Infinite.not_finite ?_
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k + 1)
    (fun _ _ (h : _ + 1 = _ + 1) ↦ by omega) fun k ↦ ⟨by omega, ?_⟩
  exact Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (Nat.succ_pos k)).ne'

/-- **Section 6 Corollary (Fibonacci example).** The complex Fibonacci Lambert series
`∑_{n ≥ 1} F_n z^n / (1 - z^n)` is not a rational formal power series. -/
theorem not_isRationalSeries_lambertSeries_fib_complex :
    ¬ IsRationalSeries (lambertSeries (fun n ↦ (Nat.fib n : ℂ))) :=
  not_isRationalSeries_lambertSeries_fib

end Papers.arxiv_2604_25151

end
