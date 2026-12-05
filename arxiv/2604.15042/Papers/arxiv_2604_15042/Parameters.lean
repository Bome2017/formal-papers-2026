module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import Mathlib.Data.Int.NatPrime

/-!
# Sieve Parameters, Signed Shifts, and Asymptotic Bounds

This module defines the sieve parameters, unified signed shifts, modulus $W = P(w)^4$, unique shift
matching index, and Maynard-type sieve weights used in the formalization of upper bounds for
$\Omega(n \pm k)$ over consecutive shifts, together with all asymptotic parameter bounds needed
downstream, matching `arXiv:2604.15042v3`.

## Main declarations

- `Papers.arxiv_2604_15042.signedShift`: unified forward/backward shift $n \pm k$ controlled by
  `σ : Bool`, with divisibility lemmas `Papers.arxiv_2604_15042.pow_dvd_signedShift_iff` and
  `Papers.arxiv_2604_15042.dvd_natAbs_sub_of_dvd_signedShift`.
- `Papers.arxiv_2604_15042.wParam`, `Papers.arxiv_2604_15042.KParam`,
  `Papers.arxiv_2604_15042.KPlusParam`, `Papers.arxiv_2604_15042.RParam`,
  `Papers.arxiv_2604_15042.TParam`: the real and integer sieve parameters $w = 0.15 \log x$,
  $K = \lfloor (\log x)^{1/1000} \rfloor$, $K_+ = x^{1/100}$,
  $R_k = x^{1/(100(A+1)k^{50})}$ for $k \le K$ (and $w$ otherwise), and
  $T = x^{1/(10 A \log k)}$.
- `Papers.arxiv_2604_15042.primorialW`, `Papers.arxiv_2604_15042.modulusW`,
  `Papers.arxiv_2604_15042.nat_totient_modulusW_ratio`: the primorial $P(w)$, fourth-power modulus
  $W = P(w)^4 \le x^{0.61}$, and Euler product formula for $W / \varphi(W)$.
- `Papers.arxiv_2604_15042.eventually_modulusW_le`,
  `Papers.arxiv_2604_15042.eventually_KParam_lt_wParam`,
  `Papers.arxiv_2604_15042.eventually_one_le_KParam`,
  `Papers.arxiv_2604_15042.eventually_log_RParam_ge`,
  `Papers.arxiv_2604_15042.eventually_wParam_le_RParam`,
  `Papers.arxiv_2604_15042.eventually_two_le_wParam`,
  `Papers.arxiv_2604_15042.eventually_prod_RParam_sq_le`,
  `Papers.arxiv_2604_15042.eventually_prod_log_RParam_le`,
  `Papers.arxiv_2604_15042.eventually_totient_ratio_pow_KParam_le`,
  `Papers.arxiv_2604_15042.eventually_sum_inv_primes_RParam_TParam_le`:
  asymptotic bounds for all sieve parameters as $x \to \infty$.
- `Papers.arxiv_2604_15042.existsUnique_shift_match`,
  `Papers.arxiv_2604_15042.matchIndex`: uniqueness and extraction of the shift index
  $k_{\ast, p} \in [1, K]$ with $p \mid |k_\ast - k|$.
- `Papers.arxiv_2604_15042.sieveFactor`, `Papers.arxiv_2604_15042.sieveWeight`,
  `Papers.arxiv_2604_15042.sieveSum`: the sieve factors, non-negative weights $\nu(n)$, and
  divisibility-restricted sums $P_{k_\ast}(d_\ast)$.

## Source correspondence

- `main__1_.tex` (v3), Section 5 (Proposition
  `\label{prop:largedeviations}`): `Papers.arxiv_2604_15042.wParam`,
  `Papers.arxiv_2604_15042.KParam`, `Papers.arxiv_2604_15042.KPlusParam`,
  `Papers.arxiv_2604_15042.RParam`, `Papers.arxiv_2604_15042.TParam`,
  `Papers.arxiv_2604_15042.eventually_sum_inv_primes_RParam_TParam_le`.
- `main__1_.tex` (v3), Subsection 6.1:
  `Papers.arxiv_2604_15042.primorialW`, `Papers.arxiv_2604_15042.modulusW`,
  `Papers.arxiv_2604_15042.sieveFactor`, `Papers.arxiv_2604_15042.sieveWeight`,
  `Papers.arxiv_2604_15042.eventually_modulusW_le`.
- `main__1_.tex` (v3), Subsection 6.2 (Lemma
  `\label{lem:sieve-integral}`): `Papers.arxiv_2604_15042.sieveSum`,
  `Papers.arxiv_2604_15042.existsUnique_shift_match`, `Papers.arxiv_2604_15042.matchIndex`,
  `Papers.arxiv_2604_15042.eventually_prod_RParam_sq_le`,
  `Papers.arxiv_2604_15042.eventually_prod_log_RParam_le`,
  `Papers.arxiv_2604_15042.eventually_totient_ratio_pow_KParam_le`.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators

namespace Papers.arxiv_2604_15042

/-! ### 1. Unified Signed Shift -/

section SignedShift

/-- Unified signed shift on `ℕ`: returns `n + k` when `σ = true` and `n - k` when `σ = false`. -/
def signedShift (σ : Bool) (n k : ℕ) : ℕ :=
  if σ then n + k else n - k

/-- Defining equation for `signedShift`. -/
lemma signedShift_def (σ : Bool) (n k : ℕ) :
    signedShift σ n k = if σ then n + k else n - k := rfl

@[simp, grind =]
lemma signedShift_true (n k : ℕ) : signedShift true n k = n + k := rfl

@[simp, grind =]
lemma signedShift_false (n k : ℕ) : signedShift false n k = n - k := rfl

@[simp, grind =]
lemma signedShift_zero (σ : Bool) (n : ℕ) : signedShift σ n 0 = n := by
  cases σ <;> simp

/-- Upper bound `signedShift σ n k ≤ n + k`. -/
lemma signedShift_le_add (σ : Bool) (n k : ℕ) : signedShift σ n k ≤ n + k := by
  cases σ
  · simp only [signedShift_false]; omega
  · simp only [signedShift_true]; omega

/-- Positivity of `signedShift σ n k` when `0 < n` and `k < n` in the minus case. -/
lemma signedShift_pos {σ : Bool} {n k : ℕ} (hn : 0 < n) (hkn : σ = false → k < n) :
    0 < signedShift σ n k := by
  cases σ
  · have := hkn rfl; simp only [signedShift_false]; omega
  · simp only [signedShift_true]; omega

/-- Divisibility invariance for `signedShift`: if `m ∣ n` (and `k ≤ n` when `σ = false`), then
`m ∣ signedShift σ n k ↔ m ∣ k`. -/
theorem dvd_signedShift_iff {σ : Bool} {m n k : ℕ} (hn : m ∣ n) (hkn : σ = false → k ≤ n) :
    m ∣ signedShift σ n k ↔ m ∣ k := by
  cases σ
  · simp only [signedShift_false]
    exact Nat.dvd_sub_iff_right (hkn rfl) hn
  · simp only [signedShift_true]
    exact Nat.dvd_add_right hn

/-- Prime-power divisibility invariance for `signedShift`: if `p ^ 4 ∣ n`, `j ≤ 4`, and
`k < n` when `σ = false`, then `p ^ j ∣ signedShift σ n k ↔ p ^ j ∣ k`. -/
theorem pow_dvd_signedShift_iff {σ : Bool} {p n k j : ℕ} (hn : p ^ 4 ∣ n) (hj : j ≤ 4)
    (hkn : σ = false → k < n) :
    p ^ j ∣ signedShift σ n k ↔ p ^ j ∣ k :=
  dvd_signedShift_iff ((pow_dvd_pow p hj).trans hn) (fun h ↦ (hkn h).le)

/-- Common divisor of two signed shifts divides the absolute difference `|k₁ - k₂|`. -/
theorem dvd_natAbs_sub_of_dvd_signedShift {σ : Bool} {p n k₁ k₂ : ℕ}
    (h₁ : p ∣ signedShift σ n k₁) (h₂ : p ∣ signedShift σ n k₂)
    (hk₁ : σ = false → k₁ < n) (hk₂ : σ = false → k₂ < n) :
    p ∣ Int.natAbs ((k₁ : ℤ) - k₂) := by
  rw [← Int.natCast_dvd]
  have h₁' : (p : ℤ) ∣ (signedShift σ n k₁ : ℤ) := Int.natCast_dvd_natCast.mpr h₁
  have h₂' : (p : ℤ) ∣ (signedShift σ n k₂ : ℤ) := Int.natCast_dvd_natCast.mpr h₂
  cases σ
  · simp only [signedShift_false] at h₁' h₂'
    rw [Nat.cast_sub (hk₁ rfl).le] at h₁'
    rw [Nat.cast_sub (hk₂ rfl).le] at h₂'
    have hsub := dvd_sub h₂' h₁'
    simpa [sub_sub_sub_cancel_left] using hsub
  · simp only [signedShift_true, Nat.cast_add] at h₁' h₂'
    have hsub := dvd_sub h₁' h₂'
    simpa [add_sub_add_left_eq_sub] using hsub

end SignedShift

/-! ### 2. Sieve Parameters, Primorial, and Fourth-Power Modulus -/

section Parameters

/-- Tiny-prime threshold `w(x) = (3 / 20) * log x = 0.15 * log x`. -/
noncomputable def wParam (x : ℝ) : ℝ := (3 / 20 : ℝ) * Real.log x

/-- Defining equation for `wParam`. -/
lemma wParam_def (x : ℝ) : wParam x = (3 / 20 : ℝ) * Real.log x := rfl

/-- Near-shift threshold `K(x) = ⌊(log x)^(1 / 1000)⌋₊`. -/
noncomputable def KParam (x : ℝ) : ℕ := ⌊(Real.log x) ^ (1 / 1000 : ℝ)⌋₊

/-- Defining equation for `KParam`. -/
lemma KParam_def (x : ℝ) : KParam x = ⌊(Real.log x) ^ (1 / 1000 : ℝ)⌋₊ := rfl

/-- Far-shift threshold `K₊(x) = x^(1 / 100)`. -/
noncomputable def KPlusParam (x : ℝ) : ℝ := x ^ (1 / 100 : ℝ)

/-- Defining equation for `KPlusParam`. -/
lemma KPlusParam_def (x : ℝ) : KPlusParam x = x ^ (1 / 100 : ℝ) := rfl

/-- Sieve truncation level `R_k(x, A)`: `x^(1 / (100 * (A + 1) * k^50))` for `k ≤ K(x)`, and
`w(x)` otherwise. -/
noncomputable def RParam (x A : ℝ) (k : ℕ) : ℝ :=
  if k ≤ KParam x then x ^ (1 / (100 * (A + 1) * (k : ℝ) ^ 50)) else wParam x

/-- Defining equation for `RParam`. -/
lemma RParam_def (x A : ℝ) (k : ℕ) :
    RParam x A k =
      if k ≤ KParam x then x ^ (1 / (100 * (A + 1) * (k : ℝ) ^ 50)) else wParam x := rfl

@[simp, grind =]
lemma RParam_of_le {x A : ℝ} {k : ℕ} (hk : k ≤ KParam x) :
    RParam x A k = x ^ (1 / (100 * (A + 1) * (k : ℝ) ^ 50)) :=
  ite_eq_left hk

@[simp, grind =]
lemma RParam_of_gt {x A : ℝ} {k : ℕ} (hk : KParam x < k) :
    RParam x A k = wParam x :=
  ite_eq_right (not_le_of_gt hk)

/-- Large-prime threshold `T(x, A, k) = x^(1 / (10 * A * log k))`. -/
noncomputable def TParam (x A : ℝ) (k : ℕ) : ℝ := x ^ (1 / (10 * A * Real.log k))

/-- Defining equation for `TParam`. -/
lemma TParam_def (x A : ℝ) (k : ℕ) :
    TParam x A k = x ^ (1 / (10 * A * Real.log k)) := rfl

/-- Primorial `P(w) = ∏_{p ≤ w} p` over primes `p ≤ ⌊w(x)⌋₊`. -/
noncomputable def primorialW (x : ℝ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime, p

/-- Defining equation for `primorialW`. -/
lemma primorialW_def (x : ℝ) :
    primorialW x = ∏ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime, p := rfl

/-- Fourth-power modulus `W = P(w)^4 = ∏_{p ≤ w} p^4`. -/
noncomputable def modulusW (x : ℝ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime, p ^ 4

/-- Defining equation for `modulusW`. -/
lemma modulusW_def (x : ℝ) :
    modulusW x = ∏ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime, p ^ 4 := rfl

/-- Nonnegativity of `wParam x` for `1 ≤ x`. -/
lemma wParam_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ wParam x :=
  mul_nonneg (by norm_num) (Real.log_nonneg hx)

/-- Positivity of `wParam x` for `1 < x`. -/
lemma wParam_pos {x : ℝ} (hx : 1 < x) : 0 < wParam x :=
  mul_pos (by norm_num) (Real.log_pos hx)

/-- Positivity of `KPlusParam x` for `0 < x`. -/
lemma KPlusParam_pos {x : ℝ} (hx : 0 < x) : 0 < KPlusParam x :=
  Real.rpow_pos_of_pos hx _

/-- Positivity of `RParam x A k` for `1 < x`. -/
lemma RParam_pos {x A : ℝ} (hx : 1 < x) (k : ℕ) : 0 < RParam x A k := by
  rw [RParam_def]
  split_ifs
  · exact Real.rpow_pos_of_pos (zero_lt_one.trans hx) _
  · exact wParam_pos hx

/-- Positivity of `TParam x A k` for `0 < x`. -/
lemma TParam_pos {x A : ℝ} (hx : 0 < x) (k : ℕ) : 0 < TParam x A k :=
  Real.rpow_pos_of_pos hx _

/-- Cast upper bound `(KParam x : ℝ) ≤ (log x)^(1 / 1000)` for `1 ≤ x`. -/
lemma KParam_cast_le {x : ℝ} (hx : 1 ≤ x) :
    (KParam x : ℝ) ≤ (Real.log x) ^ (1 / 1000 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg (Real.log_nonneg hx) _)

/-- Relation `modulusW x = primorialW x ^ 4`. -/
theorem modulusW_eq_primorialW_pow (x : ℝ) : modulusW x = primorialW x ^ 4 := by
  rw [modulusW_def, primorialW_def, Finset.prod_pow]

/-- Positivity of `primorialW x`. -/
theorem primorialW_pos (x : ℝ) : 0 < primorialW x := by
  rw [primorialW_def]
  exact Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.pos

/-- Positivity of `modulusW x`. -/
theorem modulusW_pos (x : ℝ) : 0 < modulusW x := by
  rw [modulusW_eq_primorialW_pow]
  exact pow_pos (primorialW_pos x) 4

/-- A prime `p` divides `primorialW x` iff `(p : ℝ) ≤ wParam x` (assuming `0 ≤ wParam x`). -/
theorem prime_dvd_primorialW_iff {x : ℝ} {p : ℕ} (hx : 0 ≤ wParam x) (hp : p.Prime) :
    p ∣ primorialW x ↔ (p : ℝ) ≤ wParam x := by
  rw [primorialW_def, Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    rcases Finset.mem_filter.mp hq with ⟨hqI, hqPrime⟩
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqPrime).mp hpq
    subst heq
    exact (Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hqI).2
  · intro hpw
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, (Nat.le_floor_iff hx).mpr hpw⟩,
      hp⟩, dvd_refl p⟩

/-- A prime `p` is coprime to `primorialW x` iff `wParam x < (p : ℝ)` (assuming `0 ≤ wParam x`). -/
theorem prime_coprime_primorialW_iff {x : ℝ} {p : ℕ} (hx : 0 ≤ wParam x) (hp : p.Prime) :
    Nat.Coprime p (primorialW x) ↔ wParam x < (p : ℝ) := by
  rw [hp.coprime_iff_not_dvd, prime_dvd_primorialW_iff hx hp, not_le]

/-- Every prime `p ≤ wParam x` satisfies `p ^ 4 ∣ modulusW x`. -/
theorem prime_pow_four_dvd_modulusW_of_le {x : ℝ} {p : ℕ} (hx : 0 ≤ wParam x) (hp : p.Prime)
    (hpw : (p : ℝ) ≤ wParam x) : p ^ 4 ∣ modulusW x := by
  rw [modulusW_eq_primorialW_pow]
  exact pow_dvd_pow_of_dvd ((prime_dvd_primorialW_iff hx hp).mpr hpw) 4

private lemma totient_prod_prime_pow_four (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Nat.totient (∏ p ∈ s, p ^ 4) = ∏ p ∈ s, p ^ 3 * (p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ 4) (∏ q ∈ s, q ^ 4) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hqPrime : q.Prime := hs' q hq
      have hne : p ≠ q := fun h ↦ hps (h ▸ hq)
      exact ((Nat.coprime_primes hp hqPrime).mpr hne).pow 4 4
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop, ih hs',
      Nat.totient_prime_pow hp (by omega)]

/-- Exact Euler product identity for `W / φ(W)`. -/
theorem nat_totient_modulusW_ratio (x : ℝ) :
    ((modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ)) =
      ∏ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹ := by
  set S := (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  rw [modulusW_def, totient_prod_prime_pow_four S hS]
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpPrime : p.Prime := hS p hp
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.one_lt
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hpPrime.one_le
  have hpm1_ne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
  rw [hpm1]
  field_simp [hp0, hpm1_ne]

end Parameters

/-! ### 3. Asymptotic Parameter Bounds -/

section Asymptotics

private lemma filter_Icc_one_prime_eq_primesLE (n : ℕ) :
    (Finset.Icc 1 n).filter Nat.Prime = Nat.primesLE n := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩, fun ⟨hle, hp⟩ ↦ ⟨⟨hp.one_le, hle⟩, hp⟩⟩

/-- Eventually `modulusW x ≤ x^(61 / 100)` as `x → ∞`, proved via the prime number theorem
`ArithmeticFunction.theta_isEquivalent_id`. -/
theorem eventually_modulusW_le :
    ∀ᶠ x : ℝ in Filter.atTop, (modulusW x : ℝ) ≤ x ^ (61 / 100 : ℝ) := by
  have htw : Tendsto wParam atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 20) Real.tendsto_log_atTop
  have hθ_ev : ∀ᶠ y : ℝ in Filter.atTop, Chebyshev.theta y ≤ (61 / 60 : ℝ) * y := by
    have hbound := ArithmeticFunction.theta_isEquivalent_id.bound (by norm_num : (0 : ℝ) < 1 / 60)
    filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with y hy hy0
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hy0] at hy
    linarith [(abs_le.mp hy).2]
  filter_upwards [htw.eventually hθ_ev, eventually_ge_atTop (1 : ℝ)] with x hθ hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hWpos : (0 : ℝ) < (modulusW x : ℝ) := by exact_mod_cast modulusW_pos x
  have hlogP : Real.log (primorialW x : ℝ) = Chebyshev.theta (wParam x) := by
    rw [primorialW_def, Nat.cast_prod, Real.log_prod (fun p hp ↦ by
      exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero),
      filter_Icc_one_prime_eq_primesLE, Chebyshev.theta_eq_sum_primesLE]
  have hlogW : Real.log (modulusW x : ℝ) ≤ (61 / 100 : ℝ) * Real.log x := by
    rw [modulusW_eq_primorialW_pow, Nat.cast_pow, Real.log_pow, hlogP, wParam_def]
    rw [wParam_def] at hθ
    push_cast
    linarith
  rw [← Real.log_le_log_iff hWpos (Real.rpow_pos_of_pos hx0 _), Real.log_rpow hx0]
  exact hlogW

/-- Eventually `1 ≤ KParam x` as `x → ∞`. -/
theorem eventually_one_le_KParam :
    ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ KParam x := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx
  rw [KParam_def]
  exact Nat.le_floor (by simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 1000))

/-- Eventually `(KParam x : ℝ) < wParam x` as `x → ∞`. -/
theorem eventually_KParam_lt_wParam :
    ∀ᶠ x : ℝ in Filter.atTop, (KParam x : ℝ) < wParam x := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (50 : ℝ))] with x hx hL
  have hL1 : 1 ≤ Real.log x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hK : (KParam x : ℝ) ≤ (Real.log x) ^ (1 / 1000 : ℝ) := KParam_cast_le hx
  have hpow : (Real.log x) ^ (1 / 1000 : ℝ) ≤ (Real.log x) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hsqrt : (Real.log x) ^ (1 / 2 : ℝ) < (3 / 20 : ℝ) * Real.log x := by
    have hsq : ((Real.log x) ^ (1 / 2 : ℝ)) ^ 2 < ((3 / 20 : ℝ) * Real.log x) ^ 2 := by
      have hr : ((Real.log x) ^ (1 / 2 : ℝ)) ^ 2 = Real.log x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
      rw [hr]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  rw [wParam_def]
  linarith

/-- Eventually `2 ≤ wParam x` as `x → ∞`. -/
theorem eventually_two_le_wParam :
    ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ wParam x := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (14 : ℝ))] with x hL
  rw [wParam_def]
  linarith

/-- Lower bound `(1 / (100 * (A + 1))) * (log x)^(95 / 100) ≤ log (RParam x A k)` for
`1 ≤ k ≤ KParam x`, `0 ≤ A`, and `x ≥ exp 1`. -/
theorem eventually_log_RParam_ge {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ k ∈ Finset.Icc 1 (KParam x),
      (1 / (100 * (A + 1)) : ℝ) * (Real.log x) ^ (95 / 100 : ℝ) ≤ Real.log (RParam x A k) := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
  intro k hk
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkK⟩
  rw [RParam_of_le hkK, Real.log_rpow hx0]
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_le : (k : ℝ) ≤ (Real.log x) ^ (1 / 1000 : ℝ) :=
    (Nat.cast_le.mpr hkK).trans (KParam_cast_le hx1.le)
  have hk50 : (k : ℝ) ^ 50 ≤ (Real.log x) ^ (5 / 100 : ℝ) := by
    calc (k : ℝ) ^ 50
        ≤ ((Real.log x) ^ (1 / 1000 : ℝ)) ^ 50 := pow_le_pow_left₀ hk0.le hk_le 50
      _ = (Real.log x) ^ (5 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hdiv : (Real.log x) ^ (95 / 100 : ℝ) ≤ Real.log x / (k : ℝ) ^ 50 := by
    have hpow_pos : (0 : ℝ) < (Real.log x) ^ (5 / 100 : ℝ) := Real.rpow_pos_of_pos hL0 _
    calc (Real.log x) ^ (95 / 100 : ℝ)
        = Real.log x / (Real.log x) ^ (5 / 100 : ℝ) := by
          rw [eq_div_iff hpow_pos.ne', ← Real.rpow_add hL0]; norm_num
      _ ≤ Real.log x / (k : ℝ) ^ 50 :=
          div_le_div_of_nonneg_left hL0.le (pow_pos hk0 50) hk50
  calc (1 / (100 * (A + 1)) : ℝ) * (Real.log x) ^ (95 / 100 : ℝ)
      ≤ (1 / (100 * (A + 1)) : ℝ) * (Real.log x / (k : ℝ) ^ 50) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = 1 / (100 * (A + 1) * (k : ℝ) ^ 50) * Real.log x := by
      simp only [div_eq_mul_inv, mul_inv]; ring

/-- Eventually `wParam x ≤ RParam x A k` for all `k ≥ 1` and `0 ≤ A`. -/
theorem eventually_wParam_le_RParam {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ k : ℕ, 1 ≤ k → wParam x ≤ RParam x A k := by
  have hlittle := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 95 / 100)).bound
    (by positivity : (0 : ℝ) < 1 / (100 * (A + 1)))
  have hlogL : ∀ᶠ x : ℝ in Filter.atTop,
      Real.log (Real.log x) ≤ (1 / (100 * (A + 1)) : ℝ) * (Real.log x) ^ (95 / 100 : ℝ) := by
    filter_upwards [Real.tendsto_log_atTop.eventually hlittle,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x h1 hL1
    have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL1),
      abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at h1
    exact h1
  filter_upwards [eventually_log_RParam_ge hA, hlogL,
    eventually_ge_atTop (Real.exp 1)] with x hRge hlog_le hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx
  have hL0 : 0 < Real.log x := Real.log_pos hx1
  intro k hk1
  by_cases hkK : k ≤ KParam x
  · have hw_pos : 0 < wParam x := wParam_pos hx1
    have hR_pos : 0 < RParam x A k := RParam_pos hx1 k
    rw [← Real.log_le_log_iff hw_pos hR_pos]
    have hlogw : Real.log (wParam x) ≤ Real.log (Real.log x) := by
      refine Real.log_le_log hw_pos ?_
      rw [wParam_def]; linarith
    exact hlogw.trans (hlog_le.trans (hRge k (Finset.mem_Icc.mpr ⟨hk1, hkK⟩)))
  · rw [RParam_of_gt (not_le.mp hkK)]

private lemma sum_inv_pow_fifty_le_three_halves (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 50)⁻¹) ≤ 3 / 2 := by
  match K with
  | 0 => norm_num
  | 1 => norm_num
  | n + 2 =>
    have hterm : ∀ k ∈ Finset.Icc 2 (n + 2),
        ((k : ℝ) ^ 50)⁻¹ ≤ (1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
      have hdiff : ((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹ = (((k : ℝ) - 1) * (k : ℝ))⁻¹ := by
        rw [hkm1]; field_simp [(by linarith : (k : ℝ) - 1 ≠ 0), (by linarith : (k : ℝ) ≠ 0)]; ring
      rw [hdiff]
      have hk2_le : 2 * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
      have hpow50 : 2 * (((k : ℝ) - 1) * (k : ℝ)) ≤ (k : ℝ) ^ 50 :=
        (by nlinarith : 2 * (((k : ℝ) - 1) * (k : ℝ)) ≤ (k : ℝ) ^ 3).trans
          (pow_le_pow_right₀ (by linarith) (by norm_num))
      exact (inv_anti₀ (by nlinarith) hpow50).trans_eq (by rw [mul_inv, one_div])
    have htele : ∀ m : ℕ,
        (∑ k ∈ Finset.Icc 2 (m + 2), (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹)) =
          1 - ((m + 2 : ℕ) : ℝ)⁻¹ := by
      intro m
      induction m with
      | zero => norm_num
      | succ r ihr =>
        have hIcc : Finset.Icc 2 (r + 1 + 2) = insert (r + 3) (Finset.Icc 2 (r + 2)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ihr, show (r + 3 - 1 : ℕ) = r + 2 by omega]; ring
    have hsplit : Finset.Icc 1 (n + 2) = insert 1 (Finset.Icc 2 (n + 2)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hsum2 : (∑ k ∈ Finset.Icc 2 (n + 2), ((k : ℝ) ^ 50)⁻¹) ≤ (1 / 2 : ℝ) := by
      calc (∑ k ∈ Finset.Icc 2 (n + 2), ((k : ℝ) ^ 50)⁻¹)
          ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 (n + 2), (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ = (1 / 2 : ℝ) * (1 - ((n + 2 : ℕ) : ℝ)⁻¹) := by rw [htele n]
        _ ≤ (1 / 2 : ℝ) := by linarith [show (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ)⁻¹ by positivity]
    norm_num; linarith

/-- Eventually `∏_{k=1}^{K(x)} R_k(x, A)^2 ≤ x^(3 / 100)` for `0 ≤ A`. -/
theorem eventually_prod_RParam_sq_le {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (∏ k ∈ Finset.Icc 1 (KParam x), RParam x A k ^ 2) ≤ x ^ (3 / 100 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hprod : (∏ k ∈ Finset.Icc 1 (KParam x), RParam x A k ^ 2) =
      x ^ (∑ k ∈ Finset.Icc 1 (KParam x), (2 / (100 * (A + 1)) : ℝ) * ((k : ℝ) ^ 50)⁻¹) := by
    rw [Real.rpow_sum_of_pos hx0]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [RParam_of_le (Finset.mem_Icc.mp hk).2, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    rw [one_div, div_eq_mul_inv, mul_inv]
    ring
  rw [hprod]
  refine Real.rpow_le_rpow_of_exponent_le hx ?_
  rw [← Finset.mul_sum]
  have hsum := sum_inv_pow_fifty_le_three_halves (KParam x)
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 (KParam x), ((k : ℝ) ^ 50)⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hcoeff : (2 / (100 * (A + 1)) : ℝ) ≤ 2 / 100 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  calc (2 / (100 * (A + 1)) : ℝ) * ∑ k ∈ Finset.Icc 1 (KParam x), ((k : ℝ) ^ 50)⁻¹
      ≤ (2 / 100 : ℝ) * (3 / 2) := mul_le_mul hcoeff hsum hsum_nonneg (by norm_num)
    _ = 3 / 100 := by norm_num

/-- Eventually `∏_{k=1}^{K(x)} log (R_k(x, A)) ≤ exp (K(x) * log (log x))` for `0 ≤ A`. -/
theorem eventually_prod_log_RParam_le {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (∏ k ∈ Finset.Icc 1 (KParam x), Real.log (RParam x A k)) ≤
        Real.exp ((KParam x : ℝ) * Real.log (Real.log x)) := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL0 : 0 < Real.log x := Real.log_pos hx1
  have hprod_le : (∏ k ∈ Finset.Icc 1 (KParam x), Real.log (RParam x A k)) ≤
      ∏ _k ∈ Finset.Icc 1 (KParam x), Real.log x := by
    refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [RParam_of_le (Finset.mem_Icc.mp hk).2, Real.log_rpow hx0]
      positivity
    · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkK⟩
      rw [RParam_of_le hkK, Real.log_rpow hx0]
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hden : (1 : ℝ) ≤ 100 * (A + 1) * (k : ℝ) ^ 50 := by
        have hp : (1 : ℝ) ≤ (k : ℝ) ^ 50 := one_le_pow₀ hk1R
        nlinarith
      have hfrac : 1 / (100 * (A + 1) * (k : ℝ) ^ 50) ≤ 1 := div_le_one_of_le₀ hden (by linarith)
      nlinarith
  have hcard : (Finset.Icc 1 (KParam x)).card = KParam x := by simp
  rw [Finset.prod_const, hcard] at hprod_le
  have hexp : (Real.log x) ^ (KParam x) = Real.exp ((KParam x : ℝ) * Real.log (Real.log x)) := by
    rw [Real.exp_nat_mul, Real.exp_log hL0]
  rwa [hexp] at hprod_le

private lemma inv_one_sub_le_exp_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
  have h1t : 0 < 1 - t := by linarith
  rw [inv_le_iff_one_le_mul₀ h1t]
  have hprod : 1 ≤ (1 + 2 * t) * (1 - t) := by nlinarith
  have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  exact hprod.trans (mul_le_mul_of_nonneg_right hexp h1t.le)

/-- Eventually `(W / φ(W))^K ≤ exp (K * log (log x))`. -/
theorem eventually_totient_ratio_pow_KParam_le :
    ∀ᶠ x : ℝ in Filter.atTop,
      ((modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ)) ^ KParam x ≤
        Real.exp ((KParam x : ℝ) * Real.log (Real.log x)) := by
  let C : ℝ := EulerProduct.meisselMertensConstant + 15 / Real.log 2
  have hCpos : 0 < Real.exp (-C) := Real.exp_pos (-C)
  have hlittle := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound hCpos
  have hlog_bound : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp (2 * C) * (Real.log (Real.log x)) ^ 2 ≤ Real.log x := by
    filter_upwards [Real.tendsto_log_atTop.eventually hlittle,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x h1 hL1
    have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL1),
      abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at h1
    have hmul : Real.exp C * Real.log (Real.log x) ≤ (Real.log x) ^ (1 / 2 : ℝ) := by
      have hmul' := mul_le_mul_of_nonneg_left h1 (Real.exp_pos C).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul'
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos C).le (Real.log_nonneg hL1)) hmul 2
    have hrhs : ((Real.log x) ^ (1 / 2 : ℝ)) ^ 2 = Real.log x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    have hlhs : (Real.exp C * Real.log (Real.log x)) ^ 2 =
        Real.exp (2 * C) * (Real.log (Real.log x)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
    linarith
  filter_upwards [eventually_two_le_wParam, hlog_bound,
    eventually_ge_atTop (Real.exp 1)] with x hw2 hlb hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx
  have hL0 : 0 < Real.log x := Real.log_pos hx1
  have hratio_nonneg : 0 ≤ (modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ) := by positivity
  have hratio_le : (modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ) ≤ Real.log x := by
    rw [nat_totient_modulusW_ratio]
    have hprod_le : (∏ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹) ≤
        Real.exp (2 * EulerProduct.mertensSecondSum (wParam x)) := by
      calc (∏ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹)
          ≤ ∏ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime, Real.exp (2 * (p : ℝ)⁻¹) := by
            refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
            · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
              have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
                rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
              exact inv_nonneg.mpr (by linarith)
            · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
              have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
                rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
              exact inv_one_sub_le_exp_two_mul (by positivity) hinv
        _ = Real.exp (∑ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime, 2 * (p : ℝ)⁻¹) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp (2 * EulerProduct.mertensSecondSum (wParam x)) := by
            rw [← Finset.mul_sum, filter_Icc_one_prime_eq_primesLE,
              EulerProduct.mertensSecondSum_eq]
            congr 2
            exact Finset.sum_congr rfl fun p _ ↦ by rw [one_div]
    have hmert := (abs_le.mp
      (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hw2)).2
    have hlogw_ge : Real.log 2 ≤ Real.log (wParam x) := Real.log_le_log (by norm_num) hw2
    have hdiv_le : 15 / Real.log (wParam x) ≤ 15 / Real.log 2 :=
      div_le_div_of_nonneg_left (by norm_num) (Real.log_pos (by norm_num)) hlogw_ge
    have hM2_le : EulerProduct.mertensSecondSum (wParam x) ≤
        Real.log (Real.log (wParam x)) + C := by
      dsimp only [C]; linarith
    have hlogw_pos : 0 < Real.log (wParam x) :=
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hlogw_ge
    have hlogw_le : Real.log (wParam x) ≤ Real.log (Real.log x) := by
      refine Real.log_le_log (by linarith) ?_
      rw [wParam_def]; linarith
    calc (∏ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹)
        ≤ Real.exp (2 * EulerProduct.mertensSecondSum (wParam x)) := hprod_le
      _ ≤ Real.exp (2 * (Real.log (Real.log (wParam x)) + C)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (2 * C) * (Real.log (wParam x)) ^ 2 := by
          rw [show 2 * (Real.log (Real.log (wParam x)) + C) =
              2 * C + (2 : ℕ) * Real.log (Real.log (wParam x)) by push_cast; ring,
            Real.exp_add, Real.exp_nat_mul, Real.exp_log hlogw_pos]
      _ ≤ Real.exp (2 * C) * (Real.log (Real.log x)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogw_pos.le hlogw_le 2) (Real.exp_pos _).le
      _ ≤ Real.log x := hlb
  have hpow := pow_le_pow_left₀ hratio_nonneg hratio_le (KParam x)
  rwa [show (Real.log x) ^ KParam x = Real.exp ((KParam x : ℝ) * Real.log (Real.log x)) by
    rw [Real.exp_nat_mul, Real.exp_log hL0]] at hpow

private lemma sum_inv_primes_Ioc_eq_mertensSecondSum_sub {R T : ℝ} (hR0 : 0 ≤ R) (hRT : R ≤ T) :
    (∑ p ∈ (Finset.Icc 1 ⌊T⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ R < (p : ℝ)), (p : ℝ)⁻¹) =
      EulerProduct.mertensSecondSum T - EulerProduct.mertensSecondSum R := by
  have hset : (Finset.Icc 1 ⌊T⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ R < (p : ℝ)) =
      Nat.primesLE ⌊T⌋₊ \ Nat.primesLE ⌊R⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hpT⟩, hp, hRp⟩
      refine ⟨⟨hpT, hp⟩, ?_⟩
      rintro ⟨hpR, _⟩
      exact (not_le_of_gt hRp) ((Nat.le_floor_iff hR0).mp hpR)
    · rintro ⟨⟨hpT, hp⟩, hnot⟩
      refine ⟨⟨hp.one_le, hpT⟩, hp, ?_⟩
      by_contra! hle
      exact hnot ⟨(Nat.le_floor_iff hR0).mpr hle, hp⟩
  have hsub : Nat.primesLE ⌊R⌋₊ ⊆ Nat.primesLE ⌊T⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hRT), hp.2⟩
  rw [hset, EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq,
    eq_sub_iff_add_eq]
  have hsdiff := Finset.sum_sdiff (f := fun p : ℕ ↦ (p : ℝ)⁻¹) hsub
  simpa only [one_div] using hsdiff

/-- Eventually, for every `2 ≤ k ≤ KPlusParam x` and `1 ≤ A`, the reciprocal prime sum over
`R_k(x, A) < p ≤ T(x, A, k)` is at most `1001 * log k`. -/
theorem eventually_sum_inv_primes_RParam_TParam_le {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ KPlusParam x →
      ∑ p ∈ (Finset.Icc 1 ⌊TParam x A k⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ RParam x A k < (p : ℝ)),
        (p : ℝ)⁻¹ ≤ 1001 * Real.log k := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htwo_log2 : (1 : ℝ) < 2 * Real.log 2 := by
    have hlog := Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < (2 : ℝ) ^ 2)
    rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; exact hlog
  have h10log2 : (1 : ℝ) < 10 * Real.log 2 := by linarith
  have hlogw_large : ∀ᶠ x : ℝ in Filter.atTop,
      30 / Real.log 2 ≤ Real.log (wParam x) := by
    have htw : Tendsto wParam atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 20) Real.tendsto_log_atTop
    exact (Real.tendsto_log_atTop.comp htw).eventually (eventually_ge_atTop (30 / Real.log 2))
  filter_upwards [eventually_two_le_wParam, eventually_wParam_le_RParam (by linarith : (0 : ℝ) ≤ A),
    hlogw_large, eventually_ge_atTop (Real.exp 1)] with x hw2 hwR hlogw hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
  intro k hk2 _
  have hk1 : 1 ≤ k := by omega
  have hkR2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hkR2
  have hlogk_pos : 0 < Real.log (k : ℝ) := hlog2_pos.trans_le hlogk_ge
  by_cases hRT : RParam x A k ≤ TParam x A k
  · have hR2 : 2 ≤ RParam x A k := hw2.trans (hwR k hk1)
    have hT2 : 2 ≤ TParam x A k := hR2.trans hRT
    have hR0 : 0 ≤ RParam x A k := by linarith
    have hlogR_pos : 0 < Real.log (RParam x A k) := Real.log_pos (by linarith)
    have hlogT_pos : 0 < Real.log (TParam x A k) := Real.log_pos (by linarith)
    have hlogR_ge : Real.log (wParam x) ≤ Real.log (RParam x A k) :=
      Real.log_le_log (by linarith) (hwR k hk1)
    have h30 : 30 / Real.log (RParam x A k) ≤ Real.log (k : ℝ) := by
      have h1 : 30 / Real.log 2 ≤ Real.log (RParam x A k) := hlogw.trans hlogR_ge
      have h2 : 30 / Real.log (RParam x A k) ≤ Real.log 2 := by
        rw [div_le_iff₀ hlogR_pos]
        rw [div_le_iff₀ hlog2_pos] at h1
        linarith
      exact h2.trans hlogk_ge
    rw [sum_inv_primes_Ioc_eq_mertensSecondSum_sub hR0 hRT]
    have hmT := (abs_le.mp
      (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hT2)).2
    have hmR := (abs_le.mp
      (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hR2)).1
    have h15_le : 15 / Real.log (TParam x A k) ≤ 15 / Real.log (RParam x A k) :=
      div_le_div_of_nonneg_left (by norm_num) hlogR_pos (Real.log_le_log (by linarith) hRT)
    have hdiff_le : EulerProduct.mertensSecondSum (TParam x A k) -
        EulerProduct.mertensSecondSum (RParam x A k) ≤
        Real.log (Real.log (TParam x A k) / Real.log (RParam x A k)) +
          30 / Real.log (RParam x A k) := by
      have h30_eq :
          15 / Real.log (RParam x A k) + 15 / Real.log (RParam x A k) =
            30 / Real.log (RParam x A k) := by ring
      rw [Real.log_div hlogT_pos.ne' hlogR_pos.ne']
      linarith
    have hlogT_eq : Real.log (TParam x A k) = Real.log x / (10 * A * Real.log (k : ℝ)) := by
      rw [TParam_def, Real.log_rpow hx0]; ring
    have hlog_ratio : Real.log (Real.log (TParam x A k) / Real.log (RParam x A k)) ≤
        1000 * Real.log (k : ℝ) := by
      by_cases hkK : k ≤ KParam x
      · have hlogR_eq :
            Real.log (RParam x A k) = Real.log x / (100 * (A + 1) * (k : ℝ) ^ 50) := by
          rw [RParam_of_le hkK, Real.log_rpow hx0]; ring
        have hratio_eq : Real.log (TParam x A k) / Real.log (RParam x A k) =
            10 * (A + 1) * (k : ℝ) ^ 50 / (A * Real.log (k : ℝ)) := by
          rw [hlogT_eq, hlogR_eq]
          have hk50 : (k : ℝ) ^ 50 ≠ 0 := by positivity
          field_simp [hL0.ne', hlogk_pos.ne', (by linarith : A ≠ 0),
            (by linarith : A + 1 ≠ 0), hk50]
          ring
        have hAlogk : (1 / 2 : ℝ) * A ≤ A * Real.log (k : ℝ) := by nlinarith
        have hratio_le : Real.log (TParam x A k) / Real.log (RParam x A k) ≤
            (k : ℝ) ^ 56 := by
          rw [hratio_eq]
          have h40 : (40 : ℝ) ≤ (k : ℝ) ^ 6 := by
            have : (2 : ℝ) ^ 6 ≤ (k : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hkR2 6
            linarith
          have hdiv :
              10 * (A + 1) * (k : ℝ) ^ 50 / (A * Real.log (k : ℝ)) ≤ 40 * (k : ℝ) ^ 50 := by
            rw [div_le_iff₀ (by positivity)]
            have hcoef : 10 * (A + 1) ≤ 40 * (A * Real.log (k : ℝ)) := by linarith
            nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ k) 50]
          calc 10 * (A + 1) * (k : ℝ) ^ 50 / (A * Real.log (k : ℝ))
              ≤ 40 * (k : ℝ) ^ 50 := hdiv
            _ ≤ (k : ℝ) ^ 6 * (k : ℝ) ^ 50 :=
                mul_le_mul_of_nonneg_right h40 (by positivity)
            _ = (k : ℝ) ^ 56 := by ring
        calc Real.log (Real.log (TParam x A k) / Real.log (RParam x A k))
            ≤ Real.log ((k : ℝ) ^ 56) :=
              Real.log_le_log (div_pos hlogT_pos hlogR_pos) hratio_le
          _ = 56 * Real.log (k : ℝ) := by rw [Real.log_pow]; push_cast; ring
          _ ≤ 1000 * Real.log (k : ℝ) := by linarith
      · have hKlt : KParam x < k := not_le.mp hkK
        have hpow_lt : (Real.log x) ^ (1 / 1000 : ℝ) < (k : ℝ) := by
          rw [KParam_def] at hKlt
          exact (Nat.floor_lt (Real.rpow_nonneg hL0.le _)).mp hKlt
        have hlogL_lt : Real.log (Real.log x) ≤ 1000 * Real.log (k : ℝ) := by
          have h := Real.log_lt_log (Real.rpow_pos_of_pos hL0 _) hpow_lt
          rw [Real.log_rpow hL0] at h
          linarith
        have hlogR_ge1 : (1 : ℝ) ≤ Real.log (RParam x A k) := by
          have h30_ge1 : (1 : ℝ) ≤ 30 / Real.log 2 := by
            rw [one_le_div hlog2_pos]
            linarith [Real.log_two_lt_d9]
          exact h30_ge1.trans (hlogw.trans hlogR_ge)
        have hlogT_leL : Real.log (TParam x A k) ≤ Real.log x := by
          rw [hlogT_eq]
          have hden : (1 : ℝ) ≤ 10 * A * Real.log (k : ℝ) := by nlinarith
          exact div_le_self hL0.le hden
        have hratio_le : Real.log (TParam x A k) / Real.log (RParam x A k) ≤ Real.log x :=
          (div_le_self hlogT_pos.le hlogR_ge1).trans hlogT_leL
        exact (Real.log_le_log (div_pos hlogT_pos hlogR_pos) hratio_le).trans hlogL_lt
    linarith
  · have hempty :
        (Finset.Icc 1 ⌊TParam x A k⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ RParam x A k < (p : ℝ)) =
          ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp ⟨_, hRp⟩
      have hTle : (p : ℝ) ≤ TParam x A k :=
        (Nat.le_floor_iff (TParam_pos hx0 k).le).mp (Finset.mem_Icc.mp hp).2
      linarith
    rw [hempty, Finset.sum_empty]
    positivity

end Asymptotics

/-! ### 4. Unique Shift Match Index -/

section MatchIndex

/-- Uniqueness of a shift `k ∈ [1, K]` with `p ∣ |kStar - k|` when `K < p`. -/
theorem eq_of_dvd_natAbs_sub_of_lt {K kStar p k₁ k₂ : ℕ} (hKp : K < p)
    (hk₁ : k₁ ∈ Finset.Icc 1 K) (hk₂ : k₂ ∈ Finset.Icc 1 K)
    (hd₁ : p ∣ Int.natAbs ((kStar : ℤ) - k₁)) (hd₂ : p ∣ Int.natAbs ((kStar : ℤ) - k₂)) :
    k₁ = k₂ := by
  have hd₁' : (p : ℤ) ∣ (kStar : ℤ) - k₁ := Int.natCast_dvd.mpr hd₁
  have hd₂' : (p : ℤ) ∣ (kStar : ℤ) - k₂ := Int.natCast_dvd.mpr hd₂
  have hsub : (p : ℤ) ∣ (k₂ : ℤ) - k₁ := by
    have := dvd_sub hd₁' hd₂'
    simpa [sub_sub_sub_cancel_left] using this
  have hdvd : p ∣ Int.natAbs ((k₂ : ℤ) - k₁) := Int.natCast_dvd.mp hsub
  rcases Finset.mem_Icc.mp hk₁ with ⟨h1lo, h1hi⟩
  rcases Finset.mem_Icc.mp hk₂ with ⟨h2lo, h2hi⟩
  have hlt : Int.natAbs ((k₂ : ℤ) - k₁) < p := by omega
  have hzero : Int.natAbs ((k₂ : ℤ) - k₁) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  omega

/-- Uniqueness of the shift index `k ∈ [1, K(x)]` satisfying `p ∣ |kStar - k|` whenever
`K(x) < w(x) < p`. -/
theorem existsUnique_shift_match {x : ℝ} {kStar p k₁ k₂ : ℕ}
    (hKw : (KParam x : ℝ) < wParam x) (hpw : wParam x < (p : ℝ))
    (hk₁ : k₁ ∈ Finset.Icc 1 (KParam x)) (hk₂ : k₂ ∈ Finset.Icc 1 (KParam x))
    (hd₁ : p ∣ Int.natAbs ((kStar : ℤ) - k₁)) (hd₂ : p ∣ Int.natAbs ((kStar : ℤ) - k₂)) :
    k₁ = k₂ := by
  have hKp : KParam x < p := by
    have : (KParam x : ℝ) < (p : ℝ) := hKw.trans hpw
    exact_mod_cast this
  exact eq_of_dvd_natAbs_sub_of_lt hKp hk₁ hk₂ hd₁ hd₂

/-- Extracts the smallest shift index `k ∈ [1, K]` satisfying `p ∣ |kStar - k|`, or `none` if no
such index exists. When `K < p`, any matching index is unique and equals this value. -/
def matchIndex (K kStar p : ℕ) : Option ℕ :=
  let s := (Finset.Icc 1 K).filter (fun k : ℕ ↦ p ∣ Int.natAbs ((kStar : ℤ) - k))
  if h : s.Nonempty then some (s.min' h) else none

/-- Defining equation for `matchIndex`. -/
lemma matchIndex_def (K kStar p : ℕ) :
    matchIndex K kStar p =
      let s := (Finset.Icc 1 K).filter (fun k : ℕ ↦ p ∣ Int.natAbs ((kStar : ℤ) - k))
      if h : s.Nonempty then some (s.min' h) else none := rfl

@[simp, grind =]
theorem matchIndex_eq_none_iff (K kStar p : ℕ) :
    matchIndex K kStar p = none ↔
      ∀ k ∈ Finset.Icc 1 K, ¬ p ∣ Int.natAbs ((kStar : ℤ) - k) := by
  rw [matchIndex_def]
  dsimp only
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    rcases h with ⟨k, hk⟩
    rcases Finset.mem_filter.mp hk with ⟨hkI, hkd⟩
    exact ⟨k, hkI, hkd⟩
  · simp only [true_iff]
    intro k hkI hkd
    exact h ⟨k, Finset.mem_filter.mpr ⟨hkI, hkd⟩⟩

@[simp, grind =]
theorem matchIndex_isSome_iff (K kStar p : ℕ) :
    (matchIndex K kStar p).isSome ↔
      ∃ k ∈ Finset.Icc 1 K, p ∣ Int.natAbs ((kStar : ℤ) - k) := by
  rw [Option.isSome_iff_ne_none, ne_eq, matchIndex_eq_none_iff]
  push Not
  rfl

@[simp, grind =]
theorem matchIndex_eq_some_iff {K kStar p k : ℕ} (hKp : K < p) :
    matchIndex K kStar p = some k ↔
      k ∈ Finset.Icc 1 K ∧ p ∣ Int.natAbs ((kStar : ℤ) - k) := by
  rw [matchIndex_def]
  dsimp only
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact Finset.mem_filter.mp (Finset.min'_mem _ h)
    · rintro ⟨hkI, hkd⟩
      rcases Finset.mem_filter.mp (Finset.min'_mem _ h) with ⟨hmI, hmd⟩
      exact eq_of_dvd_natAbs_sub_of_lt hKp hmI hkI hmd hkd
  · simp only [false_iff, not_and]
    intro hkI hkd
    exact h ⟨k, Finset.mem_filter.mpr ⟨hkI, hkd⟩⟩

/-- Concrete non-vacuity witnesses for `matchIndex`: both `some` and `none` branches occur on
nontrivial parameters with `K < p`. -/
theorem matchIndex_witnesses :
    matchIndex 5 10 7 = some 3 ∧ matchIndex 5 10 11 = none := by
  constructor
  · rw [matchIndex_eq_some_iff (by omega)]
    exact ⟨by decide, by decide⟩
  · rw [matchIndex_eq_none_iff]
    decide

end MatchIndex

/-! ### 5. Sieve Factors, Weights, and Weighted Sums -/

section SieveWeights

/-- Local sieve factor for shift `k` at integer `n`:
`∑_{d ≤ R_k, (d, P(w)) = 1, d ∣ n} μ(d) * η(log d / log R_k)`. -/
noncomputable def sieveFactor (η : ℝ → ℝ) (x A : ℝ) (k n : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 ⌊RParam x A k⌋₊).filter (fun d ↦ Nat.Coprime d (primorialW x) ∧ d ∣ n),
    (ArithmeticFunction.moebius d : ℝ) * η (Real.log d / Real.log (RParam x A k))

/-- Defining equation for `sieveFactor`. -/
lemma sieveFactor_def (η : ℝ → ℝ) (x A : ℝ) (k n : ℕ) :
    sieveFactor η x A k n =
      ∑ d ∈ (Finset.Icc 1 ⌊RParam x A k⌋₊).filter
          (fun d ↦ Nat.Coprime d (primorialW x) ∧ d ∣ n),
        (ArithmeticFunction.moebius d : ℝ) * η (Real.log d / Real.log (RParam x A k)) := rfl

/-- Maynard-type sieve weight `ν(n)` supported on `n ∈ [x, 2x]` with `W ∣ n`. -/
noncomputable def sieveWeight (η : ℝ → ℝ) (σ : Bool) (x A : ℝ) (n : ℕ) : ℝ :=
  if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧ modulusW x ∣ n then
    ∏ k ∈ Finset.Icc 1 (KParam x), (sieveFactor η x A k (signedShift σ n k)) ^ 2
  else 0

/-- Defining equation for `sieveWeight`. -/
lemma sieveWeight_def (η : ℝ → ℝ) (σ : Bool) (x A : ℝ) (n : ℕ) :
    sieveWeight η σ x A n =
      if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧ modulusW x ∣ n then
        ∏ k ∈ Finset.Icc 1 (KParam x), (sieveFactor η x A k (signedShift σ n k)) ^ 2
      else 0 := rfl

/-- Evaluation of `sieveWeight` on an admissible `n ∈ [x, 2x]` with `W ∣ n`. -/
lemma sieveWeight_of_mem {η : ℝ → ℝ} {σ : Bool} {x A : ℝ} {n : ℕ}
    (hx : x ≤ (n : ℝ)) (h2x : (n : ℝ) ≤ 2 * x) (hW : modulusW x ∣ n) :
    sieveWeight η σ x A n =
      ∏ k ∈ Finset.Icc 1 (KParam x), (sieveFactor η x A k (signedShift σ n k)) ^ 2 :=
  ite_eq_left ⟨hx, h2x, hW⟩

/-- `sieveWeight` is everywhere nonnegative. -/
theorem sieveWeight_nonneg (η : ℝ → ℝ) (σ : Bool) (x A : ℝ) (n : ℕ) :
    0 ≤ sieveWeight η σ x A n := by
  rw [sieveWeight_def]
  split_ifs
  · exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  · exact le_rfl

/-- `sieveWeight` vanishes whenever `modulusW x` does not divide `n`. -/
@[simp, grind =]
theorem sieveWeight_eq_zero_of_not_dvd_modulusW {η : ℝ → ℝ} {σ : Bool} {x A : ℝ} {n : ℕ}
    (h : ¬ modulusW x ∣ n) :
    sieveWeight η σ x A n = 0 := by
  rw [sieveWeight_def]
  exact ite_eq_right (fun h' ↦ h h'.2.2)

/-- `sieveWeight` vanishes when `(n : ℝ) < x`. -/
theorem sieveWeight_eq_zero_of_lt {η : ℝ → ℝ} {σ : Bool} {x A : ℝ} {n : ℕ}
    (h : (n : ℝ) < x) :
    sieveWeight η σ x A n = 0 := by
  rw [sieveWeight_def]
  exact ite_eq_right (fun h' ↦ not_le_of_gt h h'.1)

/-- `sieveWeight` vanishes when `2 * x < (n : ℝ)`. -/
theorem sieveWeight_eq_zero_of_gt {η : ℝ → ℝ} {σ : Bool} {x A : ℝ} {n : ℕ}
    (h : 2 * x < (n : ℝ)) :
    sieveWeight η σ x A n = 0 := by
  rw [sieveWeight_def]
  exact ite_eq_right (fun h' ↦ not_le_of_gt h h'.2.1)

/-- `sieveWeight` vanishes outside `Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊` for `0 ≤ x`. -/
theorem sieveWeight_eq_zero_of_not_mem_Icc {η : ℝ → ℝ} {σ : Bool} {x A : ℝ} {n : ℕ}
    (hx : 0 ≤ x) (hn : n ∉ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊) :
    sieveWeight η σ x A n = 0 := by
  rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by linarith)] at hn
  rw [sieveWeight_def]
  exact ite_eq_right (fun h ↦ hn ⟨h.1, h.2.1⟩)

/-- Weighted sieve sum `P_{kStar}(dStar) = ∑_{n ∈ [x, 2x], dStar ∣ signedShift σ n kStar} ν(n)`. -/
noncomputable def sieveSum (η : ℝ → ℝ) (σ : Bool) (x A : ℝ) (kStar dStar : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
    if dStar ∣ signedShift σ n kStar then sieveWeight η σ x A n else 0

/-- Defining equation for `sieveSum`. -/
lemma sieveSum_def (η : ℝ → ℝ) (σ : Bool) (x A : ℝ) (kStar dStar : ℕ) :
    sieveSum η σ x A kStar dStar =
      ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        if dStar ∣ signedShift σ n kStar then sieveWeight η σ x A n else 0 := rfl

/-- `sieveSum` is everywhere nonnegative. -/
theorem sieveSum_nonneg (η : ℝ → ℝ) (σ : Bool) (x A : ℝ) (kStar dStar : ℕ) :
    0 ≤ sieveSum η σ x A kStar dStar := by
  rw [sieveSum_def]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  split_ifs
  · exact sieveWeight_nonneg η σ x A n
  · exact le_rfl

/-- At `dStar = 1`, `sieveSum` equals the full sum of `sieveWeight` over `[x, 2x]`. -/
@[simp, grind =]
theorem sieveSum_one_eq_sum_sieveWeight (η : ℝ → ℝ) (σ : Bool) (x A : ℝ) (kStar : ℕ) :
    sieveSum η σ x A kStar 1 = ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, sieveWeight η σ x A n := by
  rw [sieveSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact ite_eq_left (one_dvd _)

/-- Monotonicity bound `sieveSum η σ x A kStar dStar ≤ sieveSum η σ x A kStar 1`. -/
theorem sieveSum_le_sieveSum_one (η : ℝ → ℝ) (σ : Bool) (x A : ℝ) (kStar dStar : ℕ) :
    sieveSum η σ x A kStar dStar ≤ sieveSum η σ x A kStar 1 := by
  rw [sieveSum_def, sieveSum_one_eq_sum_sieveWeight]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact sieveWeight_nonneg η σ x A n

end SieveWeights

end Papers.arxiv_2604_15042
