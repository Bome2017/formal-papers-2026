module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven G. Johnson and Matteo Frigo, "Implementing FFTs in Practice", arXiv:2602.23525 (2026-02-26;
originally Ch. 11 in Fast Fourier Transforms, ed. C. S. Burrus, Rice Univ.: Connexions, 2008),
https://arxiv.org/abs/2602.23525. Original paper copyright (c) 2008 Steven G. Johnson and Matteo
Frigo, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ideal-Cache Complexity of FFT Algorithms

This module formalizes the ideal-cache complexity analysis of Cooley--Tukey FFT algorithms
(blocked radix-$Z$, breadth-first radix-$2$, depth-first recursive radix-$2$, and depth-first
recursive radix-$\sqrt{n}$ four-step), together with the uniform asymptotic comparison between
the optimal cache-oblivious four-step recursion and depth-first radix-$2$, and the coarsened
recursion call-count formula.

## Main declarations

* **Blocked & breadth-first cache complexity**: `Papers.arxiv_2602_23525.Cache.cacheBlocked`,
  `Papers.arxiv_2602_23525.Cache.cacheBlocked_eq_blocks_mul_cache`,
  `Papers.arxiv_2602_23525.Cache.cacheBlocked_isTheta`,
  `Papers.arxiv_2602_23525.Cache.cacheBlocked_isTheta_mul_log`,
  `Papers.arxiv_2602_23525.Cache.cacheBreadthFirst`,
  `Papers.arxiv_2602_23525.Cache.cacheBlocked_div_cacheBreadthFirst`.
* **Depth-first recursive radix-$2$ recurrence**:
  `Papers.arxiv_2602_23525.Cache.IsRadix2CacheRec`,
  `Papers.arxiv_2602_23525.Cache.cacheRadix2`,
  `Papers.arxiv_2602_23525.Cache.isRadix2CacheRec_cacheRadix2`,
  `Papers.arxiv_2602_23525.Cache.eq_cacheRadix2_of_isRadix2CacheRec`,
  `Papers.arxiv_2602_23525.Cache.isRadix2CacheRec_bounds`,
  `Papers.arxiv_2602_23525.Cache.isTheta_of_isRadix2CacheRec`.
* **Depth-first recursive radix-$\sqrt{n}$ four-step recurrence**:
  `Papers.arxiv_2602_23525.Cache.IsFourStepCacheRec`,
  `Papers.arxiv_2602_23525.Cache.cacheFourStepCont`,
  `Papers.arxiv_2602_23525.Cache.isFourStepCacheRec_cacheFourStepCont`,
  `Papers.arxiv_2602_23525.Cache.exists_isFourStepCacheRec`,
  `Papers.arxiv_2602_23525.Cache.isFourStepCacheRec_bounds`,
  `Papers.arxiv_2602_23525.Cache.isTheta_of_isFourStepCacheRec`,
  `Papers.arxiv_2602_23525.Cache.cacheFourStepPow2`,
  `Papers.arxiv_2602_23525.Cache.cacheFourStepPow2_bounds`,
  `Papers.arxiv_2602_23525.Cache.cacheFourStepPow2_isTheta`.
* **Uniform comparison, coarsened recursion & concrete witnesses**:
  `Papers.arxiv_2602_23525.Cache.cacheFourStepPow2_div_cacheRadix2_le`,
  `Papers.arxiv_2602_23525.Cache.recCallCount`,
  `Papers.arxiv_2602_23525.Cache.recCallCount_of_le`,
  `Papers.arxiv_2602_23525.Cache.recCallCount_zero`,
  `Papers.arxiv_2602_23525.Cache.recCallCount_coarsening_ratio`,
  `Papers.arxiv_2602_23525.Cache.witness_cache_bounds_Z16_m20`,
  `Papers.arxiv_2602_23525.Cache.witness_recCallCount_m20`.

## Source correspondence

Formalizes Section 3 of `ffts-in-practice.tex` (`arXiv:2602.23525`):
* `\label{sec:cache}` and `\label{sec:cache:ideal}`: ideal-cache model and breadth-first vs.
  blocked vs. cache-oblivious FFT recurrences.
* `\label{eq:cache-opt}`: blocked radix-$Z$ cache complexity `cacheBlocked`,
  `cacheBlocked_eq_blocks_mul_cache`, `cacheBlocked_isTheta`, `cacheBlocked_div_cacheBreadthFirst`.
* `\label{eq:cache-radix2-rec}` and `\label{eq:cache-subopt}`: depth-first recursive radix-$2$
  recurrence `IsRadix2CacheRec`, `cacheRadix2`, `isRadix2CacheRec_bounds`,
  `isTheta_of_isRadix2CacheRec`.
* `\label{eq:cache-4step}`: depth-first recursive four-step recurrence `IsFourStepCacheRec`,
  `cacheFourStepCont`, `isFourStepCacheRec_bounds`, `isTheta_of_isFourStepCacheRec`,
  `cacheFourStepPow2`, `cacheFourStepPow2_bounds`, `cacheFourStepPow2_isTheta`.
* `\label{sec:cache:practice}`: uniform four-step vs. radix-$2$ ratio
  `cacheFourStepPow2_div_cacheRadix2_le` and coarsened recursion call counts `recCallCount`,
  `recCallCount_zero`, `recCallCount_of_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_23525.Cache

/-! ### Private auxiliary lemmas -/

private lemma eventually_le_two_pow (C : ℝ) :
    ∀ᶠ m : ℕ in Filter.atTop, C ≤ (2 ^ m : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil C)] with m hm
  have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
  have h2 : (Nat.ceil C : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h3 : (m : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
  linarith

private lemma logb_sqrt_eq_half {Z n : ℝ} (hn : 0 < n) :
    Real.logb Z (Real.sqrt n) = Real.logb Z n / 2 := by
  rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hn]
  ring

private lemma logb_two_pow_eq_div {Z : ℝ} (m : ℕ) :
    Real.logb Z (2 ^ m : ℝ) = (m : ℝ) / Real.logb 2 Z := by
  rw [Real.logb_pow, Real.logb, Real.logb]
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [mul_div_assoc', div_div_eq_mul_div, mul_comm (m : ℝ) (Real.log 2), mul_div_assoc]

private lemma exists_two_pow_bracket {Z : ℝ} (hZ : 1 ≤ Z) :
    ∃ k : ℕ, (2 ^ k : ℝ) ≤ Z ∧ Z < (2 ^ (k + 1) : ℝ) := by
  refine ⟨Nat.log 2 ⌊Z⌋₊, ?_, ?_⟩
  · have hpos : 0 < ⌊Z⌋₊ := Nat.floor_pos.mpr hZ
    have hpow : 2 ^ Nat.log 2 ⌊Z⌋₊ ≤ ⌊Z⌋₊ := Nat.pow_log_le_self 2 hpos.ne'
    have hcast : (2 ^ Nat.log 2 ⌊Z⌋₊ : ℝ) ≤ (⌊Z⌋₊ : ℝ) := by exact_mod_cast hpow
    exact hcast.trans (Nat.floor_le (zero_le_one.trans hZ))
  · have hlt : ⌊Z⌋₊ < 2 ^ (Nat.log 2 ⌊Z⌋₊ + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊Z⌋₊
    have hle : ⌊Z⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊Z⌋₊ + 1) := hlt
    have hcast : (⌊Z⌋₊ : ℝ) + 1 ≤ (2 ^ (Nat.log 2 ⌊Z⌋₊ + 1) : ℝ) := by exact_mod_cast hle
    exact (Nat.lt_floor_add_one Z).trans_le hcast

/-! ### Blocked radix-$Z$ and breadth-first radix-$2$ cache complexity -/

/-- Cache complexity $Q_b(n; Z) = n \log_Z n$ of a blocked radix-$Z$ Cooley--Tukey FFT on $n$
elements with ideal cache size $Z$. -/
noncomputable def cacheBlocked (n Z : ℝ) : ℝ :=
  n * Real.logb Z n

/-- Definitional unfolding of `cacheBlocked`. -/
theorem cacheBlocked_def (n Z : ℝ) : cacheBlocked n Z = n * Real.logb Z n :=
  rfl

@[simp, grind =]
theorem cacheBlocked_one (Z : ℝ) : cacheBlocked 1 Z = 0 := by
  simp [cacheBlocked_def]

@[simp, grind =]
theorem cacheBlocked_self {Z : ℝ} (hZ : 1 < Z) : cacheBlocked Z Z = Z := by
  simp [cacheBlocked_def, Real.logb_self_eq_one hZ]

/-- Exact block-count derivation of `cacheBlocked`: $(n / Z) \log_Z n$ blocks of size $Z$, each
incurring $Z$ cache misses, yield total cache complexity $n \log_Z n$ for any $Z \ne 0$. -/
theorem cacheBlocked_eq_blocks_mul_cache {n Z : ℝ} (hZ : Z ≠ 0) :
    n / Z * Real.logb Z n * Z = cacheBlocked n Z := by
  rw [cacheBlocked_def]
  field_simp [hZ]

/-- Asymptotic cache complexity $Q_b(n; Z) = \Theta(n \log_Z n)$ of the blocked radix-$Z$
algorithm as $n \to \infty$ for any cache size $Z > 1$. -/
theorem cacheBlocked_isTheta {Z : ℝ} (hZ : 1 < Z) :
    (fun n ↦ cacheBlocked n Z) =Θ[Filter.atTop] (fun n ↦ n * Real.logb Z n) := by
  have hnonneg : ∀ᶠ n : ℝ in Filter.atTop, 0 ≤ n * Real.logb Z n := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with n hn
    exact mul_nonneg (zero_le_one.trans hn) (Real.logb_nonneg hZ hn)
  refine ⟨Asymptotics.IsBigO.of_bound 1 ?_, Asymptotics.IsBigO.of_bound 1 ?_⟩
  · filter_upwards [hnonneg] with n hn
    rw [cacheBlocked_def, Real.norm_of_nonneg hn, one_mul]
  · filter_upwards [hnonneg] with n hn
    rw [cacheBlocked_def, Real.norm_of_nonneg hn, one_mul]

/-- Base-independent asymptotic equivalence $Q_b(n; Z) = \Theta(n \log n)$ as $n \to \infty$ for
fixed cache size $Z > 1$. -/
theorem cacheBlocked_isTheta_mul_log {Z : ℝ} (hZ : 1 < Z) :
    (fun n ↦ cacheBlocked n Z) =Θ[Filter.atTop] (fun n ↦ n * Real.log n) := by
  have hlogZ : 0 < Real.log Z := Real.log_pos hZ
  have hnonneg : ∀ᶠ n : ℝ in Filter.atTop, 0 ≤ n * Real.log n := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with n hn
    exact mul_nonneg (zero_le_one.trans hn) (Real.log_nonneg hn)
  refine ⟨Asymptotics.IsBigO.of_bound (Real.log Z)⁻¹ ?_,
    Asymptotics.IsBigO.of_bound (Real.log Z) ?_⟩
  · filter_upwards [hnonneg] with n hn
    have hcb : 0 ≤ cacheBlocked n Z := by
      rw [cacheBlocked_def, Real.logb, ← mul_div_assoc]
      exact div_nonneg hn hlogZ.le
    rw [Real.norm_of_nonneg hcb, Real.norm_of_nonneg hn, cacheBlocked_def, Real.logb]
    rw [← mul_div_assoc, div_eq_inv_mul]
  · filter_upwards [hnonneg] with n hn
    have hcb : 0 ≤ cacheBlocked n Z := by
      rw [cacheBlocked_def, Real.logb, ← mul_div_assoc]
      exact div_nonneg hn hlogZ.le
    rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg hcb, cacheBlocked_def, Real.logb]
    rw [← mul_div_assoc, mul_div_cancel₀ _ hlogZ.ne']

/-- Cache complexity $n \log_2 n$ of a textbook breadth-first radix-$2$ FFT performing $\log_2 n$
full passes over an array of size $n > Z$. -/
noncomputable def cacheBreadthFirst (n : ℝ) : ℝ :=
  n * Real.logb 2 n

/-- Definitional unfolding of `cacheBreadthFirst`. -/
theorem cacheBreadthFirst_def (n : ℝ) : cacheBreadthFirst n = n * Real.logb 2 n :=
  rfl

@[simp, grind =]
theorem cacheBreadthFirst_one : cacheBreadthFirst 1 = 0 := by
  simp [cacheBreadthFirst_def]

/-- Exact cache-miss reduction ratio between the blocked radix-$Z$ algorithm and breadth-first
radix-$2$: for $Z > 1$ and $n > 1$, $Q_b(n; Z) / (n \log_2 n) = 1 / \log_2 Z$. -/
theorem cacheBlocked_div_cacheBreadthFirst {n Z : ℝ} (hZ : 1 < Z) (hn : 1 < n) :
    cacheBlocked n Z / cacheBreadthFirst n = 1 / Real.logb 2 Z := by
  rw [cacheBlocked_def, cacheBreadthFirst_def, Real.logb, Real.logb, Real.logb]
  have hn0 : n ≠ 0 := (zero_lt_one.trans hn).ne'
  have hlogn : Real.log n ≠ 0 := (Real.log_pos hn).ne'
  have hlogZ : Real.log Z ≠ 0 := (Real.log_pos hZ).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hn0, hlogn, hlogZ, hlog2]

/-! ### Depth-first recursive radix-$2$ cache recurrence -/

/-- Predicate asserting that `Q : ℕ → ℝ` satisfies the depth-first recursive radix-$2$ ideal-cache
recurrence on power-of-two sizes $n = 2^m$ with cache size $Z$ and butterfly-pass cost `g`:
$Q(m) = 2^m$ whenever $2^m \le Z$, and $Q(m + 1) = 2 Q(m) + g(2^{m + 1})$ whenever $2^{m + 1} > Z$.
-/
def IsRadix2CacheRec (Q : ℕ → ℝ) (Z : ℝ) (g : ℝ → ℝ) : Prop :=
  (∀ m : ℕ, (2 ^ m : ℝ) ≤ Z → Q m = (2 ^ m : ℝ)) ∧
  (∀ m : ℕ, Z < (2 ^ (m + 1) : ℝ) → Q (m + 1) = 2 * Q m + g (2 ^ (m + 1) : ℝ))

/-- Definitional unfolding of `IsRadix2CacheRec`. -/
theorem isRadix2CacheRec_def (Q : ℕ → ℝ) (Z : ℝ) (g : ℝ → ℝ) :
    IsRadix2CacheRec Q Z g =
      ((∀ m : ℕ, (2 ^ m : ℝ) ≤ Z → Q m = (2 ^ m : ℝ)) ∧
       (∀ m : ℕ, Z < (2 ^ (m + 1) : ℝ) → Q (m + 1) = 2 * Q m + g (2 ^ (m + 1) : ℝ))) :=
  rfl

@[simp, grind =]
theorem isRadix2CacheRec_iff (Q : ℕ → ℝ) (Z : ℝ) (g : ℝ → ℝ) :
    IsRadix2CacheRec Q Z g ↔
      (∀ m : ℕ, (2 ^ m : ℝ) ≤ Z → Q m = (2 ^ m : ℝ)) ∧
      (∀ m : ℕ, Z < (2 ^ (m + 1) : ℝ) → Q (m + 1) = 2 * Q m + g (2 ^ (m + 1) : ℝ)) :=
  Iff.rfl

/-- Canonical solution of the depth-first recursive radix-$2$ ideal-cache recurrence on sizes
$n = 2^m$ with cache size $Z$ and butterfly-pass cost `g`. -/
noncomputable def cacheRadix2 (g : ℝ → ℝ) (Z : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
    if (2 ^ (m + 1) : ℝ) ≤ Z then (2 ^ (m + 1) : ℝ)
    else 2 * cacheRadix2 g Z m + g (2 ^ (m + 1) : ℝ)

@[simp, grind =]
theorem cacheRadix2_zero (g : ℝ → ℝ) (Z : ℝ) : cacheRadix2 g Z 0 = 1 :=
  rfl

/-- Step equation of `cacheRadix2`. -/
theorem cacheRadix2_succ (g : ℝ → ℝ) (Z : ℝ) (m : ℕ) :
    cacheRadix2 g Z (m + 1) =
      if (2 ^ (m + 1) : ℝ) ≤ Z then (2 ^ (m + 1) : ℝ)
      else 2 * cacheRadix2 g Z m + g (2 ^ (m + 1) : ℝ) :=
  rfl

/-- For any $m$ with $2^m \le Z$, `cacheRadix2 g Z m` equals $2^m$. -/
theorem cacheRadix2_of_le {g : ℝ → ℝ} {Z : ℝ} {m : ℕ} (h : (2 ^ m : ℝ) ≤ Z) :
    cacheRadix2 g Z m = (2 ^ m : ℝ) := by
  cases m with
  | zero => simp [cacheRadix2_zero]
  | succ m => simp [cacheRadix2_succ, h]

/-- For any $m$ with $Z < 2^{m + 1}$, `cacheRadix2 g Z (m + 1)` expands by one recursive step. -/
theorem cacheRadix2_succ_of_lt {g : ℝ → ℝ} {Z : ℝ} {m : ℕ} (h : Z < (2 ^ (m + 1) : ℝ)) :
    cacheRadix2 g Z (m + 1) = 2 * cacheRadix2 g Z m + g (2 ^ (m + 1) : ℝ) := by
  rw [cacheRadix2_succ, ite_eq_right_iff]
  intro hle
  linarith

/-- `cacheRadix2 g Z` satisfies the depth-first recursive radix-$2$ cache recurrence for every
$Z \ge 1$. -/
theorem isRadix2CacheRec_cacheRadix2 {g : ℝ → ℝ} {Z : ℝ} (hZ : 1 ≤ Z) :
    IsRadix2CacheRec (cacheRadix2 g Z) Z g := by
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ cacheRadix2_succ_of_lt hm⟩
  cases m with
  | zero =>
    have h0 : (2 ^ 0 : ℝ) ≤ Z := by simpa using hZ
    exact cacheRadix2_of_le h0
  | succ m => exact cacheRadix2_of_le hm

/-- Uniqueness of solutions to `IsRadix2CacheRec`: when $Z \ge 1$, every solution coincides with
`cacheRadix2 g Z`. -/
theorem eq_cacheRadix2_of_isRadix2CacheRec {Q : ℕ → ℝ} {Z : ℝ} {g : ℝ → ℝ}
    (hZ : 1 ≤ Z) (hQ : IsRadix2CacheRec Q Z g) :
    Q = cacheRadix2 g Z := by
  funext m
  induction m with
  | zero =>
    have h0 : (2 ^ 0 : ℝ) ≤ Z := by simpa using hZ
    rw [hQ.1 0 h0, cacheRadix2_zero, pow_zero]
  | succ m ih =>
    by_cases h : (2 ^ (m + 1) : ℝ) ≤ Z
    · rw [hQ.1 (m + 1) h, cacheRadix2_of_le h]
    · have hlt : Z < (2 ^ (m + 1) : ℝ) := lt_of_not_ge h
      rw [hQ.2 m hlt, cacheRadix2_succ_of_lt hlt, ih]

private lemma isRadix2CacheRec_shift_bounds {Q : ℕ → ℝ} {Z c₁ c₂ : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, Z < x → c₁ * x ≤ g x ∧ g x ≤ c₂ * x)
    (hQ : IsRadix2CacheRec Q Z g) {k : ℕ}
    (hk₁ : (2 ^ k : ℝ) ≤ Z) (hk₂ : Z < (2 ^ (k + 1) : ℝ)) :
    ∀ j : ℕ, (2 ^ (k + j) : ℝ) * (1 + c₁ * (j : ℝ)) ≤ Q (k + j) ∧
      Q (k + j) ≤ (2 ^ (k + j) : ℝ) * (1 + c₂ * (j : ℝ)) := by
  intro j
  induction j with
  | zero =>
    simp only [add_zero, Nat.cast_zero, mul_zero, add_zero, mul_one]
    rw [hQ.1 k hk₁]
    exact ⟨le_rfl, le_rfl⟩
  | succ j ih =>
    have hpow_le : (2 ^ (k + 1) : ℝ) ≤ (2 ^ (k + j + 1) : ℝ) := by
      gcongr
      · norm_num
      · omega
    have hlt : Z < (2 ^ (k + j + 1) : ℝ) := hk₂.trans_le hpow_le
    have hstep : Q (k + (j + 1)) = 2 * Q (k + j) + g (2 ^ (k + j + 1) : ℝ) := by
      have hidx : k + (j + 1) = (k + j) + 1 := by omega
      rw [hidx, hQ.2 (k + j) hlt]
    have hgstep := hg (2 ^ (k + j + 1) : ℝ) hlt
    have h2pow : (2 ^ (k + (j + 1)) : ℝ) = 2 * (2 ^ (k + j) : ℝ) := by
      rw [← add_assoc, pow_succ, mul_comm]
    constructor
    · rw [hstep, h2pow]
      have hpow' : (2 ^ (k + j + 1) : ℝ) = 2 * (2 ^ (k + j) : ℝ) := by rw [pow_succ, mul_comm]
      have hg1 : c₁ * (2 * (2 ^ (k + j) : ℝ)) ≤ g (2 ^ (k + j + 1) : ℝ) := by
        simpa [hpow'] using hgstep.1
      push_cast
      linarith [ih.1, hg1]
    · rw [hstep, h2pow]
      have hpow' : (2 ^ (k + j + 1) : ℝ) = 2 * (2 ^ (k + j) : ℝ) := by rw [pow_succ, mul_comm]
      have hg2 : g (2 ^ (k + j + 1) : ℝ) ≤ c₂ * (2 * (2 ^ (k + j) : ℝ)) := by
        simpa [hpow'] using hgstep.2
      push_cast
      linarith [ih.2, hg2]

/-- Explicit two-sided bounds for any solution `Q` of the depth-first recursive radix-$2$ cache
recurrence: for $Z \ge 1$, $0 < c_1 \le c_2$, $c_1 x \le g(x) \le c_2 x$ for $x > Z$, and
$2 Z \le 2^m$,
$$c_1 \cdot 2^m \log_2(2^m / Z) \le Q(m) \le (1 + 2 c_2) \cdot 2^m \log_2(2^m / Z).$$ -/
theorem isRadix2CacheRec_bounds {Q : ℕ → ℝ} {Z c₁ c₂ : ℝ} {g : ℝ → ℝ}
    (hZ : 1 ≤ Z) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hg : ∀ x : ℝ, Z < x → c₁ * x ≤ g x ∧ g x ≤ c₂ * x)
    (hQ : IsRadix2CacheRec Q Z g) {m : ℕ} (hm : 2 * Z ≤ (2 ^ m : ℝ)) :
    c₁ * (2 ^ m : ℝ) * Real.logb 2 ((2 ^ m : ℝ) / Z) ≤ Q m ∧
    Q m ≤ (1 + 2 * c₂) * (2 ^ m : ℝ) * Real.logb 2 ((2 ^ m : ℝ) / Z) := by
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans hc
  obtain ⟨k, hk₁, hk₂⟩ := exists_two_pow_bracket hZ
  have hkm : k ≤ m := by
    have hpow : (2 ^ k : ℝ) ≤ (2 ^ m : ℝ) := by linarith
    have hnat : 2 ^ k ≤ 2 ^ m := by exact_mod_cast hpow
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hnat
  set j : ℕ := m - k
  have hkj : k + j = m := Nat.add_sub_of_le hkm
  have hshift := isRadix2CacheRec_shift_bounds hg hQ hk₁ hk₂ j
  rw [hkj] at hshift
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hdiv_pos : 0 < (2 ^ m : ℝ) / Z := div_pos h2m_pos hZpos
  have h2_le_div : 2 ≤ (2 ^ m : ℝ) / Z := (le_div_iff₀ hZpos).mpr hm
  have h1_le_log : 1 ≤ Real.logb 2 ((2 ^ m : ℝ) / Z) := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
      h2_le_div
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at this
  have hlog_le_j : Real.logb 2 ((2 ^ m : ℝ) / Z) ≤ (j : ℝ) := by
    have hle : (2 ^ m : ℝ) / Z ≤ (2 ^ j : ℝ) := by
      rw [div_le_iff₀ hZpos]
      calc (2 ^ m : ℝ) = (2 ^ j : ℝ) * (2 ^ k : ℝ) := by
            rw [← pow_add, add_comm, hkj]
        _ ≤ (2 ^ j : ℝ) * Z := mul_le_mul_of_nonneg_left hk₁ (by positivity)
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hdiv_pos hle
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at this
  have hj_le_log : (j : ℝ) ≤ Real.logb 2 ((2 ^ m : ℝ) / Z) + 1 := by
    have hlt : (2 ^ j : ℝ) < 2 * ((2 ^ m : ℝ) / Z) := by
      rw [mul_div_assoc', lt_div_iff₀ hZpos]
      calc (2 ^ j : ℝ) * Z < (2 ^ j : ℝ) * (2 ^ (k + 1) : ℝ) :=
            mul_lt_mul_of_pos_left hk₂ (by positivity)
        _ = 2 * (2 ^ m : ℝ) := by
            rw [pow_succ, ← mul_assoc, ← pow_add, add_comm j k, hkj, mul_comm]
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < 2 ^ j) hlt
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
      Real.logb_mul (by norm_num) hdiv_pos.ne',
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
    linarith
  constructor
  · calc c₁ * (2 ^ m : ℝ) * Real.logb 2 ((2 ^ m : ℝ) / Z)
        ≤ c₁ * (2 ^ m : ℝ) * (j : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le_j (mul_nonneg hc₁.le h2m_pos.le)
      _ ≤ (2 ^ m : ℝ) * (1 + c₁ * (j : ℝ)) := by nlinarith
      _ ≤ Q m := hshift.1
  · calc Q m ≤ (2 ^ m : ℝ) * (1 + c₂ * (j : ℝ)) := hshift.2
      _ ≤ (2 ^ m : ℝ) * (1 + c₂ * (Real.logb 2 ((2 ^ m : ℝ) / Z) + 1)) := by
          gcongr
      _ ≤ (1 + 2 * c₂) * (2 ^ m : ℝ) * Real.logb 2 ((2 ^ m : ℝ) / Z) := by
          have hcoef : (1 + c₂) * 1 ≤ (1 + c₂) * Real.logb 2 ((2 ^ m : ℝ) / Z) :=
            mul_le_mul_of_nonneg_left h1_le_log (by linarith)
          nlinarith

/-- Asymptotic cache complexity $Q_2(2^m; Z) = \Theta(2^m \log(2^m / Z))$ of any solution to the
depth-first recursive radix-$2$ recurrence. -/
theorem isTheta_of_isRadix2CacheRec {Q : ℕ → ℝ} {Z c₁ c₂ : ℝ} {g : ℝ → ℝ}
    (hZ : 1 ≤ Z) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hg : ∀ x : ℝ, Z < x → c₁ * x ≤ g x ∧ g x ≤ c₂ * x)
    (hQ : IsRadix2CacheRec Q Z g) :
    Q =Θ[Filter.atTop] (fun m : ℕ ↦ (2 ^ m : ℝ) * Real.log ((2 ^ m : ℝ) / Z)) := by
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans hc
  have hEv : ∀ᶠ m : ℕ in Filter.atTop, 2 * Z ≤ (2 ^ m : ℝ) := eventually_le_two_pow (2 * Z)
  refine ⟨Asymptotics.IsBigO.of_bound ((1 + 2 * c₂) / Real.log 2) ?_,
    Asymptotics.IsBigO.of_bound (Real.log 2 / c₁) ?_⟩
  · filter_upwards [hEv] with m hm
    have hb := isRadix2CacheRec_bounds hZ hc₁ hc hg hQ hm
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    have hdiv : 2 ≤ (2 ^ m : ℝ) / Z := (le_div_iff₀ hZpos).mpr hm
    have hlog_pos : 0 < Real.log ((2 ^ m : ℝ) / Z) := Real.log_pos (by linarith)
    have hlogb_pos : 0 < Real.logb 2 ((2 ^ m : ℝ) / Z) := div_pos hlog_pos hlog2
    have hQm_nonneg : 0 ≤ Q m := le_trans (by positivity) hb.1
    rw [Real.norm_of_nonneg hQm_nonneg, Real.norm_of_nonneg (mul_nonneg h2m.le hlog_pos.le)]
    calc Q m ≤ (1 + 2 * c₂) * (2 ^ m : ℝ) * Real.logb 2 ((2 ^ m : ℝ) / Z) := hb.2
      _ = (1 + 2 * c₂) / Real.log 2 * ((2 ^ m : ℝ) * Real.log ((2 ^ m : ℝ) / Z)) := by
          rw [Real.logb]; ring
  · filter_upwards [hEv] with m hm
    have hb := isRadix2CacheRec_bounds hZ hc₁ hc hg hQ hm
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    have hdiv : 2 ≤ (2 ^ m : ℝ) / Z := (le_div_iff₀ hZpos).mpr hm
    have hlog_pos : 0 < Real.log ((2 ^ m : ℝ) / Z) := Real.log_pos (by linarith)
    have hlogb_pos : 0 < Real.logb 2 ((2 ^ m : ℝ) / Z) := div_pos hlog_pos hlog2
    have hQm_nonneg : 0 ≤ Q m := le_trans (by positivity) hb.1
    rw [Real.norm_of_nonneg (mul_nonneg h2m.le hlog_pos.le), Real.norm_of_nonneg hQm_nonneg]
    have hmul : (2 ^ m : ℝ) * Real.log ((2 ^ m : ℝ) / Z) =
        Real.log 2 / c₁ * (c₁ * (2 ^ m : ℝ) * Real.logb 2 ((2 ^ m : ℝ) / Z)) := by
      rw [Real.logb]
      field_simp [hc₁.ne', hlog2.ne']
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hb.1 (div_nonneg hlog2.le hc₁.le)

/-! ### Depth-first recursive radix-$\sqrt{n}$ four-step cache recurrence -/

/-- Predicate asserting that `Q : ℝ → ℝ` satisfies the continuous depth-first recursive
radix-$\sqrt{n}$ four-step ideal-cache recurrence with cache size $Z$ and twiddle/transpose cost
`g`: $Q(n) = n$ for $1 \le n \le Z$, and $Q(n) = 2 \sqrt{n}\, Q(\sqrt{n}) + g(n)$ for $n > Z$. -/
def IsFourStepCacheRec (Q : ℝ → ℝ) (Z : ℝ) (g : ℝ → ℝ) : Prop :=
  (∀ n : ℝ, 1 ≤ n → n ≤ Z → Q n = n) ∧
  (∀ n : ℝ, Z < n → Q n = 2 * Real.sqrt n * Q (Real.sqrt n) + g n)

/-- Definitional unfolding of `IsFourStepCacheRec`. -/
theorem isFourStepCacheRec_def (Q : ℝ → ℝ) (Z : ℝ) (g : ℝ → ℝ) :
    IsFourStepCacheRec Q Z g =
      ((∀ n : ℝ, 1 ≤ n → n ≤ Z → Q n = n) ∧
       (∀ n : ℝ, Z < n → Q n = 2 * Real.sqrt n * Q (Real.sqrt n) + g n)) :=
  rfl

@[simp, grind =]
theorem isFourStepCacheRec_iff (Q : ℝ → ℝ) (Z : ℝ) (g : ℝ → ℝ) :
    IsFourStepCacheRec Q Z g ↔
      (∀ n : ℝ, 1 ≤ n → n ≤ Z → Q n = n) ∧
      (∀ n : ℝ, Z < n → Q n = 2 * Real.sqrt n * Q (Real.sqrt n) + g n) :=
  Iff.rfl

private noncomputable def cacheFourStepContAux (g : ℝ → ℝ) (Z : ℝ) : ℕ → ℝ → ℝ
  | 0, n => n
  | k + 1, n =>
    if n ≤ Z then n
    else 2 * Real.sqrt n * cacheFourStepContAux g Z k (Real.sqrt n) + g n

private lemma cacheFourStepContAux_of_le (g : ℝ → ℝ) (Z : ℝ) (k : ℕ) {n : ℝ} (hn : n ≤ Z) :
    cacheFourStepContAux g Z k n = n := by
  cases k with
  | zero => rfl
  | succ k => simp [cacheFourStepContAux, hn]

private lemma cacheFourStepContAux_indep {g : ℝ → ℝ} {Z : ℝ} (hZ : 1 < Z) :
    ∀ k₁ k₂ : ℕ, ∀ n : ℝ, 1 ≤ n →
      Real.logb Z n ≤ (2 ^ k₁ : ℝ) → Real.logb Z n ≤ (2 ^ k₂ : ℝ) →
      cacheFourStepContAux g Z k₁ n = cacheFourStepContAux g Z k₂ n := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ n hn h1 _
    have hnZ : n ≤ Z := by
      have hpos : 0 < n := zero_lt_one.trans_le hn
      have hle : Real.logb Z n ≤ Real.logb Z Z := by
        simpa [Real.logb_self_eq_one hZ] using h1
      exact (Real.logb_le_logb hZ hpos (zero_lt_one.trans hZ)).mp hle
    rw [cacheFourStepContAux_of_le g Z 0 hnZ, cacheFourStepContAux_of_le g Z k₂ hnZ]
  | succ k₁ ih =>
    intro k₂ n hn h1 h2
    by_cases hnZ : n ≤ Z
    · rw [cacheFourStepContAux_of_le g Z (k₁ + 1) hnZ, cacheFourStepContAux_of_le g Z k₂ hnZ]
    · have hlt : Z < n := lt_of_not_ge hnZ
      have hpos : 0 < n := zero_lt_one.trans (hZ.trans hlt)
      have hlog_gt : 1 < Real.logb Z n := by
        rw [← Real.logb_self_eq_one hZ]
        exact Real.logb_lt_logb hZ (zero_lt_one.trans hZ) hlt
      cases k₂ with
      | zero =>
        simp only [pow_zero] at h2
        linarith
      | succ k₂ =>
        simp only [cacheFourStepContAux, hnZ, ↓reduceIte]
        have hsqrt_ge : 1 ≤ Real.sqrt n := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt hn
        have hlog_s1 : Real.logb Z (Real.sqrt n) ≤ (2 ^ k₁ : ℝ) := by
          rw [logb_sqrt_eq_half hpos, div_le_iff₀ (by norm_num)]
          simpa [pow_succ] using h1
        have hlog_s2 : Real.logb Z (Real.sqrt n) ≤ (2 ^ k₂ : ℝ) := by
          rw [logb_sqrt_eq_half hpos, div_le_iff₀ (by norm_num)]
          simpa [pow_succ] using h2
        rw [ih k₂ (Real.sqrt n) hsqrt_ge hlog_s1 hlog_s2]

private lemma cacheFourStepContAux_eq_rec (g : ℝ → ℝ) (Z : ℝ) (k : ℕ) (n : ℝ) :
    Nat.rec (motive := fun _ ↦ ℝ → ℝ) (fun x ↦ x)
      (fun _ rec x ↦ if x ≤ Z then x else 2 * Real.sqrt x * rec (Real.sqrt x) + g x) k n =
    cacheFourStepContAux g Z k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [cacheFourStepContAux]
    split_ifs with h
    · rfl
    · rw [ih]

/-- Explicit continuous solution of the depth-first recursive radix-$\sqrt{n}$ four-step
ideal-cache recurrence `IsFourStepCacheRec`. -/
noncomputable def cacheFourStepCont (g : ℝ → ℝ) (Z n : ℝ) : ℝ :=
  Nat.rec (motive := fun _ ↦ ℝ → ℝ) (fun x ↦ x)
    (fun _ rec x ↦ if x ≤ Z then x else 2 * Real.sqrt x * rec (Real.sqrt x) + g x)
    (Nat.ceil (Real.logb Z n)) n

/-- On inputs $n \le Z$, `cacheFourStepCont g Z n` equals $n$. -/
theorem cacheFourStepCont_of_le {g : ℝ → ℝ} {Z n : ℝ} (hn : n ≤ Z) :
    cacheFourStepCont g Z n = n := by
  rw [cacheFourStepCont, cacheFourStepContAux_eq_rec]
  exact cacheFourStepContAux_of_le g Z (Nat.ceil (Real.logb Z n)) hn

/-- For $1 < Z < n$, `cacheFourStepCont g Z` satisfies the four-step recursive step equation. -/
theorem cacheFourStepCont_of_lt {g : ℝ → ℝ} {Z n : ℝ} (hZ : 1 < Z) (hn : Z < n) :
    cacheFourStepCont g Z n =
      2 * Real.sqrt n * cacheFourStepCont g Z (Real.sqrt n) + g n := by
  have hpos : 0 < n := zero_lt_one.trans (hZ.trans hn)
  have hlog_gt : 1 < Real.logb Z n := by
    rw [← Real.logb_self_eq_one hZ]
    exact Real.logb_lt_logb hZ (zero_lt_one.trans hZ) hn
  have hceil_pos : 0 < Nat.ceil (Real.logb Z n) := Nat.ceil_pos.mpr (zero_lt_one.trans hlog_gt)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hceil_pos.ne'
  rw [cacheFourStepCont, cacheFourStepContAux_eq_rec, hk, cacheFourStepContAux]
  rw [ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hn hle).elim]
  have hsqrt_ge : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (hZ.le.trans hn.le)
  have hlog_le_k1 : Real.logb Z n ≤ (2 ^ (k + 1) : ℝ) := by
    have h1 : Real.logb Z n ≤ (Nat.ceil (Real.logb Z n) : ℝ) := Nat.le_ceil _
    have h2 : (k + 1 : ℕ) ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
    have h3 : ((k + 1 : ℕ) : ℝ) ≤ (2 ^ (k + 1) : ℝ) := by exact_mod_cast h2
    rw [hk] at h1
    exact h1.trans h3
  have hlog_s1 : Real.logb Z (Real.sqrt n) ≤ (2 ^ k : ℝ) := by
    rw [logb_sqrt_eq_half hpos, div_le_iff₀ (by norm_num)]
    simpa [pow_succ] using hlog_le_k1
  have hlog_s2 : Real.logb Z (Real.sqrt n) ≤ (2 ^ Nat.ceil (Real.logb Z (Real.sqrt n)) : ℝ) := by
    have h1 := Nat.le_ceil (Real.logb Z (Real.sqrt n))
    have h2 : (Nat.ceil (Real.logb Z (Real.sqrt n)) : ℝ) ≤
        (2 ^ Nat.ceil (Real.logb Z (Real.sqrt n)) : ℝ) := by
      exact_mod_cast Nat.lt_two_pow_self.le
    exact h1.trans h2
  rw [cacheFourStepCont, cacheFourStepContAux_eq_rec,
    cacheFourStepContAux_indep hZ k _ (Real.sqrt n) hsqrt_ge hlog_s1 hlog_s2]

/-- `cacheFourStepCont g Z` satisfies `IsFourStepCacheRec` for every cache size $Z > 1$. -/
theorem isFourStepCacheRec_cacheFourStepCont {g : ℝ → ℝ} {Z : ℝ} (hZ : 1 < Z) :
    IsFourStepCacheRec (cacheFourStepCont g Z) Z g :=
  ⟨fun _ _ hnZ ↦ cacheFourStepCont_of_le hnZ, fun _ hn ↦ cacheFourStepCont_of_lt hZ hn⟩

/-- Existence of a solution to the continuous four-step cache recurrence for every $Z > 1$. -/
theorem exists_isFourStepCacheRec (g : ℝ → ℝ) {Z : ℝ} (hZ : 1 < Z) :
    ∃ Q : ℝ → ℝ, IsFourStepCacheRec Q Z g :=
  ⟨cacheFourStepCont g Z, isFourStepCacheRec_cacheFourStepCont hZ⟩

private lemma isFourStepCacheRec_bounds_aux {Q : ℝ → ℝ} {Z c₁ c₂ : ℝ} {g : ℝ → ℝ}
    (hZ : 1 < Z) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hg : ∀ x : ℝ, Z < x → c₁ * x ≤ g x ∧ g x ≤ c₂ * x)
    (hQ : IsFourStepCacheRec Q Z g) :
    ∀ k : ℕ, ∀ n : ℝ, Z < n → Real.logb Z n ≤ (2 ^ k : ℝ) →
      n * Real.logb Z n ≤ Q n ∧ Q n ≤ (2 * (1 + c₂) * Real.logb Z n - c₂) * n := by
  intro k
  induction k with
  | zero =>
    intro n hn hle
    have hgt : 1 < Real.logb Z n := by
      rw [← Real.logb_self_eq_one hZ]
      exact Real.logb_lt_logb hZ (zero_lt_one.trans hZ) hn
    simp only [pow_zero] at hle
    linarith
  | succ k ih =>
    intro n hn hle
    have hpos : 0 < n := zero_lt_one.trans (hZ.trans hn)
    have hsqrt_ge : 1 ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (hZ.le.trans hn.le)
    have hsqrt_sq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hpos.le
    have hlog_s : Real.logb Z (Real.sqrt n) = Real.logb Z n / 2 := logb_sqrt_eq_half hpos
    have hlog_gt : 1 < Real.logb Z n := by
      rw [← Real.logb_self_eq_one hZ]
      exact Real.logb_lt_logb hZ (zero_lt_one.trans hZ) hn
    have hgstep := hg n hn
    have hstep := hQ.2 n hn
    by_cases hsZ : Real.sqrt n ≤ Z
    · have hQs : Q (Real.sqrt n) = Real.sqrt n := hQ.1 (Real.sqrt n) hsqrt_ge hsZ
      have hQn : Q n = 2 * n + g n := by
        rw [hstep, hQs, mul_assoc, hsqrt_sq]
      have hlog_le2 : Real.logb Z n ≤ 2 := by
        have h1 : Real.logb Z (Real.sqrt n) ≤ 1 := by
          rw [← Real.logb_self_eq_one hZ]
          exact Real.logb_le_logb_of_le hZ (Real.sqrt_pos.mpr hpos) hsZ
        linarith
      constructor
      · rw [hQn]
        nlinarith [hgstep.1]
      · rw [hQn]
        have hcoef : 2 * (1 + c₂) * 1 ≤ 2 * (1 + c₂) * Real.logb Z n :=
          mul_le_mul_of_nonneg_left hlog_gt.le (by linarith)
        nlinarith [hgstep.2]
    · have hlt : Z < Real.sqrt n := lt_of_not_ge hsZ
      have hs_le : Real.logb Z (Real.sqrt n) ≤ (2 ^ k : ℝ) := by
        rw [hlog_s, div_le_iff₀ (by norm_num)]
        simpa [pow_succ] using hle
      have hs_b := ih (Real.sqrt n) hlt hs_le
      have h2sqrt : 0 ≤ 2 * Real.sqrt n := by positivity
      constructor
      · have h1 : 2 * Real.sqrt n * (Real.sqrt n * Real.logb Z (Real.sqrt n)) ≤
            2 * Real.sqrt n * Q (Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hs_b.1 h2sqrt
        have h2 : 2 * Real.sqrt n * (Real.sqrt n * Real.logb Z (Real.sqrt n)) =
            n * Real.logb Z n := by
          rw [hlog_s]
          calc 2 * Real.sqrt n * (Real.sqrt n * (Real.logb Z n / 2))
              = (Real.sqrt n * Real.sqrt n) * Real.logb Z n := by ring
            _ = n * Real.logb Z n := by rw [hsqrt_sq]
        nlinarith [hstep, h1, h2, hgstep.1]
      · have h1 : 2 * Real.sqrt n * Q (Real.sqrt n) ≤
            2 * Real.sqrt n * ((2 * (1 + c₂) * Real.logb Z (Real.sqrt n) - c₂) * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hs_b.2 h2sqrt
        have h2 : 2 * Real.sqrt n *
              ((2 * (1 + c₂) * Real.logb Z (Real.sqrt n) - c₂) * Real.sqrt n) =
            (2 * (1 + c₂) * Real.logb Z n - 2 * c₂) * n := by
          rw [hlog_s]
          calc 2 * Real.sqrt n * ((2 * (1 + c₂) * (Real.logb Z n / 2) - c₂) * Real.sqrt n)
              = (2 * (1 + c₂) * Real.logb Z n - 2 * c₂) * (Real.sqrt n * Real.sqrt n) := by ring
            _ = (2 * (1 + c₂) * Real.logb Z n - 2 * c₂) * n := by rw [hsqrt_sq]
        nlinarith [hstep, h1, h2, hgstep.2]

/-- Explicit two-sided bounds for any solution `Q` of the continuous four-step cache recurrence:
for $Z > 1$, $0 \le c_1 \le c_2$, $c_1 x \le g(x) \le c_2 x$ for $x > Z$, and $n > Z$,
$$n \log_Z n \le Q(n) \le 2 (1 + c_2) n \log_Z n.$$ -/
theorem isFourStepCacheRec_bounds {Q : ℝ → ℝ} {Z c₁ c₂ : ℝ} {g : ℝ → ℝ}
    (hZ : 1 < Z) (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂)
    (hg : ∀ x : ℝ, Z < x → c₁ * x ≤ g x ∧ g x ≤ c₂ * x)
    (hQ : IsFourStepCacheRec Q Z g) {n : ℝ} (hn : Z < n) :
    n * Real.logb Z n ≤ Q n ∧ Q n ≤ 2 * (1 + c₂) * n * Real.logb Z n := by
  have hc₂ : 0 ≤ c₂ := hc₁.trans hc
  have hpos : 0 < n := zero_lt_one.trans (hZ.trans hn)
  have hle : Real.logb Z n ≤ (2 ^ Nat.ceil (Real.logb Z n) : ℝ) := by
    have h1 := Nat.le_ceil (Real.logb Z n)
    have h2 : (Nat.ceil (Real.logb Z n) : ℝ) ≤ (2 ^ Nat.ceil (Real.logb Z n) : ℝ) := by
      exact_mod_cast Nat.lt_two_pow_self.le
    exact h1.trans h2
  have hb := isFourStepCacheRec_bounds_aux hZ hc₁ hc₂ hg hQ (Nat.ceil (Real.logb Z n)) n hn hle
  exact ⟨hb.1, by nlinarith [hb.2]⟩

/-- Asymptotic optimality $Q_o(n; Z) = \Theta(n \log_Z n)$ of any solution to the continuous
four-step cache recurrence. -/
theorem isTheta_of_isFourStepCacheRec {Q : ℝ → ℝ} {Z c₁ c₂ : ℝ} {g : ℝ → ℝ}
    (hZ : 1 < Z) (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂)
    (hg : ∀ x : ℝ, Z < x → c₁ * x ≤ g x ∧ g x ≤ c₂ * x)
    (hQ : IsFourStepCacheRec Q Z g) :
    Q =Θ[Filter.atTop] (fun n : ℝ ↦ n * Real.logb Z n) := by
  refine ⟨Asymptotics.IsBigO.of_bound (2 * (1 + c₂)) ?_,
    Asymptotics.IsBigO.of_bound 1 ?_⟩
  · filter_upwards [Filter.eventually_gt_atTop Z] with n hn
    have hb := isFourStepCacheRec_bounds hZ hc₁ hc hg hQ hn
    have hpos : 0 < n * Real.logb Z n :=
      mul_pos (zero_lt_one.trans (hZ.trans hn)) (Real.logb_pos hZ (hZ.trans hn))
    rw [Real.norm_of_nonneg (hpos.le.trans hb.1), Real.norm_of_nonneg hpos.le]
    linarith [hb.2]
  · filter_upwards [Filter.eventually_gt_atTop Z] with n hn
    have hb := isFourStepCacheRec_bounds hZ hc₁ hc hg hQ hn
    have hpos : 0 < n * Real.logb Z n :=
      mul_pos (zero_lt_one.trans (hZ.trans hn)) (Real.logb_pos hZ (hZ.trans hn))
    rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (hpos.le.trans hb.1), one_mul]
    exact hb.1

/-- Discrete power-of-two four-step ideal-cache recurrence splitting $2^m = 2^{\lfloor m/2 \rfloor}
\cdot 2^{m - \lfloor m/2 \rfloor}$, with base case $2^m$ whenever $2^m \le Z$ or $m \le 1$. -/
noncomputable def cacheFourStepPow2 (g : ℝ → ℝ) (Z : ℝ) (m : ℕ) : ℝ :=
  if (2 ^ m : ℝ) ≤ Z ∨ m ≤ 1 then (2 ^ m : ℝ)
  else (2 ^ (m / 2) : ℝ) * cacheFourStepPow2 g Z (m - m / 2) +
       (2 ^ (m - m / 2) : ℝ) * cacheFourStepPow2 g Z (m / 2) + g (2 ^ m : ℝ)
termination_by m
decreasing_by all_goals omega

/-- Definitional unfolding of `cacheFourStepPow2`. -/
theorem cacheFourStepPow2_def (g : ℝ → ℝ) (Z : ℝ) (m : ℕ) :
    cacheFourStepPow2 g Z m =
      if (2 ^ m : ℝ) ≤ Z ∨ m ≤ 1 then (2 ^ m : ℝ)
      else (2 ^ (m / 2) : ℝ) * cacheFourStepPow2 g Z (m - m / 2) +
           (2 ^ (m - m / 2) : ℝ) * cacheFourStepPow2 g Z (m / 2) + g (2 ^ m : ℝ) := by
  rw [cacheFourStepPow2]

/-- Base-case evaluation of `cacheFourStepPow2` whenever $2^m \le Z$. -/
theorem cacheFourStepPow2_of_le {g : ℝ → ℝ} {Z : ℝ} {m : ℕ} (h : (2 ^ m : ℝ) ≤ Z) :
    cacheFourStepPow2 g Z m = (2 ^ m : ℝ) := by
  rw [cacheFourStepPow2_def, ite_eq_left_iff]
  intro hnot
  exact (hnot (Or.inl h)).elim

/-- Recursive step evaluation of `cacheFourStepPow2` whenever $2 \le Z < 2^m$. -/
theorem cacheFourStepPow2_of_lt {g : ℝ → ℝ} {Z : ℝ} {m : ℕ}
    (hZ : 2 ≤ Z) (hm : Z < (2 ^ m : ℝ)) :
    cacheFourStepPow2 g Z m =
      (2 ^ (m / 2) : ℝ) * cacheFourStepPow2 g Z (m - m / 2) +
      (2 ^ (m - m / 2) : ℝ) * cacheFourStepPow2 g Z (m / 2) + g (2 ^ m : ℝ) := by
  have hm2 : ¬ m ≤ 1 := by
    intro hle
    have hpow : (2 ^ m : ℝ) ≤ 2 := by
      have : (2 ^ m : ℝ) ≤ (2 ^ 1 : ℝ) := by gcongr; norm_num
      simpa using this
    linarith
  rw [cacheFourStepPow2_def, ite_eq_right_iff]
  intro hor
  exact (not_or.mpr ⟨not_le.mpr hm, hm2⟩ hor).elim

private lemma cacheFourStepPow2_lower {g : ℝ → ℝ} {Z c₁ : ℝ}
    (hZ : 2 ≤ Z) (hc₁ : 0 ≤ c₁) (hg : ∀ x : ℝ, Z < x → c₁ * x ≤ g x) :
    ∀ m : ℕ, (2 ^ m : ℝ) * Real.logb Z (2 ^ m : ℝ) ≤ cacheFourStepPow2 g Z m := by
  have hZ1 : 1 < Z := by linarith
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hmZ : (2 ^ m : ℝ) ≤ Z
    · rw [cacheFourStepPow2_of_le hmZ]
      have hlog : Real.logb Z (2 ^ m : ℝ) ≤ 1 := by
        rw [← Real.logb_self_eq_one hZ1]
        exact Real.logb_le_logb_of_le hZ1 (by positivity) hmZ
      have h2m : (0 : ℝ) ≤ 2 ^ m := by positivity
      nlinarith
    · have hlt : Z < (2 ^ m : ℝ) := lt_of_not_ge hmZ
      have hm2 : 2 ≤ m := by
        by_contra h
        have h1 : m ≤ 1 := by omega
        have hpow : (2 ^ m : ℝ) ≤ 2 := by
          have : (2 ^ m : ℝ) ≤ (2 ^ 1 : ℝ) := by gcongr; norm_num
          simpa using this
        linarith
      have hstep := cacheFourStepPow2_of_lt (g := g) hZ hlt
      have ih1 := ih (m / 2) (by omega)
      have ih2 := ih (m - m / 2) (by omega)
      have hmul_pow : (2 ^ (m / 2) : ℝ) * (2 ^ (m - m / 2) : ℝ) = (2 ^ m : ℝ) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self m 2)]
      have hsum_log : Real.logb Z (2 ^ (m - m / 2) : ℝ) + Real.logb Z (2 ^ (m / 2) : ℝ) =
          Real.logb Z (2 ^ m : ℝ) := by
        rw [← Real.logb_mul (by positivity) (by positivity), ← pow_add,
          Nat.sub_add_cancel (Nat.div_le_self m 2)]
      have h1 : (2 ^ (m / 2) : ℝ) * ((2 ^ (m - m / 2) : ℝ) * Real.logb Z (2 ^ (m - m / 2) : ℝ)) ≤
          (2 ^ (m / 2) : ℝ) * cacheFourStepPow2 g Z (m - m / 2) :=
        mul_le_mul_of_nonneg_left ih2 (by positivity)
      have h2 : (2 ^ (m - m / 2) : ℝ) * ((2 ^ (m / 2) : ℝ) * Real.logb Z (2 ^ (m / 2) : ℝ)) ≤
          (2 ^ (m - m / 2) : ℝ) * cacheFourStepPow2 g Z (m / 2) :=
        mul_le_mul_of_nonneg_left ih1 (by positivity)
      have hg0 : 0 ≤ g (2 ^ m : ℝ) := le_trans (by positivity) (hg (2 ^ m : ℝ) hlt)
      calc (2 ^ m : ℝ) * Real.logb Z (2 ^ m : ℝ)
          = (2 ^ m : ℝ) * (Real.logb Z (2 ^ (m - m / 2) : ℝ) +
              Real.logb Z (2 ^ (m / 2) : ℝ)) := by rw [hsum_log]
        _ = (2 ^ (m / 2) : ℝ) * ((2 ^ (m - m / 2) : ℝ) * Real.logb Z (2 ^ (m - m / 2) : ℝ)) +
            (2 ^ (m - m / 2) : ℝ) * ((2 ^ (m / 2) : ℝ) * Real.logb Z (2 ^ (m / 2) : ℝ)) := by
            rw [← hmul_pow]; ring
        _ ≤ (2 ^ (m / 2) : ℝ) * cacheFourStepPow2 g Z (m - m / 2) +
            (2 ^ (m - m / 2) : ℝ) * cacheFourStepPow2 g Z (m / 2) + g (2 ^ m : ℝ) := by
            linarith
        _ = cacheFourStepPow2 g Z m := hstep.symm

private lemma cacheFourStepPow2_upper_aux {g : ℝ → ℝ} {Z c₂ : ℝ}
    (hZ : 2 ≤ Z) (hc₂ : 0 ≤ c₂) (hg : ∀ x : ℝ, Z < x → g x ≤ c₂ * x) :
    ∀ m : ℕ, Z < (2 ^ m : ℝ) →
      cacheFourStepPow2 g Z m ≤
        (2 * (1 + c₂) * Real.logb Z (2 ^ m : ℝ) - c₂) * (2 ^ m : ℝ) := by
  have hZ1 : 1 < Z := by linarith
  have ha1 : 1 ≤ Real.logb 2 Z := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hZ
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at this
  have hapos : 0 < Real.logb 2 Z := zero_lt_one.trans_le ha1
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hlt
    have hm2 : 2 ≤ m := by
      by_contra h
      have h1 : m ≤ 1 := by omega
      have hpow : (2 ^ m : ℝ) ≤ 2 := by
        have : (2 ^ m : ℝ) ≤ (2 ^ 1 : ℝ) := by gcongr; norm_num
        simpa using this
      linarith
    set m₁ : ℕ := m / 2
    set m₂ : ℕ := m - m / 2
    have hsum : m₁ + m₂ = m := Nat.add_sub_of_le (Nat.div_le_self m 2)
    have hmul_pow : (2 ^ m₁ : ℝ) * (2 ^ m₂ : ℝ) = (2 ^ m : ℝ) := by
      rw [← pow_add, hsum]
    have h2m_pos : (0 : ℝ) < 2 ^ m := by positivity
    have hstep := cacheFourStepPow2_of_lt (g := g) hZ hlt
    have hgstep := hg (2 ^ m : ℝ) hlt
    have hlog_m : Real.logb Z (2 ^ m : ℝ) = (m : ℝ) / Real.logb 2 Z := logb_two_pow_eq_div m
    have hlog_m1 : Real.logb Z (2 ^ m₁ : ℝ) = (m₁ : ℝ) / Real.logb 2 Z := logb_two_pow_eq_div m₁
    have hlog_m2 : Real.logb Z (2 ^ m₂ : ℝ) = (m₂ : ℝ) / Real.logb 2 Z := logb_two_pow_eq_div m₂
    have hm_gt : 1 < Real.logb Z (2 ^ m : ℝ) := by
      rw [← Real.logb_self_eq_one hZ1]
      exact Real.logb_lt_logb hZ1 (zero_lt_one.trans hZ1) hlt
    by_cases h2 : (2 ^ m₂ : ℝ) ≤ Z
    · have h1 : (2 ^ m₁ : ℝ) ≤ Z := by
        have hle : m₁ ≤ m₂ := by omega
        exact (pow_le_pow_right₀ (by norm_num) hle).trans h2
      rw [hstep, cacheFourStepPow2_of_le h2, cacheFourStepPow2_of_le h1]
      have hcoef : 2 * (1 + c₂) * 1 ≤ 2 * (1 + c₂) * Real.logb Z (2 ^ m : ℝ) :=
        mul_le_mul_of_nonneg_left hm_gt.le (by linarith)
      nlinarith [hmul_pow, hgstep]
    · have hlt2 : Z < (2 ^ m₂ : ℝ) := lt_of_not_ge h2
      have ih2 := ih m₂ (by omega) hlt2
      by_cases h1 : (2 ^ m₁ : ℝ) ≤ Z
      · rw [hstep, cacheFourStepPow2_of_le h1]
        have hm2_ge : 2 ≤ m₂ := by
          by_contra h
          have hle : m₂ ≤ 1 := by omega
          have hpow : (2 ^ m₂ : ℝ) ≤ 2 := by
            have : (2 ^ m₂ : ℝ) ≤ (2 ^ 1 : ℝ) := by gcongr; norm_num
            simpa using this
          linarith
        have h2m1_ge : m₂ ≤ 2 * m₁ := by omega
        have hm2_gt_a : Real.logb 2 Z < (m₂ : ℝ) := by
          have hlog2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by linarith) hlt2
          rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog2
        have hm1_bound : 1 ≤ 2 * Real.logb Z (2 ^ m₁ : ℝ) := by
          rw [hlog_m1, mul_div_assoc', one_le_div hapos]
          have hcast : (m₂ : ℝ) ≤ 2 * (m₁ : ℝ) := by exact_mod_cast h2m1_ge
          linarith
        have hlog_sum : Real.logb Z (2 ^ m₁ : ℝ) + Real.logb Z (2 ^ m₂ : ℝ) =
            Real.logb Z (2 ^ m : ℝ) := by
          rw [hlog_m1, hlog_m2, hlog_m, ← add_div]
          have hcast : (m₁ : ℝ) + (m₂ : ℝ) = (m : ℝ) := by exact_mod_cast hsum
          rw [hcast]
        have hterm2 : (2 ^ m₁ : ℝ) * cacheFourStepPow2 g Z m₂ ≤
            (2 * (1 + c₂) * Real.logb Z (2 ^ m₂ : ℝ) - c₂) * (2 ^ m : ℝ) := by
          calc (2 ^ m₁ : ℝ) * cacheFourStepPow2 g Z m₂
              ≤ (2 ^ m₁ : ℝ) *
                  ((2 * (1 + c₂) * Real.logb Z (2 ^ m₂ : ℝ) - c₂) * (2 ^ m₂ : ℝ)) :=
                mul_le_mul_of_nonneg_left ih2 (by positivity)
            _ = (2 * (1 + c₂) * Real.logb Z (2 ^ m₂ : ℝ) - c₂) * (2 ^ m : ℝ) := by
                rw [← hmul_pow]; ring
        have hcoef1 : (1 + c₂) * 1 ≤ (1 + c₂) * (2 * Real.logb Z (2 ^ m₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hm1_bound (by linarith)
        have h2m_nonneg : (0 : ℝ) ≤ (2 ^ m : ℝ) := h2m_pos.le
        have hmid1 : (2 ^ m₂ : ℝ) * (2 ^ m₁ : ℝ) = (2 ^ m : ℝ) := by
          rw [mul_comm, hmul_pow]
        have hsum_le : (2 ^ m₁ : ℝ) * cacheFourStepPow2 g Z m₂ +
            (2 ^ m₂ : ℝ) * (2 ^ m₁ : ℝ) + g (2 ^ m : ℝ) ≤
            (2 * (1 + c₂) * Real.logb Z (2 ^ m : ℝ) - c₂) * (2 ^ m : ℝ) := by
          calc (2 ^ m₁ : ℝ) * cacheFourStepPow2 g Z m₂ +
                (2 ^ m₂ : ℝ) * (2 ^ m₁ : ℝ) + g (2 ^ m : ℝ)
              ≤ (2 * (1 + c₂) * Real.logb Z (2 ^ m₂ : ℝ) - c₂) * (2 ^ m : ℝ) +
                (2 ^ m : ℝ) + c₂ * (2 ^ m : ℝ) := by
                  rw [hmid1]; linarith [hterm2, hgstep]
            _ = (2 * (1 + c₂) * Real.logb Z (2 ^ m₂ : ℝ) + 1) * (2 ^ m : ℝ) := by ring
            _ ≤ (2 * (1 + c₂) * Real.logb Z (2 ^ m₂ : ℝ) +
                  2 * (1 + c₂) * Real.logb Z (2 ^ m₁ : ℝ) - c₂) * (2 ^ m : ℝ) := by
                  gcongr
                  linarith [hcoef1]
            _ = (2 * (1 + c₂) * Real.logb Z (2 ^ m : ℝ) - c₂) * (2 ^ m : ℝ) := by
                  rw [← hlog_sum]; ring
        exact hsum_le
      · have hlt1 : Z < (2 ^ m₁ : ℝ) := lt_of_not_ge h1
        have ih1 := ih m₁ (by omega) hlt1
        have hlog_sum : Real.logb Z (2 ^ m₁ : ℝ) + Real.logb Z (2 ^ m₂ : ℝ) =
            Real.logb Z (2 ^ m : ℝ) := by
          rw [hlog_m1, hlog_m2, hlog_m, ← add_div]
          have hcast : (m₁ : ℝ) + (m₂ : ℝ) = (m : ℝ) := by exact_mod_cast hsum
          rw [hcast]
        have hterm2 : (2 ^ m₁ : ℝ) * cacheFourStepPow2 g Z m₂ ≤
            (2 * (1 + c₂) * Real.logb Z (2 ^ m₂ : ℝ) - c₂) * (2 ^ m : ℝ) := by
          calc (2 ^ m₁ : ℝ) * cacheFourStepPow2 g Z m₂
              ≤ (2 ^ m₁ : ℝ) *
                  ((2 * (1 + c₂) * Real.logb Z (2 ^ m₂ : ℝ) - c₂) * (2 ^ m₂ : ℝ)) :=
                mul_le_mul_of_nonneg_left ih2 (by positivity)
            _ = (2 * (1 + c₂) * Real.logb Z (2 ^ m₂ : ℝ) - c₂) * (2 ^ m : ℝ) := by
                rw [← hmul_pow]; ring
        have hterm1 : (2 ^ m₂ : ℝ) * cacheFourStepPow2 g Z m₁ ≤
            (2 * (1 + c₂) * Real.logb Z (2 ^ m₁ : ℝ) - c₂) * (2 ^ m : ℝ) := by
          calc (2 ^ m₂ : ℝ) * cacheFourStepPow2 g Z m₁
              ≤ (2 ^ m₂ : ℝ) *
                  ((2 * (1 + c₂) * Real.logb Z (2 ^ m₁ : ℝ) - c₂) * (2 ^ m₁ : ℝ)) :=
                mul_le_mul_of_nonneg_left ih1 (by positivity)
            _ = (2 * (1 + c₂) * Real.logb Z (2 ^ m₁ : ℝ) - c₂) * (2 ^ m : ℝ) := by
                rw [← hmul_pow]; ring
        rw [hstep]
        calc (2 ^ m₁ : ℝ) * cacheFourStepPow2 g Z m₂ +
              (2 ^ m₂ : ℝ) * cacheFourStepPow2 g Z m₁ + g (2 ^ m : ℝ)
            ≤ (2 * (1 + c₂) * Real.logb Z (2 ^ m₂ : ℝ) - c₂) * (2 ^ m : ℝ) +
              (2 * (1 + c₂) * Real.logb Z (2 ^ m₁ : ℝ) - c₂) * (2 ^ m : ℝ) +
              c₂ * (2 ^ m : ℝ) := by linarith [hterm1, hterm2, hgstep]
          _ = (2 * (1 + c₂) * (Real.logb Z (2 ^ m₁ : ℝ) + Real.logb Z (2 ^ m₂ : ℝ)) - c₂) *
                (2 ^ m : ℝ) := by ring
          _ = (2 * (1 + c₂) * Real.logb Z (2 ^ m : ℝ) - c₂) * (2 ^ m : ℝ) := by
                rw [hlog_sum]

/-- Explicit two-sided bounds for the discrete power-of-two four-step recurrence: for $Z \ge 2$,
$0 \le c_1 \le c_2$, $c_1 x \le g(x) \le c_2 x$ for $x > Z$, and $Z < 2^m$,
$$2^m \log_Z(2^m) \le \mathrm{cacheFourStepPow2}\; g\; Z\; m
  \le 2 (1 + c_2) \cdot 2^m \log_Z(2^m).$$ -/
theorem cacheFourStepPow2_bounds {g : ℝ → ℝ} {Z c₁ c₂ : ℝ}
    (hZ : 2 ≤ Z) (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂)
    (hg : ∀ x : ℝ, Z < x → c₁ * x ≤ g x ∧ g x ≤ c₂ * x)
    {m : ℕ} (hm : Z < (2 ^ m : ℝ)) :
    (2 ^ m : ℝ) * Real.logb Z (2 ^ m : ℝ) ≤ cacheFourStepPow2 g Z m ∧
    cacheFourStepPow2 g Z m ≤ 2 * (1 + c₂) * (2 ^ m : ℝ) * Real.logb Z (2 ^ m : ℝ) := by
  have hc₂ : 0 ≤ c₂ := hc₁.trans hc
  have hlow := cacheFourStepPow2_lower hZ hc₁ (fun x hx ↦ (hg x hx).1) m
  have hup := cacheFourStepPow2_upper_aux hZ hc₂ (fun x hx ↦ (hg x hx).2) m hm
  have h2m : (0 : ℝ) ≤ 2 ^ m := by positivity
  exact ⟨hlow, by nlinarith [hup]⟩

/-- Asymptotic optimality of the discrete power-of-two four-step recurrence:
$\mathrm{cacheFourStepPow2}\; g\; Z\; m = \Theta(2^m \log_Z(2^m))$ as $m \to \infty$. -/
theorem cacheFourStepPow2_isTheta {g : ℝ → ℝ} {Z c₁ c₂ : ℝ}
    (hZ : 2 ≤ Z) (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂)
    (hg : ∀ x : ℝ, Z < x → c₁ * x ≤ g x ∧ g x ≤ c₂ * x) :
    (fun m : ℕ ↦ cacheFourStepPow2 g Z m) =Θ[Filter.atTop]
      (fun m : ℕ ↦ (2 ^ m : ℝ) * Real.logb Z (2 ^ m : ℝ)) := by
  have hZ1 : 1 < Z := by linarith
  have hEv : ∀ᶠ m : ℕ in Filter.atTop, Z + 1 ≤ (2 ^ m : ℝ) := eventually_le_two_pow (Z + 1)
  refine ⟨Asymptotics.IsBigO.of_bound (2 * (1 + c₂)) ?_,
    Asymptotics.IsBigO.of_bound 1 ?_⟩
  · filter_upwards [hEv] with m hm
    have hlt : Z < (2 ^ m : ℝ) := by linarith
    have hb := cacheFourStepPow2_bounds hZ hc₁ hc hg hlt
    have hpos : 0 < (2 ^ m : ℝ) * Real.logb Z (2 ^ m : ℝ) :=
      mul_pos (by positivity) (Real.logb_pos hZ1 (hZ1.trans hlt))
    rw [Real.norm_of_nonneg (hpos.le.trans hb.1), Real.norm_of_nonneg hpos.le]
    linarith [hb.2]
  · filter_upwards [hEv] with m hm
    have hlt : Z < (2 ^ m : ℝ) := by linarith
    have hb := cacheFourStepPow2_bounds hZ hc₁ hc hg hlt
    have hpos : 0 < (2 ^ m : ℝ) * Real.logb Z (2 ^ m : ℝ) :=
      mul_pos (by positivity) (Real.logb_pos hZ1 (hZ1.trans hlt))
    rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (hpos.le.trans hb.1), one_mul]
    exact hb.1

/-! ### Uniform comparison & coarsened recursion call count -/

/-- Uniform cache-miss ratio bound comparing the optimal cache-oblivious four-step recurrence
against depth-first recursive radix-$2$: for $Z \ge 2$, $0 < c_1 \le c_2$,
$c_1 x \le g(x) \le c_2 x$ for $x > Z$, and $Z^2 \le 2^m$,
$$\frac{\mathrm{cacheFourStepPow2}\; g\; Z\; m}{\mathrm{cacheRadix2}\; g\; Z\; m}
  \le \frac{4 (1 + c_2)}{c_1} \cdot \frac{1}{\log_2 Z}.$$ -/
theorem cacheFourStepPow2_div_cacheRadix2_le {g : ℝ → ℝ} {Z c₁ c₂ : ℝ}
    (hZ : 2 ≤ Z) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hg : ∀ x : ℝ, Z < x → c₁ * x ≤ g x ∧ g x ≤ c₂ * x)
    {m : ℕ} (hm : Z ^ 2 ≤ (2 ^ m : ℝ)) :
    cacheFourStepPow2 g Z m / cacheRadix2 g Z m ≤
      (4 * (1 + c₂) / c₁) * (1 / Real.logb 2 Z) := by
  have hZ1 : 1 ≤ Z := by linarith
  have hZpos : 0 < Z := by linarith
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans hc
  have h2Z : 2 * Z ≤ (2 ^ m : ℝ) := by nlinarith
  have hZlt : Z < (2 ^ m : ℝ) := by linarith
  have h4b := cacheFourStepPow2_bounds hZ hc₁.le hc hg hZlt
  have h2b := isRadix2CacheRec_bounds hZ1 hc₁ hc hg (isRadix2CacheRec_cacheRadix2 hZ1) h2Z
  have h2m_pos : (0 : ℝ) < 2 ^ m := by positivity
  have hlog2Z_ge : 1 ≤ Real.logb 2 Z := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hZ
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at this
  have hlog2Z_pos : 0 < Real.logb 2 Z := zero_lt_one.trans_le hlog2Z_ge
  have h2logZ_le_m : 2 * Real.logb 2 Z ≤ (m : ℝ) := by
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity : 0 < Z ^ 2) hm
    rw [Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    simpa using hlog
  have hlog_div_eq : Real.logb 2 ((2 ^ m : ℝ) / Z) = (m : ℝ) - Real.logb 2 Z := by
    rw [Real.logb_div h2m_pos.ne' hZpos.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hhalf_m : (m : ℝ) / 2 ≤ Real.logb 2 ((2 ^ m : ℝ) / Z) := by
    rw [hlog_div_eq]
    linarith
  have hlog_div_pos : 0 < Real.logb 2 ((2 ^ m : ℝ) / Z) := by linarith
  have hQ2_pos : 0 < cacheRadix2 g Z m :=
    lt_of_lt_of_le (by positivity) h2b.1
  rw [div_le_iff₀ hQ2_pos]
  calc cacheFourStepPow2 g Z m
      ≤ 2 * (1 + c₂) * (2 ^ m : ℝ) * Real.logb Z (2 ^ m : ℝ) := h4b.2
    _ = 2 * (1 + c₂) * (2 ^ m : ℝ) * ((m : ℝ) / Real.logb 2 Z) := by
        rw [logb_two_pow_eq_div]
    _ = (4 * (1 + c₂) / c₁) * (1 / Real.logb 2 Z) * (c₁ * (2 ^ m : ℝ) * ((m : ℝ) / 2)) := by
        field_simp [hc₁.ne', hlog2Z_pos.ne']
        ring
    _ ≤ (4 * (1 + c₂) / c₁) * (1 / Real.logb 2 Z) *
          (c₁ * (2 ^ m : ℝ) * Real.logb 2 ((2 ^ m : ℝ) / Z)) := by
        gcongr
    _ ≤ (4 * (1 + c₂) / c₁) * (1 / Real.logb 2 Z) * cacheRadix2 g Z m := by
        gcongr
        exact h2b.1

/-- Total number of recursive function calls in a binary radix-$2$ FFT recursion on input size
$2^m$ that stops at base-case size $2^{\mathrm{base}}$. -/
def recCallCount (base m : ℕ) : ℕ :=
  if m ≤ base then 1 else 1 + 2 * recCallCount base (m - 1)
termination_by m

/-- Definitional unfolding of `recCallCount`. -/
theorem recCallCount_def (base m : ℕ) :
    recCallCount base m = if m ≤ base then 1 else 1 + 2 * recCallCount base (m - 1) := by
  rw [recCallCount]

@[simp, grind =]
theorem recCallCount_of_le_base {base m : ℕ} (h : m ≤ base) : recCallCount base m = 1 := by
  rw [recCallCount_def, ite_eq_left_iff]
  intro hnot
  exact (hnot h).elim

/-- Closed-form call count for coarsened binary recursion stopping at size $2^b$: for $b \le m$,
$\mathrm{recCallCount}\; b\; m = 2 \cdot 2^{m - b} - 1$. -/
theorem recCallCount_of_le {b m : ℕ} (h : b ≤ m) :
    recCallCount b m = 2 * 2 ^ (m - b) - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    have hgt : ¬ (b + (k + 1) ≤ b) := by omega
    rw [recCallCount_def, ite_eq_right_iff.mpr fun hle ↦ (hgt hle).elim]
    have hsub : b + (k + 1) - 1 = b + k := by omega
    rw [hsub, ih]
    have hsub1 : b + k - b = k := by omega
    have hsub2 : b + (k + 1) - b = k + 1 := by omega
    rw [hsub1, hsub2, pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Uncoarsened binary recursion down to $n = 1$ ($b = 0$) makes $2 \cdot 2^m - 1$ calls. -/
theorem recCallCount_zero (m : ℕ) : recCallCount 0 m = 2 * 2 ^ m - 1 := by
  simpa using recCallCount_of_le (Nat.zero_le m)

/-- Coarsening the recursion base case from $1$ to $2^b$ reduces the call count (shifted by $1$)
by an exact factor of $2^b$. -/
theorem recCallCount_coarsening_ratio {b m : ℕ} (h : b ≤ m) :
    recCallCount 0 m + 1 = 2 ^ b * (recCallCount b m + 1) := by
  rw [recCallCount_zero, recCallCount_of_le h]
  have h1 : 1 ≤ 2 * 2 ^ m := by
    have := Nat.one_le_two_pow (n := m)
    omega
  have h2 : 1 ≤ 2 * 2 ^ (m - b) := by
    have := Nat.one_le_two_pow (n := m - b)
    omega
  rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
  calc 2 * 2 ^ m = 2 * (2 ^ b * 2 ^ (m - b)) := by rw [← pow_add, Nat.add_sub_of_le h]
    _ = 2 ^ b * (2 * 2 ^ (m - b)) := by ring

/-! ### Concrete non-vacuity witnesses (`Z = 16`, `m = 20`, `g x = x`) -/

/-- Joint intended-domain non-vacuity witness at cache size $Z = 16$, problem size $n = 2^{20}$,
and unit linear pass cost $g(x) = x$, verifying the blocked speedup ratio, radix-$2$ bounds,
continuous and discrete four-step bounds, and uniform four-step-to-radix-$2$ ratio bound. -/
theorem witness_cache_bounds_Z16_m20 :
    let Z : ℝ := 16
    let m : ℕ := 20
    let g : ℝ → ℝ := fun x ↦ x
    cacheBlocked (2 ^ m : ℝ) Z / cacheBreadthFirst (2 ^ m : ℝ) = 1 / 4 ∧
    (2 ^ m : ℝ) * 16 ≤ cacheRadix2 g Z m ∧
    cacheRadix2 g Z m ≤ 3 * (2 ^ m : ℝ) * 16 ∧
    (2 ^ m : ℝ) * 5 ≤ cacheFourStepCont g Z (2 ^ m : ℝ) ∧
    cacheFourStepCont g Z (2 ^ m : ℝ) ≤ 4 * (2 ^ m : ℝ) * 5 ∧
    (2 ^ m : ℝ) * 5 ≤ cacheFourStepPow2 g Z m ∧
    cacheFourStepPow2 g Z m ≤ 4 * (2 ^ m : ℝ) * 5 ∧
    cacheFourStepPow2 g Z m / cacheRadix2 g Z m ≤ 2 := by
  dsimp only
  have hZ16_2 : (2 : ℝ) ≤ 16 := by norm_num
  have hZ16_1 : (1 : ℝ) < 16 := by norm_num
  have hZ16_1le : (1 : ℝ) ≤ 16 := by norm_num
  have hlog2_16 : Real.logb 2 16 = 4 := by
    have h16 : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
    rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have hlog16_20 : Real.logb 16 (2 ^ (20 : ℕ) : ℝ) = 5 := by
    rw [logb_two_pow_eq_div, hlog2_16]
    norm_num
  have hlog2_div : Real.logb 2 ((2 ^ (20 : ℕ) : ℝ) / 16) = 16 := by
    rw [Real.logb_div (by positivity) (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), hlog2_16]
    norm_num
  have hg : ∀ x : ℝ, (16 : ℝ) < x → 1 * x ≤ x ∧ x ≤ 1 * x := fun x _ ↦ by constructor <;> linarith
  have h1 := cacheBlocked_div_cacheBreadthFirst (n := (2 ^ (20 : ℕ) : ℝ)) (Z := 16)
    hZ16_1 (by norm_num)
  rw [hlog2_16] at h1
  have h2 := isRadix2CacheRec_bounds hZ16_1le zero_lt_one le_rfl hg
    (isRadix2CacheRec_cacheRadix2 hZ16_1le) (m := 20) (by norm_num)
  rw [hlog2_div] at h2
  have h3 := isFourStepCacheRec_bounds hZ16_1 zero_le_one le_rfl hg
    (isFourStepCacheRec_cacheFourStepCont hZ16_1) (n := (2 ^ (20 : ℕ) : ℝ)) (by norm_num)
  rw [hlog16_20] at h3
  have h4 := cacheFourStepPow2_bounds hZ16_2 zero_le_one le_rfl hg (m := 20) (by norm_num)
  rw [hlog16_20] at h4
  have h5 := cacheFourStepPow2_div_cacheRadix2_le hZ16_2 zero_lt_one le_rfl hg
    (m := 20) (by norm_num)
  rw [hlog2_16] at h5
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Concrete coarsened-recursion call counts at $n = 2^{20}$: uncoarsened recursion ($b = 0$)
makes $2\,097\,151$ calls whereas stopping at base case $n = 32 = 2^5$ makes $65\,535$ calls. -/
theorem witness_recCallCount_m20 :
    recCallCount 0 20 = 2097151 ∧ recCallCount 5 20 = 65535 := by
  rw [recCallCount_zero, recCallCount_of_le (by norm_num : 5 ≤ 20)]
  norm_num

end Papers.arxiv_2602_23525.Cache

end
