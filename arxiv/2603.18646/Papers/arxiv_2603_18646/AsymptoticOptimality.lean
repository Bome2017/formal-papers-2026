module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Constructing orientable and negative orientable sequences with asymptotically optimal
   period", arXiv:2603.18646, https://arxiv.org/abs/2603.18646. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2603_18646.CircuitEnumeration
public import Papers.arxiv_2603_18646.Examples
public import Papers.arxiv_2603_18646.LempelLift

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructing Orientable and Negative Orientable Sequences with Asymptotically Optimal Period

This module formalizes Section 5 of Chris J. Mitchell and Peter R. Wild, *"Constructing orientable
and negative orientable sequences with asymptotically optimal period"* (`arXiv:2603.18646v2`), under
standard Lean axioms: existence and lower bounds for negative orientable sequences from
`X_k(n - 1)`, Lempel-lift construction and lower bounds for orientable sequences from
`D^{-1}(X_k(n - 1))`, prime tightness and strict-inequality witnesses, and asymptotic optimality
of both constructions with respect to both order `n` and alphabet size `k`.

## Main declarations

- `exists_nos_of_isEnlargedEdgeSet`, `exists_nos_enlargedEdgeSet`:
  existence of `\mathcal{NOS}_k(n)` sequences of period `|X_k(n - 1)| ≥ s_k(n - 1)`.
- `sBound_pos`, `quarter_pow_le_sBound`:
  positivity and uniform `k^n / 4 ≤ s_k(n - 1)` bound for `n ≥ 3`, `k ≥ 3`.
- `tendsto_sBound_div_maxNOSPeriod_nhds_one_n`, `tendsto_sBound_div_maxNOSPeriod_nhds_one_k`,
  `tendsto_enlargedEdgeSet_div_maxNOSPeriod_nhds_one_n`,
  `tendsto_enlargedEdgeSet_div_maxNOSPeriod_nhds_one_k`:
  asymptotic optimality of `s_k(n - 1) / \ell(n, k) → 1` and `|X_k(n - 1)| / \ell(n, k) → 1`.
- `lempelPreimage_enlargedEdgeSet_props`, `isEulerianDigraph_lempelPreimage_enlargedEdgeSet`:
  Corollary 5.4 and Lemma 5.5 for `D^{-1}(X_k(n - 1))`.
- `exists_os_of_isEnlargedEdgeSet`, `exists_os_enlargedEdgeSet`,
  `exists_os_prime_tightness`:
  `\mathcal{OS}_k(n + 1)` sequences of period `k |X_k(n - 1)| ≥ k s_k(n - 1)`, with equality
  when `n` is prime.
- `erratum_theorem_new_OS_lower_bounds_literal_and_strictness`:
  counterexamples for `(n, k) = (3, 3)` (`maxOSPeriod 4 3 = 30 < 3 * 11 = 33`) and strict excess
  at `(4, 3)`, `(6, 3)`, and `(4, 4)`.
- `tendsto_mul_sBound_div_maxOSPeriod_nhds_one_n`, `tendsto_mul_sBound_div_maxOSPeriod_nhds_one_k`,
  `tendsto_mul_enlargedEdgeSet_div_maxOSPeriod_nhds_one_n`,
  `tendsto_mul_enlargedEdgeSet_div_maxOSPeriod_nhds_one_k`:
  asymptotic optimality of `k s_k(n - 1) / \lambda(n + 1, k) → 1` and
  `k |X_k(n - 1)| / \lambda(n + 1, k) → 1`.

## Source correspondence

Corresponds to `Adding_tuples_260814_w_bbl.tex`
(`arXiv:2603.18646v2`):
- Lines 1259–1265 — `exists_nos_of_isEnlargedEdgeSet`, `exists_nos_enlargedEdgeSet`.
- Lines 1294–1335 (Theorem 5.2) — `tendsto_sBound_div_maxNOSPeriod_nhds_one_n`,
  `tendsto_sBound_div_maxNOSPeriod_nhds_one_k`.
- Lines 1367–1370 (Corollary 5.4) —
  `lempelPreimage_enlargedEdgeSet_props`.
- Lines 1374–1389 (Lemma 5.5) —
  `isEulerianDigraph_lempelPreimage_enlargedEdgeSet`.
- Lines 1395–1398, 1426–1431 (Theorem 5.6) —
  `exists_os_of_isEnlargedEdgeSet`, `exists_os_enlargedEdgeSet`, `exists_os_prime_tightness`.
- Lines 1456–1496 (Theorem 5.8) — `tendsto_mul_sBound_div_maxOSPeriod_nhds_one_n`,
  `tendsto_mul_sBound_div_maxOSPeriod_nhds_one_k`.

## Formalization Notes

See `README.md#formalization-notes` for `Adding_tuples_260814_w_bbl.tex:1182` (sign typo `- 1`
vs `+ 1`, inherited in lines 1309–1311 and 1470–1472) and `Adding_tuples_260814_w_bbl.tex:1395–1398`
(omitted "at least" in Theorem 5.6).
-/

public section

namespace Papers.arxiv_2603_18646

open Filter Topology

/-! ### Quantitative estimates on `sBound k n` for `n ≥ 3`, `k ≥ 3` -/

section QuantitativeBounds

private lemma pow_two_mul_add_one_bound {r : ℕ} (hr : 1 ≤ r) :
    2 * r + 1 ≤ 3 ^ r := by
  induction r with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · norm_num
    · have ih' := ih (Nat.one_le_iff_ne_zero.mpr hm0)
      calc
        2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        _ ≤ 3 ^ m + 2 * 3 ^ m := by have : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by omega); omega
        _ = 3 ^ (m + 1) := by ring

private lemma two_mul_two_mul_add_one_bound {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (hk : 4 ≤ k) :
    2 * (2 * r + 1) ≤ k ^ r := by
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m < 2
    · have hm1 : m = 1 := by omega
      subst hm1
      rw [show (1 : ℕ) + 1 = 2 by rfl]
      have h16 : 16 ≤ k ^ 2 := by nlinarith
      omega
    · have ih' := ih (by omega)
      have hkm : 1 ≤ k ^ m := Nat.one_le_pow _ _ (by omega)
      calc
        2 * (2 * (m + 1) + 1) = 2 * (2 * m + 1) + 4 := by omega
        _ ≤ k ^ m + 3 * k ^ m := by omega
        _ = 4 * k ^ m := by ring
        _ ≤ k * k ^ m := Nat.mul_le_mul_right _ hk
        _ = k ^ (m + 1) := by rw [pow_succ']

private lemma eight_mul_add_two_le_three_pow_succ {r : ℕ} (hr : 2 ≤ r) :
    8 * r + 2 ≤ 3 ^ (r + 1) := by
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m < 2
    · have hm1 : m = 1 := by omega
      subst hm1
      norm_num
    · have ih' := ih (by omega)
      have h3 : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      calc
        8 * (m + 1) + 2 = (8 * m + 2) + 8 := by omega
        _ ≤ 3 ^ (m + 1) + 2 * 3 ^ (m + 1) := by omega
        _ = 3 ^ (m + 1 + 1) := by rw [pow_succ']; ring

private lemma four_mul_add_two_le_pow {r k : ℕ} (hr : 2 ≤ r) (hk : 4 ≤ k) :
    4 * r + 2 ≤ k ^ r := by
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m < 2
    · have hm1 : m = 1 := by omega
      subst hm1
      rw [show (1 : ℕ) + 1 = 2 by rfl]
      nlinarith
    · have ih' := ih (by omega)
      have hkm : 1 ≤ k ^ m := Nat.one_le_pow _ _ (by omega)
      calc
        4 * (m + 1) + 2 = (4 * m + 2) + 4 := by omega
        _ ≤ k ^ m + 3 * k ^ m := by omega
        _ = 4 * k ^ m := by ring
        _ ≤ k * k ^ m := Nat.mul_le_mul_right _ hk
        _ = k ^ (m + 1) := by rw [pow_succ']

private lemma two_mul_nat_le_four_mul_pow_two_half (n : ℕ) :
    n ≤ 2 * 2 ^ ((n + 1) / 2) := by
  have hle : ∀ m : ℕ, m ≤ 2 ^ m := fun m ↦ by
    induction m with
    | zero => norm_num
    | succ m ih =>
      have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ']
      omega
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hdiv : (r + r + 1) / 2 = r := by omega
    rw [hdiv]
    have := hle r
    omega
  · have hdiv : (2 * r + 1 + 1) / 2 = r + 1 := by omega
    rw [hdiv, pow_succ']
    have := hle r
    have : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
    omega

private lemma sBound_even_estimate {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    (k : ℤ) ^ (2 * r) -
        (r : ℤ) * (k : ℤ) ^ (r - 1) * ((parityFactor k : ℤ) ^ 2 + (k : ℤ)) ≤
      2 * sBound k (2 * r) + 1 ∧
    (r : ℤ) * (k : ℤ) ^ (r - 1) * ((parityFactor k : ℤ) ^ 2 + (k : ℤ)) ≤
      2 * (((2 * r : ℕ) : ℤ) * (k : ℤ) ^ r) := by
  set n := 2 * r
  have hn4 : 4 ≤ n := by omega
  obtain ⟨hm_odd, t, hn_eq⟩ := exists_pow_two_mul_oddPart (by omega : 0 < n)
  set m := oddPart n
  have hn_even : Even n := ⟨r, by omega⟩
  have ht_pos : 0 < t := by
    by_contra ht0
    have ht_eq : t = 0 := by omega
    rw [ht_eq, pow_zero, one_mul] at hn_eq
    rw [hn_eq] at hn_even
    exact (Nat.not_odd_iff_even.mpr hn_even) hm_odd
  have hs := sBound_of_even (by omega : 2 ≤ k) hn4 ht_pos hm_odd hn_eq
  have hdiv_nm2 : (n - 2) / 2 = r - 1 := by omega
  have hm_le_n : m ≤ n := by
    have hm_pos : 0 < m := hm_odd.pos
    have ht1 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hm1 : 1 ≤ m := hm_odd.pos
  have hkm : (1 : ℤ) ≤ (k : ℤ) ^ ((m - 1) / 2) := by
    have : 1 ≤ k ^ ((m - 1) / 2) := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hd_pos : 1 ≤ parityFactor k := parityFactor_pos k
  have hd_le : parityFactor k ≤ 2 := parityFactor_le_two k
  have hextra : 0 ≤ (n : ℤ) * (parityFactor k : ℤ) * (k : ℤ) ^ ((m - 1) / 2) -
      (m : ℤ) * (parityFactor k : ℤ) * ((k : ℤ) ^ ((m - 1) / 2) - 1) -
      (parityFactor k : ℤ) := by
    have hfact : (n : ℤ) * (parityFactor k : ℤ) * (k : ℤ) ^ ((m - 1) / 2) -
        (m : ℤ) * (parityFactor k : ℤ) * ((k : ℤ) ^ ((m - 1) / 2) - 1) -
        (parityFactor k : ℤ) =
        ((n : ℤ) - (m : ℤ)) * (parityFactor k : ℤ) * (k : ℤ) ^ ((m - 1) / 2) +
          ((m : ℤ) - 1) * (parityFactor k : ℤ) := by ring
    rw [hfact]
    have h1 : 0 ≤ ((n : ℤ) - (m : ℤ)) * (parityFactor k : ℤ) * (k : ℤ) ^ ((m - 1) / 2) := by
      have hnm : (0 : ℤ) ≤ (n : ℤ) - (m : ℤ) := by omega
      have hd_z : (0 : ℤ) ≤ parityFactor k := by omega
      have hkm_z : (0 : ℤ) ≤ (k : ℤ) ^ ((m - 1) / 2) := by linarith
      positivity
    have h2 : 0 ≤ ((m : ℤ) - 1) * (parityFactor k : ℤ) := by nlinarith
    linarith
  have hmul_eq : (n : ℤ) * (k : ℤ) ^ ((n - 2) / 2) * ((parityFactor k : ℤ) ^ 2 + (k : ℤ)) / 2 =
      (r : ℤ) * (k : ℤ) ^ (r - 1) * ((parityFactor k : ℤ) ^ 2 + (k : ℤ)) := by
    rw [hdiv_nm2]
    have hn_z : (n : ℤ) = 2 * (r : ℤ) := by omega
    rw [hn_z]
    have : (2 * (r : ℤ)) * (k : ℤ) ^ (r - 1) * ((parityFactor k : ℤ) ^ 2 + (k : ℤ)) =
        2 * ((r : ℤ) * (k : ℤ) ^ (r - 1) * ((parityFactor k : ℤ) ^ 2 + (k : ℤ))) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by omega)]
  have hsub : (k : ℤ) ^ n -
      (r : ℤ) * (k : ℤ) ^ (r - 1) * ((parityFactor k : ℤ) ^ 2 + (k : ℤ)) ≤
      2 * sBound k n + 1 := by
    rw [hs, hmul_eq]
    omega
  have hdk : (parityFactor k : ℤ) ^ 2 + (k : ℤ) ≤ 4 * (k : ℤ) := by nlinarith
  have hk_nn : (0 : ℤ) ≤ (r : ℤ) * (k : ℤ) ^ (r - 1) := by positivity
  have hpow_r : (k : ℤ) ^ r = (k : ℤ) ^ (r - 1) * (k : ℤ) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  have hdk_le : (r : ℤ) * (k : ℤ) ^ (r - 1) * ((parityFactor k : ℤ) ^ 2 + (k : ℤ)) ≤
      2 * ((n : ℤ) * (k : ℤ) ^ r) := by
    calc
      (r : ℤ) * (k : ℤ) ^ (r - 1) * ((parityFactor k : ℤ) ^ 2 + (k : ℤ))
          ≤ (r : ℤ) * (k : ℤ) ^ (r - 1) * (4 * (k : ℤ)) := mul_le_mul_of_nonneg_left hdk hk_nn
      _ = 4 * (r : ℤ) * ((k : ℤ) ^ (r - 1) * (k : ℤ)) := by ring
      _ = 2 * ((n : ℤ) * (k : ℤ) ^ r) := by rw [← hpow_r]; dsimp [n]; ring
  exact ⟨hsub, hdk_le⟩

/-- For all `k ≥ 3` and `n ≥ 3`, `4 * sBound k n ≥ k ^ n` (in particular, `sBound k n > 0`). -/
theorem quarter_pow_le_sBound {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n) :
    (k : ℤ) ^ n ≤ 4 * sBound k n := by
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · obtain ⟨r, hr_eq⟩ := hn_even
    have hn_2r : n = 2 * r := by omega
    have hr2 : 2 ≤ r := by omega
    subst hn_2r
    obtain ⟨hsub, _⟩ := sBound_even_estimate hk hr2
    have hbound : 2 * ((r : ℤ) * (k : ℤ) ^ (r - 1) * ((parityFactor k : ℤ) ^ 2 + (k : ℤ))) + 2 ≤
        (k : ℤ) ^ (2 * r) := by
      have hk_pow_split : k ^ (2 * r) = k ^ (r + 1) * k ^ (r - 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hcore : 2 * (r * (parityFactor k ^ 2 + k)) + 2 ≤ k ^ (r + 1) := by
        by_cases hk3 : k = 3
        · subst hk3
          have hd1 : parityFactor 3 = 1 := parityFactor_of_odd ⟨1, by omega⟩
          rw [hd1]
          have h8 := eight_mul_add_two_le_three_pow_succ hr2
          omega
        · have hk4 : 4 ≤ k := by omega
          have hdk : parityFactor k ^ 2 + k ≤ 2 * k := by
            have hd_le : parityFactor k ≤ 2 := parityFactor_le_two k
            have hsq : parityFactor k ^ 2 ≤ 4 := by nlinarith
            omega
          have h4 := four_mul_add_two_le_pow hr2 hk4
          calc
            2 * (r * (parityFactor k ^ 2 + k)) + 2 ≤ 2 * (r * (2 * k)) + 2 * k := by
              have : 2 ≤ 2 * k := by omega
              gcongr
            _ = (4 * r + 2) * k := by ring
            _ ≤ k ^ r * k := Nat.mul_le_mul_right k h4
            _ = k ^ (r + 1) := by rw [pow_succ]
      have hkr1 : 1 ≤ k ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
      have hcore_mul : 2 * (r * k ^ (r - 1) * (parityFactor k ^ 2 + k)) + 2 ≤ k ^ (2 * r) := by
        rw [hk_pow_split]
        calc
          2 * (r * k ^ (r - 1) * (parityFactor k ^ 2 + k)) + 2
              ≤ 2 * (r * (parityFactor k ^ 2 + k)) * k ^ (r - 1) + 2 * k ^ (r - 1) := by
                have h22 : 2 ≤ 2 * k ^ (r - 1) := by omega
                linarith [show 2 * (r * k ^ (r - 1) * (parityFactor k ^ 2 + k)) =
                  2 * (r * (parityFactor k ^ 2 + k)) * k ^ (r - 1) by ring]
          _ = (2 * (r * (parityFactor k ^ 2 + k)) + 2) * k ^ (r - 1) := by ring
          _ ≤ k ^ (r + 1) * k ^ (r - 1) := Nat.mul_le_mul_right _ hcore
      exact_mod_cast hcore_mul
    omega
  · have hs := sBound_of_odd (by omega : 2 ≤ k) hn_odd
    obtain ⟨r, hr_eq⟩ := hn_odd
    have hr1 : 1 ≤ r := by omega
    have hdiv : (n - 1) / 2 = r := by omega
    rw [hdiv] at hs
    have hd_pos : 1 ≤ parityFactor k := parityFactor_pos k
    have hd_le : parityFactor k ≤ 2 := parityFactor_le_two k
    have hk_pow : 1 ≤ k ^ r := Nat.one_le_pow _ _ (by omega)
    have herr_le : parityFactor k * (n * (k ^ r - 1) + 1) + 1 ≤ parityFactor k * n * k ^ r := by
      have : n * (k ^ r - 1) + 1 + 1 ≤ n * k ^ r := by
        have hmul : n * (k ^ r - 1) = n * k ^ r - n := Nat.mul_sub_one n (k ^ r)
        have hn1 : 1 ≤ n := by omega
        have hnkr : n ≤ n * k ^ r := Nat.le_mul_of_pos_right n hk_pow
        omega
      calc
        parityFactor k * (n * (k ^ r - 1) + 1) + 1
            ≤ parityFactor k * (n * (k ^ r - 1) + 1 + 1) := by nlinarith
        _ ≤ parityFactor k * (n * k ^ r) := Nat.mul_le_mul_left _ this
        _ = parityFactor k * n * k ^ r := by ring
    have hcore : 2 * (parityFactor k * n) ≤ k ^ (r + 1) := by
      by_cases hk3 : k = 3
      · subst hk3
        have hd1 : parityFactor 3 = 1 := parityFactor_of_odd ⟨1, by omega⟩
        rw [hd1, one_mul, hr_eq]
        have h3r : 2 * r + 1 ≤ 3 ^ r := pow_two_mul_add_one_bound hr1
        calc
          2 * (2 * r + 1) ≤ 2 * 3 ^ r := by omega
          _ ≤ 3 * 3 ^ r := by omega
          _ = 3 ^ (r + 1) := by rw [pow_succ']
      · have hk4 : 4 ≤ k := by omega
        by_cases hr_lt : r < 2
        · have hr1_eq : r = 1 := by omega
          subst hr1_eq
          have hn3 : n = 3 := by omega
          subst hn3
          rw [pow_two]
          have h12 : 12 ≤ 3 * k := by omega
          nlinarith
        · have h22 := two_mul_two_mul_add_one_bound (by omega : 2 ≤ r) hk4
          have h44 : 2 * (parityFactor k * n) ≤ 2 * (2 * (2 * r + 1)) := by
            rw [hr_eq]
            nlinarith
          have hkk : 2 * k ^ r ≤ k ^ (r + 1) := by
            rw [pow_succ']
            nlinarith
          omega
    have hk_pow_split : k ^ n = k ^ (r + 1) * k ^ r := by
      rw [← pow_add]
      congr 1
      omega
    have hbound_nat : 2 * (parityFactor k * (n * (k ^ r - 1) + 1)) + 2 ≤ k ^ n := by
      calc
        2 * (parityFactor k * (n * (k ^ r - 1) + 1)) + 2
            = 2 * (parityFactor k * (n * (k ^ r - 1) + 1) + 1) := by ring
        _ ≤ 2 * (parityFactor k * n * k ^ r) := Nat.mul_le_mul_left 2 herr_le
        _ = 2 * (parityFactor k * n) * k ^ r := by ring
        _ ≤ k ^ (r + 1) * k ^ r := Nat.mul_le_mul_right _ hcore
        _ = k ^ n := hk_pow_split.symm
    have hbound_z : 2 * ((parityFactor k : ℤ) * ((n : ℤ) * ((k : ℤ) ^ r - 1) + 1)) + 2 ≤
        (k : ℤ) ^ n := by
      have hcast : ((k ^ r - 1 : ℕ) : ℤ) = (k : ℤ) ^ r - 1 := by
        rw [Nat.cast_sub hk_pow]
        push_cast
        rfl
      have := Int.ofNat_le.mpr hbound_nat
      push_cast [hcast] at this
      exact this
    rw [hs]
    omega

/-- For all `k ≥ 3` and `n ≥ 3`, `sBound k n > 0`. -/
theorem sBound_pos {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n) : 0 < sBound k n := by
  have h1 := quarter_pow_le_sBound hk hn
  have hpow : (0 : ℤ) < (k : ℤ) ^ n := by positivity
  omega

end QuantitativeBounds

/-! ### Section 5.1: Negative orientable sequences from `X_k(n - 1)` -/

section NegativeOrientableSequences

/-- Constructing a negative orientable sequence `\mathcal{NOS}_k(n)` of period `|X|` from any
valid enlarged edge set `X` (`arXiv:2603.18646v2`, `Adding_tuples_260814_w_bbl.tex:1259–1265`). -/
theorem exists_nos_of_isEnlargedEdgeSet {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n)
    {X : Set (Fin n → ZMod k)} (hX : IsEnlargedEdgeSet k n X) :
    (∃ S : ℕ → ZMod k, IsNegativeOrientableSequence k n S ∧ Dynamics.seqMinimalPeriod S = X.ncard) ∧
      sBound k n ≤ (X.ncard : ℤ) ∧
      (X.ncard : ℤ) ≤ (maxNOSPeriod n k : ℤ) ∧
      sBound k n ≤ (maxNOSPeriod n k : ℤ) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨hm_odd, t, hn_eq⟩ := exists_pow_two_mul_oddPart (by omega : 0 < n)
  have heul := isEulerianDigraph_of_isEnlargedEdgeSet hk hn hX
  have hanti := isAntinegasymmetricSet_of_isEnlargedEdgeSet (by omega : 2 ≤ k) hX
  have hne := nonempty_of_isEnlargedEdgeSet hk (by omega : 1 ≤ n) hX
  obtain ⟨hseq, hle_max⟩ := exists_nos_of_isEulerianDigraph (by omega : 2 ≤ k) (by omega : 2 ≤ n)
    hne heul hanti
  have hs := (le_max_right _ (sBound k n)).trans
    (sBound_le_ncard_of_isEnlargedEdgeSet (by omega : 2 ≤ k) hm_odd hn_eq hX)
  have hle_z : (X.ncard : ℤ) ≤ (maxNOSPeriod n k : ℤ) := Int.ofNat_le.mpr hle_max
  exact ⟨hseq, hs, hle_z, hs.trans hle_z⟩

/-- Specialization of `exists_nos_of_isEnlargedEdgeSet` to the canonical `enlargedEdgeSet k n`. -/
theorem exists_nos_enlargedEdgeSet {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n) :
    (∃ S : ℕ → ZMod k, IsNegativeOrientableSequence k n S ∧
      Dynamics.seqMinimalPeriod S = (enlargedEdgeSet k n).ncard) ∧
      sBound k n ≤ ((enlargedEdgeSet k n).ncard : ℤ) ∧
      ((enlargedEdgeSet k n).ncard : ℤ) ≤ (maxNOSPeriod n k : ℤ) ∧
      sBound k n ≤ (maxNOSPeriod n k : ℤ) :=
  exists_nos_of_isEnlargedEdgeSet hk hn (isEnlargedEdgeSet_enlargedEdgeSet (by omega))

/-- For all `k ≥ 3` and `n ≥ 3`, `maxNOSPeriod n k - sBound k n ≤ n * k ^ (n / 2)`. -/
theorem maxNOSPeriod_sub_sBound_le {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n) :
    (maxNOSPeriod n k : ℤ) - sBound k n ≤ (n : ℤ) * (k : ℤ) ^ (n / 2) := by
  have hbound : (maxNOSPeriod n k : ℤ) ≤
      if Odd n then ((k : ℤ) ^ n - (parityFactor k : ℤ) * (k : ℤ) ^ ((n - 1) / 2)) / 2
      else ((k : ℤ) ^ n - (k : ℤ) ^ (n / 2)) / 2 := by
    have hnat := maxNOSPeriod_le_simple_bound (n := n) (k := k) (by omega)
    split_ifs with hodd
    · simp only [hodd, ↓reduceIte] at hnat
      have hk_pow : parityFactor k * k ^ ((n - 1) / 2) ≤ k ^ n := by
        obtain ⟨r, hr⟩ := hodd
        have hdiv : (n - 1) / 2 = r := by omega
        rw [hdiv]
        have hd_le : parityFactor k ≤ 2 := parityFactor_le_two k
        have hkr : 1 ≤ k ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
        have hk_split : k ^ n = k ^ (r + 1) * k ^ r := by rw [← pow_add]; congr 1; omega
        rw [hk_split]
        have h2k : 2 ≤ k ^ (r + 1) := by
          have : k ≤ k ^ (r + 1) := Nat.le_self_pow (by omega) k
          omega
        exact Nat.mul_le_mul_right _ (hd_le.trans h2k)
      have hz := Int.ofNat_le.mpr hnat
      rw [Int.natCast_ediv, Nat.cast_sub hk_pow] at hz
      push_cast at hz ⊢
      exact hz
    · simp only [hodd, ↓reduceIte] at hnat
      have hk_pow : k ^ (n / 2) ≤ k ^ n := Nat.pow_le_pow_right (by omega) (Nat.div_le_self n 2)
      have hz := Int.ofNat_le.mpr hnat
      rw [Int.natCast_ediv, Nat.cast_sub hk_pow] at hz
      push_cast at hz ⊢
      exact hz
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · obtain ⟨r, hr_eq⟩ := hn_even
    have hn_2r : n = 2 * r := by omega
    have hr2 : 2 ≤ r := by omega
    have hnot_odd : ¬ Odd (2 * r) := by
      intro h
      obtain ⟨s, hs⟩ := h
      omega
    subst hn_2r
    simp only [hnot_odd, ↓reduceIte] at hbound
    have hdiv_n2 : (2 * r) / 2 = r := by omega
    rw [hdiv_n2] at hbound ⊢
    obtain ⟨hsub, hdk_le⟩ := sBound_even_estimate hk hr2
    have hb_le : ((k : ℤ) ^ (2 * r) - (k : ℤ) ^ r) / 2 ≤ ((k : ℤ) ^ (2 * r)) / 2 :=
      Int.ediv_le_ediv (by omega) (by linarith [show (0 : ℤ) ≤ (k : ℤ) ^ r by positivity])
    omega
  · simp only [hn_odd, ↓reduceIte] at hbound
    have hs := sBound_of_odd (by omega : 2 ≤ k) hn_odd
    obtain ⟨r, hr_eq⟩ := hn_odd
    have hdiv1 : (n - 1) / 2 = r := by omega
    have hdiv2 : n / 2 = r := by omega
    rw [hdiv1] at hbound hs
    have hd_pos : 1 ≤ parityFactor k := parityFactor_pos k
    have hd_le : parityFactor k ≤ 2 := parityFactor_le_two k
    have hkr_pos : 1 ≤ k ^ r := Nat.one_le_pow _ _ (by omega)
    have hterm : (parityFactor k : ℤ) * ((n : ℤ) * ((k : ℤ) ^ r - 1) + 1) ≤
        2 * ((n : ℤ) * (k : ℤ) ^ r) := by
      have h1 : (n : ℤ) * ((k : ℤ) ^ r - 1) + 1 ≤ (n : ℤ) * (k : ℤ) ^ r := by nlinarith
      have h2 : (parityFactor k : ℤ) * ((n : ℤ) * ((k : ℤ) ^ r - 1) + 1) ≤
          (parityFactor k : ℤ) * ((n : ℤ) * (k : ℤ) ^ r) :=
        mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 : (parityFactor k : ℤ) * ((n : ℤ) * (k : ℤ) ^ r) ≤
          2 * ((n : ℤ) * (k : ℤ) ^ r) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd_le) (by positivity)
      linarith
    have hb_le : ((k : ℤ) ^ n - (parityFactor k : ℤ) * (k : ℤ) ^ r) / 2 ≤ ((k : ℤ) ^ n) / 2 :=
      Int.ediv_le_ediv (by omega) (by
        have : (0 : ℤ) ≤ (parityFactor k : ℤ) * (k : ℤ) ^ r := by positivity
        linarith)
    rw [hdiv2, hs]
    omega

private lemma one_sub_sBound_div_maxNOS_le {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n)
    {M : ℤ} (hM_lo : sBound k n ≤ M) (hM_hi : M ≤ (maxNOSPeriod n k : ℤ)) :
    0 ≤ 1 - (M : ℝ) / (maxNOSPeriod n k : ℝ) ∧
      1 - (M : ℝ) / (maxNOSPeriod n k : ℝ) ≤
        4 * (n : ℝ) / (k : ℝ) ^ ((n + 1) / 2) := by
  have hs_pos_z : 0 < sBound k n := sBound_pos hk hn
  have hmax_pos_z : 0 < (maxNOSPeriod n k : ℤ) :=
    lt_of_lt_of_le hs_pos_z (exists_nos_enlargedEdgeSet hk hn).2.2.2
  have hs_pos : (0 : ℝ) < (sBound k n : ℝ) := by exact_mod_cast hs_pos_z
  have hmax_pos : (0 : ℝ) < (maxNOSPeriod n k : ℝ) := by exact_mod_cast hmax_pos_z
  have hM_le_max : (M : ℝ) ≤ (maxNOSPeriod n k : ℝ) := by exact_mod_cast hM_hi
  have hs_le_M : (sBound k n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_lo
  have hdiff_nonneg : 0 ≤ (maxNOSPeriod n k : ℝ) - (M : ℝ) := sub_nonneg.mpr hM_le_max
  have hdiff_le : (maxNOSPeriod n k : ℝ) - (M : ℝ) ≤ (n : ℝ) * (k : ℝ) ^ (n / 2) := by
    have hsub := maxNOSPeriod_sub_sBound_le hk hn
    have hsub_r : (maxNOSPeriod n k : ℝ) - (sBound k n : ℝ) ≤ (n : ℝ) * (k : ℝ) ^ (n / 2) := by
      exact_mod_cast hsub
    linarith
  have hq : (k : ℝ) ^ n / 4 ≤ (sBound k n : ℝ) := by
    have hq_z := quarter_pow_le_sBound hk hn
    have hq_r : (k : ℝ) ^ n ≤ 4 * (sBound k n : ℝ) := by exact_mod_cast hq_z
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hpow_split : (k : ℝ) ^ n = (k : ℝ) ^ ((n + 1) / 2) * (k : ℝ) ^ (n / 2) := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : 1 - (M : ℝ) / (maxNOSPeriod n k : ℝ) =
      ((maxNOSPeriod n k : ℝ) - (M : ℝ)) / (maxNOSPeriod n k : ℝ) := by
    field_simp
  rw [h1]
  refine ⟨div_nonneg hdiff_nonneg hmax_pos.le, ?_⟩
  calc
    ((maxNOSPeriod n k : ℝ) - (M : ℝ)) / (maxNOSPeriod n k : ℝ)
        ≤ ((n : ℝ) * (k : ℝ) ^ (n / 2)) / (sBound k n : ℝ) :=
          div_le_div₀ (by positivity) hdiff_le hs_pos (hs_le_M.trans hM_le_max)
    _ ≤ ((n : ℝ) * (k : ℝ) ^ (n / 2)) / ((k : ℝ) ^ n / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hq
    _ = 4 * (n : ℝ) / (k : ℝ) ^ ((n + 1) / 2) := by
          rw [hpow_split]
          have hkn2_ne : (k : ℝ) ^ (n / 2) ≠ 0 := pow_ne_zero _ hk_pos.ne'
          field_simp [hkn2_ne]

/-- Asymptotic optimality of `s_k(n - 1) / \ell(n, k) → 1` as `n → ∞` for fixed `k ≥ 3`
(Theorem 5.2, `Adding_tuples_260814_w_bbl.tex:1294–1300`). -/
theorem tendsto_sBound_div_maxNOSPeriod_nhds_one_n {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ ↦ (sBound k n : ℝ) / (maxNOSPeriod n k : ℝ)) atTop (𝓝 1) := by
  have hlim_err : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) / (k : ℝ) ^ ((n + 1) / 2)) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun n : ℕ ↦ (n + 1) / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
    have hpow : Tendsto (fun n : ℕ ↦ 8 * ((2 : ℝ) / 3) ^ ((n + 1) / 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ) / 3 < 1)).comp
          hhalf)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun n ↦ by positivity)
      fun n ↦ ?_
    have hn_le : (n : ℝ) ≤ 2 * (2 : ℝ) ^ ((n + 1) / 2) := by
      exact_mod_cast two_mul_nat_le_four_mul_pow_two_half n
    have hk_ge : (3 : ℝ) ^ ((n + 1) / 2) ≤ (k : ℝ) ^ ((n + 1) / 2) := by
      gcongr; exact_mod_cast hk
    have hdiv_le : 4 * (n : ℝ) / (k : ℝ) ^ ((n + 1) / 2) ≤
        4 * (2 * (2 : ℝ) ^ ((n + 1) / 2)) / (3 : ℝ) ^ ((n + 1) / 2) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hk_ge
    refine hdiv_le.trans_eq ?_
    rw [div_pow]
    ring
  have hdiff : Tendsto (fun n : ℕ ↦ 1 - (sBound k n : ℝ) / (maxNOSPeriod n k : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_err ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn
      exact (one_sub_sBound_div_maxNOS_le hk hn le_rfl
        (exists_nos_enlargedEdgeSet hk hn).2.2.2).1
    · filter_upwards [eventually_ge_atTop 3] with n hn
      exact (one_sub_sBound_div_maxNOS_le hk hn le_rfl
        (exists_nos_enlargedEdgeSet hk hn).2.2.2).2
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff

/-- Asymptotic optimality of `s_k(n - 1) / \ell(n, k) → 1` as `k → ∞` for fixed `n ≥ 3`
(Theorem 5.2, `Adding_tuples_260814_w_bbl.tex:1294–1300`). -/
theorem tendsto_sBound_div_maxNOSPeriod_nhds_one_k {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun k : ℕ ↦ (sBound k n : ℝ) / (maxNOSPeriod n k : ℝ)) atTop (𝓝 1) := by
  have hlim_err : Tendsto (fun k : ℕ ↦ 4 * (n : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (4 * (n : ℝ))
  have hdiff : Tendsto (fun k : ℕ ↦ 1 - (sBound k n : ℝ) / (maxNOSPeriod n k : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_err ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with k hk
      exact (one_sub_sBound_div_maxNOS_le hk hn le_rfl
        (exists_nos_enlargedEdgeSet hk hn).2.2.2).1
    · filter_upwards [eventually_ge_atTop 3] with k hk
      have h1 := (one_sub_sBound_div_maxNOS_le hk hn le_rfl
        (exists_nos_enlargedEdgeSet hk hn).2.2.2).2
      have hk_pow : (k : ℝ) ≤ (k : ℝ) ^ ((n + 1) / 2) := by
        have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        calc
          (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (k : ℝ) ^ ((n + 1) / 2) := pow_le_pow_right₀ hk_one (by omega)
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hk_pow)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff

/-- Asymptotic optimality of `|X_k(n - 1)| / \ell(n, k) → 1` as `n → ∞` for fixed `k ≥ 3`. -/
theorem tendsto_enlargedEdgeSet_div_maxNOSPeriod_nhds_one_n {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((enlargedEdgeSet k n).ncard : ℝ) / (maxNOSPeriod n k : ℝ))
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_sBound_div_maxNOSPeriod_nhds_one_n hk) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have h := exists_nos_enlargedEdgeSet hk hn
    have hmax_pos : (0 : ℝ) < (maxNOSPeriod n k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (sBound_pos hk hn) h.2.2.2
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.2.1) hmax_pos.le
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have h := exists_nos_enlargedEdgeSet hk hn
    have hmax_pos : (0 : ℝ) < (maxNOSPeriod n k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (sBound_pos hk hn) h.2.2.2
    exact (div_le_one hmax_pos).mpr (by exact_mod_cast h.2.2.1)

/-- Asymptotic optimality of `|X_k(n - 1)| / \ell(n, k) → 1` as `k → ∞` for fixed `n ≥ 3`. -/
theorem tendsto_enlargedEdgeSet_div_maxNOSPeriod_nhds_one_k {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun k : ℕ ↦ ((enlargedEdgeSet k n).ncard : ℝ) / (maxNOSPeriod n k : ℝ))
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_sBound_div_maxNOSPeriod_nhds_one_k hn) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with k hk
    have h := exists_nos_enlargedEdgeSet hk hn
    have hmax_pos : (0 : ℝ) < (maxNOSPeriod n k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (sBound_pos hk hn) h.2.2.2
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.2.1) hmax_pos.le
  · filter_upwards [eventually_ge_atTop 3] with k hk
    have h := exists_nos_enlargedEdgeSet hk hn
    have hmax_pos : (0 : ℝ) < (maxNOSPeriod n k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (sBound_pos hk hn) h.2.2.2
    exact (div_le_one hmax_pos).mpr (by exact_mod_cast h.2.2.1)

end NegativeOrientableSequences

/-! ### Section 5.2: Orientable sequences from `D^{-1}(X_k(n - 1))` -/

section OrientableSequences

private lemma lowerPseudoweightEdges_subset_of_isEnlargedEdgeSet {k n : ℕ}
    {X : Set (Fin n → ZMod k)} (hX : IsEnlargedEdgeSet k n X) :
    lowerPseudoweightEdges k n ⊆ X := by
  rw [isEnlargedEdgeSet_def] at hX
  obtain ⟨T, _, _, rfl⟩ := hX
  exact Set.subset_union_left

/-- Corollary 5.4 (`Adding_tuples_260814_w_bbl.tex:1367–1370`): for `n ≥ 3`, `k ≥ 3`, and any
enlarged edge set `X`, `D^{-1}(X)` has cardinality `k |X|`, is antisymmetric in `B_k(n)`, and
induces a balanced subdigraph. -/
theorem lempelPreimage_enlargedEdgeSet_props {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 3 ≤ n)
    {X : Set (Fin n → ZMod k)} (hX : IsEnlargedEdgeSet k n X) :
    (lempelD ⁻¹' X).ncard = k * X.ncard ∧
      IsAntisymmetricSet (lempelD ⁻¹' X) ∧
      subdigraphOfEdges (lempelD ⁻¹' X) ≤ deBruijnDigraph (ZMod k) n ∧
      (subdigraphOfEdges (lempelD ⁻¹' X)).IsBalanced := by
  have hanti := isAntinegasymmetricSet_of_isEnlargedEdgeSet (by omega : 2 ≤ k) hX
  have heul := isEulerianDigraph_of_isEnlargedEdgeSet hk hn hX
  have h1 := lempelPreimage_antisymmetric_and_degrees (k := k) (n := n) (by omega) (by omega) hanti
  exact ⟨h1.1, h1.2.1, h1.2.2.1,
    isBalanced_subdigraphOfEdges_preimage_lempelD (by omega) ((isEulerianDigraph_iff.mp heul).1)⟩

/-- Lemma 5.5 (`Adding_tuples_260814_w_bbl.tex:1374–1377`): for `n ≥ 3`, `k ≥ 3`, and any enlarged
edge set `X`, every active vertex of `D^{-1}(X)` is reachable from `lempelBaseVertex k n`, and
`subdigraphOfEdges (lempelD ⁻¹' X)` is Eulerian. -/
theorem isEulerianDigraph_lempelPreimage_enlargedEdgeSet {k n : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hn : 3 ≤ n) {X : Set (Fin n → ZMod k)} (hX : IsEnlargedEdgeSet k n X) :
    (∀ u : DeBruijnVertex (ZMod k) n,
      (subdigraphOfEdges (lempelD ⁻¹' X)).IsActive u →
        (subdigraphOfEdges (lempelD ⁻¹' X)).toSimpleGraphInclusive.Reachable
          (lempelBaseVertex k n) u) ∧
      IsEulerianDigraph (subdigraphOfEdges (lempelD ⁻¹' X)) :=
  isEulerianDigraph_lempelPreimage_of_superset_lower hn hk
    (lowerPseudoweightEdges_subset_of_isEnlargedEdgeSet hX)
    (isEulerianDigraph_of_isEnlargedEdgeSet hk hn hX)

/-- Constructing an orientable sequence `\mathcal{OS}_k(n + 1)` of period `k |X| ≥ k s_k(n - 1)`
from `D^{-1}(X)` for any valid enlarged edge set `X`. -/
theorem exists_os_of_isEnlargedEdgeSet {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n)
    {X : Set (Fin n → ZMod k)} (hX : IsEnlargedEdgeSet k n X) :
    (∃ S : ℕ → ZMod k, IsOrientableSequence k (n + 1) S ∧
      Dynamics.seqMinimalPeriod S = k * X.ncard) ∧
      (k : ℤ) * sBound k n ≤ (k : ℤ) * (X.ncard : ℤ) ∧
      (k : ℤ) * (X.ncard : ℤ) ≤ (maxOSPeriod (n + 1) k : ℤ) ∧
      (k : ℤ) * sBound k n ≤ (maxOSPeriod (n + 1) k : ℤ) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨hm_odd, t, hn_eq⟩ := exists_pow_two_mul_oddPart (by omega : 0 < n)
  have hanti := isAntinegasymmetricSet_of_isEnlargedEdgeSet (by omega : 2 ≤ k) hX
  have heul := isEulerianDigraph_of_isEnlargedEdgeSet hk hn hX
  obtain ⟨hseq, hle_max⟩ := exists_os_lempelPreimage_of_superset_lower hn hk
    (lowerPseudoweightEdges_subset_of_isEnlargedEdgeSet hX) hanti heul
  have hs := (le_max_right _ (sBound k n)).trans
    (sBound_le_ncard_of_isEnlargedEdgeSet (by omega : 2 ≤ k) hm_odd hn_eq hX)
  have hk_nn : (0 : ℤ) ≤ (k : ℤ) := by omega
  have hks := mul_le_mul_of_nonneg_left hs hk_nn
  have hle_z : (k : ℤ) * (X.ncard : ℤ) ≤ (maxOSPeriod (n + 1) k : ℤ) := by
    exact_mod_cast hle_max
  exact ⟨hseq, hks, hle_z, hks.trans hle_z⟩

/-- Specialization of `exists_os_of_isEnlargedEdgeSet` to the canonical `enlargedEdgeSet k n`. -/
theorem exists_os_enlargedEdgeSet {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n) :
    (∃ S : ℕ → ZMod k, IsOrientableSequence k (n + 1) S ∧
      Dynamics.seqMinimalPeriod S = k * (enlargedEdgeSet k n).ncard) ∧
      (k : ℤ) * sBound k n ≤ (k : ℤ) * ((enlargedEdgeSet k n).ncard : ℤ) ∧
      (k : ℤ) * ((enlargedEdgeSet k n).ncard : ℤ) ≤ (maxOSPeriod (n + 1) k : ℤ) ∧
      (k : ℤ) * sBound k n ≤ (maxOSPeriod (n + 1) k : ℤ) :=
  exists_os_of_isEnlargedEdgeSet hk hn (isEnlargedEdgeSet_enlargedEdgeSet (by omega))

/-- Tightness of Theorem 5.6 when `n ≥ 3` (which is `order - 1` for `\mathcal{OS}_k(n + 1)`) is
prime (`Adding_tuples_260814_w_bbl.tex:1426–1431`). -/
theorem exists_os_prime_tightness {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n) (hprime : n.Prime)
    {X : Set (Fin n → ZMod k)} (hX : IsEnlargedEdgeSet k n X) :
    ∃ S : ℕ → ZMod k, IsOrientableSequence k (n + 1) S ∧
      (Dynamics.seqMinimalPeriod S : ℤ) = (k : ℤ) * sBound k n := by
  obtain ⟨⟨S, hS, hper⟩, _⟩ := exists_os_of_isEnlargedEdgeSet hk hn hX
  refine ⟨S, hS, ?_⟩
  rw [hper]
  push_cast
  rw [ncard_eq_sBound_of_prime (by omega : 2 ≤ k) hprime hX]

/-- Counterexample refuting equality with the printed odd-`n` formula of Theorem 5.6
(`arXiv:2603.18646v2`, `Adding_tuples_260814_w_bbl.tex:1395–1398`) at `(n, k) = (3, 3)`
(`maxOSPeriod 4 3 = 30 < 3 * 11 = 33`), together with strict-inequality witnesses at `(4, 3)`,
`(6, 3)`, and `(4, 4)` (Table 3, `Adding_tuples_260814_w_bbl.tex:1405–1431`). -/
theorem erratum_theorem_new_OS_lower_bounds_literal_and_strictness :
    maxOSPeriod 4 3 = 30 ∧
      3 * (((3 : ℤ) ^ 3 - 1 * (3 * (3 ^ ((3 - 1) / 2) - 1) - 1)) / 2) = 33 ∧
      (¬ ∃ S : ℕ → ZMod 3, IsOrientableSequence 3 4 S ∧ Dynamics.seqMinimalPeriod S = 33) ∧
      (∃ S₅ : ℕ → ZMod 3, IsOrientableSequence 3 5 S₅ ∧ Dynamics.seqMinimalPeriod S₅ = 93 ∧
        (3 : ℤ) * sBound 3 4 = 90) ∧
      (∃ S₇ : ℕ → ZMod 3, IsOrientableSequence 3 7 S₇ ∧ Dynamics.seqMinimalPeriod S₇ = 954 ∧
        (3 : ℤ) * sBound 3 6 = 948) ∧
      (∃ S₅' : ℕ → ZMod 4, IsOrientableSequence 4 5 S₅' ∧ Dynamics.seqMinimalPeriod S₅' = 404 ∧
        (4 : ℤ) * sBound 4 4 = 396) := by
  have hmax : maxOSPeriod 4 3 = 30 := maxOSPeriod_four_three
  have hno33 :
      ¬ ∃ S : ℕ → ZMod 3, IsOrientableSequence 3 4 S ∧ Dynamics.seqMinimalPeriod S = 33 := by
    rintro ⟨S, hS, hper⟩
    have hmem : 33 ∈ {m : ℕ | ∃ S : ℕ → ZMod 3,
        IsOrientableSequence 3 4 S ∧ Dynamics.seqMinimalPeriod S = m} := ⟨S, hS, hper⟩
    have hle : 33 ≤ maxOSPeriod 4 3 := by
      rw [maxOSPeriod_def]
      exact le_csSup (bddAbove_osPeriods 4 3) hmem
    omega
  obtain ⟨⟨S₅, hS₅, hper₅⟩, _⟩ := exists_os_enlargedEdgeSet (k := 3) (n := 4) (by omega) (by omega)
  have h31 := example_n4_k3.2.2.2.2.2.2
  have hs34 := sBound_three_four.1
  obtain ⟨⟨S₇, hS₇, hper₇⟩, _⟩ := exists_os_enlargedEdgeSet (k := 3) (n := 6) (by omega) (by omega)
  have h318 := example_n6_k3_sequences.1
  have hs36 := example_n6_k3_sequences.2.1
  obtain ⟨⟨S₅', hS₅', hper₅'⟩, _⟩ :=
    exists_os_enlargedEdgeSet (k := 4) (n := 4) (by omega) (by omega)
  have h101 := example_n4_k4_sequences.1
  have hs44 := example_n4_k4_sequences.2.1
  refine ⟨hmax, by norm_num, hno33, ?_, ?_, ?_⟩
  · exact ⟨S₅, hS₅, by rw [hper₅, h31], by rw [hs34]; norm_num⟩
  · exact ⟨S₇, hS₇, by rw [hper₇, h318], by rw [hs36]; norm_num⟩
  · exact ⟨S₅', hS₅', by rw [hper₅', h101], by rw [hs44]; norm_num⟩

/-- For all `k ≥ 3` and `n ≥ 3`, `maxOSPeriod (n + 1) k - k * sBound k n ≤ n * k ^ (n / 2 + 1)`. -/
theorem maxOSPeriod_sub_mul_sBound_le {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n) :
    (maxOSPeriod (n + 1) k : ℤ) - (k : ℤ) * sBound k n ≤ (n : ℤ) * (k : ℤ) ^ (n / 2 + 1) := by
  have hbound : (maxOSPeriod (n + 1) k : ℤ) ≤
      if Odd (n + 1) then ((k : ℤ) ^ (n + 1) - (k : ℤ) ^ ((n + 2) / 2)) / 2
      else ((k : ℤ) ^ (n + 1) - (k : ℤ) ^ ((n + 1) / 2)) / 2 := by
    have hnat := maxOSPeriod_le_simple_bound (n := n + 1) (k := k) (by omega)
    split_ifs with hodd
    · simp only [hodd, ↓reduceIte] at hnat
      have hk_pow : k ^ ((n + 1 + 1) / 2) ≤ k ^ (n + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hz := Int.ofNat_le.mpr hnat
      rw [Int.natCast_ediv, Nat.cast_sub hk_pow] at hz
      push_cast at hz ⊢
      exact hz
    · simp only [hodd, ↓reduceIte] at hnat
      have hk_pow : k ^ ((n + 1) / 2) ≤ k ^ (n + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hz := Int.ofNat_le.mpr hnat
      rw [Int.natCast_ediv, Nat.cast_sub hk_pow] at hz
      push_cast at hz ⊢
      exact hz
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · obtain ⟨r, hr_eq⟩ := hn_even
    have hn_2r : n = 2 * r := by omega
    have hr2 : 2 ≤ r := by omega
    have hodd1 : Odd (2 * r + 1) := ⟨r, by omega⟩
    subst hn_2r
    simp only [hodd1, ↓reduceIte] at hbound
    obtain ⟨hsub, hdk_le⟩ := sBound_even_estimate hk hr2
    have hdiv_n2 : (2 * r) / 2 = r := by omega
    have hnum_le : (k : ℤ) ^ (2 * r + 1) - (k : ℤ) * ((r : ℤ) * (k : ℤ) ^ (r - 1) *
        ((parityFactor k : ℤ) ^ 2 + (k : ℤ))) ≤ 2 * (k : ℤ) * sBound k (2 * r) + (k : ℤ) := by
      have hk_nn : (0 : ℤ) ≤ (k : ℤ) := by omega
      have hmul := mul_le_mul_of_nonneg_left hsub hk_nn
      calc
        (k : ℤ) ^ (2 * r + 1) - (k : ℤ) * ((r : ℤ) * (k : ℤ) ^ (r - 1) *
            ((parityFactor k : ℤ) ^ 2 + (k : ℤ)))
            = (k : ℤ) * ((k : ℤ) ^ (2 * r) - (r : ℤ) * (k : ℤ) ^ (r - 1) *
                ((parityFactor k : ℤ) ^ 2 + (k : ℤ))) := by rw [pow_succ']; ring
        _ ≤ (k : ℤ) * (2 * sBound k (2 * r) + 1) := hmul
        _ = 2 * (k : ℤ) * sBound k (2 * r) + (k : ℤ) := by ring
    have h2b_le : 2 * (maxOSPeriod (2 * r + 1) k : ℤ) ≤
        (k : ℤ) ^ (2 * r + 1) - (k : ℤ) ^ ((2 * r + 2) / 2) := by omega
    have hk_pow_succ : (k : ℤ) * ((k : ℤ) ^ r) = (k : ℤ) ^ ((2 * r) / 2 + 1) := by
      rw [hdiv_n2, pow_succ']
    have hk_small : (k : ℤ) ≤ (k : ℤ) ^ ((2 * r + 2) / 2) := by
      have : k ≤ k ^ ((2 * r + 2) / 2) := Nat.le_self_pow (by omega) k
      exact_mod_cast this
    have hdk_k : (k : ℤ) * ((r : ℤ) * (k : ℤ) ^ (r - 1) * ((parityFactor k : ℤ) ^ 2 + (k : ℤ))) ≤
        2 * ((2 * r : ℕ) : ℤ) * (k : ℤ) ^ ((2 * r) / 2 + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hdk_le (show (0 : ℤ) ≤ (k : ℤ) by omega)
      calc
        (k : ℤ) * ((r : ℤ) * (k : ℤ) ^ (r - 1) * ((parityFactor k : ℤ) ^ 2 + (k : ℤ)))
            ≤ (k : ℤ) * (2 * (((2 * r : ℕ) : ℤ) * (k : ℤ) ^ r)) := h1
        _ = 2 * ((2 * r : ℕ) : ℤ) * ((k : ℤ) * (k : ℤ) ^ r) := by ring
        _ = 2 * ((2 * r : ℕ) : ℤ) * (k : ℤ) ^ ((2 * r) / 2 + 1) := by rw [hk_pow_succ]
    linarith
  · have hnot_odd : ¬ Odd (n + 1) := by
      intro h
      obtain ⟨r, hr⟩ := hn_odd
      obtain ⟨s, hs⟩ := h
      omega
    simp only [hnot_odd, ↓reduceIte] at hbound
    have hs := sBound_of_odd (by omega : 2 ≤ k) hn_odd
    obtain ⟨r, hr_eq⟩ := hn_odd
    have hdiv1 : (n - 1) / 2 = r := by omega
    have hdiv2 : n / 2 = r := by omega
    have hdiv3 : (n + 1) / 2 = r + 1 := by omega
    rw [hdiv1] at hs
    rw [hdiv3] at hbound
    have hd_le : parityFactor k ≤ 2 := parityFactor_le_two k
    have hk_nn : (0 : ℤ) ≤ (k : ℤ) := by omega
    have hkr_pos : 1 ≤ k ^ r := Nat.one_le_pow _ _ (by omega)
    have hterm : (parityFactor k : ℤ) * ((n : ℤ) * ((k : ℤ) ^ r - 1) + 1) ≤
        2 * ((n : ℤ) * (k : ℤ) ^ r) := by
      have h1 : (n : ℤ) * ((k : ℤ) ^ r - 1) + 1 ≤ (n : ℤ) * (k : ℤ) ^ r := by nlinarith
      have h2 : (parityFactor k : ℤ) * ((n : ℤ) * ((k : ℤ) ^ r - 1) + 1) ≤
          (parityFactor k : ℤ) * ((n : ℤ) * (k : ℤ) ^ r) :=
        mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 : (parityFactor k : ℤ) * ((n : ℤ) * (k : ℤ) ^ r) ≤
          2 * ((n : ℤ) * (k : ℤ) ^ r) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd_le) (by positivity)
      linarith
    have hsub_le : (k : ℤ) ^ n - 2 * ((n : ℤ) * (k : ℤ) ^ r) ≤ 2 * sBound k n + 1 := by
      rw [hs]
      omega
    have hmul : (k : ℤ) * ((k : ℤ) ^ n - 2 * ((n : ℤ) * (k : ℤ) ^ r)) ≤
        2 * ((k : ℤ) * sBound k n) + (k : ℤ) := by
      calc
        (k : ℤ) * ((k : ℤ) ^ n - 2 * ((n : ℤ) * (k : ℤ) ^ r))
            ≤ (k : ℤ) * (2 * sBound k n + 1) := mul_le_mul_of_nonneg_left hsub_le hk_nn
        _ = 2 * ((k : ℤ) * sBound k n) + (k : ℤ) := by ring
    have hk_pow_succ : (k : ℤ) * ((k : ℤ) ^ r) = (k : ℤ) ^ (n / 2 + 1) := by
      rw [hdiv2, pow_succ']
    have h2b_le : 2 * (maxOSPeriod (n + 1) k : ℤ) ≤ (k : ℤ) ^ (n + 1) - (k : ℤ) ^ (r + 1) := by
      omega
    have hkn1_eq : (k : ℤ) * (k : ℤ) ^ n = (k : ℤ) ^ (n + 1) := by rw [pow_succ']
    have hk_le_pow : (k : ℤ) ≤ (k : ℤ) ^ (r + 1) := by
      have : k ≤ k ^ (r + 1) := Nat.le_self_pow (by omega) k
      exact_mod_cast this
    have h2_diff : 2 * ((maxOSPeriod (n + 1) k : ℤ) - (k : ℤ) * sBound k n) ≤
        2 * ((n : ℤ) * (k : ℤ) ^ (n / 2 + 1)) := by
      have h_eq : (k : ℤ) ^ (n + 1) - (k : ℤ) ^ (r + 1) -
          ((k : ℤ) * ((k : ℤ) ^ n - 2 * ((n : ℤ) * (k : ℤ) ^ r)) - (k : ℤ)) =
          2 * ((n : ℤ) * (k : ℤ) ^ (n / 2 + 1)) + ((k : ℤ) - (k : ℤ) ^ (r + 1)) := by
        rw [← hkn1_eq, ← hk_pow_succ]
        ring
      linarith
    omega

private lemma one_sub_mul_sBound_div_maxOS_le {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n)
    {M : ℤ} (hM_lo : (k : ℤ) * sBound k n ≤ M) (hM_hi : M ≤ (maxOSPeriod (n + 1) k : ℤ)) :
    0 ≤ 1 - (M : ℝ) / (maxOSPeriod (n + 1) k : ℝ) ∧
      1 - (M : ℝ) / (maxOSPeriod (n + 1) k : ℝ) ≤
        4 * (n : ℝ) / (k : ℝ) ^ ((n + 1) / 2) := by
  have hs_pos_z : 0 < sBound k n := sBound_pos hk hn
  have hks_pos_z : 0 < (k : ℤ) * sBound k n := by nlinarith
  have hmax_pos_z : 0 < (maxOSPeriod (n + 1) k : ℤ) :=
    lt_of_lt_of_le hks_pos_z (exists_os_enlargedEdgeSet hk hn).2.2.2
  have hks_pos : (0 : ℝ) < (k : ℝ) * (sBound k n : ℝ) := by exact_mod_cast hks_pos_z
  have hmax_pos : (0 : ℝ) < (maxOSPeriod (n + 1) k : ℝ) := by exact_mod_cast hmax_pos_z
  have hM_le_max : (M : ℝ) ≤ (maxOSPeriod (n + 1) k : ℝ) := by exact_mod_cast hM_hi
  have hks_le_M : (k : ℝ) * (sBound k n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_lo
  have hdiff_nonneg : 0 ≤ (maxOSPeriod (n + 1) k : ℝ) - (M : ℝ) := sub_nonneg.mpr hM_le_max
  have hdiff_le : (maxOSPeriod (n + 1) k : ℝ) - (M : ℝ) ≤ (n : ℝ) * (k : ℝ) ^ (n / 2 + 1) := by
    have hsub := maxOSPeriod_sub_mul_sBound_le hk hn
    have hsub_r : (maxOSPeriod (n + 1) k : ℝ) - (k : ℝ) * (sBound k n : ℝ) ≤
        (n : ℝ) * (k : ℝ) ^ (n / 2 + 1) := by
      exact_mod_cast hsub
    linarith
  have hq : (k : ℝ) ^ (n + 1) / 4 ≤ (k : ℝ) * (sBound k n : ℝ) := by
    have hq_z := quarter_pow_le_sBound hk hn
    have hq_r : (k : ℝ) ^ n ≤ 4 * (sBound k n : ℝ) := by exact_mod_cast hq_z
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hq_r hk_nn
    rw [← pow_succ'] at hmul
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hpow_split : (k : ℝ) ^ (n + 1) = (k : ℝ) ^ ((n + 1) / 2) * (k : ℝ) ^ (n / 2 + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : 1 - (M : ℝ) / (maxOSPeriod (n + 1) k : ℝ) =
      ((maxOSPeriod (n + 1) k : ℝ) - (M : ℝ)) / (maxOSPeriod (n + 1) k : ℝ) := by
    field_simp
  rw [h1]
  refine ⟨div_nonneg hdiff_nonneg hmax_pos.le, ?_⟩
  calc
    ((maxOSPeriod (n + 1) k : ℝ) - (M : ℝ)) / (maxOSPeriod (n + 1) k : ℝ)
        ≤ ((n : ℝ) * (k : ℝ) ^ (n / 2 + 1)) / ((k : ℝ) * (sBound k n : ℝ)) :=
          div_le_div₀ (by positivity) hdiff_le hks_pos (hks_le_M.trans hM_le_max)
    _ ≤ ((n : ℝ) * (k : ℝ) ^ (n / 2 + 1)) / ((k : ℝ) ^ (n + 1) / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hq
    _ = 4 * (n : ℝ) / (k : ℝ) ^ ((n + 1) / 2) := by
          rw [hpow_split]
          have hkn2_ne : (k : ℝ) ^ (n / 2 + 1) ≠ 0 := pow_ne_zero _ hk_pos.ne'
          field_simp [hkn2_ne]

/-- Asymptotic optimality of `k s_k(n - 1) / \lambda(n + 1, k) → 1` as `n → ∞` for fixed
`k ≥ 3` (Theorem 5.8, `Adding_tuples_260814_w_bbl.tex:1456–1463`). -/
theorem tendsto_mul_sBound_div_maxOSPeriod_nhds_one_n {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ ↦ (k : ℝ) * (sBound k n : ℝ) / (maxOSPeriod (n + 1) k : ℝ))
      atTop (𝓝 1) := by
  have hlim_err : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) / (k : ℝ) ^ ((n + 1) / 2)) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun n : ℕ ↦ (n + 1) / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
    have hpow : Tendsto (fun n : ℕ ↦ 8 * ((2 : ℝ) / 3) ^ ((n + 1) / 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ) / 3 < 1)).comp
          hhalf)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun n ↦ by positivity)
      fun n ↦ ?_
    have hn_le : (n : ℝ) ≤ 2 * (2 : ℝ) ^ ((n + 1) / 2) := by
      exact_mod_cast two_mul_nat_le_four_mul_pow_two_half n
    have hk_ge : (3 : ℝ) ^ ((n + 1) / 2) ≤ (k : ℝ) ^ ((n + 1) / 2) := by
      gcongr; exact_mod_cast hk
    have hdiv_le : 4 * (n : ℝ) / (k : ℝ) ^ ((n + 1) / 2) ≤
        4 * (2 * (2 : ℝ) ^ ((n + 1) / 2)) / (3 : ℝ) ^ ((n + 1) / 2) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hk_ge
    refine hdiv_le.trans_eq ?_
    rw [div_pow]
    ring
  have hdiff : Tendsto
      (fun n : ℕ ↦ 1 - (k : ℝ) * (sBound k n : ℝ) / (maxOSPeriod (n + 1) k : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_err ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn
      simpa using (one_sub_mul_sBound_div_maxOS_le hk hn le_rfl
        (exists_os_enlargedEdgeSet hk hn).2.2.2).1
    · filter_upwards [eventually_ge_atTop 3] with n hn
      simpa using (one_sub_mul_sBound_div_maxOS_le hk hn le_rfl
        (exists_os_enlargedEdgeSet hk hn).2.2.2).2
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff

/-- Asymptotic optimality of `k s_k(n - 1) / \lambda(n + 1, k) → 1` as `k → ∞` for fixed
`n ≥ 3` (Theorem 5.8, `Adding_tuples_260814_w_bbl.tex:1456–1463`). -/
theorem tendsto_mul_sBound_div_maxOSPeriod_nhds_one_k {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (sBound k n : ℝ) / (maxOSPeriod (n + 1) k : ℝ))
      atTop (𝓝 1) := by
  have hlim_err : Tendsto (fun k : ℕ ↦ 4 * (n : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (4 * (n : ℝ))
  have hdiff : Tendsto
      (fun k : ℕ ↦ 1 - (k : ℝ) * (sBound k n : ℝ) / (maxOSPeriod (n + 1) k : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_err ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with k hk
      simpa using (one_sub_mul_sBound_div_maxOS_le hk hn le_rfl
        (exists_os_enlargedEdgeSet hk hn).2.2.2).1
    · filter_upwards [eventually_ge_atTop 3] with k hk
      have h1 := (one_sub_mul_sBound_div_maxOS_le hk hn le_rfl
        (exists_os_enlargedEdgeSet hk hn).2.2.2).2
      have hk_pow : (k : ℝ) ≤ (k : ℝ) ^ ((n + 1) / 2) := by
        have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        calc
          (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (k : ℝ) ^ ((n + 1) / 2) := pow_le_pow_right₀ hk_one (by omega)
      simpa using h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hk_pow)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff

/-- Asymptotic optimality of `k |X_k(n - 1)| / \lambda(n + 1, k) → 1` as `n → ∞` for fixed
`k ≥ 3`. -/
theorem tendsto_mul_enlargedEdgeSet_div_maxOSPeriod_nhds_one_n {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ ↦ (k : ℝ) * ((enlargedEdgeSet k n).ncard : ℝ) /
        (maxOSPeriod (n + 1) k : ℝ))
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_mul_sBound_div_maxOSPeriod_nhds_one_n hk) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have h := exists_os_enlargedEdgeSet hk hn
    have hmax_pos : (0 : ℝ) < (maxOSPeriod (n + 1) k : ℝ) := by
      have hs : 0 < (k : ℤ) * sBound k n := by nlinarith [sBound_pos hk hn]
      exact_mod_cast lt_of_lt_of_le hs h.2.2.2
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.2.1) hmax_pos.le
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have h := exists_os_enlargedEdgeSet hk hn
    have hmax_pos : (0 : ℝ) < (maxOSPeriod (n + 1) k : ℝ) := by
      have hs : 0 < (k : ℤ) * sBound k n := by nlinarith [sBound_pos hk hn]
      exact_mod_cast lt_of_lt_of_le hs h.2.2.2
    exact (div_le_one hmax_pos).mpr (by exact_mod_cast h.2.2.1)

/-- Asymptotic optimality of `k |X_k(n - 1)| / \lambda(n + 1, k) → 1` as `k → ∞` for fixed
`n ≥ 3`. -/
theorem tendsto_mul_enlargedEdgeSet_div_maxOSPeriod_nhds_one_k {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * ((enlargedEdgeSet k n).ncard : ℝ) /
        (maxOSPeriod (n + 1) k : ℝ))
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_mul_sBound_div_maxOSPeriod_nhds_one_k hn) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with k hk
    have h := exists_os_enlargedEdgeSet hk hn
    have hmax_pos : (0 : ℝ) < (maxOSPeriod (n + 1) k : ℝ) := by
      have hs : 0 < (k : ℤ) * sBound k n := by nlinarith [sBound_pos hk hn]
      exact_mod_cast lt_of_lt_of_le hs h.2.2.2
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.2.1) hmax_pos.le
  · filter_upwards [eventually_ge_atTop 3] with k hk
    have h := exists_os_enlargedEdgeSet hk hn
    have hmax_pos : (0 : ℝ) < (maxOSPeriod (n + 1) k : ℝ) := by
      have hs : 0 < (k : ℤ) * sBound k n := by nlinarith [sBound_pos hk hn]
      exact_mod_cast lt_of_lt_of_le hs h.2.2.2
    exact (div_le_one hmax_pos).mpr (by exact_mod_cast h.2.2.1)

end OrientableSequences

end Papers.arxiv_2603_18646
