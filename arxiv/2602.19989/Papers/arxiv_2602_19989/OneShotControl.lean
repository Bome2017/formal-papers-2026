module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import Papers.arxiv_2602_19989.BlockOrdering
public import Papers.arxiv_2602_19989.OneShotDepGraph
public import Papers.arxiv_2602_19989.OneShotSingleModel
public import Papers.arxiv_2602_19989.OneShotTypeI
public import Papers.arxiv_2602_19989.OneShotTypeII

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Shot Control via Lovász Local Lemma and Classical Union Bound

Combines the Type I and Type II anti-concentration estimates (`OneShotTypeI`, `OneShotTypeII`),
dependency digraph bounds (`OneShotDepGraph`), and greedy `P, N` ordering (`BlockOrdering`) to
prove Lemma 2.6 and the classical full-sequencing existence theorem used in
Theorem 1.3 (`arXiv:2602.19989v1`, Sections 2.3 and 3):

1. **Structural `P, N` ordering bridge (`exists_ordered_P_N_of_structure`)**: unites the positive-
   and negative-`δ` cases (`ordering_P_N` and `ordering_P_N_neg`) to produce orderings of `P, N`
   satisfying both `IsPartialSumSequencing (revConcatMid p δ n)` and the acceptability intersection
   bounds.
2. **Analytic comparison and LLL/union-bound inequalities (`oneShot_q_lower_bound`,
   `typeI_prob_le_typeII_bound`, `lll_critical_bound`, `singleBad_union_bound`,
   `classic_union_bound`)**: reduces Type I probabilities below the Type II bound and verifies
   the Erdős–Lovász condition `e * p * (d + 1) ≤ 1` (`2 ≤ s`), the boundary-interval union bound
   (`s = 1`), and the full-interval classical union bound (`|A|^2` intervals).
3. **One-shot existence theorems (`lem_oneshot`, `oneShot_exists_weakSequencing`,
   `oneShot_exists_sequencing`)**: proves Lemma 2.6 over arbitrary given
   `(p, n)` satisfying `IsWeakPartialSumSequencing` and the Proposition 2.3 `Y_j^±`-avoidance
   bounds (for both `s = 1` and `2 ≤ s`), and closes `t`-weak and classical sequenceability for
   `A' = P ∪ N ∪ ⋃ j, D j` for every `0 < s`.

## Main declarations

* `Papers.arxiv_2602_19989.exists_ordered_P_N_of_structure`: unified `P, N` ordering bridge.
* `Papers.arxiv_2602_19989.lem_oneshot`: all three parts of Lemma 2.6
  over arbitrary given `(p, n)` (`s = 1` and `2 ≤ s`).
* `Papers.arxiv_2602_19989.oneShot_exists_weakSequencing`: `P, N` structure-theorem wrapper
  yielding `t`-weak sequenceability.
* `Papers.arxiv_2602_19989.oneShot_exists_sequencing`: classical full sequencing existence.

## Source correspondence

* Section 2.3 and Section 3 of
  `new.tex` (`arXiv:2602.19989v1`).

## Formalization Notes

* Uses the proper-prefix weak sequencing convention (`Finset.IsWeakSequenceable`), the Erdős–Lovász
  `e * p * (d + 1) ≤ 1` LLL criterion, `IsAcceptableTail` on the reversed fourth quarter, and the
  Proposition 2.3 `Y_j^±`-avoidance bounds in `lem_oneshot` (errata 1, 2, 3, 5, and 6 of
  `Papers.arxiv_2602_19989.Errata`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

open SubsetSequencing

/-! ### 1. Unified Greedy Ordering Bridge for `P` and `N` -/

/-- Bridges the `0 < s` structural decomposition hypotheses on `(P, N, D)` (handling both signs of
`δ.valMinAbs`) to orderings `p` of `P` and `n` of `N` satisfying `IsPartialSumSequencing
(revConcatMid p δ n)` and the target intersection bounds required for head/tail acceptability. -/
theorem exists_ordered_P_N_of_structure {k s K : ℕ} (hk : 2 ≤ k) (hs : 0 < s)
    (P N : Finset (ZMod k)) (D : Fin s → Finset (ZMod k))
    (hP : ∀ x ∈ P, 0 < x.valMinAbs ∧ (x.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ)))
    (hN : ∀ y ∈ N, -((k : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (y.valMinAbs : ℝ) ∧ y.valMinAbs < 0)
    (hδ_abs : |(∑ ℓ : Fin s, ∑ d ∈ D ℓ, d).valMinAbs| * 4 < (k : ℤ))
    (hδ_ne0 : (∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) ≠ 0)
    (hδ_not_P : -(∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) ∉ P)
    (hδ_not_N : -(∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) ∉ N)
    (hδ_sum_P : N.Nonempty → (∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) ≠ -∑ x ∈ P, x)
    (hδ_sum_N : P.Nonempty → (∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) ≠ -∑ x ∈ N, x) :
    let δ : ZMod k := ∑ ℓ : Fin s, ∑ d ∈ D ℓ, d
    ∃ (p : Fin #P → ZMod k) (n : Fin #N → ZMod k),
      P.IsOrdering p ∧
      N.IsOrdering n ∧
      IsPartialSumSequencing (revConcatMid p δ n) ∧
      (let Y_p : Fin K → Finset (ZMod k) := fun j ↦
          (subsetSumsEq (j.1 + 1) (D ⟨0, hs⟩)).image (-·) ∪
            (subsetSumsEq (j.1 + 1) (D ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)).image
              (fun z ↦ -δ + z)
        ∀ (j : Fin K) (L : ℕ), 0 < L →
          (#(initialSegmentSums p ∩ Y_p j) : ℝ) ≤
            (#(Y_p j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
              4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_p i) : ℝ)) ∧
      (let Y_n : Fin K → Finset (ZMod k) := fun j ↦
          (subsetSumsEq (j.1 + 1) (D ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)).image (-·) ∪
            (subsetSumsEq (j.1 + 1) (D ⟨0, hs⟩)).image (fun z ↦ -δ + z)
        ∀ (j : Fin K) (L : ℕ), 0 < L →
          (#(initialSegmentSums n ∩ Y_n j) : ℝ) ≤
            (#(Y_n j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
              4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_n i) : ℝ)) := by
  have : NeZero k := ⟨by omega⟩
  let δ : ZMod k := ∑ ℓ : Fin s, ∑ d ∈ D ℓ, d
  let Y_p : Fin K → Finset (ZMod k) := fun j ↦
    (subsetSumsEq (j.1 + 1) (D ⟨0, hs⟩)).image (-·) ∪
      (subsetSumsEq (j.1 + 1) (D ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)).image (fun z ↦ -δ + z)
  let Y_n : Fin K → Finset (ZMod k) := fun j ↦
    (subsetSumsEq (j.1 + 1) (D ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)).image (-·) ∪
      (subsetSumsEq (j.1 + 1) (D ⟨0, hs⟩)).image (fun z ↦ -δ + z)
  have hδ_val_ne0 : δ.valMinAbs ≠ 0 := (ZMod.valMinAbs_eq_zero δ).not.mpr hδ_ne0
  have hδ_lt_real : |(δ.valMinAbs : ℝ)| < (k : ℝ) / 4 := by
    have h4 : (|δ.valMinAbs| * 4 : ℝ) < (k : ℝ) := by exact_mod_cast hδ_abs
    rw [Int.cast_abs] at h4
    linarith
  rcases lt_or_gt_of_ne hδ_val_ne0 with hneg | hpos
  · obtain ⟨p, n, hp_ord, hn_ord, hseq, hbp, hbn, _, _, _⟩ :=
      ordering_P_N_neg hk P N δ Y_p Y_n hP hN hneg hδ_lt_real hδ_not_P hδ_sum_P
    exact ⟨p, n, hp_ord, hn_ord, hseq, hbp, hbn⟩
  · have hδ_pos_lt : (δ.valMinAbs : ℝ) < (k : ℝ) / 4 := by
      have hpos_r : (0 : ℝ) < (δ.valMinAbs : ℝ) := Int.cast_pos.mpr hpos
      rwa [abs_of_pos hpos_r] at hδ_lt_real
    obtain ⟨p, n, hp_ord, hn_ord, hseq, hbp, hbn, _, _, _⟩ :=
      ordering_P_N hk P N δ Y_p Y_n hP hN hpos hδ_pos_lt hδ_not_N hδ_sum_N
    refine ⟨p, n, hp_ord, hn_ord, hseq, ?_, ?_⟩
    · intro Y_p' j L hL
      have hj := hbp j L hL
      have hj_nn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
      linarith
    · intro Y_n' j L hL
      have hj := hbn j L hL
      have hj_nn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
      linarith

/-! ### 2. Analytic Comparison, LLL, and Union-Bound Inequalities -/

private lemma nat_sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hn with h4 | hgt
    · have hk : k = 3 := by omega
      subst hk; decide
    · have ih' := ih (by omega)
      have hk4 : 4 ≤ k := by omega
      have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      exact hstep.trans (by simpa [pow_succ, mul_comm] using Nat.mul_le_mul_left 2 ih')

/-- Quantitative block-size lower bounds implied by `K ≤ (1 / 2000) * m ^ (1 / 2)` and
`m = 4 * q`. -/
theorem oneShot_q_lower_bound {m q K : ℕ} (hq : m = 4 * q) (hK1 : 1 ≤ K)
    (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) :
    1000000 * K ^ 2 ≤ q ∧ 4 * K ≤ q ∧ 4 * K ≤ m := by
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsqrt_le : 2000 * (K : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    linarith
  have hsq : (2000 * (K : ℝ)) ^ 2 ≤ (Real.sqrt (m : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsqrt_le 2
  rw [Real.sq_sqrt hm_nn] at hsq
  have hnat : 4000000 * K ^ 2 ≤ 4 * q := by
    have hreal : (4000000 * K ^ 2 : ℝ) ≤ (4 * q : ℝ) := by
      have hm_r : (m : ℝ) = 4 * (q : ℝ) := by exact_mod_cast hq
      nlinarith
    exact_mod_cast hreal
  have hq_ge : 1000000 * K ^ 2 ≤ q := by omega
  have hK_sq : K ≤ K ^ 2 := by nlinarith
  exact ⟨hq_ge, by omega, by omega⟩

private lemma two_mul_add_one_pow_le {m q K : ℕ} (hq : m = 4 * q) (hK2 : 2 ≤ K)
    (hKm : 1000000 * K ^ 2 ≤ q) :
    (m + 1) ^ (2 * K) * q ^ K ≤ 4 ^ q * (2 * K) ^ K := by
  have hq_pos : 0 < q := by nlinarith
  have h4q1 : m + 1 ≤ 5 * q := by omega
  let r : ℕ := q / (4 * K)
  have hr_ge : 250000 * K ≤ r := by
    refine Nat.le_div_iff_mul_le (by omega) |>.mpr ?_
    nlinarith
  have hr_big : 500000 ≤ r := by nlinarith
  have hqr_lo : 4 * K * r ≤ q := Nat.mul_div_le q (4 * K)
  have hqr_hi : q < 4 * K * (r + 1) := by
    have h1 := Nat.lt_div_mul_add (a := q) (b := 4 * K) (by omega)
    change q < r * (4 * K) + 4 * K at h1
    nlinarith
  have hqr_hi2 : q ≤ 8 * K * r := by
    have h1 : 4 * K * (r + 1) ≤ 8 * K * r := by nlinarith
    exact hqr_hi.le.trans h1
  have hbase_le : 25 * q ^ 3 ≤ 2 ^ (8 * r) := by
    have hK_le_r : K ≤ r := by omega
    have hr_sq : r ^ 2 ≤ 2 ^ r := nat_sq_le_two_pow r (by omega)
    have hr6 : r ^ 6 ≤ 2 ^ (3 * r) := by
      calc
        r ^ 6 = (r ^ 2) ^ 3 := by ring
        _ ≤ (2 ^ r) ^ 3 := Nat.pow_le_pow_left hr_sq 3
        _ = 2 ^ (3 * r) := by rw [← pow_mul, mul_comm]
    have h12800 : 25 * 8 ^ 3 ≤ 2 ^ 14 := by decide
    have h14_le : 2 ^ 14 ≤ 2 ^ (5 * r) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      25 * q ^ 3
        ≤ 25 * (8 * K * r) ^ 3 := Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left hqr_hi2 3)
      _ = (25 * 8 ^ 3) * (K ^ 3 * r ^ 3) := by ring
      _ ≤ 2 ^ (5 * r) * (r ^ 3 * r ^ 3) := by
          exact Nat.mul_le_mul (h12800.trans h14_le)
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK_le_r 3))
      _ = 2 ^ (5 * r) * r ^ 6 := by ring
      _ ≤ 2 ^ (5 * r) * 2 ^ (3 * r) := Nat.mul_le_mul_left _ hr6
      _ = 2 ^ (8 * r) := by rw [← pow_add, show 5 * r + 3 * r = 8 * r by ring]
  have hpow_le : (m + 1) ^ (2 * K) * q ^ K ≤ 4 ^ q := by
    calc
      (m + 1) ^ (2 * K) * q ^ K
        ≤ (5 * q) ^ (2 * K) * q ^ K := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h4q1 _)
      _ = (25 * q ^ 3) ^ K := by
          rw [mul_pow, pow_mul 5 2 K, pow_mul q 2 K]
          norm_num [mul_assoc, ← mul_pow, ← pow_add]
          ring
      _ ≤ (2 ^ (8 * r)) ^ K := Nat.pow_le_pow_left hbase_le K
      _ = 4 ^ (4 * K * r) := by
          rw [← pow_mul, show 4 = 2 ^ 2 by decide, ← pow_mul]
          congr 1; ring
      _ ≤ 4 ^ q := Nat.pow_le_pow_right (by decide) hqr_lo
  have h2K_pos : 1 ≤ (2 * K) ^ K := Nat.one_le_pow K (2 * K) (by omega)
  exact hpow_le.trans (Nat.le_mul_of_pos_right _ h2K_pos)

/-- Type I anti-concentration bound is at most `2 * (2 * K / q) ^ K` once `2 ≤ K` and
`1000000 * K^2 ≤ q`. -/
theorem typeI_prob_le_typeII_bound {m q K : ℕ} (hq : m = 4 * q) (hK2 : 2 ≤ K)
    (hKm : 1000000 * K ^ 2 ≤ q) :
    2 * (((m + 1 : ℕ) : ℝ) ^ (2 * K)) / (4 : ℝ) ^ q ≤ 2 * (2 * (K : ℝ) / (q : ℝ)) ^ K := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have : 0 < q := by nlinarith
    exact_mod_cast this
  have h4q_pos : (0 : ℝ) < (4 : ℝ) ^ q := by positivity
  have hqK_pos : (0 : ℝ) < (q : ℝ) ^ K := by positivity
  have hnat := two_mul_add_one_pow_le hq hK2 hKm
  have hreal : (((m + 1 : ℕ) : ℝ) ^ (2 * K)) * (q : ℝ) ^ K ≤
      (4 : ℝ) ^ q * (2 * (K : ℝ)) ^ K := by
    exact_mod_cast hnat
  rw [div_pow, mul_div_assoc', div_le_div_iff₀ h4q_pos hqK_pos]
  linarith

private lemma real_cube_le_two_pow_of_le_exp {x : ℝ} {K : ℕ} (hx : 0 ≤ x)
    (hlex : x ≤ Real.exp ((1 / 30 : ℝ) * (K : ℝ))) :
    x ^ 3 ≤ (2 : ℝ) ^ K := by
  have h30 : x ^ 30 ≤ (Real.exp ((1 / 30 : ℝ) * (K : ℝ))) ^ 30 := pow_le_pow_left₀ hx hlex 30
  have hexp30 : (Real.exp ((1 / 30 : ℝ) * (K : ℝ))) ^ 30 = Real.exp (K : ℝ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hexpK : Real.exp (K : ℝ) ≤ (4 : ℝ) ^ K := by
    rw [show (K : ℝ) = (K : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    have h4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    exact pow_le_pow_left₀ (Real.exp_pos 1).le h4 K
  have h10 : (x ^ 3) ^ 10 ≤ ((2 : ℝ) ^ K) ^ 10 := by
    calc
      (x ^ 3) ^ 10 = x ^ 30 := by ring
      _ ≤ Real.exp (K : ℝ) := hexp30 ▸ h30
      _ ≤ (4 : ℝ) ^ K := hexpK
      _ ≤ (2 ^ 10 : ℝ) ^ K := by
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) K
      _ = ((2 : ℝ) ^ K) ^ 10 := by rw [← pow_mul, ← pow_mul, mul_comm 10 K]
  exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) h10

private lemma two_mul_div_q_le {q K : ℕ} (hK2 : 2 ≤ K) (hKm : 1000000 * K ^ 2 ≤ q) :
    2 * (K : ℝ) / (q : ℝ) ≤ (1 / 2 ^ 19 : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have : 0 < q := by nlinarith
    exact_mod_cast this
  have hnat : 2 ^ 19 * (2 * K) ≤ q := by
    have h1 : 2 ^ 20 ≤ 2000000 := by decide
    have h2 : 2000000 * K ≤ 1000000 * K ^ 2 := by nlinarith
    calc
      2 ^ 19 * (2 * K) = 2 ^ 20 * K := by ring
      _ ≤ 2000000 * K := Nat.mul_le_mul_right K h1
      _ ≤ 1000000 * K ^ 2 := h2
      _ ≤ q := hKm
  have hreal : (2 : ℝ) ^ 19 * (2 * (K : ℝ)) ≤ (q : ℝ) := by exact_mod_cast hnat
  rw [div_le_div_iff₀ hq_pos (by positivity), one_mul]
  linarith

private lemma two_mul_div_m_le {m q K : ℕ} (hq : m = 4 * q) (hK2 : 2 ≤ K)
    (hKm : 1000000 * K ^ 2 ≤ q) :
    2 * (K : ℝ) / (m : ℝ) ≤ (1 / 2 ^ 21 : ℝ) := by
  have h2q := two_mul_div_q_le hK2 hKm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by nlinarith
    exact_mod_cast this
  have hm_r : (m : ℝ) = 4 * (q : ℝ) := by exact_mod_cast hq
  calc
    2 * (K : ℝ) / (m : ℝ)
      = (2 * (K : ℝ) / (q : ℝ)) / 4 := by rw [hm_r]; ring
    _ ≤ (1 / (2 : ℝ) ^ 19) / 4 := div_le_div_of_nonneg_right h2q (by norm_num)
    _ = (1 / 2 ^ 21 : ℝ) := by ring

/-- Erdős–Lovász critical condition `e * p * (d + 1) ≤ 1` for `2 ≤ s`. -/
theorem lll_critical_bound {q K t : ℕ} (hK2 : 2 ≤ K) (hKm : 1000000 * K ^ 2 ≤ q)
    (ht1 : 1 ≤ t) (ht_exp : (t : ℝ) ≤ Real.exp ((1 / 30 : ℝ) * (K : ℝ))) :
    Real.exp 1 * (2 * (2 * (K : ℝ) / (q : ℝ)) ^ K) *
        ((24 * t ^ 2 * q + 24 * t ^ 3 : ℕ) + 1 : ℝ) ≤ 1 := by
  have hq_pos : 1 ≤ q := by nlinarith
  have ht_pos : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have hq_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
  have ht3 : (t : ℝ) ^ 3 ≤ (2 : ℝ) ^ K :=
    real_cube_le_two_pow_of_le_exp (Nat.cast_nonneg t) ht_exp
  have ht2_le : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 := by nlinarith
  have h1_le : (1 : ℝ) ≤ (t : ℝ) ^ 3 * (q : ℝ) := by nlinarith
  have ht3_le_q : (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 3 * (q : ℝ) := le_mul_of_one_le_right (by positivity) hq_r
  have hd_le : ((24 * t ^ 2 * q + 24 * t ^ 3 : ℕ) + 1 : ℝ) ≤ 49 * (t : ℝ) ^ 3 * (q : ℝ) := by
    push_cast
    have h24 : 24 * (t : ℝ) ^ 2 * (q : ℝ) ≤ 24 * (t : ℝ) ^ 3 * (q : ℝ) := by nlinarith
    linarith
  have he_lt : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hratio := two_mul_div_q_le hK2 hKm
  have hratio_pow : (2 * (K : ℝ) / (q : ℝ)) ^ (K - 1) ≤ (1 / (2 : ℝ) ^ 19) ^ (K - 1) :=
    pow_le_pow_left₀ (by positivity) hratio (K - 1)
  have hpow_split : (2 * (K : ℝ) / (q : ℝ)) ^ K =
      (2 * (K : ℝ) / (q : ℝ)) * (2 * (K : ℝ) / (q : ℝ)) ^ (K - 1) := by
    calc
      (2 * (K : ℝ) / (q : ℝ)) ^ K = (2 * (K : ℝ) / (q : ℝ)) ^ (1 + (K - 1)) := by
          congr 1; omega
      _ = (2 * (K : ℝ) / (q : ℝ)) * (2 * (K : ℝ) / (q : ℝ)) ^ (K - 1) := by
          rw [pow_add, pow_one]
  have h2K_le : (2 * (K : ℝ)) ≤ (2 : ℝ) ^ (K + 1) := by
    have hlt : K ≤ 2 ^ K := Nat.lt_two_pow_self.le
    have hreal : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hlt
    rw [pow_succ']
    linarith
  have hq_ne : (q : ℝ) ≠ 0 := by linarith
  have hexp_ge : 2 * K + 15 ≤ 19 * (K - 1) := by omega
  have hinv_le : (1 / (2 : ℝ) ^ 19) ^ (K - 1) ≤ (1 / (2 : ℝ)) ^ (2 * K + 15) := by
    rw [one_div, inv_pow, ← pow_mul, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hexp_ge)
  calc
    Real.exp 1 * (2 * (2 * (K : ℝ) / (q : ℝ)) ^ K) *
        ((24 * t ^ 2 * q + 24 * t ^ 3 : ℕ) + 1 : ℝ)
      ≤ 3 * (2 * (2 * (K : ℝ) / (q : ℝ)) ^ K) * (49 * (t : ℝ) ^ 3 * (q : ℝ)) := by
          gcongr
    _ = 294 * (t : ℝ) ^ 3 * (2 * (K : ℝ)) * (2 * (K : ℝ) / (q : ℝ)) ^ (K - 1) := by
          rw [hpow_split]
          field_simp [hq_ne]
          ring
    _ ≤ 294 * (2 : ℝ) ^ K * (2 : ℝ) ^ (K + 1) * (1 / (2 : ℝ)) ^ (2 * K + 15) := by
          gcongr
          exact hratio_pow.trans hinv_le
    _ = 294 / (2 : ℝ) ^ 14 := by
          rw [one_div, inv_pow, show 2 * K + 15 = K + K + 15 by ring]
          simp only [pow_add, pow_one]
          field_simp
    _ ≤ 1 := by norm_num

/-- Union bound over at most `(m + t) * t` boundary intervals in the `s = 1` regime. -/
theorem singleBad_union_bound {m q K t : ℕ} (hq : m = 4 * q) (hK2 : 2 ≤ K)
    (hKm : 1000000 * K ^ 2 ≤ q) (ht_exp : (t : ℝ) ≤ Real.exp ((1 / 30 : ℝ) * (K : ℝ))) :
    (((m + t) * t : ℕ) : ℝ) * (2 * (2 * (K : ℝ) / (m : ℝ)) ^ K) < 1 := by
  have hm_pos : 0 < m := by nlinarith
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have ht3 : (t : ℝ) ^ 3 ≤ (2 : ℝ) ^ K :=
    real_cube_le_two_pow_of_le_exp (Nat.cast_nonneg t) ht_exp
  have ht_le : (t : ℝ) ≤ (2 : ℝ) ^ K := by
    rcases le_or_gt (t : ℝ) 1 with ht1 | ht1
    · exact ht1.trans (one_le_pow₀ (by norm_num))
    · have : (t : ℝ) ≤ (t : ℝ) ^ 3 := by
        calc
          (t : ℝ) = (t : ℝ) * 1 * 1 := by ring
          _ ≤ (t : ℝ) * (t : ℝ) * (t : ℝ) := by gcongr
          _ = (t : ℝ) ^ 3 := by ring
      exact this.trans ht3
  have ht2_le : (t : ℝ) ^ 2 ≤ (2 : ℝ) ^ K := by
    rcases le_or_gt (t : ℝ) 1 with ht1 | ht1
    · have : (t : ℝ) ^ 2 ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
      exact this.trans (one_le_pow₀ (by norm_num))
    · have : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 := by nlinarith
      exact this.trans ht3
  have hratio := two_mul_div_m_le hq hK2 hKm
  have hpow_split : (2 * (K : ℝ) / (m : ℝ)) ^ K =
      (2 * (K : ℝ) / (m : ℝ)) * (2 * (K : ℝ) / (m : ℝ)) ^ (K - 1) := by
    calc
      (2 * (K : ℝ) / (m : ℝ)) ^ K = (2 * (K : ℝ) / (m : ℝ)) ^ (1 + (K - 1)) := by
          congr 1; omega
      _ = (2 * (K : ℝ) / (m : ℝ)) * (2 * (K : ℝ) / (m : ℝ)) ^ (K - 1) := by
          rw [pow_add, pow_one]
  have h4K_le : 4 * (K : ℝ) ≤ (2 : ℝ) ^ (K + 2) := by
    have hlt : K ≤ 2 ^ K := Nat.lt_two_pow_self.le
    have hreal : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hlt
    rw [show K + 2 = K + 1 + 1 by ring, pow_succ', pow_succ']
    linarith
  have h1 : 4 * (K : ℝ) * (t : ℝ) * (2 * (K : ℝ) / (m : ℝ)) ^ (K - 1) ≤ 1 / 4 := by
    have hexp : 2 * K + 4 ≤ 21 * (K - 1) := by omega
    have hinv : (2 * (K : ℝ) / (m : ℝ)) ^ (K - 1) ≤ (1 / (2 : ℝ)) ^ (2 * K + 4) := by
      refine (pow_le_pow_left₀ (by positivity) hratio (K - 1)).trans ?_
      rw [one_div, inv_pow, ← pow_mul, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hexp)
    calc
      4 * (K : ℝ) * (t : ℝ) * (2 * (K : ℝ) / (m : ℝ)) ^ (K - 1)
        ≤ (2 : ℝ) ^ (K + 2) * (2 : ℝ) ^ K * (1 / (2 : ℝ)) ^ (2 * K + 4) := by gcongr
      _ = 1 / 4 := by
          rw [one_div, inv_pow, show 2 * K + 4 = K + K + 4 by ring]
          simp only [pow_add]
          field_simp
          norm_num
  have h2 : 2 * (t : ℝ) ^ 2 * (2 * (K : ℝ) / (m : ℝ)) ^ K ≤ 1 / 4 := by
    have hexp : K + 3 ≤ 21 * K := by omega
    have hinv : (2 * (K : ℝ) / (m : ℝ)) ^ K ≤ (1 / (2 : ℝ)) ^ (K + 3) := by
      refine (pow_le_pow_left₀ (by positivity) hratio K).trans ?_
      rw [one_div, inv_pow, ← pow_mul, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hexp)
    calc
      2 * (t : ℝ) ^ 2 * (2 * (K : ℝ) / (m : ℝ)) ^ K
        ≤ 2 * (2 : ℝ) ^ K * (1 / (2 : ℝ)) ^ (K + 3) := by gcongr
      _ = 1 / 4 := by
          rw [one_div, inv_pow, show K + 3 = (K + 1) + 2 by ring, pow_add, pow_succ']
          field_simp
          norm_num
  have hmul : (m : ℝ) * (2 * (K : ℝ) / (m : ℝ)) = 2 * (K : ℝ) := mul_div_cancel₀ _ hm_ne
  have hsplit : (((m + t) * t : ℕ) : ℝ) * (2 * (2 * (K : ℝ) / (m : ℝ)) ^ K) =
      4 * (K : ℝ) * (t : ℝ) * (2 * (K : ℝ) / (m : ℝ)) ^ (K - 1) +
        2 * (t : ℝ) ^ 2 * (2 * (K : ℝ) / (m : ℝ)) ^ K := by
    calc
      (((m + t) * t : ℕ) : ℝ) * (2 * (2 * (K : ℝ) / (m : ℝ)) ^ K)
        = (m : ℝ) * (2 * (K : ℝ) / (m : ℝ)) * (2 * (t : ℝ) * (2 * (K : ℝ) / (m : ℝ)) ^ (K - 1)) +
            2 * (t : ℝ) ^ 2 * (2 * (K : ℝ) / (m : ℝ)) ^ K := by
              push_cast
              rw [hpow_split]
              ring
      _ = 4 * (K : ℝ) * (t : ℝ) * (2 * (K : ℝ) / (m : ℝ)) ^ (K - 1) +
            2 * (t : ℝ) ^ 2 * (2 * (K : ℝ) / (m : ℝ)) ^ K := by
              rw [hmul]
              ring
  linarith

/-- Union bound over `≤ N ^ 2` intervals in the classical full-sequencing regime. -/
theorem classic_union_bound {q K N : ℕ} (hK2 : 2 ≤ K) (hKm : 1000000 * K ^ 2 ≤ q)
    (hN_exp : (N : ℝ) ≤ Real.exp ((1 / 30 : ℝ) * (K : ℝ))) :
    ((N ^ 2 : ℕ) : ℝ) * (2 * (2 * (K : ℝ) / (q : ℝ)) ^ K) < 1 := by
  have hN2 : (N : ℝ) ^ 2 ≤ (2 : ℝ) ^ K := by
    rcases le_or_gt (N : ℝ) 1 with hN1 | hN1
    · have : (N : ℝ) ^ 2 ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
      exact this.trans (one_le_pow₀ (by norm_num))
    · have hle3 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith
      exact hle3.trans (real_cube_le_two_pow_of_le_exp (Nat.cast_nonneg N) hN_exp)
  have hratio := two_mul_div_q_le hK2 hKm
  have hexp : K + 2 ≤ 19 * K := by omega
  have hinv : (2 * (K : ℝ) / (q : ℝ)) ^ K ≤ (1 / (2 : ℝ)) ^ (K + 2) := by
    refine (pow_le_pow_left₀ (by positivity) hratio K).trans ?_
    rw [one_div, inv_pow, ← pow_mul, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hexp)
  calc
    ((N ^ 2 : ℕ) : ℝ) * (2 * (2 * (K : ℝ) / (q : ℝ)) ^ K)
      = 2 * (N : ℝ) ^ 2 * (2 * (K : ℝ) / (q : ℝ)) ^ K := by push_cast; ring
    _ ≤ 2 * (2 : ℝ) ^ K * (1 / (2 : ℝ)) ^ (K + 2) := by gcongr
    _ = 1 / 2 := by
        rw [one_div, inv_pow, show K + 2 = (K + 1) + 1 by ring, pow_add, pow_succ']
        field_simp
    _ < 1 := by norm_num

/-! ### 3. One-Shot Weak and Classical Existence Theorems -/

/-- Canonical bijection `Fin m ≃ D` given `#D = m`. -/
@[expose] noncomputable def canonEquiv {α : Type*} {D : Finset α} {m : ℕ}
    (hm : #D = m) : Fin m ≃ D :=
  (finCongr hm.symm).trans D.equivFin.symm

/-- Definitional unfolding of `canonEquiv`. -/
theorem canonEquiv_def {α : Type*} {D : Finset α} {m : ℕ}
    (hm : #D = m) :
    canonEquiv hm = (finCongr hm.symm).trans D.equivFin.symm :=
  rfl

private lemma isWeakPartialSumSequencing_cast_iff {G : Type*} [AddCommGroup G]
    {N M t : ℕ} (h : N = M) (a : Fin N → G) :
    IsWeakPartialSumSequencing t (a ∘ Fin.cast h.symm) ↔ IsWeakPartialSumSequencing t a := by
  subst h
  rfl

private lemma isPartialSumSequencing_cast_iff {G : Type*} [AddCommGroup G]
    {N M : ℕ} (h : N = M) (a : Fin N → G) :
    IsPartialSumSequencing (a ∘ Fin.cast h.symm) ↔ IsPartialSumSequencing a := by
  subst h
  rfl

private lemma card_singleBadIntervals_le (m_p m m_n t K : ℕ) :
    #((shortProperIntervals t (m_p + 1 * m + m_n)).filter fun lr ↦
      ¬ (let cnt := intervalSliceCount m_p m lr.1 lr.2 (0 : Fin 1)
         cnt = 0 ∨ cnt = m ∨ (m_p ≤ lr.1 ∧ lr.2 < m_p + m) ∨ cnt ≤ K ∨ m - K ≤ cnt)) ≤
      (m + t) * t := by
  let S := (shortProperIntervals t (m_p + 1 * m + m_n)).filter fun lr ↦
    ¬ (let cnt := intervalSliceCount m_p m lr.1 lr.2 (0 : Fin 1)
       cnt = 0 ∨ cnt = m ∨ (m_p ≤ lr.1 ∧ lr.2 < m_p + m) ∨ cnt ≤ K ∨ m - K ≤ cnt)
  let φ : ℕ × ℕ → ℕ × ℕ := fun lr ↦ (lr.1, lr.2 - lr.1)
  have hmem : ∀ lr ∈ S, φ lr ∈ Finset.Ico (m_p - t) (m_p + m) ×ˢ Finset.range t := by
    intro lr hlr
    have hm := Finset.mem_filter.mp hlr
    have hs := mem_shortProperIntervals_iff.mp hm.1
    have hpos : 0 < intervalSliceCount m_p m lr.1 lr.2 (0 : Fin 1) := by
      by_contra h0
      exact hm.2 (Or.inl (by omega))
    have hslice := (intervalSliceCount_pos_iff m_p m lr.1 lr.2 (0 : Fin 1)).mp hpos
    simp only [Fin.val_zero, zero_mul, add_zero, zero_add, one_mul] at hslice
    refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, Finset.mem_range.mpr ?_⟩ <;>
      dsimp only [φ] <;> omega
  have hinj : Set.InjOn φ S := by
    intro a ha b hb hEq
    have hsa := mem_shortProperIntervals_iff.mp (Finset.mem_filter.mp ha).1
    have hsb := mem_shortProperIntervals_iff.mp (Finset.mem_filter.mp hb).1
    dsimp only [φ] at hEq
    have h1 : a.1 = b.1 := (Prod.mk.inj hEq).1
    have h2 : a.2 - a.1 = b.2 - b.1 := (Prod.mk.inj hEq).2
    ext <;> [exact h1; omega]
  have hcard := Finset.card_le_card_of_injOn φ hmem hinj
  rw [Finset.card_product, Nat.card_Ico, Finset.card_range] at hcard
  have hico : m_p + m - (m_p - t) ≤ m + t := by omega
  exact hcard.trans (Nat.mul_le_mul_right t hico)

private lemma sum_filter_revConcatBlocks_eq_intervalSum {G : Type*} [AddCommMonoid G]
    {m_p M q m_n : ℕ} (p : Fin m_p → G) (t : Fin M → Fin q → G) (n : Fin m_n → G) (l r : ℕ) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin (m_p + M * q + m_n) ↦ l ≤ k.1 ∧ k.1 ≤ r),
        revConcatBlocks p t n k) =
      revConcatBlocksIntervalSum p t n l r := by
  classical
  rw [revConcatBlocksIntervalSum_decomp]
  simp only [Finset.sum_filter]
  let g : Fin (m_p + M * q + m_n) → G := fun k ↦
    if l ≤ k.1 ∧ k.1 ≤ r then revConcatBlocks p t n k else 0
  change ∑ k : Fin (m_p + M * q + m_n), g k = _
  rw [Fin.sum_univ_add g, Fin.sum_univ_add (fun u : Fin (m_p + M * q) ↦ g (u.castAdd m_n))]
  have hL : (∑ i : Fin m_p, g ((i.castAdd (M * q)).castAdd m_n)) =
      ∑ i : Fin m_p, if l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r then p i else 0 := by
    let eRev : Fin m_p ≃ Fin m_p := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    rw [← Equiv.sum_comp eRev (fun j : Fin m_p ↦ g ((j.castAdd (M * q)).castAdd m_n))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.rev.1 = m_p - 1 - i.1 := by rw [Fin.val_rev]; omega
    have hlt : ((i.rev.castAdd (M * q)).castAdd m_n).1 < m_p := by
      simp only [Fin.val_castAdd]
      exact i.rev.2
    have hrev_idx : (⟨m_p - 1 - ((i.rev.castAdd (M * q)).castAdd m_n).1, by omega⟩ : Fin m_p) =
        i := by
      ext
      simp only [Fin.val_castAdd, Fin.val_rev]
      have := i.2
      omega
    dsimp only [g, eRev, Equiv.coe_fn_mk]
    simp only [Fin.val_castAdd, hi]
    rw [revConcatBlocks_lt_mp p t n _ hlt, hrev_idx]
  have hM : (∑ u : Fin (M * q), g ((u.natAdd m_p).castAdd m_n)) =
      ∑ idx : Fin M, ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k := by
    rw [← Fintype.sum_equiv finProdFinEquiv
      (fun x : Fin M × Fin q ↦ g (((finProdFinEquiv x).natAdd m_p).castAdd m_n))
      (fun u : Fin (M * q) ↦ g ((u.natAdd m_p).castAdd m_n)) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [← Finset.univ_inter (intervalSliceFinset m_p q l r idx), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hval : (((finProdFinEquiv (idx, k)).natAdd m_p).castAdd m_n).1 =
        m_p + idx.1 * q + k.1 := by
      simp [finProdFinEquiv]; ring
    have hpt : ((finProdFinEquiv (idx, k)).natAdd m_p).castAdd m_n =
        ⟨m_p + idx.1 * q + k.1, by have := idx.2; have := k.2; nlinarith⟩ :=
      Fin.ext hval
    dsimp only [g]
    simp only [hval, mem_intervalSliceFinset_iff]
    rw [hpt, revConcatBlocks_mid]
  have hR : (∑ j : Fin m_n, g (j.natAdd (m_p + M * q))) =
      ∑ j : Fin m_n, if l ≤ m_p + M * q + j.1 ∧ m_p + M * q + j.1 ≤ r then n j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hge : m_p + M * q ≤ (j.natAdd (m_p + M * q)).1 := by simp
    have hsub : (⟨(j.natAdd (m_p + M * q)).1 - (m_p + M * q), by omega⟩ : Fin m_n) = j := by
      ext; simp
    dsimp only [g]
    simp only [Fin.val_natAdd]
    rw [revConcatBlocks_ge_mid p t n _ hge, hsub]
  rw [hL, hM, hR]

private lemma card_union_blocks_eq {k s m : ℕ} {P N A' : Finset (ZMod k)}
    {D : Fin s → Finset (ZMod k)}
    (hPN_disj : Disjoint P N) (hPD : ∀ ℓ : Fin s, Disjoint P (D ℓ) ∧ Disjoint N (D ℓ))
    (hD_pair : Pairwise fun ℓ₁ ℓ₂ : Fin s ↦ Disjoint (D ℓ₁) (D ℓ₂))
    (hunion : P ∪ N ∪ Finset.univ.biUnion D = A') (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) :
    #P + s * m + #N = #A' := by
  have hdisj_PN_D : Disjoint (P ∪ N) (Finset.univ.biUnion D) := by
    rw [Finset.disjoint_biUnion_right]
    intro ℓ _
    exact Finset.disjoint_union_left.mpr ⟨(hPD ℓ).1, (hPD ℓ).2⟩
  have hD_tot : #(Finset.univ.biUnion D) = s * m := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hD_pair hij)]
    simp_rw [hD_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← hunion, Finset.card_union_of_disjoint hdisj_PN_D,
    Finset.card_union_of_disjoint hPN_disj, hD_tot]
  ring

private lemma exists_mem_singleGoodSupport_avoiding {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m q m_p m_n : ℕ} (hq : m = 4 * q) {D₀ : Finset G} (e₀ : Fin m ≃ D₀)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ)
    (hne : (singleGoodSupport hq e₀ p n δ K).Nonempty)
    {J : Finset (ℕ × ℕ)} {E : ℕ × ℕ → Set (SingleVal m)}
    (hunion_lt : (singleMeasure hq e₀ p n δ K).real (⋃ lr ∈ J, E lr) < 1) :
    ∃ c ∈ singleGoodSupport hq e₀ p n δ K, ∀ lr ∈ J, c ∉ E lr := by
  have : MeasureTheory.IsProbabilityMeasure (singleMeasure hq e₀ p n δ K) :=
    isProbabilityMeasure_singleMeasure hq e₀ p n δ hne
  have hcompl_zero : (singleMeasure hq e₀ p n δ K)
      ((singleGoodSupport hq e₀ p n δ K : Set (SingleVal m))ᶜ) = 0 := by
    have heq : (singleGoodSupport hq e₀ p n δ K : Set (SingleVal m))ᶜ =
        ((Finset.univ \ singleGoodSupport hq e₀ p n δ K : Finset (SingleVal m)) :
          Set (SingleVal m)) := by
      ext c
      simp
    rw [singleMeasure_def, heq, ProbabilityTheory.uniformOn_apply_finset]
    have hinter : singleGoodSupport hq e₀ p n δ K ∩
        (Finset.univ \ singleGoodSupport hq e₀ p n δ K) = ∅ := by
      ext c
      simp
    rw [hinter, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
  have hbad_lt : (singleMeasure hq e₀ p n δ K).real
      ((singleGoodSupport hq e₀ p n δ K : Set (SingleVal m))ᶜ ∪ ⋃ lr ∈ J, E lr) < 1 := by
    calc
      (singleMeasure hq e₀ p n δ K).real
          ((singleGoodSupport hq e₀ p n δ K : Set (SingleVal m))ᶜ ∪ ⋃ lr ∈ J, E lr)
        ≤ (singleMeasure hq e₀ p n δ K).real
            ((singleGoodSupport hq e₀ p n δ K : Set (SingleVal m))ᶜ) +
            (singleMeasure hq e₀ p n δ K).real (⋃ lr ∈ J, E lr) :=
          MeasureTheory.measureReal_union_le _ _
      _ = 0 + (singleMeasure hq e₀ p n δ K).real (⋃ lr ∈ J, E lr) := by
          rw [MeasureTheory.measureReal_def, hcompl_zero, ENNReal.toReal_zero]
      _ < 1 := by linarith
  by_contra hnone
  push Not at hnone
  have huniv_sub : (Set.univ : Set (SingleVal m)) ⊆
      (singleGoodSupport hq e₀ p n δ K : Set (SingleVal m))ᶜ ∪ ⋃ lr ∈ J, E lr := by
    intro c _
    by_cases hcs : c ∈ singleGoodSupport hq e₀ p n δ K
    · obtain ⟨lr, hlr, hcE⟩ := hnone c hcs
      exact Or.inr (Set.mem_biUnion hlr hcE)
    · exact Or.inl hcs
  have h1 : (1 : ℝ) ≤ (singleMeasure hq e₀ p n δ K).real
      ((singleGoodSupport hq e₀ p n δ K : Set (SingleVal m))ᶜ ∪ ⋃ lr ∈ J, E lr) := by
    calc
      (1 : ℝ) = (singleMeasure hq e₀ p n δ K).real Set.univ := by simp
      _ ≤ _ := MeasureTheory.measureReal_mono huniv_sub (MeasureTheory.measure_ne_top _ _)
  linarith

private lemma exists_mem_oneShotSupport_avoiding {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q m_p m_n : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs2 : 2 ≤ s)
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ)
    (hne : ∀ v : OneShotCoord s, (oneShotSupport hq hs2 e₀ e_last p n δ K v).Nonempty)
    {J : Finset (ℕ × ℕ)}
    {E : ℕ × ℕ → Set (∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v)}
    (hpos : 0 < (oneShotMeasure hq hs2 e₀ e_last p n δ K).real (⋂ lr ∈ J, (E lr)ᶜ)) :
    ∃ ω ∈ Fintype.piFinset (oneShotSupport hq hs2 e₀ e_last p n δ K),
      ∀ lr ∈ J, ω ∉ E lr := by
  have : MeasureTheory.IsProbabilityMeasure (oneShotMeasure hq hs2 e₀ e_last p n δ K) :=
    isProbabilityMeasure_oneShotMeasure hq hs2 e₀ e_last p n δ hne
  let S := oneShotSupport hq hs2 e₀ e_last p n δ K
  have hcompl_zero : (oneShotMeasure hq hs2 e₀ e_last p n δ K).real
      ((Fintype.piFinset S : Set (∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v))ᶜ) =
      0 := by
    rw [oneShotMeasure_def]
    have heq := measureReal_pi_uniformOn_eq_card_div S hne (fun ω ↦ ω ∉ Fintype.piFinset S)
    have hfilt : (Fintype.piFinset S).filter (fun ω ↦ ω ∉ Fintype.piFinset S) = ∅ := by
      ext ω
      simp
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div] at heq
    exact heq
  have hinter_pos : 0 < (oneShotMeasure hq hs2 e₀ e_last p n δ K).real
      ((⋂ lr ∈ J, (E lr)ᶜ) ∩ (Fintype.piFinset S : Set _)) := by
    have hsub : (⋂ lr ∈ J, (E lr)ᶜ) ⊆
        ((⋂ lr ∈ J, (E lr)ᶜ) ∩ (Fintype.piFinset S : Set _)) ∪
          ((Fintype.piFinset S : Set _)ᶜ) := by
      intro ω hω
      by_cases hπ : ω ∈ Fintype.piFinset S
      · exact Or.inl ⟨hω, hπ⟩
      · exact Or.inr hπ
    have hle := (MeasureTheory.measureReal_mono hsub
        (MeasureTheory.measure_ne_top (oneShotMeasure hq hs2 e₀ e_last p n δ K) _)).trans
      (MeasureTheory.measureReal_union_le _ _)
    linarith
  by_contra hnone
  push Not at hnone
  have hempty : ((⋂ lr ∈ J, (E lr)ᶜ) ∩ (Fintype.piFinset S : Set _)) = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_coe,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hnot hπ
    obtain ⟨lr, hlr, hmem⟩ := hnone ω hπ
    exact hnot lr hlr hmem
  rw [hempty, MeasureTheory.measureReal_empty] at hinter_pos
  exact lt_irrefl _ hinter_pos

private lemma exists_mem_oneShotSupport_avoiding_of_union_lt
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q m_p m_n : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs2 : 2 ≤ s)
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ)
    (hne : ∀ v : OneShotCoord s, (oneShotSupport hq hs2 e₀ e_last p n δ K v).Nonempty)
    {J : Finset (ℕ × ℕ)}
    {E : ℕ × ℕ → Set (∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v)}
    (hunion_lt : (oneShotMeasure hq hs2 e₀ e_last p n δ K).real (⋃ lr ∈ J, E lr) < 1) :
    ∃ ω ∈ Fintype.piFinset (oneShotSupport hq hs2 e₀ e_last p n δ K),
      ∀ lr ∈ J, ω ∉ E lr := by
  have : MeasureTheory.IsProbabilityMeasure (oneShotMeasure hq hs2 e₀ e_last p n δ K) :=
    isProbabilityMeasure_oneShotMeasure hq hs2 e₀ e_last p n δ hne
  have hpos : 0 < (oneShotMeasure hq hs2 e₀ e_last p n δ K).real (⋂ lr ∈ J, (E lr)ᶜ) := by
    have huniv : (Set.univ :
        Set (∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v)) ⊆
        (⋂ lr ∈ J, (E lr)ᶜ) ∪ (⋃ lr ∈ J, E lr) := by
      intro ω _
      by_cases h : ∀ lr ∈ J, ω ∉ E lr
      · exact Or.inl (Set.mem_iInter₂.mpr h)
      · push Not at h
        obtain ⟨lr, hlr, hmem⟩ := h
        exact Or.inr (Set.mem_biUnion hlr hmem)
    have h1 : (1 : ℝ) ≤ (oneShotMeasure hq hs2 e₀ e_last p n δ K).real
        ((⋂ lr ∈ J, (E lr)ᶜ) ∪ (⋃ lr ∈ J, E lr)) := by
      calc
        (1 : ℝ) = (oneShotMeasure hq hs2 e₀ e_last p n δ K).real Set.univ := by simp
        _ ≤ _ := MeasureTheory.measureReal_mono huniv (MeasureTheory.measure_ne_top _ _)
    have hle := h1.trans (MeasureTheory.measureReal_union_le _ _)
    linarith
  exact exists_mem_oneShotSupport_avoiding hq hs2 e₀ e_last p n δ K hne hpos

private lemma oneShot_multi_bounds {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n : ℕ} (hq : m = 4 * q) (hs2 : 2 ≤ s) (hK1 : 1 ≤ K) (hKm_le : 4 * K ≤ m)
    (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    {D : Fin s → Finset G} (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hp_bnd : let Y_p : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) (D ⟨0, by omega⟩)).image (-·) ∪
          (subsetSumsEq (j.1 + 1) (D ⟨s - 1, by omega⟩)).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_p j) : ℝ) ≤
          (#(Y_p j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_p i) : ℝ))
    (hn_bnd : let Y_n : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) (D ⟨s - 1, by omega⟩)).image (-·) ∪
          (subsetSumsEq (j.1 + 1) (D ⟨0, by omega⟩)).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_n j) : ℝ) ≤
          (#(Y_n j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_n i) : ℝ)) :
    Nat.factorial m ≤ 2 * #(headSupport hq (by omega) e₀ p n δ K) ∧
      Nat.factorial m ≤ 2 * #(tailSupport hq (by omega) e_last p n δ K) ∧
      ∀ v : OneShotCoord s, (oneShotSupport hq hs2 e₀ e_last p n δ K v).Nonempty := by
  have hhead := card_headSupport_bounds hq hK1 hKm_le hK_sqrt (by omega)
    (hD_diss ⟨0, by omega⟩) e₀ p n δ hp_bnd hn_bnd (hD_card ⟨s - 1, by omega⟩)
  have htail := card_tailSupport_bounds hq hK1 hKm_le hK_sqrt (by omega)
    (hD_diss ⟨s - 1, by omega⟩) e_last p n δ hp_bnd hn_bnd (hD_card ⟨0, by omega⟩)
  have hne := oneShotSupport_nonempty hq hK1 hKm_le hK_sqrt hs2 hD_card hD_diss e₀ e_last
    p n δ hp_bnd hn_bnd
  exact ⟨hhead.1, htail.1, hne⟩

private lemma singleMeasure_det_prob_eq_zero {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m q K m_p m_n t_weak : ℕ} (hq : m = 4 * q) (hK1 : 1 ≤ K) (hKq : 4 * K ≤ q)
    {D₀ : Finset G} (hD₀ : AddDissociated (D₀ : Set G)) (e₀ : Fin m ≃ D₀)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (hδ_def : δ = ∑ d ∈ D₀, d)
    (hseq : IsWeakPartialSumSequencing t_weak (revConcatMid p δ n))
    (_hsupp_ne : (singleGoodSupport hq e₀ p n δ K).Nonempty)
    {l r : ℕ} (hlr : l ≤ r) (hr : r < m_p + 1 * m + m_n)
    (hlen : r - l + 1 < m_p + 1 * m + m_n) (ht : r - l + 1 ≤ t_weak)
    (hdet : let cnt := intervalSliceCount m_p m l r (0 : Fin 1)
      cnt = 0 ∨ cnt = m ∨ (m_p ≤ l ∧ r < m_p + m) ∨ cnt ≤ K ∨ m - K ≤ cnt) :
    (singleMeasure hq e₀ p n δ K).real
        {c : SingleVal m |
          revConcatBlocksIntervalSum p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n l r = 0} =
      0 := by
  classical
  let E : Set (SingleVal m) :=
    {c : SingleVal m |
      revConcatBlocksIntervalSum p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n l r = 0}
  rw [singleMeasure_def, MeasureTheory.measureReal_def]
  let E_fin : Finset (SingleVal m) := Finset.univ.filter (fun c ↦ c ∈ E)
  have hE_eq : (E_fin : Set (SingleVal m)) = E := by
    ext c
    simp [E_fin]
  change (ProbabilityTheory.uniformOn
    (singleGoodSupport hq e₀ p n δ K : Set (SingleVal m)) E).toReal = 0
  rw [← hE_eq, ProbabilityTheory.uniformOn_apply_finset]
  have hinter : singleGoodSupport hq e₀ p n δ K ∩ E_fin = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rcases Finset.mem_inter.mp hc with ⟨hc_supp, hc_E⟩
    exact oneShotSeqSingle_deterministic_ne_zero hq hK1 hKq hD₀ e₀ hδ_def hseq c
      hc_supp hlr hr hlen ht hdet (Finset.mem_filter.mp hc_E).2
  rw [hinter, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div, ENNReal.toReal_zero]

private lemma isWeakPartialSumSequencing_zero {G : Type*} [AddGroup G] {m : ℕ}
    (a : Fin m → G) : IsWeakPartialSumSequencing 0 a :=
  ⟨fun _ _ _ h ↦ absurd h (by omega), fun _ _ h ↦ absurd h (by omega)⟩

private lemma shortProperIntervals_zero_eq_empty (N : ℕ) :
    shortProperIntervals 0 N = ∅ := by
  ext ⟨l, r⟩
  simp only [mem_shortProperIntervals_iff, Finset.notMem_empty, iff_false]
  omega

/-- **Lemma 2.6**: given `s ≥ 1` dissociated sets `D ℓ` of size `m = 4 * q`,
given sequences `p` and `n` such that `revConcatMid p δ n` is a `t`-weak sequencing (`t ≤ exp
(K / 30)`) and `(p, n)` satisfies the Proposition 2.3 `Y_p, Y_n`-avoidance bounds, establishes
Type II anti-concentration (`s = 1` and `2 ≤ s`), Type I anti-concentration (`s = 1` and `2 ≤ s`),
positive probability of avoiding all short proper zero-sum intervals, and existence of an
acceptable/permissible one-shot realization giving a `t`-weak partial-sum sequencing. -/
theorem lem_oneshot {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K t m_p m_n : ℕ} (hq : m = 4 * q) (hs_pos : 0 < s)
    (hK2 : 2 ≤ K) (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    (ht_exp : (t : ℝ) ≤ Real.exp ((1 / 30 : ℝ) * (K : ℝ)))
    {D : Fin s → Finset G} (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (hD_pair : Pairwise fun ℓ₁ ℓ₂ : Fin s ↦ Disjoint (D ℓ₁) (D ℓ₂))
    (hD_aug_diss : 2 ≤ s → AddDissociated ((D ⟨0, hs_pos⟩ ∪
      D ⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos⟩ ∪ {∑ ℓ : Fin s, ∑ d ∈ D ℓ, d} :
      Finset G) : Set G))
    (p : Fin m_p → G) (n : Fin m_n → G)
    (hseq : IsWeakPartialSumSequencing t (revConcatMid p (∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) n))
    (hp_bnd : let δ : G := ∑ ℓ : Fin s, ∑ d ∈ D ℓ, d
      let Y_p : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) (D ⟨0, hs_pos⟩)).image (-·) ∪
          (subsetSumsEq (j.1 + 1) (D ⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos⟩)).image
            (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_p j) : ℝ) ≤
          (#(Y_p j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_p i) : ℝ))
    (hn_bnd : let δ : G := ∑ ℓ : Fin s, ∑ d ∈ D ℓ, d
      let Y_n : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) (D ⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos⟩)).image (-·) ∪
          (subsetSumsEq (j.1 + 1) (D ⟨0, hs_pos⟩)).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_n j) : ℝ) ≤
          (#(Y_n j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_n i) : ℝ)) :
    let δ : G := ∑ ℓ : Fin s, ∑ d ∈ D ℓ, d
    let e₀ : Fin m ≃ D ⟨0, hs_pos⟩ := canonEquiv (hD_card ⟨0, hs_pos⟩)
    let e_last : Fin m ≃ D ⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos⟩ :=
      canonEquiv (hD_card ⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos⟩)
    (s = 1 →
      (∀ l r : ℕ, l ≤ r → r < m_p + 1 * m + m_n → r - l + 1 < m_p + 1 * m + m_n →
        r - l + 1 ≤ t →
        (singleMeasure hq e₀ p n δ K).real
            {c : SingleVal m |
              revConcatBlocksIntervalSum p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n l r = 0} ≤
          2 * (2 * (K : ℝ) / (m : ℝ)) ^ K) ∧
      (∀ l r : ℕ, l ≤ r → r < m_p + 1 * m + m_n → r - l + 1 < m_p + 1 * m + m_n →
        r - l + 1 ≤ t →
        let cnt := intervalSliceCount m_p m l r (0 : Fin 1)
        ¬ (K ≤ cnt ∧ cnt ≤ m - K) →
        (singleMeasure hq e₀ p n δ K).real
            {c : SingleVal m |
              revConcatBlocksIntervalSum p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n l r = 0} ≤
          2 * (((m + 1 : ℕ) : ℝ) ^ (2 * K)) / (4 : ℝ) ^ q) ∧
      0 < (singleMeasure hq e₀ p n δ K).real
        (⋂ lr ∈ shortProperIntervals t (m_p + 1 * m + m_n),
          {c : SingleVal m |
            revConcatBlocksIntervalSum p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n lr.1 lr.2 =
              0}ᶜ) ∧
      ∃ c ∈ singleGoodSupport hq e₀ p n δ K,
        IsWeakPartialSumSequencing t
          (revConcatBlocks p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n)) ∧
    (∀ (hs2 : 2 ≤ s) (hKq : 4 * K ≤ q),
      (∀ l r : ℕ, l ≤ r → r < m_p + (4 * s) * q + m_n → r - l + 1 < m_p + (4 * s) * q + m_n →
        r - l + 1 ≤ t →
        (IsTypeIIInterval m_p (4 * s) q K l r →
          (oneShotMeasure hq hs2 e₀ e_last p n δ K).real
            (intervalZeroEvent hq hs2 hD_card hD_diss e₀ e_last hKq p n (l, r)) ≤
            2 * (2 * (K : ℝ) / (q : ℝ)) ^ K) ∧
        (¬ IsTypeIIInterval m_p (4 * s) q K l r →
          (oneShotMeasure hq hs2 e₀ e_last p n δ K).real
            (intervalZeroEvent hq hs2 hD_card hD_diss e₀ e_last hKq p n (l, r)) ≤
            2 * (((m + 1 : ℕ) : ℝ) ^ (2 * K)) / (4 : ℝ) ^ q)) ∧
      0 < (oneShotMeasure hq hs2 e₀ e_last p n δ K).real
        (⋂ lr ∈ shortProperIntervals t (m_p + (4 * s) * q + m_n),
          (intervalZeroEvent hq hs2 hD_card hD_diss e₀ e_last hKq p n lr)ᶜ) ∧
      ∃ ω ∈ Fintype.piFinset (oneShotSupport hq hs2 e₀ e_last p n δ K),
        IsWeakPartialSumSequencing t
          (oneShotSeq hq hs2 hD_card hD_diss e₀ e_last hKq p n ω)) := by
  intro δ e₀ e_last
  have hK1 : 1 ≤ K := by omega
  obtain ⟨hKm, hKq_lb, hKm_le⟩ := oneShot_q_lower_bound hq hK1 hK_sqrt
  refine ⟨fun hs1 ↦ ?_, fun hs2 hKq ↦ ?_⟩
  · subst hs1
    let D₀ := D ⟨0, hs_pos⟩
    have hδ_def : δ = ∑ d ∈ D₀, d := by simp [δ, D₀]
    have hD₀ : AddDissociated (D₀ : Set G) := hD_diss ⟨0, hs_pos⟩
    have hlast_eq : (⟨1 - 1, Nat.sub_lt hs_pos Nat.one_pos⟩ : Fin 1) = ⟨0, hs_pos⟩ :=
      Fin.ext rfl
    have hp_bnd' := hp_bnd
    have hn_bnd' := hn_bnd
    rw [hlast_eq] at hp_bnd' hn_bnd'
    have hsupp := card_singleGoodSupport_ge hq hK1 hKm_le hK_sqrt hD₀ e₀ p n δ hp_bnd' hn_bnd'
    have : MeasureTheory.IsProbabilityMeasure (singleMeasure hq e₀ p n δ K) :=
      isProbabilityMeasure_singleMeasure hq e₀ p n δ hsupp.2
    have htype2_s1 : ∀ l r : ℕ, l ≤ r → r < m_p + 1 * m + m_n →
        r - l + 1 < m_p + 1 * m + m_n → r - l + 1 ≤ t →
        (singleMeasure hq e₀ p n δ K).real
            {c : SingleVal m |
              revConcatBlocksIntervalSum p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n l r = 0} ≤
          2 * (2 * (K : ℝ) / (m : ℝ)) ^ K := fun l r hlr hr hlen ht ↦
      (oneShotSingle_prob_le hq hK1 hKq_lb hD₀ e₀ p n δ hδ_def hseq hsupp.1 hsupp.2
        hlr hr hlen ht).2
    have htype1_s1 : ∀ l r : ℕ, l ≤ r → r < m_p + 1 * m + m_n →
        r - l + 1 < m_p + 1 * m + m_n → r - l + 1 ≤ t →
        let cnt := intervalSliceCount m_p m l r (0 : Fin 1)
        ¬ (K ≤ cnt ∧ cnt ≤ m - K) →
        (singleMeasure hq e₀ p n δ K).real
            {c : SingleVal m |
              revConcatBlocksIntervalSum p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n l r = 0} ≤
          2 * (((m + 1 : ℕ) : ℝ) ^ (2 * K)) / (4 : ℝ) ^ q := by
      intro l r hlr hr hlen ht cnt hnot
      have hdet : cnt = 0 ∨ cnt = m ∨ (m_p ≤ l ∧ r < m_p + m) ∨ cnt ≤ K ∨ m - K ≤ cnt := by
        have : cnt < K ∨ m - K < cnt := by omega
        rcases this with h1 | h2
        · exact Or.inr (Or.inr (Or.inr (Or.inl h1.le)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h2.le)))
      rw [singleMeasure_det_prob_eq_zero hq hK1 hKq_lb hD₀ e₀ p n δ hδ_def hseq hsupp.2
        hlr hr hlen ht hdet]
      positivity
    refine ⟨htype2_s1, htype1_s1, ?_⟩
    by_cases ht0 : t = 0
    · subst ht0
      have hpos : 0 < (singleMeasure hq e₀ p n δ K).real
          (⋂ lr ∈ shortProperIntervals 0 (m_p + 1 * m + m_n),
            {c : SingleVal m |
              revConcatBlocksIntervalSum p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n lr.1 lr.2 =
                0}ᶜ) := by
        rw [shortProperIntervals_zero_eq_empty]
        simp
      obtain ⟨c, hc⟩ := hsupp.2
      exact ⟨hpos, c, hc, isWeakPartialSumSequencing_zero _⟩
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      let J := shortProperIntervals t (m_p + 1 * m + m_n)
      let E : ℕ × ℕ → Set (SingleVal m) := fun lr ↦
        {c : SingleVal m |
          revConcatBlocksIntervalSum p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n lr.1 lr.2 = 0}
      let J_bad := J.filter fun lr ↦
        ¬ (let cnt := intervalSliceCount m_p m lr.1 lr.2 (0 : Fin 1)
           cnt = 0 ∨ cnt = m ∨ (m_p ≤ lr.1 ∧ lr.2 < m_p + m) ∨ cnt ≤ K ∨ m - K ≤ cnt)
      have hunion_lt : (singleMeasure hq e₀ p n δ K).real (⋃ lr ∈ J_bad, E lr) < 1 := by
        calc
          (singleMeasure hq e₀ p n δ K).real (⋃ lr ∈ J_bad, E lr)
            ≤ ∑ lr ∈ J_bad, (singleMeasure hq e₀ p n δ K).real (E lr) :=
              MeasureTheory.measureReal_biUnion_finset_le J_bad E
          _ ≤ ∑ _lr ∈ J_bad, 2 * (2 * (K : ℝ) / (m : ℝ)) ^ K := by
              refine Finset.sum_le_sum fun lr hlr ↦ ?_
              have hs_lr := mem_shortProperIntervals_iff.mp (Finset.mem_filter.mp hlr).1
              exact htype2_s1 lr.1 lr.2 hs_lr.1 hs_lr.2.1 hs_lr.2.2.1 hs_lr.2.2.2
          _ = (#J_bad : ℝ) * (2 * (2 * (K : ℝ) / (m : ℝ)) ^ K) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((m + t) * t : ℕ) : ℝ) * (2 * (2 * (K : ℝ) / (m : ℝ)) ^ K) := by
              gcongr
              exact card_singleBadIntervals_le m_p m m_n t K
          _ < 1 := singleBad_union_bound hq hK2 hKm ht_exp
      have hJ_sdiff_zero : ∑ lr ∈ J \ J_bad, (singleMeasure hq e₀ p n δ K).real (E lr) = 0 := by
        refine Finset.sum_eq_zero fun lr hlr ↦ ?_
        rcases Finset.mem_sdiff.mp hlr with ⟨hlrJ, hlr_not⟩
        have hs_lr := mem_shortProperIntervals_iff.mp hlrJ
        have hdet : let cnt := intervalSliceCount m_p m lr.1 lr.2 (0 : Fin 1)
            cnt = 0 ∨ cnt = m ∨ (m_p ≤ lr.1 ∧ lr.2 < m_p + m) ∨ cnt ≤ K ∨ m - K ≤ cnt := by
          by_contra hnot
          exact hlr_not (Finset.mem_filter.mpr ⟨hlrJ, hnot⟩)
        exact singleMeasure_det_prob_eq_zero hq hK1 hKq_lb hD₀ e₀ p n δ hδ_def hseq hsupp.2
          hs_lr.1 hs_lr.2.1 hs_lr.2.2.1 hs_lr.2.2.2 hdet
      have hunion_all_lt : (singleMeasure hq e₀ p n δ K).real (⋃ lr ∈ J, E lr) < 1 := by
        have hsub : (⋃ lr ∈ J, E lr) ⊆ (⋃ lr ∈ J_bad, E lr) ∪ (⋃ lr ∈ J \ J_bad, E lr) := by
          intro c hc
          rcases Set.mem_iUnion₂.mp hc with ⟨lr, hlrJ, hcE⟩
          by_cases hbad : lr ∈ J_bad
          · exact Or.inl (Set.mem_iUnion₂.mpr ⟨lr, hbad, hcE⟩)
          · exact Or.inr (Set.mem_iUnion₂.mpr ⟨lr, Finset.mem_sdiff.mpr ⟨hlrJ, hbad⟩, hcE⟩)
        have hle := (MeasureTheory.measureReal_mono hsub
            (MeasureTheory.measure_ne_top (singleMeasure hq e₀ p n δ K) _)).trans
          (MeasureTheory.measureReal_union_le _ _)
        have hsdiff_le : (singleMeasure hq e₀ p n δ K).real (⋃ lr ∈ J \ J_bad, E lr) ≤ 0 :=
          (MeasureTheory.measureReal_biUnion_finset_le (J \ J_bad) E).trans_eq hJ_sdiff_zero
        linarith
      have hpos : 0 < (singleMeasure hq e₀ p n δ K).real (⋂ lr ∈ J, (E lr)ᶜ) := by
        have huniv : (Set.univ : Set (SingleVal m)) ⊆
            (⋂ lr ∈ J, (E lr)ᶜ) ∪ (⋃ lr ∈ J, E lr) := by
          intro c _
          by_cases h : ∀ lr ∈ J, c ∉ E lr
          · exact Or.inl (Set.mem_iInter₂.mpr h)
          · push Not at h
            obtain ⟨lr, hlr, hmem⟩ := h
            exact Or.inr (Set.mem_biUnion hlr hmem)
        have h1 : (1 : ℝ) ≤ (singleMeasure hq e₀ p n δ K).real
            ((⋂ lr ∈ J, (E lr)ᶜ) ∪ (⋃ lr ∈ J, E lr)) := by
          calc
            (1 : ℝ) = (singleMeasure hq e₀ p n δ K).real Set.univ := by simp
            _ ≤ _ := MeasureTheory.measureReal_mono huniv
                (MeasureTheory.measure_ne_top (singleMeasure hq e₀ p n δ K) _)
        have hle := h1.trans (MeasureTheory.measureReal_union_le _ _)
        linarith
      obtain ⟨c, hc_supp, hc_avoid⟩ :=
        exists_mem_singleGoodSupport_avoiding hq e₀ p n δ K hsupp.2 hunion_lt
      refine ⟨hpos, c, hc_supp, ?_⟩
      rw [isWeakPartialSumSequencing_iff_forall_subinterval]
      intro l r hlr hr hlen hlt_t
      rw [sum_filter_revConcatBlocks_eq_intervalSum]
      by_cases hdet :
          let cnt := intervalSliceCount m_p m l r (0 : Fin 1)
          cnt = 0 ∨ cnt = m ∨ (m_p ≤ l ∧ r < m_p + m) ∨ cnt ≤ K ∨ m - K ≤ cnt
      · exact oneShotSeqSingle_deterministic_ne_zero hq hK1 hKq_lb hD₀ e₀ hδ_def hseq c hc_supp
          hlr hr hlen hlt_t hdet
      · exact hc_avoid (l, r)
          (Finset.mem_filter.mpr ⟨mem_shortProperIntervals_iff.mpr ⟨hlr, hr, hlen, hlt_t⟩, hdet⟩)
  · obtain ⟨hhead, htail, hne⟩ := oneShot_multi_bounds hq hs2 hK1 hKm_le hK_sqrt hD_card hD_diss
      e₀ e_last p n δ hp_bnd hn_bnd
    have : MeasureTheory.IsProbabilityMeasure (oneShotMeasure hq hs2 e₀ e_last p n δ K) :=
      isProbabilityMeasure_oneShotMeasure hq hs2 e₀ e_last p n δ hne
    have hbounds : ∀ l r : ℕ, l ≤ r → r < m_p + (4 * s) * q + m_n →
        r - l + 1 < m_p + (4 * s) * q + m_n → r - l + 1 ≤ t →
        (IsTypeIIInterval m_p (4 * s) q K l r →
          (oneShotMeasure hq hs2 e₀ e_last p n δ K).real
            (intervalZeroEvent hq hs2 hD_card hD_diss e₀ e_last hKq p n (l, r)) ≤
            2 * (2 * (K : ℝ) / (q : ℝ)) ^ K) ∧
        (¬ IsTypeIIInterval m_p (4 * s) q K l r →
          (oneShotMeasure hq hs2 e₀ e_last p n δ K).real
            (intervalZeroEvent hq hs2 hD_card hD_diss e₀ e_last hKq p n (l, r)) ≤
            2 * (((m + 1 : ℕ) : ℝ) ^ (2 * K)) / (4 : ℝ) ^ q) :=
      fun l r hlr hr hlen ht ↦
        ⟨fun ht2 ↦ (oneShot_typeII_prob_le hq hK1 hKq hs2 hD_card hD_diss e₀ e_last p n δ
            hhead htail hne ht2).2,
         fun hn2 ↦ oneShot_typeI_prob_le hq hK1 hKq hs2 hD_card hD_diss hD_pair e₀ e_last p n δ
            rfl (hD_aug_diss hs2) hseq hhead htail hne hlr hr hlen ht hn2⟩
    refine ⟨hbounds, ?_⟩
    by_cases ht0 : t = 0
    · subst ht0
      have hpos : 0 < (oneShotMeasure hq hs2 e₀ e_last p n δ K).real
          (⋂ lr ∈ shortProperIntervals 0 (m_p + (4 * s) * q + m_n),
            (intervalZeroEvent hq hs2 hD_card hD_diss e₀ e_last hKq p n lr)ᶜ) := by
        rw [shortProperIntervals_zero_eq_empty]
        simp
      have hpi_ne : (Fintype.piFinset (oneShotSupport hq hs2 e₀ e_last p n δ K)).Nonempty :=
        ⟨fun v ↦ (hne v).choose, Fintype.mem_piFinset.mpr fun v ↦ (hne v).choose_spec⟩
      obtain ⟨ω, hω⟩ := hpi_ne
      exact ⟨hpos, ω, hω, isWeakPartialSumSequencing_zero _⟩
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      let J := shortProperIntervals t (m_p + (4 * s) * q + m_n)
      let prob_bnd : ℝ := 2 * (2 * (K : ℝ) / (q : ℝ)) ^ K
      have hp_ev : ∀ lr ∈ J, (oneShotMeasure hq hs2 e₀ e_last p n δ K).real
          (intervalZeroEvent hq hs2 hD_card hD_diss e₀ e_last hKq p n lr) ≤ prob_bnd := by
        intro lr hlr
        have hs_lr := mem_shortProperIntervals_iff.mp hlr
        by_cases htype2 : IsTypeIIInterval m_p (4 * s) q K lr.1 lr.2
        · exact (hbounds lr.1 lr.2 hs_lr.1 hs_lr.2.1 hs_lr.2.2.1 hs_lr.2.2.2).1 htype2
        · exact ((hbounds lr.1 lr.2 hs_lr.1 hs_lr.2.1 hs_lr.2.2.1 hs_lr.2.2.2).2 htype2).trans
            (typeI_prob_le_typeII_bound hq hK2 hKm)
      have hdep := isEventDependencyDigraph_oneShot hq hs2 hD_card hD_diss e₀ e_last hKq p n δ hne
      have hdeg : ∀ lr ∈ J, ((intervalDepDigraph hs2 m_p q).outNeighborFinsetIn J lr).card ≤
          24 * t ^ 2 * q + 24 * t ^ 3 := fun lr hlr ↦
        card_outNeighborFinsetIn_intervalDepDigraph_le hs2 m_p q m_n t lr hlr
      have hlll_pos := ProbabilityTheory.symmetric_lovasz_local_lemma_exp_pos hdep hp_ev hdeg
        (lll_critical_bound hK2 hKm ht1 ht_exp)
      obtain ⟨ω, hω_supp, hω_avoid⟩ :=
        exists_mem_oneShotSupport_avoiding hq hs2 e₀ e_last p n δ K hne hlll_pos
      refine ⟨hlll_pos, ω, hω_supp, ?_⟩
      rw [oneShotSeq_eq, isWeakPartialSumSequencing_iff_forall_subinterval]
      intro l r hlr hr hlen hlt_t
      have hne0 := hω_avoid (l, r) (mem_shortProperIntervals_iff.mpr ⟨hlr, hr, hlen, hlt_t⟩)
      rw [mem_intervalZeroEvent_iff] at hne0
      dsimp only at hne0
      rwa [sum_filter_revConcatBlocks_eq_intervalSum]

/-- **One-Shot `t`-Weak Sequencing Theorem (`0 < s`, Lemma 2.6(3))**: given a valid structural
decomposition `(P, N, D)` in `ZMod k` with `0 < s`, block size `m = 4 * q`, and `K ≥ 2`
satisfying `(K : ℝ) ≤ (1 / 2000) * m ^ (1 / 2)` and `(t : ℝ) ≤ exp (K / 30)`, there exist a
permutation/splitting realization producing a `t`-weak sequencing of `A' = P ∪ N ∪ ⋃ j, D j`. -/
theorem oneShot_exists_weakSequencing {k s m q K t : ℕ} (hk : 2 ≤ k) (hq : m = 4 * q)
    (hs_pos : 0 < s) (hK2 : 2 ≤ K) (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    (ht_exp : (t : ℝ) ≤ Real.exp ((1 / 30 : ℝ) * (K : ℝ)))
    {P N A' : Finset (ZMod k)} {D : Fin s → Finset (ZMod k)}
    (hPN_disj : Disjoint P N) (hPD : ∀ ℓ : Fin s, Disjoint P (D ℓ) ∧ Disjoint N (D ℓ))
    (hD_pair : Pairwise fun ℓ₁ ℓ₂ : Fin s ↦ Disjoint (D ℓ₁) (D ℓ₂))
    (hunion : P ∪ N ∪ Finset.univ.biUnion D = A')
    (hP : ∀ x ∈ P, 0 < x.valMinAbs ∧ (x.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ)))
    (hN : ∀ y ∈ N, -((k : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (y.valMinAbs : ℝ) ∧ y.valMinAbs < 0)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set (ZMod k)))
    (hδ_abs : |(∑ ℓ : Fin s, ∑ d ∈ D ℓ, d).valMinAbs| * 4 < (k : ℤ))
    (hδ_ne0 : (∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) ≠ 0)
    (hδ_not_P : -(∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) ∉ P)
    (hδ_not_N : -(∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) ∉ N)
    (hδ_sum_P : N.Nonempty → (∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) ≠ -∑ x ∈ P, x)
    (hδ_sum_N : P.Nonempty → (∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) ≠ -∑ x ∈ N, x)
    (hD_aug_diss : 2 ≤ s → AddDissociated ((D ⟨0, hs_pos⟩ ∪
      D ⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos⟩ ∪ {∑ ℓ : Fin s, ∑ d ∈ D ℓ, d} :
      Finset (ZMod k)) : Set (ZMod k))) :
    A'.IsWeakSequenceable t := by
  have hK1 : 1 ≤ K := by omega
  obtain ⟨_, hKq, _⟩ := oneShot_q_lower_bound hq hK1 hK_sqrt
  let δ : ZMod k := ∑ ℓ : Fin s, ∑ d ∈ D ℓ, d
  obtain ⟨p, n, hp_ord, hn_ord, hseq, hp_bnd, hn_bnd⟩ :=
    exists_ordered_P_N_of_structure hk hs_pos P N D hP hN hδ_abs hδ_ne0 hδ_not_P
      hδ_not_N hδ_sum_P hδ_sum_N
  have hseq_weak : IsWeakPartialSumSequencing t (revConcatMid p δ n) :=
    isWeakPartialSumSequencing_of_isPartialSumSequencing t hseq
  obtain ⟨hs1_spec, hs2_spec⟩ :=
    lem_oneshot hq hs_pos hK2 hK_sqrt ht_exp hD_card hD_diss hD_pair hD_aug_diss p n
      hseq_weak hp_bnd hn_bnd
  let e₀ : Fin m ≃ D ⟨0, hs_pos⟩ := canonEquiv (hD_card ⟨0, hs_pos⟩)
  have hcardA := card_union_blocks_eq hPN_disj hPD hD_pair hunion hD_card
  rcases Nat.eq_or_lt_of_le hs_pos with h1 | hs2
  · subst h1
    obtain ⟨_, _, _, c, _, hc_weak⟩ := hs1_spec rfl
    have hcard_eq : #P + 1 * m + #N = #A' := by simpa using hcardA
    refine ⟨oneShotSeqSingle e₀ p n c ∘ Fin.cast hcard_eq.symm,
      oneShotSeqSingle_isOrdering e₀ hp_ord hn_ord hPN_disj (hPD _).1 (hPD _).2
        (by simpa using hunion) hcard_eq c, ?_⟩
    rw [isWeakPartialSumSequencing_cast_iff hcard_eq, oneShotSeqSingle_eq]
    exact hc_weak
  · let e_last : Fin m ≃ D ⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos⟩ :=
      canonEquiv (hD_card ⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos⟩)
    obtain ⟨_, _, ω, _, hω_weak⟩ := hs2_spec hs2 hKq
    have hcard_eq : #P + (4 * s) * q + #N = #A' := by
      rw [show (4 * s) * q = s * m by rw [hq]; ring]
      exact hcardA
    refine ⟨oneShotSeq hq hs2 hD_card hD_diss e₀ e_last hKq p n ω ∘ Fin.cast hcard_eq.symm,
      oneShotSeq_isOrdering hq hs2 hD_card hD_diss hD_pair e₀ e_last hKq hp_ord hn_ord
        hPN_disj hPD hunion hcard_eq ω, ?_⟩
    rw [isWeakPartialSumSequencing_cast_iff hcard_eq]
    exact hω_weak

/-- **Classical Full-Sequencing Existence Theorem (`0 < s`, Section 3)**: under a structural
decomposition `(P, N, D)` with `0 < s`, `m = 4 * q`, `K ≥ 2`, `(K : ℝ) ≤ (1 / 2000) * m ^ (1 / 2)`,
and `(#A' : ℝ) ≤ exp (K / 30)`, a union bound over all `properIntervals #A'` yields full
partial-sum sequenceability `A'.IsSequenceable`. -/
theorem oneShot_exists_sequencing {k s m q K : ℕ} (hk : 2 ≤ k) (hq : m = 4 * q) (hs_pos : 0 < s)
    (hK2 : 2 ≤ K) (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    {P N A' : Finset (ZMod k)} {D : Fin s → Finset (ZMod k)}
    (hA'_exp : (#A' : ℝ) ≤ Real.exp ((1 / 30 : ℝ) * (K : ℝ)))
    (hPN_disj : Disjoint P N) (hPD : ∀ ℓ : Fin s, Disjoint P (D ℓ) ∧ Disjoint N (D ℓ))
    (hD_pair : Pairwise fun ℓ₁ ℓ₂ : Fin s ↦ Disjoint (D ℓ₁) (D ℓ₂))
    (hunion : P ∪ N ∪ Finset.univ.biUnion D = A')
    (hP : ∀ x ∈ P, 0 < x.valMinAbs ∧ (x.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ)))
    (hN : ∀ y ∈ N, -((k : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (y.valMinAbs : ℝ) ∧ y.valMinAbs < 0)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set (ZMod k)))
    (hδ_abs : |(∑ ℓ : Fin s, ∑ d ∈ D ℓ, d).valMinAbs| * 4 < (k : ℤ))
    (hδ_ne0 : (∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) ≠ 0)
    (hδ_not_P : -(∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) ∉ P)
    (hδ_not_N : -(∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) ∉ N)
    (hδ_sum_P : N.Nonempty → (∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) ≠ -∑ x ∈ P, x)
    (hδ_sum_N : P.Nonempty → (∑ ℓ : Fin s, ∑ d ∈ D ℓ, d) ≠ -∑ x ∈ N, x)
    (hD_aug_diss : 2 ≤ s → AddDissociated ((D ⟨0, hs_pos⟩ ∪
      D ⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos⟩ ∪ {∑ ℓ : Fin s, ∑ d ∈ D ℓ, d} :
      Finset (ZMod k)) : Set (ZMod k))) :
    A'.IsSequenceable := by
  have hK1 : 1 ≤ K := by omega
  obtain ⟨hKm, hKq, hKm_le⟩ := oneShot_q_lower_bound hq hK1 hK_sqrt
  let δ : ZMod k := ∑ ℓ : Fin s, ∑ d ∈ D ℓ, d
  obtain ⟨p, n, hp_ord, hn_ord, hseq, hp_bnd, hn_bnd⟩ :=
    exists_ordered_P_N_of_structure hk hs_pos P N D hP hN hδ_abs hδ_ne0 hδ_not_P
      hδ_not_N hδ_sum_P hδ_sum_N
  let e₀ : Fin m ≃ D ⟨0, hs_pos⟩ := canonEquiv (hD_card ⟨0, hs_pos⟩)
  have hcardA := card_union_blocks_eq hPN_disj hPD hD_pair hunion hD_card
  rcases Nat.eq_or_lt_of_le hs_pos with h1 | hs2
  · subst h1
    let D₀ := D ⟨0, by decide⟩
    have hδ_def : δ = ∑ d ∈ D₀, d := by simp [δ, D₀]
    have hD₀ : AddDissociated (D₀ : Set (ZMod k)) := hD_diss ⟨0, by decide⟩
    have hlast_eq : (⟨1 - 1, Nat.sub_lt hs_pos Nat.one_pos⟩ : Fin 1) = ⟨0, hs_pos⟩ :=
      Fin.ext rfl
    rw [hlast_eq] at hp_bnd hn_bnd
    have hsupp := card_singleGoodSupport_ge hq hK1 hKm_le hK_sqrt hD₀ e₀ p n δ hp_bnd hn_bnd
    have : MeasureTheory.IsProbabilityMeasure (singleMeasure hq e₀ p n δ K) :=
      isProbabilityMeasure_singleMeasure hq e₀ p n δ hsupp.2
    let J := properIntervals (#P + 1 * m + #N)
    let E : ℕ × ℕ → Set (SingleVal m) := fun lr ↦
      {c : SingleVal m |
        revConcatBlocksIntervalSum p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n lr.1 lr.2 = 0}
    have hcard_eq : #P + 1 * m + #N = #A' := by simpa using hcardA
    have hqm : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : q ≤ m)
    have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by nlinarith : 0 < q)
    have hseq_weak := isWeakPartialSumSequencing_of_isPartialSumSequencing (#P + 1 * m + #N) hseq
    have hunion_lt : (singleMeasure hq e₀ p n δ K).real (⋃ lr ∈ J, E lr) < 1 := by
      calc
        (singleMeasure hq e₀ p n δ K).real (⋃ lr ∈ J, E lr)
          ≤ ∑ lr ∈ J, (singleMeasure hq e₀ p n δ K).real (E lr) :=
            MeasureTheory.measureReal_biUnion_finset_le J E
        _ ≤ ∑ _lr ∈ J, 2 * (2 * (K : ℝ) / (m : ℝ)) ^ K := by
            refine Finset.sum_le_sum fun lr hlr ↦ ?_
            have hs_lr := mem_properIntervals_iff.mp hlr
            exact (oneShotSingle_prob_le hq hK1 hKq hD₀ e₀ p n δ hδ_def hseq_weak hsupp.1 hsupp.2
              hs_lr.1 hs_lr.2.1 hs_lr.2.2 hs_lr.2.2.le).2
        _ = (#J : ℝ) * (2 * (2 * (K : ℝ) / (m : ℝ)) ^ K) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((#A' ^ 2 : ℕ) : ℝ) * (2 * (2 * (K : ℝ) / (q : ℝ)) ^ K) := by
            refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
            · exact_mod_cast (card_properIntervals_le (#P + 1 * m + #N)).trans (by rw [hcard_eq])
            · gcongr
        _ < 1 := classic_union_bound hK2 hKm hA'_exp
    obtain ⟨c, _, hc_avoid⟩ :=
      exists_mem_singleGoodSupport_avoiding hq e₀ p n δ K hsupp.2 hunion_lt
    refine ⟨oneShotSeqSingle e₀ p n c ∘ Fin.cast hcard_eq.symm,
      oneShotSeqSingle_isOrdering e₀ hp_ord hn_ord hPN_disj (hPD _).1 (hPD _).2
        (by simpa using hunion) hcard_eq c, ?_⟩
    rw [isPartialSumSequencing_cast_iff hcard_eq, oneShotSeqSingle_eq,
      isPartialSumSequencing_iff_forall_subinterval]
    intro l r hlr hr hlen
    rw [sum_filter_revConcatBlocks_eq_intervalSum]
    exact hc_avoid (l, r) (mem_properIntervals_iff.mpr ⟨hlr, hr, hlen⟩)
  · let e_last : Fin m ≃ D ⟨s - 1, by omega⟩ := canonEquiv (hD_card ⟨s - 1, by omega⟩)
    obtain ⟨hhead, htail, hne⟩ := oneShot_multi_bounds hq hs2 hK1 hKm_le hK_sqrt hD_card hD_diss
      e₀ e_last p n δ hp_bnd hn_bnd
    have : MeasureTheory.IsProbabilityMeasure (oneShotMeasure hq hs2 e₀ e_last p n δ K) :=
      isProbabilityMeasure_oneShotMeasure hq hs2 e₀ e_last p n δ hne
    let Ntot := #P + (4 * s) * q + #N
    let J := properIntervals Ntot
    have hcard_eq : Ntot = #A' := by
      dsimp [Ntot]
      rw [show (4 * s) * q = s * m by rw [hq]; ring]
      exact hcardA
    have hseq_weak := isWeakPartialSumSequencing_of_isPartialSumSequencing Ntot hseq
    let prob_bnd : ℝ := 2 * (2 * (K : ℝ) / (q : ℝ)) ^ K
    have hp_ev : ∀ lr ∈ J, (oneShotMeasure hq hs2 e₀ e_last p n δ K).real
        (intervalZeroEvent hq hs2 hD_card hD_diss e₀ e_last hKq p n lr) ≤ prob_bnd := by
      intro lr hlr
      have hs_lr := mem_properIntervals_iff.mp hlr
      by_cases htype2 : IsTypeIIInterval (#P) (4 * s) q K lr.1 lr.2
      · exact (oneShot_typeII_prob_le hq hK1 hKq hs2 hD_card hD_diss e₀ e_last p n δ
          hhead htail hne htype2).2
      · have hI := oneShot_typeI_prob_le hq hK1 hKq hs2 hD_card hD_diss hD_pair e₀ e_last p n δ
          rfl (hD_aug_diss hs2) hseq_weak hhead htail hne hs_lr.1 hs_lr.2.1 hs_lr.2.2
          hs_lr.2.2.le htype2
        exact hI.trans (typeI_prob_le_typeII_bound hq hK2 hKm)
    have hunion_lt : (oneShotMeasure hq hs2 e₀ e_last p n δ K).real
        (⋃ lr ∈ J, intervalZeroEvent hq hs2 hD_card hD_diss e₀ e_last hKq p n lr) < 1 := by
      calc
        (oneShotMeasure hq hs2 e₀ e_last p n δ K).real
            (⋃ lr ∈ J, intervalZeroEvent hq hs2 hD_card hD_diss e₀ e_last hKq p n lr)
          ≤ ∑ lr ∈ J, (oneShotMeasure hq hs2 e₀ e_last p n δ K).real
              (intervalZeroEvent hq hs2 hD_card hD_diss e₀ e_last hKq p n lr) :=
            MeasureTheory.measureReal_biUnion_finset_le J _
        _ ≤ ∑ _lr ∈ J, prob_bnd := Finset.sum_le_sum hp_ev
        _ = (#J : ℝ) * prob_bnd := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((#A' ^ 2 : ℕ) : ℝ) * prob_bnd := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (card_properIntervals_le Ntot).trans (by rw [hcard_eq])
        _ < 1 := classic_union_bound hK2 hKm hA'_exp
    obtain ⟨ω, _, hω_avoid⟩ :=
      exists_mem_oneShotSupport_avoiding_of_union_lt hq hs2 e₀ e_last p n δ K hne hunion_lt
    refine ⟨oneShotSeq hq hs2 hD_card hD_diss e₀ e_last hKq p n ω ∘ Fin.cast hcard_eq.symm,
      oneShotSeq_isOrdering hq hs2 hD_card hD_diss hD_pair e₀ e_last hKq hp_ord hn_ord
        hPN_disj hPD hunion hcard_eq ω, ?_⟩
    rw [isPartialSumSequencing_cast_iff hcard_eq, oneShotSeq_eq,
      isPartialSumSequencing_iff_forall_subinterval]
    intro l r hlr hr hlen
    have hne0 := hω_avoid (l, r) (mem_properIntervals_iff.mpr ⟨hlr, hr, hlen⟩)
    rw [mem_intervalZeroEvent_iff] at hne0
    dsimp only at hne0
    rwa [sum_filter_revConcatBlocks_eq_intervalSum]

end Papers.arxiv_2602_19989
