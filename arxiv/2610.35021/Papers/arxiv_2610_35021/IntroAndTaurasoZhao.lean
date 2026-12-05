module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat, "Multiple
   harmonic star sums involving central binomial coefficients as weights", arXiv:2610.35021
   (v1), https://arxiv.org/abs/2610.35021. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35021.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Introductory Star Identities and Tauraso–Zhao Evaluations (`arXiv:2610.35021v1`)

Formalizes the background multiple harmonic star and multiple $t$-harmonic star identities from
Section 1 and the Tauraso–Zhao weighted star sum identities from Section 4 Item 1 of Karl Dilcher
and Christophe Vignat, *Multiple harmonic star sums involving central binomial coefficients as
weights* (`arXiv:2610.35021v1`, `harmonic4.tex`), all proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_35021.eq_1_5`: closed-form alternating binomial sum for
  $H_n^\star(\{2\}^r)$.
- `Papers.arxiv_2610_35021.eq_1_6_literal_false`,
  `Papers.arxiv_2610_35021.eq_1_6_even_pow_false`,
  `Papers.arxiv_2610_35021.eq_1_6_repaired`: refutations of the literal printed formula and its
  even-exponent variant for $t_n^\star(\{2\}^r)$, together with the sharp repaired evaluation.
- `Papers.arxiv_2610_35021.eq_5_1`, `Papers.arxiv_2610_35021.eq_5_1_monotone`: Tauraso–Zhao
  polynomial weighted multiple harmonic star identity over any field of characteristic zero.
- `Papers.arxiv_2610_35021.eq_5_2_literal_false`,
  `Papers.arxiv_2610_35021.eq_5_2_repaired`: refutation of the sign-flipped literal formula for
  $H_n^\star(\{1\}^r)$ and its sharp repair.
- `Papers.arxiv_2610_35021.eq_5_3_literal_false`, `Papers.arxiv_2610_35021.eq_5_3_base`,
  `Papers.arxiv_2610_35021.eq_5_3_succ`, `Papers.arxiv_2610_35021.eq_5_3_repaired`: refutation
  of the sign-flipped literal second Tauraso–Zhao identity together with the recursive and
  monotone-tuple forms of its sharp repair.

## Source correspondence

- Equation `\eqref{1.5}` (`harmonic4.tex:116-118`): `eq_1_5`.
- Equation `\eqref{1.6}` (`harmonic4.tex:120-123`): `eq_1_6_literal_false`,
  `eq_1_6_even_pow_false`, `eq_1_6_repaired`.
- Equation `\eqref{5.1}` (`harmonic4.tex:343-346`): `eq_5_1`, `eq_5_1_monotone`.
- Equation `\eqref{5.2}` (`harmonic4.tex:349-351`): `eq_5_2_literal_false`, `eq_5_2_repaired`.
- Equation `\eqref{5.3}` (`harmonic4.tex:355-359`): `eq_5_3_literal_false`, `eq_5_3_base`,
  `eq_5_3_succ`, `eq_5_3_repaired`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2610_35021/README.md` for details of the
typographical discrepancies in `\eqref{1.6}`, `\eqref{5.2}`, and `\eqref{5.3}`.
-/

public section

namespace Papers.arxiv_2610_35021

open Finset

section SharedBinomialHelpers

private lemma alternating_choose_sum_eq_zero {K : Type*} [Ring K] {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ Finset.range (n + 1), (-1 : K) ^ j * (n.choose j : K) = 0 := by
  have h := (Commute.add_pow (Commute.neg_one_left (1 : K)) n).symm
  have hzero : (-1 + 1 : K) ^ n = 0 := by simp [hn.ne']
  rw [hzero] at h
  simpa using h

private lemma choose_mul_succ_eq_succ_mul (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  by_cases hkn : k ≤ n
  · have hsym1 : (n + 1).choose (k + 1) = (n + 1).choose (n - k) := by
      rw [← Nat.choose_symm (by omega : k + 1 ≤ n + 1)]
      congr 1
      omega
    have hsym2 : n.choose k = n.choose (n - k) := (Nat.choose_symm hkn).symm
    have hmul := Nat.choose_mul_succ_eq n (n - k)
    rw [hsym1, hsym2]
    have hsub : n + 1 - (n - k) = k + 1 := by omega
    rw [hsub] at hmul
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1),
      Nat.choose_eq_zero_of_lt (by omega : n < k), mul_zero, mul_zero]

private lemma choose_succ_sub_cast {K : Type*} [Ring K] (n k : ℕ) (hk : 1 ≤ k) :
    ((n + 1).choose k : K) - (n.choose k : K) = (n.choose (k - 1) : K) := by
  have hnat : n.choose (k - 1) + n.choose k = (n + 1).choose k := by
    simpa [show k - 1 + 1 = k by omega] using (Nat.choose_succ_succ n (k - 1)).symm
  have hcast : (n.choose (k - 1) : K) + (n.choose k : K) = ((n + 1).choose k : K) := by
    rw [← Nat.cast_add, hnat]
  exact sub_eq_iff_eq_add.mpr hcast.symm

private lemma neg_one_pow_sq {K : Type*} [Ring K] (j : ℕ) :
    (-1 : K) ^ j * (-1 : K) ^ j = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  simp

private lemma neg_one_pow_sub {K : Type*} [Ring K] {a b : ℕ} (hba : b ≤ a) :
    (-1 : K) ^ (a - b) = (-1 : K) ^ a * (-1 : K) ^ b := by
  calc
    (-1 : K) ^ (a - b) = (-1 : K) ^ (a - b) * ((-1 : K) ^ b * (-1 : K) ^ b) := by
      rw [neg_one_pow_sq, mul_one]
    _ = ((-1 : K) ^ (a - b) * (-1 : K) ^ b) * (-1 : K) ^ b := by rw [mul_assoc]
    _ = (-1 : K) ^ a * (-1 : K) ^ b := by rw [← pow_add, Nat.sub_add_cancel hba]

private lemma sum_Icc_one_succ_shift {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range n, f (j + 1) = ∑ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro a _ b _ hab
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩

end SharedBinomialHelpers

section Eq15

private lemma choose_mul_centralBinom (n k : ℕ) :
    n.choose k * Nat.centralBinom n = (n + k).choose k * (2 * n).choose (n + k) := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have h := Nat.choose_mul (n := 2 * n) (k := n + k) (s := n) (by omega)
  have hsym : (n + k).choose n = (n + k).choose k := by
    rw [← Nat.choose_symm (Nat.le_add_right n k)]
    simp
  rw [hsym] at h
  have h1 : 2 * n - n = n := by omega
  have h2 : n + k - n = k := by omega
  rw [h1, h2] at h
  linarith

private lemma neg_one_pow_sub_eq_add {K : Type*} [Ring K] {n k : ℕ} (hk : k ≤ n) :
    (-1 : K) ^ (n - k) = (-1 : K) ^ (n + k) := by
  rw [show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul]
  simp

private lemma alternating_sum_centralBinom {n : ℕ} (hn : 1 ≤ n) :
    2 * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) * ((2 * n).choose (n + k) : ℝ) =
      (Nat.centralBinom n : ℝ) := by
  have h0 := alternating_choose_sum_eq_zero (K := ℝ) (n := 2 * n) (by omega)
  rw [show 2 * n + 1 = n + (n + 1) by omega, Finset.sum_range_add,
    Finset.sum_range_succ'] at h0
  have href :
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * ((2 * n).choose j : ℝ) =
        ∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ (n - 1 - j) * ((2 * n).choose (n - 1 - j) : ℝ) :=
    (Finset.sum_range_reflect (fun j ↦ (-1 : ℝ) ^ j * ((2 * n).choose j : ℝ)) n).symm
  have hleft :
      ∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ (n - 1 - j) * ((2 * n).choose (n - 1 - j) : ℝ) =
        ∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ (n + (j + 1)) * ((2 * n).choose (n + (j + 1)) : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [show n - 1 - j = n - (j + 1) by omega, neg_one_pow_sub_eq_add (by omega)]
    have hsym : (2 * n).choose (n - (j + 1)) = (2 * n).choose (n + (j + 1)) := by
      rw [← Nat.choose_symm (by omega : n - (j + 1) ≤ 2 * n)]
      congr 1
      omega
    rw [hsym]
  have hright :
      ∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ (n + (j + 1)) * ((2 * n).choose (n + (j + 1)) : ℝ) =
        - ((-1 : ℝ) ^ n * ∑ j ∈ Finset.range n,
            (-1 : ℝ) ^ j * ((2 * n).choose (n + (j + 1)) : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add, pow_succ]
    ring
  rw [href, hleft] at h0
  simp only [Nat.add_zero] at h0
  rw [← Nat.centralBinom_eq_two_mul_choose, hright] at h0
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := neg_one_pow_sq n
  have hres :
      (Nat.centralBinom n : ℝ) -
        2 * ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * ((2 * n).choose (n + (j + 1)) : ℝ) = 0 := by
    linear_combination (-1 : ℝ) ^ n * h0 + (Nat.centralBinom n : ℝ) * hsq.symm -
      (2 * ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * ((2 * n).choose (n + (j + 1)) : ℝ)) * hsq.symm
  rw [← sum_Icc_one_succ_shift n (fun k ↦ (-1 : ℝ) ^ (k - 1) * ((2 * n).choose (n + k) : ℝ))]
  simp only [Nat.add_sub_cancel]
  linarith

private lemma eq_1_5_base {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) =
      2 * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) / (((n + k).choose k : ℝ) * (k : ℝ) ^ (2 * 0)) := by
  have hcb : (Nat.centralBinom n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.centralBinom_pos n).ne'
  have hterm :
      ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) /
            (((n + k).choose k : ℝ) * (k : ℝ) ^ (2 * 0)) =
        (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * ((2 * n).choose (n + k) : ℝ)) /
          (Nat.centralBinom n : ℝ) := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hck : ((n + k).choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : k ≤ n + k)).ne'
    have hnat : (n.choose k : ℝ) * (Nat.centralBinom n : ℝ) =
        ((n + k).choose k : ℝ) * ((2 * n).choose (n + k) : ℝ) := by
      exact_mod_cast choose_mul_centralBinom n k
    have hdiv : (n.choose k : ℝ) / ((n + k).choose k : ℝ) =
        ((2 * n).choose (n + k) : ℝ) / (Nat.centralBinom n : ℝ) := by
      rw [div_eq_div_iff hck hcb, mul_comm (((2 * n).choose (n + k) : ℝ))]
      exact hnat
    rw [mul_zero, pow_zero, mul_one, mul_assoc, ← div_eq_mul_inv, hdiv, div_eq_mul_inv, mul_assoc]
  rw [hterm, mul_div_assoc', alternating_sum_centralBinom hn, div_self hcb]

private lemma choose_pred_mul_eq (n k : ℕ) (hn : 1 ≤ n) :
    n * (n - 1).choose k = (n - k) * n.choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  by_cases hkn : k ≤ m + 1
  · simpa [mul_comm] using Nat.choose_mul_succ_eq m k
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k),
      Nat.choose_eq_zero_of_lt (by omega : m + 1 < k), mul_zero, mul_zero]

private lemma add_choose_pred_mul_eq (n k : ℕ) (hn : 1 ≤ n) :
    (n + k) * (n - 1 + k).choose k = n * (n + k).choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : (m + k).choose k = (m + k).choose m := by
    rw [← Nat.choose_symm (by omega : k ≤ m + k)]
    congr 1
    omega
  have h2 : (m + 1 + k).choose k = (m + 1 + k).choose (m + 1) := by
    rw [← Nat.choose_symm (by omega : k ≤ m + 1 + k)]
    congr 1
    omega
  have hstep := choose_mul_succ_eq_succ_mul (m + k) m
  rw [Nat.add_sub_cancel, h1, h2]
  rw [show m + k + 1 = m + 1 + k by omega] at hstep
  linarith

private lemma eq_1_5_term_diff {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (n.choose k : ℝ) / ((n + k).choose k : ℝ) -
        ((n - 1).choose k : ℝ) / ((n - 1 + k).choose k : ℝ) =
      (k : ℝ) ^ 2 / (n : ℝ) ^ 2 * ((n.choose k : ℝ) / ((n + k).choose k : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hc1 : ((n + k).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ n + k)).ne'
  have hc2 : ((n - 1 + k).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ n - 1 + k)).ne'
  have hA : (n : ℝ) * ((n - 1).choose k : ℝ) = ((n : ℝ) - (k : ℝ)) * (n.choose k : ℝ) := by
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
    rw [← hcast]
    exact_mod_cast choose_pred_mul_eq n k hn
  have hB :
      ((n : ℝ) + (k : ℝ)) * ((n - 1 + k).choose k : ℝ) = (n : ℝ) * ((n + k).choose k : ℝ) := by
    exact_mod_cast add_choose_pred_mul_eq n k hn
  have hprod :
      ((n - 1).choose k : ℝ) * ((n + k).choose k : ℝ) * (n : ℝ) ^ 2 =
        ((n : ℝ) - k) * ((n : ℝ) + k) * (n.choose k : ℝ) * ((n - 1 + k).choose k : ℝ) := by
    calc
      _ = ((n : ℝ) * ((n - 1).choose k : ℝ)) * ((n : ℝ) * ((n + k).choose k : ℝ)) := by ring
      _ = (((n : ℝ) - k) * (n.choose k : ℝ)) *
          (((n : ℝ) + k) * ((n - 1 + k).choose k : ℝ)) := by rw [hA, hB]
      _ = _ := by ring
  field_simp
  linarith

private noncomputable def rhs15 (n r : ℕ) : ℝ :=
  2 * ∑ k ∈ Finset.Icc 1 n,
    (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) / (((n + k).choose k : ℝ) * (k : ℝ) ^ (2 * r))

private lemma eq_1_5_step_sum (n r : ℕ) :
    rhs15 (n + 1) (r + 1) - rhs15 n (r + 1) = (1 / ((n + 1 : ℕ) : ℝ) ^ 2) * rhs15 (n + 1) r := by
  have hsub :
      ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) /
            (((n + k).choose k : ℝ) * (k : ℝ) ^ (2 * (r + 1))) =
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) /
            (((n + k).choose k : ℝ) * (k : ℝ) ^ (2 * (r + 1))) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    simp
  rw [rhs15, rhs15, rhs15, hsub, ← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have htd := eq_1_5_term_diff (n := n + 1) (k := k) (by omega) hk.2
  simp only [Nat.add_sub_cancel] at htd
  have hpow : (k : ℝ) ^ (2 * (r + 1)) = (k : ℝ) ^ (2 * r) * (k : ℝ) ^ 2 := by
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]
  have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hck0 : (((n + 1 + k).choose k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ n + 1 + k)).ne'
  have hck1 : (((n + k).choose k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ n + k)).ne'
  calc
    (-1 : ℝ) ^ (k - 1) * ((n + 1).choose k : ℝ) /
          (((n + 1 + k).choose k : ℝ) * (k : ℝ) ^ (2 * (r + 1))) -
        (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) /
          (((n + k).choose k : ℝ) * (k : ℝ) ^ (2 * (r + 1)))
      = (-1 : ℝ) ^ (k - 1) / (k : ℝ) ^ (2 * (r + 1)) *
          (((n + 1).choose k : ℝ) / ((n + 1 + k).choose k : ℝ) -
            (n.choose k : ℝ) / ((n + k).choose k : ℝ)) := by ring
    _ = (-1 : ℝ) ^ (k - 1) / ((k : ℝ) ^ (2 * r) * (k : ℝ) ^ 2) *
          ((k : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 *
            (((n + 1).choose k : ℝ) / ((n + 1 + k).choose k : ℝ))) := by
        rw [htd, hpow]
    _ = 1 / ((n + 1 : ℕ) : ℝ) ^ 2 *
          ((-1 : ℝ) ^ (k - 1) * ((n + 1).choose k : ℝ) /
            (((n + 1 + k).choose k : ℝ) * (k : ℝ) ^ (2 * r))) := by
        field_simp

/-- Closed-form alternating binomial sum for the multiple harmonic star sum with all exponents
equal to two. -/
theorem eq_1_5 {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    multipleHarmonicStarSum n (List.replicate r 2) =
      2 * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) /
          (((n + k).choose k : ℝ) * (k : ℝ) ^ (2 * r)) := by
  change multipleHarmonicStarSum n (List.replicate r 2) = rhs15 n r
  induction r generalizing n with
  | zero =>
    rw [List.replicate_zero, multipleHarmonicStarSum_nil]
    exact eq_1_5_base hn
  | succ r ih =>
    clear hn
    suffices h : ∀ m : ℕ,
        multipleHarmonicStarSum m (List.replicate (r + 1) 2) = rhs15 m (r + 1) by
      exact h n
    intro m
    induction m with
    | zero =>
      rw [multipleHarmonicStarSum_zero_of_ne_nil (by simp), rhs15]
      simp
    | succ m ihm =>
      rw [multipleHarmonicStarSum_replicate_eq_unsignedHarmonicStar, List.replicate_succ,
        MultipleZeta.unsignedHarmonicStar_cons (by omega), Nat.add_sub_cancel,
        ← List.replicate_succ, ← multipleHarmonicStarSum_replicate_eq_unsignedHarmonicStar,
        ← multipleHarmonicStarSum_replicate_eq_unsignedHarmonicStar, ihm, ih (by omega)]
      have hstep := eq_1_5_step_sum m r
      linarith

end Eq15

section Eq16

private lemma choose_odd_step {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    2 * n * (2 * n + 1) * (2 * n - 1).choose (n - k) =
      (n + 1 - k) * (n + k) * (2 * n + 1).choose (n + 1 - k) := by
  have h1 := choose_mul_succ_eq_succ_mul (2 * n - 1) (n - k)
  rw [show 2 * n - 1 + 1 = 2 * n by omega] at h1
  have hsym1 : (2 * n).choose (n - k + 1) = (2 * n).choose (n + k - 1) := by
    rw [← Nat.choose_symm (by omega : n - k + 1 ≤ 2 * n)]
    congr 1
    omega
  rw [hsym1] at h1
  have h2 := choose_mul_succ_eq_succ_mul (2 * n) (n + k - 1)
  rw [show n + k - 1 + 1 = n + k by omega] at h2
  have hsym2 : (2 * n + 1).choose (n + k) = (2 * n + 1).choose (n + 1 - k) := by
    rw [← Nat.choose_symm (by omega : n + k ≤ 2 * n + 1)]
    congr 1
    omega
  rw [hsym2] at h2
  calc
    2 * n * (2 * n + 1) * (2 * n - 1).choose (n - k)
      = (2 * n + 1) * (2 * n * (2 * n - 1).choose (n - k)) := by ring
    _ = (2 * n + 1) * ((n - k + 1) * (2 * n).choose (n + k - 1)) := by rw [← h1]
    _ = (n - k + 1) * ((2 * n + 1) * (2 * n).choose (n + k - 1)) := by ring
    _ = (n - k + 1) * ((n + k) * (2 * n + 1).choose (n + 1 - k)) := by rw [← h2]
    _ = (n + 1 - k) * (n + k) * (2 * n + 1).choose (n + 1 - k) := by
        rw [show n - k + 1 = n + 1 - k by omega]
        ring

private lemma eq_1_6_weight_diff {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n + 1 : ℝ) * (Nat.centralBinom (n + 1) : ℝ) *
        ((2 * n + 1).choose (n + 1 - k) : ℝ)) / (2 : ℝ) ^ (4 * (n + 1) - 3) -
      ((n : ℝ) * (Nat.centralBinom n : ℝ) *
        ((2 * n - 1).choose (n - k) : ℝ)) / (2 : ℝ) ^ (4 * n - 3) =
      (2 * (k : ℝ) - 1) ^ 2 / (2 * (n : ℝ) + 1) ^ 2 *
        (((n + 1 : ℝ) * (Nat.centralBinom (n + 1) : ℝ) *
          ((2 * n + 1).choose (n + 1 - k) : ℝ)) / (2 : ℝ) ^ (4 * (n + 1) - 3)) := by
  have hcb := Nat.succ_mul_centralBinom_succ n
  have hodd := choose_odd_step hn hk hkn
  have hnat :
      4 * (n + 1 - k) * (n + k) *
          ((n + 1) * Nat.centralBinom (n + 1) * (2 * n + 1).choose (n + 1 - k)) =
        16 * (2 * n + 1) ^ 2 * (n * Nat.centralBinom n * (2 * n - 1).choose (n - k)) := by
    calc
      _ = 4 * ((n + 1 - k) * (n + k) * (2 * n + 1).choose (n + 1 - k)) *
          ((n + 1) * Nat.centralBinom (n + 1)) := by ring
      _ = 4 * (2 * n * (2 * n + 1) * (2 * n - 1).choose (n - k)) *
          (2 * (2 * n + 1) * Nat.centralBinom n) := by rw [hodd, hcb]
      _ = 16 * (2 * n + 1) ^ 2 * (n * Nat.centralBinom n * (2 * n - 1).choose (n - k)) := by
        ring
  have hcast :
      4 * (((n : ℝ) + 1 - (k : ℝ)) * ((n : ℝ) + (k : ℝ))) *
          ((n + 1 : ℝ) * (Nat.centralBinom (n + 1) : ℝ) *
            ((2 * n + 1).choose (n + 1 - k) : ℝ)) =
        16 * (2 * (n : ℝ) + 1) ^ 2 *
          ((n : ℝ) * (Nat.centralBinom n : ℝ) * ((2 * n - 1).choose (n - k) : ℝ)) := by
    have hsub : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - (k : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_one]
    have hcast0 :
        4 * ((n + 1 - k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ) *
            (((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) *
              ((2 * n + 1).choose (n + 1 - k) : ℝ)) =
          16 * (2 * (n : ℝ) + 1) ^ 2 *
            ((n : ℝ) * (Nat.centralBinom n : ℝ) * ((2 * n - 1).choose (n - k) : ℝ)) := by
      exact_mod_cast hnat
    rw [hsub] at hcast0
    push_cast at hcast0
    linarith
  have hpow : (2 : ℝ) ^ (4 * (n + 1) - 3) = 16 * (2 : ℝ) ^ (4 * n - 3) := by
    rw [show 4 * (n + 1) - 3 = (4 * n - 3) + 4 by omega, pow_add]
    ring
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ (4 * n - 3) ≠ 0 := by positivity
  have hdiff : (2 * (n : ℝ) + 1) ^ 2 - (2 * (k : ℝ) - 1) ^ 2 =
      4 * (((n : ℝ) + 1 - (k : ℝ)) * ((n : ℝ) + (k : ℝ))) := by ring
  rw [hpow]
  field_simp
  linear_combination
    ((n + 1 : ℝ) * (Nat.centralBinom (n + 1) : ℝ) *
      ((2 * n + 1).choose (n + 1 - k) : ℝ)) * hdiff + hcast

private lemma alternating_odd_choose_sum_zero {m : ℕ} (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m,
        ((2 * m - 1).choose (m - k) : ℝ) * (-1 : ℝ) ^ (k - 1) * (2 * (k : ℝ) - 1) = 0 := by
  let g : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * (2 * (m : ℝ) - 1 - 2 * (j : ℝ)) * ((2 * m - 1).choose j : ℝ)
  have hsum :
      ∑ k ∈ Finset.Icc 1 m,
          ((2 * m - 1).choose (m - k) : ℝ) * (-1 : ℝ) ^ (k - 1) * (2 * (k : ℝ) - 1) =
        (-1 : ℝ) ^ (m - 1) * ∑ j ∈ Finset.range m, g j := by
    rw [← sum_Icc_one_succ_shift m
      (fun k ↦ ((2 * m - 1).choose (m - k) : ℝ) * (-1 : ℝ) ^ (k - 1) * (2 * (k : ℝ) - 1))]
    simp only [Nat.add_sub_cancel]
    rw [← Finset.sum_range_reflect
      (fun j ↦ ((2 * m - 1).choose (m - (j + 1)) : ℝ) * (-1 : ℝ) ^ j *
        (2 * ((j + 1 : ℕ) : ℝ) - 1)) m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hm1 : m - 1 - j + 1 = m - j := by omega
    have hcast : ((m - 1 - j + 1 : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := by
      rw [hm1, Nat.cast_sub (by omega : j ≤ m)]
    dsimp only [g]
    rw [show m - (m - 1 - j + 1) = j by omega, hcast, neg_one_pow_sub (by omega : j ≤ m - 1)]
    ring
  have hdouble : 2 * ∑ j ∈ Finset.range m, g j = ∑ j ∈ Finset.range (2 * m), g j := by
    have hadd :
        ∑ j ∈ Finset.range (2 * m), g j =
          (∑ j ∈ Finset.range m, g j) + ∑ j ∈ Finset.range m, g (m + j) := by
      rw [show 2 * m = m + m by omega, Finset.sum_range_add]
    have href :
        ∑ j ∈ Finset.range m, g (m + j) = ∑ j ∈ Finset.range m, g (m + (m - 1 - j)) :=
      (Finset.sum_range_reflect (fun j ↦ g (m + j)) m).symm
    have hmatch : ∑ j ∈ Finset.range m, g (m + (m - 1 - j)) = ∑ j ∈ Finset.range m, g j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hsym : (2 * m - 1).choose (2 * m - 1 - j) = (2 * m - 1).choose j :=
        Nat.choose_symm (by omega : j ≤ 2 * m - 1)
      have hodd : (-1 : ℝ) ^ (2 * m - 1) = -1 := by
        rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul]
        norm_num
      have hcast : ((2 * m - 1 - j : ℕ) : ℝ) = 2 * (m : ℝ) - 1 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega : j ≤ 2 * m - 1), Nat.cast_sub (by omega : 1 ≤ 2 * m)]
        push_cast
        ring
      dsimp only [g]
      rw [show m + (m - 1 - j) = 2 * m - 1 - j by omega, hsym,
        neg_one_pow_sub (by omega : j ≤ 2 * m - 1), hodd, hcast]
      ring
    linarith [hadd, href, hmatch]
  have hfull : ∑ j ∈ Finset.range (2 * m), g j = 0 := by
    have hsplit :
        ∑ j ∈ Finset.range (2 * m), g j =
          (2 * (m : ℝ) - 1) * ∑ j ∈ Finset.range (2 * m),
              (-1 : ℝ) ^ j * ((2 * m - 1).choose j : ℝ) -
            2 * ∑ j ∈ Finset.range (2 * m),
              (-1 : ℝ) ^ j * (j : ℝ) * ((2 * m - 1).choose j : ℝ) := by
      simp only [g, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hz1 : ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * ((2 * m - 1).choose j : ℝ) = 0 := by
      simpa [show 2 * m - 1 + 1 = 2 * m by omega] using
        alternating_choose_sum_eq_zero (K := ℝ) (n := 2 * m - 1) (by omega)
    have hz2 :
        ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * (j : ℝ) * ((2 * m - 1).choose j : ℝ) = 0 := by
      rw [show Finset.range (2 * m) = Finset.range ((2 * m - 1) + 1) by congr 1; omega,
        Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have hstep :
          ∑ j ∈ Finset.range (2 * m - 1),
              (-1 : ℝ) ^ (j + 1) * ((j + 1 : ℕ) : ℝ) * ((2 * m - 1).choose (j + 1) : ℝ) =
            - (2 * (m : ℝ) - 1) * ∑ j ∈ Finset.range (2 * m - 1),
              (-1 : ℝ) ^ j * ((2 * m - 2).choose j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnat : ((j + 1 : ℕ) : ℝ) * ((2 * m - 1).choose (j + 1) : ℝ) =
            (2 * (m : ℝ) - 1) * ((2 * m - 2).choose j : ℝ) := by
          have hcm := choose_mul_succ_eq_succ_mul (2 * m - 2) j
          rw [show 2 * m - 2 + 1 = 2 * m - 1 by omega] at hcm
          have hc : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
            push_cast
            ring
          rw [← hc]
          exact_mod_cast hcm
        rw [pow_succ]
        linear_combination (-1 : ℝ) ^ j * (-1) * hnat
      have hz2a :
          ∑ j ∈ Finset.range (2 * m - 1), (-1 : ℝ) ^ j * ((2 * m - 2).choose j : ℝ) = 0 := by
        simpa [show 2 * m - 2 + 1 = 2 * m - 1 by omega] using
          alternating_choose_sum_eq_zero (K := ℝ) (n := 2 * m - 2) (by omega)
      rw [hstep, hz2a, mul_zero]
    rw [hsplit, hz1, hz2, mul_zero, mul_zero, sub_zero]
  have hsumg : ∑ j ∈ Finset.range m, g j = 0 := by linarith
  rw [hsum, hsumg, mul_zero]

private noncomputable def rhs16 (n r : ℕ) : ℝ :=
  (n : ℝ) * (Nat.centralBinom n : ℝ) / (2 : ℝ) ^ (4 * n - 3) *
    ∑ k ∈ Finset.Icc 1 n,
      ((2 * n - 1).choose (n - k) : ℝ) * (-1 : ℝ) ^ (k - 1) / (2 * (k : ℝ) - 1) ^ (2 * r + 1)

private lemma rhs16_one (r : ℕ) : rhs16 1 r = 1 := by
  simp [rhs16, Nat.centralBinom]
  norm_num

private lemma rhs16_diff_pow {n : ℕ} (hn : 1 ≤ n) (e : ℕ) :
    ((n + 1 : ℝ) * (Nat.centralBinom (n + 1) : ℝ) / (2 : ℝ) ^ (4 * (n + 1) - 3) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          ((2 * (n + 1) - 1).choose (n + 1 - k) : ℝ) * (-1 : ℝ) ^ (k - 1) /
            (2 * (k : ℝ) - 1) ^ (e + 1)) -
      ((n : ℝ) * (Nat.centralBinom n : ℝ) / (2 : ℝ) ^ (4 * n - 3) *
        ∑ k ∈ Finset.Icc 1 n,
          ((2 * n - 1).choose (n - k) : ℝ) * (-1 : ℝ) ^ (k - 1) /
            (2 * (k : ℝ) - 1) ^ (e + 1)) =
      (1 / (2 * (n : ℝ) + 1) ^ 2) *
        ((n + 1 : ℝ) * (Nat.centralBinom (n + 1) : ℝ) / (2 : ℝ) ^ (4 * (n + 1) - 3) *
          ∑ k ∈ Finset.Icc 1 (n + 1),
            ((2 * (n + 1) - 1).choose (n + 1 - k) : ℝ) * (-1 : ℝ) ^ (k - 1) *
              (2 * (k : ℝ) - 1) ^ 2 / (2 * (k : ℝ) - 1) ^ (e + 1)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), add_sub_right_comm, ← Finset.sum_sub_distrib]
  have hhead :
      ∑ k ∈ Finset.Icc 1 n,
          ((n + 1 : ℝ) * (Nat.centralBinom (n + 1) : ℝ) / (2 : ℝ) ^ (4 * (n + 1) - 3) *
              (((2 * (n + 1) - 1).choose (n + 1 - k) : ℝ) * (-1 : ℝ) ^ (k - 1) /
                (2 * (k : ℝ) - 1) ^ (e + 1)) -
            (n : ℝ) * (Nat.centralBinom n : ℝ) / (2 : ℝ) ^ (4 * n - 3) *
              (((2 * n - 1).choose (n - k) : ℝ) * (-1 : ℝ) ^ (k - 1) /
                (2 * (k : ℝ) - 1) ^ (e + 1))) =
        ∑ k ∈ Finset.Icc 1 n,
          1 / (2 * (n : ℝ) + 1) ^ 2 *
            ((n + 1 : ℝ) * (Nat.centralBinom (n + 1) : ℝ) / (2 : ℝ) ^ (4 * (n + 1) - 3) *
              (((2 * (n + 1) - 1).choose (n + 1 - k) : ℝ) * (-1 : ℝ) ^ (k - 1) *
                (2 * (k : ℝ) - 1) ^ 2 / (2 * (k : ℝ) - 1) ^ (e + 1))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hwd := eq_1_6_weight_diff hn hk.1 hk.2
    have hodd0 : 2 * (k : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      linarith
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    calc
      _ = (((n + 1 : ℝ) * (Nat.centralBinom (n + 1) : ℝ) *
              ((2 * n + 1).choose (n + 1 - k) : ℝ)) / (2 : ℝ) ^ (4 * (n + 1) - 3) -
            ((n : ℝ) * (Nat.centralBinom n : ℝ) *
              ((2 * n - 1).choose (n - k) : ℝ)) / (2 : ℝ) ^ (4 * n - 3)) *
          ((-1 : ℝ) ^ (k - 1) / (2 * (k : ℝ) - 1) ^ (e + 1)) := by ring
      _ = ((2 * (k : ℝ) - 1) ^ 2 / (2 * (n : ℝ) + 1) ^ 2 *
            (((n + 1 : ℝ) * (Nat.centralBinom (n + 1) : ℝ) *
              ((2 * n + 1).choose (n + 1 - k) : ℝ)) / (2 : ℝ) ^ (4 * (n + 1) - 3))) *
          ((-1 : ℝ) ^ (k - 1) / (2 * (k : ℝ) - 1) ^ (e + 1)) := by rw [hwd]
      _ = _ := by field_simp
  have htail :
      (n + 1 : ℝ) * (Nat.centralBinom (n + 1) : ℝ) / (2 : ℝ) ^ (4 * (n + 1) - 3) *
          (((2 * (n + 1) - 1).choose (n + 1 - (n + 1)) : ℝ) * (-1 : ℝ) ^ (n + 1 - 1) /
            (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ (e + 1)) =
        1 / (2 * (n : ℝ) + 1) ^ 2 *
          ((n + 1 : ℝ) * (Nat.centralBinom (n + 1) : ℝ) / (2 : ℝ) ^ (4 * (n + 1) - 3) *
            (((2 * (n + 1) - 1).choose (n + 1 - (n + 1)) : ℝ) * (-1 : ℝ) ^ (n + 1 - 1) *
              (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ 2 / (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ (e + 1))) := by
    have hcast : 2 * ((n + 1 : ℕ) : ℝ) - 1 = 2 * (n : ℝ) + 1 := by
      push_cast
      ring
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    rw [hcast]
    field_simp
  rw [hhead, htail]

private lemma rhs16_zero {n : ℕ} (hn : 1 ≤ n) : rhs16 n 0 = 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact rhs16_one 0
  | succ n hn ihn =>
    have hdiff := rhs16_diff_pow hn 0
    have hsimp :
        ∑ k ∈ Finset.Icc 1 (n + 1),
            ((2 * (n + 1) - 1).choose (n + 1 - k) : ℝ) * (-1 : ℝ) ^ (k - 1) *
              (2 * (k : ℝ) - 1) ^ 2 / (2 * (k : ℝ) - 1) ^ (0 + 1) = 0 := by
      have hcongr :
          ∑ k ∈ Finset.Icc 1 (n + 1),
              ((2 * (n + 1) - 1).choose (n + 1 - k) : ℝ) * (-1 : ℝ) ^ (k - 1) *
                (2 * (k : ℝ) - 1) ^ 2 / (2 * (k : ℝ) - 1) ^ (0 + 1) =
            ∑ k ∈ Finset.Icc 1 (n + 1),
              ((2 * (n + 1) - 1).choose (n + 1 - k) : ℝ) * (-1 : ℝ) ^ (k - 1) *
                (2 * (k : ℝ) - 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hodd0 : 2 * (k : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          linarith
        rw [zero_add, pow_one]
        field_simp
      rw [hcongr]
      exact alternating_odd_choose_sum_zero (m := n + 1) (by omega)
    rw [hsimp, mul_zero, mul_zero] at hdiff
    have hrhs : rhs16 (n + 1) 0 - rhs16 n 0 = 0 := by
      simpa [rhs16] using hdiff
    linarith

private lemma rhs16_step_diff {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    rhs16 (n + 1) (r + 1) - rhs16 n (r + 1) =
      (1 / (2 * (n : ℝ) + 1) ^ 2) * rhs16 (n + 1) r := by
  have hdiff := rhs16_diff_pow hn (2 * r + 2)
  have hcongr :
      ∑ k ∈ Finset.Icc 1 (n + 1),
          ((2 * (n + 1) - 1).choose (n + 1 - k) : ℝ) * (-1 : ℝ) ^ (k - 1) *
            (2 * (k : ℝ) - 1) ^ 2 / (2 * (k : ℝ) - 1) ^ (2 * r + 2 + 1) =
        ∑ k ∈ Finset.Icc 1 (n + 1),
          ((2 * (n + 1) - 1).choose (n + 1 - k) : ℝ) * (-1 : ℝ) ^ (k - 1) /
            (2 * (k : ℝ) - 1) ^ (2 * r + 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hodd0 : 2 * (k : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      linarith
    rw [show 2 * r + 2 + 1 = (2 * r + 1) + 2 by omega, pow_add]
    field_simp
  rw [hcongr] at hdiff
  simpa [rhs16, show 2 * (r + 1) + 1 = 2 * r + 2 + 1 by omega] using hdiff

private lemma multipleTHarmonicStarSum_one_replicate (r : ℕ) :
    multipleTHarmonicStarSum 1 (List.replicate r 2) = 1 := by
  induction r with
  | zero => exact multipleTHarmonicStarSum_nil 1
  | succ r ih =>
    rw [multipleTHarmonicStarSum_replicate_succ, Finset.Icc_self, Finset.sum_singleton, ih]
    norm_num

/-- Counterexample refuting the literal printed alternating-sum formula for
`multipleTHarmonicStarSum`. -/
theorem eq_1_6_literal_false :
    ¬ (∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      multipleTHarmonicStarSum n (List.replicate r 2) =
        (n : ℝ) * (Nat.centralBinom n : ℝ) / (2 : ℝ) ^ (4 * n - 3) *
          ∑ k ∈ Finset.Icc 1 n,
            ((2 * n - 1).choose (n * k) : ℝ) * (-1 : ℝ) ^ (k - 1) /
              (2 * (k : ℝ) - 1) ^ (2 * r)) := by
  intro h
  have h21 := h 2 1 (by omega) (by omega)
  simp only [Nat.cast_ofNat] at h21
  have hlhs : multipleTHarmonicStarSum 2 (List.replicate 1 2) = 10 / 9 := by
    rw [List.replicate_one, multipleTHarmonicStarSum_singleton_eq_oddHarmonic,
      Harmonic.oddHarmonic_natCast, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self,
      Finset.sum_singleton]
    norm_num
  have hrhs :
      (2 : ℝ) * (Nat.centralBinom 2 : ℝ) / (2 : ℝ) ^ (4 * 2 - 3) *
          ∑ k ∈ Finset.Icc (1 : ℕ) 2,
            ((2 * 2 - 1).choose (2 * k) : ℝ) * (-1 : ℝ) ^ (k - 1) /
              (2 * (k : ℝ) - 1) ^ (2 * 1) =
        9 / 8 := by
    rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
    simp [Nat.centralBinom, Nat.choose]
    norm_num
  rw [hlhs, hrhs] at h21
  norm_num at h21

/-- Counterexample refuting the even-exponent variant of the alternating-sum formula for
`multipleTHarmonicStarSum`. -/
theorem eq_1_6_even_pow_false :
    ¬ (∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      multipleTHarmonicStarSum n (List.replicate r 2) =
        (n : ℝ) * (Nat.centralBinom n : ℝ) / (2 : ℝ) ^ (4 * n - 3) *
          ∑ k ∈ Finset.Icc 1 n,
            ((2 * n - 1).choose (n - k) : ℝ) * (-1 : ℝ) ^ (k - 1) /
              (2 * (k : ℝ) - 1) ^ (2 * r)) := by
  intro h
  have h21 := h 2 1 (by omega) (by omega)
  simp only [Nat.cast_ofNat] at h21
  have hlhs : multipleTHarmonicStarSum 2 (List.replicate 1 2) = 10 / 9 := by
    rw [List.replicate_one, multipleTHarmonicStarSum_singleton_eq_oddHarmonic,
      Harmonic.oddHarmonic_natCast, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self,
      Finset.sum_singleton]
    norm_num
  have hrhs :
      (2 : ℝ) * (Nat.centralBinom 2 : ℝ) / (2 : ℝ) ^ (4 * 2 - 3) *
          ∑ k ∈ Finset.Icc (1 : ℕ) 2,
            ((2 * 2 - 1).choose (2 - k) : ℝ) * (-1 : ℝ) ^ (k - 1) /
              (2 * (k : ℝ) - 1) ^ (2 * 1) =
        13 / 12 := by
    rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
    simp [Nat.centralBinom, Nat.choose]
    norm_num
  rw [hlhs, hrhs] at h21
  norm_num at h21

/-- Sharp repaired alternating binomial evaluation of `multipleTHarmonicStarSum` with all
exponents equal to two. -/
theorem eq_1_6_repaired {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    multipleTHarmonicStarSum n (List.replicate r 2) =
      (n : ℝ) * (Nat.centralBinom n : ℝ) / (2 : ℝ) ^ (4 * n - 3) *
        ∑ k ∈ Finset.Icc 1 n,
          ((2 * n - 1).choose (n - k) : ℝ) * (-1 : ℝ) ^ (k - 1) /
            (2 * (k : ℝ) - 1) ^ (2 * r + 1) := by
  change multipleTHarmonicStarSum n (List.replicate r 2) = rhs16 n r
  induction r generalizing n with
  | zero =>
    rw [List.replicate_zero, multipleTHarmonicStarSum_nil, rhs16_zero hn]
  | succ r ih =>
    induction n, hn using Nat.le_induction with
    | base =>
      rw [multipleTHarmonicStarSum_one_replicate, rhs16_one]
    | succ n hn ihn =>
      rw [multipleTHarmonicStarSum_replicate_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1),
        ← multipleTHarmonicStarSum_replicate_succ, ihn, ih (by omega : 1 ≤ n + 1)]
      have hstep := rhs16_step_diff hn r
      have hcast : 2 * ((n + 1 : ℕ) : ℝ) - 1 = 2 * (n : ℝ) + 1 := by
        push_cast
        ring
      change rhs16 n (r + 1) + 1 / (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ 2 * rhs16 (n + 1) r =
        rhs16 (n + 1) (r + 1)
      rw [hcast]
      linarith

end Eq16

section TaurasoZhao

private lemma sum_Icc_one_choose_mul_pow {K : Type*} [Field K] (n : ℕ) (x : K) :
    ∑ k ∈ Finset.Icc 1 n, (n.choose k : K) * x ^ k = (1 + x) ^ n - 1 := by
  have h := (add_pow x 1 n).symm
  rw [add_comm x 1, Finset.sum_range_succ'] at h
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow, mul_one] at h
  have hshift :
      ∑ j ∈ Finset.range n, x ^ (j + 1) * (n.choose (j + 1) : K) =
        ∑ k ∈ Finset.Icc 1 n, (n.choose k : K) * x ^ k := by
    rw [← sum_Icc_one_succ_shift n (fun k ↦ (n.choose k : K) * x ^ k)]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hshift] at h
  exact eq_sub_of_add_eq h

private lemma eq_5_1_base {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) :
    ∑ k ∈ Finset.Icc 1 n, ((1 + x) ^ k - 1) * ((1 : K) / k) =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : K) * x ^ k / (k : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    have hext :
        ∑ k ∈ Finset.Icc 1 n, (n.choose k : K) * x ^ k / (k : K) =
          ∑ k ∈ Finset.Icc 1 (n + 1), (n.choose k : K) * x ^ k / (k : K) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      simp
    have hdiff :
        ∑ k ∈ Finset.Icc 1 (n + 1), ((n + 1).choose k : K) * x ^ k / (k : K) -
            ∑ k ∈ Finset.Icc 1 (n + 1), (n.choose k : K) * x ^ k / (k : K) =
          ((1 + x) ^ (n + 1) - 1) * ((1 : K) / ((n + 1 : ℕ) : K)) := by
      rw [← Finset.sum_sub_distrib, ← sum_Icc_one_choose_mul_pow (n + 1) x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk0 : (k : K) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hn0 : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      have hrec : ((n + 1).choose k : K) - (n.choose k : K) = (n.choose (k - 1) : K) :=
        choose_succ_sub_cast n k hk.1
      have hmul :
          (k : K) * ((n + 1).choose k : K) = ((n + 1 : ℕ) : K) * (n.choose (k - 1) : K) := by
        have hnat := choose_mul_succ_eq_succ_mul n (k - 1)
        rw [show k - 1 + 1 = k by omega] at hnat
        exact_mod_cast hnat
      field_simp
      linear_combination x ^ k * (((n + 1 : ℕ) : K) * hrec - hmul)
    rw [hext, ← hdiff]
    ring

private lemma hockey_stick_div {K : Type*} [Field K] [CharZero K] (k n : ℕ) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc k n, (m.choose k : K) / (m : K) = (n.choose k : K) / (k : K) := by
  induction n with
  | zero =>
    have hlt : 0 < k := by omega
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.choose_eq_zero_of_lt hlt,
      Nat.cast_zero, zero_div]
  | succ n ih =>
    by_cases hkn : k ≤ n + 1
    · rw [Finset.sum_Icc_succ_top hkn, ih]
      have hk0 : (k : K) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hn0 : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      have hmul :
          (k : K) * ((n + 1).choose k : K) = ((n + 1 : ℕ) : K) * (n.choose (k - 1) : K) := by
        have hnat := choose_mul_succ_eq_succ_mul n (k - 1)
        rw [show k - 1 + 1 = k by omega] at hnat
        exact_mod_cast hnat
      have hrec : (n.choose k : K) + (n.choose (k - 1) : K) = ((n + 1).choose k : K) := by
        have hnat : n.choose (k - 1) + n.choose k = (n + 1).choose k := by
          simpa [show k - 1 + 1 = k by omega] using (Nat.choose_succ_succ n (k - 1)).symm
        have hcast : (n.choose (k - 1) : K) + (n.choose k : K) = ((n + 1).choose k : K) := by
          rw [← Nat.cast_add, hnat]
        rw [add_comm] at hcast
        exact hcast
      field_simp
      linear_combination hmul + ((n + 1 : ℕ) : K) * hrec
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < k), Nat.cast_zero, zero_div]

/-- Tauraso–Zhao weighted multiple harmonic star identity over any field of characteristic
zero. -/
theorem eq_5_1 {K : Type*} [Field K] [CharZero K] (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (x : K) :
    weightedStarSum n r (fun k ↦ (1 + x) ^ k - 1) (fun k ↦ (1 : K) / k) =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : K) * x ^ k / (k : K) ^ r := by
  induction r, hr using Nat.le_induction generalizing n with
  | base =>
    rw [weightedStarSum_one]
    simpa [pow_one] using eq_5_1_base n x
  | succ r hr ih =>
    rw [weightedStarSum_succ_of_pos n hr]
    have hinner :
        ∑ m ∈ Finset.Icc 1 n,
            ((1 : K) / m) * weightedStarSum m r (fun k ↦ (1 + x) ^ k - 1) (fun k ↦ (1 : K) / k) =
          ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
            ((1 : K) / m) * ((m.choose k : K) * x ^ k / (k : K) ^ r) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [ih m, Finset.mul_sum]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm.2) fun k hk hkm ↦ ?_
      rw [Finset.mem_Icc] at hk hkm
      rw [Nat.choose_eq_zero_of_lt (by omega : m < k), Nat.cast_zero, zero_mul, zero_div,
        mul_zero]
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hsplit :
        ∑ m ∈ Finset.Icc 1 n, ((1 : K) / m) * ((m.choose k : K) * x ^ k / (k : K) ^ r) =
          (x ^ k / (k : K) ^ r) * ∑ m ∈ Finset.Icc k n, (m.choose k : K) / (m : K) := by
      have hsub :
          ∑ m ∈ Finset.Icc k n, (m.choose k : K) / (m : K) =
            ∑ m ∈ Finset.Icc 1 n, (m.choose k : K) / (m : K) := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_left hk.1) fun m hm hmk ↦ ?_
        rw [Finset.mem_Icc] at hm hmk
        rw [Nat.choose_eq_zero_of_lt (by omega : m < k), Nat.cast_zero, zero_div]
      rw [hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hsplit, hockey_stick_div k n hk.1, pow_succ]
    ring

/-- Monotone-tuple formulation of the Tauraso–Zhao weighted multiple harmonic star identity. -/
theorem eq_5_1_monotone {K : Type*} [Field K] [CharZero K] (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (x : K) :
    (∑ k : {k : Fin r → Fin n // Monotone k},
      ((1 + x) ^ ((k.1 ⟨0, hr⟩ : ℕ) + 1) - 1) *
        ∏ i : Fin r, (1 : K) / ((k.1 i : ℕ) + 1 : K)) =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : K) * x ^ k / (k : K) ^ r := by
  have hw := weightedStarSum_eq_sum_monotone (R := K) n hr (fun k ↦ (1 + x) ^ k - 1)
    (fun k ↦ (1 : K) / k)
  simpa using hw.symm.trans (eq_5_1 n hr x)

private lemma weightedStarSum_congr_left {R : Type*} [Semiring R] (n : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {w₁ w₂ : ℕ → R} (hw : ∀ k, 1 ≤ k → k ≤ n → w₁ k = w₂ k) (g : ℕ → R) :
    weightedStarSum n r w₁ g = weightedStarSum n r w₂ g := by
  induction r, hr using Nat.le_induction generalizing n with
  | base =>
    rw [weightedStarSum_one, weightedStarSum_one]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [hw k hk.1 hk.2]
  | succ r hr ih =>
    rw [weightedStarSum_succ_of_pos n hr, weightedStarSum_succ_of_pos n hr]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [ih j fun k hk1 hkj ↦ hw k hk1 (hkj.trans hj.2)]

private lemma weightedStarSum_add_left {R : Type*} [Semiring R] (n : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (w₁ w₂ g : ℕ → R) :
    weightedStarSum n r (fun k ↦ w₁ k + w₂ k) g =
      weightedStarSum n r w₁ g + weightedStarSum n r w₂ g := by
  induction r, hr using Nat.le_induction generalizing n with
  | base =>
    simp only [weightedStarSum_one, add_mul, Finset.sum_add_distrib]
  | succ r hr ih =>
    simp only [weightedStarSum_succ_of_pos _ hr, ih, mul_add, Finset.sum_add_distrib]

private lemma weightedStarSum_neg_left {R : Type*} [Ring R] (n : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (w g : ℕ → R) :
    weightedStarSum n r (fun k ↦ -w k) g = - weightedStarSum n r w g := by
  induction r, hr using Nat.le_induction generalizing n with
  | base =>
    simp only [weightedStarSum_one, neg_mul, Finset.sum_neg_distrib]
  | succ r hr ih =>
    simp only [weightedStarSum_succ_of_pos _ hr, ih, mul_neg, Finset.sum_neg_distrib]

private lemma eq_5_2_field {K : Type*} [Field K] [CharZero K] (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    weightedStarSum n r (fun _ ↦ (1 : K)) (fun k ↦ (1 : K) / k) =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : K) * (-1 : K) ^ (k - 1) / (k : K) ^ r := by
  have h1 :
      weightedStarSum n r (fun k ↦ (1 + (-1 : K)) ^ k - 1) (fun k ↦ (1 : K) / k) =
        - weightedStarSum n r (fun _ ↦ (1 : K)) (fun k ↦ (1 : K) / k) := by
    calc
      _ = weightedStarSum n r (fun _ ↦ -(1 : K)) (fun k ↦ (1 : K) / k) := by
        refine weightedStarSum_congr_left n hr (fun k hk _ ↦ ?_) _
        simp [show k ≠ 0 by omega]
      _ = - weightedStarSum n r (fun _ ↦ (1 : K)) (fun k ↦ (1 : K) / k) :=
        weightedStarSum_neg_left n hr (fun _ ↦ (1 : K)) _
  have h2 := eq_5_1 n hr (-1 : K)
  rw [h1] at h2
  have hneg := congrArg Neg.neg h2
  rw [neg_neg, ← Finset.sum_neg_distrib] at hneg
  refine hneg.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [Finset.mem_Icc] at hk
  have hpow : - (-1 : K) ^ k = (-1 : K) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  rw [← neg_div, ← mul_neg, hpow]

private lemma multipleHarmonicStarSum_replicate_one_eq_weightedStarSum (n : ℕ) {r : ℕ}
    (hr : 1 ≤ r) :
    multipleHarmonicStarSum n (List.replicate r 1) =
      weightedStarSum n r (fun _ ↦ (1 : ℝ)) (fun k ↦ (1 : ℝ) / k) := by
  induction r, hr using Nat.le_induction generalizing n with
  | base =>
    rw [List.replicate_one, multipleHarmonicStarSum_singleton, weightedStarSum_one]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  | succ r hr ih =>
    rw [multipleHarmonicStarSum_replicate_succ, weightedStarSum_succ_of_pos n hr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_one, ih j]

/-- Counterexample refuting the literal printed sign-flipped formula for
`multipleHarmonicStarSum` with all exponents equal to one. -/
theorem eq_5_2_literal_false :
    ¬ (∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      multipleHarmonicStarSum n (List.replicate r 1) =
        ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (-1 : ℝ) ^ k / (k : ℝ) ^ r) := by
  intro h
  have h11 := h 1 1 (by omega) (by omega)
  rw [List.replicate_one, multipleHarmonicStarSum_singleton] at h11
  norm_num at h11

/-- Sharp repaired evaluation of `multipleHarmonicStarSum` with all exponents equal to one. -/
theorem eq_5_2_repaired (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    multipleHarmonicStarSum n (List.replicate r 1) =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (-1 : ℝ) ^ (k - 1) / (k : ℝ) ^ r := by
  rw [multipleHarmonicStarSum_replicate_one_eq_weightedStarSum n hr]
  exact eq_5_2_field (K := ℝ) n hr

private lemma alternating_choose_mul_choose_div {K : Type*} [Field K] [CharZero K]
    (k n : ℕ) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc k n, (-1 : K) ^ m * (n.choose m : K) * (m.choose k : K) / (m : K) =
      if k ≤ n then (-1 : K) ^ k / (k : K) else 0 := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    split_ifs with h
    · omega
    · rfl
  | succ n ih =>
    by_cases hkn : k ≤ n
    · have hkn1 : k ≤ n + 1 := by omega
      simp only [hkn, ↓reduceIte] at ih
      simp only [hkn1, ↓reduceIte]
      rw [← ih]
      have hext :
          ∑ m ∈ Finset.Icc k n, (-1 : K) ^ m * (n.choose m : K) * (m.choose k : K) / (m : K) =
            ∑ m ∈ Finset.Icc k (n + 1),
              (-1 : K) ^ m * (n.choose m : K) * (m.choose k : K) / (m : K) := by
        rw [Finset.sum_Icc_succ_top hkn1]
        simp
      have hdiff :
          ∑ m ∈ Finset.Icc k (n + 1),
              (-1 : K) ^ m * ((n + 1).choose m : K) * (m.choose k : K) / (m : K) -
            ∑ m ∈ Finset.Icc k (n + 1),
              (-1 : K) ^ m * (n.choose m : K) * (m.choose k : K) / (m : K) = 0 := by
        rw [← Finset.sum_sub_distrib]
        have hterm :
            ∑ m ∈ Finset.Icc k (n + 1),
                ((-1 : K) ^ m * ((n + 1).choose m : K) * (m.choose k : K) / (m : K) -
                  (-1 : K) ^ m * (n.choose m : K) * (m.choose k : K) / (m : K)) =
              ((n + 1).choose k : K) / ((n + 1 : ℕ) : K) * (-1 : K) ^ k *
                ∑ j ∈ Finset.range (n + 1 - k + 1),
                  (-1 : K) ^ j * ((n + 1 - k).choose j : K) := by
          have hre :
              ∑ m ∈ Finset.Icc k (n + 1),
                  ((-1 : K) ^ m * ((n + 1).choose m : K) * (m.choose k : K) / (m : K) -
                    (-1 : K) ^ m * (n.choose m : K) * (m.choose k : K) / (m : K)) =
                ∑ j ∈ Finset.range (n + 1 - k + 1),
                  ((n + 1).choose k : K) / ((n + 1 : ℕ) : K) * (-1 : K) ^ k *
                    ((-1 : K) ^ j * ((n + 1 - k).choose j : K)) := by
            refine Finset.sum_bij (fun m _ ↦ m - k) ?_ ?_ ?_ ?_
            · intro m hm
              rw [Finset.mem_Icc] at hm
              rw [Finset.mem_range]
              omega
            · intro a ha b hb hab
              rw [Finset.mem_Icc] at ha hb
              omega
            · intro j hj
              rw [Finset.mem_range] at hj
              exact ⟨k + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro m hm
              rw [Finset.mem_Icc] at hm
              have hm0 : (m : K) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
              have hn0 : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
              have hrec : ((n + 1).choose m : K) - (n.choose m : K) = (n.choose (m - 1) : K) :=
                choose_succ_sub_cast n m (by omega)
              have hnat :
                  (n + 1) * n.choose (m - 1) * m.choose k =
                    m * (n + 1).choose k * (n + 1 - k).choose (m - k) := by
                have h1 := choose_mul_succ_eq_succ_mul n (m - 1)
                rw [show m - 1 + 1 = m by omega] at h1
                have h2 := Nat.choose_mul (n := n + 1) (k := m) (s := k) hm.1
                calc
                  (n + 1) * n.choose (m - 1) * m.choose k
                    = (m * (n + 1).choose m) * m.choose k := by rw [← h1]
                  _ = m * ((n + 1).choose m * m.choose k) := by ring
                  _ = m * ((n + 1).choose k * (n + 1 - k).choose (m - k)) := by rw [h2]
                  _ = m * (n + 1).choose k * (n + 1 - k).choose (m - k) := by ring
              have hcast :
                  ((n + 1 : ℕ) : K) * (n.choose (m - 1) : K) * (m.choose k : K) =
                    (m : K) * ((n + 1).choose k : K) * ((n + 1 - k).choose (m - k) : K) := by
                exact_mod_cast hnat
              have hpow : (-1 : K) ^ m = (-1 : K) ^ k * (-1 : K) ^ (m - k) := by
                rw [← pow_add, show k + (m - k) = m by omega]
              field_simp
              linear_combination
                (-1 : K) ^ k * (-1 : K) ^ (m - k) * hcast +
                  (-1 : K) ^ m * ((n + 1 : ℕ) : K) * (m.choose k : K) * hrec +
                  ((n + 1 : ℕ) : K) * (n.choose (m - 1) : K) * (m.choose k : K) * hpow
          rw [hre, Finset.mul_sum]
        rw [hterm, alternating_choose_sum_eq_zero (K := K) (n := n + 1 - k) (by omega), mul_zero]
      rw [hext]
      exact sub_eq_zero.mp hdiff
    · by_cases heq : k = n + 1
      · subst heq
        simp
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        split_ifs with h
        · omega
        · rfl

private lemma sum_Icc_one_choose_mul_diff {K : Type*} [Field K] (m : ℕ) (hm : 1 ≤ m) (x : K) :
    ∑ k ∈ Finset.Icc 1 m, (m.choose k : K) * (x ^ k - (-1 : K) ^ k) = (1 + x) ^ m := by
  have h1 := sum_Icc_one_choose_mul_pow m x
  have h2 := sum_Icc_one_choose_mul_pow m (-1 : K)
  have hzero : (1 + (-1 : K)) ^ m = 0 := by simp [show m ≠ 0 by omega]
  rw [hzero, zero_sub] at h2
  calc
    ∑ k ∈ Finset.Icc 1 m, (m.choose k : K) * (x ^ k - (-1 : K) ^ k)
      = ∑ k ∈ Finset.Icc 1 m, (m.choose k : K) * x ^ k -
          ∑ k ∈ Finset.Icc 1 m, (m.choose k : K) * (-1 : K) ^ k := by
        simp only [mul_sub, Finset.sum_sub_distrib]
    _ = ((1 + x) ^ m - 1) - (-1) := by rw [h1, h2]
    _ = (1 + x) ^ m := by ring

private lemma taurasoZhao_swap_collapse {K : Type*} [Field K] [CharZero K] (n e : ℕ) (x : K) :
    (∑ m ∈ Finset.Icc 1 n,
      (-1 : K) ^ m * (n.choose m : K) / (m : K) *
        ∑ k ∈ Finset.Icc 1 m, (m.choose k : K) * (x ^ k - (-1 : K) ^ k) / (k : K) ^ e) =
      ∑ k ∈ Finset.Icc 1 n, ((-x) ^ k - 1) / (k : K) ^ (e + 1) := by
  have hext :
      ∑ m ∈ Finset.Icc 1 n,
          (-1 : K) ^ m * (n.choose m : K) / (m : K) *
            ∑ k ∈ Finset.Icc 1 m, (m.choose k : K) * (x ^ k - (-1 : K) ^ k) / (k : K) ^ e =
        ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
          (-1 : K) ^ m * (n.choose m : K) / (m : K) *
            ((m.choose k : K) * (x ^ k - (-1 : K) ^ k) / (k : K) ^ e) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [Finset.mul_sum]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm.2) fun k hk hkm ↦ ?_
    rw [Finset.mem_Icc] at hk hkm
    rw [Nat.choose_eq_zero_of_lt (by omega : m < k), Nat.cast_zero, zero_mul, zero_div, mul_zero]
  rw [hext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hinner :
      ∑ m ∈ Finset.Icc 1 n,
          (-1 : K) ^ m * (n.choose m : K) / (m : K) *
            ((m.choose k : K) * (x ^ k - (-1 : K) ^ k) / (k : K) ^ e) =
        ((x ^ k - (-1 : K) ^ k) / (k : K) ^ e) *
          ∑ m ∈ Finset.Icc k n,
            (-1 : K) ^ m * (n.choose m : K) * (m.choose k : K) / (m : K) := by
    have hsub :
        ∑ m ∈ Finset.Icc k n, (-1 : K) ^ m * (n.choose m : K) * (m.choose k : K) / (m : K) =
          ∑ m ∈ Finset.Icc 1 n, (-1 : K) ^ m * (n.choose m : K) * (m.choose k : K) / (m : K) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left hk.1) fun m hm hmk ↦ ?_
      rw [Finset.mem_Icc] at hm hmk
      rw [Nat.choose_eq_zero_of_lt (by omega : m < k), Nat.cast_zero, mul_zero, zero_div]
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hinner, alternating_choose_mul_choose_div k n hk.1]
  simp only [hk.2, ↓reduceIte, pow_succ]
  have hnegx : x ^ k * (-1 : K) ^ k = (-x) ^ k := by
    rw [← mul_pow, mul_neg_one]
  have hsq : (-1 : K) ^ k * (-1 : K) ^ k = 1 := neg_one_pow_sq k
  calc
    (x ^ k - (-1 : K) ^ k) / (k : K) ^ e * ((-1 : K) ^ k / (k : K))
      = (x ^ k * (-1 : K) ^ k - (-1 : K) ^ k * (-1 : K) ^ k) / ((k : K) ^ e * (k : K)) := by ring
    _ = ((-x) ^ k - 1) / ((k : K) ^ e * (k : K)) := by rw [hnegx, hsq]

/-- Depth-$1$ case of the repaired second Tauraso–Zhao identity over any field of characteristic
zero. -/
theorem eq_5_3_base {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) :
    (∑ m ∈ Finset.Icc 1 n,
      (-1 : K) ^ m * (n.choose m : K) * (1 + x) ^ m / (m : K)) =
      ∑ k ∈ Finset.Icc 1 n, ((-x) ^ k - 1) / (k : K) := by
  have hrewrite :
      ∑ m ∈ Finset.Icc 1 n, (-1 : K) ^ m * (n.choose m : K) * (1 + x) ^ m / (m : K) =
        ∑ m ∈ Finset.Icc 1 n,
          (-1 : K) ^ m * (n.choose m : K) / (m : K) *
            ∑ k ∈ Finset.Icc 1 m, (m.choose k : K) * (x ^ k - (-1 : K) ^ k) / (k : K) ^ 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    simp only [pow_zero, div_one]
    rw [sum_Icc_one_choose_mul_diff m hm.1 x]
    ring
  rw [hrewrite]
  simpa using taurasoZhao_swap_collapse n 0 x

/-- Recursive outer-index decomposition of the repaired second Tauraso–Zhao identity at depth at
least two over any field of characteristic zero. -/
theorem eq_5_3_succ {K : Type*} [Field K] [CharZero K] (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (x : K) :
    (∑ m ∈ Finset.Icc 1 n,
      (-1 : K) ^ m * (n.choose m : K) / (m : K) *
        weightedStarSum m r (fun k ↦ (1 + x) ^ k) (fun k ↦ (1 : K) / k)) =
      ∑ k ∈ Finset.Icc 1 n, ((-x) ^ k - 1) / (k : K) ^ (r + 1) := by
  have hrewrite :
      ∑ m ∈ Finset.Icc 1 n,
          (-1 : K) ^ m * (n.choose m : K) / (m : K) *
            weightedStarSum m r (fun k ↦ (1 + x) ^ k) (fun k ↦ (1 : K) / k) =
        ∑ m ∈ Finset.Icc 1 n,
          (-1 : K) ^ m * (n.choose m : K) / (m : K) *
            ∑ k ∈ Finset.Icc 1 m, (m.choose k : K) * (x ^ k - (-1 : K) ^ k) / (k : K) ^ r := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    have hsplit :
        weightedStarSum m r (fun k ↦ (1 + x) ^ k) (fun k ↦ (1 : K) / k) =
          weightedStarSum m r (fun k ↦ (1 + x) ^ k - 1) (fun k ↦ (1 : K) / k) +
            weightedStarSum m r (fun _ ↦ (1 : K)) (fun k ↦ (1 : K) / k) := by
      rw [← weightedStarSum_add_left m hr]
      refine weightedStarSum_congr_left m hr (fun k _ _ ↦ by ring) _
    rw [hsplit, eq_5_1 m hr x, eq_5_2_field m hr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hpow : (-1 : K) ^ (k - 1) = - (-1 : K) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow]
    ring
  rw [hrewrite]
  exact taurasoZhao_swap_collapse n r x

private lemma sigma_monotone_ext {n r : ℕ} {m₁ m₂ : Fin n} (hm : m₁ = m₂)
    {k₁ : {k' : Fin r → Fin (m₁.1 + 1) // Monotone k'}}
    {k₂ : {k' : Fin r → Fin (m₂.1 + 1) // Monotone k'}}
    (hk : ∀ i : Fin r, (k₁.1 i : ℕ) = (k₂.1 i : ℕ)) :
    (⟨m₁, k₁⟩ : Σ m : Fin n, {k' : Fin r → Fin (m.1 + 1) // Monotone k'}) = ⟨m₂, k₂⟩ := by
  subst hm
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦ Fin.ext (hk i))))

private def monotoneLastEquiv (n r : ℕ) :
    {k : Fin (r + 1) → Fin n // Monotone k} ≃
      Σ m : Fin n, {k' : Fin r → Fin (m.1 + 1) // Monotone k'} where
  toFun k :=
    ⟨k.1 ⟨r, Nat.lt_succ_self r⟩,
      ⟨fun i ↦ ⟨(k.1 i.castSucc : ℕ),
          Nat.lt_succ_of_le (k.2 (Fin.le_iff_val_le_val.mpr (by simp)))⟩,
        fun _ _ hij ↦ k.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩⟩
  invFun p :=
    ⟨fun i ↦ if h : (i : ℕ) < r then
        ⟨(p.2.1 ⟨i, h⟩ : ℕ), Nat.lt_of_lt_of_le (p.2.1 ⟨i, h⟩).isLt p.1.isLt⟩
      else p.1,
      fun i j hij ↦ by
        by_cases hj : (j : ℕ) < r
        · have hi : (i : ℕ) < r := Nat.lt_of_le_of_lt hij hj
          simp only [hi, hj, ↓reduceDIte]
          exact p.2.2 (Fin.mk_le_mk.mpr hij)
        · by_cases hi : (i : ℕ) < r
          · simp only [hi, hj, ↓reduceDIte]
            exact Nat.le_of_lt_succ (p.2.1 ⟨i, hi⟩).isLt
          · simp only [hi, hj, ↓reduceDIte]
            exact le_rfl⟩
  left_inv k := by
    ext i
    dsimp only
    by_cases h : (i : ℕ) < r
    · simp [h]
    · have hiL := i.isLt
      have hi : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by simp; omega)
      subst hi
      simp
  right_inv p := by
    rcases p with ⟨m, k'⟩
    dsimp only
    refine sigma_monotone_ext (dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl r))
      fun i ↦ by simp [i.isLt]

/-- Counterexample refuting the literal printed second Tauraso–Zhao weighted star identity. -/
theorem eq_5_3_literal_false :
    ¬ (∀ n r : ℕ, 1 ≤ n → ∀ hr : 1 ≤ r, ∀ x : ℝ,
      (∑ k : {k : Fin r → Fin n // Monotone k},
        (1 + x) ^ ((k.1 ⟨0, hr⟩ : ℕ) + 1) *
          (-1 : ℝ) ^ ((k.1 ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℕ) + 1) *
          (n.choose ((k.1 ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℕ) + 1) : ℝ) *
          ∏ i : Fin r, (1 : ℝ) / ((k.1 i : ℕ) + 1 : ℝ)) =
        ∑ k ∈ Finset.Icc 1 n, (x ^ k - 1) / (k : ℝ) ^ r) := by
  intro h
  have h0 := h 1 1 (by omega) (by omega) (-1 : ℝ)
  have hsingle :
      (∑ k : {k : Fin 1 → Fin 1 // Monotone k},
        (1 + (-1 : ℝ)) ^ ((k.1 ⟨0, by omega⟩ : ℕ) + 1) *
          (-1 : ℝ) ^ ((k.1 ⟨1 - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : ℕ) + 1) *
          ((1 : ℕ).choose ((k.1 ⟨1 - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : ℕ) + 1) : ℝ) *
          ∏ i : Fin 1, (1 : ℝ) / ((k.1 i : ℕ) + 1 : ℝ)) = 0 := by
    rw [Fintype.sum_eq_single ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩]
    · norm_num
    · intro k hk
      exfalso
      apply hk
      exact Subtype.ext (funext fun i ↦ Fin.ext (by have := (k.1 i).isLt; omega))
  rw [hsingle, Finset.Icc_self, Finset.sum_singleton] at h0
  norm_num at h0

/-- Sharp repaired second Tauraso–Zhao weighted star identity in monotone-tuple form over any
field of characteristic zero. -/
theorem eq_5_3_repaired {K : Type*} [Field K] [CharZero K] (n : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (x : K) :
    (∑ k : {k : Fin r → Fin n // Monotone k},
      (1 + x) ^ ((k.1 ⟨0, hr⟩ : ℕ) + 1) *
        (-1 : K) ^ ((k.1 ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℕ) + 1) *
        (n.choose ((k.1 ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℕ) + 1) : K) *
        ∏ i : Fin r, (1 : K) / ((k.1 i : ℕ) + 1 : K)) =
      ∑ k ∈ Finset.Icc 1 n, ((-x) ^ k - 1) / (k : K) ^ r := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  cases r' with
  | zero =>
    let e : {k : Fin 1 → Fin n // Monotone k} ≃ Fin n :=
      { toFun := fun k ↦ k.1 0
        invFun := fun m ↦ ⟨fun _ ↦ m, fun _ _ _ ↦ le_rfl⟩
        left_inv := fun k ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
        right_inv := fun _ ↦ rfl }
    have hsum :
        (∑ k : {k : Fin 1 → Fin n // Monotone k},
          (1 + x) ^ ((k.1 ⟨0, hr⟩ : ℕ) + 1) *
            (-1 : K) ^ ((k.1 ⟨0, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℕ) + 1) *
            (n.choose ((k.1 ⟨0, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℕ) + 1) : K) *
            ∏ i : Fin 1, (1 : K) / ((k.1 i : ℕ) + 1 : K)) =
          ∑ m ∈ Finset.Icc 1 n, (-1 : K) ^ m * (n.choose m : K) * (1 + x) ^ m / (m : K) := by
      rw [Fintype.sum_equiv e _ (fun m : Fin n ↦
        (-1 : K) ^ ((m : ℕ) + 1) * (n.choose ((m : ℕ) + 1) : K) *
          (1 + x) ^ ((m : ℕ) + 1) / ((m : ℕ) + 1 : K)) (fun k ↦ by
        have hk0 : k.1 ⟨0, hr⟩ = k.1 0 := rfl
        simp only [Equiv.coe_fn_mk, e, Fin.prod_univ_one, hk0]
        ring)]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦
        (-1 : K) ^ (j + 1) * (n.choose (j + 1) : K) * (1 + x) ^ (j + 1) / ((j : K) + 1))]
      simp_rw [← Nat.cast_add_one]
      exact sum_Icc_one_succ_shift n
        (fun m ↦ (-1 : K) ^ m * (n.choose m : K) * (1 + x) ^ m / (m : K))
    simpa [pow_one] using hsum.trans (eq_5_3_base n x)
  | succ r' =>
    have hr' : 1 ≤ r' + 1 := by omega
    have hdecomp :
        (∑ k : {k : Fin (r' + 2) → Fin n // Monotone k},
          (1 + x) ^ ((k.1 ⟨0, hr⟩ : ℕ) + 1) *
            (-1 : K) ^ ((k.1 ⟨r' + 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℕ) + 1) *
            (n.choose ((k.1 ⟨r' + 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℕ) + 1) : K) *
            ∏ i : Fin (r' + 2), (1 : K) / ((k.1 i : ℕ) + 1 : K)) =
          ∑ m ∈ Finset.Icc 1 n,
            (-1 : K) ^ m * (n.choose m : K) / (m : K) *
              weightedStarSum m (r' + 1) (fun k ↦ (1 + x) ^ k) (fun k ↦ (1 : K) / k) := by
      rw [Fintype.sum_equiv (monotoneLastEquiv n (r' + 1)) _
        (fun p : Σ m : Fin n, {k' : Fin (r' + 1) → Fin (m.1 + 1) // Monotone k'} ↦
          (-1 : K) ^ ((p.1 : ℕ) + 1) * (n.choose ((p.1 : ℕ) + 1) : K) / ((p.1 : ℕ) + 1 : K) *
            ((1 + x) ^ ((p.2.1 ⟨0, hr'⟩ : ℕ) + 1) *
              ∏ i : Fin (r' + 1), (1 : K) / ((p.2.1 i : ℕ) + 1 : K))) (fun k ↦ by
        rw [Fin.prod_univ_castSucc]
        have h0 : (k.1 ⟨0, hr⟩ : ℕ) = ((monotoneLastEquiv n (r' + 1) k).2.1 ⟨0, hr'⟩ : ℕ) := rfl
        have hlast : (k.1 ⟨r' + 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℕ) =
            ((monotoneLastEquiv n (r' + 1) k).1 : ℕ) := rfl
        have hprod :
            ∏ i : Fin (r' + 1), (1 : K) / ((k.1 i.castSucc : ℕ) + 1 : K) =
              ∏ i : Fin (r' + 1),
                (1 : K) / (((monotoneLastEquiv n (r' + 1) k).2.1 i : ℕ) + 1 : K) := rfl
        have hlast_prod :
            (k.1 (Fin.last (r' + 1)) : ℕ) = ((monotoneLastEquiv n (r' + 1) k).1 : ℕ) := rfl
        rw [h0, hlast, hprod, hlast_prod]
        ring)]
      rw [Fintype.sum_sigma]
      have hinner :
          ∑ m : Fin n, ∑ k' : {k' : Fin (r' + 1) → Fin (m.1 + 1) // Monotone k'},
              (-1 : K) ^ ((m : ℕ) + 1) * (n.choose ((m : ℕ) + 1) : K) / ((m : ℕ) + 1 : K) *
                ((1 + x) ^ ((k'.1 ⟨0, hr'⟩ : ℕ) + 1) *
                  ∏ i : Fin (r' + 1), (1 : K) / ((k'.1 i : ℕ) + 1 : K)) =
            ∑ m : Fin n,
              (-1 : K) ^ ((m : ℕ) + 1) * (n.choose ((m : ℕ) + 1) : K) / ((m : ℕ) + 1 : K) *
                weightedStarSum (m.1 + 1) (r' + 1)
                  (fun k ↦ (1 + x) ^ k) (fun k ↦ (1 : K) / k) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.mul_sum, weightedStarSum_eq_sum_monotone (m.1 + 1) hr']
        simp
      rw [hinner, Fin.sum_univ_eq_sum_range (fun j ↦
        (-1 : K) ^ (j + 1) * (n.choose (j + 1) : K) / ((j : K) + 1) *
          weightedStarSum (j + 1) (r' + 1) (fun k ↦ (1 + x) ^ k) (fun k ↦ (1 : K) / k))]
      simp_rw [← Nat.cast_add_one]
      exact sum_Icc_one_succ_shift n (fun m ↦
        (-1 : K) ^ m * (n.choose m : K) / (m : K) *
          weightedStarSum m (r' + 1) (fun k ↦ (1 + x) ^ k) (fun k ↦ (1 : K) / k))
    exact hdecomp.trans (eq_5_3_succ n hr' x)

end TaurasoZhao

end Papers.arxiv_2610_35021
