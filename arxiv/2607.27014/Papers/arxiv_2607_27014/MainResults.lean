module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor S. Sergeev, "Upper bounds for the
   monotone rank of the unique disjointness matrix", arXiv:2607.27014,
   https://arxiv.org/abs/2607.27014. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Code.HammingCode
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_27014.Defs

import CslibFrontier.Computability.Communication.Nondeterministic.UniqueDisjointnessUpper
import CslibFrontier.Foundations.Combinatorics.LovaszSteinCover
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Main Results of arXiv:2607.27014 (Monotone Rank of Unique Disjointness)

This module formalizes all lemmas and theorems of Igor S. Sergeev, "Upper bounds for the monotone
rank of the unique disjointness matrix" (`arXiv:2607.27014`, `udisj2.tex` and `udisj2_eng.tex`),
directly recalling the canonical `CslibFrontier` proofs under standard Lean axioms.

## Main results

* `Papers.arxiv_2607_27014.lemma_1_cube_partition_three_codes`,
  `Papers.arxiv_2607_27014.lemma_1_cube_partition_three_codes_dist`: **Lemma 1**
  (`udisj2.tex:121-123`) — partitioning the Boolean cube `𝔹^n` into `2n` distance-3 codes.
* `Papers.arxiv_2607_27014.choose_le_two_rpow_binaryEntropyBits`,
  `Papers.arxiv_2607_27014.two_rpow_binaryEntropyBits_div_le_choose`: **Equation (2)**
  (`udisj2.tex:138-143`) — non-asymptotic binomial entropy bounds.
* `Papers.arxiv_2607_27014.theorem_1_sumRank_le_choose_third`,
  `Papers.arxiv_2607_27014.theorem_1_sumRank_le_rpow`,
  `Papers.arxiv_2607_27014.theorem_1_sumRank_bigO`,
  `Papers.arxiv_2607_27014.theorem_1_sumRank_eventually_lt`,
  `Papers.arxiv_2607_27014.theorem_1_sumRank_tendsto_zero`: **Theorem 1**
  (`udisj2.tex:145-148`) — `rk_+ U_n ≾ n^3 (3 / 4^(1/3))^n ≺ 1.89^n`.
* `Papers.arxiv_2607_27014.lemma_2_greedy_uniform_cover`: **Lemma 2**
  (`udisj2.tex:186-195`) — Sapozhenko–Lovász–Stein uniform greedy covering bound.
* `Papers.arxiv_2607_27014.theorem_2_orRank_le`,
  `Papers.arxiv_2607_27014.theorem_2_orRank_poly_tight`,
  `Papers.arxiv_2607_27014.theorem_2_orRank_pure_poly_upper`: **Theorem 2**
  (`udisj2.tex:200-202`) — `rk_∨ U_n ≤ n^{O(1)} (3 / 2)^n` and two-sided tightness with the
  Kaibel–Weltge lower bound.
* `Papers.arxiv_2607_27014.corollary_nonnegRealRank_uniqueDisjointness`: sandwich bounds on the
  nonnegative real rank `rk_{ℝ+} U_n`.
* `Papers.arxiv_2607_27014.nonvacuity_uniqueDisjointness_fin_two`,
  `Papers.arxiv_2607_27014.nonvacuity_lemma_2_fin_three`: non-degenerate intended-domain
  non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2607_27014

open Cslib Cslib.Code Cslib.Communication.Nondeterministic Finset Function

section Section2

/-- **Lemma 1 (`udisj2.tex:121-123`, `udisj2_eng.tex:105-107`)**: for `n ≥ 1`, the
Boolean cube `𝔹^n` (`Fin n → Bool`) can be partitioned into `2n` pairwise-disjoint subsets each
having minimum Hamming distance at least `3`. Recalls `Cslib.Code.exists_partition_minDist_three`.
-/
theorem lemma_1_cube_partition_three_codes {n : ℕ} (hn : 1 ≤ n) :
    ∃ P : Fin (2 * n) → Set (Fin n → Bool),
      Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧ ∀ i, 3 ≤ minDist (P i) :=
  exists_partition_minDist_three hn

/-- Explicit pairwise-distance form of **Lemma 1** (`udisj2.tex:118-123`): each part
is a `3`-code (`∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → 3 ≤ hammingDist x y`). -/
theorem lemma_1_cube_partition_three_codes_dist {n : ℕ} (hn : 1 ≤ n) :
    ∃ P : Fin (2 * n) → Set (Fin n → Bool),
      Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧
        ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → 3 ≤ hammingDist x y := by
  obtain ⟨P, hdisj, huniv, hdist⟩ := exists_partition_minDist_three hn
  refine ⟨P, hdisj, huniv, fun i x hx y hy hxy => ?_⟩
  exact_mod_cast le_minDist_iff.1 (hdist i) x hx y hy hxy

/-- **Equation (2), upper bound (`udisj2.tex:138-143`, `udisj2_eng.tex:122-126`)**: for all
`0 ≤ k ≤ n`, `C(n, k) ≤ 2 ^ (n * H(k / n))`. -/
theorem choose_le_two_rpow_binaryEntropyBits {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropyBits ((k : ℝ) / (n : ℝ))) := by
  rw [two_rpow_mul_binaryEntropyBits]
  rcases le_or_gt (2 * k) n with hhalf | hhalf
  · have hα : (k : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [div_le_div_iff₀ (by exact_mod_cast hn) (by norm_num)]
        exact_mod_cast (by omega : k * 2 ≤ 1 * n)
    have hsum := Cslib.sum_choose_le_exp_mul_binEntropy (n := n) (r := k)
      (by positivity) hα (by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [Nat.le_zero.1 hk]
        · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
          rw [div_mul_cancel₀ _ hnR])
    have hsingle : (n.choose k : ℝ) ≤ ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) :=
      Finset.single_le_sum (f := fun j => (n.choose j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_self k))
    exact hsingle.trans hsum
  · have hn : 0 < n := by omega
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hsym : 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hk]
      field_simp [hnR]
    rw [← Real.binEntropy_one_sub, hsym, ← Nat.choose_symm hk]
    have hα : ((n - k : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast hn) (by norm_num)]
      exact_mod_cast (by omega : (n - k) * 2 ≤ 1 * n)
    have hsum := Cslib.sum_choose_le_exp_mul_binEntropy (n := n) (r := n - k)
      (by positivity) hα (by rw [div_mul_cancel₀ _ hnR])
    have hsingle : (n.choose (n - k) : ℝ) ≤
        ∑ j ∈ Finset.range (n - k + 1), (n.choose j : ℝ) :=
      Finset.single_le_sum (f := fun j => (n.choose j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_self (n - k)))
    exact hsingle.trans hsum

/-- **Equation (2), lower bound (`udisj2.tex:138-143`, `udisj2_eng.tex:122-126`)**: for all
`0 ≤ k ≤ n`, `2 ^ (n * H(k / n)) / (n + 1) ≤ C(n, k)`. -/
theorem two_rpow_binaryEntropyBits_div_le_choose {n k : ℕ} (hk : k ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) * binaryEntropyBits ((k : ℝ) / (n : ℝ))) / (n + 1 : ℝ) ≤
      (n.choose k : ℝ) := by
  rw [two_rpow_mul_binaryEntropyBits, div_le_iff₀ (by positivity)]
  simpa only [mul_comm (n.choose k : ℝ)] using Cslib.exp_mul_binEntropy_le_succ_mul_choose hk

/-- **Theorem 1, exact combinatorial bound (`udisj2.tex:145-148`, `udisj2_eng.tex:128-131`)**:
`rk_+ U_n ≤ (n + 1) ^ 3 * C(n, ⌊n / 3⌋)`. Recalls
`Cslib.Communication.Nondeterministic.partitionCoverNumber_uniqueDisjointnessRel_le`. -/
theorem theorem_1_sumRank_le_choose_third (n : ℕ) :
    sumRank (uniqueDisjointnessRel (Fin n)) ≤
      (((n + 1) ^ 3 * n.choose (n / 3) : ℕ) : ℕ∞) := by
  simpa only [Fintype.card_fin] using
    partitionCoverNumber_uniqueDisjointnessRel_le (α := Fin n)

/-- **Theorem 1, real exponential bound (`udisj2.tex:145-148`, `udisj2_eng.tex:128-131`)**: for
every `n`, `rk_+ U_n` is a finite natural number `r ≤ (n + 1) ^ 3 * (3 / 4 ^ (1 / 3)) ^ n`.
Recalls
`Cslib.Communication.Nondeterministic.exists_partitionCoverNumber_uniqueDisjointnessRel_le_rpow`.
-/
theorem theorem_1_sumRank_le_rpow (n : ℕ) :
    ∃ r : ℕ,
      sumRank (uniqueDisjointnessRel (Fin n)) = r ∧
        (r : ℝ) ≤ (n + 1 : ℝ) ^ 3 * (3 / (4 : ℝ) ^ (1 / 3 : ℝ)) ^ n := by
  simpa only [Fintype.card_fin] using
    exists_partitionCoverNumber_uniqueDisjointnessRel_le_rpow (α := Fin n)

/-- **Theorem 1, big-O form (`udisj2.tex:146`, `udisj2_eng.tex:129`)**:
`rk_+ U_n ≾ n ^ 3 * (3 / 4 ^ (1 / 3)) ^ n` with explicit constant `8` for all `n ≥ 1`. -/
theorem theorem_1_sumRank_bigO :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 1, ∃ r : ℕ,
      sumRank (uniqueDisjointnessRel (Fin n)) = r ∧
        (r : ℝ) ≤ C * (n : ℝ) ^ 3 * (3 / (4 : ℝ) ^ (1 / 3 : ℝ)) ^ n := by
  refine ⟨8, by norm_num, fun n hn => ?_⟩
  obtain ⟨r, hr, hr_le⟩ := theorem_1_sumRank_le_rpow n
  refine ⟨r, hr, hr_le.trans ?_⟩
  have hn1 : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcube : (n + 1 : ℝ) ^ 3 ≤ 8 * (n : ℝ) ^ 3 := by
    calc (n + 1 : ℝ) ^ 3 ≤ (2 * (n : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn1 3
      _ = 8 * (n : ℝ) ^ 3 := by ring
  have hbase : (0 : ℝ) ≤ (3 / (4 : ℝ) ^ (1 / 3 : ℝ)) ^ n := by positivity
  exact (mul_le_mul_of_nonneg_right hcube hbase).trans_eq (by ring)

/-- **Theorem 1, asymptotic `1.89 ^ n` form (`udisj2.tex:146-147`, `udisj2_eng.tex:129-130`)**: for
all sufficiently large `n`, `rk_+ U_n < 1.89 ^ n`. Recalls
`Cslib.Communication.Nondeterministic.eventually_partitionCoverNumber_uniqueDisjointnessRel_lt`. -/
theorem theorem_1_sumRank_eventually_lt :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ r : ℕ,
        sumRank (uniqueDisjointnessRel (Fin n)) = r ∧
          (r : ℝ) < (189 / 100 : ℝ) ^ n :=
  eventually_partitionCoverNumber_uniqueDisjointnessRel_lt

/-- **Theorem 1, little-o form (`udisj2.tex:146-147`, `udisj2_eng.tex:129-130`)**: `rk_+ U_n` is
finite for every `n` and `rk_+ U_n / 1.89 ^ n → 0` as `n → ∞`, formalizing `≺ 1.89 ^ n` strictly
in the sense `o(1.89 ^ n)`. -/
theorem theorem_1_sumRank_tendsto_zero :
    (∀ n : ℕ, sumRank (uniqueDisjointnessRel (Fin n)) ≠ ⊤) ∧
      Filter.Tendsto
        (fun n : ℕ =>
          ((sumRank (uniqueDisjointnessRel (Fin n))).toNat : ℝ) / (189 / 100 : ℝ) ^ n)
        Filter.atTop (nhds 0) := by
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨r, hr, -⟩ := theorem_1_sumRank_le_rpow n
    rw [hr]
    exact ENat.natCast_ne_top r
  · have hratio_lt : (3 / (4 : ℝ) ^ (1 / 3 : ℝ)) / (189 / 100 : ℝ) < 1 := by
      rw [div_lt_one (by norm_num)]
      have h4_3 : ((4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hcube : (3 / (4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < (189 / 100 : ℝ) ^ 3 := by
        rw [div_pow, h4_3]
        norm_num
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 189 / 100) hge 3
      linarith
    let q : ℝ := (189 / 100 : ℝ) / (3 / (4 : ℝ) ^ (1 / 3 : ℝ))
    have hq : 1 < q := by
      simp only [q]
      rw [one_lt_div (by positivity)]
      exact (div_lt_one (by norm_num)).1 hratio_lt
    have hlim : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 3) / q ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 3 hq
    have hlim_shift :
        Filter.Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 3) / q ^ (n + 1))
          Filter.atTop (nhds 0) :=
      hlim.comp (Filter.tendsto_add_atTop_nat 1)
    have hlim_scaled :
        Filter.Tendsto (fun n : ℕ => q * ((((n + 1 : ℕ) : ℝ) ^ 3) / q ^ (n + 1)))
          Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hlim_shift.const_mul q
    refine squeeze_zero (fun _n => by positivity) (fun n => ?_) hlim_scaled
    obtain ⟨r, hr, hr_le⟩ := theorem_1_sumRank_le_rpow n
    have htoNat : (sumRank (uniqueDisjointnessRel (Fin n))).toNat = r := by
      rw [hr]
      rfl
    rw [htoNat]
    have hq_ne : q ≠ 0 := (zero_lt_one.trans hq).ne'
    have hrew : q * ((((n + 1 : ℕ) : ℝ) ^ 3) / q ^ (n + 1)) =
        ((n + 1 : ℝ) ^ 3 * (3 / (4 : ℝ) ^ (1 / 3 : ℝ)) ^ n) / (189 / 100 : ℝ) ^ n := by
      rw [pow_succ' q n]
      have hq_inv : (q ^ n)⁻¹ = ((3 / (4 : ℝ) ^ (1 / 3 : ℝ)) ^ n) / (189 / 100 : ℝ) ^ n := by
        simp only [q, div_pow, inv_div]
      calc q * ((((n + 1 : ℕ) : ℝ) ^ 3) / (q * q ^ n))
          = ((((n + 1 : ℕ) : ℝ) ^ 3) * (q ^ n)⁻¹) := by
              field_simp [hq_ne]
        _ = ((n + 1 : ℝ) ^ 3 * (3 / (4 : ℝ) ^ (1 / 3 : ℝ)) ^ n) / (189 / 100 : ℝ) ^ n := by
              rw [hq_inv]; push_cast; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hr_le (by positivity)

end Section2

section Section3

/-- **Lemma 2 (`udisj2.tex:186-195`, `udisj2_eng.tex:166-171`)**
(Sapozhenko–Lovász–Stein uniform greedy covering bound): if `F ⊆ 2^X` uniformly covers a nonempty
finite set `X` with common degree `d ≥ 1`, then `F` contains a cover `G ⊆ F` of `X` of size at most
`(1 + ln |X|) * |X| / s`, where `s = (∑ A ∈ F, |A|) / |F|` is the average cardinality of a set in
`F`. Recalls `Cslib.exists_subset_cover_card_le_of_uniform`. -/
theorem lemma_2_greedy_uniform_cover {α : Type*} [DecidableEq α]
    {X : Finset α} (hX : X.Nonempty) {F : Finset (Finset α)} (hF : F ⊆ X.powerset)
    {d : ℕ} (hd : 1 ≤ d) (hunif : ∀ x ∈ X, (F.filter (x ∈ ·)).card = d) :
    ∃ G ⊆ F, X ⊆ G.biUnion id ∧
      (G.card : ℝ) ≤ (1 + Real.log X.card) * X.card / ((∑ A ∈ F, (A.card : ℝ)) / F.card) :=
  exists_subset_cover_card_le_of_uniform hX hF hd hunif

/-- **Theorem 2, explicit bound (`udisj2.tex:200-202`, `udisj2_eng.tex:175-177`)**: for every `n`,
`rk_∨ U_n` is a finite natural number `r ≤ 8 * (n + 1) ^ 7 * (3 / 2) ^ n`. Recalls
`Cslib.Communication.Nondeterministic.exists_coverNumber_uniqueDisjointnessRel_le`. -/
theorem theorem_2_orRank_le (n : ℕ) :
    ∃ r : ℕ,
      orRank (uniqueDisjointnessRel (Fin n)) = r ∧
        (r : ℝ) ≤ 8 * (n + 1 : ℝ) ^ 7 * (3 / 2 : ℝ) ^ n := by
  simpa only [Fintype.card_fin] using
    exists_coverNumber_uniqueDisjointnessRel_le (α := Fin n)

/-- **Theorem 2, exact `ℕ∞` bound (`udisj2.tex:200-202`)**:
`2 ^ n * rk_∨ U_n ≤ 8 * (n + 1) ^ 7 * 3 ^ n`. Recalls
`Cslib.Communication.Nondeterministic.two_pow_mul_coverNumber_uniqueDisjointnessRel_le`. -/
theorem theorem_2_two_pow_mul_orRank_le (n : ℕ) :
    (2 ^ n : ℕ∞) * orRank (uniqueDisjointnessRel (Fin n)) ≤
      ((8 * (n + 1) ^ 7 * 3 ^ n : ℕ) : ℕ∞) := by
  simpa only [Fintype.card_fin] using
    two_pow_mul_coverNumber_uniqueDisjointnessRel_le (α := Fin n)

/-- **Theorem 2, two-sided polynomial tightness (`udisj2.tex:32-34, 200-202`)**: combining Theorem 2
with the Kaibel–Weltge lower bound gives explicit `C, k : ℕ` (`C = 1024, k = 7`) such that for all
`n ≥ 1`, `(3 / 2) ^ n ≤ rk_∨ U_n ≤ C * n ^ k * (3 / 2) ^ n`. Recalls
`Cslib.Communication.Nondeterministic.exists_poly_coverNumber_uniqueDisjointnessRel`. -/
theorem theorem_2_orRank_poly_tight :
    ∃ C k : ℕ, ∀ n ≥ 1, ∃ r : ℕ,
      orRank (uniqueDisjointnessRel (Fin n)) = r ∧
        (3 / 2 : ℝ) ^ n ≤ r ∧ (r : ℝ) ≤ C * (n : ℝ) ^ k * (3 / 2 : ℝ) ^ n :=
  exists_poly_coverNumber_uniqueDisjointnessRel

/-- **Theorem 2, pure `n ^ k * (3 / 2) ^ n` upper bound (`udisj2.tex:200-202`)**: for all `n ≥ 2`,
`rk_∨ U_n ≤ n ^ 17 * (3 / 2) ^ n`, absorbing the leading constant into the polynomial exponent
to match `rk_∨ U_n ≤ n^{O(1)} (3 / 2)^n` verbatim. -/
theorem theorem_2_orRank_pure_poly_upper :
    ∃ k : ℕ, ∀ n ≥ 2, ∃ r : ℕ,
      orRank (uniqueDisjointnessRel (Fin n)) = r ∧
        (r : ℝ) ≤ (n : ℝ) ^ k * (3 / 2 : ℝ) ^ n := by
  refine ⟨17, fun n hn => ?_⟩
  obtain ⟨r, hr, hr_le⟩ := theorem_2_orRank_le n
  refine ⟨r, hr, hr_le.trans ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by linarith
  have hpow7 : (n + 1 : ℝ) ^ 7 ≤ 128 * (n : ℝ) ^ 7 := by
    calc (n + 1 : ℝ) ^ 7 ≤ (2 * (n : ℝ)) ^ 7 := pow_le_pow_left₀ (by positivity) hn1 7
      _ = 128 * (n : ℝ) ^ 7 := by ring
  have h1024 : (1024 : ℝ) ≤ (n : ℝ) ^ 10 := by
    calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
      _ ≤ (n : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hn2 10
  calc 8 * (n + 1 : ℝ) ^ 7 * (3 / 2 : ℝ) ^ n
      ≤ 8 * (128 * (n : ℝ) ^ 7) * (3 / 2 : ℝ) ^ n := by gcongr
    _ = 1024 * (n : ℝ) ^ 7 * (3 / 2 : ℝ) ^ n := by ring
    _ ≤ (n : ℝ) ^ 10 * (n : ℝ) ^ 7 * (3 / 2 : ℝ) ^ n := by gcongr
    _ = (n : ℝ) ^ 17 * (3 / 2 : ℝ) ^ n := by ring

/-- **Corollary for the nonnegative real rank `rk_{ℝ+} U_n`**: combining the monotone rank chain
`rk_∨ U_n ≤ rk_{ℝ+} U_n ≤ rk_+ U_n` with the Kaibel–Weltge lower bound and Theorem 1 gives
`(3 / 2) ^ n ≤ rk_{ℝ+} U_n ≤ (n + 1) ^ 3 * (3 / 4 ^ (1 / 3)) ^ n` for every `n`. -/
theorem corollary_nonnegRealRank_uniqueDisjointness (n : ℕ) :
    ∃ r : ℕ,
      nonnegRealRank (uniqueDisjointnessRel (Fin n)) = r ∧
        (3 / 2 : ℝ) ^ n ≤ r ∧
        (r : ℝ) ≤ (n + 1 : ℝ) ^ 3 * (3 / (4 : ℝ) ^ (1 / 3 : ℝ)) ^ n := by
  obtain ⟨r_sum, hr_sum, hr_sum_le⟩ := theorem_1_sumRank_le_rpow n
  have hle : nonnegRealRank (uniqueDisjointnessRel (Fin n)) ≤ (r_sum : ℕ∞) :=
    (nonnegRealRank_le_sumRank _).trans hr_sum.le
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)
  have hr_le_sum : r ≤ r_sum := by
    rw [← hr] at hle
    exact_mod_cast hle
  have hlow : (3 / 2 : ℝ) ^ n ≤ r :=
    three_div_two_pow_le_orRank_uniqueDisjointness
      ((orRank_le_nonnegRealRank _).trans hr.symm.le)
  exact ⟨r, hr.symm, hlow, (by exact_mod_cast hr_le_sum : (r : ℝ) ≤ r_sum).trans hr_sum_le⟩

end Section3

section Witnesses

/-- Non-degenerate intended-domain witness for `U_2`: exhibits all three partial-matrix entry
types (`1` on disjoint subsets, `0` on size-`1` intersection, `*` on size-`2` intersection)
together with the two-sided rank bounds on `Fin 2`. -/
theorem nonvacuity_uniqueDisjointness_fin_two :
    (¬ uniqueDisjointnessRel (Fin 2) {0} {1} false) ∧
    (¬ uniqueDisjointnessRel (Fin 2) {0} {0, 1} true) ∧
    (uniqueDisjointnessRel (Fin 2) {0, 1} {0, 1} true ∧
      uniqueDisjointnessRel (Fin 2) {0, 1} {0, 1} false) ∧
    (∃ r : ℕ, orRank (uniqueDisjointnessRel (Fin 2)) = r ∧
      (3 / 2 : ℝ) ^ 2 ≤ r ∧ (r : ℝ) ≤ 8 * (2 + 1 : ℝ) ^ 7 * (3 / 2 : ℝ) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [uniqueDisjointnessRel_one_iff]; decide
  · rw [uniqueDisjointnessRel_zero_iff]; decide
  · rw [uniqueDisjointnessRel_star_iff]; decide
  · obtain ⟨r, hr, hr_le⟩ := theorem_2_orRank_le 2
    exact ⟨r, hr, three_div_two_pow_le_orRank_uniqueDisjointness hr.le, hr_le⟩

/-- Non-degenerate intended-domain witness for **Lemma 2** (`udisj2.tex:186-195`): on `X = Fin 3`,
the `2`-element subsets form a `2`-uniform cover of average cardinality `2` admitting a cover of
size `2 ≤ (1 + ln 3) * 3 / 2`. -/
theorem nonvacuity_lemma_2_fin_three :
    let X : Finset (Fin 3) := Finset.univ
    let F : Finset (Finset (Fin 3)) := X.powersetCard 2
    X.Nonempty ∧ F ⊆ X.powerset ∧ (∀ x ∈ X, (F.filter (x ∈ ·)).card = 2) ∧
      ∃ G ⊆ F, X ⊆ G.biUnion id ∧
        (G.card : ℝ) ≤ (1 + Real.log X.card) * X.card / ((∑ A ∈ F, (A.card : ℝ)) / F.card) := by
  dsimp only
  have hX : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
  have hF : (Finset.univ : Finset (Fin 3)).powersetCard 2 ⊆
      (Finset.univ : Finset (Fin 3)).powerset :=
    fun _s hs => Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hs).1
  have hunif : ∀ x ∈ (Finset.univ : Finset (Fin 3)),
      (((Finset.univ : Finset (Fin 3)).powersetCard 2).filter (x ∈ ·)).card = 2 := by
    decide
  exact ⟨hX, hF, hunif, lemma_2_greedy_uniform_cover hX hF (by norm_num) hunif⟩

end Witnesses

end Papers.arxiv_2607_27014
