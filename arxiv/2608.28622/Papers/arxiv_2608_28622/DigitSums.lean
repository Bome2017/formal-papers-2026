module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Yang, Erik Edward Aldape, Beren
   Millidge, "PUFFER: Incremental Fuzzy Deduplication for Continuously Evolving Corpora",
   arXiv:2608.28622, https://arxiv.org/abs/2608.28622. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Base-`T` Counter Model, Digit Sums, and Smooth Asymptotics

This module formalizes the first half of Appendix E (`app:lambert`, lines 1130–1285) of
`arXiv:2608.28622` (*PUFFER: Incremental Fuzzy Deduplication for Continuously Evolving Corpora*):
the base-`T` counter segment model, exact optimization objective `C_K(T)` (`eq:exact-objective`),
closed-form per-level digit totals `G_ℓ` (`eq:digit-sum-exact`), exact cumulative novel screening
formula (`eq:novel-finite-exact`), exact rewrite digit identity (`eq:rewrite-digit-exact`),
smooth asymptotics of `Σ_0`, `Σ_1`, and `Ψ_K(T)`, the duplicate early-stopping fixed point
`E = (T + 3) / 4`, and the Gamma / Stirling asymptotic formula for `B_M̄`.

## Main definitions

* `Papers.arxiv_2608_28622.baseTDigit`, `counterSegCount`, `weightedDigitSum`: base-`T` digit
  `d_ℓ(n)`, live-segment count `S_T(k)`, and level-weighted digit sum `w_T(n)`.
* `Papers.arxiv_2608_28622.liveSegmentSizes`, `novelScreenCost`, `dupScreenCost`,
  `cumScreenCost`, `rewriteCount`, `exactObjective`: the exact optimization model
  (`eq:exact-objective`).
* `Papers.arxiv_2608_28622.perLevelDigitTotal`, `sigma0`, `sigma1`: exact digit totals
  `G_ℓ`, `Σ_0`, and `Σ_1`.
* `Papers.arxiv_2608_28622.avgLogSize`: exact average log corpus size `B_M̄`.

## Main results

* `Papers.arxiv_2608_28622.sum_liveSegmentSizes_eq`: retained corpus size `N_{k-1} = q(k - 1)`.
* `Papers.arxiv_2608_28622.dupScreenCostOfList_eq_expected_prefix`: suffix-mass formula equals
  expected first-match prefix cost under uniform match location.
* `Papers.arxiv_2608_28622.novelScreenCost_eq_counter`, `perLevelDigitTotal_eq`,
  `cumNovelCost_eq_sigma`, `rewriteCount_eq_digitSum`: exact closed-form digit identities
  (`eq:digit-sum-exact`, `eq:novel-finite-exact`, `eq:rewrite-digit-exact`).
* `Papers.arxiv_2608_28622.sigma0_asymptotic`, `sigma1_asymptotic`, `rewriteCount_asymptotic`:
  equidistribution asymptotics up to `O_T(M)`, `O_T(M L)`, and `O_T(q M)`.
* `Papers.arxiv_2608_28622.dupProbe_fixedPoint`, `dupProbe_avg_occupancy`,
  `avgLogSize_eq_gamma`, `avgLogSize_asymptotic`: duplicate expected probe count and Stirling
  asymptotic for `B_M̄`.
-/

public section

namespace Papers.arxiv_2608_28622

section BaseTDigits

/-- The `ℓ`-th base-`T` digit `d_ℓ(n) = (n / T ^ ℓ) % T` (Appendix E, `app:lambert`, line 1137). -/
def baseTDigit (T ℓ n : ℕ) : ℕ :=
  (n / T ^ ℓ) % T

/-- Agreement between `baseTDigit` and Mathlib's `Nat.digits`. -/
theorem baseTDigit_eq_getD_digits {T : ℕ} (hT : 2 ≤ T) (ℓ n : ℕ) :
    baseTDigit T ℓ n = (Nat.digits T n).getD ℓ 0 :=
  (Nat.getD_digits n ℓ hT).symm

/-- Every base-`T` digit is strictly smaller than `T` when `T > 0`. -/
theorem baseTDigit_lt {T : ℕ} (hT : 0 < T) (ℓ n : ℕ) : baseTDigit T ℓ n < T :=
  Nat.mod_lt _ hT

/-- Digits above `n`'s highest power vanish: `n < T ^ ℓ → d_ℓ(n) = 0`. -/
theorem baseTDigit_eq_zero_of_lt {T ℓ n : ℕ} (h : n < T ^ ℓ) : baseTDigit T ℓ n = 0 := by
  simp [baseTDigit, Nat.div_eq_of_lt h]

/-- Base-`T` expansion identity: `∑ ℓ < L, d_ℓ(n) * T ^ ℓ = n` whenever `n < T ^ L`. -/
theorem sum_baseTDigit_mul_pow {T L n : ℕ} (hT : 2 ≤ T) (hn : n < T ^ L) :
    ∑ ℓ ∈ Finset.range L, baseTDigit T ℓ n * T ^ ℓ = n := by
  induction L generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    subst hn
    simp
  | succ L ih =>
    have hdiv_lt : n / T < T ^ L := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < T)]
      simpa [pow_succ] using hn
    rw [Finset.sum_range_succ']
    have hshift : ∑ k ∈ Finset.range L, baseTDigit T (k + 1) n * T ^ (k + 1) =
        T * ∑ k ∈ Finset.range L, baseTDigit T k (n / T) * T ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hd : baseTDigit T (k + 1) n = baseTDigit T k (n / T) := by
        simp [baseTDigit, pow_succ', Nat.div_div_eq_div_mul]
      rw [hd, pow_succ']
      ring
    rw [hshift, ih hdiv_lt]
    simp only [baseTDigit, pow_zero, Nat.div_one, mul_one]
    exact Nat.div_add_mod n T

/-- Shifted base-`T` expansion for floor quotients:
`⌊n / T ^ j⌋ = ∑_{ℓ = j}^{L - 1} d_ℓ(n) * T ^ (ℓ - j)` whenever `n < T ^ L` and `j ≤ L`
(Appendix E, `app:lambert`, line 1228). -/
theorem div_pow_eq_sum_baseTDigit {T L j n : ℕ} (hT : 2 ≤ T) (hn : n < T ^ L) (hj : j ≤ L) :
    n / T ^ j = ∑ ℓ ∈ Finset.Ico j L, baseTDigit T ℓ n * T ^ (ℓ - j) := by
  have hlt : n / T ^ j < T ^ (L - j) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0 < T))]
    rw [← pow_add, Nat.sub_add_cancel hj]
    exact hn
  have hexp := sum_baseTDigit_mul_pow hT hlt
  rw [← hexp]
  refine Finset.sum_nbij (fun k => k + j) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico]
    omega
  · intro a _ b _ h
    dsimp only at h
    omega
  · intro ℓ hℓ
    simp only [Finset.mem_coe, Finset.mem_Ico] at hℓ
    exact ⟨ℓ - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
  · intro k _
    have hd : baseTDigit T k (n / T ^ j) = baseTDigit T (k + j) n := by
      simp [baseTDigit, Nat.div_div_eq_div_mul, ← pow_add, add_comm]
    rw [hd, Nat.add_sub_cancel]

end BaseTDigits

section CounterModel

/-- Live-segment count `S_T(k) = 1 + ∑_ℓ d_ℓ(k - 2)` when screening release `k`
(Appendix E, `app:lambert`, line 1141). -/
def counterSegCount (T k : ℕ) : ℕ :=
  1 + ∑ ℓ ∈ Finset.range (Nat.log T (k - 2) + 1), baseTDigit T ℓ (k - 2)

/-- Level-weighted digit sum `w_T(n) = ∑_ℓ ℓ * d_ℓ(n)` (Appendix E, `app:lambert`, line 1195). -/
def weightedDigitSum (T n : ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.range (Nat.log T n + 1), ℓ * baseTDigit T ℓ n

/-- Non-increasing list of live segment sizes when screening release `k`: `d_ℓ(k - 2)` segments
of size `q * T ^ ℓ` from highest level down to level `0`, followed by one protected segment of
size `q` (Appendix E, `app:lambert`, lines 1136–1147). -/
noncomputable def liveSegmentSizes (q : ℝ) (T k : ℕ) : List ℝ :=
  ((List.range (Nat.log T (k - 2) + 1)).reverse.flatMap
    (fun ℓ => List.replicate (baseTDigit T ℓ (k - 2)) (q * (T : ℝ) ^ ℓ))) ++ [q]

/-- Sum of `l.flatMap f` equals the sum of `(f x).sum` over `x ∈ l`. -/
private theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]

/-- Sum of `(List.range n).map f` equals `∑ i ∈ Finset.range n, f i`. -/
private theorem list_sum_map_range {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

/-- Helper: flattening reversed levels yields a non-increasing list of segment sizes `≥ q`. -/
private theorem pairwise_ge_flatMap_levels {q : ℝ} (hq : 0 ≤ q) {T : ℕ} (hT : 1 ≤ T) (n L : ℕ) :
    let segs := (List.range L).reverse.flatMap
      (fun ℓ => List.replicate (baseTDigit T ℓ n) (q * (T : ℝ) ^ ℓ))
    segs.Pairwise (· ≥ ·) ∧ ∀ x ∈ segs, q ≤ x := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.flatMap_cons]
    obtain ⟨hpw, hge⟩ := ih
    have hrep_pw : (List.replicate (baseTDigit T L n) (q * (T : ℝ) ^ L)).Pairwise (· ≥ ·) :=
      List.pairwise_replicate.mpr (Or.inr le_rfl)
    have hmem_le : ∀ x ∈ (List.range L).reverse.flatMap
        (fun ℓ => List.replicate (baseTDigit T ℓ n) (q * (T : ℝ) ^ ℓ)),
        x ≤ q * (T : ℝ) ^ L := by
      intro x hx
      rw [List.mem_flatMap] at hx
      obtain ⟨ℓ, hℓ, hxℓ⟩ := hx
      rw [List.mem_reverse, List.mem_range] at hℓ
      rw [List.mem_replicate] at hxℓ
      rw [hxℓ.2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 hℓ.le) hq
    refine ⟨List.pairwise_append.mpr ⟨hrep_pw, hpw, ?_⟩, ?_⟩
    · intro a ha b hb
      rw [List.mem_replicate] at ha
      rw [ha.2]
      exact hmem_le b hb
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · rw [List.mem_replicate] at h1
        rw [h1.2]
        exact le_mul_of_one_le_right hq (one_le_pow₀ hT1)
      · exact hge x h2

/-- Live segments in `liveSegmentSizes` are ordered in non-increasing size
`n_{k,1} ≥ ⋯ ≥ n_{k, S_T(k)}` (Appendix E, `app:lambert`, line 1147). -/
theorem liveSegmentSizes_pairwise_ge {q : ℝ} (hq : 0 ≤ q) {T : ℕ} (hT : 1 ≤ T) (k : ℕ) :
    (liveSegmentSizes q T k).Pairwise (· ≥ ·) := by
  obtain ⟨hpw, hge⟩ := pairwise_ge_flatMap_levels hq hT (k - 2) (Nat.log T (k - 2) + 1)
  unfold liveSegmentSizes
  refine List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  rw [List.mem_singleton] at hb
  rw [hb]
  exact hge a ha

/-- The number of live segments in `liveSegmentSizes q T k` equals `counterSegCount T k`. -/
theorem length_liveSegmentSizes (q : ℝ) (T k : ℕ) :
    (liveSegmentSizes q T k).length = counterSegCount T k := by
  unfold liveSegmentSizes counterSegCount
  rw [List.length_append, List.length_singleton, List.length_flatMap, List.map_reverse,
    List.sum_reverse]
  have hlen : (List.range (Nat.log T (k - 2) + 1)).map
      (fun ℓ => (List.replicate (baseTDigit T ℓ (k - 2)) (q * (T : ℝ) ^ ℓ)).length) =
      (List.range (Nat.log T (k - 2) + 1)).map (fun ℓ => baseTDigit T ℓ (k - 2)) := by
    refine List.map_congr_left fun ℓ _ => List.length_replicate
  rw [hlen, list_sum_map_range, add_comm]

/-- Total retained corpus size across live segments at release `k ≥ 2` equals `N_{k-1} = q(k - 1)`
(Appendix E, `app:lambert`, lines 1138–1149). -/
theorem sum_liveSegmentSizes_eq (q : ℝ) {T k : ℕ} (hT : 2 ≤ T) (hk : 2 ≤ k) :
    (liveSegmentSizes q T k).sum = q * ((k - 1 : ℕ) : ℝ) := by
  unfold liveSegmentSizes
  rw [List.sum_append, List.sum_singleton, list_sum_flatMap, List.map_reverse, List.sum_reverse]
  have hmap : ((List.range (Nat.log T (k - 2) + 1)).map
      (fun ℓ => (List.replicate (baseTDigit T ℓ (k - 2)) (q * (T : ℝ) ^ ℓ)).sum)).sum =
      ∑ ℓ ∈ Finset.range (Nat.log T (k - 2) + 1),
        (baseTDigit T ℓ (k - 2) : ℝ) * (q * (T : ℝ) ^ ℓ) := by
    rw [list_sum_map_range]
    refine Finset.sum_congr rfl fun ℓ _ => by simp [List.sum_replicate, nsmul_eq_mul]
  rw [hmap]
  have hfact : ∑ ℓ ∈ Finset.range (Nat.log T (k - 2) + 1),
        (baseTDigit T ℓ (k - 2) : ℝ) * (q * (T : ℝ) ^ ℓ) =
      q * ((∑ ℓ ∈ Finset.range (Nat.log T (k - 2) + 1),
        baseTDigit T ℓ (k - 2) * T ^ ℓ : ℕ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => by ring
  rw [hfact, sum_baseTDigit_mul_pow hT (Nat.lt_pow_succ_log_self (by omega : 1 < T) (k - 2))]
  have hk1 : ((k - 1 : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) + 1 := by
    have : k - 1 = (k - 2) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  rw [hk1]
  ring

/-- Novel key screening comparison count `F_T(k) = ∑_r log₂(n_{k,r})` at release `k`
(Appendix E, `app:lambert`, line 1150). -/
noncomputable def novelScreenCost (q : ℝ) (T k : ℕ) : ℝ :=
  ((liveSegmentSizes q T k).map (Real.logb 2)).sum

/-- Expected duplicate key screening comparison count from an arbitrary ordered list of segment
sizes: `D = (1 / N) ∑_r M_r log₂(n_r)` where `M_r = ∑_{j ≥ r} n_j`
(Appendix E, `app:lambert`, line 1155). -/
noncomputable def dupScreenCostOfList (segs : List ℝ) : ℝ :=
  (∑ r : Fin segs.length, (segs.drop r.val).sum * Real.logb 2 segs[r]) / segs.sum

/-- Helper: suffix sum `(segs.drop k).sum` as a `Fin`-indexed sum. -/
private theorem sum_drop_eq_sum_fin (segs : List ℝ) (k : ℕ) :
    (segs.drop k).sum = ∑ j : Fin segs.length, if k ≤ j.val then segs[j] else 0 := by
  induction segs generalizing k with
  | nil => simp
  | cons a tl ih =>
    cases k with
    | zero =>
      have h0 := ih 0
      rw [List.drop_zero] at h0
      rw [List.drop_zero, List.sum_cons, h0]
      change a + ∑ j : Fin tl.length, (if 0 ≤ j.val then tl[j] else 0) =
        ∑ j : Fin (tl.length + 1), if 0 ≤ j.val then (a :: tl)[j] else 0
      rw [Fin.sum_univ_succ]
      simp
    | succ k' =>
      rw [List.drop_succ_cons, ih k']
      change (∑ j : Fin tl.length, if k' ≤ j.val then tl[j] else 0) =
        ∑ j : Fin (tl.length + 1), if k' + 1 ≤ j.val then (a :: tl)[j] else 0
      rw [Fin.sum_univ_succ]
      simp

/-- **Fubini / summation-by-parts identity for duplicate screening**: the suffix-mass formula
`(1 / N) ∑_r M_r c_r` equals the exact expected prefix comparison cost
`∑_j (n_j / N) (∑_{r ≤ j} c_r)` of a uniformly distributed duplicate stopping at its first match
(Appendix E, `app:lambert`, lines 1150–1155). -/
theorem dupScreenCostOfList_eq_expected_prefix (segs : List ℝ) :
    dupScreenCostOfList segs =
      ∑ j : Fin segs.length,
        (segs[j] / segs.sum) *
          (∑ r : Fin segs.length, if r.val ≤ j.val then Real.logb 2 segs[r] else 0) := by
  unfold dupScreenCostOfList
  simp_rw [sum_drop_eq_sum_fin, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

/-- Expected duplicate screening comparison count `D_T(k)` at release `k`
(Appendix E, `app:lambert`, line 1155). -/
noncomputable def dupScreenCost (q : ℝ) (T k : ℕ) : ℝ :=
  dupScreenCostOfList (liveSegmentSizes q T k)

/-- Cumulative novel screening comparisons `𝔉_K(T) = ∑_{k=2}^K F_T(k)`
(Appendix E, `app:lambert`, line 1160). -/
noncomputable def cumNovelCost (q : ℝ) (T K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 K, novelScreenCost q T k

/-- Cumulative duplicate screening comparisons `𝔇_K(T) = ∑_{k=2}^K D_T(k)`
(Appendix E, `app:lambert`, line 1162). -/
noncomputable def cumDupCost (q : ℝ) (T K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 K, dupScreenCost q T k

/-- Cumulative expected screening comparisons `Φ_K(T) = m (ν 𝔉_K(T) + (1 - ν) 𝔇_K(T))`
(Appendix E, `app:lambert`, line 1156). -/
noncomputable def cumScreenCost (m ν : ℝ) (T K : ℕ) : ℝ :=
  m * (ν * cumNovelCost (ν * m) T K + (1 - ν) * cumDupCost (ν * m) T K)

/-- Total compaction rewrite count `Ψ_K(T) = q ∑_{j ≥ 1} T ^ j ⌊(K - 1) / T ^ j⌋`
(Appendix E, `app:lambert`, line 1170). -/
noncomputable def rewriteCount (q : ℝ) (T K : ℕ) : ℝ :=
  q * ∑ j ∈ Finset.Icc 1 (Nat.log T (K - 1)), ((T ^ j * ((K - 1) / T ^ j) : ℕ) : ℝ)

/-- Exact total screening-plus-compaction optimization objective `𝒞_K(T) = c_r Φ_K(T) + c_w Ψ_K(T)`
(Appendix E, `app:lambert`, Eq. `eq:exact-objective`, line 1178). -/
noncomputable def exactObjective (m ν c_r c_w : ℝ) (T K : ℕ) : ℝ :=
  c_r * cumScreenCost m ν T K + c_w * rewriteCount (ν * m) T K

end CounterModel

section ExactDigitIdentities

/-- **Counter representation of novel screening cost**:
`F_T(k) = S_T(k) log₂ q + w_T(k - 2) log₂ T` (Appendix E, `app:lambert`, line 1194). -/
theorem novelScreenCost_eq_counter {q : ℝ} (hq : 0 < q) {T : ℕ} (hT : 2 ≤ T) (k : ℕ) :
    novelScreenCost q T k =
      (counterSegCount T k : ℝ) * Real.logb 2 q +
        (weightedDigitSum T (k - 2) : ℝ) * Real.logb 2 (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  unfold novelScreenCost liveSegmentSizes counterSegCount weightedDigitSum
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    List.map_flatMap, list_sum_flatMap, List.map_reverse, List.sum_reverse]
  have hmap : ((List.range (Nat.log T (k - 2) + 1)).map
      (fun ℓ => ((List.replicate (baseTDigit T ℓ (k - 2)) (q * (T : ℝ) ^ ℓ)).map
        (Real.logb 2)).sum)).sum =
      ∑ ℓ ∈ Finset.range (Nat.log T (k - 2) + 1),
        (baseTDigit T ℓ (k - 2) : ℝ) * (Real.logb 2 q + (ℓ : ℝ) * Real.logb 2 (T : ℝ)) := by
    rw [list_sum_map_range]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul,
      Real.logb_mul hq.ne' (pow_ne_zero ℓ hTpos.ne'), Real.logb_pow]
  rw [hmap]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  push_cast
  rw [← Finset.sum_mul]
  have h2 : ∑ ℓ ∈ Finset.range (Nat.log T (k - 2) + 1),
        (baseTDigit T ℓ (k - 2) : ℝ) * ((ℓ : ℝ) * Real.logb 2 (T : ℝ)) =
      (∑ ℓ ∈ Finset.range (Nat.log T (k - 2) + 1), (ℓ : ℝ) * (baseTDigit T ℓ (k - 2) : ℝ)) *
        Real.logb 2 (T : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ => by ring
  rw [h2]
  ring

/-- Per-level digit total `G_ℓ(M, T) = ∑_{n=0}^{M-1} d_ℓ(n)`
(Appendix E, `app:lambert`, line 1198). -/
def perLevelDigitTotal (M T ℓ : ℕ) : ℕ :=
  ∑ n ∈ Finset.range M, baseTDigit T ℓ n

/-- Sum of one complete block of `T ^ ℓ` identical digits `d`. -/
private theorem sum_digit_block {T ℓ : ℕ} (hT : 1 ≤ T) (q d : ℕ) (hd : d < T) :
    ∑ u ∈ Finset.range (T ^ ℓ), baseTDigit T ℓ (q * T ^ (ℓ + 1) + d * T ^ ℓ + u) = d * T ^ ℓ := by
  have hconst : ∀ u ∈ Finset.range (T ^ ℓ),
      baseTDigit T ℓ (q * T ^ (ℓ + 1) + d * T ^ ℓ + u) = d := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hpow : 0 < T ^ ℓ := Nat.pow_pos (by omega)
    have hrewrite : q * T ^ (ℓ + 1) + d * T ^ ℓ + u = u + (q * T + d) * T ^ ℓ := by
      rw [pow_succ]; ring
    rw [baseTDigit, hrewrite, Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt hu, zero_add,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- Sum of `b` consecutive complete blocks `d = 0, …, b - 1` (each of length `T ^ ℓ`), doubled. -/
private theorem two_mul_sum_digit_blocks {T ℓ : ℕ} (hT : 1 ≤ T) (q b : ℕ) (hb : b ≤ T) :
    2 * ∑ u ∈ Finset.range (b * T ^ ℓ), baseTDigit T ℓ (q * T ^ (ℓ + 1) + u) =
      T ^ ℓ * (b * (b - 1)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hb' : b ≤ T := Nat.le_of_succ_le hb
    have hlt : b < T := hb
    rw [Nat.succ_mul b, Finset.sum_range_add, mul_add, ih hb']
    have hblk : ∑ x ∈ Finset.range (T ^ ℓ), baseTDigit T ℓ (q * T ^ (ℓ + 1) + (b * T ^ ℓ + x)) =
        b * T ^ ℓ := by
      have h := sum_digit_block (ℓ := ℓ) hT q b hlt
      simpa only [add_assoc] using h
    rw [hblk, Nat.succ_sub_one]
    cases b with
    | zero => simp
    | succ b' =>
      rw [Nat.succ_sub_one]
      ring

/-- Sum of `a` complete cycles of period `T ^ (ℓ + 1)`, doubled. -/
private theorem two_mul_sum_digit_cycles {T ℓ : ℕ} (hT : 1 ≤ T) (a : ℕ) :
    2 * ∑ n ∈ Finset.range (a * T ^ (ℓ + 1)), baseTDigit T ℓ n = a * T ^ (ℓ + 1) * (T - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul a, Finset.sum_range_add, mul_add, ih]
    have hcyc := two_mul_sum_digit_blocks (ℓ := ℓ) hT a T le_rfl
    have hpow : T * T ^ ℓ = T ^ (ℓ + 1) := by rw [pow_succ']
    rw [hpow] at hcyc
    rw [hcyc]
    have h1 : T ^ ℓ * (T * (T - 1)) = T ^ (ℓ + 1) * (T - 1) := by rw [pow_succ']; ring
    rw [h1]
    ring

/-- **Exact closed form for per-level digit totals in `ℕ`** (doubled to avoid integer division):
with `a = M / T^(ℓ+1)`, `r = M - a * T^(ℓ+1)`, `b = r / T^ℓ`, `c = r - b * T^ℓ`,
`2 G_ℓ = a T^{ℓ+1} (T - 1) + T^ℓ b (b - 1) + 2 b c`
(Appendix E, `app:lambert`, Eq. `eq:digit-sum-exact`, line 1213). -/
theorem two_mul_perLevelDigitTotal {M T ℓ : ℕ} (hT : 2 ≤ T) :
    let a := M / T ^ (ℓ + 1)
    let r := M - a * T ^ (ℓ + 1)
    let b := r / T ^ ℓ
    let c := r - b * T ^ ℓ
    2 * perLevelDigitTotal M T ℓ =
      a * T ^ (ℓ + 1) * (T - 1) + T ^ ℓ * (b * (b - 1)) + 2 * (b * c) := by
  intro a r b c
  have hT1 : 1 ≤ T := by omega
  have hM : M = a * T ^ (ℓ + 1) + r := by
    have hle : a * T ^ (ℓ + 1) ≤ M := by
      simpa [mul_comm] using Nat.mul_div_le M (T ^ (ℓ + 1))
    omega
  have hr : r = b * T ^ ℓ + c := by
    have hle : b * T ^ ℓ ≤ r := by
      simpa [mul_comm] using Nat.mul_div_le r (T ^ ℓ)
    omega
  have hr_lt : r < T ^ (ℓ + 1) := by
    have hmod : r = M % T ^ (ℓ + 1) := by
      have hdm := Nat.div_add_mod M (T ^ (ℓ + 1))
      have : a * T ^ (ℓ + 1) + M % T ^ (ℓ + 1) = M := by simpa [a, mul_comm] using hdm
      omega
    rw [hmod]
    exact Nat.mod_lt M (Nat.pow_pos (by omega))
  have hb_lt : b < T := by
    rw [show b = r / T ^ ℓ from rfl, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
    simpa [pow_succ'] using hr_lt
  have hc_lt : c < T ^ ℓ := by
    have hmod : c = r % T ^ ℓ := by
      have hdm := Nat.div_add_mod r (T ^ ℓ)
      have : b * T ^ ℓ + r % T ^ ℓ = r := by simpa [b, mul_comm] using hdm
      omega
    rw [hmod]
    exact Nat.mod_lt r (Nat.pow_pos (by omega))
  unfold perLevelDigitTotal
  rw [hM, Finset.sum_range_add, hr, Finset.sum_range_add]
  have h1 := two_mul_sum_digit_cycles (ℓ := ℓ) hT1 a
  have h2 := two_mul_sum_digit_blocks (ℓ := ℓ) hT1 a b hb_lt.le
  have h3 : ∑ u ∈ Finset.range c, baseTDigit T ℓ (a * T ^ (ℓ + 1) + (b * T ^ ℓ + u)) = b * c := by
    have hconst : ∀ u ∈ Finset.range c,
        baseTDigit T ℓ (a * T ^ (ℓ + 1) + (b * T ^ ℓ + u)) = b := by
      intro u hu
      have hu_lt : u < T ^ ℓ := lt_trans (Finset.mem_range.mp hu) hc_lt
      have hpow : 0 < T ^ ℓ := Nat.pow_pos (by omega)
      have hrew : a * T ^ (ℓ + 1) + (b * T ^ ℓ + u) = u + (a * T + b) * T ^ ℓ := by
        rw [pow_succ]; ring
      rw [baseTDigit, hrew, Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt hu_lt, zero_add,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb_lt]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  rw [mul_add, mul_add, h1, h2, h3]
  ring

/-- **Exact closed form for per-level digit totals in `ℝ`** (`eq:digit-sum-exact`):
`G_ℓ = a_ℓ T^{ℓ+1} (T - 1) / 2 + T^ℓ b_ℓ (b_ℓ - 1) / 2 + b_ℓ c_ℓ`
(Appendix E, `app:lambert`, line 1213). -/
theorem perLevelDigitTotal_eq {M T ℓ : ℕ} (hT : 2 ≤ T) :
    let a := M / T ^ (ℓ + 1)
    let r := M - a * T ^ (ℓ + 1)
    let b := r / T ^ ℓ
    let c := r - b * T ^ ℓ
    (perLevelDigitTotal M T ℓ : ℝ) =
      (a : ℝ) * (T : ℝ) ^ (ℓ + 1) * (((T : ℝ) - 1) / 2) +
        (T : ℝ) ^ ℓ * ((b : ℝ) * ((b : ℝ) - 1) / 2) + (b : ℝ) * (c : ℝ) := by
  intro a r b c
  have h2 : (2 : ℝ) * (perLevelDigitTotal M T ℓ : ℝ) =
      ((a * T ^ (ℓ + 1) * (T - 1) + T ^ ℓ * (b * (b - 1)) + 2 * (b * c) : ℕ) : ℝ) := by
    exact_mod_cast two_mul_perLevelDigitTotal (M := M) (ℓ := ℓ) hT
  have hT1 : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
  have hb : ((b * (b - 1) : ℕ) : ℝ) = (b : ℝ) * ((b : ℝ) - 1) := by
    cases b with
    | zero => simp
    | succ b' =>
      rw [Nat.succ_sub_one]
      push_cast
      ring
  push_cast at h2
  rw [hT1] at h2
  have hb' : (b : ℝ) * ((b - 1 : ℕ) : ℝ) = (b : ℝ) * ((b : ℝ) - 1) := by
    simpa [Nat.cast_mul] using hb
  rw [hb'] at h2
  linarith

/-- Total live-segment count across all `M` screened releases: `Σ_0 = M + ∑_ℓ G_ℓ`
(Appendix E, `app:lambert`, line 1219). -/
def sigma0 (M T : ℕ) : ℕ :=
  M + ∑ ℓ ∈ Finset.range (Nat.log T M + 1), perLevelDigitTotal M T ℓ

/-- Total level-weighted digit sum across all `M` screened releases: `Σ_1 = ∑_ℓ ℓ G_ℓ`
(Appendix E, `app:lambert`, line 1220). -/
def sigma1 (M T : ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.range (Nat.log T M + 1), ℓ * perLevelDigitTotal M T ℓ

/-- Truncating `∑_{ℓ < L} f ℓ * d_ℓ(n)` at `Nat.log T n + 1` equals any larger cutoff `L' ≥ L`. -/
private theorem sum_baseTDigit_eq_of_ge {T n L₁ L₂ : ℕ} (hT : 2 ≤ T) (h1 : Nat.log T n + 1 ≤ L₁)
    (h2 : L₁ ≤ L₂) (f : ℕ → ℕ) :
    ∑ ℓ ∈ Finset.range L₁, f ℓ * baseTDigit T ℓ n =
      ∑ ℓ ∈ Finset.range L₂, f ℓ * baseTDigit T ℓ n := by
  refine Finset.sum_subset (Finset.range_mono h2) fun ℓ _ hnot => ?_
  rw [Finset.mem_range, not_lt] at hnot
  have hlt : n < T ^ ℓ :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega : 1 < T) n)
      (Nat.pow_le_pow_right (by omega) (le_trans h1 hnot))
  simp [baseTDigit_eq_zero_of_lt hlt]

/-- **Exact cumulative novel screening sum** (`eq:novel-finite-exact`):
`∑_{k=2}^K F_T(k) = Σ_0 log₂ q + Σ_1 log₂ T` where `M = K - 1`
(Appendix E, `app:lambert`, line 1223). -/
theorem cumNovelCost_eq_sigma {q : ℝ} (hq : 0 < q) {T K : ℕ} (hT : 2 ≤ T) (hK : 1 ≤ K) :
    cumNovelCost q T K =
      (sigma0 (K - 1) T : ℝ) * Real.logb 2 q + (sigma1 (K - 1) T : ℝ) * Real.logb 2 (T : ℝ) := by
  let M := K - 1
  unfold cumNovelCost
  have hsum : ∑ k ∈ Finset.Icc 2 K, novelScreenCost q T k =
      ∑ n ∈ Finset.range M, novelScreenCost q T (n + 2) := by
    refine Finset.sum_nbij (fun k => k - 2) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro a ha b hb h
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at h
      omega
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_range] at hn
      exact ⟨n + 2, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        by dsimp only; omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; omega
  rw [hsum]
  have hterm : ∀ n ∈ Finset.range M,
      novelScreenCost q T (n + 2) =
        (counterSegCount T (n + 2) : ℝ) * Real.logb 2 q +
          (weightedDigitSum T n : ℝ) * Real.logb 2 (T : ℝ) := by
    intro n _
    simpa [Nat.add_sub_cancel] using novelScreenCost_eq_counter hq hT (n + 2)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hS0 : (∑ n ∈ Finset.range M, (counterSegCount T (n + 2) : ℝ)) = (sigma0 M T : ℝ) := by
    have hnat : ∑ n ∈ Finset.range M, counterSegCount T (n + 2) = sigma0 M T := by
      unfold counterSegCount sigma0 perLevelDigitTotal
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      congr 1
      have hpad : ∀ n ∈ Finset.range M,
          ∑ ℓ ∈ Finset.range (Nat.log T n + 1), baseTDigit T ℓ n =
            ∑ ℓ ∈ Finset.range (Nat.log T M + 1), baseTDigit T ℓ n := by
        intro n hn
        have hle : Nat.log T n + 1 ≤ Nat.log T M + 1 :=
          Nat.add_le_add_right (Nat.log_mono_right (Finset.mem_range.mp hn).le) 1
        simpa using sum_baseTDigit_eq_of_ge hT le_rfl hle (fun _ => 1)
      rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    exact_mod_cast hnat
  have hS1 : (∑ n ∈ Finset.range M, (weightedDigitSum T n : ℝ)) = (sigma1 M T : ℝ) := by
    have hnat : ∑ n ∈ Finset.range M, weightedDigitSum T n = sigma1 M T := by
      unfold weightedDigitSum sigma1 perLevelDigitTotal
      have hpad : ∀ n ∈ Finset.range M,
          ∑ ℓ ∈ Finset.range (Nat.log T n + 1), ℓ * baseTDigit T ℓ n =
            ∑ ℓ ∈ Finset.range (Nat.log T M + 1), ℓ * baseTDigit T ℓ n := by
        intro n hn
        have hle : Nat.log T n + 1 ≤ Nat.log T M + 1 :=
          Nat.add_le_add_right (Nat.log_mono_right (Finset.mem_range.mp hn).le) 1
        exact sum_baseTDigit_eq_of_ge hT le_rfl hle (fun ℓ => ℓ)
      rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ => (Finset.mul_sum _ _ _).symm
    exact_mod_cast hnat
  rw [hS0, hS1]

/-- **Exact rewrite digit identity** (`eq:rewrite-digit-exact`):
`Ψ_K(T) = q ∑_{ℓ ≥ 1} ℓ d_ℓ(M) T^ℓ` where `M = K - 1`
(Appendix E, `app:lambert`, line 1232). -/
theorem rewriteCount_eq_digitSum (q : ℝ) {T K : ℕ} (hT : 2 ≤ T) :
    let M := K - 1
    rewriteCount q T K =
      q * ∑ ℓ ∈ Finset.Icc 1 (Nat.log T M), ((ℓ * baseTDigit T ℓ M * T ^ ℓ : ℕ) : ℝ) := by
  intro M
  unfold rewriteCount
  congr 1
  have hnat : ∑ j ∈ Finset.Icc 1 (Nat.log T M), T ^ j * (M / T ^ j) =
      ∑ ℓ ∈ Finset.Icc 1 (Nat.log T M), ℓ * baseTDigit T ℓ M * T ^ ℓ := by
    let L := Nat.log T M + 1
    have hMlt : M < T ^ L := Nat.lt_pow_succ_log_self (by omega : 1 < T) M
    have hstep1 : ∀ j ∈ Finset.Icc 1 (Nat.log T M),
        T ^ j * (M / T ^ j) = ∑ ℓ ∈ Finset.Ico j L, baseTDigit T ℓ M * T ^ ℓ := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [div_pow_eq_sum_baseTDigit hT hMlt (by omega : j ≤ L), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [Finset.mem_Ico] at hℓ
      have hpow : T ^ j * T ^ (ℓ - j) = T ^ ℓ := by rw [← pow_add, Nat.add_sub_of_le hℓ.1]
      calc
        T ^ j * (baseTDigit T ℓ M * T ^ (ℓ - j))
          = baseTDigit T ℓ M * (T ^ j * T ^ (ℓ - j)) := by ring
        _ = baseTDigit T ℓ M * T ^ ℓ := by rw [hpow]
    rw [Finset.sum_congr rfl hstep1]
    have hswap : ∑ j ∈ Finset.Icc 1 (Nat.log T M), ∑ ℓ ∈ Finset.Ico j L, baseTDigit T ℓ M * T ^ ℓ =
        ∑ ℓ ∈ Finset.Icc 1 (Nat.log T M), ∑ _j ∈ Finset.Icc 1 ℓ, baseTDigit T ℓ M * T ^ ℓ := by
      have h1 : ∀ j ∈ Finset.Icc 1 (Nat.log T M),
          ∑ ℓ ∈ Finset.Ico j L, baseTDigit T ℓ M * T ^ ℓ =
            ∑ ℓ ∈ Finset.Icc 1 (Nat.log T M), if j ≤ ℓ then baseTDigit T ℓ M * T ^ ℓ else 0 := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ℓ
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc, L]
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [Finset.mem_Icc] at hℓ
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hswap]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_assoc]
  exact_mod_cast hnat

end ExactDigitIdentities

section SmoothAsymptotics

/-- Finite error bound on `G_ℓ(M, T)` vs `M * (T - 1) / 2` for every level `ℓ`:
`|G_ℓ(M, T) - M * (T - 1) / 2| ≤ T ^ (ℓ + 1) * (T - 1) / 2`. -/
private theorem abs_perLevelDigitTotal_sub_le {M T ℓ : ℕ} (hT : 2 ≤ T) :
    |(perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2)| ≤
      (T : ℝ) ^ (ℓ + 1) * (((T : ℝ) - 1) / 2) := by
  let a := M / T ^ (ℓ + 1)
  let r := M - a * T ^ (ℓ + 1)
  let b := r / T ^ ℓ
  let c := r - b * T ^ ℓ
  have hM : (M : ℝ) = (a : ℝ) * (T : ℝ) ^ (ℓ + 1) + (r : ℝ) := by
    have hle : a * T ^ (ℓ + 1) ≤ M := by simpa [mul_comm] using Nat.mul_div_le M (T ^ (ℓ + 1))
    have hnat : M = a * T ^ (ℓ + 1) + r := by omega
    exact_mod_cast hnat
  have hr_eq : (r : ℝ) = (b : ℝ) * (T : ℝ) ^ ℓ + (c : ℝ) := by
    have hle : b * T ^ ℓ ≤ r := by simpa [mul_comm] using Nat.mul_div_le r (T ^ ℓ)
    have hnat : r = b * T ^ ℓ + c := by omega
    exact_mod_cast hnat
  have hr_lt : r < T ^ (ℓ + 1) := by
    have hle : a * T ^ (ℓ + 1) ≤ M := by simpa [a, mul_comm] using Nat.mul_div_le M (T ^ (ℓ + 1))
    have hdm := Nat.div_add_mod M (T ^ (ℓ + 1))
    have hmod : r = M % T ^ (ℓ + 1) := by
      have : a * T ^ (ℓ + 1) + M % T ^ (ℓ + 1) = M := by simpa [a, mul_comm] using hdm
      omega
    rw [hmod]
    exact Nat.mod_lt M (Nat.pow_pos (by omega))
  have hb_lt : b < T := by
    rw [show b = r / T ^ ℓ from rfl, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
    simpa [pow_succ'] using hr_lt
  have hG := perLevelDigitTotal_eq (M := M) (ℓ := ℓ) hT
  have hdiff : (perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2) =
      ((T : ℝ) ^ ℓ * ((b : ℝ) * ((b : ℝ) - 1) / 2) + (b : ℝ) * (c : ℝ)) -
        (r : ℝ) * (((T : ℝ) - 1) / 2) := by
    rw [hG, hM]; ring
  have hrem_nonneg : 0 ≤ (T : ℝ) ^ ℓ * ((b : ℝ) * ((b : ℝ) - 1) / 2) + (b : ℝ) * (c : ℝ) := by
    have hb0 : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) := by
      cases b with
      | zero => simp
      | succ b' =>
        have : (1 : ℝ) ≤ ((b' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos b'
        nlinarith
    positivity
  have hrem_le : (T : ℝ) ^ ℓ * ((b : ℝ) * ((b : ℝ) - 1) / 2) + (b : ℝ) * (c : ℝ) ≤
      (r : ℝ) * ((T : ℝ) - 1) := by
    have hb_le : (b : ℝ) ≤ (T : ℝ) - 1 := by
      have : b + 1 ≤ T := hb_lt
      have : (b : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast this
      linarith
    have h1 : (T : ℝ) ^ ℓ * ((b : ℝ) * ((b : ℝ) - 1) / 2) ≤
        (b : ℝ) * (T : ℝ) ^ ℓ * ((T : ℝ) - 1) := by
      have hTpow : (0 : ℝ) ≤ (T : ℝ) ^ ℓ := by positivity
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      have hb_inner : (b : ℝ) * ((b : ℝ) - 1) / 2 ≤ (b : ℝ) * ((T : ℝ) - 1) := by nlinarith
      calc
        (T : ℝ) ^ ℓ * ((b : ℝ) * ((b : ℝ) - 1) / 2)
          ≤ (T : ℝ) ^ ℓ * ((b : ℝ) * ((T : ℝ) - 1)) := mul_le_mul_of_nonneg_left hb_inner hTpow
        _ = (b : ℝ) * (T : ℝ) ^ ℓ * ((T : ℝ) - 1) := by ring
    have h2 : (b : ℝ) * (c : ℝ) ≤ (c : ℝ) * ((T : ℝ) - 1) := by
      exact mul_le_mul_of_nonneg_right hb_le (Nat.cast_nonneg c) |> fun h => by linarith
    rw [hr_eq]
    nlinarith
  have hr_le : (r : ℝ) ≤ (T : ℝ) ^ (ℓ + 1) := by exact_mod_cast hr_lt.le
  have hT1 : (0 : ℝ) ≤ ((T : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  rw [hdiff, abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- Geometric sum helper: for `T ≥ 2` and `k : ℕ`,
`∑_{ℓ < k} (T : ℝ) ^ (ℓ + 1) * ((T - 1) / 2) ≤ (T : ℝ) * (T : ℝ) ^ k / 2`. -/
private theorem sum_pow_mul_half_sub_le {T : ℕ} (hT : 2 ≤ T) (k : ℕ) :
    ∑ ℓ ∈ Finset.range k, (T : ℝ) ^ (ℓ + 1) * (((T : ℝ) - 1) / 2) ≤
      (T : ℝ) * (T : ℝ) ^ k / 2 := by
  have hT1 : (T : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hgeom : ∑ ℓ ∈ Finset.range k, (T : ℝ) ^ ℓ * ((T : ℝ) - 1) = (T : ℝ) ^ k - 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have heq : ∑ ℓ ∈ Finset.range k, (T : ℝ) ^ (ℓ + 1) * (((T : ℝ) - 1) / 2) =
      ((T : ℝ) / 2) * ∑ ℓ ∈ Finset.range k, (T : ℝ) ^ ℓ * ((T : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => by rw [pow_succ']; ring
  rw [heq, hgeom]
  have hTpos : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  nlinarith

/-- **Smooth asymptotic for `Σ_0`** (Appendix E, `app:lambert`, line 1240):
for fixed `T ≥ 2`, `Σ_0(M, T) = M (1 + (T - 1)/2 · log_T M) + O_T(M)`. -/
theorem sigma0_asymptotic {T : ℕ} (hT : 2 ≤ T) :
    (fun M : ℕ => (sigma0 M T : ℝ) -
      (M : ℝ) * (1 + (((T : ℝ) - 1) / 2) * Real.logb (T : ℝ) (M : ℝ)))
      =O[Filter.atTop] (fun M : ℕ => (M : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (T : ℝ), Filter.eventually_atTop.mpr ⟨1, fun M hM => ?_⟩⟩
  let k := Nat.log T M
  have h1T : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hpow_le : (T : ℝ) ^ k ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self T (by omega : M ≠ 0)
  have hM_lt : (M : ℝ) < (T : ℝ) ^ (k + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < T) M
  have hk_le : (k : ℝ) ≤ Real.logb (T : ℝ) (M : ℝ) := by
    calc
      (k : ℝ) = Real.logb (T : ℝ) ((T : ℝ) ^ k) := by
        rw [Real.logb_pow, Real.logb_self_eq_one h1T, mul_one]
      _ ≤ Real.logb (T : ℝ) (M : ℝ) := Real.logb_le_logb_of_le h1T (by positivity) hpow_le
  have hlog_lt : Real.logb (T : ℝ) (M : ℝ) ≤ (k : ℝ) + 1 := by
    calc
      Real.logb (T : ℝ) (M : ℝ) ≤ Real.logb (T : ℝ) ((T : ℝ) ^ (k + 1)) :=
        Real.logb_le_logb_of_le h1T (by exact_mod_cast hM) hM_lt.le
      _ = (k : ℝ) + 1 := by rw [Real.logb_pow, Real.logb_self_eq_one h1T, mul_one]; push_cast; rfl
  have hS0 : (sigma0 M T : ℝ) = (M : ℝ) +
      (∑ ℓ ∈ Finset.range k, (perLevelDigitTotal M T ℓ : ℝ)) +
        (perLevelDigitTotal M T k : ℝ) := by
    unfold sigma0
    push_cast
    rw [Finset.sum_range_succ, add_assoc]
  have htop_le : (perLevelDigitTotal M T k : ℝ) ≤ (M : ℝ) * ((T : ℝ) - 1) := by
    have hnat : perLevelDigitTotal M T k ≤ M * (T - 1) := by
      unfold perLevelDigitTotal
      calc
        ∑ n ∈ Finset.range M, baseTDigit T k n ≤ ∑ _n ∈ Finset.range M, (T - 1) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have := baseTDigit_lt (by omega : 0 < T) k n
          omega
        _ = M * (T - 1) := by simp
    have hTsub : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
    simpa [hTsub] using (Nat.cast_le (α := ℝ)).mpr hnat
  have htop_nonneg : (0 : ℝ) ≤ (perLevelDigitTotal M T k : ℝ) := Nat.cast_nonneg _
  have herr_sum : |∑ ℓ ∈ Finset.range k,
      ((perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2))| ≤
      (T : ℝ) * (M : ℝ) / 2 := by
    calc
      |∑ ℓ ∈ Finset.range k, ((perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2))|
        ≤ ∑ ℓ ∈ Finset.range k, |(perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ℓ ∈ Finset.range k, (T : ℝ) ^ (ℓ + 1) * (((T : ℝ) - 1) / 2) :=
          Finset.sum_le_sum fun ℓ _ => abs_perLevelDigitTotal_sub_le hT
      _ ≤ (T : ℝ) * (T : ℝ) ^ k / 2 := sum_pow_mul_half_sub_le hT k
      _ ≤ (T : ℝ) * (M : ℝ) / 2 := by
          have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
          nlinarith
  have hdecomp : (sigma0 M T : ℝ) -
      (M : ℝ) * (1 + (((T : ℝ) - 1) / 2) * Real.logb (T : ℝ) (M : ℝ)) =
      (∑ ℓ ∈ Finset.range k, ((perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2))) +
        ((perLevelDigitTotal M T k : ℝ) -
          (M : ℝ) * (((T : ℝ) - 1) / 2) * (Real.logb (T : ℝ) (M : ℝ) - (k : ℝ))) := by
    rw [hS0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg M), hdecomp]
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hfrac_bound : |(perLevelDigitTotal M T k : ℝ) -
      (M : ℝ) * (((T : ℝ) - 1) / 2) * (Real.logb (T : ℝ) (M : ℝ) - (k : ℝ))| ≤
      (M : ℝ) * ((T : ℝ) - 1) := by
    rw [abs_le]
    constructor <;> nlinarith
  calc
    |(∑ ℓ ∈ Finset.range k, ((perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2))) +
        ((perLevelDigitTotal M T k : ℝ) -
          (M : ℝ) * (((T : ℝ) - 1) / 2) * (Real.logb (T : ℝ) (M : ℝ) - (k : ℝ)))|
      ≤ |∑ ℓ ∈ Finset.range k, ((perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2))| +
        |(perLevelDigitTotal M T k : ℝ) -
          (M : ℝ) * (((T : ℝ) - 1) / 2) * (Real.logb (T : ℝ) (M : ℝ) - (k : ℝ))| :=
        abs_add_le _ _
    _ ≤ (T : ℝ) * (M : ℝ) / 2 + (M : ℝ) * ((T : ℝ) - 1) := add_le_add herr_sum hfrac_bound
    _ ≤ 2 * (T : ℝ) * (M : ℝ) := by nlinarith

/-- **Smooth asymptotic for `Σ_1`** (Appendix E, `app:lambert`, line 1241):
for fixed `T ≥ 2`, `Σ_1(M, T) = M ((T - 1)/4) L (L - 1) + O_T(M L)` where `L = log_T M`. -/
theorem sigma1_asymptotic {T : ℕ} (hT : 2 ≤ T) :
    (fun M : ℕ => (sigma1 M T : ℝ) -
      (M : ℝ) * (((T : ℝ) - 1) / 4) * Real.logb (T : ℝ) (M : ℝ) *
        (Real.logb (T : ℝ) (M : ℝ) - 1))
      =O[Filter.atTop] (fun M : ℕ => (M : ℝ) * Real.logb (T : ℝ) (M : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 * (T : ℝ), Filter.eventually_atTop.mpr ⟨T, fun M hM => ?_⟩⟩
  let k := Nat.log T M
  let L := Real.logb (T : ℝ) (M : ℝ)
  have h1T : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hMpos : 1 ≤ M := le_trans (by omega : 1 ≤ T) hM
  have hpow_le : (T : ℝ) ^ k ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self T (by omega : M ≠ 0)
  have hM_lt : (M : ℝ) < (T : ℝ) ^ (k + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < T) M
  have hL_ge1 : (1 : ℝ) ≤ L := by
    rw [show L = Real.logb (T : ℝ) (M : ℝ) from rfl, ← Real.logb_self_eq_one h1T]
    exact Real.logb_le_logb_of_le h1T (by positivity) (by exact_mod_cast hM)
  have hk_le : (k : ℝ) ≤ L := by
    calc
      (k : ℝ) = Real.logb (T : ℝ) ((T : ℝ) ^ k) := by
        rw [Real.logb_pow, Real.logb_self_eq_one h1T, mul_one]
      _ ≤ L := Real.logb_le_logb_of_le h1T (by positivity) hpow_le
  have hL_le : L ≤ (k : ℝ) + 1 := by
    calc
      L ≤ Real.logb (T : ℝ) ((T : ℝ) ^ (k + 1)) :=
        Real.logb_le_logb_of_le h1T (by exact_mod_cast hMpos) hM_lt.le
      _ = (k : ℝ) + 1 := by rw [Real.logb_pow, Real.logb_self_eq_one h1T, mul_one]; push_cast; rfl
  have hS1 : (sigma1 M T : ℝ) =
      (∑ ℓ ∈ Finset.range k, (ℓ : ℝ) * (perLevelDigitTotal M T ℓ : ℝ)) +
        (k : ℝ) * (perLevelDigitTotal M T k : ℝ) := by
    unfold sigma1
    push_cast
    rw [Finset.sum_range_succ]
  have hsum_id : ∑ ℓ ∈ Finset.range k, (ℓ : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    induction k with
    | zero => simp
    | succ k' ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hmain_sum : ∑ ℓ ∈ Finset.range k, (ℓ : ℝ) * ((M : ℝ) * (((T : ℝ) - 1) / 2)) =
      (M : ℝ) * (((T : ℝ) - 1) / 4) * (k : ℝ) * ((k : ℝ) - 1) := by
    rw [← Finset.sum_mul, hsum_id]
    ring
  have herr_sum : |∑ ℓ ∈ Finset.range k,
      (ℓ : ℝ) * ((perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2))| ≤
      (k : ℝ) * ((T : ℝ) * (M : ℝ) / 2) := by
    calc
      |∑ ℓ ∈ Finset.range k,
          (ℓ : ℝ) * ((perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2))|
        ≤ ∑ ℓ ∈ Finset.range k,
            |(ℓ : ℝ) * ((perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ℓ ∈ Finset.range k,
            (ℓ : ℝ) * |(perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2)| := by
          refine Finset.sum_congr rfl fun ℓ _ => by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg ℓ)]
      _ ≤ ∑ ℓ ∈ Finset.range k,
            (k : ℝ) * ((T : ℝ) ^ (ℓ + 1) * (((T : ℝ) - 1) / 2)) := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          have hℓk : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hℓ).le
          exact mul_le_mul hℓk (abs_perLevelDigitTotal_sub_le hT) (abs_nonneg _) (Nat.cast_nonneg k)
      _ = (k : ℝ) * ∑ ℓ ∈ Finset.range k, (T : ℝ) ^ (ℓ + 1) * (((T : ℝ) - 1) / 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (k : ℝ) * ((T : ℝ) * (T : ℝ) ^ k / 2) :=
          mul_le_mul_of_nonneg_left (sum_pow_mul_half_sub_le hT k) (Nat.cast_nonneg k)
      _ ≤ (k : ℝ) * ((T : ℝ) * (M : ℝ) / 2) := by
          have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
          exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg k)
  have htop_le : (perLevelDigitTotal M T k : ℝ) ≤ (M : ℝ) * ((T : ℝ) - 1) := by
    have hnat : perLevelDigitTotal M T k ≤ M * (T - 1) := by
      unfold perLevelDigitTotal
      calc
        ∑ n ∈ Finset.range M, baseTDigit T k n ≤ ∑ _n ∈ Finset.range M, (T - 1) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have := baseTDigit_lt (by omega : 0 < T) k n
          omega
        _ = M * (T - 1) := by simp
    have hTsub : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
    simpa [hTsub] using (Nat.cast_le (α := ℝ)).mpr hnat
  have htop_nonneg : (0 : ℝ) ≤ (perLevelDigitTotal M T k : ℝ) := Nat.cast_nonneg _
  have hdecomp : (sigma1 M T : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 4) * L * (L - 1) =
      (∑ ℓ ∈ Finset.range k,
        (ℓ : ℝ) * ((perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2))) +
      (k : ℝ) * (perLevelDigitTotal M T k : ℝ) -
      (M : ℝ) * (((T : ℝ) - 1) / 4) * (L * (L - 1) - (k : ℝ) * ((k : ℝ) - 1)) := by
    have hsub : ∑ ℓ ∈ Finset.range k,
        (ℓ : ℝ) * ((perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2)) =
        (∑ ℓ ∈ Finset.range k, (ℓ : ℝ) * (perLevelDigitTotal M T ℓ : ℝ)) -
        (M : ℝ) * (((T : ℝ) - 1) / 4) * (k : ℝ) * ((k : ℝ) - 1) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, hmain_sum]
      ring
    rw [hS1, hsub]
    ring
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hquad_nonneg : 0 ≤ L * (L - 1) - (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
  have hquad_le : L * (L - 1) - (k : ℝ) * ((k : ℝ) - 1) ≤ 2 * L := by nlinarith
  have htail_bound : |(k : ℝ) * (perLevelDigitTotal M T k : ℝ) -
      (M : ℝ) * (((T : ℝ) - 1) / 4) * (L * (L - 1) - (k : ℝ) * ((k : ℝ) - 1))| ≤
      (T : ℝ) * (M : ℝ) * L := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hM0 (by linarith)), hdecomp, add_sub_assoc]
  calc
    |(∑ ℓ ∈ Finset.range k,
          (ℓ : ℝ) * ((perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2))) +
        ((k : ℝ) * (perLevelDigitTotal M T k : ℝ) -
          (M : ℝ) * (((T : ℝ) - 1) / 4) * (L * (L - 1) - (k : ℝ) * ((k : ℝ) - 1)))|
      ≤ |∑ ℓ ∈ Finset.range k,
          (ℓ : ℝ) * ((perLevelDigitTotal M T ℓ : ℝ) - (M : ℝ) * (((T : ℝ) - 1) / 2))| +
        |(k : ℝ) * (perLevelDigitTotal M T k : ℝ) -
          (M : ℝ) * (((T : ℝ) - 1) / 4) * (L * (L - 1) - (k : ℝ) * ((k : ℝ) - 1))| :=
        abs_add_le _ _
    _ ≤ (k : ℝ) * ((T : ℝ) * (M : ℝ) / 2) + (T : ℝ) * (M : ℝ) * L :=
        add_le_add herr_sum htail_bound
    _ ≤ 3 * (T : ℝ) * ((M : ℝ) * L) := by nlinarith

/-- **Smooth asymptotic for compaction rewrites `Ψ_K(T)`** (Appendix E, `app:lambert`, line 1244):
for fixed `T ≥ 2` and `q > 0`, `Ψ_{M+1}(T) = q M log_T M + O_T(q M)`. -/
theorem rewriteCount_asymptotic {T : ℕ} (hT : 2 ≤ T) {q : ℝ} (hq : 0 < q) :
    (fun M : ℕ => rewriteCount q T (M + 1) - q * (M : ℝ) * Real.logb (T : ℝ) (M : ℝ))
      =O[Filter.atTop] (fun M : ℕ => q * (M : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(T : ℝ) + 1, Filter.eventually_atTop.mpr ⟨1, fun M hM => ?_⟩⟩
  let k := Nat.log T M
  let L := Real.logb (T : ℝ) (M : ℝ)
  have h1T : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hpow_le : (T : ℝ) ^ k ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self T (by omega : M ≠ 0)
  have hM_lt : (M : ℝ) < (T : ℝ) ^ (k + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < T) M
  have hk_le : (k : ℝ) ≤ L := by
    calc
      (k : ℝ) = Real.logb (T : ℝ) ((T : ℝ) ^ k) := by
        rw [Real.logb_pow, Real.logb_self_eq_one h1T, mul_one]
      _ ≤ L := Real.logb_le_logb_of_le h1T (by positivity) hpow_le
  have hL_le : L ≤ (k : ℝ) + 1 := by
    calc
      L ≤ Real.logb (T : ℝ) ((T : ℝ) ^ (k + 1)) :=
        Real.logb_le_logb_of_le h1T (by exact_mod_cast hM) hM_lt.le
      _ = (k : ℝ) + 1 := by rw [Real.logb_pow, Real.logb_self_eq_one h1T, mul_one]; push_cast; rfl
  have hsum_le : ∑ j ∈ Finset.Icc 1 k, ((T ^ j * (M / T ^ j) : ℕ) : ℝ) ≤ (k : ℝ) * (M : ℝ) := by
    calc
      ∑ j ∈ Finset.Icc 1 k, ((T ^ j * (M / T ^ j) : ℕ) : ℝ)
        ≤ ∑ _j ∈ Finset.Icc 1 k, (M : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact_mod_cast Nat.mul_div_le M (T ^ j)
      _ = (k : ℝ) * (M : ℝ) := by simp [Nat.card_Icc]
  have hsum_ge : (k : ℝ) * (M : ℝ) - (T : ℝ) * (M : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 k, ((T ^ j * (M / T ^ j) : ℕ) : ℝ) := by
    have hterm : ∀ j ∈ Finset.Icc 1 k, (M : ℝ) - (T : ℝ) ^ j ≤ ((T ^ j * (M / T ^ j) : ℕ) : ℝ) := by
      intro j _
      have hdm : T ^ j * (M / T ^ j) + M % T ^ j = M := Nat.div_add_mod M (T ^ j)
      have hmod : M % T ^ j < T ^ j := Nat.mod_lt M (Nat.pow_pos (by omega))
      have hdmR : ((T ^ j * (M / T ^ j) : ℕ) : ℝ) + ((M % T ^ j : ℕ) : ℝ) = (M : ℝ) := by
        exact_mod_cast hdm
      have hmodR : ((M % T ^ j : ℕ) : ℝ) ≤ (T : ℝ) ^ j := by exact_mod_cast hmod.le
      linarith
    have hgeom : ∑ j ∈ Finset.Icc 1 k, (T : ℝ) ^ j ≤ (T : ℝ) * (T : ℝ) ^ k := by
      have h1 : ∑ j ∈ Finset.Icc 1 k, (T : ℝ) ^ j = ∑ ℓ ∈ Finset.range k, (T : ℝ) ^ (ℓ + 1) := by
        refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro a ha b hb h
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
          dsimp only at h
          omega
        · intro ℓ hℓ
          simp only [Finset.mem_coe, Finset.mem_range] at hℓ
          exact ⟨ℓ + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            by dsimp only; omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; omega
      rw [h1]
      have hsub : (1 : ℝ) ≤ (T : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
        linarith
      have hle := sum_pow_mul_half_sub_le hT k
      have h2 : ∑ ℓ ∈ Finset.range k, (T : ℝ) ^ (ℓ + 1) ≤
          2 * ∑ ℓ ∈ Finset.range k, (T : ℝ) ^ (ℓ + 1) * (((T : ℝ) - 1) / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ℓ _ => by
          have hp : (0 : ℝ) ≤ (T : ℝ) ^ (ℓ + 1) := by positivity
          nlinarith
      linarith
    calc
      (k : ℝ) * (M : ℝ) - (T : ℝ) * (M : ℝ)
        ≤ (k : ℝ) * (M : ℝ) - (T : ℝ) * (T : ℝ) ^ k := by
          have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
          nlinarith
      _ ≤ (k : ℝ) * (M : ℝ) - ∑ j ∈ Finset.Icc 1 k, (T : ℝ) ^ j := by linarith
      _ = ∑ j ∈ Finset.Icc 1 k, ((M : ℝ) - (T : ℝ) ^ j) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Icc 1 k, ((T ^ j * (M / T ^ j) : ℕ) : ℝ) := Finset.sum_le_sum hterm
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hq.le hM0)]
  unfold rewriteCount
  simp only [Nat.add_sub_cancel]
  change |q * (∑ j ∈ Finset.Icc 1 k, ((T ^ j * (M / T ^ j) : ℕ) : ℝ)) - q * (M : ℝ) * L| ≤
    ((T : ℝ) + 1) * (q * (M : ℝ))
  have hlo : -(((T : ℝ) + 1) * (M : ℝ)) ≤
      (∑ j ∈ Finset.Icc 1 k, ((T ^ j * (M / T ^ j) : ℕ) : ℝ)) - (M : ℝ) * L := by
    nlinarith
  have hhi : (∑ j ∈ Finset.Icc 1 k, ((T ^ j * (M / T ^ j) : ℕ) : ℝ)) - (M : ℝ) * L ≤
      ((T : ℝ) + 1) * (M : ℝ) := by
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    nlinarith
  rw [abs_le]
  constructor
  · have := mul_le_mul_of_nonneg_left hlo hq.le
    linarith
  · have := mul_le_mul_of_nonneg_left hhi hq.le
    linarith

/-- **Duplicate early-stopping fixed point**: under uniform match location across a geometric
self-similar counter with occupancy `d̄`, the expected probe count `E` satisfies
`E = ((T - 1)/T)((d̄ + 1)/2) + (1/T)(d̄ + E)` iff `E = (d̄ + 1)/2 + d̄/(T - 1)`
(Appendix E, `app:lambert`, lines 1270–1273). -/
theorem dupProbe_fixedPoint {T dBar E : ℝ} (hT0 : T ≠ 0) (hT1 : T ≠ 1) :
    E = ((T - 1) / T) * ((dBar + 1) / 2) + (1 / T) * (dBar + E) ↔
      E = (dBar + 1) / 2 + dBar / (T - 1) := by
  have hsub : T - 1 ≠ 0 := sub_ne_zero.mpr hT1
  constructor <;> intro h
  · field_simp [hT0, hsub] at h ⊢
    linarith
  · field_simp [hT0, hsub] at h ⊢
    linarith

/-- Substituting the trajectory-average occupancy `d̄ = (T - 1)/2` yields `Ē = (T + 3)/4`
(Appendix E, `app:lambert`, lines 1274–1275). -/
theorem dupProbe_avg_occupancy {T : ℝ} (hT1 : T ≠ 1) :
    let dBar := (T - 1) / 2
    (dBar + 1) / 2 + dBar / (T - 1) = (T + 3) / 4 := by
  have hsub : T - 1 ≠ 0 := sub_ne_zero.mpr hT1
  intro dBar
  dsimp only [dBar]
  field_simp [hsub]
  ring

/-- Average base-2 log corpus size across `M` screened releases:
`B_M̄ = (1 / M) ∑_{j=1}^M log₂(q j)` (Appendix E, `app:lambert`, lines 1278–1281). -/
noncomputable def avgLogSize (q : ℝ) (M : ℕ) : ℝ :=
  (1 / (M : ℝ)) * ∑ j ∈ Finset.Icc 1 M, Real.logb 2 (q * (j : ℝ))

/-- Exact Gamma representation `B_M̄ = log₂ q + ln Γ(M + 1) / (M ln 2)`
(Appendix E, `app:lambert`, line 1281). -/
theorem avgLogSize_eq_gamma {q : ℝ} (hq : 0 < q) {M : ℕ} (hM : 1 ≤ M) :
    avgLogSize q M =
      Real.logb 2 q + Real.log (Real.Gamma ((M : ℝ) + 1)) / ((M : ℝ) * Real.log 2) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hsum_log : ∀ m : ℕ,
      ∑ j ∈ Finset.Icc 1 m, Real.log (j : ℝ) = Real.log (Nat.factorial m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
  unfold avgLogSize
  have hsplit : ∑ j ∈ Finset.Icc 1 M, Real.logb 2 (q * (j : ℝ)) =
      (M : ℝ) * Real.logb 2 q + (∑ j ∈ Finset.Icc 1 M, Real.log (j : ℝ)) / Real.log 2 := by
    have hterm : ∀ j ∈ Finset.Icc 1 M,
        Real.logb 2 (q * (j : ℝ)) = Real.logb 2 q + Real.log (j : ℝ) / Real.log 2 := by
      intro j hj
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      rw [Real.logb_mul hq.ne' hjpos.ne', Real.logb, Real.logb]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.sum_div]
  rw [hsplit, hsum_log M, ← Real.Gamma_nat_eq_factorial M]
  field_simp [hMpos.ne', hlog2]

/-- **Stirling asymptotic for `B_M̄`** (Appendix E, `app:lambert`, line 1282):
for `q > 0`, `B_M̄ = log₂(q M) - 1 / ln 2 + O(M⁻¹ ln M)` as `M → ∞`. -/
theorem avgLogSize_asymptotic {q : ℝ} (hq : 0 < q) :
    (fun M : ℕ => avgLogSize q M - (Real.logb 2 (q * (M : ℝ)) - 1 / Real.log 2))
      =O[Filter.atTop] (fun M : ℕ => Real.log (M : ℝ) / (M : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨3 / Real.log 2, Filter.eventually_atTop.mpr ⟨3, fun M hM => ?_⟩⟩
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM_ge1 : (1 : ℝ) ≤ Real.log (M : ℝ) := by
    rw [← Real.log_exp 1]
    have hexp : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    exact Real.log_le_log (Real.exp_pos 1) (le_trans hexp hM3)
  have hdiff : avgLogSize q M - (Real.logb 2 (q * (M : ℝ)) - 1 / Real.log 2) =
      (Real.log (Stirling.stirlingSeq M) + (1 / 2 : ℝ) * Real.log (2 * (M : ℝ))) /
        ((M : ℝ) * Real.log 2) := by
    rw [avgLogSize_eq_gamma hq hM1, Real.Gamma_nat_eq_factorial M,
      Real.logb_mul hq.ne' hMpos.ne', Real.logb, Real.logb]
    have hst := Stirling.log_stirlingSeq_formula M
    rw [Real.log_div hMpos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hst
    have hfac : Real.log (Nat.factorial M : ℝ) =
        Real.log (Stirling.stirlingSeq M) + (1 / 2 : ℝ) * Real.log (2 * (M : ℝ)) +
          (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) := by
      linarith
    rw [hfac]
    field_simp [hMpos.ne', hlog2_pos.ne']
    ring
  -- Bound |log(stirlingSeq M)| ≤ 1 using Mathlib's monotonicity and lower bound
  have hst_lo : Real.log (Real.sqrt Real.pi) ≤ Real.log (Stirling.stirlingSeq M) :=
    Real.log_le_log (Real.sqrt_pos.mpr Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  have hst_hi : Real.log (Stirling.stirlingSeq M) ≤ Real.log (Stirling.stirlingSeq 1) := by
    have hM' : M = (M - 1) + 1 := by omega
    rw [hM']
    exact Stirling.log_stirlingSeq'_antitone (Nat.zero_le (M - 1))
  have hst_nonneg : (0 : ℝ) ≤ Real.log (Stirling.stirlingSeq M) := by
    have hpi1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
      linarith [Real.pi_gt_three]
    exact le_trans (Real.log_nonneg hpi1) hst_lo
  have hst_le1 : Real.log (Stirling.stirlingSeq M) ≤ 1 := by
    refine hst_hi.trans ?_
    rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_pos 1).ne'
      (Real.sqrt_pos.mpr (by norm_num)).ne', Real.log_exp]
    have hsq : (0 : ℝ) ≤ Real.log (Real.sqrt 2) :=
      Real.log_nonneg (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    linarith
  have h2M_le : Real.log (2 * (M : ℝ)) ≤ 2 * Real.log (M : ℝ) := by
    rw [Real.log_mul (by norm_num) hMpos.ne']
    have h2leM : Real.log 2 ≤ Real.log (M : ℝ) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have h2M_nonneg : (0 : ℝ) ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg (by linarith) hMpos.le), hdiff]
  have hnum_nonneg : 0 ≤ Real.log (Stirling.stirlingSeq M) + (1 / 2 : ℝ) * Real.log (2 * (M : ℝ)) :=
    by linarith
  rw [abs_of_nonneg (div_nonneg hnum_nonneg (mul_nonneg hMpos.le hlog2_pos.le))]
  have hnum_le : Real.log (Stirling.stirlingSeq M) + (1 / 2 : ℝ) * Real.log (2 * (M : ℝ)) ≤
      3 * Real.log (M : ℝ) := by linarith
  calc
    (Real.log (Stirling.stirlingSeq M) + (1 / 2 : ℝ) * Real.log (2 * (M : ℝ))) /
        ((M : ℝ) * Real.log 2)
      ≤ (3 * Real.log (M : ℝ)) / ((M : ℝ) * Real.log 2) :=
        div_le_div_of_nonneg_right hnum_le (mul_nonneg hMpos.le hlog2_pos.le)
    _ = (3 / Real.log 2) * (Real.log (M : ℝ) / (M : ℝ)) := by ring

end SmoothAsymptotics

section OperatingPointDigits

/-- Exact verification of the paper's numerical digit-sum illustration at `K = 96` (`M = 95`),
`T = 4`: `(G_0, G_1, G_2, G_3) = (141, 141, 111, 31)`, `G_ℓ = 0` for `ℓ ≥ 4`,
`Σ_0 = 95 + 424 = 519`, and `Σ_1 = 456` (Appendix E, `app:lambert`, lines 1376–1378). -/
theorem operatingPoint_digitSums :
    perLevelDigitTotal 95 4 0 = 141 ∧
      perLevelDigitTotal 95 4 1 = 141 ∧
      perLevelDigitTotal 95 4 2 = 111 ∧
      perLevelDigitTotal 95 4 3 = 31 ∧
      (∀ ℓ : ℕ, 4 ≤ ℓ → perLevelDigitTotal 95 4 ℓ = 0) ∧
      sigma0 95 4 = 519 ∧
      sigma1 95 4 = 456 := by
  have h0 : perLevelDigitTotal 95 4 0 = 141 := by decide
  have h1 : perLevelDigitTotal 95 4 1 = 141 := by decide
  have h2 : perLevelDigitTotal 95 4 2 = 111 := by decide
  have h3 : perLevelDigitTotal 95 4 3 = 31 := by decide
  have h4 : ∀ ℓ : ℕ, 4 ≤ ℓ → perLevelDigitTotal 95 4 ℓ = 0 := by
    intro ℓ hℓ
    unfold perLevelDigitTotal
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn' : n < 95 := Finset.mem_range.mp hn
    have hpow : 4 ^ 4 ≤ 4 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ
    exact baseTDigit_eq_zero_of_lt (by omega)
  have hlog : Nat.log 4 95 = 3 := by decide
  refine ⟨h0, h1, h2, h3, h4, ?_, ?_⟩
  · unfold sigma0
    rw [hlog]
    simp [Finset.sum_range_succ, h0, h1, h2, h3]
  · unfold sigma1
    rw [hlog]
    simp [Finset.sum_range_succ, h0, h1, h2, h3]

end OperatingPointDigits

end Papers.arxiv_2608_28622
