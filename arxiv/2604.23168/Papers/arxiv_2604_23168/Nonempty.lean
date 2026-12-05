module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Suzuki, Yutaro Yamaguchi, "Approximate
   Maintenance of Maximum Subarray Sum in the Sliding Window Model", arXiv:2604.23168,
   https://arxiv.org/abs/2604.23168. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2604_23168.DecayBounds
public import Papers.arxiv_2604_23168.Defs
public import Papers.arxiv_2604_23168.Kadane
public import Papers.arxiv_2604_23168.RefinedSH
public import Papers.arxiv_2604_23168.SmoothHistogram
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extension to the Nonempty Maximum Subarray Sum Version (`sec:nonempty`)

Formalization of Section 4.5 (`sec:nonempty`) and Footnote 3 from Ryo Suzuki and
Yutaro Yamaguchi, *Approximate Maintenance of Maximum Subarray Sum in the Sliding Window Model*
(`arXiv:2604.23168`), together with joint non-vacuity witnesses on intended-domain streams.

## Main definitions

* `Papers.arxiv_2604_23168.nonemptyMaxSubarraySum`: nonempty maximum subarray sum
  `f̃(W) = max_{1 ≤ i ≤ j ≤ |W|} ∑_{k=i}^j x_k`.
* `Papers.arxiv_2604_23168.listMin`: minimum of a list of natural numbers (Footnote 3).
* `Papers.arxiv_2604_23168.numBuckets`, `Papers.arxiv_2604_23168.bucketIdx`:
  geometric discretization of `[1, M]` into buckets `[(1 + ε)^i, (1 + ε)^(i + 1))`.
* `Papers.arxiv_2604_23168.NonemptyState`, `Papers.arxiv_2604_23168.nonemptyBoundedAlg`,
  `Papers.arxiv_2604_23168.nonemptyUpdateBoundedT`:
  combined streaming algorithm pairing the refined Smooth Histogram (`f̃(W) ≥ 0`) with geometric
  bucketing of negated values (`f̃(W) < 0`) and a capped-age tracker for nonnegative arrivals.

## Main results

* `Papers.arxiv_2604_23168.maxSubarraySum_eq_max_zero_nonempty`: `f(W) = max { 0, f̃(W) }`.
* `Papers.arxiv_2604_23168.nonemptyMaxSubarraySum_lt_zero_iff`: `f̃(W) < 0 ↔ ∀ x ∈ W, x < 0`.
* `Papers.arxiv_2604_23168.nonemptyMaxSubarraySum_eq_max_of_all_neg`:
  when all entries of `W` are negative, `f̃(W)` equals the maximum entry of `W`.
* `Papers.arxiv_2604_23168.listMin_isDecreasingSmooth` (Footnote 3):
  minimum is `(α, β)`-decreasing-smooth for all `0 < β ≤ α`.
* `Papers.arxiv_2604_23168.nonempty_main_theorem` (Section 4.5):
  for any `ε > 0` and polynomially bounded inputs `M(n) ≤ C * n ^ d`, a signed
  `(1 ± ε)`-approximation of `f̃(W_t)` is maintained using `O(ε⁻¹ (log n)^2)` bits of space
  (`SpaceLE`) and `O(ε⁻¹ log n)` operations per update (`TimeM ℕ`).
* `Papers.arxiv_2604_23168.nonVacuity_main_witness`,
  `Papers.arxiv_2604_23168.nonVacuity_nonempty_witness`:
  concrete non-degenerate intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2604_23168

open Cslib.Algorithms.Lean Filter

/-! ### Nonempty Maximum Subarray Sum `f̃(W)` (Section 4.5) -/

/-- Index pairs `(i, j)` representing nonempty contiguous slices `[i, j)` of a length-`m` list. -/
def nonemptyPairs (m : ℕ) : Finset (Fin (m + 1) × Fin (m + 1)) :=
  (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦ p.1.1 < p.2.1

private theorem nonemptyPairs_nonempty {m : ℕ} (hm : 0 < m) : (nonemptyPairs m).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp only [nonemptyPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Nat.zero_lt_one

/-- The nonempty maximum subarray sum `f̃(W) = max_{0 ≤ i < j ≤ |W|} ∑_{k=i}^{j-1} W[k]`
(Section 4.5; totalized to `0` on the empty list). -/
def nonemptyMaxSubarraySum (W : List ℤ) : ℤ :=
  if h : (nonemptyPairs W.length).Nonempty then
    (nonemptyPairs W.length).sup' h fun p ↦ ((W.take p.2.1).drop p.1.1).sum
  else 0

/-- Every nonempty contiguous slice sum is bounded above by `nonemptyMaxSubarraySum W`. -/
theorem slice_sum_le_nonemptyMaxSubarraySum {W : List ℤ} {i j : ℕ}
    (hij : i < j) (hj : j ≤ W.length) :
    ((W.take j).drop i).sum ≤ nonemptyMaxSubarraySum W := by
  have hne : (nonemptyPairs W.length).Nonempty := nonemptyPairs_nonempty (by omega)
  simp only [nonemptyMaxSubarraySum, hne, ↓reduceDIte]
  let p : Fin (W.length + 1) × Fin (W.length + 1) :=
    (⟨i, by omega⟩, ⟨j, Nat.lt_succ_of_le hj⟩)
  have hp : p ∈ nonemptyPairs W.length := by simp [nonemptyPairs, p, hij]
  exact Finset.le_sup' (f := fun q : Fin (W.length + 1) × Fin (W.length + 1) ↦
    ((W.take q.2.1).drop q.1.1).sum) hp

/-- Every element of `W` is bounded above by `nonemptyMaxSubarraySum W`. -/
theorem mem_le_nonemptyMaxSubarraySum {W : List ℤ} {x : ℤ} (hx : x ∈ W) :
    x ≤ nonemptyMaxSubarraySum W := by
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hslice := slice_sum_le_nonemptyMaxSubarraySum (W := W) (i := i) (j := i + 1)
    (by omega) (by omega)
  have hdrop : (W.take (i + 1)).drop i = [W[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
      List.drop_append, List.drop_eq_nil_of_le (by rw [List.length_take]; omega),
      List.length_take, Nat.min_eq_left (by omega), Nat.sub_self, List.drop_zero,
      List.nil_append]
  rwa [hdrop, List.sum_singleton] at hslice

/-- For nonempty `W`, there exists a nonempty contiguous slice `[i, j)` attaining
`nonemptyMaxSubarraySum W`. -/
theorem exists_slice_eq_nonemptyMaxSubarraySum {W : List ℤ} (hW : W ≠ []) :
    ∃ i j, i < j ∧ j ≤ W.length ∧ ((W.take j).drop i).sum = nonemptyMaxSubarraySum W := by
  have hne : (nonemptyPairs W.length).Nonempty :=
    nonemptyPairs_nonempty (List.length_pos_of_ne_nil hW)
  obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup' hne
    (fun q : Fin (W.length + 1) × Fin (W.length + 1) ↦ ((W.take q.2.1).drop q.1.1).sum)
  simp only [nonemptyPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  refine ⟨p.1.1, p.2.1, hp, Nat.lt_succ_iff.mp p.2.2, ?_⟩
  simp only [nonemptyMaxSubarraySum, hne, ↓reduceDIte]
  exact hsup.symm

/-- Section 4.5 identity: `f(W) = max { 0, f̃(W) }` for every nonempty `W`. -/
theorem maxSubarraySum_eq_max_zero_nonempty {W : List ℤ} (hW : W ≠ []) :
    (maxSubarraySum W : ℤ) = max 0 (nonemptyMaxSubarraySum W) := by
  apply le_antisymm
  · have hle_nat : maxSubarraySum W ≤ (max 0 (nonemptyMaxSubarraySum W)).toNat := by
      rw [maxSubarraySum_le_iff]
      intro i j _ hj
      by_cases hij : i < j
      · have hs := slice_sum_le_nonemptyMaxSubarraySum hij hj
        omega
      · have hnil : (W.take j).drop i = [] :=
          List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
        simp [hnil]
    omega
  · refine max_le (Nat.cast_nonneg _) ?_
    obtain ⟨i, j, hij, hj, heq⟩ := exists_slice_eq_nonemptyMaxSubarraySum hW
    rw [← heq]
    exact slice_sum_le_maxSubarraySum W (by omega) hj

/-- Section 4.5 characterization: for nonempty `W`, `f̃(W) < 0` iff every element of `W` is
strictly negative. -/
theorem nonemptyMaxSubarraySum_lt_zero_iff {W : List ℤ} (hW : W ≠ []) :
    nonemptyMaxSubarraySum W < 0 ↔ ∀ x ∈ W, x < 0 := by
  constructor
  · intro hlt x hx
    exact lt_of_le_of_lt (mem_le_nonemptyMaxSubarraySum hx) hlt
  · intro hneg
    obtain ⟨i, j, hij, hj, heq⟩ := exists_slice_eq_nonemptyMaxSubarraySum hW
    rw [← heq]
    have hslice_ne : (W.take j).drop i ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_drop, List.length_take, Nat.min_eq_left hj, List.length_nil] at hlen
      omega
    have hall : ∀ L : List ℤ, L ≠ [] → (∀ x ∈ L, x < 0) → L.sum < 0 := by
      intro L hL hall
      induction L with
      | nil => exact absurd rfl hL
      | cons a t ih =>
        have ha : a < 0 := hall a (by simp)
        cases t with
        | nil => simpa using ha
        | cons b t' =>
          have ht := ih (List.cons_ne_nil b t') (fun x hx ↦ hall x (by simp [hx]))
          rw [List.sum_cons]
          omega
    exact hall _ hslice_ne fun x hx ↦
      hneg x (List.mem_of_mem_take (List.mem_of_mem_drop hx))

/-- Section 4.5 reduction: when every element of a nonempty list `W` is negative, `f̃(W)` is
attained by a singleton element of `W`, so `-f̃(W) = min_{x ∈ W} (-x)`. -/
theorem nonemptyMaxSubarraySum_eq_max_of_all_neg {W : List ℤ} (hW : W ≠ [])
    (hneg : ∀ x ∈ W, x < 0) :
    (∃ x ∈ W, nonemptyMaxSubarraySum W = x) ∧ ∀ x ∈ W, x ≤ nonemptyMaxSubarraySum W := by
  refine ⟨?_, fun x hx ↦ mem_le_nonemptyMaxSubarraySum hx⟩
  obtain ⟨i, j, hij, hj, heq⟩ := exists_slice_eq_nonemptyMaxSubarraySum hW
  have hslice_ne : (W.take j).drop i ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [List.length_drop, List.length_take, Nat.min_eq_left hj, List.length_nil] at hlen
    omega
  obtain ⟨a, t, hcons⟩ := List.exists_cons_of_ne_nil hslice_ne
  have ha_mem : a ∈ W := by
    have : a ∈ (W.take j).drop i := by rw [hcons]; simp
    exact List.mem_of_mem_take (List.mem_of_mem_drop this)
  have ht_sum : t.sum ≤ 0 := by
    have hnonpos : ∀ L : List ℤ, (∀ x ∈ L, x < 0) → L.sum ≤ 0 := by
      intro L hL
      induction L with
      | nil => simp
      | cons u v ih =>
        have hu := hL u (by simp)
        have hv := ih (fun x hx ↦ hL x (by simp [hx]))
        simp only [List.sum_cons]
        omega
    refine hnonpos t fun x hx ↦ hneg x ?_
    have : x ∈ (W.take j).drop i := by rw [hcons]; simp [hx]
    exact List.mem_of_mem_take (List.mem_of_mem_drop this)
  have hle_a : nonemptyMaxSubarraySum W ≤ a := by
    rw [← heq, hcons, List.sum_cons]
    omega
  exact ⟨a, ha_mem, le_antisymm hle_a (mem_le_nonemptyMaxSubarraySum ha_mem)⟩

/-! ### Footnote 3: Decreasing Smoothness of the Minimum Function -/

/-- Minimum element of a nonempty list of natural numbers (totalized to `0` on `[]`). -/
@[expose] def listMin : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: b :: rest => min a (listMin (b :: rest))

private theorem listMin_append {A C : List ℕ} (hA : A ≠ []) (hC : C ≠ []) :
    listMin (A ++ C) = min (listMin A) (listMin C) := by
  induction A with
  | nil => exact absurd rfl hA
  | cons a t ih =>
    cases t with
    | nil =>
      cases C with
      | nil => exact absurd rfl hC
      | cons c rest => simp [listMin]
    | cons b t' =>
      have ih' := ih (List.cons_ne_nil b t')
      change listMin (a :: (b :: t' ++ C)) = min (min a (listMin (b :: t'))) (listMin C)
      have hne : b :: t' ++ C ≠ [] := List.cons_ne_nil _ _
      cases h : b :: t' ++ C with
      | nil => exact absurd h hne
      | cons u v =>
        simp only [listMin]
        rw [← h, ih', min_assoc]

/-- **Footnote 3 (Section 4.5)**: the minimum over nonempty intervals is `(α, β)`-decreasing-smooth
for every `0 < β ≤ α`. -/
theorem listMin_isDecreasingSmooth {α β : ℝ} (hβ0 : 0 < β) (hβα : β ≤ α) :
    IsDecreasingSmooth α β listMin where
  beta_pos := hβ0
  beta_le_alpha := hβα
  anti_suffix := by
    intro A B hB hsuf
    obtain ⟨P, rfl⟩ := hsuf
    cases P with
    | nil => simp
    | cons p ps =>
      rw [listMin_append (List.cons_ne_nil p ps) hB]
      exact min_le_right _ _
  ext_stable := by
    intro A B C hB hsuf hle
    have hA : A ≠ [] := by
      obtain ⟨P, rfl⟩ := hsuf
      intro hnil
      simp [hB] at hnil
    cases C with
    | nil =>
      simp only [List.append_nil]
      calc (listMin B : ℝ) ≤ (1 + β) * (listMin A : ℝ) := hle
        _ ≤ (1 + α) * (listMin A : ℝ) := by
            exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    | cons c cs =>
      have hC : c :: cs ≠ [] := List.cons_ne_nil c cs
      rw [listMin_append hB hC, listMin_append hA hC]
      push_cast
      have h1α : 0 ≤ 1 + α := by linarith
      rw [mul_min_of_nonneg _ _ h1α]
      refine le_min ?_ ?_
      · calc min (listMin B : ℝ) (listMin (c :: cs) : ℝ)
            ≤ (listMin B : ℝ) := min_le_left _ _
          _ ≤ (1 + β) * (listMin A : ℝ) := hle
          _ ≤ (1 + α) * (listMin A : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      · calc min (listMin B : ℝ) (listMin (c :: cs) : ℝ)
            ≤ (listMin (c :: cs) : ℝ) := min_le_right _ _
          _ ≤ (1 + α) * (listMin (c :: cs) : ℝ) := by
              have hα0 : 0 ≤ α := le_trans (le_of_lt hβ0) hβα
              nlinarith [Nat.cast_nonneg (α := ℝ) (listMin (c :: cs))]

/-! ### Geometric Bucket Discretization and Capped-Age Tracking (Section 4.5) -/

/-- Number of geometric buckets `[(1 + ε)^i, (1 + ε)^(i + 1))` covering `[1, M]`. -/
noncomputable def numBuckets (M : ℕ) (ε : ℝ) : ℕ :=
  ⌊Real.log (max 1 (M : ℝ)) / Real.log (1 + ε)⌋₊ + 1

/-- Bucket index `i = ⌊log_{1 + ε}(v)⌋₊` of a positive integer `v ≥ 1`. -/
noncomputable def bucketIdx (ε : ℝ) (v : ℕ) : ℕ :=
  ⌊Real.log (v : ℝ) / Real.log (1 + ε)⌋₊

/-- Every positive integer `1 ≤ v ≤ M` falls into a bucket index `< numBuckets M ε`. -/
theorem bucketIdx_lt_numBuckets {M v : ℕ} {ε : ℝ} (hε : 0 < ε) (hv1 : 1 ≤ v) (hvM : v ≤ M) :
    bucketIdx ε v < numBuckets M ε := by
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hv_le : (v : ℝ) ≤ max 1 (M : ℝ) := (Nat.cast_le.mpr hvM).trans (le_max_right _ _)
  have hlog_le : Real.log (v : ℝ) ≤ Real.log (max 1 (M : ℝ)) :=
    Real.log_le_log (by positivity) hv_le
  have hdiv_le : Real.log (v : ℝ) / Real.log (1 + ε) ≤
      Real.log (max 1 (M : ℝ)) / Real.log (1 + ε) :=
    div_le_div_of_nonneg_right hlog_le (le_of_lt hlog_pos)
  have hfl : bucketIdx ε v ≤ ⌊Real.log (max 1 (M : ℝ)) / Real.log (1 + ε)⌋₊ :=
    Nat.floor_mono hdiv_le
  unfold numBuckets
  omega

/-- Lower boundary of bucket `bucketIdx ε v`: `(1 + ε) ^ bucketIdx ε v ≤ v` for `v ≥ 1`. -/
theorem pow_bucketIdx_le {v : ℕ} {ε : ℝ} (hε : 0 < ε) (hv : 1 ≤ v) :
    (1 + ε) ^ bucketIdx ε v ≤ (v : ℝ) := by
  have h1ε : 0 < 1 + ε := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  have hnonneg : 0 ≤ Real.log (v : ℝ) / Real.log (1 + ε) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hv)) (le_of_lt hlog_pos)
  have hfl : (bucketIdx ε v : ℝ) ≤ Real.log (v : ℝ) / Real.log (1 + ε) :=
    Nat.floor_le hnonneg
  have hmul : (bucketIdx ε v : ℝ) * Real.log (1 + ε) ≤ Real.log (v : ℝ) :=
    (le_div_iff₀ hlog_pos).mp hfl
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log hv_pos, ← Real.log_pow, Real.exp_log (pow_pos h1ε _)] at hexp
  exact hexp

/-- Upper boundary of bucket `bucketIdx ε v`: `v < (1 + ε) ^ (bucketIdx ε v + 1)` for `v ≥ 1`. -/
theorem lt_pow_bucketIdx_succ {v : ℕ} {ε : ℝ} (hε : 0 < ε) (hv : 1 ≤ v) :
    (v : ℝ) < (1 + ε) ^ (bucketIdx ε v + 1) := by
  have h1ε : 0 < 1 + ε := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  have hlt : Real.log (v : ℝ) / Real.log (1 + ε) < (bucketIdx ε v : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmul : Real.log (v : ℝ) < ((bucketIdx ε v + 1 : ℕ) : ℝ) * Real.log (1 + ε) := by
    push_cast
    exact (div_lt_iff₀ hlog_pos).mp hlt
  have hexp := Real.exp_lt_exp.mpr hmul
  rw [Real.exp_log hv_pos, ← Real.log_pow, Real.exp_log (pow_pos h1ε _)] at hexp
  exact hexp

/-- Explicit bound on the number of buckets:
`numBuckets M ε ≤ 1 + (1 + ε⁻¹) * Real.log (max 1 M)`. -/
theorem numBuckets_le (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (numBuckets M ε : ℝ) ≤ 1 + (1 + ε⁻¹) * Real.log (max 1 (M : ℝ)) := by
  have h1ε : 0 < 1 + ε := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hlog_ge : ε / (1 + ε) ≤ Real.log (1 + ε) := by
    have h := Real.one_sub_inv_le_log_of_pos h1ε
    have heq : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by
      have hne : (1 + ε : ℝ) ≠ 0 := ne_of_gt h1ε
      field_simp [hne]
      ring
    linarith
  have hinv_le : (Real.log (1 + ε))⁻¹ ≤ 1 + ε⁻¹ := by
    have h1 : (Real.log (1 + ε))⁻¹ ≤ (ε / (1 + ε))⁻¹ :=
      inv_anti₀ (div_pos hε h1ε) hlog_ge
    have heq : (ε / (1 + ε))⁻¹ = 1 + ε⁻¹ := by
      have hne : ε ≠ 0 := ne_of_gt hε
      field_simp [hne]
      ring
    linarith
  have hlogM_nn : 0 ≤ Real.log (max 1 (M : ℝ)) := Real.log_nonneg (le_max_left _ _)
  have hfl : (⌊Real.log (max 1 (M : ℝ)) / Real.log (1 + ε)⌋₊ : ℝ) ≤
      Real.log (max 1 (M : ℝ)) / Real.log (1 + ε) :=
    Nat.floor_le (div_nonneg hlogM_nn (le_of_lt hlog_pos))
  simp only [numBuckets, Nat.cast_add, Nat.cast_one]
  rw [div_eq_mul_inv] at hfl ⊢
  have hmul : Real.log (max 1 (M : ℝ)) * (Real.log (1 + ε))⁻¹ ≤
      (1 + ε⁻¹) * Real.log (max 1 (M : ℝ)) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hinv_le hlogM_nn
  linarith

/-- Generic capped-age tracker for a predicate `P` over a stream: returns `0` when `P x` holds
and increments capped at `n` otherwise. -/
private noncomputable def ageTrackStep (n : ℕ) (P : ℤ → Prop) (a : ℕ) (x : ℤ) : ℕ :=
  by classical exact if P x then 0 else min (a + 1) n

private noncomputable def ageTrack (n : ℕ) (P : ℤ → Prop) (s : List ℤ) : ℕ :=
  s.foldl (ageTrackStep n P) n

private theorem ageTrack_append_singleton (n : ℕ) (P : ℤ → Prop) (s : List ℤ) (x : ℤ) :
    ageTrack n P (s ++ [x]) = ageTrackStep n P (ageTrack n P s) x := by
  simp [ageTrack]

private theorem ageTrack_le (n : ℕ) (P : ℤ → Prop) (s : List ℤ) : ageTrack n P s ≤ n := by
  induction s using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton s x _ =>
    rw [ageTrack_append_singleton]
    unfold ageTrackStep
    classical
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.min_le_right _ _

private theorem ageTrack_lt_iff (n : ℕ) (P : ℤ → Prop) (s : List ℤ) :
    ∀ k ≤ n, ageTrack n P s < k ↔ ∃ i : Fin s.length, s.length - k ≤ i.1 ∧ P s[i.1] := by
  induction s using List.reverseRecOn with
  | nil =>
    intro k hk
    simp only [ageTrack, List.foldl_nil, List.length_nil]
    constructor
    · intro h; omega
    · rintro ⟨i, _, _⟩; exact Fin.elim0 i
  | append_singleton s x ih =>
    intro k hk
    rw [ageTrack_append_singleton]
    have hlen : (s ++ [x]).length = s.length + 1 := by simp
    cases k with
    | zero =>
      constructor
      · intro h; omega
      · rintro ⟨⟨i, hi⟩, hge, _⟩; dsimp only at hge; omega
    | succ k' =>
      unfold ageTrackStep
      classical
      split_ifs with hPx
      · constructor
        · intro _
          refine ⟨⟨s.length, by omega⟩, by dsimp only; omega, ?_⟩
          simp [hPx]
        · intro _; omega
      · have hmin : min (ageTrack n P s + 1) n < k' + 1 ↔ ageTrack n P s < k' := by omega
        rw [hmin, ih k' (by omega)]
        constructor
        · rintro ⟨⟨i, hi⟩, hge, hPi⟩
          dsimp only at hge hPi
          refine ⟨⟨i, by omega⟩, by dsimp only; omega, ?_⟩
          dsimp only
          rwa [List.getElem_append_left hi]
        · rintro ⟨⟨i, hi⟩, hge, hPi⟩
          dsimp only at hge hPi
          have hilt : i < s.length := by
            by_contra hnot
            have heq : i = s.length := by omega
            subst heq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_cons_zero] at hPi
            exact hPx hPi
          refine ⟨⟨i, hilt⟩, by dsimp only; omega, ?_⟩
          dsimp only
          rwa [List.getElem_append_left hilt] at hPi

private theorem ageTrack_lt_n_iff_activeWindow (n : ℕ) (P : ℤ → Prop) (s : List ℤ) :
    ageTrack n P s < n ↔ ∃ x ∈ activeWindow n s, P x := by
  rw [ageTrack_lt_iff n P s n le_rfl]
  constructor
  · rintro ⟨i, hge, hPi⟩
    exact ⟨s[i.1], mem_activeWindow_iff.mpr ⟨i, hge, rfl⟩, hPi⟩
  · rintro ⟨x, hx, hPx⟩
    obtain ⟨i, hge, rfl⟩ := mem_activeWindow_iff.mp hx
    exact ⟨i, hge, hPx⟩

/-! ### Combined Streaming Algorithm for Nonempty Maximum Subarray Sum (Section 4.5) -/

/-- State of the combined sliding-window algorithm for nonempty maximum subarray sum `f̃(W)`:
pairs the refined Smooth Histogram (`f̃(W) ≥ 0`), a capped-age tracker for nonnegative elements,
and geometric bucket capped ages for the all-negative case (`f̃(W) < 0`). -/
@[ext] structure NonemptyState (M : ℕ) (ε : ℝ) where
  /-- Maintained refined Smooth Histogram instances for `f(W) ≥ 0`. -/
  refined : List (SHInstance KadaneState)
  /-- Capped age of the most recent nonnegative element (`< n` iff `∃ x ∈ W_t, 0 ≤ x`). -/
  lastNonnegAge : ℕ
  /-- Capped age of the most recent negative element `-x ∈ [(1 + ε)^i, (1 + ε)^(i + 1))`
  in each bucket `i < numBuckets M ε`. -/
  bucketAges : Fin (numBuckets M ε) → ℕ

/-- Initial state of the combined nonempty-MSS algorithm. -/
noncomputable def nonemptyInit (n M : ℕ) (ε : ℝ) : NonemptyState M ε where
  refined := []
  lastNonnegAge := n
  bucketAges := fun _ ↦ n

/-- One-element update of the combined nonempty-MSS algorithm. -/
noncomputable def nonemptyUpdate (n M : ℕ) (ε : ℝ)
    (st : NonemptyState M ε) (x : ℤ) : NonemptyState M ε where
  refined := refinedUpdate n (min ε (1 / 2)) st.refined x
  lastNonnegAge := if 0 ≤ x then 0 else min (st.lastNonnegAge + 1) n
  bucketAges i :=
    by
      classical
      exact if x < 0 ∧ bucketIdx ε (-x).toNat = i.1 then 0 else min (st.bucketAges i + 1) n

/-- Output of the combined nonempty-MSS algorithm: returns the refined SH estimate when the
active window contains a nonnegative entry (`lastNonnegAge < n`), and `-(1 + ε)^i*` from the
smallest active geometric bucket `i*` when all entries in the active window are negative. -/
noncomputable def nonemptyOutput (n M : ℕ) (ε : ℝ) (st : NonemptyState M ε) : ℝ :=
  if st.lastNonnegAge < n then
    (shOutput n (fun k ↦ k.mss) st.refined : ℝ)
  else
    let active : Finset (Fin (numBuckets M ε)) :=
      Finset.univ.filter fun i ↦ st.bucketAges i < n
    if h : active.Nonempty then
      -((1 + ε) ^ (active.min' h).1)
    else 0

/-- The combined nonempty-MSS algorithm restricted to bounded integers `Set.Icc (-M : ℤ) M`. -/
noncomputable def nonemptyBoundedAlg (n M : ℕ) (ε : ℝ) :
    Cslib.Streaming.Algorithm (NonemptyState M ε) (Set.Icc (-(M : ℤ)) (M : ℤ)) ℝ where
  init := nonemptyInit n M ε
  update st x := nonemptyUpdate n M ε st x.1
  output := nonemptyOutput n M ε

/-! #### `TimeM ℕ`-Instrumented Update for the Nonempty Algorithm -/

private noncomputable def updateBucketsAuxT (n : ℕ) (ε : ℝ) (x : ℤ)
    (old : ℕ → ℕ) : ∀ k : ℕ, TimeM ℕ (Fin k → ℕ)
  | 0 => pure Fin.elim0
  | k + 1 => do
    TimeM.tick 1
    let rest ← updateBucketsAuxT n ε x old k
    let val : ℕ :=
      by
        classical
        exact if x < 0 ∧ bucketIdx ε (-x).toNat = k then 0 else min (old k + 1) n
    return Fin.snoc rest val

private theorem updateBucketsAuxT_time (n : ℕ) (ε : ℝ) (x : ℤ) (old : ℕ → ℕ) :
    ∀ k : ℕ, (updateBucketsAuxT n ε x old k).time = k
  | 0 => rfl
  | k + 1 => by
    have ih := updateBucketsAuxT_time n ε x old k
    simp only [updateBucketsAuxT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    omega

private theorem updateBucketsAuxT_ret (n : ℕ) (ε : ℝ) (x : ℤ) (old : ℕ → ℕ) :
    ∀ (k : ℕ) (i : Fin k),
      (updateBucketsAuxT n ε x old k).ret i =
        (by classical exact if x < 0 ∧ bucketIdx ε (-x).toNat = i.1 then 0 else min (old i.1 + 1) n)
  | 0, i => Fin.elim0 i
  | k + 1, i => by
    simp only [updateBucketsAuxT, TimeM.ret_bind, TimeM.ret_pure]
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j
      rw [Fin.snoc_castSucc, updateBucketsAuxT_ret n ε x old k j]
      simp

/-- `TimeM ℕ`-instrumented update for the combined nonempty-MSS algorithm (`O(ε⁻¹ log n)` ticks). -/
noncomputable def nonemptyUpdateBoundedT (n M : ℕ) (ε : ℝ)
    (st : NonemptyState M ε) (x : Set.Icc (-(M : ℤ)) (M : ℤ)) :
    TimeM ℕ (NonemptyState M ε) := do
  let ref' ← refinedUpdateBoundedT n M (min ε (1 / 2)) st.refined x
  TimeM.tick 1
  let nonneg' := if 0 ≤ x.1 then 0 else min (st.lastNonnegAge + 1) n
  let oldExt : ℕ → ℕ := fun k ↦
    if hk : k < numBuckets M ε then st.bucketAges ⟨k, hk⟩ else n
  let buckets' ← updateBucketsAuxT n ε x.1 oldExt (numBuckets M ε)
  return ⟨ref', nonneg', buckets'⟩

/-- `nonemptyUpdateBoundedT` computes the exact same state as
`(nonemptyBoundedAlg n M ε).update`. -/
theorem nonemptyUpdateBoundedT_ret (n M : ℕ) (ε : ℝ)
    (st : NonemptyState M ε) (x : Set.Icc (-(M : ℤ)) (M : ℤ)) :
    (nonemptyUpdateBoundedT n M ε st x).ret = (nonemptyBoundedAlg n M ε).update st x := by
  unfold nonemptyUpdateBoundedT nonemptyBoundedAlg nonemptyUpdate
  simp only [TimeM.ret_bind, TimeM.ret_pure, refinedUpdateBoundedT_ret]
  apply NonemptyState.ext
  · rfl
  · rfl
  · funext i
    dsimp only
    rw [updateBucketsAuxT_ret]
    simp [i.2]

/-- Per-update operation bound for `nonemptyUpdateBoundedT`. -/
theorem nonemptyUpdateBoundedT_time_le (n M : ℕ) (ε : ℝ)
    (st : NonemptyState M ε) (x : Set.Icc (-(M : ℤ)) (M : ℤ)) :
    (nonemptyUpdateBoundedT n M ε st x).time ≤
      5 * (st.refined.length + 1) + 1 + numBuckets M ε + 1 := by
  unfold nonemptyUpdateBoundedT
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, updateBucketsAuxT_time]
  have href := refinedUpdateBoundedT_time_le n M (min ε (1 / 2)) st.refined x
  omega

/-! #### State Invariant, Correctness, Space, and Time Bounds for Nonempty MSS -/

private theorem nonemptyBoundedAlg_state_eq (n M : ℕ) (ε : ℝ)
    (s : List (Set.Icc (-(M : ℤ)) (M : ℤ))) :
    ((nonemptyBoundedAlg n M ε).state s).refined =
        (refinedSHBoundedAlg n M (min ε (1 / 2))).state s ∧
      ((nonemptyBoundedAlg n M ε).state s).lastNonnegAge =
        ageTrack n (fun x ↦ 0 ≤ x) (s.map Subtype.val) ∧
      ∀ i : Fin (numBuckets M ε),
        ((nonemptyBoundedAlg n M ε).state s).bucketAges i =
          ageTrack n (fun x ↦ x < 0 ∧ bucketIdx ε (-x).toNat = i.1) (s.map Subtype.val) := by
  induction s using List.reverseRecOn with
  | nil =>
    refine ⟨?_, rfl, fun _ ↦ rfl⟩
    rw [refinedSHBoundedAlg_state_nil]
    rfl
  | append_singleton s x ih =>
    obtain ⟨ih_ref, ih_nn, ih_b⟩ := ih
    rw [Cslib.Streaming.Algorithm.state_append, refinedSHBoundedAlg_state_append_singleton,
      List.map_append, List.map_singleton]
    refine ⟨?_, ?_, ?_⟩
    · change refinedUpdate n (min ε (1 / 2)) ((nonemptyBoundedAlg n M ε).state s).refined x.1 = _
      rw [ih_ref]
    · rw [ageTrack_append_singleton, ← ih_nn]
      unfold ageTrackStep
      classical
      simp only [Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil,
        nonemptyBoundedAlg, nonemptyUpdate]
      split_ifs <;> rfl
    · intro i
      rw [ageTrack_append_singleton, ← ih_b i]
      unfold ageTrackStep
      classical
      simp only [Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil,
        nonemptyBoundedAlg, nonemptyUpdate]
      split_ifs <;> rfl

/-- Exact correctness of `nonemptyBoundedAlg`: for every `n ≥ 1`, `ε > 0`, and every nonempty
bounded stream `s ≠ []`, the output is a signed `(1 ± ε)`-approximation (`IsSignedApprox ε`)
of `nonemptyMaxSubarraySum (activeWindow n (s.map Subtype.val))`. -/
theorem nonemptyBoundedAlg_approx {n M : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {s : List (Set.Icc (-(M : ℤ)) (M : ℤ))} (hs : s ≠ []) :
    IsSignedApprox ε
      (nonemptyMaxSubarraySum (activeWindow n (s.map Subtype.val)) : ℝ)
      ((nonemptyBoundedAlg n M ε).run s) := by
  obtain ⟨href, hnn, hb⟩ := nonemptyBoundedAlg_state_eq n M ε s
  set zs : List ℤ := s.map Subtype.val
  set W : List ℤ := activeWindow n zs
  have hzs_ne : zs ≠ [] := fun h ↦ hs (List.map_eq_nil_iff.mp h)
  have hW_ne : W ≠ [] := activeWindow_ne_nil hn hzs_ne
  change IsSignedApprox ε (nonemptyMaxSubarraySum W : ℝ)
    (nonemptyOutput n M ε ((nonemptyBoundedAlg n M ε).state s))
  unfold nonemptyOutput
  rw [hnn]
  by_cases hact : ageTrack n (fun x ↦ 0 ≤ x) zs < n
  · simp only [hact, ↓reduceIte]
    obtain ⟨x0, hx0_W, hx0_nn⟩ := (ageTrack_lt_n_iff_activeWindow n (fun x ↦ 0 ≤ x) zs).mp hact
    have hf_nn : 0 ≤ nonemptyMaxSubarraySum W := hx0_nn.trans (mem_le_nonemptyMaxSubarraySum hx0_W)
    have hf_eq : (maxSubarraySum W : ℤ) = nonemptyMaxSubarraySum W := by
      rw [maxSubarraySum_eq_max_zero_nonempty hW_ne, max_eq_right hf_nn]
    have hf_eqR : (nonemptyMaxSubarraySum W : ℝ) = (maxSubarraySum W : ℝ) := by
      exact_mod_cast hf_eq.symm
    rw [hf_eqR, isSignedApprox_iff_isApprox_of_nonneg (Nat.cast_nonneg _), href]
    rw [refinedSHBoundedAlg_output_eq n M (min ε (1 / 2)) s]
    have hε_eff : 0 ≤ min ε (1 / 2) := le_min (le_of_lt hε) (by norm_num)
    obtain ⟨hlo, hhi⟩ := refinedSHAlg_approx hn hε_eff zs
    exact (isApprox_of_one_sided hε_eff (Nat.cast_nonneg _) hlo hhi).mono
      (min_le_left _ _) (Nat.cast_nonneg _)
  · simp only [hact, ↓reduceIte]
    have hall_neg : ∀ x ∈ W, x < 0 := by
      intro x hx
      by_contra hge
      exact hact ((ageTrack_lt_n_iff_activeWindow n (fun y ↦ 0 ≤ y) zs).mpr ⟨x, hx, by omega⟩)
    obtain ⟨⟨xStar, hxStar_W, hmax_eq⟩, hmax_ge⟩ :=
      nonemptyMaxSubarraySum_eq_max_of_all_neg hW_ne hall_neg
    have hW_bound : ∀ x ∈ W, -x ≤ (M : ℤ) := by
      intro x hx
      have hx_zs : x ∈ zs := (activeWindow_isSuffix n zs).subset hx
      obtain ⟨⟨y, hy1, _⟩, _, rfl⟩ := List.mem_map.mp hx_zs
      dsimp only
      omega
    have hxStar_neg : xStar < 0 := hall_neg xStar hxStar_W
    set mStar : ℕ := (-xStar).toNat
    have hmStar_pos : 1 ≤ mStar := by omega
    have hmStar_le_M : mStar ≤ M := by
      have := hW_bound xStar hxStar_W; omega
    have hmStar_eq : (nonemptyMaxSubarraySum W : ℝ) = -(mStar : ℝ) := by
      rw [hmax_eq]
      have h1 : (mStar : ℤ) = -xStar := by omega
      have h2 : xStar = -(mStar : ℤ) := by omega
      exact_mod_cast h2
    set jStar : Fin (numBuckets M ε) :=
      ⟨bucketIdx ε mStar, bucketIdx_lt_numBuckets hε hmStar_pos hmStar_le_M⟩
    set active : Finset (Fin (numBuckets M ε)) :=
      Finset.univ.filter fun i ↦ ((nonemptyBoundedAlg n M ε).state s).bucketAges i < n
    have hjStar_mem : jStar ∈ active := by
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, hb]
      rw [ageTrack_lt_n_iff_activeWindow]
      exact ⟨xStar, hxStar_W, hxStar_neg, rfl⟩
    have hactive_ne : active.Nonempty := ⟨jStar, hjStar_mem⟩
    simp only [hactive_ne, ↓reduceDIte]
    set iStar := active.min' hactive_ne
    have hiStar_le : iStar.1 ≤ jStar.1 := Finset.min'_le active jStar hjStar_mem
    have hiStar_mem : iStar ∈ active := Finset.min'_mem active hactive_ne
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, hb] at hiStar_mem
    obtain ⟨x', hx'_W, hx'_neg, hx'_idx⟩ :=
      (ageTrack_lt_n_iff_activeWindow n _ zs).mp hiStar_mem
    have hpow_le_mStar : (1 + ε) ^ iStar.1 ≤ (mStar : ℝ) := by
      calc (1 + ε) ^ iStar.1
          ≤ (1 + ε) ^ jStar.1 := pow_le_pow_right₀ (by linarith) hiStar_le
        _ ≤ (mStar : ℝ) := pow_bucketIdx_le hε hmStar_pos
    have hmStar_lt_pow : (mStar : ℝ) < (1 + ε) ^ (iStar.1 + 1) := by
      have hx'_le : mStar ≤ (-x').toNat := by
        have hle := hmax_ge x' hx'_W
        rw [hmax_eq] at hle
        omega
      calc (mStar : ℝ)
          ≤ ((-x').toNat : ℝ) := by exact_mod_cast hx'_le
        _ < (1 + ε) ^ (bucketIdx ε (-x').toNat + 1) := lt_pow_bucketIdx_succ hε (by omega)
        _ = (1 + ε) ^ (iStar.1 + 1) := by rw [hx'_idx]
    rw [hmStar_eq,
      isSignedApprox_iff_of_neg (neg_lt_zero.mpr (by positivity : (0 : ℝ) < (mStar : ℝ)))]
    constructor
    · have : (mStar : ℝ) ≤ (1 + ε) * (mStar : ℝ) := by
        have := mul_nonneg (le_of_lt hε) (Nat.cast_nonneg (α := ℝ) mStar)
        linarith
      linarith
    · have hmul : (1 - ε) * (mStar : ℝ) ≤ (1 + ε) ^ iStar.1 := by
        have hstep : (mStar : ℝ) < (1 + ε) * (1 + ε) ^ iStar.1 := by
          simpa [pow_succ, mul_comm] using hmStar_lt_pow
        by_cases hε1 : ε ≤ 1
        · have hsq : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith [sq_nonneg ε]
          have hpow_nn : (0 : ℝ) ≤ (1 + ε) ^ iStar.1 := pow_nonneg (by linarith) _
          calc (1 - ε) * (mStar : ℝ)
              ≤ (1 - ε) * ((1 + ε) * (1 + ε) ^ iStar.1) :=
                mul_le_mul_of_nonneg_left (le_of_lt hstep) (by linarith)
            _ = ((1 - ε) * (1 + ε)) * (1 + ε) ^ iStar.1 := by ring
            _ ≤ 1 * (1 + ε) ^ iStar.1 := mul_le_mul_of_nonneg_right hsq hpow_nn
            _ = (1 + ε) ^ iStar.1 := one_mul _
        · have hneg : (1 - ε) * (mStar : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
          exact hneg.trans (pow_nonneg (by linarith) _)
      linarith

/-- Explicit bit-space bound for `nonemptyBoundedAlg n M ε`. -/
noncomputable def nonemptySpaceBits (n M : ℕ) (ε : ℝ) : ℕ :=
  refinedSpaceBits n M (min ε (1 / 2)) + (numBuckets M ε + 1) * Nat.clog 2 (n + 1)

/-- Explicit per-update operation bound for `nonemptyUpdateBoundedT n M ε`. -/
noncomputable def nonemptyUpdateOps (n M : ℕ) (ε : ℝ) : ℕ :=
  refinedUpdateOps n M (min ε (1 / 2)) + numBuckets M ε + 1

/-- Explicit bit-space bound (`SpaceLE`) for `nonemptyBoundedAlg n M ε`, holding uniformly
for ALL stream lengths `m`. -/
theorem nonemptyBoundedAlg_spaceLE {n M m : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (nonemptyBoundedAlg n M ε).SpaceLE m (nonemptySpaceBits n M ε) := by
  classical
  set ε_eff : ℝ := min ε (1 / 2)
  have hε0 : 0 < ε_eff := lt_min hε (by norm_num)
  have hε1 : ε_eff < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let B' := refinedValueBound n M ε_eff
  let E : Finset (SHInstance KadaneState) :=
    (kadaneStateBox B' ×ˢ (Finset.univ : Finset (Fin (n + 1)))).image fun p ↦ ⟨p.1, p.2.1⟩
  have hE_card : E.card ≤ 2 ^ (2 * Nat.clog 2 (B' + 1) + Nat.clog 2 (n + 1)) := by
    have h1 : E.card ≤ (kadaneStateBox B').card * (n + 1) := by
      calc E.card
          ≤ (kadaneStateBox B' ×ˢ (Finset.univ : Finset (Fin (n + 1)))).card := Finset.card_image_le
        _ = (kadaneStateBox B').card * (n + 1) := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have h2 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    calc E.card
        ≤ (kadaneStateBox B').card * (n + 1) := h1
      _ ≤ 2 ^ (2 * Nat.clog 2 (B' + 1)) * 2 ^ Nat.clog 2 (n + 1) :=
          Nat.mul_le_mul (card_kadaneStateBox_le B') h2
      _ = 2 ^ (2 * Nat.clog 2 (B' + 1) + Nat.clog 2 (n + 1)) := (pow_add 2 _ _).symm
  obtain ⟨S_ref, hS_ref_mem, hS_ref_card⟩ :=
    exists_finset_lists_card_le E hE_card (refinedMaxInstances n M ε_eff)
  let S_full : Finset (NonemptyState M ε) :=
    (S_ref ×ˢ ((Finset.univ : Finset (Fin (n + 1))) ×ˢ
      (Finset.univ : Finset (Fin (numBuckets M ε) → Fin (n + 1))))).image
      fun p ↦ ⟨p.1, p.2.1.1, fun i ↦ (p.2.2 i).1⟩
  have hS_full_card : S_full.card ≤ 2 ^ (nonemptySpaceBits n M ε) := by
    have h1 : S_full.card ≤ S_ref.card * ((n + 1) * (n + 1) ^ numBuckets M ε) := by
      calc S_full.card
          ≤ (S_ref ×ˢ ((Finset.univ : Finset (Fin (n + 1))) ×ˢ
              (Finset.univ : Finset (Fin (numBuckets M ε) → Fin (n + 1))))).card :=
            Finset.card_image_le
        _ = S_ref.card * ((n + 1) * (n + 1) ^ numBuckets M ε) := by
            rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
              Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hclog : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    have hpow : (n + 1) * (n + 1) ^ numBuckets M ε ≤
        2 ^ ((numBuckets M ε + 1) * Nat.clog 2 (n + 1)) := by
      calc (n + 1) * (n + 1) ^ numBuckets M ε
          = (n + 1) ^ (numBuckets M ε + 1) := by rw [pow_succ, mul_comm]
        _ ≤ (2 ^ Nat.clog 2 (n + 1)) ^ (numBuckets M ε + 1) := Nat.pow_le_pow_left hclog _
        _ = 2 ^ ((numBuckets M ε + 1) * Nat.clog 2 (n + 1)) := by rw [← pow_mul, mul_comm]
    calc S_full.card
        ≤ S_ref.card * ((n + 1) * (n + 1) ^ numBuckets M ε) := h1
      _ ≤ 2 ^ (refinedSpaceBits n M ε_eff) *
            2 ^ ((numBuckets M ε + 1) * Nat.clog 2 (n + 1)) :=
          Nat.mul_le_mul hS_ref_card hpow
      _ = 2 ^ (nonemptySpaceBits n M ε) := (pow_add 2 _ _).symm
  refine Cslib.Streaming.Algorithm.spaceLE_of_subset_finset (T := S_full) ?_ hS_full_card
  rintro _ ⟨s, _, rfl⟩
  obtain ⟨href, hnn, hb⟩ := nonemptyBoundedAlg_state_eq n M ε s
  obtain ⟨hlen, hinsts⟩ := refinedSHBoundedAlg_state_bounds hn hε0 hε1 s
  have href_mem : ((nonemptyBoundedAlg n M ε).state s).refined ∈ S_ref := by
    rw [href]
    refine hS_ref_mem _ hlen fun inst hinst ↦ ?_
    obtain ⟨hage, hsuf, hmss⟩ := hinsts inst hinst
    refine Finset.mem_image.mpr ⟨(inst.state, ⟨inst.age, Nat.lt_succ_of_le hage⟩),
      Finset.mem_product.mpr ⟨mem_kadaneStateBox hsuf hmss, Finset.mem_univ _⟩, ?_⟩
    ext <;> rfl
  have hnn_le : ((nonemptyBoundedAlg n M ε).state s).lastNonnegAge ≤ n := by
    rw [hnn]; exact ageTrack_le n _ _
  have hb_le : ∀ i : Fin (numBuckets M ε),
      ((nonemptyBoundedAlg n M ε).state s).bucketAges i ≤ n := fun i ↦ by
    rw [hb i]; exact ageTrack_le n _ _
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨(((nonemptyBoundedAlg n M ε).state s).refined,
      (⟨((nonemptyBoundedAlg n M ε).state s).lastNonnegAge, Nat.lt_succ_of_le hnn_le⟩,
       fun i ↦ ⟨((nonemptyBoundedAlg n M ε).state s).bucketAges i, Nat.lt_succ_of_le (hb_le i)⟩)),
     Finset.mem_product.mpr
       ⟨href_mem, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
     ?_⟩)
  ext <;> rfl

/-- **Section 4.5 Main Result (`sec:nonempty`)**:
for any `ε > 0` and polynomially bounded integer inputs `M(n) ≤ C * n ^ d`, the combined
algorithm `nonemptyBoundedAlg n (M n) ε` maintains a signed `(1 ± ε)`-approximation
(`IsSignedApprox ε`) of the nonempty maximum subarray sum `f̃(W_t)` over all nonempty streams,
using `O(ε⁻¹ (log n)^2)` bits of space (`SpaceLE`, uniformly over all stream lengths `m`) and
`O(ε⁻¹ log n)` operations per update (`TimeM ℕ`). -/
theorem nonempty_main_theorem {ε : ℝ} (hε : 0 < ε)
    {C d : ℕ} (hC : 1 ≤ C) (M : ℕ → ℕ) (hM : ∀ n, M n ≤ C * n ^ d) :
    (∀ n : ℕ, 1 ≤ n →
      let alg := nonemptyBoundedAlg n (M n) ε
      (∀ s : List (Set.Icc (-(M n : ℤ)) (M n)), s ≠ [] →
        IsSignedApprox ε
          (nonemptyMaxSubarraySum (activeWindow n (s.map Subtype.val)) : ℝ) (alg.run s)) ∧
      (∀ m : ℕ, alg.SpaceLE m (nonemptySpaceBits n (M n) ε)) ∧
      (∀ s : List (Set.Icc (-(M n : ℤ)) (M n)), ∀ x : Set.Icc (-(M n : ℤ)) (M n),
        (nonemptyUpdateBoundedT n (M n) ε (alg.state s) x).ret = alg.state (s ++ [x]) ∧
        (nonemptyUpdateBoundedT n (M n) ε (alg.state s) x).time ≤ nonemptyUpdateOps n (M n) ε)) ∧
    ((fun n : ℕ ↦ (nonemptySpaceBits n (M n) ε : ℝ)) =O[atTop]
      fun n : ℕ ↦ ε⁻¹ * (Real.log (n : ℝ)) ^ 2) ∧
    ((fun n : ℕ ↦ (nonemptyUpdateOps n (M n) ε : ℝ)) =O[atTop]
      fun n : ℕ ↦ ε⁻¹ * Real.log (n : ℝ)) := by
  set ε_eff : ℝ := min ε (1 / 2)
  have hε0 : 0 < ε_eff := lt_min hε (by norm_num)
  have hε1 : ε_eff < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hmain := main_theorem hε hC M hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbuckets_O :
      (fun n : ℕ ↦ (numBuckets (M n) ε : ℝ)) =O[atTop] fun n : ℕ ↦ ε⁻¹ * Real.log (n : ℝ) := by
    have hK : 1 ≤ (1 : ℝ) := le_rfl
    set D : ℝ := Real.log ((C : ℝ) + 1) / Real.log 2 + 2 * d + 1
    have hD_nn : 0 ≤ D := by
      have hC1 : (1 : ℝ) ≤ (C : ℝ) + 1 := by
        have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
        linarith
      have := Real.log_nonneg hC1
      positivity
    rw [Asymptotics.isBigO_iff]
    refine ⟨ε / Real.log 2 + (ε + 1) * D, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_n : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlog_n_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlog_n
    have hRHS_nn : 0 ≤ ε⁻¹ * Real.log (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hRHS_nn]
    have hnb := numBuckets_le (M n) hε
    have hM_le : (M n : ℝ) ≤ (Nat.ceil ((1 : ℝ) * ((C * (n + 1) ^ d : ℕ) : ℝ)) : ℝ) := by
      have h1 : M n ≤ C * (n + 1) ^ d :=
        (hM n).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.le_succ n) d))
      have h2 : ((C * (n + 1) ^ d : ℕ) : ℝ) ≤
          (Nat.ceil ((1 : ℝ) * ((C * (n + 1) ^ d : ℕ) : ℝ)) : ℝ) := by
        simpa [one_mul] using Nat.le_ceil ((C * (n + 1) ^ d : ℕ) : ℝ)
      exact (Nat.cast_le.mpr h1).trans h2
    have hlog_M : Real.log (max 1 (M n : ℝ)) ≤ D * Real.log (n : ℝ) := by
      calc Real.log (max 1 (M n : ℝ))
          ≤ Real.log (max 1 ((Nat.ceil ((1 : ℝ) * ((C * (n + 1) ^ d : ℕ) : ℝ)) : ℕ) : ℝ)) :=
            Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
              (max_le (le_max_left _ _) (hM_le.trans (le_max_right _ _)))
        _ ≤ D * Real.log (n : ℝ) := by
            simpa [D, one_mul] using real_log_poly_le (d := d) hC hK hn
    have h1_le : (1 : ℝ) ≤ (ε / Real.log 2) * (ε⁻¹ * Real.log (n : ℝ)) := by
      have hdiv : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlog_n
      have heq : (ε / Real.log 2) * (ε⁻¹ * Real.log (n : ℝ)) = Real.log (n : ℝ) / Real.log 2 := by
        have hne : ε ≠ 0 := ne_of_gt hε
        field_simp [hne]
      linarith
    have hmul : (1 + ε⁻¹) * Real.log (max 1 (M n : ℝ)) ≤
        ((ε + 1) * D) * (ε⁻¹ * Real.log (n : ℝ)) := by
      have heq : ((ε + 1) * D) * (ε⁻¹ * Real.log (n : ℝ)) =
          (1 + ε⁻¹) * (D * Real.log (n : ℝ)) := by
        have hne : ε ≠ 0 := ne_of_gt hε
        field_simp [hne]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hlog_M (by positivity)
    linarith
  have hclog_O :
      (fun n : ℕ ↦ (Nat.clog 2 (n + 1) : ℝ)) =O[atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨3 / Real.log 2, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_n : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlog_n_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlog_n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (le_of_lt hlog_n_pos)]
    have h1 := clog_two_le_real_log (m := n + 1) (by omega)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; nlinarith
    have h2 : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      calc Real.log ((n + 1 : ℕ) : ℝ)
          ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hn1
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have h3 : Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h2 (le_of_lt hlog2)
    have h4 : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (n : ℝ) := by
      rw [div_mul_eq_mul_div, one_mul, one_le_div hlog2]; exact hlog_n
    linarith [show (3 / Real.log 2) * Real.log (n : ℝ) =
      (1 / Real.log 2) * Real.log (n : ℝ) + (2 / Real.log 2) * Real.log (n : ℝ) by ring]
  have h1_O : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] fun n : ℕ ↦ ε⁻¹ * Real.log (n : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨ε / Real.log 2, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_n : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlog_n_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlog_n
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (by positivity)]
    have hdiv : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlog_n
    have heq : (ε / Real.log 2) * (ε⁻¹ * Real.log (n : ℝ)) = Real.log (n : ℝ) / Real.log 2 := by
      have hne : ε ≠ 0 := ne_of_gt hε
      field_simp [hne]
    linarith
  have href_lem := refinedSH_lemma hε0 hε1 hC M hM
  have href_space_O :
      (fun n : ℕ ↦ (refinedSpaceBits n (M n) ε_eff : ℝ)) =O[atTop]
        fun n : ℕ ↦ ε⁻¹ * (Real.log (n : ℝ)) ^ 2 := by
    have hscale : (fun n : ℕ ↦ ε_eff⁻¹ * (Real.log (n : ℝ)) ^ 2) =O[atTop]
        fun n : ℕ ↦ ε⁻¹ * (Real.log (n : ℝ)) ^ 2 := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨ε_eff⁻¹ * ε, ?_⟩
      filter_upwards [eventually_ge_atTop 2] with n _
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have heq : (ε_eff⁻¹ * ε) * (ε⁻¹ * (Real.log (n : ℝ)) ^ 2) =
          ε_eff⁻¹ * (Real.log (n : ℝ)) ^ 2 := by
        rw [mul_assoc, ← mul_assoc ε, mul_inv_cancel₀ (ne_of_gt hε), one_mul]
      rw [heq]
    exact href_lem.2.1.trans hscale
  have href_time_O :
      (fun n : ℕ ↦ (refinedUpdateOps n (M n) ε_eff : ℝ)) =O[atTop]
        fun n : ℕ ↦ ε⁻¹ * Real.log (n : ℝ) := by
    have hscale : (fun n : ℕ ↦ ε_eff⁻¹ * Real.log (n : ℝ)) =O[atTop]
        fun n : ℕ ↦ ε⁻¹ * Real.log (n : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨ε_eff⁻¹ * ε, ?_⟩
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hlog_n : 0 ≤ Real.log (n : ℝ) :=
        le_trans (le_of_lt hlog2) (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have heq : (ε_eff⁻¹ * ε) * (ε⁻¹ * Real.log (n : ℝ)) =
          ε_eff⁻¹ * Real.log (n : ℝ) := by
        rw [mul_assoc, ← mul_assoc ε, mul_inv_cancel₀ (ne_of_gt hε), one_mul]
      rw [heq]
    exact href_lem.2.2.trans hscale
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    refine ⟨fun s hs ↦ nonemptyBoundedAlg_approx hn hε hs,
      fun m ↦ nonemptyBoundedAlg_spaceLE hn hε, ?_⟩
    intro s x
    have hret : (nonemptyUpdateBoundedT n (M n) ε
        ((nonemptyBoundedAlg n (M n) ε).state s) x).ret =
        (nonemptyBoundedAlg n (M n) ε).state (s ++ [x]) := by
      rw [nonemptyUpdateBoundedT_ret, Cslib.Streaming.Algorithm.state_append]
      rfl
    have hlen : (((nonemptyBoundedAlg n (M n) ε).state s).refined).length ≤
        refinedMaxInstances n (M n) ε_eff := by
      rw [(nonemptyBoundedAlg_state_eq n (M n) ε s).1]
      exact (refinedSHBoundedAlg_state_bounds hn hε0 hε1 s).1
    have ht := nonemptyUpdateBoundedT_time_le n (M n) ε
      ((nonemptyBoundedAlg n (M n) ε).state s) x
    dsimp only [ε_eff] at hlen
    have hops := refinedUpdateOps_ge hlen
    exact ⟨hret, ht.trans (by unfold nonemptyUpdateOps; omega)⟩
  · have hbuck_prod :
        (fun n : ℕ ↦ ((numBuckets (M n) ε : ℝ) + 1) * (Nat.clog 2 (n + 1) : ℝ)) =O[atTop]
          fun n : ℕ ↦ ε⁻¹ * (Real.log (n : ℝ)) ^ 2 := by
      have hmul := (hbuckets_O.add h1_O).mul hclog_O
      simpa [sq, mul_assoc] using hmul
    have hsum := href_space_O.add hbuck_prod
    dsimp only [ε_eff] at hsum
    simpa only [nonemptySpaceBits, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hsum
  · have hsum := (href_time_O.add hbuckets_O).add h1_O
    dsimp only [ε_eff] at hsum
    simpa only [nonemptyUpdateOps, Nat.cast_add, Nat.cast_one] using hsum

/-! ### Joint Non-Vacuity Witnesses on Intended-Domain Objects -/

/-- Joint non-vacuity witness for the core definitions, smoothness, weak additivity,
Kadane's algorithm, Basic Decomposition, and Theorem 1.1 (`main_theorem`) on a non-degenerate
mixed-sign stream with `n = 4`, `M(n) = n^2`, `ε = 1 / 4`. -/
theorem nonVacuity_main_witness :
    let W : List ℤ := [-3, 5, -2, 4]
    maxSubarraySum W = 7 ∧
    maxPrefixSum W = 4 ∧
    maxSuffixSum W = 7 ∧
    nonemptyMaxSubarraySum [-5, -2, -8, -3] = -2 ∧
    IsSmooth (2 / 3) (1 / 2) maxSubarraySum ∧
    IsAdditive 4 4 (fun A : List Bool ↦ A.count true) ∧
    IsDecreasingSmooth (1 / 2) (1 / 2) listMin ∧
    (∃ spaceBits updateOps : ℕ → ℕ,
      (∀ n : ℕ, 1 ≤ n →
        let alg := refinedSHBoundedAlg n (n ^ 2) (min (1 / 4 : ℝ) (1 / 2))
        (∀ s : List (Set.Icc (-(n ^ 2 : ℤ)) (n ^ 2)),
          IsApprox (1 / 4 : ℝ) (maxSubarraySum (activeWindow n (s.map Subtype.val))) (alg.run s)) ∧
        (∀ m : ℕ, alg.SpaceLE m (spaceBits n)) ∧
        (∀ s : List (Set.Icc (-(n ^ 2 : ℤ)) (n ^ 2)), ∀ x : Set.Icc (-(n ^ 2 : ℤ)) (n ^ 2),
          (refinedUpdateBoundedT n (n ^ 2) (min (1 / 4 : ℝ) (1 / 2)) (alg.state s) x).time ≤
            updateOps n))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, countOnes_isAdditive 4,
    listMin_isDecreasingSmooth (by norm_num) le_rfl, ?_⟩
  · have h := kadaneAlg_run [-3, 5, -2, 4]
    rw [← h]
    decide
  · apply le_antisymm
    · rw [maxPrefixSum_le_iff]
      intro j hj
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j <;> decide
    · simpa using prefix_sum_toNat_le_maxPrefixSum [-3, 5, -2, 4] (j := 4) (by simp)
  · have h := congrArg KadaneState.suf (kadaneAlg_state [-3, 5, -2, 4])
    dsimp only at h
    rw [← h]
    decide
  · have hneg : ∀ x ∈ ([-5, -2, -8, -3] : List ℤ), x < 0 := by decide
    obtain ⟨⟨x, hx, heq⟩, hge⟩ :=
      nonemptyMaxSubarraySum_eq_max_of_all_neg (by decide : ([-5, -2, -8, -3] : List ℤ) ≠ []) hneg
    have hle : nonemptyMaxSubarraySum [-5, -2, -8, -3] ≤ -2 := by
      rw [heq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
    have hge2 : (-2 : ℤ) ≤ nonemptyMaxSubarraySum [-5, -2, -8, -3] := hge (-2) (by simp)
    omega
  · have h := maxSubarraySum_isSmooth (β := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have heq : (1 : ℝ) / (2 - 1 / 2) = 2 / 3 := by norm_num
    rwa [heq] at h
  · obtain ⟨spaceBits, updateOps, hmain, _, _⟩ :=
      main_theorem (ε := (1 / 4 : ℝ)) (by norm_num) (C := 1) (d := 2) le_rfl
        (fun n ↦ n ^ 2) (fun n ↦ by simp)
    exact ⟨spaceBits, updateOps,
      fun n hn ↦ ⟨(hmain n hn).1, (hmain n hn).2.1, fun s x ↦ ((hmain n hn).2.2 s x).2⟩⟩

/-- Joint non-vacuity witness for Section 4.5 (`nonempty_main_theorem`) on an all-negative
window stream with `n = 4`, `M(n) = n^2`, `ε = 1 / 2`. -/
theorem nonVacuity_nonempty_witness :
    let s : List (Set.Icc (-(16 : ℤ)) (16 : ℤ)) :=
      [⟨-5, by omega, by omega⟩, ⟨-2, by omega, by omega⟩,
       ⟨-8, by omega, by omega⟩, ⟨-3, by omega, by omega⟩]
    IsSignedApprox (1 / 2 : ℝ)
      (nonemptyMaxSubarraySum (activeWindow 4 (s.map Subtype.val)) : ℝ)
      ((nonemptyBoundedAlg 4 16 (1 / 2)).run s) ∧
    (nonemptyBoundedAlg 4 16 (1 / 2)).SpaceLE 100 (nonemptySpaceBits 4 16 (1 / 2)) := by
  refine ⟨nonemptyBoundedAlg_approx (by omega) (by norm_num) (by simp),
    nonemptyBoundedAlg_spaceLE (by omega) (by norm_num)⟩

end Papers.arxiv_2604_23168
