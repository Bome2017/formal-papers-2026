module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hriday Jain, Ketan Sabale, Aditya Shastri,
   Hiren Kumar Thakkar, Ashutosh Londhe, "zSort: Stable Distribution Sort using Z-Score
   Partitioning", arXiv:2605.14419, https://arxiv.org/abs/2605.14419. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_14419.Algorithm

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Analysis of zSort: Best-Case Proofs and Worst-Case Refutations

Formalization of Section 3.1 ("Complexity Analysis", `main.tex:261–281`) of `arXiv:2605.14419`,
separating the valid balanced ("Best Case") analysis from the false worst-case depth, total-cost,
and general-`β` claims (`main.tex:262–273`), which are formally disproved under standard Lean
axioms on both the actual exact-mean `zSort` algorithm and the paper's skewed recurrence.

## Main definitions

* `balancedRecurrence`: exact cost of the balanced fixed-branching recurrence
  `T(n) = k * T(n / k) + c * n` (`main.tex:275–280`).
* `uniformGrid`: contiguous integer progression `[a, a + 1, ..., a + m - 1]` realizing the
  best-case regime on actual `zSortDefault`.
* `geomList`, `nonMonotoneGeomList`: explicit integer geometric family `[1, B, ..., B^(m-1)]`
  and its non-monotone permutation `[B, 1, B^2, ..., B^(m-1)]`.

## Main results

* `balancedRecurrence_pow`, `best_case_sqrt_depth_and_cost`, `balanced_beta_depth_iff`:
  verified Best-Case recurrence proofs (`d = log_{√n} n = 2`, `T(n) = 2 * c * n`, and balanced
  general-`β` depth `⌈1 / β⌉`, `main.tex:270–281`).
* `zSortDefault_uniformGrid_best_case`: for every `n ≥ 100`, actual `zSortDefault` on
  `uniformGrid 0 n` terminates with `zSortDepthDefault ≤ 2` and `zSortWorkDefault ≤ 2 * n`.
* `zSortDepth_geomList`, `zSortWork_geomList`: exact depth `n - threshold` and quadratic work
  `(n - threshold) * (n + threshold + 1) / 2` on `geomList B n`.
* `refute_worst_case_depth_le_three`, `refute_worst_case_level2_sqrt_bound`,
  `refute_worst_case_constant_depth`, `refute_worst_case_linear_work`,
  `refute_general_beta_bound`, `refute_skewed_recurrence_linear_bound`: Case-2 disproofs of the
  worst-case `d ≤ 3`, level-2 `≤ √n`, `T(n) ≤ 3 c n = Θ(n)`, and general-`β` `O(1 / β)` claims
  (`main.tex:262–273`).
* `nonvacuity_standing_hypotheses`: unconditional joint non-vacuity witness on intended-domain
  inputs.
-/

public section

namespace Papers.arxiv_2605_14419

section BestCaseRecurrence

/-- Exact cost of the balanced fixed-branching recurrence `T(n) = k * T(n / k) + c * n`
with base case `T(n) = 0` for `n ≤ 1` (`main.tex:275–280`). -/
def balancedRecurrence (k : ℕ) (hk : 2 ≤ k) (c : ℝ) (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else (k : ℝ) * balancedRecurrence k hk c (n / k) + c * (n : ℝ)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- Closed form on powers `n = k ^ d`: `T(k ^ d) = d * c * k ^ d`. -/
theorem balancedRecurrence_pow (k : ℕ) (hk : 2 ≤ k) (c : ℝ) (d : ℕ) :
    balancedRecurrence k hk c (k ^ d) = (d : ℝ) * c * ((k ^ d : ℕ) : ℝ) := by
  induction d with
  | zero =>
    rw [pow_zero, balancedRecurrence]
    simp
  | succ d ih =>
    have hgt : 1 < k ^ (d + 1) := by
      have h1 : 1 ≤ k ^ d := Nat.one_le_pow d k (by omega)
      calc
        1 < k := by omega
        _ = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * k ^ d := Nat.mul_le_mul_left k h1
        _ = k ^ (d + 1) := by rw [pow_succ']
    have hdiv : k ^ (d + 1) / k = k ^ d := by
      rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
    rw [balancedRecurrence, ite_eq_right (not_le_of_gt hgt), hdiv, ih]
    push_cast
    ring

/-- Best-Case analysis for `k = √n` (`main.tex:274–281`): for `n = k ^ 2` with `k ≥ 2`,
the balanced depth is `log_{√n}(n) = 2` and the total cost is `2 * c * n` (`2 * n` for `c = 1`). -/
theorem best_case_sqrt_depth_and_cost {k : ℕ} (hk : 2 ≤ k) (c : ℝ) :
    let n := k ^ 2
    Real.log (n : ℝ) / Real.log (Real.sqrt (n : ℝ)) = 2 ∧
      balancedRecurrence k hk c n = 2 * c * (n : ℝ) := by
  intro n
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt
  have hlog_ne : Real.log (k : ℝ) ≠ 0 := ne_of_gt hlog_pos
  have hsqrt : Real.sqrt (n : ℝ) = (k : ℝ) := by
    have hn : (n : ℝ) = (k : ℝ) ^ 2 := by push_cast [n]; ring
    rw [hn, Real.sqrt_sq (by linarith)]
  have hlogn : Real.log (n : ℝ) = 2 * Real.log (k : ℝ) := by
    have hn : (n : ℝ) = (k : ℝ) ^ 2 := by push_cast [n]; ring
    rw [hn, Real.log_pow]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hsqrt, hlogn]
    field_simp [hlog_ne]
  · simpa [n] using balancedRecurrence_pow k hk c 2

/-- Balanced general-`β` depth characterization (the balanced algebra of `main.tex:270–273`):
for `1 < n` and `0 < β < 1`, shrinking by factor `k = n ^ β` per level yields size
`n / (n ^ β) ^ j = n ^ (1 - j * β)`, which is `≤ 1` if and only if `1 / β ≤ j`. -/
theorem balanced_beta_depth_iff {n β : ℝ} (hn : 1 < n) (hβ : 0 < β) (j : ℕ) :
    n / (n ^ β) ^ j = n ^ (1 - (j : ℝ) * β) ∧
      (n / (n ^ β) ^ j ≤ 1 ↔ (1 : ℝ) / β ≤ (j : ℝ)) := by
  have hn_pos : 0 < n := by linarith
  have hpow : (n ^ β) ^ j = n ^ ((j : ℝ) * β) := by
    rw [← Real.rpow_natCast (n ^ β) j, ← Real.rpow_mul hn_pos.le, mul_comm]
  have hdiv : n / (n ^ β) ^ j = n ^ (1 - (j : ℝ) * β) := by
    rw [hpow, Real.rpow_sub hn_pos, Real.rpow_one]
  refine ⟨hdiv, ?_⟩
  rw [hdiv]
  have h1 : n ^ (1 - (j : ℝ) * β) ≤ 1 ↔ 1 - (j : ℝ) * β ≤ 0 := by
    have h0 : n ^ (1 - (j : ℝ) * β) ≤ n ^ (0 : ℝ) ↔ 1 - (j : ℝ) * β ≤ 0 :=
      Real.rpow_le_rpow_left_iff hn
    rwa [Real.rpow_zero] at h0
  rw [h1]
  constructor
  · intro hle
    rw [div_le_iff₀ hβ]
    linarith
  · intro hge
    rw [div_le_iff₀ hβ] at hge
    linarith

end BestCaseRecurrence

section UniformGridBestCase

/-- Contiguous integer progression `[a, a + 1, ..., a + m - 1]` as real keys. -/
def uniformGrid (a m : ℕ) : List ℝ :=
  (List.range m).map fun i => ((a + i : ℕ) : ℝ)

/-- Length of `uniformGrid a m`. -/
theorem uniformGrid_length (a m : ℕ) : (uniformGrid a m).length = m := by
  simp only [uniformGrid, List.length_map, List.length_range]

/-- Minimum element of a nonempty `uniformGrid a m` is `a`. -/
theorem zMin_uniformGrid (a : ℕ) {m : ℕ} (hm : 0 < m) :
    zMin id (uniformGrid a m) = (a : ℝ) := by
  have hne : uniformGrid a m ≠ [] :=
    List.ne_nil_of_length_pos (by rw [uniformGrid_length]; exact hm)
  apply le_antisymm
  · have hmem : (a : ℝ) ∈ uniformGrid a m := by
      simp only [uniformGrid, List.mem_map, List.mem_range]
      exact ⟨0, hm, by simp⟩
    exact zMin_le id hmem
  · rw [le_zMin_iff id hne]
    intro x hx
    simp only [uniformGrid, List.mem_map, List.mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    simp only [id_eq, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) i]

/-- Maximum element of a nonempty `uniformGrid a m` is `a + m - 1`. -/
theorem zMax_uniformGrid (a : ℕ) {m : ℕ} (hm : 0 < m) :
    zMax id (uniformGrid a m) = ((a + m - 1 : ℕ) : ℝ) := by
  have hne : uniformGrid a m ≠ [] :=
    List.ne_nil_of_length_pos (by rw [uniformGrid_length]; exact hm)
  apply le_antisymm
  · rw [zMax_le_iff id hne]
    intro x hx
    simp only [uniformGrid, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [id_eq]
    exact_mod_cast (by omega : a + i ≤ a + m - 1)
  · have hmem : ((a + m - 1 : ℕ) : ℝ) ∈ uniformGrid a m := by
      simp only [uniformGrid, List.mem_map, List.mem_range]
      exact ⟨m - 1, by omega, by congr 1; omega⟩
    exact le_zMax id hmem

private lemma zMean_map_eq {α β : Type*} (f : α → β) (key : β → ℝ) (l : List α) :
    zMean key (l.map f) = zMean (key ∘ f) l := by
  have hsum : ((l.map f).map key).sum = (l.map (key ∘ f)).sum := by
    rw [List.map_map]
  have h1 := zMean_eq_of_sum_eq key hsum
  have h2 := zMean_eq_of_sum_eq (key ∘ f) (rfl : (l.map (key ∘ f)).sum = (l.map (key ∘ f)).sum)
  rw [h1, h2, List.length_map]

private lemma zVar_map_eq {α β : Type*} (f : α → β) (key : β → ℝ) (l : List α) :
    zVar key (l.map f) = zVar (key ∘ f) l := by
  have hsum :
      ((l.map f).map fun b => (key b - zMean key (l.map f)) ^ 2).sum =
        (l.map fun a => ((key ∘ f) a - zMean (key ∘ f) l) ^ 2).sum := by
    rw [zMean_map_eq, List.map_map]
    rfl
  have h1 := zVar_eq_of_sum_sq_eq key hsum
  have h2 := zVar_eq_of_sum_sq_eq (key ∘ f)
    (rfl : (l.map fun a => ((key ∘ f) a - zMean (key ∘ f) l) ^ 2).sum = _)
  rw [h1, h2, List.length_map]

/-- Exact variance `(m ^ 2 - 1) / 12` of `uniformGrid a m`. -/
theorem zVar_uniformGrid (a : ℕ) {m : ℕ} (hm : 0 < m) :
    zVar id (uniformGrid a m) = ((m : ℝ) ^ 2 - 1) / 12 := by
  unfold uniformGrid
  rw [zVar_map_eq]
  have hfn : (id ∘ fun i : ℕ => ((a + i : ℕ) : ℝ)) = fun i : ℕ => (i : ℝ) + (a : ℝ) := by
    funext i
    simp only [Function.comp_apply, id_eq, Nat.cast_add]
    ring
  rw [hfn]
  have hne : List.range m ≠ [] := List.ne_nil_of_length_pos (by simpa using hm)
  rw [zVar_add_const (fun i : ℕ => (i : ℝ)) hne (a : ℝ)]
  exact zVar_range_cast hm

private lemma filter_mono_range (m : ℕ) (f : ℕ → ℕ) (hf : Monotone f) (j : ℕ) :
    ∃ s len : ℕ, s + len ≤ m ∧
      (List.range m).filter (fun i => decide (f i = j)) =
        (List.range len).map (fun t => s + t) := by
  by_cases hemp : (List.range m).filter (fun i => decide (f i = j)) = []
  · exact ⟨0, 0, Nat.zero_le m, by simp [hemp]⟩
  · have hmem_ex : ∃ i < m, f i = j := by
      rcases List.exists_mem_of_ne_nil _ hemp with ⟨i, hi⟩
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
      exact ⟨i, hi.1, hi.2⟩
    classical
    let s := Nat.find hmem_ex
    have hs_spec : s < m ∧ f s = j := Nat.find_spec hmem_ex
    have hs_min : ∀ i < s, f i ≠ j := fun i hi => by
      have hnot := Nat.find_min hmem_ex hi
      intro hfj
      exact hnot ⟨hi.trans hs_spec.1, hfj⟩
    let S := (Finset.range m).filter fun i => f i = j
    have hSne : S.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_spec.1, hs_spec.2⟩⟩
    let t := S.max' hSne
    have ht_mem : t < m ∧ f t = j := by
      have h := Finset.mem_filter.mp (Finset.max'_mem S hSne)
      exact ⟨Finset.mem_range.mp h.1, h.2⟩
    have hst : s ≤ t := Finset.le_max' S s
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_spec.1, hs_spec.2⟩)
    have hinterval : ∀ i, i < m → (f i = j ↔ s ≤ i ∧ i ≤ t) := by
      intro i him
      constructor
      · intro hfi
        refine ⟨?_, Finset.le_max' S i
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hfi⟩)⟩
        by_contra hlt
        push Not at hlt
        exact hs_min i hlt hfi
      · rintro ⟨hsi, hit⟩
        exact le_antisymm (ht_mem.2 ▸ hf hit) (hs_spec.2 ▸ hf hsi)
    refine ⟨s, t + 1 - s, by omega, ?_⟩
    have hstep : ∀ n : ℕ, n ≤ m →
        (List.range n).filter (fun i => decide (f i = j)) =
          if n ≤ s then []
          else (List.range (min n (t + 1) - s)).map (fun r => s + r) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.filter_append, ih (by omega)]
        simp only [List.filter_cons, List.filter_nil]
        have hfn_iff := hinterval n (by omega)
        by_cases hns : n < s
        · have hnot : ¬ (f n = j) := fun h => by have := hfn_iff.mp h; omega
          have hle1 : n ≤ s := by omega
          have hle2 : n + 1 ≤ s := by omega
          simp [hnot, hle1, hle2]
        · push Not at hns
          by_cases hnt : n ≤ t
          · have hfn_eq : f n = j := hfn_iff.mpr ⟨hns, hnt⟩
            have hnot_le : ¬ (n + 1 ≤ s) := by omega
            by_cases hns_eq : n = s
            · subst hns_eq
              have hmin : min (s + 1) (t + 1) - s = 1 := by omega
              have hle_s : s ≤ s := le_rfl
              simp only [hle_s, hnot_le, ↓reduceIte, hfn_eq, decide_true, hmin,
                List.nil_append, List.range_one, List.map_cons, List.map_nil, add_zero]
            · have hnot_le' : ¬ (n ≤ s) := by omega
              have hmin1 : min n (t + 1) - s = n - s := by omega
              have hmin2 : min (n + 1) (t + 1) - s = (n - s) + 1 := by omega
              simp only [hnot_le', hnot_le, ↓reduceIte, hfn_eq, decide_true, hmin1, hmin2,
                List.range_succ, List.map_append, List.map_cons, List.map_nil]
              congr 2
              omega
          · push Not at hnt
            have hnot : ¬ (f n = j) := fun h => by have := hfn_iff.mp h; omega
            have hnot_le1 : ¬ (n ≤ s) := by omega
            have hnot_le2 : ¬ (n + 1 ≤ s) := by omega
            have hmin : min (n + 1) (t + 1) = min n (t + 1) := by omega
            simp [hnot, hnot_le1, hnot_le2, hmin]
    have hfinal := hstep m le_rfl
    have hnot_le : ¬ (m ≤ s) := by omega
    have hmin : min m (t + 1) - s = t + 1 - s := by omega
    simpa only [hnot_le, ↓reduceIte, hmin] using hfinal

/-- Every cluster of a `uniformGrid a m` (with `2 ≤ m`, `0 < scale`) is again a `uniformGrid`. -/
theorem cluster_uniformGrid_eq (a : ℕ) {m : ℕ} (hm : 2 ≤ m) (k : ℕ) {scale : ℝ}
    (hscale : 0 < scale) (j : ℕ) :
    ∃ a' m' : ℕ, cluster id k scale (uniformGrid a m) j = uniformGrid a' m' := by
  have hm_pos : 0 < m := by omega
  have hvar_pos : 0 < zVar id (uniformGrid a m) := by
    rw [zVar_uniformGrid a hm_pos]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hσ_pos : 0 < zStd id (uniformGrid a m) := by
    have hsq := zStd_sq id (uniformGrid a m)
    have hnn := zStd_nonneg id (uniformGrid a m)
    nlinarith
  let f : ℕ → ℕ := fun i => zBucket id (uniformGrid a m) k scale ((a + i : ℕ) : ℝ)
  have hf_mono : Monotone f := by
    intro i₁ i₂ hle
    exact zBucket_mono id hσ_pos k hscale (by exact_mod_cast Nat.add_le_add_left hle a)
  obtain ⟨s, len, _, hfilt⟩ := filter_mono_range m f hf_mono j
  refine ⟨a + s, len, ?_⟩
  rw [cluster_eq_filter_of_eqOn id k scale (uniformGrid a m) j
    (fun x => zBucket id (uniformGrid a m) k scale x) (fun _ _ => rfl)]
  unfold uniformGrid
  rw [List.filter_map]
  have hfilt' :
      (List.range m).filter
        (fun i => decide (zBucket id (uniformGrid a m) k scale ((a + i : ℕ) : ℝ) = j)) =
      (List.range len).map (fun t => s + t) := hfilt
  change ((List.range m).filter (fun i =>
      decide (zBucket id (uniformGrid a m) k scale ((a + i : ℕ) : ℝ) = j))).map _ = _
  rw [hfilt', List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply]
  congr 1
  omega

/-- On `uniformGrid a m` with `2 ≤ m`, `10 ≤ k`, `scale = k / 4`, no element is clipped at
`k - 1`, and every cluster has length `len` satisfying `3 * k^2 * (len - 1)^2 ≤ 4 * m^2`. -/
theorem uniformGrid_cluster_length_bound (a : ℕ) {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : 10 ≤ k)
    (j : ℕ) :
    let len := (cluster id k ((k : ℝ) / 4) (uniformGrid a m) j).length
    3 * k ^ 2 * (len - 1) ^ 2 ≤ 4 * m ^ 2 := by
  intro len
  by_cases hlen : len ≤ 1
  · have h0 : len - 1 = 0 := by omega
    rw [h0]
    simp
  · push Not at hlen
    have hm_pos : 0 < m := by omega
    have hne : uniformGrid a m ≠ [] :=
      List.ne_nil_of_length_pos (by rw [uniformGrid_length]; exact hm_pos)
    have hscale : (0 : ℝ) < (k : ℝ) / 4 := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      linarith
    have hvar : zVar id (uniformGrid a m) = ((m : ℝ) ^ 2 - 1) / 12 := zVar_uniformGrid a hm_pos
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hvar_pos : 0 < zVar id (uniformGrid a m) := by rw [hvar]; nlinarith
    have hσ_pos : 0 < zStd id (uniformGrid a m) := by
      have hsq := zStd_sq id (uniformGrid a m)
      have hnn := zStd_nonneg id (uniformGrid a m)
      nlinarith
    have hk10 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    -- Step 1: No element in `uniformGrid a m` is clipped at `k - 1`.
    have hmax_lt :
        zMap id (uniformGrid a m) ((k : ℝ) / 4) (zMax id (uniformGrid a m)) <
          ((k - 1 : ℕ) : ℝ) := by
      have hmax_val : zMax id (uniformGrid a m) - zMin id (uniformGrid a m) = (m : ℝ) - 1 := by
        rw [zMax_uniformGrid a hm_pos, zMin_uniformGrid a hm_pos]
        have hcast : ((a + m - 1 : ℕ) : ℝ) = (a : ℝ) + (m : ℝ) - 1 := by
          have : a + m - 1 + 1 = a + m := by omega
          have h1 : ((a + m - 1 : ℕ) : ℝ) + 1 = (a : ℝ) + (m : ℝ) := by exact_mod_cast this
          linarith
        linarith
      rw [zMap_eq_sub_zMin_div_zStd_mul id hne hσ_pos, hmax_val]
      have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have : k - 1 + 1 = k := by omega
        have h1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
        linarith
      rw [hk1_cast]
      have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
      have hlhs_nn : 0 ≤ ((m : ℝ) - 1) / zStd id (uniformGrid a m) * ((k : ℝ) / 4) := by
        positivity
      have hrhs_pos : 0 < (k : ℝ) - 1 := by linarith
      have hsq_lt : (((m : ℝ) - 1) / zStd id (uniformGrid a m) * ((k : ℝ) / 4)) ^ 2 <
          ((k : ℝ) - 1) ^ 2 := by
        rw [mul_pow, div_pow, zStd_sq, hvar]
        have h12 : (((m : ℝ) - 1) ^ 2 / (((m : ℝ) ^ 2 - 1) / 12)) < 12 := by
          have hden : 0 < ((m : ℝ) ^ 2 - 1) / 12 := by nlinarith
          rw [div_lt_iff₀ hden]
          nlinarith
        have hk_sq_pos : 0 < ((k : ℝ) / 4) ^ 2 := by positivity
        have hmul : (((m : ℝ) - 1) ^ 2 / (((m : ℝ) ^ 2 - 1) / 12)) * ((k : ℝ) / 4) ^ 2 <
            12 * ((k : ℝ) / 4) ^ 2 := mul_lt_mul_of_pos_right h12 hk_sq_pos
        nlinarith
      nlinarith
    -- Step 2: Express the cluster as `uniformGrid a' len` and bound `len - 1`.
    obtain ⟨a', m', hc_eq⟩ := cluster_uniformGrid_eq a hm k hscale j
    have hm'_eq : m' = len := by
      have h1 : (cluster id k ((k : ℝ) / 4) (uniformGrid a m) j).length = m' := by
        rw [hc_eq, uniformGrid_length]
      exact h1.symm
    subst hm'_eq
    have hx_mem : (a' : ℝ) ∈ cluster id k ((k : ℝ) / 4) (uniformGrid a m) j := by
      rw [hc_eq]
      simp only [uniformGrid, List.mem_map, List.mem_range]
      exact ⟨0, by omega, by simp⟩
    have hy_mem : ((a' + len - 1 : ℕ) : ℝ) ∈ cluster id k ((k : ℝ) / 4) (uniformGrid a m) j := by
      rw [hc_eq]
      simp only [uniformGrid, List.mem_map, List.mem_range]
      exact ⟨len - 1, by omega, by congr 1; omega⟩
    have hx_info := (mem_cluster_iff id k ((k : ℝ) / 4) (uniformGrid a m) j _).mp hx_mem
    have hy_info := (mem_cluster_iff id k ((k : ℝ) / 4) (uniformGrid a m) j _).mp hy_mem
    have hx_nn := zMap_nonneg_of_mem id hσ_pos hscale.le hx_info.1
    have hy_nn := zMap_nonneg_of_mem id hσ_pos hscale.le hy_info.1
    have hx_lt : zMap id (uniformGrid a m) ((k : ℝ) / 4) (a' : ℝ) < ((k - 1 : ℕ) : ℝ) :=
      lt_of_le_of_lt ((zMap_le_iff id hσ_pos hscale _ _).mpr (le_zMax id hx_info.1)) hmax_lt
    have hy_lt : zMap id (uniformGrid a m) ((k : ℝ) / 4) ((a' + len - 1 : ℕ) : ℝ) <
        ((k - 1 : ℕ) : ℝ) :=
      lt_of_le_of_lt ((zMap_le_iff id hσ_pos hscale _ _).mpr (le_zMax id hy_info.1)) hmax_lt
    have hdiff := abs_sub_lt_of_zBucket_eq id hne hσ_pos k hscale hy_nn hx_nn hy_lt hx_lt
      (hy_info.2.trans hx_info.2.symm)
    simp only [id_eq] at hdiff
    have hsub_eq : ((a' + len - 1 : ℕ) : ℝ) - (a' : ℝ) = ((len - 1 : ℕ) : ℝ) := by
      have : a' + (len - 1) = a' + len - 1 := by omega
      have h1 : (a' : ℝ) + ((len - 1 : ℕ) : ℝ) = ((a' + len - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [hsub_eq, abs_of_nonneg (Nat.cast_nonneg _)] at hdiff
    have hreal : 3 * (k : ℝ) ^ 2 * ((len - 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
      have hmul : ((len - 1 : ℕ) : ℝ) * ((k : ℝ) / 4) < zStd id (uniformGrid a m) :=
        (lt_div_iff₀ hscale).mp hdiff
      have hsq : (((len - 1 : ℕ) : ℝ) * ((k : ℝ) / 4)) ^ 2 < zVar id (uniformGrid a m) := by
        rw [← zStd_sq]
        have hnn : 0 ≤ ((len - 1 : ℕ) : ℝ) * ((k : ℝ) / 4) := by positivity
        nlinarith
      rw [hvar] at hsq
      nlinarith
    exact_mod_cast hreal

/-- Best-Case theorem realized on actual `zSortDefault` (`main.tex:274–281`):
for every `n ≥ 100`, running `zSortDefault` (`k = ⌊√n⌋`, `scale = k / 4`, cutoff `96`) on the
uniform grid `uniformGrid 0 n = [0, 1, ..., n - 1]` terminates in depth at most `2` and performs
at most `2 * n` partition-pass element operations. -/
theorem zSortDefault_uniformGrid_best_case {n : ℕ} (hn : 100 ≤ n) :
    zSortDepthDefault id (uniformGrid 0 n) ≤ 2 ∧
      zSortWorkDefault id (uniformGrid 0 n) ≤ 2 * n := by
  have hlen_eq : (uniformGrid 0 n).length = n := uniformGrid_length 0 n
  have hgt96 : 96 < (uniformGrid 0 n).length := by omega
  set k := Nat.sqrt (uniformGrid 0 n).length
  have hk_eq : k = Nat.sqrt n := by simp only [k, hlen_eq]
  have hk10 : 10 ≤ k := by rw [hk_eq]; exact Nat.le_sqrt.mpr (by omega)
  have hk2 : 2 ≤ k := by omega
  have hsc_half : (1 : ℝ) / 2 ≤ (k : ℝ) / 4 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hn_lt : n < (k + 1) ^ 2 := by
    rw [hk_eq]
    simpa [sq] using Nat.lt_succ_sqrt n
  have hscale_pos : (0 : ℝ) < (k : ℝ) / 4 := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    linarith
  -- Bound every level-1 cluster size by `< 2 * k`, and every level-2 sub-cluster by `≤ 3 ≤ 96`.
  have hlvl1 : ∀ j < k,
      zSortDepth id k 96 ((k : ℝ) / 4) hk2 hsc_half
        (cluster id k ((k : ℝ) / 4) (uniformGrid 0 n) j) ≤ 1 ∧
      zSortWork id k 96 ((k : ℝ) / 4) hk2 hsc_half
        (cluster id k ((k : ℝ) / 4) (uniformGrid 0 n) j) ≤
        (cluster id k ((k : ℝ) / 4) (uniformGrid 0 n) j).length := by
    intro j _
    set c1 := cluster id k ((k : ℝ) / 4) (uniformGrid 0 n) j
    by_cases hc1_le : c1.length ≤ 96
    · rw [zSortDepth_of_le _ _ _ _ _ _ hc1_le, zSortWork_of_le _ _ _ _ _ _ hc1_le]
      exact ⟨Nat.zero_le 1, Nat.zero_le _⟩
    · push Not at hc1_le
      have hc1_bound := uniformGrid_cluster_length_bound 0 (by omega : 2 ≤ n) hk10 j
      have hc1_lt_2k : c1.length < 2 * k := by
        by_contra hge
        push Not at hge
        have h1 : 3 * k ^ 2 * (2 * k - 1) ^ 2 ≤ 3 * k ^ 2 * (c1.length - 1) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        have h2 : 4 * n ^ 2 ≤ 4 * (k ^ 2 + 2 * k) ^ 2 := by
          have : n ≤ k ^ 2 + 2 * k := by nlinarith
          exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left this 2)
        have h3 : 3 * k ^ 2 * (2 * k - 1) ^ 2 ≤ 4 * (k ^ 2 + 2 * k) ^ 2 :=
          h1.trans (hc1_bound.trans h2)
        have hcast : (3 : ℤ) * (k : ℤ) ^ 2 * (2 * (k : ℤ) - 1) ^ 2 ≤
            4 * ((k : ℤ) ^ 2 + 2 * (k : ℤ)) ^ 2 := by
          have hsub : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
          have hcast' : ((3 * k ^ 2 * (2 * k - 1) ^ 2 : ℕ) : ℤ) ≤
              ((4 * (k ^ 2 + 2 * k) ^ 2 : ℕ) : ℤ) := Nat.cast_le.mpr h3
          push_cast [hsub] at hcast'
          exact hcast'
        have hk10' : (10 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk10
        nlinarith [sq_nonneg ((k : ℤ) - 10)]
      obtain ⟨a1, m1, hc1_eq⟩ := cluster_uniformGrid_eq 0 (by omega : 2 ≤ n) k hscale_pos j
      change c1 = uniformGrid a1 m1 at hc1_eq
      have hm1_eq : m1 = c1.length := by
        have : c1.length = m1 := by rw [hc1_eq, uniformGrid_length]
        exact this.symm
      subst hm1_eq
      by_cases hconst1 : zMin id c1 = zMean id c1
      · rw [zSortDepth_of_const _ _ _ _ _ _ hc1_le hconst1,
          zSortWork_of_const _ _ _ _ _ _ hc1_le hconst1]
        exact ⟨Nat.zero_le 1, Nat.zero_le _⟩
      · have hsub_le96 : ∀ j2 < k, (cluster id k ((k : ℝ) / 4) c1 j2).length ≤ 96 := by
          intro j2 _
          rw [hc1_eq]
          have hb2 := uniformGrid_cluster_length_bound a1 (by omega : 2 ≤ c1.length) hk10 j2
          set len2 := (cluster id k ((k : ℝ) / 4) (uniformGrid a1 c1.length) j2).length
          have hlen2_le3 : len2 ≤ 3 := by
            by_contra hgt3
            push Not at hgt3
            have h1 : 3 * k ^ 2 * 3 ^ 2 ≤ 3 * k ^ 2 * (len2 - 1) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
            have h2 : 4 * c1.length ^ 2 < 4 * (2 * k) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hc1_lt_2k (by omega)) (by omega)
            have h3 : 27 * k ^ 2 < 16 * k ^ 2 := by nlinarith
            nlinarith
          omega
        rw [zSortDepth_step _ _ _ _ _ _ hc1_le hconst1, zSortWork_step _ _ _ _ _ _ hc1_le hconst1]
        have hd0 : (List.range k).foldl (fun acc j2 =>
            max acc (zSortDepth id k 96 ((k : ℝ) / 4) hk2 hsc_half
              (cluster id k ((k : ℝ) / 4) c1 j2))) 0 ≤ 0 := by
          rw [foldl_max_range_le_iff]
          intro j2 hj2
          rw [zSortDepth_of_le _ _ _ _ _ _ (hsub_le96 j2 hj2)]
        have hw0 : ∑ j2 ∈ Finset.range k,
            zSortWork id k 96 ((k : ℝ) / 4) hk2 hsc_half
              (cluster id k ((k : ℝ) / 4) c1 j2) = 0 := by
          apply Finset.sum_eq_zero
          intro j2 hj2
          exact zSortWork_of_le _ _ _ _ _ _ (hsub_le96 j2 (Finset.mem_range.mp hj2))
        omega
  -- Combine level 0 with level 1 bounds.
  rw [zSortDepthDefault_of_gt id hgt96 hk2 hsc_half, zSortWorkDefault_of_gt id hgt96 hk2 hsc_half]
  by_cases hconst0 : zMin id (uniformGrid 0 n) = zMean id (uniformGrid 0 n)
  · rw [zSortDepth_of_const _ _ _ _ _ _ hgt96 hconst0,
      zSortWork_of_const _ _ _ _ _ _ hgt96 hconst0]
    exact ⟨Nat.zero_le 2, Nat.zero_le _⟩
  · rw [zSortDepth_step _ _ _ _ _ _ hgt96 hconst0, zSortWork_step _ _ _ _ _ _ hgt96 hconst0]
    have hd1 : (List.range k).foldl (fun acc j =>
        max acc (zSortDepth id k 96 ((k : ℝ) / 4) hk2 hsc_half
          (cluster id k ((k : ℝ) / 4) (uniformGrid 0 n) j))) 0 ≤ 1 := by
      rw [foldl_max_range_le_iff]
      intro j hj
      exact (hlvl1 j hj).1
    have hw1 : (∑ j ∈ Finset.range k,
        zSortWork id k 96 ((k : ℝ) / 4) hk2 hsc_half
          (cluster id k ((k : ℝ) / 4) (uniformGrid 0 n) j)) ≤ n := by
      calc
        ∑ j ∈ Finset.range k, _
          ≤ ∑ j ∈ Finset.range k, (cluster id k ((k : ℝ) / 4) (uniformGrid 0 n) j).length :=
            Finset.sum_le_sum fun j hj => (hlvl1 j (Finset.mem_range.mp hj)).2
        _ = (uniformGrid 0 n).length := sum_cluster_lengths id (by omega) _ _
        _ = n := hlen_eq
    refine ⟨?_, ?_⟩
    · exact Nat.add_le_add_left hd1 1
    · have hsum_le : (uniformGrid 0 n).length + (∑ j ∈ Finset.range k,
          zSortWork id k 96 ((k : ℝ) / 4) hk2 hsc_half
            (cluster id k ((k : ℝ) / 4) (uniformGrid 0 n) j)) ≤ 2 * n := by
        omega
      exact hsum_le

end UniformGridBestCase

section WorstCaseRefutations

/-- Explicit integer geometric sequence `[1, B, B^2, ..., B^(m - 1)]` as real keys. -/
def geomList (B m : ℕ) : List ℝ :=
  (List.range m).map fun i => ((B : ℝ) ^ i)

/-- Non-monotone permutation of `geomList B m` obtained by swapping its first two entries
(`[B, 1, B^2, ..., B^(m - 1)]` for `m ≥ 2`), so the input is neither ascending nor descending
for `m ≥ 3` and `B ≥ 2`. -/
def nonMonotoneGeomList (B m : ℕ) : List ℝ :=
  match geomList B m with
  | a :: b :: rest => b :: a :: rest
  | l => l

/-- Length of `geomList B m`. -/
theorem geomList_length (B m : ℕ) : (geomList B m).length = m := by
  simp only [geomList, List.length_map, List.length_range]

/-- Every entry of `geomList B m` is an integer. -/
theorem geomList_mem_int (B m : ℕ) {x : ℝ} (hx : x ∈ geomList B m) :
    ∃ z : ℤ, x = (z : ℝ) := by
  simp only [geomList, List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact ⟨((B ^ i : ℕ) : ℤ), by push_cast; rfl⟩

/-- `nonMonotoneGeomList B m` is a permutation of `geomList B m`. -/
theorem nonMonotoneGeomList_perm (B m : ℕ) :
    List.Perm (nonMonotoneGeomList B m) (geomList B m) := by
  unfold nonMonotoneGeomList
  cases h : geomList B m with
  | nil => exact List.Perm.refl []
  | cons a rest =>
    cases rest with
    | nil => exact List.Perm.refl [a]
    | cons b tail => exact List.Perm.swap a b tail

/-- Length of `nonMonotoneGeomList B m`. -/
theorem nonMonotoneGeomList_length (B m : ℕ) : (nonMonotoneGeomList B m).length = m :=
  (nonMonotoneGeomList_perm B m).length_eq.trans (geomList_length B m)

/-- Every entry of `nonMonotoneGeomList B m` is an integer. -/
theorem nonMonotoneGeomList_mem_int (B m : ℕ) {x : ℝ} (hx : x ∈ nonMonotoneGeomList B m) :
    ∃ z : ℤ, x = (z : ℝ) :=
  geomList_mem_int B m ((nonMonotoneGeomList_perm B m).mem_iff.mp hx)

/-- For `B ≥ 2` and `m ≥ 3`, `nonMonotoneGeomList B m` is neither ascending nor descending. -/
theorem nonMonotoneGeomList_not_monotone {B m : ℕ} (hB : 2 ≤ B) (hm : 3 ≤ m) :
    ¬ (nonMonotoneGeomList B m).Pairwise (· ≤ ·) ∧
      ¬ (nonMonotoneGeomList B m).Pairwise (· ≥ ·) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
  have hdecomp : geomList B (r + 3) =
      1 :: (B : ℝ) :: (B : ℝ) ^ 2 :: ((List.range r).map fun i => (B : ℝ) ^ (i + 3)) := by
    have hr : List.range (r + 3) = 0 :: 1 :: 2 :: (List.range r).map (· + 3) := by
      clear hB hm
      induction r with
      | zero => decide
      | succ r ih =>
        rw [show r + 1 + 3 = (r + 3) + 1 from rfl, List.range_succ, ih, List.range_succ,
          List.map_append]
        simp
    simp only [geomList, hr, List.map_cons, pow_zero, pow_one, List.map_map]
    rfl
  have hnm : nonMonotoneGeomList B (r + 3) =
      (B : ℝ) :: 1 :: (B : ℝ) ^ 2 :: ((List.range r).map fun i => (B : ℝ) ^ (i + 3)) := by
    simp only [nonMonotoneGeomList, hdecomp]
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  constructor
  · intro hpw
    rw [hnm] at hpw
    have hle : (B : ℝ) ≤ 1 := List.rel_of_pairwise_cons hpw List.mem_cons_self
    linarith
  · intro hpw
    rw [hnm] at hpw
    have htail := hpw.of_cons
    have hge : (B : ℝ) ^ 2 ≤ 1 := List.rel_of_pairwise_cons htail List.mem_cons_self
    nlinarith

/-- Minimum entry of `geomList B m` (for `1 ≤ B`, `0 < m`) is `1`. -/
theorem zMin_geomList {B m : ℕ} (hB : 1 ≤ B) (hm : 0 < m) :
    zMin id (geomList B m) = 1 := by
  have hne : geomList B m ≠ [] :=
    List.ne_nil_of_length_pos (by rw [geomList_length]; exact hm)
  apply le_antisymm
  · have hmem : (1 : ℝ) ∈ geomList B m := by
      simp only [geomList, List.mem_map, List.mem_range]
      exact ⟨0, hm, by simp⟩
    exact zMin_le id hmem
  · rw [le_zMin_iff id hne]
    intro x hx
    simp only [geomList, List.mem_map, List.mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact one_le_pow₀ (by exact_mod_cast hB)

/-- Maximum entry of `geomList B m` (for `1 ≤ B`, `0 < m`) is `B ^ (m - 1)`. -/
theorem zMax_geomList {B m : ℕ} (hB : 1 ≤ B) (hm : 0 < m) :
    zMax id (geomList B m) = (B : ℝ) ^ (m - 1) := by
  have hne : geomList B m ≠ [] :=
    List.ne_nil_of_length_pos (by rw [geomList_length]; exact hm)
  apply le_antisymm
  · rw [zMax_le_iff id hne]
    intro x hx
    simp only [geomList, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact pow_le_pow_right₀ (by exact_mod_cast hB) (by omega)
  · have hmem : (B : ℝ) ^ (m - 1) ∈ geomList B m := by
      simp only [geomList, List.mem_map, List.mem_range]
      exact ⟨m - 1, by omega, rfl⟩
    exact le_zMax id hmem

/-- `geomList B m` is non-constant whenever `2 ≤ B` and `2 ≤ m`. -/
theorem zMin_ne_zMean_geomList {B m : ℕ} (hB : 2 ≤ B) (hm : 2 ≤ m) :
    zMin id (geomList B m) ≠ zMean id (geomList B m) := by
  have hne : geomList B m ≠ [] :=
    List.ne_nil_of_length_pos (by rw [geomList_length]; omega)
  intro heq
  have hall := (zMin_eq_zMean_iff_all_eq id hne).mp heq
  have h0 : (1 : ℝ) ∈ geomList B m := by
    simp only [geomList, List.mem_map, List.mem_range]
    exact ⟨0, by omega, by simp⟩
  have h1 : (B : ℝ) ∈ geomList B m := by
    simp only [geomList, List.mem_map, List.mem_range]
    exact ⟨1, by omega, by simp⟩
  have hB1 : (1 : ℝ) = (B : ℝ) := hall 1 h0 (B : ℝ) h1
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  linarith

/-- Key one-step geometric cluster split: whenever `2 ≤ B`, `2 ≤ m`, `2 ≤ k`, `1 / 2 ≤ scale`,
and `8 * m * scale ^ 2 ≤ B ^ 2`, every element `1, B, ..., B^(m - 2)` maps to bucket `0`
while `B^(m - 1)` maps to a bucket `b ≥ 1`, so `cluster ... 0 = geomList B (m - 1)` and all
other clusters have length `≤ 1`. -/
theorem cluster_geomList_split {B m k : ℕ} {scale : ℝ}
    (hB : 2 ≤ B) (hm : 2 ≤ m) (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale)
    (hB_bound : 8 * (m : ℝ) * scale ^ 2 ≤ (B : ℝ) ^ 2) :
    cluster id k scale (geomList B m) 0 = geomList B (m - 1) ∧
      ∀ j, j ≠ 0 → (cluster id k scale (geomList B m) j).length ≤ 1 := by
  have hm_pos : 0 < m := by omega
  have hne : geomList B m ≠ [] :=
    List.ne_nil_of_length_pos (by rw [geomList_length]; exact hm_pos)
  have hconst := zMin_ne_zMean_geomList hB hm
  have hσ_pos : 0 < zStd id (geomList B m) := zStd_pos_of_zMin_ne_zMean id hne hconst
  have hmin : zMin id (geomList B m) = 1 := zMin_geomList (by omega) hm_pos
  have hmax : zMax id (geomList B m) = (B : ℝ) ^ (m - 1) := zMax_geomList (by omega) hm_pos
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hpow_ge2 : (2 : ℝ) ≤ (B : ℝ) ^ (m - 1) := by
    calc
      (2 : ℝ) ≤ (B : ℝ) ^ 1 := by simpa using hB2
      _ ≤ (B : ℝ) ^ (m - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hmin_lt_max : zMin id (geomList B m) < zMax id (geomList B m) := by
    rw [hmin, hmax]; linarith
  have hvar_lb : ((B : ℝ) ^ (m - 1)) ^ 2 / (8 * (m : ℝ)) ≤ zVar id (geomList B m) := by
    have hrange := range_sq_div_le_zVar id hmin_lt_max
    rw [hmin, hmax, geomList_length] at hrange
    have hhalf : (B : ℝ) ^ (m - 1) / 2 ≤ (B : ℝ) ^ (m - 1) - 1 := by linarith
    have hsq : ((B : ℝ) ^ (m - 1)) ^ 2 / 4 ≤ ((B : ℝ) ^ (m - 1) - 1) ^ 2 := by nlinarith
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hdiv : ((B : ℝ) ^ (m - 1)) ^ 2 / (8 * (m : ℝ)) ≤
        ((B : ℝ) ^ (m - 1) - 1) ^ 2 / (2 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hdiv.trans hrange
  have hsmall_bucket : ∀ i < m - 1, zBucket id (geomList B m) k scale ((B : ℝ) ^ i) = 0 := by
    intro i hi
    apply zBucket_eq_zero_of_lt_one
    rw [zMap_eq_sub_zMin_div_zStd_mul id hne hσ_pos, hmin]
    have hbi_le : (B : ℝ) ^ i ≤ (B : ℝ) ^ (m - 2) := pow_le_pow_right₀ (by linarith) (by omega)
    have hbi_ge1 : (1 : ℝ) ≤ (B : ℝ) ^ i := one_le_pow₀ (by linarith)
    have hnum_lt : (B : ℝ) ^ i - 1 < (B : ℝ) ^ (m - 2) := by linarith
    have hnum_nn : 0 ≤ (B : ℝ) ^ i - 1 := by linarith
    have hval_nn : 0 ≤ ((B : ℝ) ^ i - 1) / zStd id (geomList B m) * scale := by positivity
    have hsq_lt : (((B : ℝ) ^ i - 1) / zStd id (geomList B m) * scale) ^ 2 < 1 := by
      rw [mul_pow, div_pow, zStd_sq]
      have hvar_pos : 0 < zVar id (geomList B m) := by
        have := zStd_sq id (geomList B m); nlinarith
      rw [div_mul_eq_mul_div, div_lt_one hvar_pos]
      have hpow_rel : (B : ℝ) ^ (m - 1) = (B : ℝ) ^ (m - 2) * (B : ℝ) := by
        have hidx : m - 1 = (m - 2) + 1 := by omega
        rw [hidx, pow_succ]
      have hnum_sq_lt : ((B : ℝ) ^ i - 1) ^ 2 < ((B : ℝ) ^ (m - 2)) ^ 2 := by nlinarith
      have hscale_sq : 0 < scale ^ 2 := by positivity
      have h1 : ((B : ℝ) ^ i - 1) ^ 2 * scale ^ 2 < ((B : ℝ) ^ (m - 2)) ^ 2 * scale ^ 2 :=
        mul_lt_mul_of_pos_right hnum_sq_lt hscale_sq
      have h2 : ((B : ℝ) ^ (m - 2)) ^ 2 * scale ^ 2 ≤
          ((B : ℝ) ^ (m - 1)) ^ 2 / (8 * (m : ℝ)) := by
        rw [hpow_rel, mul_pow, le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (m : ℝ))]
        have hpow_nn : 0 ≤ ((B : ℝ) ^ (m - 2)) ^ 2 := sq_nonneg _
        nlinarith
      exact h1.trans_le (h2.trans hvar_lb)
    nlinarith
  have hmax_bucket : 1 ≤ zBucket id (geomList B m) k scale ((B : ℝ) ^ (m - 1)) := by
    rw [← hmax]
    exact one_le_zBucket_zMax id hne hσ_pos hk hscale
  have hsplit_list : geomList B m = geomList B (m - 1) ++ [(B : ℝ) ^ (m - 1)] := by
    unfold geomList
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_eq, List.range_succ, List.map_append]
    simp
  have hc0 : cluster id k scale (geomList B m) 0 = geomList B (m - 1) := by
    rw [cluster_eq_filter_of_eqOn id k scale (geomList B m) 0
      (fun x => zBucket id (geomList B m) k scale x) (fun _ _ => rfl)]
    conv_lhs => arg 2; rw [hsplit_list]
    rw [List.filter_append]
    have hleft : (geomList B (m - 1)).filter
        (fun x => decide (zBucket id (geomList B m) k scale x = 0)) = geomList B (m - 1) := by
      rw [List.filter_eq_self]
      intro x hx
      simp only [geomList, List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp [hsmall_bucket i hi]
    have hright : ([(B : ℝ) ^ (m - 1)]).filter
        (fun x => decide (zBucket id (geomList B m) k scale x = 0)) = [] := by
      have hne0 : zBucket id (geomList B m) k scale ((B : ℝ) ^ (m - 1)) ≠ 0 := by omega
      simp [hne0]
    rw [hleft, hright, List.append_nil]
  refine ⟨hc0, ?_⟩
  intro j hj
  rw [cluster_eq_filter_of_eqOn id k scale (geomList B m) j
    (fun x => zBucket id (geomList B m) k scale x) (fun _ _ => rfl)]
  conv_lhs => arg 1; arg 2; rw [hsplit_list]
  rw [List.filter_append]
  have hleft : (geomList B (m - 1)).filter
      (fun x => decide (zBucket id (geomList B m) k scale x = j)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [geomList, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp [hsmall_bucket i hi, Ne.symm hj]
  rw [hleft, List.nil_append]
  exact (List.length_filter_le _ _).trans (by simp)

/-- Exact recursion depth on `geomList B n`: `zSortDepth = n - threshold`. -/
theorem zSortDepth_geomList {B n k threshold : ℕ} {scale : ℝ}
    (hB : 2 ≤ B) (ht : 1 ≤ threshold) (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale)
    (hB_bound : 8 * (n : ℝ) * scale ^ 2 ≤ (B : ℝ) ^ 2) :
    zSortDepth id k threshold scale hk hscale (geomList B n) = n - threshold := by
  induction n with
  | zero =>
    rw [zSortDepth_of_le _ _ _ _ _ _ (by rw [geomList_length]; omega)]
    omega
  | succ m ih =>
    by_cases hle : m + 1 ≤ threshold
    · rw [zSortDepth_of_le _ _ _ _ _ _ (by rw [geomList_length]; exact hle)]
      omega
    · push Not at hle
      have hm2 : 2 ≤ m + 1 := by omega
      have hgt : threshold < (geomList B (m + 1)).length := by rw [geomList_length]; exact hle
      have hconst := zMin_ne_zMean_geomList hB hm2
      have hsplit := cluster_geomList_split hB hm2 hk hscale hB_bound
      have hih_bound : 8 * (m : ℝ) * scale ^ 2 ≤ (B : ℝ) ^ 2 := by
        have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        have hsc_nn : 0 ≤ scale ^ 2 := sq_nonneg scale
        nlinarith
      have hih := ih hih_bound
      rw [zSortDepth_step _ _ _ _ _ _ hgt hconst]
      have hmax_eq : (List.range k).foldl (fun acc j =>
          max acc (zSortDepth id k threshold scale hk hscale
            (cluster id k scale (geomList B (m + 1)) j))) 0 = m - threshold := by
        apply le_antisymm
        · rw [foldl_max_range_le_iff]
          intro j _
          by_cases hj : j = 0
          · subst hj
            rw [hsplit.1, Nat.add_sub_cancel]
            exact hih.le
          · have hcj : (cluster id k scale (geomList B (m + 1)) j).length ≤ threshold :=
              (hsplit.2 j hj).trans ht
            rw [zSortDepth_of_le _ _ _ _ _ _ hcj]
            exact Nat.zero_le _
        · have h0 := le_foldl_max_range (fun j =>
              zSortDepth id k threshold scale hk hscale
                (cluster id k scale (geomList B (m + 1)) j)) (by omega : 0 < k)
          rw [hsplit.1, Nat.add_sub_cancel, hih] at h0
          exact h0
      rw [hmax_eq]
      omega

/-- Exact quadratic partition work on `geomList B n`:
`2 * zSortWork = (n - threshold) * (n + threshold + 1)` whenever `threshold ≤ n`. -/
theorem zSortWork_geomList {B n k threshold : ℕ} {scale : ℝ}
    (hB : 2 ≤ B) (ht : 1 ≤ threshold) (htn : threshold ≤ n)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale)
    (hB_bound : 8 * (n : ℝ) * scale ^ 2 ≤ (B : ℝ) ^ 2) :
    2 * zSortWork id k threshold scale hk hscale (geomList B n) =
      (n - threshold) * (n + threshold + 1) := by
  induction n with
  | zero =>
    have ht0 : threshold = 0 := by omega
    omega
  | succ m ih =>
    by_cases hle : m + 1 ≤ threshold
    · rw [zSortWork_of_le _ _ _ _ _ _ (by rw [geomList_length]; exact hle)]
      have heq : m + 1 - threshold = 0 := by omega
      rw [heq]; simp
    · push Not at hle
      have hm2 : 2 ≤ m + 1 := by omega
      have hgt : threshold < (geomList B (m + 1)).length := by rw [geomList_length]; exact hle
      have hconst := zMin_ne_zMean_geomList hB hm2
      have hsplit := cluster_geomList_split hB hm2 hk hscale hB_bound
      have hih_bound : 8 * (m : ℝ) * scale ^ 2 ≤ (B : ℝ) ^ 2 := by
        have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        have hsc_nn : 0 ≤ scale ^ 2 := sq_nonneg scale
        nlinarith
      have hih := ih (by omega) hih_bound
      rw [zSortWork_step _ _ _ _ _ _ hgt hconst, geomList_length]
      have hsum_eq : (∑ j ∈ Finset.range k,
          zSortWork id k threshold scale hk hscale
            (cluster id k scale (geomList B (m + 1)) j)) =
          zSortWork id k threshold scale hk hscale (geomList B m) := by
        have h0_mem : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single 0]
        · rw [hsplit.1]
          rfl
        · intro j _ hj0
          exact zSortWork_of_le _ _ _ _ _ _ ((hsplit.2 j hj0).trans ht)
        · intro hnot; exact absurd h0_mem hnot
      rw [hsum_eq]
      have hdiff : m + 1 - threshold = (m - threshold) + 1 := by omega
      rw [hdiff]
      have hmul : 2 * (m + 1 + zSortWork id k threshold scale hk hscale (geomList B m)) =
          2 * (m + 1) + (m - threshold) * (m + threshold + 1) := by
        omega
      rw [hmul]
      have hstep : ((m - threshold) + 1) * (m + 1 + threshold + 1) =
          2 * (m + 1) + (m - threshold) * (m + threshold + 1) := by
        have htm : threshold ≤ m := by omega
        zify [htm]
        ring
      exact hstep.symm

/-- For `k = Nat.sqrt n`, `scale = k / 4`, the base `B = n + 2` satisfies
`8 * n * scale ^ 2 ≤ B ^ 2`. -/
private lemma base_bound_sqrt (n : ℕ) :
    8 * (n : ℝ) * ((Nat.sqrt n : ℝ) / 4) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
  have hsq : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : 8 * (n : ℝ) * ((Nat.sqrt n : ℝ) / 4) ^ 2 ≤ (n : ℝ) ^ 2 / 2 := by nlinarith
  have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast]
  nlinarith

/-- Case-2 Refutation 1 (`main.tex:268`): refutes the claimed worst-case recursion depth bound
`d ≤ 3` (and `d ≤ ⌈log n / log √n⌉ = 2`). At `n = 100` (`k = ⌊√100⌋ = 10`, `scale = 2.5`,
cutoff `96`), the non-monotone integer array `nonMonotoneGeomList 102 100` has exact recursion
depth `4 > 3`. -/
theorem refute_worst_case_depth_le_three :
    let l := nonMonotoneGeomList 102 100
    l.length = 100 ∧
      (∀ x ∈ l, ∃ z : ℤ, x = (z : ℝ)) ∧
      ¬ l.Pairwise (· ≤ ·) ∧
      ¬ l.Pairwise (· ≥ ·) ∧
      zSortDepthDefault id l = 4 ∧
      3 < zSortDepthDefault id l := by
  intro l
  have hlen : l.length = 100 := nonMonotoneGeomList_length 102 100
  have hint : ∀ x ∈ l, ∃ z : ℤ, x = (z : ℝ) := fun x hx => nonMonotoneGeomList_mem_int 102 100 hx
  have hnm := nonMonotoneGeomList_not_monotone (B := 102) (m := 100) (by omega) (by omega)
  have hperm := nonMonotoneGeomList_perm 102 100
  have hgt96 : 96 < (geomList 102 100).length := by rw [geomList_length]; omega
  have hdepth : zSortDepthDefault id l = 4 := by
    have hk2 : 2 ≤ Nat.sqrt (geomList 102 100).length := Nat.le_sqrt.mpr (by omega)
    have hsc : (1 : ℝ) / 2 ≤ (Nat.sqrt (geomList 102 100).length : ℝ) / 4 := by
      have : (2 : ℝ) ≤ (Nat.sqrt (geomList 102 100).length : ℝ) := by exact_mod_cast hk2
      linarith
    rw [(zSortDefault_metrics_perm id hperm).1, zSortDepthDefault_of_gt id hgt96 hk2 hsc]
    have hbound : 8 * (100 : ℝ) * ((Nat.sqrt (geomList 102 100).length : ℝ) / 4) ^ 2 ≤
        (102 : ℝ) ^ 2 := by
      have hb := base_bound_sqrt 100
      have h100 : ((100 : ℕ) : ℝ) = (100 : ℝ) := by norm_num
      have h102 : ((100 + 2 : ℕ) : ℝ) = (102 : ℝ) := by norm_num
      rw [h100, h102] at hb
      simpa only [geomList_length] using hb
    have h := zSortDepth_geomList (B := 102) (n := 100) (k := Nat.sqrt (geomList 102 100).length)
      (threshold := 96) (scale := (Nat.sqrt (geomList 102 100).length : ℝ) / 4)
      (by omega) (by omega) hk2 hsc hbound
    exact h
  exact ⟨hlen, hint, hnm.1, hnm.2, hdepth, by omega⟩

/-- Case-2 Refutation 2 (`main.tex:268`): refutes the level-2 worst-case claim
*"Maximum size partition at this level will have ≤ n / √n ≤ √n elements"*. For every `n ≥ 100`,
on `nonMonotoneGeomList (n + 2) n` with `k = ⌊√n⌋` and `scale = k / 4`, the largest level-1
cluster has size `n - 1` and the largest level-2 cluster has size `n - 2 > √n`. -/
theorem refute_worst_case_level2_sqrt_bound {n : ℕ} (hn : 100 ≤ n) :
    let l := nonMonotoneGeomList (n + 2) n
    let k := Nat.sqrt l.length
    let scale : ℝ := (k : ℝ) / 4
    let c1 := cluster id k scale l 0
    let c2 := cluster id k scale c1 0
    c1.length = n - 1 ∧ c2.length = n - 2 ∧ Real.sqrt (n : ℝ) < (c2.length : ℝ) := by
  intro l k scale c1 c2
  have hlen : l.length = n := nonMonotoneGeomList_length (n + 2) n
  have hk_eq : k = Nat.sqrt n := by simp only [k, hlen]
  have hk2 : 2 ≤ k := by rw [hk_eq]; exact Nat.le_sqrt.mpr (by omega)
  have hsc : (1 : ℝ) / 2 ≤ scale := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    change (1 : ℝ) / 2 ≤ (k : ℝ) / 4
    linarith
  have hbound : 8 * (n : ℝ) * scale ^ 2 ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
    simpa only [scale, hk_eq] using base_bound_sqrt n
  have hperm := nonMonotoneGeomList_perm (n + 2) n
  have hsp1 := cluster_geomList_split (B := n + 2) (m := n) (k := k) (scale := scale)
    (by omega) (by omega) hk2 hsc hbound
  have hc1_perm : List.Perm c1 (geomList (n + 2) (n - 1)) := by
    have hp := cluster_perm id k scale hperm 0
    rwa [hsp1.1] at hp
  have hc1_len : c1.length = n - 1 := hc1_perm.length_eq.trans (geomList_length (n + 2) (n - 1))
  have hbound2 : 8 * ((n - 1 : ℕ) : ℝ) * scale ^ 2 ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    nlinarith [sq_nonneg scale]
  have hsp2 := cluster_geomList_split (B := n + 2) (m := n - 1) (k := k) (scale := scale)
    (by omega) (by omega) hk2 hsc hbound2
  have hc2_perm : List.Perm c2 (geomList (n + 2) (n - 2)) := by
    have hp := cluster_perm id k scale hc1_perm 0
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsp2.1, hsub] at hp
    exact hp
  have hc2_len : c2.length = n - 2 := hc2_perm.length_eq.trans (geomList_length (n + 2) (n - 2))
  have hsqrt_lt : Real.sqrt (n : ℝ) < (c2.length : ℝ) := by
    rw [hc2_len]
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      have : n - 2 + 2 = n := by omega
      have h1 : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by exact_mod_cast this
      linarith
    rw [hcast]
    have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : Real.sqrt (n : ℝ) ^ 2 < ((n : ℝ) - 2) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  exact ⟨hc1_len, hc2_len, hsqrt_lt⟩

/-- Case-2 Refutation 3 (`main.tex:268`): refutes any constant worst-case depth bound for
`zSortDefault` (`k = ⌊√n⌋`, `scale = k / 4`, cutoff `96`). For every `D : ℕ`, there is a
non-monotone integer array of length `> 96` with `zSortDepthDefault id l > D`. -/
theorem refute_worst_case_constant_depth (D : ℕ) :
    ∃ l : List ℝ, 96 < l.length ∧
      (∀ x ∈ l, ∃ z : ℤ, x = (z : ℝ)) ∧
      ¬ l.Pairwise (· ≤ ·) ∧
      ¬ l.Pairwise (· ≥ ·) ∧
      D < zSortDepthDefault id l := by
  let n := max 100 (D + 97)
  refine ⟨nonMonotoneGeomList (n + 2) n, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nonMonotoneGeomList_length]; omega
  · exact fun x hx => nonMonotoneGeomList_mem_int (n + 2) n hx
  · exact (nonMonotoneGeomList_not_monotone (by omega) (by omega)).1
  · exact (nonMonotoneGeomList_not_monotone (by omega) (by omega)).2
  · have hperm := nonMonotoneGeomList_perm (n + 2) n
    have hgt96 : 96 < (geomList (n + 2) n).length := by rw [geomList_length]; omega
    have hk2 : 2 ≤ Nat.sqrt (geomList (n + 2) n).length := Nat.le_sqrt.mpr (by omega)
    have hsc : (1 : ℝ) / 2 ≤ (Nat.sqrt (geomList (n + 2) n).length : ℝ) / 4 := by
      have : (2 : ℝ) ≤ (Nat.sqrt (geomList (n + 2) n).length : ℝ) := by exact_mod_cast hk2
      linarith
    rw [(zSortDefault_metrics_perm id hperm).1, zSortDepthDefault_of_gt id hgt96 hk2 hsc]
    have hbound : 8 * (n : ℝ) * ((Nat.sqrt (geomList (n + 2) n).length : ℝ) / 4) ^ 2 ≤
        ((n + 2 : ℕ) : ℝ) ^ 2 := by
      simpa only [geomList_length] using base_bound_sqrt n
    have hd := zSortDepth_geomList (B := n + 2) (n := n)
      (k := Nat.sqrt (geomList (n + 2) n).length) (threshold := 96)
      (scale := (Nat.sqrt (geomList (n + 2) n).length : ℝ) / 4)
      (by omega) (by omega) hk2 hsc hbound
    rw [hd]
    omega

/-- Case-2 Refutation 4 (`main.tex:269`): refutes worst-case linear time `T(n) ≤ 3 c n` and
any linear worst-case bound `T(n) = O(n)` for `zSortDefault`. For every `C : ℝ`, there exists
a non-monotone integer input `l` of length `> 96` whose partition-pass work strictly exceeds
`C * l.length`. -/
theorem refute_worst_case_linear_work (C : ℝ) :
    ∃ l : List ℝ, 96 < l.length ∧
      (∀ x ∈ l, ∃ z : ℤ, x = (z : ℝ)) ∧
      ¬ l.Pairwise (· ≤ ·) ∧
      ¬ l.Pairwise (· ≥ ·) ∧
      C * (l.length : ℝ) < (zSortWorkDefault id l : ℝ) := by
  let M : ℕ := max 100 (⌊max C 0⌋₊ + 1)
  let n : ℕ := 2 * M + 200
  refine ⟨nonMonotoneGeomList (n + 2) n, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nonMonotoneGeomList_length]; omega
  · exact fun x hx => nonMonotoneGeomList_mem_int (n + 2) n hx
  · exact (nonMonotoneGeomList_not_monotone (by omega) (by omega)).1
  · exact (nonMonotoneGeomList_not_monotone (by omega) (by omega)).2
  · have hperm := nonMonotoneGeomList_perm (n + 2) n
    have hgt96 : 96 < (geomList (n + 2) n).length := by rw [geomList_length]; omega
    have hk2 : 2 ≤ Nat.sqrt (geomList (n + 2) n).length := Nat.le_sqrt.mpr (by omega)
    have hsc : (1 : ℝ) / 2 ≤ (Nat.sqrt (geomList (n + 2) n).length : ℝ) / 4 := by
      have : (2 : ℝ) ≤ (Nat.sqrt (geomList (n + 2) n).length : ℝ) := by exact_mod_cast hk2
      linarith
    rw [nonMonotoneGeomList_length, (zSortDefault_metrics_perm id hperm).2,
      zSortWorkDefault_of_gt id hgt96 hk2 hsc]
    have hbound : 8 * (n : ℝ) * ((Nat.sqrt (geomList (n + 2) n).length : ℝ) / 4) ^ 2 ≤
        ((n + 2 : ℕ) : ℝ) ^ 2 := by
      simpa only [geomList_length] using base_bound_sqrt n
    have hw := zSortWork_geomList (B := n + 2) (n := n)
      (k := Nat.sqrt (geomList (n + 2) n).length) (threshold := 96) (htn := by omega)
      (scale := (Nat.sqrt (geomList (n + 2) n).length : ℝ) / 4)
      (by omega) (by omega) hk2 hsc hbound
    have hw_r : 2 * (zSortWork id (Nat.sqrt (geomList (n + 2) n).length) 96
        ((Nat.sqrt (geomList (n + 2) n).length : ℝ) / 4) hk2 hsc
        (geomList (n + 2) n) : ℝ) = ((n - 96 : ℕ) : ℝ) * ((n + 96 + 1 : ℕ) : ℝ) := by
      exact_mod_cast hw
    have hC_lt_M : C < (M : ℝ) := by
      have h1 : max C 0 < (⌊max C 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (⌊max C 0⌋₊ + 1 : ℕ) ≤ M := le_max_right _ _
      have h2' : ((⌊max C 0⌋₊ : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast h2
      linarith [le_max_left C 0]
    have hn_cast : ((n - 96 : ℕ) : ℝ) = (n : ℝ) - 96 := by
      have : n - 96 + 96 = n := by omega
      have h1 : ((n - 96 : ℕ) : ℝ) + 96 = (n : ℝ) := by exact_mod_cast this
      linarith
    have hn_add : ((n + 96 + 1 : ℕ) : ℝ) = (n : ℝ) + 97 := by push_cast; ring
    have hn_eq : (n : ℝ) = 2 * (M : ℝ) + 200 := by push_cast [n]; ring
    have hM_ge : (100 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 100 (⌊max C 0⌋₊ + 1)
    rw [hn_cast, hn_add] at hw_r
    nlinarith

/-- Case-2 Refutation 5 ("General Proof", `main.tex:270–273`): refutes the claim that for
`k = ⌊n^β⌋` (`0 < β < 1`), the largest level-1 partition has size `≤ n^(1 - β)` and the
worst-case recursion depth is constant (`O(1 / β)`). For every `0 < β < 1` and every `D : ℕ`,
there exist `n > 96` (with `k = ⌊n^β⌋₊ ≥ 2`, `scale = k / 4 ≥ 1 / 2`) and a non-monotone
integer input `l` of length `n` whose level-1 bucket `0` has size `n - 1 > n^(1 - β)` and
whose recursion depth strictly exceeds `D`. -/
theorem refute_general_beta_bound {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (D : ℕ) :
    ∃ (n : ℕ) (hk : 2 ≤ ⌊(n : ℝ) ^ β⌋₊) (hscale : (1 : ℝ) / 2 ≤ (⌊(n : ℝ) ^ β⌋₊ : ℝ) / 4)
      (l : List ℝ),
      96 < n ∧ l.length = n ∧
      (∀ x ∈ l, ∃ z : ℤ, x = (z : ℝ)) ∧
      ¬ l.Pairwise (· ≤ ·) ∧
      ¬ l.Pairwise (· ≥ ·) ∧
      (cluster id ⌊(n : ℝ) ^ β⌋₊ ((⌊(n : ℝ) ^ β⌋₊ : ℝ) / 4) l 0).length = n - 1 ∧
      (n : ℝ) ^ (1 - β) < ((n - 1 : ℕ) : ℝ) ∧
      D < zSortDepth id ⌊(n : ℝ) ^ β⌋₊ 96 ((⌊(n : ℝ) ^ β⌋₊ : ℝ) / 4) hk hscale l := by
  -- Choose `n` large enough that `n ≥ max 100 (D + 97)` and `2 ≤ n ^ β` and `n ^ (1 - β) < n - 1`.
  have hinv_pos : 0 < (1 : ℝ) / β := div_pos one_pos hβ0
  let N1 : ℕ := ⌈(2 : ℝ) ^ ((1 : ℝ) / β)⌉₊
  let n : ℕ := max (max 100 (D + 97)) (N1 + 2)
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnD : D + 97 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge_N1 : (2 : ℝ) ^ ((1 : ℝ) / β) ≤ (n : ℝ) := by
    have h1 : (2 : ℝ) ^ ((1 : ℝ) / β) ≤ (N1 : ℝ) := Nat.le_ceil _
    have h2 : (N1 : ℝ) ≤ (n : ℝ) := by
      have : N1 ≤ n := le_trans (Nat.le_add_right N1 2) (le_max_right _ _)
      exact_mod_cast this
    exact h1.trans h2
  have h2_le_rpow : (2 : ℝ) ≤ (n : ℝ) ^ β := by
    have h1 := Real.rpow_le_rpow (by positivity) hn_ge_N1 hβ0.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel (ne_of_gt hβ0),
      Real.rpow_one] at h1
    exact h1
  have hk2 : 2 ≤ ⌊(n : ℝ) ^ β⌋₊ := Nat.le_floor (by simpa using h2_le_rpow)
  have hscale : (1 : ℝ) / 2 ≤ (⌊(n : ℝ) ^ β⌋₊ : ℝ) / 4 := by
    have h : (2 : ℝ) ≤ (⌊(n : ℝ) ^ β⌋₊ : ℝ) := by exact_mod_cast hk2
    linarith
  have hk_le_n : (⌊(n : ℝ) ^ β⌋₊ : ℝ) ≤ (n : ℝ) := by
    have h1 : (⌊(n : ℝ) ^ β⌋₊ : ℝ) ≤ (n : ℝ) ^ β := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) ^ β ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hβ1.le
    simpa only [Real.rpow_one] using h1.trans h2
  -- Choose integer base `B = n ^ 2 + 2`, so `8 * n * (k / 4)^2 = n * k^2 / 2 ≤ n^3 / 2 ≤ B^2`.
  let B : ℕ := n ^ 2 + 2
  have hB2 : 2 ≤ B := by omega
  have hB_bound : 8 * (n : ℝ) * ((⌊(n : ℝ) ^ β⌋₊ : ℝ) / 4) ^ 2 ≤ (B : ℝ) ^ 2 := by
    have hk_nn : 0 ≤ (⌊(n : ℝ) ^ β⌋₊ : ℝ) := Nat.cast_nonneg _
    have hk_sq : (⌊(n : ℝ) ^ β⌋₊ : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hB_cast : (B : ℝ) = (n : ℝ) ^ 2 + 2 := by push_cast [B]; ring
    rw [hB_cast]
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    nlinarith [sq_nonneg ((n : ℝ) ^ 2 - (n : ℝ))]
  let l := nonMonotoneGeomList B n
  have hperm := nonMonotoneGeomList_perm B n
  have hsp := cluster_geomList_split hB2 (by omega : 2 ≤ n) hk2 hscale hB_bound
  have hc0_len : (cluster id ⌊(n : ℝ) ^ β⌋₊ ((⌊(n : ℝ) ^ β⌋₊ : ℝ) / 4) l 0).length = n - 1 := by
    have hp := cluster_perm id ⌊(n : ℝ) ^ β⌋₊ ((⌊(n : ℝ) ^ β⌋₊ : ℝ) / 4) hperm 0
    rw [hsp.1] at hp
    exact hp.length_eq.trans (geomList_length B (n - 1))
  have hrpow_lt : (n : ℝ) ^ (1 - β) < ((n - 1 : ℕ) : ℝ) := by
    have hmul : (n : ℝ) ^ (1 - β) * (n : ℝ) ^ β = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
    have hle_half : (n : ℝ) ^ (1 - β) ≤ (n : ℝ) / 2 := by
      have hpos_rpow : 0 < (n : ℝ) ^ (1 - β) := Real.rpow_pos_of_pos hn_pos _
      nlinarith
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : n - 1 + 1 = n := by omega
      have h1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
      linarith
    rw [hcast]
    have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    linarith
  have hdepth : D < zSortDepth id ⌊(n : ℝ) ^ β⌋₊ 96 ((⌊(n : ℝ) ^ β⌋₊ : ℝ) / 4) hk2 hscale l := by
    rw [zSortDepth_perm id _ 96 _ hk2 hscale hperm,
      zSortDepth_geomList hB2 (by omega) hk2 hscale hB_bound]
    omega
  exact ⟨n, hk2, hscale, l, by omega, nonMonotoneGeomList_length B n,
    fun x hx => nonMonotoneGeomList_mem_int B n hx,
    (nonMonotoneGeomList_not_monotone hB2 (by omega)).1,
    (nonMonotoneGeomList_not_monotone hB2 (by omega)).2,
    hc0_len, hrpow_lt, hdepth⟩

/-- Case-2 Refutation 6 (`main.tex:266–269`): refutation of the abstract skewed recurrence bound
`T(n) ≤ 3 c n`. Any nonnegative cost function `T : ℕ → ℝ` obeying the worst-case skewed
recurrence `T(n) ≥ c * n + ∑_{i < k} T(parts i)` over all valid nontrivial partitions
`∑ parts = n` (`parts i < n`, `k ≥ 2`) with base threshold `t ≥ 1` satisfies
`T(n) ≥ c * (n - t) * (n + t + 1) / 2` for all `n ≥ t`, refuting `T(n) ≤ 3 * c * n` for
all `c > 0` and `n ≥ t + 7`. -/
theorem refute_skewed_recurrence_linear_bound {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) {c : ℝ}
    (hc : 0 < c) {T : ℕ → ℝ} (hT_nn : ∀ m, 0 ≤ T m)
    (hrec : ∀ m, t < m → ∀ parts : Fin k → ℕ,
      (∑ i : Fin k, parts i) = m → (∀ i, parts i < m) →
      c * (m : ℝ) + ∑ i : Fin k, T (parts i) ≤ T m) :
    (∀ n, t ≤ n → c * (((n - t : ℕ) : ℝ) * ((n + t + 1 : ℕ) : ℝ) / 2) ≤ T n) ∧
      ∀ n, t + 7 ≤ n → 3 * c * (n : ℝ) < T n := by
  have hlb : ∀ n, t ≤ n → c * (((n - t : ℕ) : ℝ) * ((n + t + 1 : ℕ) : ℝ) / 2) ≤ T n := by
    intro n htn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hle : m + 1 ≤ t
      · have h0 : m + 1 - t = 0 := by omega
        rw [h0]
        simpa using hT_nn (m + 1)
      · push Not at hle
        have htm : t ≤ m := by omega
        have hih := ih htm
        -- Construct the skewed partition `(m, 1, 0, ..., 0)` summing to `m + 1`.
        let i0 : Fin k := ⟨0, by omega⟩
        let i1 : Fin k := ⟨1, by omega⟩
        let parts : Fin k → ℕ := fun i => if i = i0 then m else if i = i1 then 1 else 0
        have hi01 : i0 ≠ i1 := by
          intro h
          have hv := congrArg Fin.val h
          simp [i0, i1] at hv
        have hsum_parts : (∑ i : Fin k, parts i) = m + 1 := by
          have h1 : (∑ i : Fin k, parts i) =
              parts i0 + ∑ i ∈ Finset.univ.erase i0, parts i :=
            (Finset.add_sum_erase Finset.univ parts (Finset.mem_univ i0)).symm
          have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
            Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
          have h2 : (∑ i ∈ Finset.univ.erase i0, parts i) = parts i1 := by
            rw [Finset.sum_eq_single i1]
            · intro j hj hj1
              have hj0 : j ≠ i0 := (Finset.mem_erase.mp hj).1
              simp [parts, hj0, hj1]
            · intro hnot; exact absurd hi1_mem hnot
          rw [h1, h2]
          simp [parts, hi01.symm]
        have hlt_parts : ∀ i : Fin k, parts i < m + 1 := by
          intro i
          simp only [parts]
          split_ifs <;> omega
        have hstep := hrec (m + 1) hle parts hsum_parts hlt_parts
        have hT_parts : T m ≤ ∑ i : Fin k, T (parts i) := by
          have h0 : T (parts i0) ≤ ∑ i : Fin k, T (parts i) :=
            Finset.single_le_sum (fun i _ => hT_nn (parts i)) (Finset.mem_univ i0)
          simpa [parts] using h0
        have hbound : c * ((m + 1 : ℕ) : ℝ) +
            c * (((m - t : ℕ) : ℝ) * ((m + t + 1 : ℕ) : ℝ) / 2) ≤ T (m + 1) := by
          linarith
        have halg : c * (((m + 1 - t : ℕ) : ℝ) * ((m + 1 + t + 1 : ℕ) : ℝ) / 2) =
            c * ((m + 1 : ℕ) : ℝ) +
              c * (((m - t : ℕ) : ℝ) * ((m + t + 1 : ℕ) : ℝ) / 2) := by
          have hdiff : ((m + 1 - t : ℕ) : ℝ) = ((m - t : ℕ) : ℝ) + 1 := by
            have : m + 1 - t = (m - t) + 1 := by omega
            exact_mod_cast this
          have hmt : ((m - t : ℕ) : ℝ) = (m : ℝ) - (t : ℝ) := by
            have : m - t + t = m := by omega
            have h1 : ((m - t : ℕ) : ℝ) + (t : ℝ) = (m : ℝ) := by exact_mod_cast this
            linarith
          rw [hdiff, hmt]
          push_cast
          ring
        linarith
  refine ⟨hlb, ?_⟩
  intro n hn
  have h1 := hlb n (by omega)
  have hdiff : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := by
    have : n - t + t = n := by omega
    have h' : ((n - t : ℕ) : ℝ) + (t : ℝ) = (n : ℝ) := by exact_mod_cast this
    linarith
  have hadd : ((n + t + 1 : ℕ) : ℝ) = (n : ℝ) + (t : ℝ) + 1 := by push_cast; ring
  rw [hdiff, hadd] at h1
  have hnt7 : (t : ℝ) + 7 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hquad : 3 * (n : ℝ) < ((n : ℝ) - (t : ℝ)) * ((n : ℝ) + (t : ℝ) + 1) / 2 := by
    nlinarith
  have hmul : 3 * c * (n : ℝ) < c * (((n : ℝ) - (t : ℝ)) * ((n : ℝ) + (t : ℝ) + 1) / 2) := by
    nlinarith
  exact lt_of_lt_of_le hmul h1

end WorstCaseRefutations

section NonVacuity

/-- Unconditional intended-domain non-vacuity witness showing that all standing hypotheses of
the zSort correctness, stability, best-case, and Case-2 refutation theorems are jointly inhabited
on non-degenerate concrete integer datasets with duplicates and unsorted keys. -/
theorem nonvacuity_standing_hypotheses :
    ∃ (n k : ℕ) (scale β : ℝ) (l_best l_worst : List ℝ),
      100 ≤ n ∧ k = Nat.sqrt n ∧ 2 ≤ k ∧ (1 : ℝ) / 2 ≤ scale ∧ scale = (k : ℝ) / 4 ∧
      0 < β ∧ β < 1 ∧
      l_best.length = n ∧ l_worst.length = n ∧
      zMin id l_best ≠ zMean id l_best ∧
      zMin id l_worst ≠ zMean id l_worst ∧
      ¬ l_worst.Pairwise (· ≤ ·) ∧
      zSortDepthDefault id l_best ≤ 2 ∧
      3 < zSortDepthDefault id l_worst := by
  refine ⟨100, 10, 5 / 2, 1 / 2, uniformGrid 0 100, nonMonotoneGeomList 102 100, ?_⟩
  have hsqrt100 : Nat.sqrt 100 = 10 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  have hbest := zSortDefault_uniformGrid_best_case (n := 100) le_rfl
  have href := refute_worst_case_depth_le_three
  have hbest_ne : zMin id (uniformGrid 0 100) ≠ zMean id (uniformGrid 0 100) := by
    intro hconst
    have hne : uniformGrid 0 100 ≠ [] :=
      List.ne_nil_of_length_pos (by rw [uniformGrid_length]; omega)
    have hall := (zMin_eq_zMean_iff_all_eq id hne).mp hconst
    have h0 : (0 : ℝ) ∈ uniformGrid 0 100 := by
      simp only [uniformGrid, List.mem_map, List.mem_range]
      exact ⟨0, by omega, by simp⟩
    have h1 : (1 : ℝ) ∈ uniformGrid 0 100 := by
      simp only [uniformGrid, List.mem_map, List.mem_range]
      exact ⟨1, by omega, by simp⟩
    have heq : (0 : ℝ) = 1 := hall 0 h0 1 h1
    norm_num at heq
  have hworst_ne : zMin id (nonMonotoneGeomList 102 100) ≠
      zMean id (nonMonotoneGeomList 102 100) := by
    have hperm := nonMonotoneGeomList_perm 102 100
    rw [zMin_perm id hperm, zMean_perm id hperm]
    exact zMin_ne_zMean_geomList (by omega) (by omega)
  refine ⟨le_rfl, hsqrt100.symm, by omega, by norm_num, by norm_num, by norm_num, by norm_num,
    uniformGrid_length 0 100, nonMonotoneGeomList_length 102 100, hbest_ne, hworst_ne,
    href.2.2.1, hbest.1, href.2.2.2.2.2⟩

end NonVacuity

end Papers.arxiv_2605_14419
