module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Csaba Sándor and Quan-Hui Yang,
"On the Monotonicity of Higher-Fold Representation Functions", arXiv:2606.28849,
https://arxiv.org/abs/2606.28849 (2026-06-27).
Original paper copyright © 2026 Csaba Sándor, Quan-Hui Yang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import PaperLib.Combinatorics.Additive.OrderedRep
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.IntervalCases

/-!
# Co-Infinite Sets of Density 1 with Strictly Increasing Higher-Fold Representation Functions

This module formalizes the construction of a co-infinite subset `C ⊆ ℕ` of asymptotic density `1`
whose `h`-fold ordered representation function `Set.orderedRep C h` is strictly increasing on `ℕ`
for every `h ≥ 3`, resolving a 2002 problem of Dombi affirmatively.

## Main declarations

- `Papers.arxiv_2606_28849.powTwoSparseSet`,
  `Papers.arxiv_2606_28849.powTwoSparseSet_def`,
  `Papers.arxiv_2606_28849.mem_powTwoSparseSet_iff`:
  the sparse set `E = {2 ^ j | j ≥ 10}`.
- `Papers.arxiv_2606_28849.powTwoSparseCompl`,
  `Papers.arxiv_2606_28849.powTwoSparseCompl_def`,
  `Papers.arxiv_2606_28849.mem_powTwoSparseCompl_iff`,
  `Papers.arxiv_2606_28849.zero_mem_powTwoSparseCompl`,
  `Papers.arxiv_2606_28849.powTwoSparseCompl_compl_infinite`:
  the co-infinite complement `C = ℕ \ E`, membership API, `0 ∈ C`, and co-infinitude.
- `Papers.arxiv_2606_28849.powTwoSparseSet_natCount_eq_zero_of_lt`,
  `Papers.arxiv_2606_28849.one_le_powTwoSparseSet_natCount_of_le`,
  `Papers.arxiv_2606_28849.powTwoSparseSet_natCount_eq_log_sub`,
  `Papers.arxiv_2606_28849.two_pow_natCount_add_nine_le`,
  `Papers.arxiv_2606_28849.powTwoSparseSet_natCount_le`,
  `Papers.arxiv_2606_28849.tendsto_powTwoSparseSet_natCount_div_zero`:
  exact counting bounds and zero asymptotic density for `powTwoSparseSet`.
- `Papers.arxiv_2606_28849.powTwoSparseCompl_natCount_add`,
  `Papers.arxiv_2606_28849.powTwoSparseCompl_natCount_eq`,
  `Papers.arxiv_2606_28849.tendsto_powTwoSparseCompl_natCount_div`:
  counting partition identity and asymptotic density `1` for `powTwoSparseCompl`.
- `Papers.arxiv_2606_28849.sq_add_three_mul_lt_two_pow`,
  `Papers.arxiv_2606_28849.strictMono_orderedRep_powTwoSparseCompl_three`,
  `Papers.arxiv_2606_28849.strictMono_orderedRep_powTwoSparseCompl`:
  strict monotonicity of `Set.orderedRep powTwoSparseCompl h` for `h = 3` and all `h ≥ 3`.
- `Papers.arxiv_2606_28849.exists_coinfinite_tendsto_density_one_strictMono_orderedRep`,
  `Papers.arxiv_2606_28849.dombi_problemD_affirmative`:
  existence of a co-infinite density-`1` set with strictly increasing `h`-fold ordered
  representation function for every `h ≥ 3`, and affirmative resolution of Dombi's problem.
- `Papers.arxiv_2606_28849.notMem_powTwoSparseCompl_1024`,
  `Papers.arxiv_2606_28849.mem_powTwoSparseCompl_1023`,
  `Papers.arxiv_2606_28849.powTwoSparseSet_natCount_1023`,
  `Papers.arxiv_2606_28849.powTwoSparseSet_natCount_1024`,
  `Papers.arxiv_2606_28849.powTwoSparseCompl_natCount_1024`:
  concrete non-vacuity and threshold boundary checks.

## Source correspondence

Corresponds to `CsabaYang-FinalVersion.tex` (`arXiv:2606.28849`):

- `\label{thm:main2}` and Remark in Section 1 (proof in Section 4):
  `powTwoSparseSet`, `powTwoSparseCompl`, `powTwoSparseCompl_compl_infinite`,
  `powTwoSparseSet_natCount_eq_zero_of_lt`, `one_le_powTwoSparseSet_natCount_of_le`,
  `powTwoSparseSet_natCount_eq_log_sub`, `two_pow_natCount_add_nine_le`,
  `powTwoSparseSet_natCount_le`, `tendsto_powTwoSparseSet_natCount_div_zero`,
  `powTwoSparseCompl_natCount_add`, `powTwoSparseCompl_natCount_eq`,
  `tendsto_powTwoSparseCompl_natCount_div`, `sq_add_three_mul_lt_two_pow`,
  `strictMono_orderedRep_powTwoSparseCompl_three`, `strictMono_orderedRep_powTwoSparseCompl`,
  `exists_coinfinite_tendsto_density_one_strictMono_orderedRep`.
- `Dombi's Problem` (`problemD` in Section 1):
  `dombi_problemD_affirmative`.
-/

@[expose] public section

namespace Papers.arxiv_2606_28849

/-! ### 1. The sparse power-of-two set `E` and its complement `C` -/

section SparseSet

/-- The sparse set of powers of two `E = {2 ^ j | j ≥ 10}`. -/
def powTwoSparseSet : Set ℕ :=
  {n : ℕ | ∃ j ≥ 10, n = 2 ^ j}

/-- Definitional unfolding of `powTwoSparseSet`. -/
theorem powTwoSparseSet_def :
    powTwoSparseSet = {n : ℕ | ∃ j ≥ 10, n = 2 ^ j} := rfl

/-- Membership characterization for `powTwoSparseSet`. -/
@[simp, grind =]
theorem mem_powTwoSparseSet_iff {n : ℕ} :
    n ∈ powTwoSparseSet ↔ ∃ j ≥ 10, n = 2 ^ j := Iff.rfl

/-- The co-infinite complement `C = ℕ \ E` where `E = {2 ^ j | j ≥ 10}`. -/
def powTwoSparseCompl : Set ℕ :=
  powTwoSparseSetᶜ

/-- Definitional unfolding of `powTwoSparseCompl`. -/
theorem powTwoSparseCompl_def :
    powTwoSparseCompl = powTwoSparseSetᶜ := rfl

/-- Membership characterization for `powTwoSparseCompl`. -/
@[simp, grind =]
theorem mem_powTwoSparseCompl_iff {n : ℕ} :
    n ∈ powTwoSparseCompl ↔ ¬ ∃ j ≥ 10, n = 2 ^ j := Iff.rfl

/-- `0` belongs to `powTwoSparseCompl` since every power of two is positive. -/
@[simp high]
theorem zero_mem_powTwoSparseCompl : 0 ∈ powTwoSparseCompl := by
  rw [mem_powTwoSparseCompl_iff]
  rintro ⟨j, _, hj⟩
  have hpos : 0 < 2 ^ j := Nat.pow_pos (by norm_num : 0 < 2)
  omega

/-- The complement of `powTwoSparseCompl`, namely `powTwoSparseSet`, is infinite. -/
theorem powTwoSparseCompl_compl_infinite : powTwoSparseComplᶜ.Infinite := by
  rw [powTwoSparseCompl_def, compl_compl, Set.infinite_iff_exists_gt]
  intro N
  let j := max 10 (N + 1)
  refine ⟨2 ^ j, ⟨j, le_max_left 10 (N + 1), rfl⟩, ?_⟩
  have hj : N + 1 ≤ j := le_max_right 10 (N + 1)
  have hlt : j < 2 ^ j := Nat.lt_pow_self Nat.one_lt_two
  omega

end SparseSet

/-! ### 2. Exact counting estimates and asymptotic densities -/

section Counting

/-- Below `2 ^ 10`, `powTwoSparseSet` has counting function `0`. -/
theorem powTwoSparseSet_natCount_eq_zero_of_lt {N : ℕ} (hN : N < 2 ^ 10) :
    powTwoSparseSet.natCount N = 0 := by
  rw [Set.natCount_def]
  have hempty : powTwoSparseSet ∩ Set.Iic N = ∅ := by
    ext a
    simp only [Set.mem_inter_iff, mem_powTwoSparseSet_iff, Set.mem_Iic,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨j, hj10, rfl⟩
    have hpow : 2 ^ 10 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num : 0 < 2) hj10
    omega
  rw [hempty, Set.ncard_empty]

/-- From `2 ^ 10` onward, `powTwoSparseSet` has counting function at least `1`. -/
theorem one_le_powTwoSparseSet_natCount_of_le {N : ℕ} (hN : 2 ^ 10 ≤ N) :
    1 ≤ powTwoSparseSet.natCount N :=
  Set.natCount_pos_of_mem_le ⟨10, le_rfl, rfl⟩ hN

/-- Exact base-`2` logarithm formula for `powTwoSparseSet.natCount N` when `2 ^ 10 ≤ N`. -/
theorem powTwoSparseSet_natCount_eq_log_sub {N : ℕ} (hN : 2 ^ 10 ≤ N) :
    powTwoSparseSet.natCount N = Nat.log 2 N - 9 := by
  classical
  rw [Set.natCount_eq_card_filter]
  have hN0 : N ≠ 0 := by positivity
  have hfilter :
      (Finset.Iic N).filter (· ∈ powTwoSparseSet) =
        (Finset.Icc 10 (Nat.log 2 N)).image (fun j ↦ 2 ^ j) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Iic, mem_powTwoSparseSet_iff, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · rintro ⟨haN, j, hj10, rfl⟩
      exact ⟨j, ⟨hj10, (Nat.le_log_iff_pow_le Nat.one_lt_two hN0).mpr haN⟩, rfl⟩
    · rintro ⟨j, ⟨hj10, hjlog⟩, rfl⟩
      exact ⟨(Nat.le_log_iff_pow_le Nat.one_lt_two hN0).mp hjlog, j, hj10, rfl⟩
  rw [hfilter,
    Finset.card_image_of_injective _
      (StrictMono.injective fun _ _ h ↦ Nat.pow_lt_pow_right Nat.one_lt_two h),
    Nat.card_Icc]
  omega

/-- Exponential lower bound `2 ^ (powTwoSparseSet.natCount N + 9) ≤ N` for `2 ^ 10 ≤ N`. -/
theorem two_pow_natCount_add_nine_le {N : ℕ} (hN : 2 ^ 10 ≤ N) :
    2 ^ (powTwoSparseSet.natCount N + 9) ≤ N := by
  have hN0 : N ≠ 0 := by positivity
  have hlog : 10 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le Nat.one_lt_two hN0).mpr hN
  rw [powTwoSparseSet_natCount_eq_log_sub hN, Nat.sub_add_cancel (by omega)]
  exact Nat.pow_log_le_self 2 hN0

/-- Exponential upper bound `2 ^ (powTwoSparseSet.natCount N) ≤ N + 1` for every `N : ℕ`. -/
theorem powTwoSparseSet_natCount_le (N : ℕ) :
    2 ^ powTwoSparseSet.natCount N ≤ N + 1 := by
  rcases lt_or_ge N (2 ^ 10) with hlt | hle
  · rw [powTwoSparseSet_natCount_eq_zero_of_lt hlt, pow_zero]
    omega
  · have h1 : 2 ^ powTwoSparseSet.natCount N ≤ 2 ^ (powTwoSparseSet.natCount N + 9) :=
      Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_add_right _ 9)
    exact h1.trans ((two_pow_natCount_add_nine_le hle).trans (Nat.le_succ N))

private lemma sq_le_two_pow_add_one (m : ℕ) : m ^ 2 ≤ 2 ^ (m + 1) := by
  rcases lt_or_ge m 3 with hm | hm
  · interval_cases m <;> norm_num
  · induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc (k + 1) ^ 2
          ≤ 2 * k ^ 2 := hstep
        _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1 + 1) := (pow_succ' 2 (k + 1)).symm

/-- The counting ratio `powTwoSparseSet.natCount n / n` tends to `0` as `n → ∞`. -/
theorem tendsto_powTwoSparseSet_natCount_div_zero :
    Filter.Tendsto (fun n : ℕ ↦ (powTwoSparseSet.natCount n : ℝ) / n)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε ^ 2)
  refine ⟨max K 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right K 1).trans hn
  have hnK : K ≤ n := (le_max_left K 1).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsq_nat : powTwoSparseSet.natCount n ^ 2 ≤ 4 * n := by
    calc powTwoSparseSet.natCount n ^ 2
        ≤ 2 ^ (powTwoSparseSet.natCount n + 1) := sq_le_two_pow_add_one _
      _ = 2 * 2 ^ powTwoSparseSet.natCount n := by rw [pow_succ']
      _ ≤ 2 * (n + 1) := Nat.mul_le_mul_left 2 (powTwoSparseSet_natCount_le n)
      _ ≤ 4 * n := by omega
  have hsq_real : ((powTwoSparseSet.natCount n : ℝ) / n) ^ 2 < ε ^ 2 := by
    have h4 : (powTwoSparseSet.natCount n : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by exact_mod_cast hsq_nat
    have hK_lt : 4 / ε ^ 2 < (n : ℝ) := hK.trans_le (by exact_mod_cast hnK)
    have h4n : 4 / (n : ℝ) < ε ^ 2 := by
      rw [div_lt_iff₀ hnpos]
      rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hK_lt
      linarith
    calc ((powTwoSparseSet.natCount n : ℝ) / n) ^ 2
        = (powTwoSparseSet.natCount n : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring
      _ ≤ (4 * (n : ℝ)) / (n : ℝ) ^ 2 := by gcongr
      _ = 4 / (n : ℝ) := by field_simp
      _ < ε ^ 2 := h4n
  have hnonneg : 0 ≤ (powTwoSparseSet.natCount n : ℝ) / n := by positivity
  have hlt : (powTwoSparseSet.natCount n : ℝ) / n < ε :=
    lt_of_pow_lt_pow_left₀ 2 hε.le hsq_real
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hlt

/-- Counting partition identity for `powTwoSparseCompl` and `powTwoSparseSet`:
`powTwoSparseCompl.natCount N + powTwoSparseSet.natCount N = N + 1`. -/
theorem powTwoSparseCompl_natCount_add (N : ℕ) :
    powTwoSparseCompl.natCount N + powTwoSparseSet.natCount N = N + 1 := by
  classical
  rw [Set.natCount_eq_card_filter, Set.natCount_eq_card_filter]
  have hnot : (Finset.Iic N).filter (· ∈ powTwoSparseCompl) =
      (Finset.Iic N).filter (fun k ↦ ¬ k ∈ powTwoSparseSet) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Iic, mem_powTwoSparseCompl_iff,
      mem_powTwoSparseSet_iff]
  rw [hnot, add_comm, Finset.card_filter_add_card_filter_not, Nat.card_Iic]

/-- Exact counting formula `powTwoSparseCompl.natCount N = N + 1 - powTwoSparseSet.natCount N`. -/
theorem powTwoSparseCompl_natCount_eq (N : ℕ) :
    powTwoSparseCompl.natCount N = N + 1 - powTwoSparseSet.natCount N := by
  have h := powTwoSparseCompl_natCount_add N
  omega

/-- The asymptotic density of `powTwoSparseCompl` equals `1`:
`powTwoSparseCompl.natCount n / n → 1` as `n → ∞`. -/
theorem tendsto_powTwoSparseCompl_natCount_div :
    Filter.Tendsto (fun n : ℕ ↦ (powTwoSparseCompl.natCount n : ℝ) / n)
      Filter.atTop (nhds 1) := by
  have hsum :
      Filter.Tendsto
        (fun n : ℕ ↦ 1 + 1 / (n : ℝ) - (powTwoSparseSet.natCount n : ℝ) / n)
        Filter.atTop (nhds (1 + 0 - 0)) :=
    (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).sub
      tendsto_powTwoSparseSet_natCount_div_zero
  rw [add_zero, sub_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hadd : (powTwoSparseCompl.natCount n : ℝ) + (powTwoSparseSet.natCount n : ℝ) =
      (n : ℝ) + 1 := by
    exact_mod_cast powTwoSparseCompl_natCount_add n
  field_simp
  linarith

end Counting

/-! ### 3. Strict monotonicity of `Set.orderedRep powTwoSparseCompl h` for `h ≥ 3` -/

section Monotonicity

/-- Elementary exponential growth inequality: `m ^ 2 + 3 * m < 2 ^ (m + 9)` for all `m ≥ 1`. -/
theorem sq_add_three_mul_lt_two_pow {m : ℕ} (hm : 1 ≤ m) :
    m ^ 2 + 3 * m < 2 ^ (m + 9) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · norm_num
  · induction m, hm2 using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hstep : (k + 1) ^ 2 + 3 * (k + 1) ≤ 2 * (k ^ 2 + 3 * k) := by nlinarith
      calc (k + 1) ^ 2 + 3 * (k + 1)
          ≤ 2 * (k ^ 2 + 3 * k) := hstep
        _ < 2 * 2 ^ (k + 9) := Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by norm_num)
        _ = 2 ^ (k + 1 + 9) := by
          rw [show k + 1 + 9 = (k + 9) + 1 by omega]
          exact (pow_succ' 2 (k + 9)).symm

/-- The three-fold ordered representation function of `powTwoSparseCompl` is strictly
increasing on `ℕ`. -/
theorem strictMono_orderedRep_powTwoSparseCompl_three :
    ∀ n : ℕ, Set.orderedRep powTwoSparseCompl 3 n <
      Set.orderedRep powTwoSparseCompl 3 (n + 1) := by
  intro n
  have hge := Set.orderedRep_compl_three_succ_sub_ge powTwoSparseSet n
  rw [← powTwoSparseCompl_def] at hge
  rcases lt_or_ge (n + 1) (2 ^ 10) with hlt | hle
  · have hm0 : powTwoSparseSet.natCount (n + 1) = 0 :=
      powTwoSparseSet_natCount_eq_zero_of_lt hlt
    rw [hm0] at hge
    omega
  · have hm1 : 1 ≤ powTwoSparseSet.natCount (n + 1) :=
      one_le_powTwoSparseSet_natCount_of_le hle
    have hpow : 2 ^ (powTwoSparseSet.natCount (n + 1) + 9) ≤ n + 1 :=
      two_pow_natCount_add_nine_le hle
    have hlt_exp := sq_add_three_mul_lt_two_pow hm1
    have hlt_nat : powTwoSparseSet.natCount (n + 1) ^ 2 +
        3 * powTwoSparseSet.natCount (n + 1) < n + 2 := by
      omega
    have hlt_int :
        (powTwoSparseSet.natCount (n + 1) : ℤ) ^ 2 +
          3 * (powTwoSparseSet.natCount (n + 1) : ℤ) < (n + 2 : ℤ) := by
      exact_mod_cast hlt_nat
    omega

/-- For every `h ≥ 3`, the `h`-fold ordered representation function of `powTwoSparseCompl`
is strictly increasing on `ℕ`. -/
theorem strictMono_orderedRep_powTwoSparseCompl :
    ∀ h ≥ 3, ∀ n : ℕ, Set.orderedRep powTwoSparseCompl h n <
      Set.orderedRep powTwoSparseCompl h (n + 1) := by
  intro h hh n
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  exact Set.orderedRep_strictMono_add zero_mem_powTwoSparseCompl
    strictMono_orderedRep_powTwoSparseCompl_three n

end Monotonicity

/-! ### 4. Main theorem and Dombi's Problem -/

section MainTheorems

/-- Existence of a co-infinite set `C ⊆ ℕ` of asymptotic density `1` whose `h`-fold ordered
representation function `Set.orderedRep C h` is strictly increasing on `ℕ` for every `h ≥ 3`. -/
theorem exists_coinfinite_tendsto_density_one_strictMono_orderedRep :
    ∃ C : Set ℕ, Cᶜ.Infinite ∧
      Filter.Tendsto (fun n : ℕ ↦ (C.natCount n : ℝ) / n) Filter.atTop (nhds 1) ∧
      ∀ h ≥ 3, ∀ n : ℕ, Set.orderedRep C h n < Set.orderedRep C h (n + 1) :=
  ⟨powTwoSparseCompl, powTwoSparseCompl_compl_infinite,
    tendsto_powTwoSparseCompl_natCount_div, strictMono_orderedRep_powTwoSparseCompl⟩

/-- Affirmative resolution of Dombi's problem for every `h ≥ 3`: there exists a co-infinite set
`A ⊆ ℕ` with asymptotic density `α ≠ 1 / 2` such that `Set.orderedRep A h` is strictly
increasing (and hence eventually strictly increasing). -/
theorem dombi_problemD_affirmative {h : ℕ} (hh : 3 ≤ h) :
    ∃ A : Set ℕ, Aᶜ.Infinite ∧ ∃ α : ℝ, α ≠ 1 / 2 ∧
      Filter.Tendsto (fun n : ℕ ↦ (A.natCount n : ℝ) / n) Filter.atTop (nhds α) ∧
      ∃ N : ℕ, ∀ n ≥ N, Set.orderedRep A h n < Set.orderedRep A h (n + 1) := by
  obtain ⟨C, hCinf, hClim, hCmono⟩ :=
    exists_coinfinite_tendsto_density_one_strictMono_orderedRep
  exact ⟨C, hCinf, 1, by norm_num, hClim, 0, fun n _ ↦ hCmono h hh n⟩

end MainTheorems

/-! ### 5. Concrete threshold checks -/

section Checks

/-- `1024 = 2 ^ 10` does not belong to `powTwoSparseCompl`. -/
theorem notMem_powTwoSparseCompl_1024 : 1024 ∉ powTwoSparseCompl := by
  simp only [mem_powTwoSparseCompl_iff, not_not]
  exact ⟨10, le_rfl, by norm_num⟩

/-- `1023` belongs to `powTwoSparseCompl`. -/
theorem mem_powTwoSparseCompl_1023 : 1023 ∈ powTwoSparseCompl := by
  rw [mem_powTwoSparseCompl_iff]
  rintro ⟨j, hj, h⟩
  have hpow : 2 ^ 10 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num : 0 < 2) hj
  omega

/-- Below `2 ^ 10`, `powTwoSparseSet.natCount 1023 = 0`. -/
theorem powTwoSparseSet_natCount_1023 : powTwoSparseSet.natCount 1023 = 0 :=
  powTwoSparseSet_natCount_eq_zero_of_lt (by norm_num)

/-- At `2 ^ 10`, `powTwoSparseSet.natCount 1024 = 1`. -/
theorem powTwoSparseSet_natCount_1024 : powTwoSparseSet.natCount 1024 = 1 := by
  have h := powTwoSparseSet_natCount_eq_log_sub (by norm_num : 2 ^ 10 ≤ 1024)
  rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.log_pow Nat.one_lt_two] at h
  omega

/-- At `2 ^ 10`, `powTwoSparseCompl.natCount 1024 = 1024`. -/
theorem powTwoSparseCompl_natCount_1024 : powTwoSparseCompl.natCount 1024 = 1024 := by
  rw [powTwoSparseCompl_natCount_eq, powTwoSparseSet_natCount_1024]

end Checks

end Papers.arxiv_2606_28849
