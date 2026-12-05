module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torey Hilbert, "Predictive Inference via
   Kernel Density Estimates", arXiv:2605.14008 (v1), https://arxiv.org/abs/2605.14008. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14008.KdeTightness

/-!
# Tightness of the Recursive and KDE Predictive Measure Sequences

This module formalizes Section 3.3 of Torey Hilbert,
*Predictive Inference via Kernel Density Estimates* (`arXiv:2605.14008v1`), and establishes
almost-sure tightness of both the KDE predictive measure sequence $\{P_n\}$ (Section 3.2) and
the recursive predictive measure sequence $\{\tilde{P}_n\}$ (Section 3.3) using the shared
machinery from `Papers.arxiv_2605_14008.KdeTightness`.

## Main declarations

- `Papers.arxiv_2605_14008.recursiveAvgBoundProcess`: the sample-average majorant
  $\tilde{J}_n = \frac{1}{n} \sum_{i=1}^n \tilde{U}_i$ from Section 3.3.
- `Papers.arxiv_2605_14008.recursiveTightnessIncrement`: the step increment
  $\tilde{c}_n = \frac{1}{n(n+1)} \sum_{i=1}^n h_i \mathbb{E}[\|Y_1\|]$ from Section 3.3.
- `Papers.arxiv_2605_14008.recursiveTightnessMartingale`: the non-negative martingale
  $\tilde{S}_n = \tilde{J}_n + \sum_{k=n}^\infty \tilde{c}_k$ from Section 3.3.
- `Papers.arxiv_2605_14008.condExp_recursiveBoundProcess_succ`,
  `Papers.arxiv_2605_14008.condExp_recursiveAvgBoundProcess_succ`,
  `Papers.arxiv_2605_14008.martingale_recursiveTightnessMartingale`,
  `Papers.arxiv_2605_14008.ae_tendsto_recursiveAvgBoundProcess`: martingale convergence of
  $\tilde{S}_n$ and almost-sure convergence of $\tilde{J}_n$.
- `Papers.arxiv_2605_14008.ae_isTightMeasureSet_kdePredMeasure`: almost-sure tightness of
  $\{P_n(\omega)\}_{n \in \mathbb{N}}$ (Section 3.2).
- `Papers.arxiv_2605_14008.ae_isTightMeasureSet_recursivePredMeasure`: almost-sure tightness of
  $\{\tilde{P}_n(\omega)\}_{n \in \mathbb{N}}$ (Section 3.3).

## Source correspondence

- `main.tex` (`arXiv:2605.14008v1`):
  - Section 3.2 (lines 190–194): `ae_isTightMeasureSet_kdePredMeasure`.
  - Section 3.3 (lines 198–212): `recursiveAvgBoundProcess`, `recursiveTightnessIncrement`,
    `recursiveTightnessMartingale`, `condExp_recursiveBoundProcess_succ`,
    `condExp_recursiveAvgBoundProcess_succ`, `martingale_recursiveTightnessMartingale`,
    `ae_tendsto_recursiveAvgBoundProcess`, `measureReal_recursivePredMeasure_norm_gt_le`,
    `ae_isTightMeasureSet_recursivePredMeasure`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2605_14008

/-- Pointwise rewrite of an indicator of a sum as a product with the indicator of `1`. -/
private theorem indicator_add_eq_mul_indicator_one {Ω : Type*} {s : Set Ω} (u v : Ω → ℝ) :
    s.indicator (fun ω ↦ u ω + v ω) =
      u * s.indicator (fun _ ↦ (1 : ℝ)) + v * s.indicator (fun _ ↦ (1 : ℝ)) := by
  ext ω
  by_cases hω : ω ∈ s <;> simp [hω]

/-! ### Section 3: Tightness for the Recursive Process (Paper Section 3.3) -/

section RecursiveTightnessDefs

variable {Ω E : Type*} [NormedAddCommGroup E]

/-- Sample average $\tilde{J}_n(\omega) = \frac{1}{n} \sum_{i=1}^n \tilde{U}_i(\omega)$ of the
recursive majorizing process $\tilde{U}_{1:\infty}$ from Section 3.3 (line 198), with
$\tilde{J}_0(\omega) = 0$. -/
noncomputable def recursiveAvgBoundProcess (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, recursiveBoundProcess h Y M i ω

theorem recursiveAvgBoundProcess_def (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    recursiveAvgBoundProcess h Y M n ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, recursiveBoundProcess h Y M i ω := by
  rfl

@[simp]
theorem recursiveAvgBoundProcess_zero (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    recursiveAvgBoundProcess h Y M 0 ω = 0 := by
  simp [recursiveAvgBoundProcess]

@[simp]
theorem recursiveAvgBoundProcess_one (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    recursiveAvgBoundProcess h Y M 1 ω = 0 := by
  simp [recursiveAvgBoundProcess]

theorem recursiveAvgBoundProcess_nonneg {h : ℕ → ℝ} (hh : ∀ n, 1 ≤ n → 0 ≤ h n)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    0 ≤ recursiveAvgBoundProcess h Y M n ω := by
  rw [recursiveAvgBoundProcess_def]
  exact mul_nonneg (by positivity)
    (sum_nonneg fun i _ ↦ recursiveBoundProcess_nonneg hh Y M i ω)

/-- One-step algebraic recurrence
$\tilde{J}_{n+1} = \frac{n}{n+1} \tilde{J}_n + \frac{1}{n+1} \tilde{U}_{n+1}$ for $n \ge 1$
(Section 3.3, line 201). -/
theorem recursiveAvgBoundProcess_succ (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    recursiveAvgBoundProcess h Y M (n + 1) ω =
      ((n : ℝ) / ((n : ℝ) + 1)) * recursiveAvgBoundProcess h Y M n ω +
        ((n : ℝ) + 1)⁻¹ * recursiveBoundProcess h Y M (n + 1) ω := by
  have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  have hnotmem : n + 1 ∉ Icc 1 n := by simp
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [recursiveAvgBoundProcess_def, Nat.cast_add, Nat.cast_one]
  rw [hIcc, sum_insert hnotmem]
  set S : ℝ := ∑ i ∈ Icc 1 n, recursiveBoundProcess h Y M i ω
  field_simp [hn_ne, hn1_ne]
  ring

/-- The deterministic step increment
$\tilde{c}_n = \frac{1}{n(n+1)} \sum_{i=1}^n h_i \mathbb{E}[\|Y_1\|]$ for $n \ge 1$ (and
$\tilde{c}_0 = 0$) from Section 3.3 (line 203). -/
noncomputable def recursiveTightnessIncrement [MeasurableSpace E] (K : Measure E) (h : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  if n = 0 then 0
  else ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * ((∑ i ∈ Icc 1 n, h i) * ∫ x, ‖x‖ ∂K)

@[simp]
theorem recursiveTightnessIncrement_zero [MeasurableSpace E] (K : Measure E) (h : ℕ → ℝ) :
    recursiveTightnessIncrement K h 0 = 0 := by
  rfl

theorem recursiveTightnessIncrement_of_one_le [MeasurableSpace E] (K : Measure E) (h : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    recursiveTightnessIncrement K h n =
      ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * ((∑ i ∈ Icc 1 n, h i) * ∫ x, ‖x‖ ∂K) :=
  ite_eq_right_iff.mpr fun h0 ↦ by omega

theorem recursiveTightnessIncrement_nonneg [MeasurableSpace E] (K : Measure E) {h : ℕ → ℝ}
    (hh : ∀ n, 1 ≤ n → 0 ≤ h n) (n : ℕ) :
    0 ≤ recursiveTightnessIncrement K h n := by
  rcases n with _ | n
  · simp
  · rw [recursiveTightnessIncrement_of_one_le K h (Nat.succ_le_succ (Nat.zero_le n))]
    have h1 : 0 ≤ ∑ i ∈ Icc 1 (n + 1), h i :=
      sum_nonneg fun i hi ↦ hh i (mem_Icc.mp hi).1
    have h2 : 0 ≤ ∫ x, ‖x‖ ∂K := integral_nonneg fun _ ↦ norm_nonneg _
    positivity

/-- Finite telescoping identity:
$\sum_{n=1}^N \frac{1}{n(n+1)} \sum_{i=1}^n h_i + \frac{1}{N+1} \sum_{i=1}^N h_i =
\sum_{i=1}^N \frac{h_i}{i}$. -/
theorem sum_inv_mul_succ_mul_sum_Icc (h : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * ∑ i ∈ Icc 1 n, h i) +
      ((N : ℝ) + 1)⁻¹ * (∑ i ∈ Icc 1 N, h i) =
    ∑ i ∈ Icc 1 N, h i / (i : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : N + 1 ∉ Icc 1 N := by simp
    rw [hIcc, sum_insert hnotmem, sum_insert hnotmem, sum_insert hnotmem,
      hIcc, sum_insert hnotmem]
    set A : ℝ := ∑ n ∈ Icc 1 N, ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * ∑ i ∈ Icc 1 n, h i
    set B : ℝ := ∑ i ∈ Icc 1 N, h i
    have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hN2_ne : ((N + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hstep : (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))⁻¹ * (h (N + 1) + B) +
        (((N + 1 : ℕ) : ℝ) + 1)⁻¹ * (h (N + 1) + B) =
        h (N + 1) / ((N + 1 : ℕ) : ℝ) + ((N : ℝ) + 1)⁻¹ * B := by
      simp only [Nat.cast_add, Nat.cast_one] at hN1_ne hN2_ne ⊢
      field_simp [hN1_ne, hN2_ne]
      ring
    linarith [ih, hstep]

/-- Summability of $\tilde{c}_n = \frac{1}{n(n+1)} \sum_{i=1}^n h_i \mathbb{E}[\|Y_1\|]$ under
$\sum_n h_n / n < \infty$ (Section 3.3, line 203). -/
theorem summable_recursiveTightnessIncrement [MeasurableSpace E] (K : Measure E) {h : ℕ → ℝ}
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_sum : Summable (fun n : ℕ ↦ h n / (n : ℝ))) :
    Summable (recursiveTightnessIncrement K h) := by
  have hterm_nonneg : ∀ i : ℕ, 0 ≤ h i / (i : ℝ) := fun i ↦ by
    by_cases hi : 1 ≤ i
    · exact div_nonneg (hh_nonneg i hi) (Nat.cast_nonneg i)
    · have hi0 : i = 0 := by omega
      subst hi0; simp
  have hcoeff_nonneg : ∀ n : ℕ,
      0 ≤ if n = 0 then (0 : ℝ) else ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * ∑ i ∈ Icc (1 : ℕ) n, h i := by
    intro n
    split_ifs with hn
    · exact le_rfl
    · refine mul_nonneg (by positivity) (sum_nonneg fun i hi ↦ hh_nonneg i (mem_Icc.mp hi).1)
  have hcoeff_sum :
      Summable (fun n : ℕ ↦
        if n = 0 then (0 : ℝ)
        else ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * ∑ i ∈ Icc (1 : ℕ) n, h i) := by
    refine summable_of_sum_range_le hcoeff_nonneg (c := ∑' i : ℕ, h i / (i : ℝ)) fun N ↦ ?_
    rcases N with _ | N
    · simp only [range_zero, sum_empty]
      exact tsum_nonneg hterm_nonneg
    · have hrange : Finset.range (N + 1) = insert 0 (Icc 1 N) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      have h0not : (0 : ℕ) ∉ Icc 1 N := by simp
      rw [hrange, sum_insert h0not, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, zero_add]
      have hcongr : ∑ n ∈ Icc (1 : ℕ) N,
          (if n = 0 then (0 : ℝ)
            else ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * ∑ i ∈ Icc (1 : ℕ) n, h i) =
          ∑ n ∈ Icc (1 : ℕ) N, ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * ∑ i ∈ Icc (1 : ℕ) n, h i := by
        refine sum_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
        exact ite_eq_right_iff.mpr fun h0 ↦ (hn0 h0).elim
      rw [hcongr]
      have htail_nonneg : 0 ≤ ((N : ℝ) + 1)⁻¹ * (∑ i ∈ Icc 1 N, h i) :=
        mul_nonneg (by positivity) (sum_nonneg fun i hi ↦ hh_nonneg i (mem_Icc.mp hi).1)
      calc ∑ n ∈ Icc 1 N, ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * ∑ i ∈ Icc 1 n, h i
          ≤ (∑ n ∈ Icc 1 N, ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * ∑ i ∈ Icc 1 n, h i) +
              ((N : ℝ) + 1)⁻¹ * (∑ i ∈ Icc 1 N, h i) := le_add_of_nonneg_right htail_nonneg
        _ = ∑ i ∈ Icc 1 N, h i / (i : ℝ) := sum_inv_mul_succ_mul_sum_Icc h N
        _ ≤ ∑' i : ℕ, h i / (i : ℝ) :=
            hh_sum.sum_le_tsum (Icc 1 N) fun i _ ↦ hterm_nonneg i
  have heq : recursiveTightnessIncrement K h =
      fun n : ℕ ↦ (if n = 0 then (0 : ℝ)
        else ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * ∑ i ∈ Icc (1 : ℕ) n, h i) *
        ∫ x, ‖x‖ ∂K := by
    ext n
    unfold recursiveTightnessIncrement
    split_ifs <;> ring
  rw [heq]
  exact hcoeff_sum.mul_right _

/-- Kronecker-Cesàro decay $\frac{1}{n} \sum_{i=1}^n h_i \to 0$ as $n \to \infty$ whenever
$h_i \ge 0$ and $\sum_{i=1}^\infty h_i / i < \infty$ (Section 3.3, line 208). -/
theorem tendsto_avg_bandwidth_zero {h : ℕ → ℝ}
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_sum : Summable (fun n : ℕ ↦ h n / (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, h i) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail := tendsto_tsum_nat_add_zero hh_sum
  rw [Metric.tendsto_atTop] at htail
  obtain ⟨M, hM⟩ := htail (ε / 2) (half_pos hε)
  let S_M : ℝ := ∑ i ∈ Icc 1 M, h i
  have hSM_div : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * S_M) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const S_M
  rw [Metric.tendsto_atTop] at hSM_div
  obtain ⟨N0, hN0⟩ := hSM_div (ε / 2) (half_pos hε)
  refine ⟨max (max M N0) 1, fun n hn ↦ ?_⟩
  have hnM : M ≤ n := (le_max_left M N0).trans ((le_max_left _ 1).trans hn)
  have hnN0 : N0 ≤ n := (le_max_right M N0).trans ((le_max_left _ 1).trans hn)
  have hnonneg_avg : 0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, h i :=
    mul_nonneg (by positivity) (sum_nonneg fun i hi ↦ hh_nonneg i (mem_Icc.mp hi).1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_avg]
  have hsplit_Icc : Icc 1 n = Icc 1 M ∪ Icc (M + 1) n := by
    ext k; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 M) (Icc (M + 1) n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have := (mem_Icc.mp hk1).2
    have := (mem_Icc.mp hk2).1
    omega
  rw [hsplit_Icc, sum_union hdisj, mul_add]
  have h1 : (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 M, h i < ε / 2 := by
    have hdist := hN0 n hnN0
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have h2 : (n : ℝ)⁻¹ * ∑ i ∈ Icc (M + 1) n, h i ≤
      ∑' k : ℕ, h (k + (M + 1)) / ((k + (M + 1) : ℕ) : ℝ) := by
    rw [mul_sum]
    calc ∑ i ∈ Icc (M + 1) n, (n : ℝ)⁻¹ * h i
        ≤ ∑ i ∈ Icc (M + 1) n, h i / (i : ℝ) := by
          refine sum_le_sum fun i hi ↦ ?_
          rcases mem_Icc.mp hi with ⟨hi1, hin⟩
          have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
          have hin_cast : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hin
          rw [div_eq_inv_mul]
          gcongr
          exact hh_nonneg i (by omega)
      _ ≤ ∑' k : ℕ, h (k + (M + 1)) / ((k + (M + 1) : ℕ) : ℝ) := by
          have hinj : Function.Injective (fun k : ℕ ↦ k + (M + 1)) := add_left_injective (M + 1)
          have hsub_img : Icc (M + 1) n = (Finset.range (n + 1 - (M + 1))).map ⟨_, hinj⟩ := by
            ext k
            simp only [mem_Icc, Finset.mem_map, mem_range, Function.Embedding.coeFn_mk]
            constructor
            · intro ⟨hk1, hk2⟩
              refine ⟨k - (M + 1), by omega, by omega⟩
            · rintro ⟨j, hj, rfl⟩
              omega
          rw [hsub_img, sum_map]
          exact (hh_sum.comp_injective hinj).sum_le_tsum _ fun k _ ↦
            div_nonneg (hh_nonneg (k + (M + 1)) (by omega)) (Nat.cast_nonneg _)
  have h3 : ∑' k : ℕ, h (k + (M + 1)) / ((k + (M + 1) : ℕ) : ℝ) < ε / 2 := by
    have hdist := hM (M + 1) (Nat.le_succ M)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  linarith

/-- Whenever $h_n \ge 0$ is antitone for $n \ge 1$ and $\sum_{n=1}^\infty h_n / n < \infty$,
$h_n \to 0$ as $n \to \infty$. -/
theorem tendsto_bandwidth_zero_of_antitone_of_summable {h : ℕ → ℝ}
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_anti : AntitoneOn h (Set.Ici 1))
    (hh_sum : Summable (fun n : ℕ ↦ h n / (n : ℝ))) :
    Tendsto h atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_avg_bandwidth_zero hh_nonneg hh_sum)
    ((eventually_ge_atTop 1).mono fun n hn ↦ hh_nonneg n hn) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hle_sum : ∑ _i ∈ Icc 1 n, h n ≤ ∑ i ∈ Icc 1 n, h i :=
    sum_le_sum fun i hi ↦
      hh_anti (Set.mem_Ici.mpr (mem_Icc.mp hi).1) (Set.mem_Ici.mpr hn) (mem_Icc.mp hi).2
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hle_sum
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc h n = (n : ℝ)⁻¹ * ((n : ℝ) * h n) := by rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
    _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, h i :=
        mul_le_mul_of_nonneg_left hle_sum (by positivity)

/-- The non-negative martingale
$\tilde{S}_n(\omega) = \tilde{J}_n(\omega) + \sum_{k=n}^\infty \tilde{c}_k$ from Section 3.3
(line 203). -/
noncomputable def recursiveTightnessMartingale [MeasurableSpace E] (K : Measure E) (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  recursiveAvgBoundProcess h Y M n ω + ∑' k : ℕ, recursiveTightnessIncrement K h (k + n)

theorem recursiveTightnessMartingale_def [MeasurableSpace E] (K : Measure E) (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    recursiveTightnessMartingale K h Y M n ω =
      recursiveAvgBoundProcess h Y M n ω + ∑' k : ℕ, recursiveTightnessIncrement K h (k + n) := by
  rfl

theorem recursiveTightnessMartingale_nonneg [MeasurableSpace E] (K : Measure E) {h : ℕ → ℝ}
    (hh : ∀ n, 1 ≤ n → 0 ≤ h n) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    0 ≤ recursiveTightnessMartingale K h Y M n ω :=
  add_nonneg (recursiveAvgBoundProcess_nonneg hh Y M n ω)
    (tsum_nonneg fun k ↦ recursiveTightnessIncrement_nonneg K hh (k + n))

end RecursiveTightnessDefs

section RecursiveTightness

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

omit mΩ in
theorem stronglyMeasurable_recursiveAvgBoundProcess_processSigma
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {k n : ℕ} (hkn : k ≤ n) :
    StronglyMeasurable[processSigma Y M n] (recursiveAvgBoundProcess h Y M k) := by
  let _ : MeasurableSpace Ω := processSigma Y M n
  unfold recursiveAvgBoundProcess
  refine stronglyMeasurable_const.mul
    (Finset.stronglyMeasurable_fun_sum (Icc 1 k) fun i hi ↦ ?_)
  exact stronglyMeasurable_recursiveBoundProcess_processSigma h Y M
    ((mem_Icc.mp hi).2.trans hkn)

omit [IsProbabilityMeasure P] [BorelSpace E] in
theorem integrable_recursiveAvgBoundProcess
    {K : Measure E} (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hM_meas : ∀ k, Measurable (M k))
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K) (n : ℕ) :
    Integrable (recursiveAvgBoundProcess h Y M n) P := by
  unfold recursiveAvgBoundProcess
  exact (integrable_finsetSum (Icc 1 n) fun i _ ↦
    integrable_recursiveBoundProcess h hM_meas hY_law hK_int i).const_mul _

/-- Conditional expectation of $\tilde{U}_{n+1}$ given $\mathcal{F}_n$ (Section 3.3, line 200):
$\mathbb{E}[\tilde{U}_{n+1} \mid \mathcal{F}_n] =
\tilde{J}_n + \frac{1}{n} \sum_{i=1}^n h_i \mathbb{E}[\|Y_1\|]$ almost surely for $n \ge 1$. -/
theorem condExp_recursiveBoundProcess_succ
    {K : Measure E} (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K) {n : ℕ} (hn : 1 ≤ n) :
    P[recursiveBoundProcess h Y M (n + 1) | processSigma Y M n] =ᵐ[P]
      fun ω ↦ recursiveAvgBoundProcess h Y M n ω +
        (n : ℝ)⁻¹ * ((∑ i ∈ Icc 1 n, h i) * ∫ x, ‖x‖ ∂K) := by
  set I : ℕ → Ω → ℝ := fun j ↦
    {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℝ))
  have hfun : recursiveBoundProcess h Y M (n + 1) =
      ∑ j ∈ Icc 1 n, (recursiveBoundProcess h Y M j * I j + (fun ω ↦ h j * ‖Y n ω‖) * I j) := by
    ext ω
    rw [recursiveBoundProcess_def,
      treeProcess_succ_eq_sum_indicator (fun _ p ↦ h p) (fun r ω' ↦ ‖Y r ω'‖) M hn ω,
      Finset.sum_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    have hsplit := congrFun (indicator_add_eq_mul_indicator_one
      (s := {ω' : Ω | parentIdx n (M n ω') = j})
      (recursiveBoundProcess h Y M j) (fun ω' ↦ h j * ‖Y n ω'‖)) ω
    simpa [recursiveBoundProcess_def, I] using hsplit
  have hint_term : ∀ j ∈ Icc 1 n,
      Integrable (recursiveBoundProcess h Y M j * I j + (fun ω ↦ h j * ‖Y n ω‖) * I j) P := by
    intro j _
    have hset : MeasurableSet {ω' : Ω | parentIdx n (M n ω') = j} :=
      ((measurable_of_countable (parentIdx n)).comp (hM_meas n)) (measurableSet_singleton j)
    have heq : recursiveBoundProcess h Y M j * I j + (fun ω ↦ h j * ‖Y n ω‖) * I j =
        {ω' : Ω | parentIdx n (M n ω') = j}.indicator
          (fun ω' ↦ recursiveBoundProcess h Y M j ω' + h j * ‖Y n ω'‖) :=
      (indicator_add_eq_mul_indicator_one _ _).symm
    rw [heq]
    exact ((integrable_recursiveBoundProcess h hM_meas hY_law hK_int j).add
      ((integrable_norm_of_hasLaw (hY_law n hn) hK_int).const_mul (h j))).indicator hset
  rw [hfun]
  refine (condExp_finsetSum hint_term (processSigma Y M n)).trans ?_
  have hterm_ae : ∀ j ∈ Icc 1 n,
      P[recursiveBoundProcess h Y M j * I j + (fun ω ↦ h j * ‖Y n ω‖) * I j |
        processSigma Y M n] =ᵐ[P]
        fun ω ↦ (n : ℝ)⁻¹ * recursiveBoundProcess h Y M j ω +
          (n : ℝ)⁻¹ * (h j * ∫ x, ‖x‖ ∂K) := by
    intro j hj
    have hset : MeasurableSet {ω' : Ω | parentIdx n (M n ω') = j} :=
      ((measurable_of_countable (parentIdx n)).comp (hM_meas n)) (measurableSet_singleton j)
    have hint1 : Integrable (recursiveBoundProcess h Y M j * I j) P := by
      have heq : recursiveBoundProcess h Y M j * I j =
          {ω' : Ω | parentIdx n (M n ω') = j}.indicator (recursiveBoundProcess h Y M j) := by
        ext ω; by_cases hω : parentIdx n (M n ω) = j <;> simp [I, hω]
      rw [heq]
      exact (integrable_recursiveBoundProcess h hM_meas hY_law hK_int j).indicator hset
    have hint2 : Integrable ((fun ω ↦ h j * ‖Y n ω‖) * I j) P := by
      have heq : (fun ω ↦ h j * ‖Y n ω‖) * I j =
          {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun ω ↦ h j * ‖Y n ω‖) := by
        ext ω; by_cases hω : parentIdx n (M n ω) = j <;> simp [I, hω]
      rw [heq]
      exact ((integrable_norm_of_hasLaw (hY_law n hn) hK_int).const_mul (h j)).indicator hset
    have h1 := condExp_mul_indicator_parentIdx hY_meas hM_meas hY_indep hM_indep hYM_indep
      hj (hM_law n hn)
      (stronglyMeasurable_recursiveBoundProcess_processSigma h Y M (mem_Icc.mp hj).2)
      (integrable_recursiveBoundProcess h hM_meas hY_law hK_int j)
    have h2 := condExp_norm_mul_indicator_parentIdx (h j) hY_meas hM_meas hY_indep hM_indep
      hYM_indep (hY_law n hn) hj (hM_law n hn)
    exact (condExp_add hint1 hint2 (processSigma Y M n)).trans (h1.add h2)
  have hsum_ae :
      (∑ j ∈ Icc 1 n,
        P[recursiveBoundProcess h Y M j * I j + (fun ω ↦ h j * ‖Y n ω‖) * I j |
          processSigma Y M n]) =ᵐ[P]
      fun ω ↦ ∑ j ∈ Icc 1 n,
        ((n : ℝ)⁻¹ * recursiveBoundProcess h Y M j ω + (n : ℝ)⁻¹ * (h j * ∫ x, ‖x‖ ∂K)) := by
    have hterm_all : ∀ᵐ ω ∂P, ∀ j ∈ Icc 1 n,
        P[recursiveBoundProcess h Y M j * I j + (fun ω ↦ h j * ‖Y n ω‖) * I j |
          processSigma Y M n] ω =
        (n : ℝ)⁻¹ * recursiveBoundProcess h Y M j ω + (n : ℝ)⁻¹ * (h j * ∫ x, ‖x‖ ∂K) :=
      (ae_ball_iff (Finset.countable_toSet (Icc 1 n))).mpr hterm_ae
    filter_upwards [hterm_all] with ω hω
    rw [Finset.sum_apply]
    exact sum_congr rfl fun j hj ↦ hω j hj
  filter_upwards [hsum_ae] with ω hω
  rw [hω, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, ← recursiveAvgBoundProcess_def]

/-- Conditional expectation of $\tilde{J}_{n+1}$ given $\mathcal{F}_n$ (Section 3.3, line 201):
$\mathbb{E}[\tilde{J}_{n+1} \mid \mathcal{F}_n] = \tilde{J}_n + \tilde{c}_n$ almost surely for all
$n \in \mathbb{N}$. -/
theorem condExp_recursiveAvgBoundProcess_succ
    {K : Measure E} (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K) (n : ℕ) :
    P[recursiveAvgBoundProcess h Y M (n + 1) | processSigma Y M n] =ᵐ[P]
      fun ω ↦ recursiveAvgBoundProcess h Y M n ω + recursiveTightnessIncrement K h n := by
  rcases n with _ | n
  · have hzero : recursiveAvgBoundProcess h Y M 1 = 0 := by ext ω; simp
    rw [hzero, condExp_zero]
    exact ae_of_all _ fun ω ↦ by simp
  · have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have hrec : recursiveAvgBoundProcess h Y M (n + 1 + 1) =
        (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) • recursiveAvgBoundProcess h Y M (n + 1) +
          ((((n + 1 : ℕ) : ℝ) + 1)⁻¹) • recursiveBoundProcess h Y M (n + 1 + 1) := by
      ext ω
      exact recursiveAvgBoundProcess_succ h Y M hn1 ω
    have hJ_int : Integrable (recursiveAvgBoundProcess h Y M (n + 1)) P :=
      integrable_recursiveAvgBoundProcess h hM_meas hY_law hK_int (n + 1)
    have hU_int : Integrable (recursiveBoundProcess h Y M (n + 1 + 1)) P :=
      integrable_recursiveBoundProcess h hM_meas hY_law hK_int (n + 1 + 1)
    have hJ_cond : P[recursiveAvgBoundProcess h Y M (n + 1) | processSigma Y M (n + 1)] =
        recursiveAvgBoundProcess h Y M (n + 1) :=
      condExp_of_stronglyMeasurable (processSigma_le hY_meas hM_meas (n + 1))
        (stronglyMeasurable_recursiveAvgBoundProcess_processSigma h Y M le_rfl) hJ_int
    rw [hrec]
    refine (condExp_add (hJ_int.smul _) (hU_int.smul _) _).trans ?_
    filter_upwards [condExp_smul (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1))
        (recursiveAvgBoundProcess h Y M (n + 1)) (processSigma Y M (n + 1)),
      condExp_smul ((((n + 1 : ℕ) : ℝ) + 1)⁻¹)
        (recursiveBoundProcess h Y M (n + 1 + 1)) (processSigma Y M (n + 1)),
      condExp_recursiveBoundProcess_succ h hY_meas hM_meas hY_indep hM_indep hYM_indep
        hY_law hM_law hK_int hn1] with ω hω1 hω2 hω3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hω1 hω2 ⊢
    rw [hω1, hω2, hJ_cond, hω3, recursiveTightnessIncrement_of_one_le K h hn1]
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn1_ne : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn_ne, hn1_ne]
    ring

/-- The sequence $\tilde{S}_n = \tilde{J}_n + \sum_{k=n}^\infty \tilde{c}_k$ is a martingale with
respect to $\mathcal{F}_n$ (Section 3.3, lines 205–207). -/
theorem martingale_recursiveTightnessMartingale
    {K : Measure E} {h : ℕ → ℝ} {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_sum : Summable (fun n : ℕ ↦ h n / (n : ℝ)))
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K) :
    Martingale (recursiveTightnessMartingale K h Y M) (processFiltration hY_meas hM_meas) P := by
  have hsum_c : Summable (recursiveTightnessIncrement K h) :=
    summable_recursiveTightnessIncrement K hh_nonneg hh_sum
  have hadp : StronglyAdapted (processFiltration hY_meas hM_meas)
      (recursiveTightnessMartingale K h Y M) := fun n ↦
    (stronglyMeasurable_recursiveAvgBoundProcess_processSigma h Y M le_rfl).add_const _
  have hint : ∀ n, Integrable (recursiveTightnessMartingale K h Y M n) P := fun n ↦
    (integrable_recursiveAvgBoundProcess h hM_meas hY_law hK_int n).add
      (integrable_const _)
  refine martingale_nat hadp hint fun n ↦ ?_
  have hsum_shift : Summable (fun k : ℕ ↦ recursiveTightnessIncrement K h (k + n)) :=
    hsum_c.comp_injective (add_left_injective n)
  have htail : ∑' k : ℕ, recursiveTightnessIncrement K h (k + n) =
      recursiveTightnessIncrement K h n +
        ∑' k : ℕ, recursiveTightnessIncrement K h (k + (n + 1)) := by
    rw [hsum_shift.tsum_eq_zero_add]
    simp only [zero_add]
    congr 1
    exact tsum_congr fun k ↦ by ring_nf
  have hcond_const :
      P[fun _ : Ω ↦ ∑' k : ℕ, recursiveTightnessIncrement K h (k + (n + 1)) |
        processSigma Y M n] =
      fun _ : Ω ↦ ∑' k : ℕ, recursiveTightnessIncrement K h (k + (n + 1)) :=
    condExp_const (processSigma_le hY_meas hM_meas n) _
  have hcond_add := condExp_add
    (integrable_recursiveAvgBoundProcess h hM_meas hY_law hK_int (n + 1))
    (integrable_const (∑' k : ℕ, recursiveTightnessIncrement K h (k + (n + 1))))
    (processSigma Y M n)
  filter_upwards [hcond_add,
    condExp_recursiveAvgBoundProcess_succ h hY_meas hM_meas hY_indep hM_indep hYM_indep
      hY_law hM_law hK_int n] with ω hω1 hω2
  change recursiveAvgBoundProcess h Y M n ω +
      ∑' k : ℕ, recursiveTightnessIncrement K h (k + n) =
    P[recursiveAvgBoundProcess h Y M (n + 1) +
        (fun _ ↦ ∑' k : ℕ, recursiveTightnessIncrement K h (k + (n + 1))) |
      processSigma Y M n] ω
  rw [hω1, Pi.add_apply, hω2, hcond_const, htail, add_assoc]

/-- Almost-sure convergence of $\tilde{S}_n$ and $\tilde{J}_n$ to the same non-negative finite
limit $\tilde{S}(\omega)$ (Section 3.3, line 207). -/
theorem ae_tendsto_recursiveAvgBoundProcess
    {K : Measure E} {h : ℕ → ℝ} {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_sum : Summable (fun n : ℕ ↦ h n / (n : ℝ)))
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K) :
    ∀ᵐ ω ∂P, ∃ S : ℝ, 0 ≤ S ∧
      Tendsto (fun n ↦ recursiveTightnessMartingale K h Y M n ω) atTop (𝓝 S) ∧
      Tendsto (fun n ↦ recursiveAvgBoundProcess h Y M n ω) atTop (𝓝 S) := by
  have hmart := martingale_recursiveTightnessMartingale hh_nonneg hh_sum hY_meas hM_meas
    hY_indep hM_indep hYM_indep hY_law hM_law hK_int
  set c0 : ℝ := ∑' k : ℕ, recursiveTightnessIncrement K h k
  have hbdd : ∀ n : ℕ,
      eLpNorm (recursiveTightnessMartingale K h Y M n) 1 P ≤ (Real.toNNReal c0 : ℝ≥0∞) := by
    intro n
    have hint_n : Integrable (recursiveTightnessMartingale K h Y M n) P := hmart.integrable n
    have hnonneg_n : ∀ ω, 0 ≤ recursiveTightnessMartingale K h Y M n ω :=
      recursiveTightnessMartingale_nonneg K hh_nonneg Y M n
    have heq_int : ∫ ω, recursiveTightnessMartingale K h Y M n ω ∂P = c0 := by
      have hset_eq := hmart.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
      simp only [Measure.restrict_univ] at hset_eq
      rw [← hset_eq]
      simp [recursiveTightnessMartingale, c0]
    rw [eLpNorm_one_eq_lintegral_eNorm hint_n.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint_n]
    have hnorm_eq : (fun ω ↦ ‖recursiveTightnessMartingale K h Y M n ω‖) =
        recursiveTightnessMartingale K h Y M n := by
      ext ω
      exact Real.norm_of_nonneg (hnonneg_n ω)
    rw [hnorm_eq, heq_int]
    rfl
  have hae := hmart.submartingale.ae_tendsto_limitProcess
    ((iSup_le hbdd).trans_lt ENNReal.coe_lt_top)
  have htail := tendsto_tsum_nat_add_zero
    (summable_recursiveTightnessIncrement K hh_nonneg hh_sum)
  filter_upwards [hae] with ω hω
  set S : ℝ := (processFiltration hY_meas hM_meas).limitProcess
    (recursiveTightnessMartingale K h Y M) P ω
  have hS_nonneg : 0 ≤ S :=
    ge_of_tendsto hω (Eventually.of_forall fun n ↦
      recursiveTightnessMartingale_nonneg K hh_nonneg Y M n ω)
  have hJ_eq : (fun n ↦ recursiveAvgBoundProcess h Y M n ω) =
      fun n ↦ recursiveTightnessMartingale K h Y M n ω -
        ∑' k : ℕ, recursiveTightnessIncrement K h (k + n) := by
    ext n
    simp [recursiveTightnessMartingale]
  refine ⟨S, hS_nonneg, hω, ?_⟩
  rw [hJ_eq, ← sub_zero S]
  exact hω.sub htail

end RecursiveTightness

section AlmostSureTightness

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit mΩ in
/-- Pointwise Markov tail bound for the recursive predictive measure $\tilde{P}_n(\omega)$
(Section 3.3, lines 210–212): for $n \ge 1$ and $r > 0$,
$\tilde{P}_n(\omega).\mathrm{real}(\{z : r < \|z\|\}) \le
(\tilde{J}_n(\omega) + \frac{1}{n} \sum_{i=1}^n h_i \int \|y\|\,dK) / r$. -/
theorem measureReal_recursivePredMeasure_norm_gt_le
    (K : Measure E) [IsProbabilityMeasure K]
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    {h : ℕ → ℝ} (hh : ∀ k, 1 ≤ k → 0 ≤ h k)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) {r : ℝ} (hr : 0 < r) :
    (recursivePredMeasure K h (recursiveProcess h Y M) n ω).real {z : E | r < ‖z‖} ≤
      (recursiveAvgBoundProcess h Y M n ω +
        (n : ℝ)⁻¹ * (∑ i ∈ Icc 1 n, h i) * ∫ y, ‖y‖ ∂K) / r := by
  rw [le_div_iff₀ hr, mul_comm _ r]
  rw [measureReal_def, recursivePredMeasure_of_one_le K h (recursiveProcess h Y M) hn ω]
  simp only [smul_apply, sum_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _), ← mul_assoc,
    mul_comm r (n : ℝ)⁻¹, mul_assoc]
  have hsum : ∑ i ∈ Icc 1 n,
      r * (kdeKernelComponent K (recursiveProcess h Y M i ω) (h i) {z : E | r < ‖z‖}).toReal ≤
      ∑ i ∈ Icc 1 n, (recursiveBoundProcess h Y M i ω + h i * ∫ y, ‖y‖ ∂K) := by
    refine sum_le_sum fun i hi ↦ ?_
    rw [← measureReal_def]
    exact mul_measureReal_norm_gt_kdeKernelComponent_le K hK_int
      (norm_recursiveProcess_le_recursiveBoundProcess hh Y M i ω)
      (hh i (mem_Icc.mp hi).1) hr
  rw [← mul_sum] at hsum
  have hn_pos : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  calc (n : ℝ)⁻¹ *
        (r * ∑ i ∈ Icc 1 n,
          (kdeKernelComponent K (recursiveProcess h Y M i ω) (h i) {z : E | r < ‖z‖}).toReal)
      ≤ (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, (recursiveBoundProcess h Y M i ω + h i * ∫ y, ‖y‖ ∂K) :=
        mul_le_mul_of_nonneg_left hsum hn_pos
    _ = recursiveAvgBoundProcess h Y M n ω +
          (n : ℝ)⁻¹ * (∑ i ∈ Icc 1 n, h i) * ∫ y, ‖y‖ ∂K := by
        rw [sum_add_distrib, mul_add, ← recursiveAvgBoundProcess_def, ← sum_mul, mul_assoc]

/-- Almost surely, the sequence of KDE predictive measures $\{P_n(\omega)\}_{n \in \mathbb{N}}$
is tight (Section 3.2, line 194). -/
theorem ae_isTightMeasureSet_kdePredMeasure [ProperSpace E]
    {K : Measure E} [IsProbabilityMeasure K] {h : ℕ → ℝ} {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_anti : AntitoneOn h (Set.Ici 1))
    (hh_sum : Summable (fun n : ℕ ↦ h n / (n : ℝ)))
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K) :
    ∀ᵐ ω ∂P, IsTightMeasureSet
      (Set.range (fun n ↦ kdePredMeasure K h (kdeProcess h Y M) n ω)) := by
  have hh_zero : Tendsto h atTop (𝓝 0) :=
    tendsto_bandwidth_zero_of_antitone_of_summable hh_nonneg hh_anti hh_sum
  have hae := ae_tendsto_kdeAvgBoundProcess hh_nonneg hh_sum hY_meas hM_meas
    hY_indep hM_indep hYM_indep hY_law hM_law hK_int
  filter_upwards [hae] with ω ⟨S, _, _, hJ_lim⟩
  have ha_lim : Tendsto (fun n ↦ kdeAvgBoundProcess h Y M n ω + h n * ∫ y, ‖y‖ ∂K)
      atTop (𝓝 S) := by
    simpa using hJ_lim.add (hh_zero.mul_const (∫ y, ‖y‖ ∂K))
  have ha_nonneg : ∀ n, 1 ≤ n →
      0 ≤ kdeAvgBoundProcess h Y M n ω + h n * ∫ y, ‖y‖ ∂K := fun n hn ↦
    add_nonneg (kdeAvgBoundProcess_nonneg hh_nonneg Y M n ω)
      (mul_nonneg (hh_nonneg n hn) (integral_nonneg fun _ ↦ norm_nonneg _))
  exact isTightMeasureSet_range_of_measureReal_norm_gt_le
    (fun n ↦ kdePredMeasure K h (kdeProcess h Y M) n ω)
    ha_nonneg ha_lim
    (fun n hn r hr ↦ measureReal_kdePredMeasure_norm_gt_le K hK_int hh_nonneg Y M hn ω hr)

/-- Almost surely, the sequence of recursive predictive measures
$\{\tilde{P}_n(\omega)\}_{n \in \mathbb{N}}$ is tight (Section 3.3, line 212). -/
theorem ae_isTightMeasureSet_recursivePredMeasure [ProperSpace E]
    {K : Measure E} [IsProbabilityMeasure K] {h : ℕ → ℝ} {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_sum : Summable (fun n : ℕ ↦ h n / (n : ℝ)))
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K) :
    ∀ᵐ ω ∂P, IsTightMeasureSet
      (Set.range (fun n ↦ recursivePredMeasure K h (recursiveProcess h Y M) n ω)) := by
  have hh_avg_zero := tendsto_avg_bandwidth_zero hh_nonneg hh_sum
  have hae := ae_tendsto_recursiveAvgBoundProcess hh_nonneg hh_sum hY_meas hM_meas
    hY_indep hM_indep hYM_indep hY_law hM_law hK_int
  filter_upwards [hae] with ω ⟨S, _, _, hJ_lim⟩
  have ha_lim : Tendsto
      (fun n ↦ recursiveAvgBoundProcess h Y M n ω +
        ((n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, h i) * ∫ y, ‖y‖ ∂K)
      atTop (𝓝 S) := by
    simpa using hJ_lim.add (hh_avg_zero.mul_const (∫ y, ‖y‖ ∂K))
  have ha_nonneg : ∀ n, 1 ≤ n →
      0 ≤ recursiveAvgBoundProcess h Y M n ω +
        ((n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, h i) * ∫ y, ‖y‖ ∂K := fun n _ ↦
    add_nonneg (recursiveAvgBoundProcess_nonneg hh_nonneg Y M n ω)
      (mul_nonneg
        (mul_nonneg (by positivity) (sum_nonneg fun i hi ↦ hh_nonneg i (mem_Icc.mp hi).1))
        (integral_nonneg fun _ ↦ norm_nonneg _))
  exact isTightMeasureSet_range_of_measureReal_norm_gt_le
    (fun n ↦ recursivePredMeasure K h (recursiveProcess h Y M) n ω)
    ha_nonneg ha_lim
    (fun n hn r hr ↦ measureReal_recursivePredMeasure_norm_gt_le K hK_int hh_nonneg Y M hn ω hr)

end AlmostSureTightness

end Papers.arxiv_2605_14008
