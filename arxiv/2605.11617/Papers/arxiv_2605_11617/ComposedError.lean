module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phu-Hoa Pham, Chi-Nguyen Tran, Nguyen Lam
   Phu Quy, Dao Sy Duy Minh, Huynh Trung Kiet, Long Tran-Thanh, "MIST: Reliable Streaming
   Decision Trees for Online Class-Incremental Learning via McDiarmid Bound", arXiv:2605.11617
   (v3), https://arxiv.org/abs/2605.11617. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2605_11617.GiniDefs
public import Papers.arxiv_2605_11617.GiniSensitivity
public import Papers.arxiv_2605_11617.SplitCriterion
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Composed Split Error, Lipschitz Repairs, and Optimization Displacement

Formalizes the routing-count Lipschitz lemma, the composed statistical-plus-sketch split error
bound, Case-1 counterexamples and sharp repairs for threshold Lipschitzness and Gaussian
median quantile displacement, the finite-sample expectation vs. population Gini bias bound,
the optimization displacement corollary, and a joint non-vacuity witness on a Gaussian mixture,
verified under standard Lean axioms.

## Main declarations

- Routing-count Lipschitz bounds: `abs_purityTerm_sub_le`, `abs_popGiniGain_sub_le_two_div`,
  `lem_routing_lipschitz`, `abs_countGiniGain_sub_giniSplitGain_le_two_div`,
  `abs_countGiniGain_sub_giniSplitGain_le`, `abs_giniSplitGain_sub_of_reroute`.
- Composed split error: `empLeftFrac`, `sketchGiniGain`,
  `abs_sketchGiniGain_sub_giniSplitGain_le_two_mul`, `abs_sketchGiniGain_sub_giniSplitGain_le`,
  `thm_composed_uniform`, `thm_composed`, `thm_composed_prod`.
- Counterexamples and sharp repairs: `not_lipschitz_empirical_giniSplitGain_of_n`,
  `not_lipschitz_empirical_giniSplitGain`, `gaussianLeftMass`, `gaussianPopGiniGain`,
  `abs_gaussianPopGiniGain_sub_le_two_div`, `lipschitzWith_gaussianPopGiniGain_two`,
  `lipschitzWith_gaussianPopGiniGain`, `gaussian_median_displacement_gt_sqrt_two_pi`,
  `gaussian_median_displacement_le_of_bound`, `one_quarter_lt_cdf_gaussianReal_one_sub_half`,
  `gaussian_median_displacement_le_of_le_quarter`, `gaussianPopGiniGain_displacement_le`,
  `abs_expected_giniSplitGain_sub_popGiniGain_le`, `cor_opt_displacement`.
- Joint non-vacuity witness: `composedError_nonvacuous`.

## Source correspondence

`arXiv:2605.11617v3`:
- `sections/appendix.tex:1085-1097`: `lem_routing_lipschitz`,
  `abs_popGiniGain_sub_le_two_div`, `abs_countGiniGain_sub_giniSplitGain_le`,
  `abs_giniSplitGain_sub_of_reroute`.
- `sections/theory.tex:46-66` and
  `sections/appendix.tex:1142-1169`: `thm_composed_uniform`,
  `thm_composed`, `thm_composed_prod`.
- `sections/appendix.tex:1066-1083`:
  `not_lipschitz_empirical_giniSplitGain`, `lipschitzWith_gaussianPopGiniGain`.
- `sections/theory.tex:68-91` and
  `sections/appendix.tex:1171-1270`:
  `gaussian_median_displacement_gt_sqrt_two_pi`, `gaussian_median_displacement_le_of_le_quarter`,
  `gaussianPopGiniGain_displacement_le`, `cor_opt_displacement`.

## Formalization notes

Two statements in the source manuscript require Case-1 repairs:
1. `sections/appendix.tex:1066-1083`: for a fixed finite sample
   `S`, `v ↦ giniSplitGain (thresholdPred feat v) S` is a step function and is not Lipschitz
   for any constant (`not_lipschitz_empirical_giniSplitGain`); the sharp Lipschitz property holds
   for the Gaussian population Gini split gain `gaussianPopGiniGain` with constant
   `2 / (σ_min * √(2π))` (`abs_gaussianPopGiniGain_sub_le_two_div`).
2. `sections/theory.tex:83` and `sections/appendix.tex:1196-1224`: the non-asymptotic quantile
   displacement bound `|qhat - μ| ≤ ε * σ * √(2π)` fails for every `ε > 0`
   (`gaussian_median_displacement_gt_sqrt_two_pi`); for `0 ≤ ε ≤ 1 / 4`, the sharp non-asymptotic
   factor `exp(1 / 2) < 2` gives `|qhat - μ| ≤ 2 * ε * σ * √(2π)`
   (`gaussian_median_displacement_le_of_le_quarter`), yielding `4 * κ * ε_sketch` in
   `gaussianPopGiniGain_displacement_le`. Additionally, `E[giniSplitGain]` differs from
   `popGiniGain` by up to `2 / n` (`abs_expected_giniSplitGain_sub_popGiniGain_le`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Papers.arxiv_2605_11617

/-! ### Real-valued routing-count Lipschitz bounds -/

section RoutingLipschitz

private lemma sum_sq_le_sq_sum_finset {C : Type*} (s : Finset C) (f : C → ℝ)
    (hf : ∀ c ∈ s, 0 ≤ f c) : ∑ c ∈ s, f c ^ 2 ≤ (∑ c ∈ s, f c) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ c ∈ s, 0 ≤ f c := fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    have hsum_nn := Finset.sum_nonneg hfs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]; nlinarith [ih hfs]

private lemma purityTerm_update_abs_sub_le {C : Type*} [Fintype C] [DecidableEq C]
    (u : C → ℝ) (hu : ∀ c, 0 ≤ u c) (c₀ : C) {y : ℝ} (hy : 0 ≤ y) :
    |purityTerm (Function.update u c₀ y) - purityTerm u| ≤ |y - u c₀| := by
  let x := u c₀; let A := ∑ c ∈ Finset.univ.erase c₀, u c
  let R := ∑ c ∈ Finset.univ.erase c₀, u c ^ 2; let u' := Function.update u c₀ y
  have hx : 0 ≤ x := hu c₀; have hA_nn : 0 ≤ A := Finset.sum_nonneg fun c _ ↦ hu c
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun c _ ↦ sq_nonneg (u c)
  have hR_le : R ≤ A ^ 2 := sum_sq_le_sq_sum_finset _ u fun c _ ↦ hu c
  have hupd : ∀ c ∈ Finset.univ.erase c₀, u' c = u c := fun c hc ↦
    Function.update_of_ne (Finset.mem_erase.mp hc).1 y u
  have hsum_u : ∑ c, u c = A + x :=
    (Finset.add_sum_erase Finset.univ u (Finset.mem_univ c₀)).symm.trans (add_comm _ _)
  have hsq_u : ∑ c, u c ^ 2 = R + x ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun c ↦ u c ^ 2) (Finset.mem_univ c₀)).symm.trans
      (add_comm _ _)
  have hsum_u' : ∑ c, u' c = A + y := by
    rw [← Finset.add_sum_erase Finset.univ u' (Finset.mem_univ c₀),
      show u' c₀ = y from Function.update_self _ _ _, Finset.sum_congr rfl hupd, add_comm]
  have hsq_u' : ∑ c, u' c ^ 2 = R + y ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun c ↦ u' c ^ 2) (Finset.mem_univ c₀),
      show u' c₀ = y from Function.update_self _ _ _,
      Finset.sum_congr rfl fun c hc ↦ by rw [hupd c hc], add_comm]
  change |purityTerm u' - purityTerm u| ≤ |y - x|
  by_cases hA0 : A = 0
  · have hR0 : R = 0 := le_antisymm (by rw [hA0] at hR_le; simpa using hR_le) hR_nn
    have hpt : ∀ (w : C → ℝ) (z : ℝ), ∑ c, w c = A + z → ∑ c, w c ^ 2 = R + z ^ 2 →
        purityTerm w = z := fun w z hs hq ↦ by
      by_cases hz0 : z = 0
      · rw [purityTerm_of_sum_eq_zero (by rw [hs, hA0, hz0, add_zero]), hz0]
      · rw [purityTerm_of_sum_ne_zero (by rw [hs, hA0, zero_add]; exact hz0),
          hs, hq, hA0, hR0, zero_add, zero_add, sq, mul_div_cancel_right₀ _ hz0]
    rw [hpt u' y hsum_u' hsq_u', hpt u x hsum_u hsq_u]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have ⟨hAx_pos, hAy_pos⟩ : 0 < A + x ∧ 0 < A + y := ⟨by linarith, by linarith⟩
    rw [purityTerm_of_sum_ne_zero (by rw [hsum_u']; exact hAy_pos.ne'),
      purityTerm_of_sum_ne_zero (by rw [hsum_u]; exact hAx_pos.ne'), hsum_u', hsq_u', hsum_u,
      hsq_u, show (R + y ^ 2) / (A + y) - (R + x ^ 2) / (A + x) =
          (y - x) * (A * (y + x) + x * y - R) / ((A + x) * (A + y)) by
        field_simp [hAx_pos.ne', hAy_pos.ne']; ring,
      abs_div, abs_mul, abs_of_pos (mul_pos hAx_pos hAy_pos),
      div_le_iff₀ (mul_pos hAx_pos hAy_pos)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (abs_nonneg _)

/-- The purity term `(∑ c, u c ^ 2) / ∑ c, u c` is 1-Lipschitz in `ℓ¹` on nonnegative count
vectors. -/
theorem abs_purityTerm_sub_le {C : Type*} [Fintype C]
    {u v : C → ℝ} (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) :
    |purityTerm u - purityTerm v| ≤ ∑ c, |u c - v c| := by
  classical
  have hstep : ∀ s : Finset C,
      |purityTerm (fun c ↦ if c ∈ s then u c else v c) - purityTerm v| ≤
        ∑ c ∈ s, |u c - v c| := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      let w : C → ℝ := fun c ↦ if c ∈ s then u c else v c
      have hw : ∀ c, 0 ≤ w c := fun c ↦ by dsimp [w]; split_ifs <;> [exact hu c; exact hv c]
      rw [show (fun c ↦ if c ∈ insert a s then u c else v c) = Function.update w a (u a) by
          ext c; by_cases hca : c = a <;> simp [w, hca], Finset.sum_insert ha]
      calc |purityTerm (Function.update w a (u a)) - purityTerm v|
          ≤ |purityTerm (Function.update w a (u a)) - purityTerm w| +
              |purityTerm w - purityTerm v| := abs_sub_le _ _ _
        _ ≤ |u a - w a| + ∑ c ∈ s, |u c - v c| :=
            add_le_add (purityTerm_update_abs_sub_le w hw a (hu a)) ih
        _ = |u a - v a| + ∑ c ∈ s, |u c - v c| := by simp [w, ha]
  simpa using hstep Finset.univ

/-- Sharp `2 / ∑ π` Lipschitz bound for `popGiniGain` as a function of left-child masses `qL`
with fixed parent totals `π`. -/
theorem abs_popGiniGain_sub_le_two_div {C : Type*} [Fintype C]
    {π qL qL' : C → ℝ} (hπ : 0 < ∑ c, π c)
    (hqL : ∀ c, 0 ≤ qL c ∧ qL c ≤ π c) (hqL' : ∀ c, 0 ≤ qL' c ∧ qL' c ≤ π c) :
    |popGiniGain π qL' - popGiniGain π qL| ≤ (2 / ∑ c, π c) * ∑ c, |qL' c - qL c| := by
  set N := ∑ c, π c
  have hsum : ∀ q : C → ℝ, ∑ c, q c + ∑ c, (fun c ↦ π c - q c) c = N := fun q ↦ by
    simp only [← Finset.sum_add_distrib, add_sub_cancel, N]
  have hadd : ∀ q : C → ℝ, q + (fun c ↦ π c - q c) = π := fun q ↦ by ext c; simp
  have hm1 := sum_mul_countGiniGain (fun c ↦ (hqL' c).1) (fun c ↦ sub_nonneg.mpr (hqL' c).2)
  have hm2 := sum_mul_countGiniGain (fun c ↦ (hqL c).1) (fun c ↦ sub_nonneg.mpr (hqL c).2)
  rw [hsum qL', hadd qL'] at hm1; rw [hsum qL, hadd qL] at hm2
  rw [popGiniGain_def, popGiniGain_def, show π - qL' = fun c ↦ π c - qL' c from rfl,
    show π - qL = fun c ↦ π c - qL c from rfl]
  have hbound :
      N * |countGiniGain qL' (fun c ↦ π c - qL' c) - countGiniGain qL (fun c ↦ π c - qL c)| ≤
        2 * ∑ c, |qL' c - qL c| := by
    calc N * |countGiniGain qL' (fun c ↦ π c - qL' c) -
          countGiniGain qL (fun c ↦ π c - qL c)|
        = |(purityTerm qL' - purityTerm qL) +
            (purityTerm (fun c ↦ π c - qL' c) - purityTerm (fun c ↦ π c - qL c))| := by
          rw [← abs_of_pos hπ, ← abs_mul]; congr 1; linarith
      _ ≤ |purityTerm qL' - purityTerm qL| +
            |purityTerm (fun c ↦ π c - qL' c) - purityTerm (fun c ↦ π c - qL c)| :=
          abs_add_le _ _
      _ ≤ (∑ c, |qL' c - qL c|) + ∑ c, |(π c - qL' c) - (π c - qL c)| :=
          add_le_add (abs_purityTerm_sub_le (fun c ↦ (hqL' c).1) (fun c ↦ (hqL c).1))
            (abs_purityTerm_sub_le (fun c ↦ sub_nonneg.mpr (hqL' c).2)
              (fun c ↦ sub_nonneg.mpr (hqL c).2))
      _ = 2 * ∑ c, |qL' c - qL c| := by
          rw [Finset.sum_congr rfl fun c _ ↦ show |(π c - qL' c) - (π c - qL c)| = |qL' c - qL c|
            by rw [show π c - qL' c - (π c - qL c) = -(qL' c - qL c) by ring, abs_neg], two_mul]
  rw [← le_div_iff₀' hπ] at hbound; simpa [mul_div_assoc', div_mul_eq_mul_div] using hbound

/-- Population Gini split gain is Lipschitz with constant `4 / ∑ π` in the `ℓ¹` perturbation of
left-child routing masses for fixed parent class totals `π`. -/
theorem lem_routing_lipschitz {C : Type*} [Fintype C]
    {π qL qL' : C → ℝ} (hπ : 0 < ∑ c, π c)
    (hqL : ∀ c, 0 ≤ qL c ∧ qL c ≤ π c) (hqL' : ∀ c, 0 ≤ qL' c ∧ qL' c ≤ π c) :
    |popGiniGain π qL' - popGiniGain π qL| ≤ (4 / ∑ c, π c) * ∑ c, |qL' c - qL c| :=
  (abs_popGiniGain_sub_le_two_div hπ hqL hqL').trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hπ.le)
      (Finset.sum_nonneg fun c _ ↦ abs_nonneg _))

/-- Sharp `2 / n` bound comparing a real-valued left-count estimate `cntL'` (with fixed parent
class counts from `S`) against empirical `giniSplitGain`. -/
theorem abs_countGiniGain_sub_giniSplitGain_le_two_div {n : ℕ} (hn : 0 < n) {X C : Type*}
    [Fintype C] [DecidableEq C] (isLeft : X → Bool) (S : Fin n → X × C)
    (cntL' : C → ℝ) (hcntL' : ∀ c, 0 ≤ cntL' c ∧ cntL' c ≤ (classCount S c : ℝ)) :
    |countGiniGain cntL' (fun c ↦ (classCount S c : ℝ) - cntL' c) - giniSplitGain isLeft S| ≤
      (2 / (n : ℝ)) * ∑ c, |cntL' c - (leftClassCount isLeft S c : ℝ)| := by
  let π : C → ℝ := fun c ↦ (classCount S c : ℝ)
  let qL : C → ℝ := fun c ↦ (leftClassCount isLeft S c : ℝ)
  have hsum_pi : ∑ c, π c = (n : ℝ) := by dsimp [π]; exact_mod_cast sum_classCount_eq S
  have hqL_bounds : ∀ c, 0 ≤ qL c ∧ qL c ≤ π c := fun c ↦ ⟨Nat.cast_nonneg _, by
    dsimp [qL, π]
    exact_mod_cast (leftClassCount_add_rightClassCount isLeft S c ▸ Nat.le_add_right _ _)⟩
  have hpopS : popGiniGain π qL = giniSplitGain isLeft S := by
    rw [popGiniGain_def, giniSplitGain_def]; congr 1; ext c; simp only [Pi.sub_apply, π, qL]
    have hreal : (leftClassCount isLeft S c : ℝ) + (rightClassCount isLeft S c : ℝ) =
        (classCount S c : ℝ) := by exact_mod_cast leftClassCount_add_rightClassCount isLeft S c
    linarith
  rw [show (fun c ↦ (classCount S c : ℝ) - cntL' c) = π - cntL' from rfl,
    ← popGiniGain_def π cntL', ← hpopS]
  simpa [hsum_pi, qL] using abs_popGiniGain_sub_le_two_div
    (by rw [hsum_pi]; exact Nat.cast_pos.mpr hn) hqL_bounds hcntL'

/-- Routing-count `4 / n` bound comparing a real-valued left-count estimate `cntL'` against
empirical `giniSplitGain`. -/
theorem abs_countGiniGain_sub_giniSplitGain_le {n : ℕ} (hn : 0 < n) {X C : Type*}
    [Fintype C] [DecidableEq C] (isLeft : X → Bool) (S : Fin n → X × C)
    (cntL' : C → ℝ) (hcntL' : ∀ c, 0 ≤ cntL' c ∧ cntL' c ≤ (classCount S c : ℝ)) :
    |countGiniGain cntL' (fun c ↦ (classCount S c : ℝ) - cntL' c) - giniSplitGain isLeft S| ≤
      (4 / (n : ℝ)) * ∑ c, |cntL' c - (leftClassCount isLeft S c : ℝ)| :=
  (abs_countGiniGain_sub_giniSplitGain_le_two_div hn isLeft S cntL' hcntL').trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun c _ ↦ abs_nonneg _))

/-- Rerouting samples between predicates `isLeft` and `isLeft'` on a fixed sample `S` changes
`giniSplitGain` by at most `(4 / n)` times both the `ℓ¹` left-count difference and the number
of rerouted samples. -/
theorem abs_giniSplitGain_sub_of_reroute {n : ℕ} (hn : 0 < n) {X C : Type*}
    [Fintype C] [DecidableEq C] (isLeft isLeft' : X → Bool) (S : Fin n → X × C) :
    |giniSplitGain isLeft' S - giniSplitGain isLeft S| ≤
        (4 / (n : ℝ)) *
          ∑ c, |(leftClassCount isLeft' S c : ℝ) - (leftClassCount isLeft S c : ℝ)| ∧
      |giniSplitGain isLeft' S - giniSplitGain isLeft S| ≤
        (4 / (n : ℝ)) *
          ((Finset.univ.filter fun i ↦ isLeft' (S i).1 ≠ isLeft (S i).1).card : ℝ) := by
  have h1 : |giniSplitGain isLeft' S - giniSplitGain isLeft S| ≤ (4 / (n : ℝ)) *
      ∑ c, |(leftClassCount isLeft' S c : ℝ) - (leftClassCount isLeft S c : ℝ)| := by
    rw [show giniSplitGain isLeft' S = countGiniGain (fun c ↦ (leftClassCount isLeft' S c : ℝ))
        (fun c ↦ (classCount S c : ℝ) - (leftClassCount isLeft' S c : ℝ)) by
      rw [giniSplitGain_def]; congr 1; ext c
      have : (leftClassCount isLeft' S c : ℝ) + (rightClassCount isLeft' S c : ℝ) =
          (classCount S c : ℝ) := by exact_mod_cast leftClassCount_add_rightClassCount _ _ _
      linarith]
    exact abs_countGiniGain_sub_giniSplitGain_le hn isLeft S _ fun c ↦ ⟨Nat.cast_nonneg _,
      by exact_mod_cast (leftClassCount_add_rightClassCount isLeft' S c ▸ Nat.le_add_right _ _)⟩
  have hsum_le : ∑ c, |(leftClassCount isLeft' S c : ℝ) - (leftClassCount isLeft S c : ℝ)| ≤
      ((Finset.univ.filter fun i ↦ isLeft' (S i).1 ≠ isLeft (S i).1).card : ℝ) := by
    calc ∑ c : C, |(leftClassCount isLeft' S c : ℝ) - (leftClassCount isLeft S c : ℝ)|
        ≤ ∑ c : C, ∑ i : Fin n,
            if (S i).2 = c ∧ isLeft' (S i).1 ≠ isLeft (S i).1 then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun c _ ↦ by
            rw [show (leftClassCount isLeft' S c : ℝ) - (leftClassCount isLeft S c : ℝ) =
                ∑ i : Fin n, ((if isLeft' (S i).1 = true ∧ (S i).2 = c then (1 : ℝ) else 0) -
                  (if isLeft (S i).1 = true ∧ (S i).2 = c then (1 : ℝ) else 0)) by
              simp only [leftClassCount_def, Finset.card_filter, Finset.sum_sub_distrib]
              push_cast; rfl]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            by_cases hc : (S i).2 = c
            · cases isLeft' (S i).1 <;> cases isLeft (S i).1 <;> simp [hc]
            · simp [hc]
      _ = ∑ i : Fin n, if isLeft' (S i).1 ≠ isLeft (S i).1 then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
            by_cases hne : isLeft' (S i).1 ≠ isLeft (S i).1 <;> simp [hne, eq_comm]
      _ = ((Finset.univ.filter fun i ↦ isLeft' (S i).1 ≠ isLeft (S i).1).card : ℝ) := by
          simp [Finset.card_filter]
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))⟩

end RoutingLipschitz

/-! ### Composed split error with sketched quantile ranks -/

section ComposedError

/-- Empirical fraction of class-`c` samples in `S` routed left by `isLeft`, returning `0` when
class `c` has zero samples. -/
def empLeftFrac {n : ℕ} {X C : Type*} [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) (c : C) : ℝ :=
  if classCount S c = 0 then 0 else (leftClassCount isLeft S c : ℝ) / (classCount S c : ℝ)

/-- Definitional unfolding of `empLeftFrac`. -/
theorem empLeftFrac_def {n : ℕ} {X C : Type*} [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) (c : C) :
    empLeftFrac isLeft S c = if classCount S c = 0 then 0
      else (leftClassCount isLeft S c : ℝ) / (classCount S c : ℝ) := by rfl

/-- `empLeftFrac` is nonnegative. -/
theorem empLeftFrac_nonneg {n : ℕ} {X C : Type*} [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) (c : C) : 0 ≤ empLeftFrac isLeft S c := by
  rw [empLeftFrac_def]; split_ifs <;> positivity

/-- `empLeftFrac` is at most `1`. -/
theorem empLeftFrac_le_one {n : ℕ} {X C : Type*} [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) (c : C) : empLeftFrac isLeft S c ≤ 1 := by
  rw [empLeftFrac_def]; split_ifs with h
  · norm_num
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr (by
      exact_mod_cast (leftClassCount_add_rightClassCount isLeft S c ▸ Nat.le_add_right _ _))

/-- Multiplying `classCount` by `empLeftFrac` recovers `leftClassCount`. -/
theorem classCount_mul_empLeftFrac {n : ℕ} {X C : Type*} [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) (c : C) :
    (classCount S c : ℝ) * empLeftFrac isLeft S c = (leftClassCount isLeft S c : ℝ) := by
  rw [empLeftFrac_def]; split_ifs with h
  · have hle := leftClassCount_add_rightClassCount isLeft S c ▸
      Nat.le_add_right (leftClassCount isLeft S c) (rightClassCount isLeft S c)
    have h0 : leftClassCount isLeft S c = 0 := by omega
    simp [h, h0]
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)

/-- Sketched Gini split gain computed from per-class left-routing fraction estimates
`sketchFrac : C → ℝ`. -/
def sketchGiniGain {n : ℕ} {X C : Type*} [Fintype C] [DecidableEq C]
    (S : Fin n → X × C) (sketchFrac : C → ℝ) : ℝ :=
  countGiniGain
    (fun c ↦ (classCount S c : ℝ) * sketchFrac c)
    (fun c ↦ (classCount S c : ℝ) * (1 - sketchFrac c))

/-- Definitional unfolding of `sketchGiniGain`. -/
theorem sketchGiniGain_def {n : ℕ} {X C : Type*} [Fintype C] [DecidableEq C]
    (S : Fin n → X × C) (sketchFrac : C → ℝ) :
    sketchGiniGain S sketchFrac = countGiniGain
      (fun c ↦ (classCount S c : ℝ) * sketchFrac c)
      (fun c ↦ (classCount S c : ℝ) * (1 - sketchFrac c)) := by rfl

/-- Sharp `2 * ε_sketch` bound between sketched Gini split gain and empirical Gini split gain
under per-class rank error at most `ε_sketch`. -/
theorem abs_sketchGiniGain_sub_giniSplitGain_le_two_mul {n : ℕ} (hn : 0 < n) {X C : Type*}
    [Fintype C] [DecidableEq C] (isLeft : X → Bool) (S : Fin n → X × C)
    (sketchFrac : C → ℝ) (h01 : ∀ c, 0 ≤ sketchFrac c ∧ sketchFrac c ≤ 1)
    {ε_sketch : ℝ}
    (herr : ∀ c, classCount S c ≠ 0 → |sketchFrac c - empLeftFrac isLeft S c| ≤ ε_sketch) :
    |sketchGiniGain S sketchFrac - giniSplitGain isLeft S| ≤ 2 * ε_sketch := by
  let cntL' : C → ℝ := fun c ↦ (classCount S c : ℝ) * sketchFrac c
  have hsum_err : ∑ c, |cntL' c - (leftClassCount isLeft S c : ℝ)| ≤ (n : ℝ) * ε_sketch := by
    refine (Finset.sum_le_sum fun c _ ↦ ?_).trans_eq (by
      rw [← Finset.sum_mul, show (∑ c : C, (classCount S c : ℝ)) = n by
        exact_mod_cast sum_classCount_eq S])
    rw [← classCount_mul_empLeftFrac isLeft S c]
    dsimp [cntL']; rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    by_cases hc : classCount S c = 0
    · simp [hc]
    · exact mul_le_mul_of_nonneg_left (herr c hc) (Nat.cast_nonneg _)
  have hlip := abs_countGiniGain_sub_giniSplitGain_le_two_div hn isLeft S cntL' fun c ↦
    ⟨mul_nonneg (Nat.cast_nonneg _) (h01 c).1,
      mul_le_of_le_one_right (Nat.cast_nonneg _) (h01 c).2⟩
  rw [show countGiniGain cntL' (fun c ↦ (classCount S c : ℝ) - cntL' c) =
      sketchGiniGain S sketchFrac by rw [sketchGiniGain_def]; congr 1; ext c; dsimp [cntL']; ring]
    at hlip
  exact hlip.trans ((mul_le_mul_of_nonneg_left hsum_err (by positivity)).trans_eq
    (by field_simp [(Nat.cast_pos.mpr hn).ne']))

/-- Routing-Lipschitz `4 * ε_sketch` bound between sketched Gini split gain and empirical Gini
split gain under per-class rank error at most `ε_sketch`. -/
theorem abs_sketchGiniGain_sub_giniSplitGain_le {n : ℕ} (hn : 0 < n) {X C : Type*}
    [Fintype C] [DecidableEq C] (isLeft : X → Bool) (S : Fin n → X × C)
    (sketchFrac : C → ℝ) (h01 : ∀ c, 0 ≤ sketchFrac c ∧ sketchFrac c ≤ 1)
    {ε_sketch : ℝ} (hε : 0 ≤ ε_sketch)
    (herr : ∀ c, classCount S c ≠ 0 → |sketchFrac c - empLeftFrac isLeft S c| ≤ ε_sketch) :
    |sketchGiniGain S sketchFrac - giniSplitGain isLeft S| ≤ 4 * ε_sketch :=
  (abs_sketchGiniGain_sub_giniSplitGain_le_two_mul hn isLeft S sketchFrac h01 herr).trans
    (by linarith)

private lemma badSample_compl_inter_prob_ge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n d m : ℕ} {δ δ_sketch : ℝ} {X C ι : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : Fin n → Measure (X × C)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Ω → Fin n → X × C) (hS : MeasurePreserving S P (Measure.pi μ))
    (cands : Finset ι) (pred : ι → X → Bool) (hpred : ∀ p ∈ cands, Measurable (pred p))
    (E_sk : Set Ω) (hE_sk_meas : MeasurableSet E_sk) (hE_sk : 1 - δ_sketch ≤ P.real E_sk)
    (hn : 0 < n) (hd : 1 ≤ d) (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcands : cands.card ≤ d * m) :
    let badSample : Set (Fin n → X × C) :=
      {S' : Fin n → X × C | ∃ p ∈ cands, perTailRadius n d m δ ≤
        |giniSplitGain (pred p) S' - ∫ y, giniSplitGain (pred p) y ∂Measure.pi μ|}
    1 - δ - δ_sketch ≤ P.real ((S ⁻¹' badSample)ᶜ ∩ E_sk) := by
  dsimp only
  let badSample : Set (Fin n → X × C) :=
    {S' : Fin n → X × C | ∃ p ∈ cands, perTailRadius n d m δ ≤
      |giniSplitGain (pred p) S' - ∫ y, giniSplitGain (pred p) y ∂Measure.pi μ|}
  have hbad_meas : MeasurableSet badSample := by
    rw [show badSample = ⋃ p ∈ cands, {S' : Fin n → X × C | perTailRadius n d m δ ≤
        |giniSplitGain (pred p) S' - ∫ y, giniSplitGain (pred p) y ∂Measure.pi μ|} by
      ext S'; simp [badSample]]
    exact Finset.measurableSet_biUnion cands fun p hp ↦ measurableSet_Ici.preimage
      (continuous_abs.measurable.comp
        ((measurable_giniSplitGain (hpred p hp)).sub measurable_const))
  have hbad_le := measureReal_exists_abs_giniSplitGain_sub_integral_ge_le μ cands pred hpred hn
    hd hm hδ0 (by nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd,
      show (1 : ℝ) ≤ m by exact_mod_cast hm]) hcands
  let B : Set Ω := S ⁻¹' badSample
  have hB_le : P.real B ≤ δ := by
    rwa [show P.real B = (Measure.pi μ).real badSample by
      simp only [B, measureReal_def]; rw [hS.measure_preimage hbad_meas.nullMeasurableSet]]
  have hcompl := measureReal_compl (μ := P)
    ((hbad_meas.preimage hS.measurable).compl.inter hE_sk_meas)
  rw [probReal_univ, show (Bᶜ ∩ E_sk)ᶜ = B ∪ E_skᶜ by ext ω; simp] at hcompl
  have hEc : P.real E_skᶜ ≤ δ_sketch := by
    rw [measureReal_compl hE_sk_meas, probReal_univ]; linarith
  linarith [measureReal_union_le (μ := P) B E_skᶜ]

/-- Uniform composed split error over a finite candidate split family `cands` of cardinality at
most `d * m`: combining McDiarmid concentration (`perTailRadius`) with per-class sketch rank
error `ε_sketch` on an event `E_sk` of probability at least `1 - δ_sketch`. -/
theorem thm_composed_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n d m : ℕ} {δ δ_sketch ε_sketch : ℝ} {X C ι : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : Fin n → Measure (X × C)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Ω → Fin n → X × C) (hS : MeasurePreserving S P (Measure.pi μ))
    (cands : Finset ι) (pred : ι → X → Bool) (hpred : ∀ p ∈ cands, Measurable (pred p))
    (sketchFrac : Ω → ι → C → ℝ)
    (E_sk : Set Ω) (hE_sk_meas : MeasurableSet E_sk) (hE_sk : 1 - δ_sketch ≤ P.real E_sk)
    (hE_sk_bounds : ∀ ω ∈ E_sk, ∀ p ∈ cands, ∀ c, 0 ≤ sketchFrac ω p c ∧ sketchFrac ω p c ≤ 1)
    (hE_sk_err : ∀ ω ∈ E_sk, ∀ p ∈ cands, ∀ c, classCount (S ω) c ≠ 0 →
      |sketchFrac ω p c - empLeftFrac (pred p) (S ω) c| ≤ ε_sketch)
    (hn : 0 < n) (hd : 1 ≤ d) (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε_sk0 : 0 ≤ ε_sketch) (hcands : cands.card ≤ d * m) :
    1 - δ - δ_sketch ≤
      P.real {ω | ∀ p ∈ cands,
        |sketchGiniGain (S ω) (sketchFrac ω p) -
            ∫ S', giniSplitGain (pred p) S' ∂Measure.pi μ| ≤
          perTailRadius n d m δ + 4 * ε_sketch} := by
  refine (badSample_compl_inter_prob_ge P μ S hS cands pred hpred E_sk hE_sk_meas hE_sk
    hn hd hm hδ0 hδ1 hcands).trans (measureReal_mono fun ω ⟨hωB, hωE⟩ p hp ↦ ?_)
  have hstat : |giniSplitGain (pred p) (S ω) -
      ∫ S', giniSplitGain (pred p) S' ∂Measure.pi μ| < perTailRadius n d m δ := by
    by_contra hnot; exact hωB ⟨p, hp, not_lt.mp hnot⟩
  have hsk := abs_sketchGiniGain_sub_giniSplitGain_le hn (pred p) (S ω) (sketchFrac ω p)
    (hE_sk_bounds ω hωE p hp) hε_sk0 (hE_sk_err ω hωE p hp)
  exact (abs_sub_le _ (giniSplitGain (pred p) (S ω)) _).trans (by linarith)

/-- Composed split error at a fixed split predicate `isLeft`, matching the single-candidate
error bound with statistical radius `perTailRadius n d m δ` and sketch error `4 * ε_sketch`. -/
theorem thm_composed
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n d m : ℕ} {δ δ_sketch ε_sketch : ℝ} {X C : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : Fin n → Measure (X × C)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Ω → Fin n → X × C) (hS : MeasurePreserving S P (Measure.pi μ))
    (isLeft : X → Bool) (hleft : Measurable isLeft) (sketchFrac : Ω → C → ℝ)
    (E_sk : Set Ω) (hE_sk_meas : MeasurableSet E_sk) (hE_sk : 1 - δ_sketch ≤ P.real E_sk)
    (hE_sk_bounds : ∀ ω ∈ E_sk, ∀ c, 0 ≤ sketchFrac ω c ∧ sketchFrac ω c ≤ 1)
    (hE_sk_err : ∀ ω ∈ E_sk, ∀ c, classCount (S ω) c ≠ 0 →
      |sketchFrac ω c - empLeftFrac isLeft (S ω) c| ≤ ε_sketch)
    (hn : 0 < n) (hd : 1 ≤ d) (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε_sk0 : 0 ≤ ε_sketch) :
    1 - δ - δ_sketch ≤
      P.real {ω | |sketchGiniGain (S ω) (sketchFrac ω) -
          ∫ S', giniSplitGain isLeft S' ∂Measure.pi μ| ≤
        perTailRadius n d m δ + 4 * ε_sketch} := by
  simpa using thm_composed_uniform (d := d) (m := m) (δ := δ) (δ_sketch := δ_sketch)
    (ε_sketch := ε_sketch) P μ S hS ({()} : Finset Unit) (fun _ ↦ isLeft)
    (fun _ _ ↦ hleft) (fun ω _ ↦ sketchFrac ω) E_sk hE_sk_meas hE_sk
    (fun ω hω _ _ c ↦ hE_sk_bounds ω hω c) (fun ω hω _ _ c hc ↦ hE_sk_err ω hω c hc)
    hn hd hm hδ0 hδ1 hε_sk0 (by rw [Finset.card_singleton]; exact Nat.mul_pos hd hm)

/-- Composed split error specialized to the product space `(Measure.pi μ).prod P_sk` of the
sample law and internal sketch randomness, with sample projection `Prod.fst`. -/
theorem thm_composed_prod
    {Ω_sk : Type*} [MeasurableSpace Ω_sk] (P_sk : Measure Ω_sk) [IsProbabilityMeasure P_sk]
    {n d m : ℕ} {δ δ_sketch ε_sketch : ℝ} {X C ι : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : Fin n → Measure (X × C)) [∀ i, IsProbabilityMeasure (μ i)]
    (cands : Finset ι) (pred : ι → X → Bool) (hpred : ∀ p ∈ cands, Measurable (pred p))
    (sketchFrac : (Fin n → X × C) → Ω_sk → ι → C → ℝ)
    (E_sk : Set ((Fin n → X × C) × Ω_sk)) (hE_sk_meas : MeasurableSet E_sk)
    (hE_sk : 1 - δ_sketch ≤ ((Measure.pi μ).prod P_sk).real E_sk)
    (hE_sk_bounds : ∀ p_ω ∈ E_sk, ∀ p ∈ cands, ∀ c,
      0 ≤ sketchFrac p_ω.1 p_ω.2 p c ∧ sketchFrac p_ω.1 p_ω.2 p c ≤ 1)
    (hE_sk_err : ∀ p_ω ∈ E_sk, ∀ p ∈ cands, ∀ c, classCount p_ω.1 c ≠ 0 →
      |sketchFrac p_ω.1 p_ω.2 p c - empLeftFrac (pred p) p_ω.1 c| ≤ ε_sketch)
    (hn : 0 < n) (hd : 1 ≤ d) (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε_sk0 : 0 ≤ ε_sketch) (hcands : cands.card ≤ d * m) :
    1 - δ - δ_sketch ≤
      ((Measure.pi μ).prod P_sk).real
        {p_ω | ∀ p ∈ cands,
          |sketchGiniGain p_ω.1 (sketchFrac p_ω.1 p_ω.2 p) -
              ∫ S', giniSplitGain (pred p) S' ∂Measure.pi μ| ≤
            perTailRadius n d m δ + 4 * ε_sketch} :=
  thm_composed_uniform ((Measure.pi μ).prod P_sk) μ Prod.fst MeasureTheory.measurePreserving_fst
    cands pred hpred (fun p_ω ↦ sketchFrac p_ω.1 p_ω.2) E_sk hE_sk_meas hE_sk
    hE_sk_bounds hE_sk_err hn hd hm hδ0 hδ1 hε_sk0 hcands

end ComposedError

/-! ### Counterexamples and sharp repairs for threshold Lipschitzness and quantile displacement -/

section CounterexamplesAndRepairs

/-- For every sample size `n ≥ 2` and every candidate constant `L`, there exists a fixed sample
`S : Fin n → ℝ × Bool` and thresholds `v₁, v₂` whose empirical Gini split gain jumps faster
than `L * |v₁ - v₂|`. -/
theorem not_lipschitz_empirical_giniSplitGain_of_n {n : ℕ} (hn : 2 ≤ n) (L : ℝ) :
    ∃ (S : Fin n → ℝ × Bool) (v₁ v₂ : ℝ),
      L * |v₁ - v₂| <
        |giniSplitGain (thresholdPred id v₁) S - giniSplitGain (thresholdPred id v₂) S| := by
  let S : Fin n → ℝ × Bool := fun i ↦ if (i : ℕ) = 0 then (0, false) else (1, true)
  have hn_pos : 0 < n := by omega
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let M : ℝ := max L 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  let ε : ℝ := (((n : ℝ) - 1) / (n : ℝ) ^ 2) / M
  have hε_pos : 0 < ε := div_pos (div_pos (by linarith) (sq_pos_of_pos hn_real)) hM_pos
  let v₁ : ℝ := -ε
  let v₂ : ℝ := 0
  have hF1 : giniSplitGain (thresholdPred id v₁) S = 0 := by
    have hL0 : (fun c : Bool ↦ (leftClassCount (thresholdPred id v₁) S c : ℝ)) = 0 := by
      ext c; rw [leftClassCount_def, Pi.zero_apply, Nat.cast_eq_zero, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro i _ h; simp only [thresholdPred_apply, id_eq, S, v₁] at h
      split_ifs at h <;> linarith [decide_eq_true_eq.mp h.1]
    rw [giniSplitGain_def, hL0, countGiniGain_zero_left]
  have hLf : leftClassCount (thresholdPred id v₂) S false = 1 := by
    rw [leftClassCount_def, show (Finset.univ.filter fun i : Fin n ↦
        thresholdPred id v₂ (S i).1 = true ∧ (S i).2 = false) = {⟨0, hn_pos⟩} by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]
      exact ⟨fun h ↦ by by_contra hi0; simp [S, v₂, thresholdPred_apply, hi0] at h,
        fun hi0 ↦ by simp [S, v₂, thresholdPred_apply, hi0]⟩, Finset.card_singleton]
  have hLt : leftClassCount (thresholdPred id v₂) S true = 0 := by
    rw [leftClassCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h; simp only [thresholdPred_apply, id_eq, S, v₂] at h
    split_ifs at h <;> norm_num at h
  have hRf : rightClassCount (thresholdPred id v₂) S false = 0 := by
    rw [rightClassCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h; simp only [thresholdPred_apply, id_eq, S, v₂] at h
    split_ifs at h <;> norm_num at h
  have hCf : classCount S false = 1 := by
    rw [← leftClassCount_add_rightClassCount (thresholdPred id v₂) S false, hLf, hRf]
  have hCt : classCount S true = n - 1 := by
    have hsum := sum_classCount_eq S; rw [Fintype.sum_bool, hCf] at hsum; omega
  have hRt : rightClassCount (thresholdPred id v₂) S true = n - 1 := by
    have := leftClassCount_add_rightClassCount (thresholdPred id v₂) S true; omega
  have hF2 : giniSplitGain (thresholdPred id v₂) S = 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
    have hmul := nat_mul_giniSplitGain (thresholdPred id v₂) S
    have hsumL : (∑ c : Bool, (leftClassCount (thresholdPred id v₂) S c : ℝ)) = 1 := by
      rw [Fintype.sum_bool, hLt, hLf]; norm_num
    have hsumR : (∑ c : Bool, (rightClassCount (thresholdPred id v₂) S c : ℝ)) = (n : ℝ) - 1 := by
      rw [Fintype.sum_bool, hRt, hRf]; push_cast [show 1 ≤ n by omega]; ring
    have hsumP : (∑ c : Bool, (classCount S c : ℝ)) = n := by exact_mod_cast sum_classCount_eq S
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    rw [purityTerm_of_sum_ne_zero (by rw [hsumL]; norm_num),
      purityTerm_of_sum_ne_zero (by rw [hsumR]; exact hn1_ne),
      purityTerm_of_sum_ne_zero (by rw [hsumP]; exact hn_real.ne'), hsumL, hsumR, hsumP] at hmul
    simp only [Fintype.sum_bool, hLf, hLt, hRf, hRt, hCf, hCt] at hmul
    push_cast [show 1 ≤ n by omega] at hmul
    refine eq_div_of_mul_eq (sq_pos_of_pos hn_real).ne' ?_
    rw [show giniSplitGain (thresholdPred id v₂) S * (n : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) * giniSplitGain (thresholdPred id v₂) S) by ring, hmul]
    field_simp [hn_real.ne', hn1_ne]; ring
  refine ⟨S, v₁, v₂, ?_⟩
  have hpos_step : 0 < ((n : ℝ) - 1) / (n : ℝ) ^ 2 :=
    div_pos (by linarith) (sq_pos_of_pos hn_real)
  have hLM : L * ε ≤ ((n : ℝ) - 1) / (n : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left L 1 : L ≤ M) hε_pos.le).trans_eq
      (by dsimp [ε]; field_simp [hM_pos.ne', hn_real.ne']; dsimp [M]; ring)
  rw [show |v₁ - v₂| = ε by simp [v₁, v₂, abs_of_pos hε_pos], hF1, hF2, zero_sub, abs_neg,
    show 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 = 2 * (((n : ℝ) - 1) / (n : ℝ) ^ 2) by ring,
    abs_of_pos (by linarith)]
  linarith

/-- Empirical Gini split gain is not Lipschitz in the split threshold for `n = 2`. -/
theorem not_lipschitz_empirical_giniSplitGain (L : ℝ) :
    ∃ (S : Fin 2 → ℝ × Bool) (v₁ v₂ : ℝ),
      L * |v₁ - v₂| <
        |giniSplitGain (thresholdPred id v₁) S - giniSplitGain (thresholdPred id v₂) S| :=
  not_lipschitz_empirical_giniSplitGain_of_n (by decide : 2 ≤ 2) L

/-- Left-child probability mass for class `c` under Gaussian class-conditional `N(μ c, (σ c)^2)`
and prior `π c`. -/
def gaussianLeftMass {C : Type*} (π μ σ : C → ℝ) (v : ℝ) (c : C) : ℝ :=
  π c * cdf (gaussianReal (μ c) ⟨(σ c) ^ 2, sq_nonneg (σ c)⟩) v

/-- Definitional unfolding of `gaussianLeftMass`. -/
theorem gaussianLeftMass_def {C : Type*} (π μ σ : C → ℝ) (v : ℝ) :
    gaussianLeftMass π μ σ v =
      fun c ↦ π c * cdf (gaussianReal (μ c) ⟨(σ c) ^ 2, sq_nonneg (σ c)⟩) v := by rfl

/-- Pointwise evaluation of `gaussianLeftMass`. -/
@[simp]
theorem gaussianLeftMass_apply {C : Type*} (π μ σ : C → ℝ) (v : ℝ) (c : C) :
    gaussianLeftMass π μ σ v c =
      π c * cdf (gaussianReal (μ c) ⟨(σ c) ^ 2, sq_nonneg (σ c)⟩) v := by rfl

/-- `gaussianLeftMass` is nonnegative when `π` is nonnegative. -/
theorem gaussianLeftMass_nonneg {C : Type*} {π μ σ : C → ℝ}
    (hπ : ∀ c, 0 ≤ π c) (v : ℝ) (c : C) : 0 ≤ gaussianLeftMass π μ σ v c := by
  rw [gaussianLeftMass_apply]; exact mul_nonneg (hπ c) (cdf_nonneg _ _)

/-- `gaussianLeftMass` is bounded above by `π c`. -/
theorem gaussianLeftMass_le {C : Type*} {π μ σ : C → ℝ}
    (hπ : ∀ c, 0 ≤ π c) (v : ℝ) (c : C) : gaussianLeftMass π μ σ v c ≤ π c := by
  rw [gaussianLeftMass_apply]; exact mul_le_of_le_one_right (hπ c) (cdf_le_one _ _)

/-- Population Gini split gain at threshold `v` under class priors `π` and Gaussian
class-conditional distributions `N(μ c, (σ c)^2)`. -/
def gaussianPopGiniGain {C : Type*} [Fintype C] (π μ σ : C → ℝ) (v : ℝ) : ℝ :=
  popGiniGain π (gaussianLeftMass π μ σ v)

/-- Definitional unfolding of `gaussianPopGiniGain`. -/
theorem gaussianPopGiniGain_def {C : Type*} [Fintype C] (π μ σ : C → ℝ) (v : ℝ) :
    gaussianPopGiniGain π μ σ v = popGiniGain π (gaussianLeftMass π μ σ v) := by rfl

private lemma gaussianPDFReal_le_inv_mul_sqrt_two_pi {m s t : ℝ} (hs : 0 < s) :
    gaussianPDFReal m ⟨s ^ 2, sq_nonneg s⟩ t ≤ 1 / (s * Real.sqrt (2 * Real.pi)) := by
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v t,
    TauCeti.Probability.gaussianPDFReal_zero_one, show √(v : ℝ) = s from Real.sqrt_sq hs.le]
  have hexp_le : Real.exp (-(((t - m) / s) ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ((t - m) / s)])
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((t - m) / s) ^ 2 / 2)) / s
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 / s := by gcongr
    _ = 1 / (s * Real.sqrt (2 * Real.pi)) := by ring

/-- Sharp Lipschitz bound for the Gaussian population Gini split gain with constant
`2 / (σ_min * √(2π))`. -/
theorem abs_gaussianPopGiniGain_sub_le_two_div {C : Type*} [Fintype C]
    {π μ σ : C → ℝ} (hπ_nn : ∀ c, 0 ≤ π c) (hπ_sum : ∑ c, π c = 1)
    {σ_min : ℝ} (hσ_min_pos : 0 < σ_min) (hσ_min : ∀ c, σ_min ≤ σ c) (v₁ v₂ : ℝ) :
    |gaussianPopGiniGain π μ σ v₁ - gaussianPopGiniGain π μ σ v₂| ≤
      (2 / (σ_min * Real.sqrt (2 * Real.pi))) * |v₁ - v₂| := by
  let L : ℝ := 1 / (σ_min * Real.sqrt (2 * Real.pi))
  have hcdf_lip : ∀ c : C,
      |cdf (gaussianReal (μ c) ⟨(σ c) ^ 2, sq_nonneg (σ c)⟩) v₁ -
        cdf (gaussianReal (μ c) ⟨(σ c) ^ 2, sq_nonneg (σ c)⟩) v₂| ≤ L * |v₁ - v₂| := fun c ↦ by
    have hσ_pos : 0 < σ c := hσ_min_pos.trans_le (hσ_min c)
    let v : ℝ≥0 := ⟨(σ c) ^ 2, sq_nonneg (σ c)⟩
    have hderiv := TauCeti.Probability.hasDerivAt_cdf_gaussianReal (μ c) (v := v)
      (fun h ↦ hσ_pos.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h)))
    have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv (cdf (gaussianReal (μ c) v)) t‖ ≤ L :=
      fun t _ ↦ by
        rw [(hderiv t).deriv, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg (μ c) v t)]
        exact (gaussianPDFReal_le_inv_mul_sqrt_two_pi hσ_pos).trans (div_le_div_of_nonneg_left
          zero_le_one (mul_pos hσ_min_pos (Real.sqrt_pos.mpr (by positivity)))
          (mul_le_mul_of_nonneg_right (hσ_min c) (Real.sqrt_nonneg _)))
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hderiv t).differentiableAt) hbound (Set.mem_univ v₂) (Set.mem_univ v₁)
  have hsum_mass :
      ∑ c, |gaussianLeftMass π μ σ v₁ c - gaussianLeftMass π μ σ v₂ c| ≤ L * |v₁ - v₂| := by
    refine (Finset.sum_le_sum fun c _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hπ_sum, one_mul])
    rw [gaussianLeftMass_apply, gaussianLeftMass_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (hπ_nn c)]
    exact mul_le_mul_of_nonneg_left (hcdf_lip c) (hπ_nn c)
  have hpop := abs_popGiniGain_sub_le_two_div (π := π)
    (qL := gaussianLeftMass π μ σ v₂) (qL' := gaussianLeftMass π μ σ v₁)
    (by rw [hπ_sum]; exact zero_lt_one)
    (fun c ↦ ⟨gaussianLeftMass_nonneg hπ_nn v₂ c, gaussianLeftMass_le hπ_nn v₂ c⟩)
    (fun c ↦ ⟨gaussianLeftMass_nonneg hπ_nn v₁ c, gaussianLeftMass_le hπ_nn v₁ c⟩)
  rw [hπ_sum, div_one, ← gaussianPopGiniGain_def, ← gaussianPopGiniGain_def] at hpop
  exact hpop.trans ((mul_le_mul_of_nonneg_left hsum_mass (by norm_num)).trans_eq
    (by dsimp [L]; ring))

/-- `gaussianPopGiniGain` is Lipschitz with constant `2 / (σ_min * √(2π))`. -/
theorem lipschitzWith_gaussianPopGiniGain_two {C : Type*} [Fintype C]
    {π μ σ : C → ℝ} (hπ_nn : ∀ c, 0 ≤ π c) (hπ_sum : ∑ c, π c = 1)
    {σ_min : ℝ} (hσ_min_pos : 0 < σ_min) (hσ_min : ∀ c, σ_min ≤ σ c) :
    LipschitzWith (⟨2 / (σ_min * Real.sqrt (2 * Real.pi)), by positivity⟩ : ℝ≥0)
      (gaussianPopGiniGain π μ σ) :=
  LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
    rw [Real.dist_eq]
    exact abs_gaussianPopGiniGain_sub_le_two_div hπ_nn hπ_sum hσ_min_pos hσ_min v₁ v₂

/-- `gaussianPopGiniGain` is Lipschitz with constant `4 / (σ_min * √(2π))`. -/
theorem lipschitzWith_gaussianPopGiniGain {C : Type*} [Fintype C]
    {π μ σ : C → ℝ} (hπ_nn : ∀ c, 0 ≤ π c) (hπ_sum : ∑ c, π c = 1)
    {σ_min : ℝ} (hσ_min_pos : 0 < σ_min) (hσ_min : ∀ c, σ_min ≤ σ c) :
    LipschitzWith (⟨4 / (σ_min * Real.sqrt (2 * Real.pi)), by positivity⟩ : ℝ≥0)
      (gaussianPopGiniGain π μ σ) :=
  (lipschitzWith_gaussianPopGiniGain_two hπ_nn hπ_sum hσ_min_pos hσ_min).weaken
    (Subtype.mk_le_mk.mpr (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

private lemma cdf_gaussianReal_zero_one_sub_half (x : ℝ) :
    cdf (gaussianReal 0 1) x - 1 / 2 = ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t := by
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one,
    TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) 0 x]
  simp only [sub_zero, NNReal.coe_one, mul_one, zero_div, TauCeti.Real.erf_zero]; ring

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  rw [show gaussianPDFReal 0 1 =
      fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) from
    funext TauCeti.Probability.gaussianPDFReal_zero_one]
  fun_prop

/-- Counterexample to the non-asymptotic quantile displacement inequality: for every `μ`, `σ > 0`,
and `z > 0`, letting `qhat = μ + σ * z` and `ε = Φ(z) - 1/2`, the actual quantile displacement
strictly exceeds `ε * σ * √(2π)`. -/
theorem gaussian_median_displacement_gt_sqrt_two_pi (μ : ℝ) {σ z : ℝ}
    (hσ : 0 < σ) (hz : 0 < z) :
    let qhat := μ + σ * z
    let ε := cdf (gaussianReal 0 1) z - 1 / 2
    0 < ε ∧ ε < 1 / 2 ∧
      |cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) qhat - 1 / 2| = ε ∧
      ε * σ * Real.sqrt (2 * Real.pi) < |qhat - μ| := by
  dsimp only; set qhat := μ + σ * z; set ε := cdf (gaussianReal 0 1) z - 1 / 2
  have hε_pos : 0 < ε := by
    have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hz
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hlt; dsimp [ε]; linarith
  have hε_lt : ε < 1 / 2 := by
    have h1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z; dsimp [ε]; linarith
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hcdf_eq : cdf (gaussianReal μ v) qhat = cdf (gaussianReal 0 1) z := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ (v := v)
        (fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))) qhat,
      show √(v : ℝ) = σ from Real.sqrt_sq hσ.le]
    congr 1; dsimp [qhat]; field_simp [hσ.ne']; ring
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (1 - Real.exp (-((z / 2) ^ 2 / 2)))
  let g : ℝ → ℝ := fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ - gaussianPDFReal 0 1 t
  have hg_cont : Continuous g := continuous_const.sub continuous_gaussianPDFReal_zero_one
  have hpos1 : 0 ≤ ∫ t in (0 : ℝ)..(z / 2), g t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ by
      dsimp [g]; rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hexp := Real.exp_le_one_iff.mpr (show -(t ^ 2 / 2) ≤ 0 by linarith [sq_nonneg t])
      linarith [mul_le_mul_of_nonneg_left hexp (inv_pos.mpr hsqrt_pos).le]
  have hpos2 : (z - z / 2) * c ≤ ∫ t in (z / 2)..z, g t := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on (μ := volume) (by linarith : z / 2 ≤ z)
        (continuous_const.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _) fun t ht ↦ by
          dsimp [g, c]; rw [TauCeti.Probability.gaussianPDFReal_zero_one]
          have hexp := Real.exp_le_exp.mpr (show -(t ^ 2 / 2) ≤ -((z / 2) ^ 2 / 2) by
            linarith [pow_le_pow_left₀ (by linarith) ht.1 2])
          linarith [mul_le_mul_of_nonneg_left hexp (inv_pos.mpr hsqrt_pos).le]
  have hgap : 0 < ∫ t in (0 : ℝ)..z, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (z / 2)) (hg_cont.intervalIntegrable (z / 2) z)]
    have hc_pos : 0 < c := mul_pos (inv_pos.mpr hsqrt_pos)
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))))
    have hmul_pos : 0 < (z - z / 2) * c := mul_pos (by linarith) hc_pos; linarith
  have hint_eq : ∫ t in (0 : ℝ)..z, g t = z * (Real.sqrt (2 * Real.pi))⁻¹ - ε := by
    dsimp [g]; rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_gaussianPDFReal_zero_one.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      ← cdf_gaussianReal_zero_one_sub_half]
  have h1 : ε * Real.sqrt (2 * Real.pi) < z := (lt_div_iff₀ hsqrt_pos).mp
    (by simpa [div_eq_mul_inv] using (by linarith : ε < z * (Real.sqrt (2 * Real.pi))⁻¹))
  refine ⟨hε_pos, hε_lt, by rw [hcdf_eq, abs_of_pos hε_pos], ?_⟩
  rw [show |qhat - μ| = σ * z by
    dsimp [qhat]; rw [add_sub_cancel_left, abs_of_pos (mul_pos hσ hz)]]
  linarith [mul_lt_mul_of_pos_right h1 hσ]

/-- Sharp non-asymptotic quantile displacement bound: if `ε ≤ Φ(z₀) - 1/2` and
`|cdf (N(μ, σ²)) qhat - 1/2| ≤ ε`, then `|qhat - μ| ≤ exp(z₀² / 2) * ε * σ * √(2π)`. -/
theorem gaussian_median_displacement_le_of_bound {z₀ σ μ ε qhat : ℝ}
    (hσ : 0 < σ) (hε_le : ε ≤ cdf (gaussianReal 0 1) z₀ - 1 / 2)
    (hq : |cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) qhat - 1 / 2| ≤ ε) :
    |qhat - μ| ≤ Real.exp (z₀ ^ 2 / 2) * ε * σ * Real.sqrt (2 * Real.pi) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let ζ : ℝ := (qhat - μ) / σ
  have hcdf_std : |cdf (gaussianReal 0 1) ζ - 1 / 2| ≤ ε := by
    rwa [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ (v := v)
        (fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))) qhat,
      show √(v : ℝ) = σ from Real.sqrt_sq hσ.le] at hq
  have hcdf_abs : cdf (gaussianReal 0 1) |ζ| - 1 / 2 ≤ ε := by
    rcases le_total 0 ζ with hζ | hζ
    · rw [abs_of_nonneg hζ]; exact (le_abs_self _).trans hcdf_std
    · rw [abs_of_nonpos hζ, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      linarith [neg_le_abs (cdf (gaussianReal 0 1) ζ - 1 / 2)]
  have hζ_le : |ζ| ≤ z₀ :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z₀ ^ 2 / 2))
  have hint_low : |ζ| * c ≤ cdf (gaussianReal 0 1) |ζ| - 1 / 2 := by
    rw [cdf_gaussianReal_zero_one_sub_half]
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on (μ := volume) (abs_nonneg ζ)
        (continuous_const.intervalIntegrable _ _)
        (continuous_gaussianPDFReal_zero_one.intervalIntegrable _ _) fun t ht ↦ by
          dsimp [c]; rw [TauCeti.Probability.gaussianPDFReal_zero_one]
          have hsq : t ^ 2 ≤ z₀ ^ 2 := pow_le_pow_left₀ ht.1 (ht.2.trans hζ_le) 2
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
            (inv_pos.mpr hsqrt_pos).le
  have h1 : |ζ| ≤ Real.exp (z₀ ^ 2 / 2) * ε * Real.sqrt (2 * Real.pi) := by
    refine ((le_div_iff₀ (by dsimp [c]; positivity)).mpr (hint_low.trans hcdf_abs)).trans_eq ?_
    dsimp [c]; rw [Real.exp_neg]; field_simp [hsqrt_pos.ne', (Real.exp_pos (z₀ ^ 2 / 2)).ne']
  rw [show |qhat - μ| = σ * |ζ| by
    dsimp [ζ]; rw [abs_div, abs_of_pos hσ, mul_div_cancel₀ _ hσ.ne']]
  exact (mul_le_mul_of_nonneg_left h1 hσ.le).trans_eq (by ring)

/-- Lower bound `1 / 4 < Φ(1) - 1 / 2` for the standard Gaussian CDF at `z₀ = 1`. -/
theorem one_quarter_lt_cdf_gaussianReal_one_sub_half :
    1 / 4 < cdf (gaussianReal 0 1) 1 - 1 / 2 := by
  rw [cdf_gaussianReal_zero_one_sub_half]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using Real.sqrt_lt_sqrt (by positivity)
      (show 2 * Real.pi < (3 : ℝ) ^ 2 by linarith [Real.pi_lt_four])
  have hint_poly : ∫ t in (0 : ℝ)..1, (1 - t ^ 2 / 2) = 5 / 6 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by ring))
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 - x ^ 2 / 2).intervalIntegrable _ _)]; norm_num
  have hint_le : (Real.sqrt (2 * Real.pi))⁻¹ * (5 / 6) ≤
      ∫ t in (0 : ℝ)..1, gaussianPDFReal 0 1 t := by
    simpa [intervalIntegral.integral_const_mul, hint_poly] using
      intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
        ((by fun_prop : Continuous fun x : ℝ ↦
          (Real.sqrt (2 * Real.pi))⁻¹ * (1 - x ^ 2 / 2)).intervalIntegrable _ _)
        (continuous_gaussianPDFReal_zero_one.intervalIntegrable _ _) fun t _ ↦ by
          rw [TauCeti.Probability.gaussianPDFReal_zero_one]
          exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(t ^ 2 / 2))])
            (inv_pos.mpr hsqrt_pos).le
  have h3_inv : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
    simpa [one_div] using inv_strictAnti₀ hsqrt_pos hsqrt_lt
  nlinarith

/-- Non-asymptotic quantile displacement bound in the regime `0 ≤ ε ≤ 1 / 4`:
`|qhat - μ| ≤ 2 * ε * σ * √(2π)`. -/
theorem gaussian_median_displacement_le_of_le_quarter {σ μ ε qhat : ℝ}
    (hσ : 0 < σ) (hε0 : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hq : |cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) qhat - 1 / 2| ≤ ε) :
    |qhat - μ| ≤ 2 * ε * σ * Real.sqrt (2 * Real.pi) := by
  have h1 := gaussian_median_displacement_le_of_bound hσ
    (hε_le.trans one_quarter_lt_cdf_gaussianReal_one_sub_half.le) hq
  have hexp_lt : Real.exp ((1 : ℝ) ^ 2 / 2) < 2 := by
    have hsq_lt : (Real.exp ((1 : ℝ) ^ 2 / 2)) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos ((1 : ℝ) ^ 2 / 2)]
  exact h1.trans (by gcongr)

/-- Non-asymptotic population Gini loss `≤ 4 * κ * ε_sketch` from replacing exact midpoint
threshold `v = (μ c₁ + μ c₂) / 2` by the sketched midpoint `vhat = (qhat₁ + qhat₂) / 2` when
`ε_sketch ≤ 1 / 4`. -/
theorem gaussianPopGiniGain_displacement_le {C : Type*} [Fintype C]
    {π μ σ : C → ℝ} (hπ_nn : ∀ c, 0 ≤ π c) (hπ_sum : ∑ c, π c = 1)
    {σ_min σ_max : ℝ} (hσ_min_pos : 0 < σ_min) (hσ_min : ∀ c, σ_min ≤ σ c)
    (hσ_max : ∀ c, σ c ≤ σ_max) {ε_sketch : ℝ} (hε0 : 0 ≤ ε_sketch) (hε_le : ε_sketch ≤ 1 / 4)
    {c₁ c₂ : C} {qhat₁ qhat₂ : ℝ}
    (hq₁ : |cdf (gaussianReal (μ c₁) ⟨(σ c₁) ^ 2, sq_nonneg (σ c₁)⟩) qhat₁ - 1 / 2| ≤ ε_sketch)
    (hq₂ : |cdf (gaussianReal (μ c₂) ⟨(σ c₂) ^ 2, sq_nonneg (σ c₂)⟩) qhat₂ - 1 / 2| ≤ ε_sketch) :
    |gaussianPopGiniGain π μ σ ((μ c₁ + μ c₂) / 2) -
        gaussianPopGiniGain π μ σ ((qhat₁ + qhat₂) / 2)| ≤
      4 * (σ_max / σ_min) * ε_sketch := by
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hd₁ : |qhat₁ - μ c₁| ≤ 2 * ε_sketch * σ_max * Real.sqrt (2 * Real.pi) :=
    (gaussian_median_displacement_le_of_le_quarter
      (hσ_min_pos.trans_le (hσ_min c₁)) hε0 hε_le hq₁).trans (by gcongr; exact hσ_max c₁)
  have hd₂ : |qhat₂ - μ c₂| ≤ 2 * ε_sketch * σ_max * Real.sqrt (2 * Real.pi) :=
    (gaussian_median_displacement_le_of_le_quarter
      (hσ_min_pos.trans_le (hσ_min c₂)) hε0 hε_le hq₂).trans (by gcongr; exact hσ_max c₂)
  have hv_disp : |(μ c₁ + μ c₂) / 2 - (qhat₁ + qhat₂) / 2| ≤
      2 * ε_sketch * σ_max * Real.sqrt (2 * Real.pi) := by
    rw [show (μ c₁ + μ c₂) / 2 - (qhat₁ + qhat₂) / 2 =
        (-(qhat₁ - μ c₁) + -(qhat₂ - μ c₂)) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (-(qhat₁ - μ c₁)) (-(qhat₂ - μ c₂)), abs_neg (qhat₁ - μ c₁),
      abs_neg (qhat₂ - μ c₂)]
  exact (abs_gaussianPopGiniGain_sub_le_two_div hπ_nn hπ_sum hσ_min_pos hσ_min _ _).trans
    ((mul_le_mul_of_nonneg_left hv_disp (by positivity)).trans_eq
      (by field_simp [hσ_min_pos.ne', hsqrt_pos.ne']; ring))

private lemma measurable_card_filter_mem {n : ℕ} {α : Type*} [MeasurableSpace α]
    (B : Set α) [DecidablePred (· ∈ B)] (hB : MeasurableSet B) :
    Measurable fun S : Fin n → α ↦ ((Finset.univ.filter fun i ↦ S i ∈ B).card : ℝ) := by
  rw [show (fun S : Fin n → α ↦ ((Finset.univ.filter fun i ↦ S i ∈ B).card : ℝ)) =
      fun S ↦ ∑ i : Fin n, if S i ∈ B then (1 : ℝ) else 0 by
    ext S; rw [Finset.card_filter]; push_cast; rfl]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (hB.preimage (measurable_pi_apply i)) measurable_const measurable_const

private lemma measurable_purityTerm_comp {C : Type*} [Fintype C] {Ω : Type*}
    [MeasurableSpace Ω] {f : C → Ω → ℝ} (hf : ∀ c, Measurable (f c)) :
    Measurable fun ω ↦ purityTerm (fun c ↦ f c ω) := by
  rw [show (fun ω ↦ purityTerm (fun c ↦ f c ω)) = fun ω ↦
      if ∑ c, f c ω = 0 then 0 else (∑ c, f c ω ^ 2) / ∑ c, f c ω from
    funext fun ω ↦ purityTerm_def _]
  have hsum := Finset.measurable_sum Finset.univ fun c _ ↦ hf c
  exact Measurable.ite (measurableSet_eq_fun hsum measurable_const) measurable_const
    ((Finset.measurable_sum Finset.univ fun c _ ↦ (hf c).pow_const 2).div hsum)

private lemma integrable_purityTerm_event {n : ℕ} {X C : Type*} [Fintype C]
    [MeasurableSpace X] [MeasurableSpace C]
    (P : Measure (Fin n → X × C)) [IsProbabilityMeasure P]
    (E : C → Set (X × C)) [∀ c, DecidablePred (· ∈ E c)]
    (hE_meas : ∀ c, MeasurableSet (E c))
    (hE_disj : Pairwise fun c₁ c₂ ↦ Disjoint (E c₁) (E c₂)) :
    Integrable (fun S ↦ purityTerm fun c ↦
      ((Finset.univ.filter fun i ↦ S i ∈ E c).card : ℝ)) P := by
  refine Integrable.of_bound (measurable_purityTerm_comp
    fun c ↦ measurable_card_filter_mem (E c) (hE_meas c)).aestronglyMeasurable
    n (ae_of_all P fun S ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (purityTerm_nonneg fun _ ↦ Nat.cast_nonneg _)]
  refine (purityTerm_le_sum fun _ ↦ Nat.cast_nonneg _).trans ?_
  have hle :
      (Finset.univ.biUnion fun c : C ↦ Finset.univ.filter fun i : Fin n ↦ S i ∈ E c).card =
      ∑ c : C, (Finset.univ.filter fun i : Fin n ↦ S i ∈ E c).card :=
    Finset.card_biUnion fun c₁ _ c₂ _ hne ↦
      Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ (hE_disj hne).le_bot ⟨h1, h2⟩
  exact_mod_cast hle.symm.trans_le ((Finset.card_le_univ _).trans_eq (Finset.card_fin n))

private lemma integrable_pairInv_event {n : ℕ} {X C : Type*} [MeasurableSpace X]
    [MeasurableSpace C] (P : Measure (Fin n → X × C)) [IsProbabilityMeasure P]
    {B U : Set (X × C)} (hB : MeasurableSet B) (hU : MeasurableSet U) (hUB : U ⊆ B)
    (i j : Fin n) :
    Integrable (fun S : Fin n → X × C ↦ by classical exact if S i ∈ U ∧ S j ∈ U then
      ((Finset.univ.filter fun k : Fin n ↦ S k ∈ B).card : ℝ)⁻¹ else 0) P := by
  classical
  refine Integrable.of_bound (Measurable.ite
      ((hU.preimage (measurable_pi_apply i)).inter (hU.preimage (measurable_pi_apply j)))
      (measurable_card_filter_mem B hB).inv measurable_const).aestronglyMeasurable
    1 (ae_of_all P fun S ↦ ?_)
  split_ifs with h
  · rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact inv_le_one_of_one_le₀ (by
      exact_mod_cast Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hUB h.1⟩⟩)
  · norm_num

private lemma integral_pairInv_event {n : ℕ} {X C : Type*} [MeasurableSpace X]
    [MeasurableSpace C] (ν : Measure (X × C)) [IsProbabilityMeasure ν]
    {B U : Set (X × C)} (hB : MeasurableSet B) (hU : MeasurableSet U) (hUB : U ⊆ B)
    {i j : Fin n} (hij : i ≠ j) :
    ∫ S, (by classical exact if S i ∈ U ∧ S j ∈ U then
        ((Finset.univ.filter fun k : Fin n ↦ S k ∈ B).card : ℝ)⁻¹ else 0)
        ∂Measure.pi (fun _ : Fin n ↦ ν) =
      ν.real U ^ 2 * ∫ S, ((by classical exact (Finset.univ.filter fun k : Fin n ↦
        k ≠ i ∧ k ≠ j ∧ S k ∈ B).card + 2 : ℕ) : ℝ)⁻¹
        ∂Measure.pi (fun _ : Fin n ↦ ν) := by
  classical
  let μ : Fin n → Measure (X × C) := fun _ ↦ ν
  rw [TauCeti.integral_pi_eq_integral_integral_update μ hij
    (integrable_pairInv_event (Measure.pi μ) hB hU hUB i j), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all (Measure.pi μ) fun S ↦ ?_); dsimp only
  let f := Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j ∧ S k ∈ B
  have hN_upd : ∀ u : (X × C) × (X × C), u.1 ∈ B → u.2 ∈ B →
      (Finset.univ.filter fun k : Fin n ↦
        Function.update (Function.update S i u.1) j u.2 k ∈ B).card = f.card + 2 :=
    fun u hu1 hu2 ↦ by
      rw [show (Finset.univ.filter fun k : Fin n ↦
          Function.update (Function.update S i u.1) j u.2 k ∈ B) = insert i (insert j f) by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, f]
        by_cases hkj : k = j
        · subst hkj; simp [hij.symm, hu2]
        · by_cases hki : k = i
          · subst hki; simp [hu1, hkj]
          · simp [hki, hkj],
        Finset.card_insert_of_notMem (by simp [hij, f]),
        Finset.card_insert_of_notMem (by simp [f])]
  have hfun : (fun u : (X × C) × (X × C) ↦
      if Function.update (Function.update S i u.1) j u.2 i ∈ U ∧
          Function.update (Function.update S i u.1) j u.2 j ∈ U
        then ((Finset.univ.filter fun k : Fin n ↦
          Function.update (Function.update S i u.1) j u.2 k ∈ B).card : ℝ)⁻¹ else 0) =
      (U ×ˢ U).indicator (fun _ ↦ ((f.card + 2 : ℕ) : ℝ)⁻¹) := by
    ext u; rw [show Function.update (Function.update S i u.1) j u.2 i = u.1 by
      rw [Function.update_of_ne hij, Function.update_self], Function.update_self]
    by_cases hu : u ∈ U ×ˢ U
    · rw [Set.indicator_of_mem hu]; simp [hu.1, hu.2, hN_upd u (hUB hu.1) (hUB hu.2)]
    · rw [Set.indicator_of_notMem hu]; exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2⟩ hu
  rw [hfun, integral_indicator (hU.prod hU), setIntegral_const, smul_eq_mul,
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, sq]

private lemma integral_purityTerm_count_sub_mem_Icc
    {n : ℕ} {X C : Type*} [Fintype C] [MeasurableSpace X] [MeasurableSpace C]
    (ν : Measure (X × C)) [IsProbabilityMeasure ν]
    (E : C → Set (X × C)) [∀ c, DecidablePred (· ∈ E c)]
    (hE_meas : ∀ c, MeasurableSet (E c))
    (hE_disj : Pairwise fun c₁ c₂ ↦ Disjoint (E c₁) (E c₂)) :
    0 ≤ (∫ S, purityTerm (fun c ↦ ((Finset.univ.filter fun i ↦ S i ∈ E c).card : ℝ))
        ∂Measure.pi (fun _ : Fin n ↦ ν)) - (n : ℝ) * purityTerm (fun c ↦ ν.real (E c)) ∧
      (∫ S, purityTerm (fun c ↦ ((Finset.univ.filter fun i ↦ S i ∈ E c).card : ℝ))
        ∂Measure.pi (fun _ : Fin n ↦ ν)) - (n : ℝ) * purityTerm (fun c ↦ ν.real (E c)) ≤ 1 := by
  classical
  let μ : Fin n → Measure (X × C) := fun _ ↦ ν
  let P := Measure.pi μ
  let A : C → (Fin n → X × C) → ℝ := fun c S ↦ ((Finset.univ.filter fun i ↦ S i ∈ E c).card : ℝ)
  let p : C → ℝ := fun c ↦ ν.real (E c)
  let B : Set (X × C) := ⋃ c : C, E c
  let p_tot : ℝ := ν.real B
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion hE_meas
  have hp_tot_eq : p_tot = ∑ c : C, p c := by
    simpa [p_tot, B, p] using measureReal_iUnion_fintype (μ := ν) hE_disj hE_meas
  let N : (Fin n → X × C) → ℕ := fun S ↦ (Finset.univ.filter fun i ↦ S i ∈ B).card
  have hA_sum_eq : ∀ S, ∑ c : C, A c S = (N S : ℝ) := fun S ↦ by
    simp only [A, N, Finset.card_filter]; push_cast; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : S i ∈ B
    · rcases Set.mem_iUnion.mp hi with ⟨c₀, hc₀⟩
      simp [hi, show ∀ c : C, S i ∈ E c ↔ c = c₀ from fun c ↦
        ⟨fun hc ↦ by by_contra hne; exact (hE_disj hne).le_bot ⟨hc, hc₀⟩, fun h ↦ h ▸ hc₀⟩]
    · simp [hi, Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Set.mem_iUnion.mpr ⟨c, h⟩) hi]
  change 0 ≤ (∫ S, purityTerm (fun c ↦ A c S) ∂P) - (n : ℝ) * purityTerm p ∧
    (∫ S, purityTerm (fun c ↦ A c S) ∂P) - (n : ℝ) * purityTerm p ≤ 1
  by_cases hptot0 : p_tot = 0
  · have hν0 : ν B = 0 := (measureReal_eq_zero_iff (measure_ne_top ν B)).mp hptot0
    have hae : ∀ᵐ S ∂P, ∀ i : Fin n, S i ∉ B := ae_all_iff.mpr fun i ↦ by
      rw [ae_iff]; simp only [not_not]
      rw [show {S : Fin n → X × C | S i ∈ B} =
          Set.univ.pi fun k : Fin n ↦ if k = i then B else Set.univ by ext S; simp [Set.mem_pi],
        Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by dsimp [μ]; simp [hν0])
    rw [integral_congr_ae (hae.mono fun S hS ↦ purityTerm_of_sum_eq_zero (by
        rw [hA_sum_eq]; simp [N, Finset.filter_eq_empty_iff.mpr fun i _ ↦ hS i])),
      integral_zero, purityTerm_of_sum_eq_zero (hp_tot_eq.symm.trans hptot0), mul_zero, sub_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · have hptot_pos : 0 < p_tot := lt_of_le_of_ne measureReal_nonneg (Ne.symm hptot0)
    let q : ℝ := ∑ c : C, (p c / p_tot) ^ 2
    have hq_le : q ≤ 1 := by
      have hle := sum_sq_le_sq_sum_finset Finset.univ (fun c ↦ p c / p_tot)
        fun c _ ↦ div_nonneg measureReal_nonneg hptot_pos.le
      rwa [show ∑ c : C, p c / p_tot = 1 by
        rw [← Finset.sum_div, ← hp_tot_eq, div_self hptot_pos.ne'], one_pow] at hle
    let ind1 : (Fin n → X × C) → ℝ := fun S ↦ if N S = 0 then 0 else 1
    let gC : C → Fin n → Fin n → (Fin n → X × C) → ℝ := fun c i j S ↦
      if S i ∈ E c ∧ S j ∈ E c then (N S : ℝ)⁻¹ else 0
    let gB : Fin n → Fin n → (Fin n → X × C) → ℝ := fun i j S ↦
      if S i ∈ B ∧ S j ∈ B then (N S : ℝ)⁻¹ else 0
    have hN_meas : Measurable fun S : Fin n → X × C ↦ (N S : ℝ) :=
      measurable_card_filter_mem B hB_meas
    have hind1_int : Integrable ind1 P := by
      have hm : Measurable ind1 := by
        rw [show ind1 = fun S ↦ if (N S : ℝ) = 0 then 0 else 1 by
          ext S; simp [ind1, Nat.cast_eq_zero]]
        exact Measurable.ite (measurableSet_eq_fun hN_meas measurable_const)
          measurable_const measurable_const
      exact Integrable.of_bound hm.aestronglyMeasurable 1
        (ae_of_all P fun S ↦ by dsimp [ind1]; split_ifs <;> norm_num)
    have hgC_int : ∀ c i j, Integrable (gC c i j) P := fun c i j ↦ by
      convert integrable_pairInv_event P hB_meas (hE_meas c) (Set.subset_iUnion E c) i j
    have hgB_int : ∀ i j, Integrable (gB i j) P := fun i j ↦ by
      convert integrable_pairInv_event P hB_meas hB_meas Subset.rfl i j
    have hpt_decomp : (fun S ↦ purityTerm (fun c ↦ A c S)) =
        fun S ↦ ind1 S + ∑ c : C, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, gC c i j S := by
      ext S; by_cases hN0 : N S = 0
      · have hg0 : ∀ c i j, gC c i j S = 0 := fun c i j ↦ ite_eq_right_iff.mpr fun h ↦ by
          have hpos : 0 < N S := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, Set.mem_iUnion.mpr ⟨c, h.1⟩⟩⟩
          omega
        simp [purityTerm_of_sum_eq_zero (by rw [hA_sum_eq, hN0, Nat.cast_zero]), ind1, hN0, hg0]
      · rw [purityTerm_of_sum_ne_zero (by rw [hA_sum_eq]; exact Nat.cast_ne_zero.mpr hN0),
          hA_sum_eq]
        have hterm : ∀ c : C, A c S ^ 2 = A c S + ∑ i : Fin n,
            ∑ j ∈ Finset.univ.erase i, if S i ∈ E c ∧ S j ∈ E c then (1 : ℝ) else 0 := fun c ↦ by
          have hA : A c S = ∑ i : Fin n, if S i ∈ E c then (1 : ℝ) else 0 := by
            simp only [A, Finset.card_filter]; push_cast; rfl
          rw [hA, sq, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          by_cases hi : S i ∈ E c <;> simp [hi]
        rw [show ∑ c : C, A c S ^ 2 = (N S : ℝ) + ∑ c : C, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              if S i ∈ E c ∧ S j ∈ E c then (1 : ℝ) else 0 by
            rw [Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_add_distrib, hA_sum_eq],
          add_div, div_self (Nat.cast_ne_zero.mpr hN0)]
        simp only [ind1, hN0, ↓reduceIte, gC, Finset.sum_div]
        exact congrArg (1 + ·) (Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [div_eq_mul_inv])
    have hgB_sum : ∀ S,
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, gB i j S = (N S : ℝ) - ind1 S := by
      intro S; let s := Finset.univ.filter fun i : Fin n ↦ S i ∈ B
      by_cases hs0 : s.card = 0
      · have hg0 : ∀ i j, gB i j S = 0 := fun i j ↦ ite_eq_right_iff.mpr fun h ↦ absurd
          ((Finset.card_eq_zero.mp hs0) ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.1⟩)
          (Finset.notMem_empty i)
        simp [ind1, show N S = 0 from hs0, hg0]
      · have hs_ne : (N S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs0
        have hswap : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, gB i j S =
            if i ∈ s then ((N S : ℝ) - 1) * (N S : ℝ)⁻¹ else 0 := fun i ↦ by
          by_cases hi : i ∈ s
          · have hiB : S i ∈ B := (Finset.mem_filter.mp hi).2
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, Finset.sum_congr rfl fun j _ ↦ show
                gB i j S = if j ∈ s then (N S : ℝ)⁻¹ else 0 by
                dsimp [gB]; by_cases hj : S j ∈ B <;> simp [s, hiB, hj],
              Finset.sum_ite_mem, Finset.erase_inter, Finset.univ_inter, Finset.sum_const,
              Finset.card_erase_of_mem hi, nsmul_eq_mul,
              Nat.cast_sub (Nat.pos_of_ne_zero hs0), Nat.cast_one]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
            exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦
              absurd h.1 fun hB ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hB⟩)
        simp_rw [hswap, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
        rw [show (s.card : ℝ) = (N S : ℝ) from rfl, mul_comm ((N S : ℝ) - 1), ← mul_assoc,
          mul_inv_cancel₀ hs_ne, one_mul]; simp [ind1, show N S ≠ 0 from hs0]
    have hg_rel : ∀ c : C, ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
        ∫ S, gC c i j S ∂P = (p c / p_tot) ^ 2 * ∫ S, gB i j S ∂P := fun c i j hj ↦ by
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      let K_inv : (Fin n → X × C) → ℝ := fun S ↦
        (((Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j ∧ S k ∈ B).card + 2 : ℕ) : ℝ)⁻¹
      rw [show ∫ S, gC c i j S ∂P = p c ^ 2 * ∫ S, K_inv S ∂P by
          convert integral_pairInv_event ν hB_meas (hE_meas c) (Set.subset_iUnion E c) hij,
        show ∫ S, gB i j S ∂P = p_tot ^ 2 * ∫ S, K_inv S ∂P by
          convert integral_pairInv_event ν hB_meas hB_meas Subset.rfl hij]
      field_simp [hptot_pos.ne']
    have hint_N : ∫ S, (N S : ℝ) ∂P = (n : ℝ) * p_tot := by
      have hi_int : ∀ i : Fin n, Integrable (fun S : Fin n → X × C ↦
          B.indicator (fun _ ↦ (1 : ℝ)) (S i)) P := fun i ↦
        Integrable.of_bound ((measurable_const.indicator hB_meas).comp
          (measurable_pi_apply i)).aestronglyMeasurable 1 (ae_of_all P fun S ↦ by
            by_cases h : S i ∈ B <;> simp [h])
      rw [show (fun S : Fin n → X × C ↦ (N S : ℝ)) =
          fun S ↦ ∑ i : Fin n, B.indicator (fun _ ↦ (1 : ℝ)) (S i) by
        ext S; simp only [N, Finset.card_filter, Set.indicator_apply]; push_cast; rfl,
        integral_finsetSum _ fun i _ ↦ hi_int i]
      have hi_val : ∀ i : Fin n,
          ∫ S : Fin n → X × C, B.indicator (fun _ ↦ (1 : ℝ)) (S i) ∂P = p_tot := fun i ↦ by
        rw [← TauCeti.integral_integral_update_pi μ i (hi_int i)]
        simp [integral_indicator hB_meas, p_tot, μ]
      simp [hi_val]
    have hsum2 : ∀ f : Fin n → Fin n → (Fin n → X × C) → ℝ, (∀ i j, Integrable (f i j) P) →
        ∫ S, (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j S) ∂P =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∫ S, f i j S ∂P := fun f hf ↦ by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf i j]
      exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hf i j
    have hsum_int_C : ∫ S, purityTerm (fun c ↦ A c S) ∂P = (∫ S, ind1 S ∂P) +
        ∑ c : C, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∫ S, gC c i j S ∂P := by
      have hInt_C : ∀ c, Integrable
          (fun S ↦ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, gC c i j S) P := fun c ↦
        integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hgC_int c i j
      rw [hpt_decomp, integral_add hind1_int (integrable_finsetSum _ fun c _ ↦ hInt_C c),
        integral_finsetSum _ fun c _ ↦ hInt_C c]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun c _ ↦ hsum2 (gC c) (hgC_int c))
    have hsum_int_B : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∫ S, gB i j S ∂P =
        (∫ S, (N S : ℝ) ∂P) - ∫ S, ind1 S ∂P := by
      rw [← hsum2 gB hgB_int]; simp_rw [hgB_sum]
      exact integral_sub (Integrable.of_bound hN_meas.aestronglyMeasurable n
        (ae_of_all P fun S ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin n)))
        hind1_int
    have hpull : ∑ c : C, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∫ S, gC c i j S ∂P =
        q * ((∫ S, (N S : ℝ) ∂P) - ∫ S, ind1 S ∂P) := by
      rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j hj ↦ hg_rel c i j hj]
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hsum_int_B]
    have hpur_eq : (n : ℝ) * p_tot * q = (n : ℝ) * purityTerm p := by
      rw [purityTerm_of_sum_ne_zero (by rw [← hp_tot_eq]; exact hptot_pos.ne'), ← hp_tot_eq]
      dsimp [q]; simp_rw [div_pow, ← Finset.sum_div]; field_simp [hptot_pos.ne']
    rw [show ∫ S, purityTerm (fun c ↦ A c S) ∂P - (n : ℝ) * purityTerm p =
        (1 - q) * ∫ S, ind1 S ∂P by rw [hsum_int_C, hpull, hint_N]; linarith [hpur_eq]]
    exact ⟨mul_nonneg (sub_nonneg.mpr hq_le) (integral_nonneg fun S ↦ by
        dsimp [ind1]; split_ifs <;> norm_num),
      (mul_le_of_le_one_right (sub_nonneg.mpr hq_le) (by
        simpa using integral_mono hind1_int (integrable_const (1 : ℝ)) fun S ↦ by
          dsimp [ind1]; split_ifs <;> norm_num)).trans
        (sub_le_self 1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩

/-- Finite-sample expectation vs. population Gini bias: for i.i.d. draws from any probability
measure `ν`, `|E[giniSplitGain isLeft S] - popGiniGain π qL| ≤ 2 / n`. -/
theorem abs_expected_giniSplitGain_sub_popGiniGain_le {n : ℕ} (hn : 0 < n) {X C : Type*}
    [Fintype C] [DecidableEq C] [MeasurableSpace X] [MeasurableSpace C]
    [MeasurableSingletonClass C] (ν : Measure (X × C)) [IsProbabilityMeasure ν]
    {isLeft : X → Bool} (hleft : Measurable isLeft) :
    let π : C → ℝ := fun c ↦ ν.real {z : X × C | z.2 = c}
    let qL : C → ℝ := fun c ↦ ν.real {z : X × C | isLeft z.1 = true ∧ z.2 = c}
    |∫ S', giniSplitGain isLeft S' ∂Measure.pi (fun _ : Fin n ↦ ν) - popGiniGain π qL| ≤
      2 / (n : ℝ) := by
  classical
  dsimp only
  let P := Measure.pi (fun _ : Fin n ↦ ν)
  let π : C → ℝ := fun c ↦ ν.real {z : X × C | z.2 = c}
  let qL : C → ℝ := fun c ↦ ν.real {z : X × C | isLeft z.1 = true ∧ z.2 = c}
  let qR : C → ℝ := fun c ↦ ν.real {z : X × C | isLeft z.1 = false ∧ z.2 = c}
  let E : Bool → C → Set (X × C) := fun b c ↦ {z : X × C | isLeft z.1 = b ∧ z.2 = c}
  let EP : C → Set (X × C) := fun c ↦ {z : X × C | z.2 = c}
  have hmeas_b : ∀ b : Bool, ∀ c, MeasurableSet (E b c) := fun b c ↦
    ((measurableSet_singleton b).preimage (hleft.comp measurable_fst)).inter
      ((measurableSet_singleton c).preimage measurable_snd)
  have hdisj_b : ∀ b : Bool, Pairwise fun c₁ c₂ ↦ Disjoint (E b c₁) (E b c₂) := fun _ _ _ h ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h (h1.2.symm.trans h2.2)
  have hEP_meas : ∀ c, MeasurableSet (EP c) := fun c ↦
    (measurableSet_singleton c).preimage measurable_snd
  have hEP_disj : Pairwise fun c₁ c₂ ↦ Disjoint (EP c₁) (EP c₂) := fun _ _ h ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h (h1.symm.trans h2)
  let AL : (Fin n → X × C) → ℝ :=
    fun S ↦ purityTerm fun c ↦ ((Finset.univ.filter fun i ↦ S i ∈ E true c).card : ℝ)
  let AR : (Fin n → X × C) → ℝ :=
    fun S ↦ purityTerm fun c ↦ ((Finset.univ.filter fun i ↦ S i ∈ E false c).card : ℝ)
  let AP : (Fin n → X × C) → ℝ :=
    fun S ↦ purityTerm fun c ↦ ((Finset.univ.filter fun i ↦ S i ∈ EP c).card : ℝ)
  have hL_Icc :=
    integral_purityTerm_count_sub_mem_Icc (n := n) ν (E true) (hmeas_b true) (hdisj_b true)
  have hR_Icc :=
    integral_purityTerm_count_sub_mem_Icc (n := n) ν (E false) (hmeas_b false) (hdisj_b false)
  have hP_Icc := integral_purityTerm_count_sub_mem_Icc (n := n) ν EP hEP_meas hEP_disj
  have hInt_L : Integrable AL P :=
    integrable_purityTerm_event P (E true) (hmeas_b true) (hdisj_b true)
  have hInt_R : Integrable AR P :=
    integrable_purityTerm_event P (E false) (hmeas_b false) (hdisj_b false)
  have hInt_P : Integrable AP P := integrable_purityTerm_event P EP hEP_meas hEP_disj
  have hnat_int : (n : ℝ) * ∫ S', giniSplitGain isLeft S' ∂P =
      (∫ S', AL S' ∂P) + (∫ S', AR S' ∂P) - ∫ S', AP S' ∂P := by
    have hmul : (fun S' ↦ (n : ℝ) * giniSplitGain isLeft S') = fun S' ↦ AL S' + AR S' - AP S' :=
      funext fun S' ↦ by
        rw [nat_mul_giniSplitGain isLeft S']
        simp [AL, AR, AP, leftClassCount_def, rightClassCount_def, classCount_def, E, EP]
    rw [← integral_const_mul, hmul,
      integral_sub (f := fun S' ↦ AL S' + AR S') (g := AP) (hInt_L.add hInt_R) hInt_P,
      integral_add hInt_L hInt_R]
  have hpi_sum : ∑ c : C, π c = 1 := by
    have h := measureReal_iUnion_fintype (μ := ν) hEP_disj hEP_meas
    simpa [show (⋃ c : C, EP c) = Set.univ by ext z; simp [EP], probReal_univ] using h.symm
  have hqR_eq : π - qL = qR := funext fun c ↦ by
    have hm := measureReal_union (μ := ν)
      (Set.disjoint_left.mpr fun z h1 h2 ↦ Bool.noConfusion (h1.1.symm.trans h2.1) :
        Disjoint (E true c) (E false c)) (hmeas_b false c)
    rw [show E true c ∪ E false c = EP c by
      ext z; cases h : isLeft z.1 <;> simp [E, EP, h]] at hm
    dsimp [π, qL, qR]; linarith
  have hpop_mul : (n : ℝ) * popGiniGain π qL =
      (n : ℝ) * purityTerm qL + (n : ℝ) * purityTerm qR - (n : ℝ) * purityTerm π := by
    have hm := sum_mul_countGiniGain (cntL := qL) (cntR := π - qL)
      (fun _ ↦ measureReal_nonneg) fun c ↦ by
        rw [congrFun hqR_eq c]; exact measureReal_nonneg
    rw [show ∑ c, qL c + ∑ c, (π - qL) c = 1 by rw [← Finset.sum_add_distrib]; simp [← hpi_sum],
      one_mul, show qL + (π - qL) = π from funext fun c ↦ add_sub_cancel _ _] at hm
    rw [popGiniGain_def, hm, hqR_eq]; ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (le_div_iff₀' hn_pos).mpr ?_
  rw [← abs_of_pos hn_pos, ← abs_mul, mul_sub, hnat_int, hpop_mul, abs_le]
  exact ⟨by linarith [hL_Icc.1, hR_Icc.1, hP_Icc.2],
    by linarith [hL_Icc.2, hR_Icc.2, hP_Icc.1]⟩

/-- **Full Composed Error with Optimization Displacement**: under Gaussian class-conditionals
with bounded condition number `κ = σ_max / σ_min` and sketch rank error `ε_sketch ≤ 1 / 4`,
with probability at least `1 - δ - δ_sketch`, both the split-error plus threshold-displacement
bound `perTailRadius n d m δ + 4 * (1 + κ) * ε_sketch` and the end-to-end population-gain
error bound `perTailRadius n d m δ + 4 * (1 + κ) * ε_sketch + 2 / n` hold. -/
theorem cor_opt_displacement
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n d m : ℕ} {δ δ_sketch ε_sketch σ_min σ_max : ℝ}
    {X C ι : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C]
    (ν : Measure (X × C)) [IsProbabilityMeasure ν]
    (S : Ω → Fin n → X × C) (hS : MeasurePreserving S P (Measure.pi (fun _ : Fin n ↦ ν)))
    (feat : X → ℝ) (hfeat : Measurable feat)
    (π μ σ : C → ℝ)
    (hπ : ∀ c, π c = ν.real {z : X × C | z.2 = c})
    (hgauss : ∀ c v, ν.real {z : X × C | feat z.1 ≤ v ∧ z.2 = c} = gaussianLeftMass π μ σ v c)
    (hσ_min_pos : 0 < σ_min) (hσ_min : ∀ c, σ_min ≤ σ c) (hσ_max : ∀ c, σ c ≤ σ_max)
    (cands : Finset ι) (pred : ι → X → Bool) (hpred : ∀ p ∈ cands, Measurable (pred p))
    (sketchFrac : Ω → ι → C → ℝ)
    (c₁ c₂ : C) (phat : Ω → ι) (qhat₁ qhat₂ : Ω → ℝ)
    (E_sk : Set Ω) (hE_sk_meas : MeasurableSet E_sk) (hE_sk : 1 - δ_sketch ≤ P.real E_sk)
    (hE_sk_bounds : ∀ ω ∈ E_sk, ∀ p ∈ cands, ∀ c,
      0 ≤ sketchFrac ω p c ∧ sketchFrac ω p c ≤ 1)
    (hE_sk_err : ∀ ω ∈ E_sk, ∀ p ∈ cands, ∀ c,
      classCount (S ω) c ≠ 0 →
        |sketchFrac ω p c - empLeftFrac (pred p) (S ω) c| ≤ ε_sketch)
    (hE_sk_phat : ∀ ω ∈ E_sk, phat ω ∈ cands ∧
      pred (phat ω) = thresholdPred feat ((qhat₁ ω + qhat₂ ω) / 2))
    (hE_sk_q₁ : ∀ ω ∈ E_sk,
      |cdf (gaussianReal (μ c₁) ⟨(σ c₁) ^ 2, sq_nonneg (σ c₁)⟩) (qhat₁ ω) - 1 / 2| ≤ ε_sketch)
    (hE_sk_q₂ : ∀ ω ∈ E_sk,
      |cdf (gaussianReal (μ c₂) ⟨(σ c₂) ^ 2, sq_nonneg (σ c₂)⟩) (qhat₂ ω) - 1 / 2| ≤ ε_sketch)
    (hn : 0 < n) (hd : 1 ≤ d) (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε_sk0 : 0 ≤ ε_sketch) (hε_sk_le : ε_sketch ≤ 1 / 4)
    (hcands : cands.card ≤ d * m) :
    let v := (μ c₁ + μ c₂) / 2
    let vhat := fun ω ↦ (qhat₁ ω + qhat₂ ω) / 2
    let κ := σ_max / σ_min
    1 - δ - δ_sketch ≤ P.real {ω |
      |sketchGiniGain (S ω) (sketchFrac ω (phat ω)) -
          ∫ S', giniSplitGain (thresholdPred feat (vhat ω)) S'
            ∂Measure.pi (fun _ : Fin n ↦ ν)| +
        |gaussianPopGiniGain π μ σ v - gaussianPopGiniGain π μ σ (vhat ω)| ≤
          perTailRadius n d m δ + 4 * (1 + κ) * ε_sketch ∧
      |sketchGiniGain (S ω) (sketchFrac ω (phat ω)) - gaussianPopGiniGain π μ σ v| ≤
        perTailRadius n d m δ + 4 * (1 + κ) * ε_sketch + 2 / (n : ℝ)} := by
  dsimp only
  have hπ_nn : ∀ c, 0 ≤ π c := fun c ↦ by rw [hπ c]; exact measureReal_nonneg
  have hπ_sum : ∑ c : C, π c = 1 := by
    have hm := measureReal_iUnion_fintype (μ := ν) (fun _ _ h ↦ Set.disjoint_left.mpr
      fun _ (ha : _ = _) (hb : _ = _) ↦ h (ha.symm.trans hb))
      fun c ↦ (measurableSet_singleton c).preimage measurable_snd
    rw [show (⋃ c : C, Prod.snd ⁻¹' ({c} : Set C)) = Set.univ by ext z; simp,
      probReal_univ] at hm
    exact (Finset.sum_congr rfl fun c _ ↦ hπ c).trans hm.symm
  refine (badSample_compl_inter_prob_ge P (fun _ : Fin n ↦ ν) S hS cands pred hpred E_sk
    hE_sk_meas hE_sk hn hd hm hδ0 hδ1 hcands).trans (measureReal_mono fun ω ⟨hωB, hωE⟩ ↦ ?_)
  rcases hE_sk_phat ω hωE with ⟨hphat, hpred_eq⟩
  have hstat : |giniSplitGain (pred (phat ω)) (S ω) -
      ∫ S', giniSplitGain (pred (phat ω)) S' ∂Measure.pi (fun _ : Fin n ↦ ν)| <
      perTailRadius n d m δ := by
    by_contra hnot; exact hωB ⟨phat ω, hphat, not_lt.mp hnot⟩
  have hsk := abs_sketchGiniGain_sub_giniSplitGain_le hn (pred (phat ω)) (S ω)
    (sketchFrac ω (phat ω)) (hE_sk_bounds ω hωE (phat ω) hphat) hε_sk0
    (hE_sk_err ω hωE (phat ω) hphat)
  have hcomp : |sketchGiniGain (S ω) (sketchFrac ω (phat ω)) -
      ∫ S', giniSplitGain (thresholdPred feat ((qhat₁ ω + qhat₂ ω) / 2)) S'
        ∂Measure.pi (fun _ : Fin n ↦ ν)| ≤ perTailRadius n d m δ + 4 * ε_sketch := by
    rw [← hpred_eq]
    exact (abs_sub_le _ (giniSplitGain (pred (phat ω)) (S ω)) _).trans (by linarith)
  have hdisp := gaussianPopGiniGain_displacement_le hπ_nn hπ_sum hσ_min_pos hσ_min hσ_max
    hε_sk0 hε_sk_le (hE_sk_q₁ ω hωE) (hE_sk_q₂ ω hωE)
  have hbias := abs_expected_giniSplitGain_sub_popGiniGain_le (n := n) hn ν
    (measurable_thresholdPred hfeat ((qhat₁ ω + qhat₂ ω) / 2))
  dsimp only at hbias
  rw [show (fun c : C ↦ ν.real {z : X × C | z.2 = c}) = π from funext fun c ↦ (hπ c).symm,
    show (fun c : C ↦ ν.real {z : X × C |
        thresholdPred feat ((qhat₁ ω + qhat₂ ω) / 2) z.1 = true ∧ z.2 = c}) =
        gaussianLeftMass π μ σ ((qhat₁ ω + qhat₂ ω) / 2) by
      ext c; rw [show {z : X × C | thresholdPred feat ((qhat₁ ω + qhat₂ ω) / 2) z.1 = true ∧
          z.2 = c} = {z : X × C | feat z.1 ≤ (qhat₁ ω + qhat₂ ω) / 2 ∧ z.2 = c} by
        ext z; simp only [Set.mem_ofPred_eq, thresholdPred_apply, decide_eq_true_eq], hgauss],
    ← gaussianPopGiniGain_def] at hbias
  have h1 := abs_sub_le (sketchGiniGain (S ω) (sketchFrac ω (phat ω)))
    (∫ S', giniSplitGain (thresholdPred feat ((qhat₁ ω + qhat₂ ω) / 2)) S'
      ∂Measure.pi (fun _ : Fin n ↦ ν)) (gaussianPopGiniGain π μ σ ((μ c₁ + μ c₂) / 2))
  have h2 := abs_sub_le (gaussianPopGiniGain π μ σ ((μ c₁ + μ c₂) / 2))
    (gaussianPopGiniGain π μ σ ((qhat₁ ω + qhat₂ ω) / 2))
    (∫ S', giniSplitGain (thresholdPred feat ((qhat₁ ω + qhat₂ ω) / 2)) S'
      ∂Measure.pi (fun _ : Fin n ↦ ν))
  rw [abs_sub_comm (gaussianPopGiniGain π μ σ ((μ c₁ + μ c₂) / 2)),
    abs_sub_comm (gaussianPopGiniGain π μ σ ((qhat₁ ω + qhat₂ ω) / 2))] at h2
  exact ⟨by linarith, by linarith⟩

end CounterexamplesAndRepairs

/-! ### Joint non-vacuity witness -/

section NonVacuity

private lemma isProbabilityMeasure_twoMix :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • (gaussianReal 0 1).prod (Measure.dirac false) +
        (1 / 2 : ℝ≥0∞) • (gaussianReal 2 4).prod (Measure.dirac true)) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
    measure_univ, measure_univ, mul_one, mul_one]; exact ENNReal.add_halves 1

private lemma cdf_gaussianReal_zero_one_eighth_sub_half :
    |cdf (gaussianReal 0 1) (1 / 8) - 1 / 2| ≤ 1 / 16 := by
  have hpos : 0 ≤ cdf (gaussianReal 0 1) (1 / 8) - 1 / 2 := by
    have hle := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hle; linarith
  have hsqrt_gt : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_lt_sqrt (by norm_num)
      (show (2 : ℝ) ^ 2 < 2 * Real.pi by linarith [Real.pi_gt_three])
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := by linarith
  have hint : ∫ t in (0 : ℝ)..(1 / 8), gaussianPDFReal 0 1 t ≤
      (1 / 8) * (Real.sqrt (2 * Real.pi))⁻¹ := by
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (continuous_gaussianPDFReal_zero_one.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t _ ↦ by
          rw [TauCeti.Probability.gaussianPDFReal_zero_one]
          have hexp := Real.exp_le_one_iff.mpr (show -(t ^ 2 / 2) ≤ 0 by linarith [sq_nonneg t])
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (inv_pos.mpr hsqrt_pos).le
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
    simpa [one_div] using (inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hsqrt_gt).le
  rw [abs_of_nonneg hpos, cdf_gaussianReal_zero_one_sub_half]; nlinarith

/-- Joint non-vacuity witness on a two-component Gaussian mixture `(1/2) N(0, 1) + (1/2) N(2, 4)`
with `n = 100`, `d = 2`, `m = 1`, `δ = 1 / 4`, `δ_sketch = 1 / 4`, `ε_sketch = 1 / 16 ≤ 1 / 4`,
`σ_min = 1`, `σ_max = 2`, `κ = 2`, and `1 - δ - δ_sketch > 0`, instantiating `thm_composed`,
`gaussianPopGiniGain_displacement_le`, and `cor_opt_displacement`. -/
theorem composedError_nonvacuous :
    let ν : Measure (ℝ × Bool) :=
      (1 / 2 : ℝ≥0∞) • (gaussianReal 0 1).prod (Measure.dirac false) +
        (1 / 2 : ℝ≥0∞) • (gaussianReal 2 4).prod (Measure.dirac true)
    let π : Bool → ℝ := fun _ ↦ 1 / 2
    let μ : Bool → ℝ := fun c ↦ if c then 2 else 0
    let σ : Bool → ℝ := fun c ↦ if c then 2 else 1
    let P := Measure.pi (fun _ : Fin 100 ↦ ν)
    let isLeft : ℝ → Bool := thresholdPred id (19 / 16 : ℝ)
    let sketchFrac : (Fin 100 → ℝ × Bool) → Bool → ℝ := fun S c ↦ empLeftFrac isLeft S c
    (0 < (1 - (1 / 4 : ℝ) - 1 / 4 : ℝ)) ∧
      (∀ c, 0 ≤ π c) ∧ (∑ c : Bool, π c = 1) ∧
      (∀ c, (1 : ℝ) ≤ σ c ∧ σ c ≤ 2) ∧
      1 - (1 / 4 : ℝ) - 1 / 4 ≤ P.real {S |
        |sketchGiniGain S (sketchFrac S) -
            ∫ S', giniSplitGain isLeft S' ∂P| ≤
          perTailRadius 100 2 1 (1 / 4) + 4 * (1 / 16)} ∧
      |gaussianPopGiniGain π μ σ ((μ false + μ true) / 2) -
          gaussianPopGiniGain π μ σ (((1 / 8 : ℝ) + 9 / 4) / 2)| ≤
        4 * ((2 : ℝ) / 1) * (1 / 16) ∧
      1 - (1 / 4 : ℝ) - 1 / 4 ≤ P.real {S |
        |sketchGiniGain S (sketchFrac S) -
            ∫ S', giniSplitGain isLeft S' ∂P| +
          |gaussianPopGiniGain π μ σ ((μ false + μ true) / 2) -
              gaussianPopGiniGain π μ σ (((1 / 8 : ℝ) + 9 / 4) / 2)| ≤
            perTailRadius 100 2 1 (1 / 4) + 4 * (1 + (2 : ℝ) / 1) * (1 / 16) ∧
        |sketchGiniGain S (sketchFrac S) -
            gaussianPopGiniGain π μ σ ((μ false + μ true) / 2)| ≤
          perTailRadius 100 2 1 (1 / 4) + 4 * (1 + (2 : ℝ) / 1) * (1 / 16) + 2 / (100 : ℝ)} := by
  extract_lets ν π μ σ P isLeft sketchFrac
  let _inst : IsProbabilityMeasure ν := isProbabilityMeasure_twoMix
  have hπ_nn : ∀ c, 0 ≤ π c := fun _ ↦ by norm_num
  have hσ_b : ∀ c : Bool, (1 : ℝ) ≤ σ c ∧ σ c ≤ 2 := fun c ↦ by cases c <;> norm_num [σ]
  have hv_f : (⟨(σ false) ^ 2, sq_nonneg (σ false)⟩ : ℝ≥0) = (1 : ℝ≥0) :=
    NNReal.eq (by change (σ false) ^ 2 = 1; norm_num [σ])
  have hv_t : (⟨(σ true) ^ 2, sq_nonneg (σ true)⟩ : ℝ≥0) = (4 : ℝ≥0) :=
    NNReal.eq (by change (σ true) ^ 2 = 4; norm_num [σ])
  have hν_prod : ∀ (A : Set ℝ) (c : Bool), ν.real (A ×ˢ {c}) = (1 / 2 : ℝ) *
      (if c then (gaussianReal 2 4).real A else (gaussianReal 0 1).real A) := fun A c ↦ by
    rw [measureReal_def]; dsimp [ν]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _)]
    cases c <;> simp [show (true : Bool) ∉ ({false} : Set Bool) by decide,
      show (false : Bool) ∉ ({true} : Set Bool) by decide, ENNReal.toReal_mul, measureReal_def]
  have hπ_meas : ∀ c, π c = ν.real {z : ℝ × Bool | z.2 = c} := fun c ↦ by
    rw [show {z : ℝ × Bool | z.2 = c} = Set.univ ×ˢ {c} by ext z; simp, hν_prod]
    cases c <;> simp [π, probReal_univ]
  have hgauss : ∀ c v, ν.real {z : ℝ × Bool | z.1 ≤ v ∧ z.2 = c} =
      gaussianLeftMass π μ σ v c := fun c v ↦ by
    rw [show {z : ℝ × Bool | z.1 ≤ v ∧ z.2 = c} = Set.Iic v ×ˢ {c} by ext z; simp,
      hν_prod, gaussianLeftMass_apply]
    cases c
    · rw [hv_f, show μ false = 0 from rfl]; simp [π, cdf_eq_real]
    · rw [hv_t, show μ true = 2 from rfl]; simp [π, cdf_eq_real]
  have hq₁ : |cdf (gaussianReal (μ false) ⟨(σ false) ^ 2, sq_nonneg (σ false)⟩) (1 / 8) -
      1 / 2| ≤ 1 / 16 := by
    rw [hv_f, show μ false = 0 from rfl]; exact cdf_gaussianReal_zero_one_eighth_sub_half
  have hq₂ : |cdf (gaussianReal (μ true) ⟨(σ true) ^ 2, sq_nonneg (σ true)⟩) (9 / 4) -
      1 / 2| ≤ 1 / 16 := by
    rw [hv_t, show μ true = 2 from rfl,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 2 (by norm_num),
      show √((4 : ℝ≥0) : ℝ) = 2 by
        rw [NNReal.coe_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      show (9 / 4 - (2 : ℝ)) / 2 = 1 / 8 by norm_num]
    exact cdf_gaussianReal_zero_one_eighth_sub_half
  have hcor := cor_opt_displacement (n := 100) (d := 2) (m := 1) (δ := (1 / 4 : ℝ))
    (δ_sketch := (1 / 4 : ℝ)) (ε_sketch := (1 / 16 : ℝ)) (σ_min := (1 : ℝ)) (σ_max := (2 : ℝ))
    P ν id (MeasurePreserving.id P) id measurable_id π μ σ hπ_meas hgauss (by norm_num)
    (fun c ↦ (hσ_b c).1) (fun c ↦ (hσ_b c).2) ({()} : Finset Unit) (fun _ ↦ isLeft)
    (fun _ _ ↦ measurable_thresholdPred measurable_id _) (fun S _ c ↦ sketchFrac S c) false true
    (fun _ ↦ ()) (fun _ ↦ 1 / 8) (fun _ ↦ 9 / 4) Set.univ MeasurableSet.univ (by simp)
    (fun S _ _ _ c ↦ ⟨empLeftFrac_nonneg _ _ _, empLeftFrac_le_one _ _ _⟩)
    (fun S _ _ _ c _ ↦ by simp [sketchFrac])
    (fun _ _ ↦ ⟨Finset.mem_singleton_self (), by simp only [isLeft]; congr 1; norm_num⟩)
    (fun _ _ ↦ hq₁) (fun _ _ ↦ hq₂) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  dsimp only at hcor
  rw [show thresholdPred id (((1 / 8 : ℝ) + 9 / 4) / 2) = isLeft from by
    simp only [isLeft]; congr 1; norm_num] at hcor
  exact ⟨by norm_num, hπ_nn, by simp [π], hσ_b,
    thm_composed (n := 100) (d := 2) (m := 1) (δ := (1 / 4 : ℝ)) (δ_sketch := (1 / 4 : ℝ))
      (ε_sketch := (1 / 16 : ℝ)) P (fun _ : Fin 100 ↦ ν) id (MeasurePreserving.id P) isLeft
      (measurable_thresholdPred measurable_id _) sketchFrac Set.univ MeasurableSet.univ (by simp)
      (fun S _ c ↦ ⟨empLeftFrac_nonneg _ _ _, empLeftFrac_le_one _ _ _⟩)
      (fun S _ c _ ↦ by simp [sketchFrac]) (by decide) (by decide) (by decide) (by norm_num)
      (by norm_num) (by norm_num),
    gaussianPopGiniGain_displacement_le hπ_nn (by simp [π]) (by norm_num : (0 : ℝ) < 1)
      (fun c ↦ (hσ_b c).1) (fun c ↦ (hσ_b c).2) (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (by norm_num) hq₁ hq₂, hcor⟩

end NonVacuity

end Papers.arxiv_2605_11617
