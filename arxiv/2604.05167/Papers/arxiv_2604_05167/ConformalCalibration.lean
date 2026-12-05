module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Shen, Hung-po Chao, Haihao Lu, Patrick
   Jaillet, "End-to-End Learning of Correlated Operating Reserve Requirements in
   Security-Constrained Economic Dispatch", arXiv:2604.05167, https://arxiv.org/abs/2604.05167.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.CompProd
public import TauCeti.Probability.Exchangeability.Family

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Split-Conformal Calibration of Uncertainty Set Radii

This module formalizes the finite-sample split-conformal radius calibration theory and its
marginal coverage guarantees under conditional exchangeability and data splitting.

## Main declarations

* `conformalRadiusPaper`: the literal split-conformal radius expression from the source paper,
  `sInf {r : ℝ | 0 < r ∧ τ ≤ (1 + #{i | scores i ≤ r}) / (n + 1)}`.
* `conformalRadius`: the standard split-conformal radius
  `sInf {r : ℝ | 0 < r ∧ τ ≤ #{i | scores i ≤ r} / (n + 1)}`, together with
  `conformalRadius_def`, `conformalRadius_nonneg`, `measurable_conformalRadius`,
  `conformalRadius_le_iff`, and `conformalRadius_eq_orderStatistic`.
* `conformal_calibration_fixed`: finite-sample coverage guarantee `τ ≤ ℙ(S_new ≤ conformalRadius)`
  for an exchangeable `(n + 1)`-tuple of uncertainty realizations when `0 < τ` and
  `Nat.ceil ((n + 1 : ℝ) * τ) ≤ n`.
* `conformal_calibration_compProd` and `conformal_calibration`: conditional-exchangeability
  coverage guarantees formulated via a Markov kernel `κ` with exchangeable fibers and joint law
  `(μ.map θhat) ⊗ₘ κ`.
* `coverage_preserved_under_tuned_training`: coverage preservation when the learned shape
  parameter `θhat` is measurable with respect to `(D_train, D_tune)` and independent of the
  exchangeable calibration-and-test tuple.
* `conformalRadiusPaper_counterexample_with_sample_size_bound`,
  `conformalRadiusPaper_counterexample_without_sample_size_bound`, and
  `conformal_calibration_counterexample_without_sample_size_bound`: explicit counterexamples on
  `(0, 1) × (0, 1)` with uniform product measure and Euclidean norm score.

## Source correspondence

* Section III.C, equation `(eq:conformal-rho)`: `conformalRadiusPaper` (verbatim formula) and
  `conformalRadius` (order-statistic-consistent split-conformal radius).
* Section III.C, Assumption `asm:exchange` and Proposition `thm:conformal`, and Appendix C,
  Proof of Proposition `thm:conformal`: `conformal_calibration_fixed`, `conformal_calibration`.
* Appendix C, Corollary `cor:coverage-preserved`: `coverage_preserved_under_tuned_training`.

## Formalization Notes

1. **Numerator offset in equation `(eq:conformal-rho)` vs. Appendix C**:
   Equation `(eq:conformal-rho)` defines the conformal radius with `1 + ∑_{i=1}^n 1{S_i ≤ r}`
   in the numerator, requiring at least `⌈(n + 1)τ⌉ - 1` calibration scores below `r`.
   For `⌈(n + 1)τ⌉ = 1` (e.g., `n = 1`, `τ = 1/2`), this yields radius `0` rather than `S_{(1)}`,
   and for `2 ≤ ⌈(n + 1)τ⌉ ≤ n` it
   yields `S_{(⌈(n + 1)τ⌉ - 1)}` rather than `S_{(⌈(n + 1)τ⌉)}` as claimed in Appendix C,
   giving coverage `(⌈(n + 1)τ⌉ - 1)/(n + 1) < τ` on continuous i.i.d. scores (witnessed by
   `conformalRadiusPaper_counterexample_with_sample_size_bound` at `n = 1, τ = 1/2`, where
   coverage is `0 < 1/2`). Removing the spurious `+ 1` yields `conformalRadius`, which matches
   `S_{(⌈(n + 1)τ⌉)}` and satisfies the coverage guarantee whenever `⌈(n + 1)τ⌉ ≤ n`.
2. **Omitted sample-size condition `⌈(n + 1)τ⌉ ≤ n` in Proposition `thm:conformal` and
   Corollary `cor:coverage-preserved`**: Both results assert coverage at least `τ` for arbitrary
   `τ ∈ (0, 1)` without requiring `⌈(n + 1)τ⌉ ≤ n` (equivalently `τ ≤ n / (n + 1)`). When
   `τ > n / (n + 1)`, such as `n = 1, τ = 3/4`, the index `⌈(n + 1)τ⌉ = 2` exceeds `n`: the
   literal formula `conformalRadiusPaper` evaluates to `S_{(1)}` and attains coverage `1/2 < 3/4`
   (`conformalRadiusPaper_counterexample_without_sample_size_bound`), while the repaired
   `conformalRadius` has an empty threshold set and evaluates to `0` with coverage `0 < 3/4`
   (`conformal_calibration_counterexample_without_sample_size_bound`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2604_05167

/-! ### Split-conformal radius definitions and order-statistic API -/

/-- Verbatim split-conformal radius expression from the source paper, including the `+ 1` offset in
the empirical count numerator. -/
def conformalRadiusPaper {n : ℕ} (scores : Fin n → ℝ) (τ : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧
    τ ≤ (1 + (Finset.univ.filter fun i ↦ scores i ≤ r).card : ℝ) / ((n : ℝ) + 1)}

/-- Unfolding identity for `conformalRadiusPaper`. -/
theorem conformalRadiusPaper_def {n : ℕ} (scores : Fin n → ℝ) (τ : ℝ) :
    conformalRadiusPaper scores τ =
      sInf {r : ℝ | 0 < r ∧
        τ ≤ (1 + (Finset.univ.filter fun i ↦ scores i ≤ r).card : ℝ) / ((n : ℝ) + 1)} :=
  rfl

/-- `conformalRadiusPaper` is always nonnegative. -/
@[simp]
theorem conformalRadiusPaper_nonneg {n : ℕ} (scores : Fin n → ℝ) (τ : ℝ) :
    0 ≤ conformalRadiusPaper scores τ :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Standard split-conformal calibration radius at target coverage `τ ∈ (0, 1)`, defined as the
infimum of positive thresholds `r` for which at least `⌈(n + 1)τ⌉` calibration scores lie at or
below `r`. -/
def conformalRadius {n : ℕ} (scores : Fin n → ℝ) (τ : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧
    τ ≤ ((Finset.univ.filter fun i ↦ scores i ≤ r).card : ℝ) / ((n : ℝ) + 1)}

/-- Unfolding identity for `conformalRadius`. -/
theorem conformalRadius_def {n : ℕ} (scores : Fin n → ℝ) (τ : ℝ) :
    conformalRadius scores τ =
      sInf {r : ℝ | 0 < r ∧
        τ ≤ ((Finset.univ.filter fun i ↦ scores i ≤ r).card : ℝ) / ((n : ℝ) + 1)} :=
  rfl

/-- `conformalRadius` is always nonnegative. -/
@[simp]
theorem conformalRadius_nonneg {n : ℕ} (scores : Fin n → ℝ) (τ : ℝ) :
    0 ≤ conformalRadius scores τ :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

private lemma ceil_sub_one_lt {n : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hn : Nat.ceil ((n + 1 : ℝ) * τ) ≤ n) :
    Nat.ceil ((n + 1 : ℝ) * τ) - 1 < n := by
  have hpos : 0 < Nat.ceil ((n + 1 : ℝ) * τ) := Nat.ceil_pos.mpr (by positivity)
  omega

private lemma threshold_iff_orderStatistic_le {n : ℕ} (scores : Fin n → ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hn : Nat.ceil ((n + 1 : ℝ) * τ) ≤ n) (r : ℝ) :
    τ ≤ ((Finset.univ.filter fun i ↦ scores i ≤ r).card : ℝ) / ((n : ℝ) + 1) ↔
      TauCeti.orderStatistic ⟨Nat.ceil ((n + 1 : ℝ) * τ) - 1, ceil_sub_one_lt hτ hn⟩ scores ≤
        r := by
  have hm_pos : 0 < Nat.ceil ((n + 1 : ℝ) * τ) := Nat.ceil_pos.mpr (by positivity)
  let k : Fin n := ⟨Nat.ceil ((n + 1 : ℝ) * τ) - 1, ceil_sub_one_lt hτ hn⟩
  have hk_succ : (k : ℕ) + 1 = Nat.ceil ((n + 1 : ℝ) * τ) := by
    change Nat.ceil ((n + 1 : ℝ) * τ) - 1 + 1 = Nat.ceil ((n + 1 : ℝ) * τ)
    omega
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  conv_lhs =>
    rw [le_div_iff₀ hn1_pos, mul_comm τ ((n : ℝ) + 1), ← Nat.cast_one, ← Nat.cast_add,
      ← Nat.ceil_le]
    simp only [Nat.cast_add, Nat.cast_one]
  rw [TauCeti.orderStatistic_le_iff]
  change Nat.ceil ((n + 1 : ℝ) * τ) ≤ (Finset.univ.filter fun i ↦ scores i ≤ r).card ↔
    (k : ℕ) < (Finset.univ.filter fun i ↦ scores i ≤ r).card
  omega

/-- Representation of `conformalRadius` as the positive part of the `⌈(n + 1)τ⌉`-th order
statistic when `0 < τ` and `Nat.ceil ((n + 1 : ℝ) * τ) ≤ n`. -/
theorem conformalRadius_eq_max_zero_orderStatistic {n : ℕ} (scores : Fin n → ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hn : Nat.ceil ((n + 1 : ℝ) * τ) ≤ n) :
    conformalRadius scores τ =
      max 0 (scores (Tuple.sort scores
        ⟨Nat.ceil ((n + 1 : ℝ) * τ) - 1, by
          have hpos : 0 < Nat.ceil ((n + 1 : ℝ) * τ) := Nat.ceil_pos.mpr (by positivity)
          omega⟩)) := by
  let k : Fin n := ⟨Nat.ceil ((n + 1 : ℝ) * τ) - 1, ceil_sub_one_lt hτ hn⟩
  have hthresh : ∀ r : ℝ,
      τ ≤ ((Finset.univ.filter fun i ↦ scores i ≤ r).card : ℝ) / ((n : ℝ) + 1) ↔
        TauCeti.orderStatistic k scores ≤ r :=
    threshold_iff_orderStatistic_le scores hτ hn
  set q : ℝ := TauCeti.orderStatistic k scores
  have hset :
      {r : ℝ | 0 < r ∧
        τ ≤ ((Finset.univ.filter fun i ↦ scores i ≤ r).card : ℝ) / ((n : ℝ) + 1)} =
        {r : ℝ | 0 < r ∧ q ≤ r} := by
    ext r
    exact and_congr_right fun _ ↦ hthresh r
  have hq_def : scores (Tuple.sort scores k) = q :=
    (TauCeti.orderStatistic_def k scores).symm
  rw [conformalRadius_def, hset, hq_def]
  rcases le_or_gt q 0 with hq | hq
  · have hIoi : {r : ℝ | 0 < r ∧ q ≤ r} = Set.Ioi (0 : ℝ) := by
      ext r
      exact ⟨fun hr ↦ hr.1, fun hr ↦ ⟨hr, hq.trans hr.le⟩⟩
    rw [hIoi, csInf_Ioi, max_eq_left hq]
  · have hIci : {r : ℝ | 0 < r ∧ q ≤ r} = Set.Ici q := by
      ext r
      exact ⟨fun hr ↦ hr.2, fun hr ↦ ⟨hq.trans_le hr, hr⟩⟩
    rw [hIci, csInf_Ici, max_eq_right hq.le]

/-- Measurability of `conformalRadius` in the underlying score random variables when `0 < τ` and
`Nat.ceil ((n + 1 : ℝ) * τ) ≤ n`. -/
@[fun_prop]
theorem measurable_conformalRadius {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (scores : Fin n → Ω → ℝ) (hscores : ∀ i, Measurable (scores i))
    {τ : ℝ} (hτ : 0 < τ) (hn : Nat.ceil ((n + 1 : ℝ) * τ) ≤ n) :
    Measurable fun ω ↦ conformalRadius (fun i ↦ scores i ω) τ := by
  let k : Fin n := ⟨Nat.ceil ((n + 1 : ℝ) * τ) - 1, ceil_sub_one_lt hτ hn⟩
  have h_eq : (fun ω ↦ conformalRadius (fun i ↦ scores i ω) τ) =
      fun ω ↦ max 0 (TauCeti.orderStatistic k (fun i ↦ scores i ω)) := by
    ext ω
    rw [conformalRadius_eq_max_zero_orderStatistic _ hτ hn]
    rw [(TauCeti.orderStatistic_def k (fun i ↦ scores i ω)).symm]
  rw [h_eq]
  have hord : Measurable (TauCeti.orderStatistic k : (Fin n → ℝ) → ℝ) :=
    TauCeti.measurable_orderStatistic k
  exact measurable_const.max (hord.comp (Measurable.of_eval hscores))

private lemma measurable_conformalRadius_tuple {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (scores : Ω → Fin n → ℝ) (hscores : Measurable scores)
    {τ : ℝ} (hτ : 0 < τ) (hn : Nat.ceil ((n + 1 : ℝ) * τ) ≤ n) :
    Measurable fun ω ↦ conformalRadius (scores ω) τ :=
  measurable_conformalRadius (fun i ω ↦ scores ω i)
    (fun i ↦ (measurable_pi_apply i).comp hscores) hτ hn

/-- Sublevel characterization of `conformalRadius` for nonnegative thresholds `r ≥ 0` when
`0 < τ` and `Nat.ceil ((n + 1 : ℝ) * τ) ≤ n`. -/
theorem conformalRadius_le_iff {n : ℕ} (scores : Fin n → ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hn : Nat.ceil ((n + 1 : ℝ) * τ) ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    conformalRadius scores τ ≤ r ↔
      τ ≤ ((Finset.univ.filter fun i ↦ scores i ≤ r).card : ℝ) / ((n : ℝ) + 1) := by
  rw [conformalRadius_eq_max_zero_orderStatistic scores hτ hn]
  rw [← TauCeti.orderStatistic_def ⟨Nat.ceil ((n + 1 : ℝ) * τ) - 1, ceil_sub_one_lt hτ hn⟩ scores]
  rw [max_le_iff, and_iff_right hr]
  exact (threshold_iff_orderStatistic_le scores hτ hn r).symm

/-- Identification of `conformalRadius` with the `⌈(n + 1)τ⌉`-th order statistic (in `0`-based
indexing, index `Nat.ceil ((n + 1 : ℝ) * τ) - 1`) for nonnegative scores when `0 < τ` and
`Nat.ceil ((n + 1 : ℝ) * τ) ≤ n`. -/
theorem conformalRadius_eq_orderStatistic {n : ℕ} (scores : Fin n → ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hn : Nat.ceil ((n + 1 : ℝ) * τ) ≤ n) (hscores : ∀ i, 0 ≤ scores i) :
    conformalRadius scores τ =
      scores (Tuple.sort scores
        ⟨Nat.ceil ((n + 1 : ℝ) * τ) - 1, by
          have hpos : 0 < Nat.ceil ((n + 1 : ℝ) * τ) := Nat.ceil_pos.mpr (by positivity)
          omega⟩) := by
  rw [conformalRadius_eq_max_zero_orderStatistic scores hτ hn]
  exact max_eq_right (hscores _)

/-! ### Finite-sample conformal calibration guarantees -/

private lemma last_le_orderStatistic_imp_cal {n : ℕ} (x : Fin (n + 1) → ℝ)
    {k : ℕ} (hk : k < n) :
    x (Fin.last n) ≤ TauCeti.orderStatistic ⟨k, Nat.lt_succ_of_lt hk⟩ x →
      x (Fin.last n) ≤ TauCeti.orderStatistic ⟨k, hk⟩ (fun i : Fin n ↦ x i.castSucc) := by
  contrapose!
  intro hlt
  set c : ℝ := TauCeti.orderStatistic ⟨k, hk⟩ (fun i : Fin n ↦ x i.castSucc)
  have hcal_card : k < (Finset.univ.filter fun i : Fin n ↦ x i.castSucc ≤ c).card :=
    (TauCeti.orderStatistic_le_iff ⟨k, hk⟩ (fun i : Fin n ↦ x i.castSucc) c).mp le_rfl
  have hall_card : k < (Finset.univ.filter fun m : Fin (n + 1) ↦ x m ≤ c).card := by
    refine lt_of_lt_of_le hcal_card ?_
    refine Finset.card_le_card_of_injOn Fin.castSucc ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i _ j _ hij
      exact Fin.castSucc_injective n hij
  have hle : TauCeti.orderStatistic ⟨k, Nat.lt_succ_of_lt hk⟩ x ≤ c :=
    (TauCeti.orderStatistic_le_iff ⟨k, Nat.lt_succ_of_lt hk⟩ x c).mpr hall_card
  exact hle.trans_lt hlt

private lemma exchangeableFamily_comp {Ω α β ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} {X : ι → Ω → α}
    (hX : TauCeti.Probability.ExchangeableFamily μ X) (hX_meas : ∀ i, Measurable (X i))
    {f : α → β} (hf : Measurable f) :
    TauCeti.Probability.ExchangeableFamily μ (fun i ω ↦ f (X i ω)) := by
  refine TauCeti.Probability.ExchangeableFamily.intro fun m k l hk hl ↦ ?_
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def]
  have hmap : ∀ g : Fin m → ι,
      μ.map (fun ω (i : Fin m) ↦ f (X (g i) ω)) =
        (TauCeti.Probability.blockLaw μ X g).map (fun (u : Fin m → α) (i : Fin m) ↦ f (u i)) := by
    intro g
    rw [TauCeti.Probability.blockLaw_def, Measure.map_map]
    · rfl
    · exact Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
    · exact Measurable.of_eval fun i ↦ hX_meas (g i)
  rw [hmap k, hmap l, hX.blockLaw_eq k l hk hl]

private theorem exchangeable_orderStatistic_coverage {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (X : Fin (n + 1) → Ω → ℝ)
    (hX : TauCeti.Probability.ExchangeableFamily μ X) (hX_meas : ∀ i, Measurable (X i))
    (k : Fin (n + 1)) :
    ((k : ℝ) + 1) / ((n : ℝ) + 1) ≤
      μ.real {ω | X (Fin.last n) ω ≤ TauCeti.orderStatistic k (fun i ↦ X i ω)} := by
  let T : (Fin (n + 1) → ℝ) → ℝ := TauCeti.orderStatistic k
  have hT : Measurable T := TauCeti.measurable_orderStatistic k
  let A : Fin (n + 1) → Set Ω := fun j ↦ {ω | X j ω ≤ T (fun i ↦ X i ω)}
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦
    measurableSet_le (hX_meas j) (hT.comp (Measurable.of_eval hX_meas))
  have hsymm : ∀ j : Fin (n + 1), μ (A j) = μ (A (Fin.last n)) := by
    intro j
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap (Fin.last n) j
    let E : Set (Fin (n + 1) → ℝ) := {x | x (Fin.last n) ≤ T x}
    have hE : MeasurableSet E := measurableSet_le (measurable_pi_apply (Fin.last n)) hT
    let Φ : Ω → Fin (n + 1) → ℝ := fun ω i ↦ X i ω
    let Φσ : Ω → Fin (n + 1) → ℝ := fun ω i ↦ X (σ i) ω
    have hΦ : Measurable Φ := Measurable.of_eval hX_meas
    have hΦσ : Measurable Φσ := Measurable.of_eval fun i ↦ hX_meas (σ i)
    have hpre_last : Φ ⁻¹' E = A (Fin.last n) := rfl
    have hpre_j : Φσ ⁻¹' E = A j := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, A, Φσ, T]
      have hswap : X (σ (Fin.last n)) ω = X j ω := by simp [σ]
      have hperm : TauCeti.orderStatistic k (fun i ↦ X (σ i) ω) =
          TauCeti.orderStatistic k (fun i ↦ X i ω) :=
        TauCeti.orderStatistic_comp_perm k (fun i ↦ X i ω) σ
      rw [hswap, hperm]
    have hmap_eq : μ.map Φσ = μ.map Φ :=
      hX.map_eq_of_injective (fun i ↦ (hX_meas i).aemeasurable) σ.injective Function.injective_id
    rw [← hpre_j, ← hpre_last, ← Measure.map_apply hΦσ hE, ← Measure.map_apply hΦ hE, hmap_eq]
  have hpoint : ∀ ω : Ω, ((k + 1 : ℕ) : ENNReal) ≤ ∑ j : Fin (n + 1), (A j).indicator 1 ω := by
    intro ω
    have hcard :
        (k : ℕ) < (Finset.univ.filter fun j : Fin (n + 1) ↦ X j ω ≤ T (fun i ↦ X i ω)).card :=
      (TauCeti.orderStatistic_le_iff k (fun i ↦ X i ω) (T (fun i ↦ X i ω))).mp le_rfl
    have hsum : ∑ j : Fin (n + 1), (A j).indicator (1 : Ω → ENNReal) ω =
        ((Finset.univ.filter fun j : Fin (n + 1) ↦ X j ω ≤ T (fun i ↦ X i ω)).card : ENNReal) := by
      simp only [A, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
    exact Nat.cast_le.mpr hcard
  have hlint : ((k + 1 : ℕ) : ENNReal) ≤ ((n + 1 : ℕ) : ENNReal) * μ (A (Fin.last n)) := by
    calc
      ((k + 1 : ℕ) : ENNReal)
        = ∫⁻ _, ((k + 1 : ℕ) : ENNReal) ∂μ := by simp
      _ ≤ ∫⁻ ω, ∑ j : Fin (n + 1), (A j).indicator 1 ω ∂μ :=
          lintegral_mono hpoint
      _ = ∑ j : Fin (n + 1), ∫⁻ ω, (A j).indicator 1 ω ∂μ :=
          lintegral_finsetSum Finset.univ fun j _ ↦ measurable_const.indicator (hA_meas j)
      _ = ∑ j : Fin (n + 1), μ (A j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact lintegral_indicator_one (hA_meas j)
      _ = ∑ _j : Fin (n + 1), μ (A (Fin.last n)) :=
          Finset.sum_congr rfl fun j _ ↦ hsymm j
      _ = ((n + 1 : ℕ) : ENNReal) * μ (A (Fin.last n)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hreal : ((k : ℝ) + 1) ≤ ((n : ℝ) + 1) * μ.real (A (Fin.last n)) := by
    have hnonneg : (0 : ℝ) ≤ ((n : ℝ) + 1) * μ.real (A (Fin.last n)) :=
      mul_nonneg (by positivity) ENNReal.toReal_nonneg
    have hofReal : ((n + 1 : ℕ) : ENNReal) * μ (A (Fin.last n)) =
        ENNReal.ofReal (((n : ℝ) + 1) * μ.real (A (Fin.last n))) := by
      rw [Measure.real, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal (measure_ne_top μ _)]
      congr 1
      rw [← ENNReal.ofReal_natCast (n + 1), Nat.cast_add, Nat.cast_one]
    rw [hofReal] at hlint
    have htoReal := ENNReal.toReal_le_of_le_ofReal hnonneg hlint
    rw [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at htoReal
    exact htoReal
  exact (div_le_iff₀' (by positivity)).mpr hreal

private theorem conformal_calibration_fixed_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (X : Fin (n + 1) → Ω → ℝ)
    (hX : TauCeti.Probability.ExchangeableFamily μ X) (hX_meas : ∀ i, Measurable (X i))
    (hX_nonneg : ∀ i ω, 0 ≤ X i ω)
    {τ : ℝ} (hτ : 0 < τ) (hn : Nat.ceil ((n + 1 : ℝ) * τ) ≤ n) :
    τ ≤ μ.real {ω | X (Fin.last n) ω ≤
      conformalRadius (fun i : Fin n ↦ X i.castSucc ω) τ} := by
  set m := Nat.ceil ((n + 1 : ℝ) * τ)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hk_lt : m - 1 < n := ceil_sub_one_lt hτ hn
  let k_n1 : Fin (n + 1) := ⟨m - 1, Nat.lt_succ_of_lt hk_lt⟩
  have hcov := exchangeable_orderStatistic_coverage μ X hX hX_meas k_n1
  have htau_le : τ ≤ ((k_n1 : ℝ) + 1) / ((n : ℝ) + 1) := by
    have hk_eq : ((k_n1 : ℝ) + 1) = (m : ℝ) := by
      change ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ)
      exact_mod_cast (Nat.sub_add_cancel hm_pos)
    have hmul : τ * ((n : ℝ) + 1) = (n + 1 : ℝ) * τ := by ring
    rw [hk_eq, le_div_iff₀ (by positivity), hmul]
    exact Nat.le_ceil ((n + 1 : ℝ) * τ)
  have hsub :
      {ω | X (Fin.last n) ω ≤ TauCeti.orderStatistic k_n1 (fun i ↦ X i ω)} ⊆
        {ω | X (Fin.last n) ω ≤ conformalRadius (fun i : Fin n ↦ X i.castSucc ω) τ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [conformalRadius_eq_orderStatistic _ hτ hn fun i ↦ hX_nonneg i.castSucc ω]
    rw [← TauCeti.orderStatistic_def ⟨Nat.ceil ((n + 1 : ℝ) * τ) - 1, ceil_sub_one_lt hτ hn⟩
      (fun i : Fin n ↦ X i.castSucc ω)]
    exact last_le_orderStatistic_imp_cal (fun i ↦ X i ω) hk_lt hω
  exact htau_le.trans (hcov.trans (measureReal_mono hsub))

/-- Finite-sample split-conformal coverage guarantee for a fixed score function `s` and an
exchangeable `(n + 1)`-tuple `U` of uncertainty realizations when `0 < τ` and
`Nat.ceil ((n + 1 : ℝ) * τ) ≤ n`. -/
theorem conformal_calibration_fixed {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d n : ℕ} (U : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin d))
    (hU : TauCeti.Probability.ExchangeableFamily μ U) (hU_meas : ∀ i, Measurable (U i))
    (s : EuclideanSpace ℝ (Fin d) → ℝ) (hs_nonneg : ∀ u, 0 ≤ s u) (hs_meas : Measurable s)
    {τ : ℝ} (hτ : 0 < τ) (hn : Nat.ceil ((n + 1 : ℝ) * τ) ≤ n) :
    τ ≤ μ.real {ω | s (U (Fin.last n) ω) ≤
      conformalRadius (fun i : Fin n ↦ s (U i.castSucc ω)) τ} :=
  conformal_calibration_fixed_real μ (fun i ω ↦ s (U i ω))
    (exchangeableFamily_comp hU hU_meas hs_meas) (fun i ↦ hs_meas.comp (hU_meas i))
    (fun i ω ↦ hs_nonneg (U i ω)) hτ hn

/-- Finite-sample split-conformal coverage guarantee on a composition-product probability space
`ν ⊗ₘ κ` where `κ` is a Markov kernel whose fibers `κ θ` are exchangeable families. -/
theorem conformal_calibration_compProd {Θ : Type*} [MeasurableSpace Θ]
    (ν : Measure Θ) [IsProbabilityMeasure ν] {d n : ℕ}
    (κ : ProbabilityTheory.Kernel Θ (Fin (n + 1) → EuclideanSpace ℝ (Fin d)))
    [ProbabilityTheory.IsMarkovKernel κ]
    (h_exch : ∀ θ, TauCeti.Probability.ExchangeableFamily (κ θ) (fun i x ↦ x i))
    (s : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hs_nonneg : ∀ θ u, 0 ≤ s θ u) (hs_meas : Measurable (Function.uncurry s))
    {τ : ℝ} (hτ : 0 < τ) (hn : Nat.ceil ((n + 1 : ℝ) * τ) ≤ n) :
    τ ≤ (ν ⊗ₘ κ).real {p : Θ × (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) |
      s p.1 (p.2 (Fin.last n)) ≤
        conformalRadius (fun i : Fin n ↦ s p.1 (p.2 i.castSucc)) τ} := by
  let E : Set (Θ × (Fin (n + 1) → EuclideanSpace ℝ (Fin d))) :=
    {p | s p.1 (p.2 (Fin.last n)) ≤
      conformalRadius (fun i : Fin n ↦ s p.1 (p.2 i.castSucc)) τ}
  have h_eval : ∀ j : Fin (n + 1),
      Measurable fun p : Θ × (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ↦ s p.1 (p.2 j) :=
    fun j ↦ hs_meas.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have h_rad : Measurable fun p : Θ × (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ↦
      conformalRadius (fun i : Fin n ↦ s p.1 (p.2 i.castSucc)) τ :=
    measurable_conformalRadius_tuple _ (Measurable.of_eval fun i ↦ h_eval i.castSucc) hτ hn
  have hE : MeasurableSet E := measurableSet_le (h_eval (Fin.last n)) h_rad
  have h_fiber : ∀ θ : Θ, ENNReal.ofReal τ ≤ κ θ (Prod.mk θ ⁻¹' E) := by
    intro θ
    have h_exch_s : TauCeti.Probability.ExchangeableFamily (κ θ)
        (fun i (x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ↦ s θ (x i)) :=
      exchangeableFamily_comp (h_exch θ) (fun i ↦ measurable_pi_apply i)
        (hs_meas.comp measurable_prodMk_left)
    have hfix := conformal_calibration_fixed_real (κ θ) (fun i x ↦ s θ (x i)) h_exch_s
      (fun i ↦ (hs_meas.comp measurable_prodMk_left).comp (measurable_pi_apply i))
      (fun i x ↦ hs_nonneg θ (x i)) hτ hn
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (κ θ) _)).mpr hfix
  have h_comp : ENNReal.ofReal τ ≤ (ν ⊗ₘ κ) E := by
    rw [Measure.compProd_apply hE]
    have hconst : ENNReal.ofReal τ = ∫⁻ _, ENNReal.ofReal τ ∂ν := by simp
    rw [hconst]
    exact lintegral_mono h_fiber
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (ν ⊗ₘ κ) E)).mp h_comp

/-- Conditional split-conformal calibration guarantee: when the joint law of `(θhat, U)` equals
`(μ.map θhat) ⊗ₘ κ` for a Markov kernel `κ` whose conditional laws `κ θ` are exchangeable, the
calibrated uncertainty set achieves marginal coverage at least `τ` whenever `0 < τ` and
`Nat.ceil ((n + 1 : ℝ) * τ) ≤ n`. -/
theorem conformal_calibration {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d n : ℕ}
    (θhat : Ω → Θ) (hθ : Measurable θhat)
    (U : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin d)) (hU_meas : ∀ i, Measurable (U i))
    (κ : ProbabilityTheory.Kernel Θ (Fin (n + 1) → EuclideanSpace ℝ (Fin d)))
    [ProbabilityTheory.IsMarkovKernel κ]
    (h_joint : μ.map (fun ω ↦ (θhat ω, fun i ↦ U i ω)) = (μ.map θhat) ⊗ₘ κ)
    (h_exch : ∀ θ, TauCeti.Probability.ExchangeableFamily (κ θ) (fun i x ↦ x i))
    (s : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hs_nonneg : ∀ θ u, 0 ≤ s θ u) (hs_meas : Measurable (Function.uncurry s))
    {τ : ℝ} (hτ : 0 < τ) (hn : Nat.ceil ((n + 1 : ℝ) * τ) ≤ n) :
    τ ≤ μ.real {ω | s (θhat ω) (U (Fin.last n) ω) ≤
      conformalRadius (fun i : Fin n ↦ s (θhat ω) (U i.castSucc ω)) τ} := by
  let E : Set (Θ × (Fin (n + 1) → EuclideanSpace ℝ (Fin d))) :=
    {p | s p.1 (p.2 (Fin.last n)) ≤
      conformalRadius (fun i : Fin n ↦ s p.1 (p.2 i.castSucc)) τ}
  have h_eval : ∀ j : Fin (n + 1),
      Measurable fun p : Θ × (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ↦ s p.1 (p.2 j) :=
    fun j ↦ hs_meas.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have h_rad : Measurable fun p : Θ × (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ↦
      conformalRadius (fun i : Fin n ↦ s p.1 (p.2 i.castSucc)) τ :=
    measurable_conformalRadius_tuple _ (Measurable.of_eval fun i ↦ h_eval i.castSucc) hτ hn
  have hE : MeasurableSet E := measurableSet_le (h_eval (Fin.last n)) h_rad
  let φ : Ω → Θ × (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ (θhat ω, fun i ↦ U i ω)
  have hφ : Measurable φ := hθ.prodMk (Measurable.of_eval hU_meas)
  have h_isProb : IsProbabilityMeasure (μ.map θhat) :=
    (Measure.isProbabilityMeasure_map_iff hθ.aemeasurable).mpr inferInstance
  have h_prod := conformal_calibration_compProd (μ.map θhat) κ h_exch s hs_nonneg hs_meas hτ hn
  have h_meas_eq : μ (φ ⁻¹' E) = ((μ.map θhat) ⊗ₘ κ) E := by
    rw [← Measure.map_apply hφ hE, h_joint]
  have hpre : φ ⁻¹' E =
      {ω | s (θhat ω) (U (Fin.last n) ω) ≤
        conformalRadius (fun i : Fin n ↦ s (θhat ω) (U i.castSucc ω)) τ} :=
    rfl
  have h_real_eq : μ.real (φ ⁻¹' E) = ((μ.map θhat) ⊗ₘ κ).real E :=
    congrArg ENNReal.toReal h_meas_eq
  rw [← hpre, h_real_eq]
  exact h_prod

private lemma indepFun_of_measurable_comap {Ω α β γ : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure Ω} {Z : Ω → α} {f : Ω → β} {g : Ω → γ}
    (hf : Measurable[MeasurableSpace.comap Z inferInstance] f)
    (h_indep : ProbabilityTheory.IndepFun Z g μ) :
    ProbabilityTheory.IndepFun f g μ := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul] at h_indep ⊢
  intro s t hs ht
  obtain ⟨u, hu, hsu⟩ := hf hs
  rw [← hsu]
  exact h_indep u t hu ht

private lemma exchangeableFamily_map_pi {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {n : ℕ} {U : Fin (n + 1) → Ω → α}
    (hU : TauCeti.Probability.ExchangeableFamily μ U) (hU_meas : ∀ i, Measurable (U i)) :
    TauCeti.Probability.ExchangeableFamily (μ.map fun ω (i : Fin (n + 1)) ↦ U i ω)
      (fun i x ↦ x i) := by
  refine TauCeti.Probability.ExchangeableFamily.intro fun m k l hk hl ↦ ?_
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def]
  have hΦ : Measurable fun ω (i : Fin (n + 1)) ↦ U i ω := Measurable.of_eval hU_meas
  have hmap : ∀ g : Fin m → Fin (n + 1),
      (μ.map fun ω (i : Fin (n + 1)) ↦ U i ω).map (fun x (i : Fin m) ↦ x (g i)) =
        TauCeti.Probability.blockLaw μ U g := by
    intro g
    rw [TauCeti.Probability.blockLaw_def, Measure.map_map]
    · rfl
    · exact Measurable.of_eval fun i ↦ measurable_pi_apply (g i)
    · exact hΦ
  rw [hmap k, hmap l, hU.blockLaw_eq k l hk hl]

/-- Coverage preservation under tuned training: if `θhat` is measurable with respect to the
training-and-tuning pair `(D_train, D_tune)`, and `(D_train, D_tune)` is independent of the
exchangeable calibration-and-test tuple `U`, then split-conformal calibration achieves coverage
at least `τ` whenever `0 < τ` and `Nat.ceil ((n + 1 : ℝ) * τ) ≤ n`. -/
theorem coverage_preserved_under_tuned_training
    {Ω α_train α_tune Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α_train] [MeasurableSpace α_tune] [MeasurableSpace Θ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d n : ℕ}
    (D_train : Ω → α_train) (h_train : Measurable D_train)
    (D_tune : Ω → α_tune) (h_tune : Measurable D_tune)
    (θhat : Ω → Θ)
    (hθ : Measurable[MeasurableSpace.comap (fun ω ↦ (D_train ω, D_tune ω)) inferInstance] θhat)
    (U : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin d))
    (hU : TauCeti.Probability.ExchangeableFamily μ U) (hU_meas : ∀ i, Measurable (U i))
    (h_indep : ProbabilityTheory.IndepFun
      (fun ω ↦ (D_train ω, D_tune ω)) (fun ω (i : Fin (n + 1)) ↦ U i ω) μ)
    (s : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hs_nonneg : ∀ θ u, 0 ≤ s θ u) (hs_meas : Measurable (Function.uncurry s))
    {τ : ℝ} (hτ : 0 < τ) (hn : Nat.ceil ((n + 1 : ℝ) * τ) ≤ n) :
    τ ≤ μ.real {ω | s (θhat ω) (U (Fin.last n) ω) ≤
      conformalRadius (fun i : Fin n ↦ s (θhat ω) (U i.castSucc ω)) τ} := by
  have hθ_meas : Measurable θhat :=
    hθ.mono (h_train.prodMk h_tune).comap_le le_rfl
  have hU_pi : Measurable fun ω (i : Fin (n + 1)) ↦ U i ω :=
    Measurable.of_eval hU_meas
  have h_indep_θ : ProbabilityTheory.IndepFun θhat (fun ω (i : Fin (n + 1)) ↦ U i ω) μ :=
    indepFun_of_measurable_comap hθ h_indep
  let ν_U : Measure (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :=
    μ.map fun ω (i : Fin (n + 1)) ↦ U i ω
  have h_isProb_U : IsProbabilityMeasure ν_U :=
    (Measure.isProbabilityMeasure_map_iff hU_pi.aemeasurable).mpr inferInstance
  let κ : ProbabilityTheory.Kernel Θ (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :=
    ProbabilityTheory.Kernel.const Θ ν_U
  have h_joint : μ.map (fun ω ↦ (θhat ω, fun i ↦ U i ω)) = (μ.map θhat) ⊗ₘ κ := by
    rw [h_indep_θ.map_prod_eq_prod_map_map hθ_meas.aemeasurable hU_pi.aemeasurable,
      Measure.compProd_const]
  exact conformal_calibration μ θhat hθ_meas U hU_meas κ h_joint
    (fun _ ↦ exchangeableFamily_map_pi hU hU_meas) s hs_nonneg hs_meas hτ hn

/-- Specialization of `coverage_preserved_under_tuned_training` when `θhat` is given explicitly
as a measurable function of `(D_train ω, D_tune ω)`. -/
theorem coverage_preserved_under_tuned_training_comp
    {Ω α_train α_tune Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α_train] [MeasurableSpace α_tune] [MeasurableSpace Θ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d n : ℕ}
    (D_train : Ω → α_train) (h_train : Measurable D_train)
    (D_tune : Ω → α_tune) (h_tune : Measurable D_tune)
    (train : α_train × α_tune → Θ) (htrain : Measurable train)
    (U : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin d))
    (hU : TauCeti.Probability.ExchangeableFamily μ U) (hU_meas : ∀ i, Measurable (U i))
    (h_indep : ProbabilityTheory.IndepFun
      (fun ω ↦ (D_train ω, D_tune ω)) (fun ω (i : Fin (n + 1)) ↦ U i ω) μ)
    (s : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hs_nonneg : ∀ θ u, 0 ≤ s θ u) (hs_meas : Measurable (Function.uncurry s))
    {τ : ℝ} (hτ : 0 < τ) (hn : Nat.ceil ((n + 1 : ℝ) * τ) ≤ n) :
    τ ≤ μ.real {ω | s (train (D_train ω, D_tune ω)) (U (Fin.last n) ω) ≤
      conformalRadius
        (fun i : Fin n ↦ s (train (D_train ω, D_tune ω)) (U i.castSucc ω)) τ} :=
  coverage_preserved_under_tuned_training μ D_train h_train D_tune h_tune
    (fun ω ↦ train (D_train ω, D_tune ω)) (htrain.comp (comap_measurable _))
    U hU hU_meas h_indep s hs_nonneg hs_meas hτ hn

/-! ### Explicit counterexamples for the source discrepancies -/

/-- Product uniform measure on `(0, 1) × (0, 1)` used to witness the finite-sample conformal
calibration counterexamples. -/
def counterexampleMeasure : Measure (ℝ × ℝ) :=
  (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
    (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Unfolding identity for `counterexampleMeasure`. -/
theorem counterexampleMeasure_def :
    counterexampleMeasure =
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  rfl

/-- `counterexampleMeasure` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_counterexampleMeasure :
    IsProbabilityMeasure counterexampleMeasure := by
  let _ : IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  rw [counterexampleMeasure_def]
  infer_instance

private lemma continuous_embedOne :
    Continuous fun x : ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)

private lemma norm_embedOne (x : ℝ) :
    ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x)‖ = |x| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

/-- Two-sample `1`-dimensional uncertainty pair on `ℝ × ℝ` mapping `(x, y)` to `(x, y)` inside
`EuclideanSpace ℝ (Fin 1)`. -/
def counterexampleU (i : Fin 2) (ω : ℝ × ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ if i = 0 then ω.1 else ω.2)

/-- Evaluation of `counterexampleU` at index `0`. -/
@[simp]
theorem counterexampleU_zero (ω : ℝ × ℝ) :
    counterexampleU 0 ω = (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ ω.1) :=
  rfl

/-- Evaluation of `counterexampleU` at index `1`. -/
@[simp]
theorem counterexampleU_one (ω : ℝ × ℝ) :
    counterexampleU 1 ω = (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ ω.2) :=
  rfl

/-- Euclidean gauge score `u ↦ ‖u‖` of the unit interval `[-1, 1]` in
`EuclideanSpace ℝ (Fin 1)`. -/
def counterexampleScore (u : EuclideanSpace ℝ (Fin 1)) : ℝ := ‖u‖

/-- Unfolding identity for `counterexampleScore`. -/
theorem counterexampleScore_def (u : EuclideanSpace ℝ (Fin 1)) :
    counterexampleScore u = ‖u‖ :=
  rfl

private lemma measurable_counterexampleU (i : Fin 2) : Measurable (counterexampleU i) := by
  fin_cases i
  · exact continuous_embedOne.measurable.comp measurable_fst
  · exact continuous_embedOne.measurable.comp measurable_snd

/-- `counterexampleU` is an exchangeable pair under `counterexampleMeasure`. -/
theorem exchangeableFamily_counterexampleU :
    TauCeti.Probability.ExchangeableFamily counterexampleMeasure counterexampleU := by
  refine TauCeti.Probability.ExchangeableFamily.intro fun m k l hk hl ↦ ?_
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def]
  have hm : m ≤ 2 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective k hk
  have hswap_meas : counterexampleMeasure.map Prod.swap = counterexampleMeasure := by
    rw [counterexampleMeasure_def]
    exact Measure.prod_swap
  have h_eq_or_swap :
      k = l ∨ (fun ω (i : Fin m) ↦ counterexampleU (l i) ω) =
        (fun ω (i : Fin m) ↦ counterexampleU (k i) ω) ∘ Prod.swap := by
    rcases Nat.le_succ_iff.mp hm with hm1 | rfl
    · rcases Nat.le_succ_iff.mp hm1 with hm0 | rfl
      · obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm0
        left
        funext i
        exact i.elim0
      · rcases eq_or_ne (k 0) (l 0) with h0 | h0
        · left
          funext i
          fin_cases i
          exact h0
        · right
          funext ω i
          fin_cases i
          have hk0 : k 0 = 0 ∨ k 0 = 1 := by omega
          have hl0 : l 0 = 0 ∨ l 0 = 1 := by omega
          rcases hk0 with hk0 | hk0 <;> rcases hl0 with hl0 | hl0
          · exact absurd (hk0.trans hl0.symm) h0
          · simp [hk0, hl0]
          · simp [hk0, hl0]
          · exact absurd (hk0.trans hl0.symm) h0
    · have hk01 : k 0 ≠ k 1 := fun h ↦ absurd (hk h) (by decide)
      have hl01 : l 0 ≠ l 1 := fun h ↦ absurd (hl h) (by decide)
      rcases eq_or_ne (k 0) (l 0) with h0 | h0
      · have h1 : k 1 = l 1 := by omega
        left
        funext i
        fin_cases i <;> assumption
      · have h01 : l 0 = k 1 := by omega
        have h10 : l 1 = k 0 := by omega
        right
        funext ω i
        fin_cases i
        · dsimp
          rw [h01]
          rcases (show k 1 = 0 ∨ k 1 = 1 by omega) with h1 | h1 <;>
            rcases (show k 0 = 0 ∨ k 0 = 1 by omega) with h2 | h2
          · exact absurd (h2.trans h1.symm) hk01
          · simp [h1, h2]
          · simp [h1, h2]
          · exact absurd (h2.trans h1.symm) hk01
        · dsimp
          rw [h10]
          rcases (show k 0 = 0 ∨ k 0 = 1 by omega) with h1 | h1 <;>
            rcases (show k 1 = 0 ∨ k 1 = 1 by omega) with h2 | h2
          · exact absurd (h1.trans h2.symm) hk01
          · simp [h1, h2]
          · simp [h1, h2]
          · exact absurd (h1.trans h2.symm) hk01
  rcases h_eq_or_swap with rfl | hcomp
  · rfl
  · rw [hcomp, ← Measure.map_map]
    · rw [hswap_meas]
    · exact Measurable.of_eval fun i ↦ measurable_counterexampleU (k i)
    · exact measurable_swap

private lemma conformalRadiusPaper_one_half (x : ℝ) :
    conformalRadiusPaper (fun _ : Fin 1 ↦ x) (1 / 2) = 0 := by
  rw [conformalRadiusPaper_def]
  have hset :
      {r : ℝ | 0 < r ∧
        (1 / 2 : ℝ) ≤
          (1 + (Finset.univ.filter fun _ : Fin 1 ↦ x ≤ r).card : ℝ) / (((1 : ℕ) : ℝ) + 1)} =
        Set.Ioi (0 : ℝ) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
    intro _
    have hnonneg : (0 : ℝ) ≤ (Finset.univ.filter fun _ : Fin 1 ↦ x ≤ r).card :=
      Nat.cast_nonneg _
    linarith
  rw [hset, csInf_Ioi]

private lemma conformalRadiusPaper_one_three_quarters {x : ℝ} (hx : 0 < x) :
    conformalRadiusPaper (fun _ : Fin 1 ↦ x) (3 / 4) = x := by
  rw [conformalRadiusPaper_def]
  have hset :
      {r : ℝ | 0 < r ∧
        (3 / 4 : ℝ) ≤
          (1 + (Finset.univ.filter fun _ : Fin 1 ↦ x ≤ r).card : ℝ) / (((1 : ℕ) : ℝ) + 1)} =
        Set.Ici x := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨_, hr⟩
      by_contra hlt
      push Not at hlt
      have hfilt : (Finset.univ.filter fun _ : Fin 1 ↦ x ≤ r) = ∅ := by
        ext i
        simp [hlt.not_ge]
      rw [hfilt] at hr
      norm_num at hr
    · intro hxr
      refine ⟨hx.trans_le hxr, ?_⟩
      have hfilt : (Finset.univ.filter fun _ : Fin 1 ↦ x ≤ r) = Finset.univ := by
        ext i
        simp [hxr]
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
      norm_num
  rw [hset, csInf_Ici]

private lemma conformalRadius_one_three_quarters (x : ℝ) :
    conformalRadius (fun _ : Fin 1 ↦ x) (3 / 4) = 0 := by
  rw [conformalRadius_def]
  have hset :
      {r : ℝ | 0 < r ∧
        (3 / 4 : ℝ) ≤
          ((Finset.univ.filter fun _ : Fin 1 ↦ x ≤ r).card : ℝ) / (((1 : ℕ) : ℝ) + 1)} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro _
    have hcard : ((Finset.univ.filter fun _ : Fin 1 ↦ x ≤ r).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_univ (Finset.univ.filter fun _ : Fin 1 ↦ x ≤ r))
    linarith
  rw [hset, Real.sInf_empty]

private lemma counterexample_measureReal_eq_zero_of_rad_zero
    (rad : (Fin 1 → ℝ) → ℝ) (hrad : ∀ x : ℝ, rad (fun _ ↦ x) = 0) :
    counterexampleMeasure.real
      {ω | counterexampleScore (counterexampleU 1 ω) ≤
        rad (fun i : Fin 1 ↦ counterexampleScore (counterexampleU i.castSucc ω))} = 0 := by
  let S : Set (ℝ × ℝ) :=
    {ω | counterexampleScore (counterexampleU 1 ω) ≤
      rad (fun i : Fin 1 ↦ counterexampleScore (counterexampleU i.castSucc ω))}
  have hS_null : counterexampleMeasure S = 0 := by
    refine measure_mono_null (t := (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)ᶜ) ?_ ?_
    · rintro ⟨x, y⟩ hxy
      simp only [Set.mem_compl_iff, Set.mem_prod, not_and]
      intro _ hy
      simp only [S, Set.mem_ofPred_eq] at hxy
      have h1 : (fun i : Fin 1 ↦ counterexampleScore (counterexampleU i.castSucc (x, y))) =
          fun _ : Fin 1 ↦ |x| := by
        funext i
        fin_cases i
        exact norm_embedOne x
      rw [h1, hrad, counterexampleScore_def, counterexampleU_one, norm_embedOne,
        abs_of_pos hy.1] at hxy
      linarith [hy.1]
    · rw [counterexampleMeasure_def, Set.compl_prod_eq_union, measure_union_null]
      · simp [Measure.prod_prod]
      · simp [Measure.prod_prod]
  change (counterexampleMeasure S).toReal = 0
  rw [hS_null, ENNReal.toReal_zero]

private lemma counterexample_model_valid :
    IsProbabilityMeasure counterexampleMeasure ∧
      (∀ i, Measurable (counterexampleU i)) ∧
      TauCeti.Probability.ExchangeableFamily counterexampleMeasure counterexampleU ∧
      (∀ u, 0 ≤ counterexampleScore u) ∧
      Measurable counterexampleScore :=
  ⟨isProbabilityMeasure_counterexampleMeasure, measurable_counterexampleU,
    exchangeableFamily_counterexampleU, fun u ↦ norm_nonneg u, continuous_norm.measurable⟩

/-- Counterexample showing that the literal numerator `1 + #{i | S_i ≤ r}` in
`conformalRadiusPaper` fails both the order-statistic identity and the coverage bound even when the
sample-size condition `Nat.ceil ((n + 1 : ℝ) * τ) ≤ n` holds: for `n = 1` and `τ = 1/2`,
`Nat.ceil ((1 + 1 : ℝ) * (1 / 2)) = 1 ≤ 1`, yet `conformalRadiusPaper ![1] (1 / 2) = 0 ≠ 1` and
the realized coverage on `(0, 1) × (0, 1)` is `0 < 1 / 2`. -/
theorem conformalRadiusPaper_counterexample_with_sample_size_bound :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ Nat.ceil (((1 : ℕ) + 1 : ℝ) * (1 / 2 : ℝ)) ≤ 1 ∧
      conformalRadiusPaper (![1] : Fin 1 → ℝ) (1 / 2) = 0 ∧
      conformalRadiusPaper (![1] : Fin 1 → ℝ) (1 / 2) ≠
        (![1] : Fin 1 → ℝ) (Tuple.sort (![1] : Fin 1 → ℝ)
          ⟨Nat.ceil (((1 : ℕ) + 1 : ℝ) * (1 / 2 : ℝ)) - 1, by norm_num⟩) ∧
      IsProbabilityMeasure counterexampleMeasure ∧
      (∀ i, Measurable (counterexampleU i)) ∧
      TauCeti.Probability.ExchangeableFamily counterexampleMeasure counterexampleU ∧
      (∀ u, 0 ≤ counterexampleScore u) ∧
      Measurable counterexampleScore ∧
      counterexampleMeasure.real
        {ω | counterexampleScore (counterexampleU 1 ω) ≤
          conformalRadiusPaper (fun i : Fin 1 ↦ counterexampleScore (counterexampleU i.castSucc ω))
            (1 / 2)} = 0 ∧
      (0 : ℝ) < 1 / 2 := by
  have hceil : Nat.ceil (((1 : ℕ) + 1 : ℝ) * (1 / 2 : ℝ)) ≤ 1 := by norm_num
  have hrad_val : conformalRadiusPaper (![1] : Fin 1 → ℝ) (1 / 2) = 0 :=
    conformalRadiusPaper_one_half 1
  have hrad_ne : conformalRadiusPaper (![1] : Fin 1 → ℝ) (1 / 2) ≠
      (![1] : Fin 1 → ℝ) (Tuple.sort (![1] : Fin 1 → ℝ)
        ⟨Nat.ceil (((1 : ℕ) + 1 : ℝ) * (1 / 2 : ℝ)) - 1, by norm_num⟩) := by
    rw [hrad_val]
    obtain ⟨i, hi⟩ : ∃ i : Fin 1, Tuple.sort (![1] : Fin 1 → ℝ)
        ⟨Nat.ceil (((1 : ℕ) + 1 : ℝ) * (1 / 2 : ℝ)) - 1, by norm_num⟩ = i := ⟨_, rfl⟩
    rw [hi]
    fin_cases i
    norm_num
  have hcov_zero := counterexample_measureReal_eq_zero_of_rad_zero
    (fun s ↦ conformalRadiusPaper s (1 / 2)) conformalRadiusPaper_one_half
  obtain ⟨hprob, hmeasU, hexch, hnonneg, hmeasS⟩ := counterexample_model_valid
  exact ⟨by norm_num, by norm_num, hceil, hrad_val, hrad_ne,
    hprob, hmeasU, hexch, hnonneg, hmeasS, hcov_zero, by norm_num⟩

/-- Counterexample showing that when the sample-size condition `Nat.ceil ((n + 1 : ℝ) * τ) ≤ n` is
omitted (`n = 1`, `τ = 3/4`), the literal formula `conformalRadiusPaper` evaluates to `S_{(1)}` and
yields realized coverage `1/2 < 3/4`. -/
theorem conformalRadiusPaper_counterexample_without_sample_size_bound :
    (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧
      IsProbabilityMeasure counterexampleMeasure ∧
      (∀ i, Measurable (counterexampleU i)) ∧
      TauCeti.Probability.ExchangeableFamily counterexampleMeasure counterexampleU ∧
      (∀ u, 0 ≤ counterexampleScore u) ∧
      Measurable counterexampleScore ∧
      counterexampleMeasure.real
        {ω | counterexampleScore (counterexampleU 1 ω) ≤
          conformalRadiusPaper (fun i : Fin 1 ↦ counterexampleScore (counterexampleU i.castSucc ω))
            (3 / 4)} = 1 / 2 ∧
      (1 / 2 : ℝ) < 3 / 4 := by
  let S : Set (ℝ × ℝ) :=
    {ω | counterexampleScore (counterexampleU 1 ω) ≤
      conformalRadiusPaper (fun i : Fin 1 ↦ counterexampleScore (counterexampleU i.castSucc ω))
        (3 / 4)}
  have hS_ae : S =ᵐ[counterexampleMeasure] {ω : ℝ × ℝ | ω.2 ≤ ω.1} := by
    have h_univ : ∀ᵐ ω : ℝ × ℝ ∂counterexampleMeasure,
        ω ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
      rw [counterexampleMeasure_def, Measure.ae_prod_mem_iff_ae_ae_mem
        (measurableSet_Ioo.prod measurableSet_Ioo)]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact ⟨hx, hy⟩
    filter_upwards [h_univ] with ⟨x, y⟩ ⟨hx, hy⟩
    simp only [S, Set.mem_ofPred_eq]
    have h1 : (fun i : Fin 1 ↦ counterexampleScore (counterexampleU i.castSucc (x, y))) =
        fun _ : Fin 1 ↦ x := by
      funext i
      fin_cases i
      dsimp
      rw [counterexampleScore_def, norm_embedOne, abs_of_pos hx.1]
    rw [h1, conformalRadiusPaper_one_three_quarters hx.1, counterexampleScore_def,
      counterexampleU_one, norm_embedOne, abs_of_pos hy.1]
  have hle_meas : MeasurableSet {ω : ℝ × ℝ | ω.2 ≤ ω.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hmeas_S : counterexampleMeasure S = ENNReal.ofReal (1 / 2) := by
    rw [measure_congr hS_ae, counterexampleMeasure_def, Measure.prod_apply hle_meas]
    have h_inner : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))
          (Prod.mk x ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ ω.1}) = ENNReal.ofReal x := by
      intro x hx
      rw [Measure.restrict_apply (measurable_prodMk_left hle_meas)]
      have hinter : (Prod.mk x ⁻¹' {ω : ℝ × ℝ | ω.2 ≤ ω.1}) ∩ Set.Ioo (0 : ℝ) 1 =
          Set.Ioc (0 : ℝ) x := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioo,
          Set.mem_Ioc]
        exact ⟨fun ⟨hyx, hy0, _⟩ ↦ ⟨hy0, hyx⟩, fun ⟨hy0, hyx⟩ ↦ ⟨hyx, hy0, hyx.trans_lt hx.2⟩⟩
      rw [hinter, Real.volume_Ioc, sub_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo h_inner]
    have hint_id : IntegrableOn (fun x : ℝ ↦ x) (Set.Ioo (0 : ℝ) 1) volume :=
      continuousOn_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_id]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_id]
      norm_num
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hx.1.le
  have hreal_S : counterexampleMeasure.real S = 1 / 2 := by
    change (counterexampleMeasure S).toReal = 1 / 2
    rw [hmeas_S, ENNReal.toReal_ofReal (by norm_num)]
  obtain ⟨hprob, hmeasU, hexch, hnonneg, hmeasS⟩ := counterexample_model_valid
  exact ⟨by norm_num, by norm_num, hprob, hmeasU, hexch, hnonneg, hmeasS, hreal_S, by norm_num⟩

/-- Counterexample showing that when the sample-size condition `Nat.ceil ((n + 1 : ℝ) * τ) ≤ n` is
omitted (`n = 1`, `τ = 3/4`), the repaired split-conformal radius `conformalRadius` also fails the
coverage bound: the threshold set is empty, so `conformalRadius` evaluates to `0` and yields
realized coverage `0 < 3/4`. -/
theorem conformal_calibration_counterexample_without_sample_size_bound :
    (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧
      IsProbabilityMeasure counterexampleMeasure ∧
      (∀ i, Measurable (counterexampleU i)) ∧
      TauCeti.Probability.ExchangeableFamily counterexampleMeasure counterexampleU ∧
      (∀ u, 0 ≤ counterexampleScore u) ∧
      Measurable counterexampleScore ∧
      counterexampleMeasure.real
        {ω | counterexampleScore (counterexampleU 1 ω) ≤
          conformalRadius (fun i : Fin 1 ↦ counterexampleScore (counterexampleU i.castSucc ω))
            (3 / 4)} = 0 ∧
      (0 : ℝ) < 3 / 4 := by
  have hcov_zero := counterexample_measureReal_eq_zero_of_rad_zero
    (fun s ↦ conformalRadius s (3 / 4)) conformalRadius_one_three_quarters
  obtain ⟨hprob, hmeasU, hexch, hnonneg, hmeasS⟩ := counterexample_model_valid
  exact ⟨by norm_num, by norm_num, hprob, hmeasU, hexch, hnonneg, hmeasS, hcov_zero, by norm_num⟩

end Papers.arxiv_2604_05167
