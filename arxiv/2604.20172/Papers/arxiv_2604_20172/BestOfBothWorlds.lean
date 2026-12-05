module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhada Agrawal, Aaditya Ramdas, "Cover
   meets Robbins while Betting on Bounded Data: $\ln n$ Regret and Almost Sure $\ln\ln n$
   Regret", arXiv:2604.20172 (v3), https://arxiv.org/abs/2604.20172v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20172.UniformMixture
public import Papers.arxiv_2604_20172.OrabonaJunRegret
public import Papers.arxiv_2604_20172.GrowthRates

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Best-of-Both-Worlds Convex Aggregate Mixture

Formalizes Section 5.3 (`\label{sec:BOB}`, lines 374–409 of
`Bounded_CR_content_revised.tex`) and `\label{app:proof_prop:BOB}` (lines 649–691 of
`Bounded_CR_Appendix.tex`) of `arXiv:2604.20172v3`: the convex combination
`aggregateWealth` / `bobWealth` of the unit-initialized uniform mixture (`W_n^{(1)}`) and the
restricted Orabona–Jun Robbins mixture (`W_n^{(2)}`), test-martingale and Ville coverage
properties, Item 1 deterministic `O(ln n)` and conditional `O(ln ln V_n)` regret bounds on
`villeEvent`, Item 2 deterministic and `Q^ℕ`-almost-sure `liminf` growth-rate comparisons, and
optimal `klInfEq` asymptotic growth rates against all `[0, 1]` alternatives `Q` with mean `≠ m₀`.

## Main declarations

* Convex aggregate wealth and `bobWealth`:
  `aggregateWealth`, `aggregateWealth_def`, `aggregateWealth_zero`, `aggregateWealth_nonneg`,
  `aggregateWealth_pos`, `aggregateWealth_ge_left`, `aggregateWealth_ge_right`, `bobWealth`,
  `bobWealth_def`, `bobWealth_zero`, `bobWealth_pos`, `bobWealth_ge_uniform`, `bobWealth_ge_oj`.
* Test martingale, Ville coverage, and `villeEvent` / `lilEvent` reductions:
  `stronglyAdapted_aggregateWealth`, `isTestMartingale_aggregateWealth`,
  `isTestSupermartingale_aggregateWealth`, `stronglyAdapted_bobWealth`,
  `isTestMartingale_bobWealth`, `isTestSupermartingale_bobWealth`,
  `measureReal_villeEvent_bobWealth_ge`, `villeEvent_aggregateWealth_subset_left`,
  `villeEvent_aggregateWealth_subset_right`, `villeEvent_bobWealth_subset_uniform`,
  `villeEvent_bobWealth_subset_oj`, `limsupBoundedEvent_uniform_of_bobWealth`,
  `limsupBoundedEvent_oj_of_bobWealth`, `lilEvent_uniform_of_bobWealth`,
  `lilEvent_oj_of_bobWealth`, `ae_lilEvent_bobWealth_of_tendsto`.
* `prop:BOB` Item 1 regret bounds:
  `aggregateWealth_regret_le_min`, `bobWealth_regret_le_min`, `bobWealth_regret_le_log_add_one`,
  `bobWealth_regret_ville_of_pos`, `bobWealth_regret_ville`.
* `prop:BOB` Item 2 asymptotic growth-rate comparison and optimal `klInfEq` growth rates:
  `liminf_div_aggregateWealth_ge_max`, `liminf_bobWealth_div_nat_ge_max`,
  `ae_tendsto_intrinsicVariance_of_infinitePi`, `bobWealth_le_optimalWealth`,
  `regret_bobWealth_nonneg`, `ae_bobWealth_optimal_growthRates`, `ae_bobWealth_prop_summary`.

## Source correspondence

* `Bounded_CR_content_revised.tex`, Section 5.3
  (`\label{sec:BOB}`, lines 374–409): `aggregateWealth`, `bobWealth`,
  `bobWealth_regret_le_min`, `bobWealth_regret_le_log_add_one`, `bobWealth_regret_ville_of_pos`,
  `bobWealth_regret_ville`, `liminf_div_aggregateWealth_ge_max`, `liminf_bobWealth_div_nat_ge_max`,
  `ae_bobWealth_optimal_growthRates`, and `ae_bobWealth_prop_summary`.
* `Bounded_CR_Appendix.tex`, `\label{app:proof_prop:BOB}`
  (lines 649–691): proofs of `aggregateWealth_regret_le_min`, `bobWealth_regret_le_min`,
  `bobWealth_regret_ville_of_pos`, `liminf_div_aggregateWealth_ge_max`, and
  `liminf_bobWealth_div_nat_ge_max`.
-/

public section

namespace Papers.arxiv_2604_20172

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal

/-! ### Convex aggregate wealth and `bobWealth` -/

/-- Convex combination `s₀ * W₁ n + (1 - s₀) * W₂ n` of two wealth processes. -/
@[expose]
noncomputable def aggregateWealth (s₀ : ℝ) (W₁ W₂ : ℕ → ℝ) (n : ℕ) : ℝ :=
  s₀ * W₁ n + (1 - s₀) * W₂ n

/-- Definitional unfolding of `aggregateWealth`. -/
theorem aggregateWealth_def (s₀ : ℝ) (W₁ W₂ : ℕ → ℝ) (n : ℕ) :
    aggregateWealth s₀ W₁ W₂ n = s₀ * W₁ n + (1 - s₀) * W₂ n := by rfl

/-- Initial value of a convex combination of unit-initialized wealth processes is `1`. -/
@[simp]
theorem aggregateWealth_zero {s₀ : ℝ} {W₁ W₂ : ℕ → ℝ} (h₁ : W₁ 0 = 1) (h₂ : W₂ 0 = 1) :
    aggregateWealth s₀ W₁ W₂ 0 = 1 := by
  rw [aggregateWealth_def, h₁, h₂]; ring

/-- Nonnegativity of `aggregateWealth` for `s₀ ∈ [0, 1]` and nonnegative component wealths. -/
theorem aggregateWealth_nonneg {s₀ : ℝ} {W₁ W₂ : ℕ → ℝ} {n : ℕ}
    (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1) (h₁ : 0 ≤ W₁ n) (h₂ : 0 ≤ W₂ n) :
    0 ≤ aggregateWealth s₀ W₁ W₂ n := by
  rw [aggregateWealth_def]
  exact add_nonneg (mul_nonneg hs0 h₁) (mul_nonneg (sub_nonneg.mpr hs1) h₂)

/-- Strict positivity of `aggregateWealth` for `s₀ ∈ [0, 1]` and positive component wealths. -/
theorem aggregateWealth_pos {s₀ : ℝ} {W₁ W₂ : ℕ → ℝ} {n : ℕ}
    (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1) (h₁ : 0 < W₁ n) (h₂ : 0 < W₂ n) :
    0 < aggregateWealth s₀ W₁ W₂ n := by
  rw [aggregateWealth_def]
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · simpa using h₂
  · have h2 : 0 ≤ (1 - s₀) * W₂ n := mul_nonneg (sub_nonneg.mpr hs1) h₂.le
    linarith [mul_pos hs0' h₁]

/-- Left component lower bound `s₀ * W₁ n ≤ aggregateWealth s₀ W₁ W₂ n`. -/
theorem aggregateWealth_ge_left {s₀ : ℝ} {W₁ W₂ : ℕ → ℝ} {n : ℕ}
    (hs1 : s₀ ≤ 1) (h₂ : 0 ≤ W₂ n) :
    s₀ * W₁ n ≤ aggregateWealth s₀ W₁ W₂ n := by
  rw [aggregateWealth_def]
  linarith [mul_nonneg (sub_nonneg.mpr hs1) h₂]

/-- Right component lower bound `(1 - s₀) * W₂ n ≤ aggregateWealth s₀ W₁ W₂ n`. -/
theorem aggregateWealth_ge_right {s₀ : ℝ} {W₁ W₂ : ℕ → ℝ} {n : ℕ}
    (hs0 : 0 ≤ s₀) (h₁ : 0 ≤ W₁ n) :
    (1 - s₀) * W₂ n ≤ aggregateWealth s₀ W₁ W₂ n := by
  rw [aggregateWealth_def]
  linarith [mul_nonneg hs0 h₁]

/-- Best-of-both-worlds convex aggregate wealth process
`W_n = s₀ W_n^{(1)} + (1 - s₀) W_n^{(2)}`, mixing the unit-initialized uniform mixture and the
restricted Orabona–Jun Robbins mixture. -/
@[expose]
noncomputable def bobWealth (s₀ : ℝ) (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ℝ :=
  aggregateWealth s₀ (uniformMixtureWealth X m₀) (ojMixtureWealth X m₀) n

/-- Definitional unfolding of `bobWealth`. -/
theorem bobWealth_def (s₀ : ℝ) (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    bobWealth s₀ X m₀ n =
      aggregateWealth s₀ (uniformMixtureWealth X m₀) (ojMixtureWealth X m₀) n := by rfl

/-- Initial value of `bobWealth` at `n = 0` equals `1`. -/
@[simp]
theorem bobWealth_zero (s₀ : ℝ) (X : ℕ → ℝ) {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    bobWealth s₀ X m₀ 0 = 1 :=
  aggregateWealth_zero (uniformMixtureWealth_zero X hm0 hm1) (ojMixtureWealth_zero X m₀)

/-- Strict positivity of `bobWealth` on `[0, 1]`-valued data for `s₀ ∈ [0, 1]`, `m₀ ∈ (0, 1)`. -/
theorem bobWealth_pos {s₀ : ℝ} {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    0 < bobWealth s₀ X m₀ n :=
  aggregateWealth_pos hs0 hs1 (uniformMixtureWealth_pos hm0 hm1 hX)
    (ojMixtureWealth_pos hm0 hm1 hX)

/-- Uniform-mixture lower bound `s₀ * W_n^{(1)} ≤ bobWealth s₀ X m₀ n`. -/
theorem bobWealth_ge_uniform {s₀ : ℝ} {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hs1 : s₀ ≤ 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    s₀ * uniformMixtureWealth X m₀ n ≤ bobWealth s₀ X m₀ n :=
  aggregateWealth_ge_left hs1 (ojMixtureWealth_pos hm0 hm1 hX).le

/-- Restricted Orabona–Jun mixture lower bound `(1 - s₀) * W_n^{(2)} ≤ bobWealth s₀ X m₀ n`. -/
theorem bobWealth_ge_oj {s₀ : ℝ} {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hs0 : 0 ≤ s₀) (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    (1 - s₀) * ojMixtureWealth X m₀ n ≤ bobWealth s₀ X m₀ n :=
  aggregateWealth_ge_right hs0 (uniformMixtureWealth_pos hm0 hm1 hX).le

/-! ### Test martingale, Ville coverage, and `villeEvent` / `lilEvent` reduction -/

/-- Strong adaptedness of `aggregateWealth` from strongly adapted component processes. -/
theorem stronglyAdapted_aggregateWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {s₀ : ℝ} {W₁ W₂ : ℕ → Ω → ℝ}
    (h₁ : StronglyAdapted ℱ W₁) (h₂ : StronglyAdapted ℱ W₂) :
    StronglyAdapted ℱ (fun n ω ↦ aggregateWealth s₀ (fun k ↦ W₁ k ω) (fun k ↦ W₂ k ω) n) :=
  fun n ↦ by
    dsimp only
    rw [show (fun ω ↦ aggregateWealth s₀ (fun k ↦ W₁ k ω) (fun k ↦ W₂ k ω) n) =
        (fun ω ↦ s₀ * W₁ n ω) + (fun ω ↦ (1 - s₀) * W₂ n ω) by
      ext ω; simp [aggregateWealth_def]]
    exact ((h₁ n).const_mul s₀).add ((h₂ n).const_mul (1 - s₀))

/-- Convex combinations of test martingales are test martingales for `s₀ ∈ [0, 1]`. -/
theorem isTestMartingale_aggregateWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {s₀ : ℝ} {W₁ W₂ : ℕ → Ω → ℝ}
    (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1)
    (h₁ : IsTestMartingale W₁ ℱ P) (h₂ : IsTestMartingale W₂ ℱ P) :
    IsTestMartingale (fun n ω ↦ aggregateWealth s₀ (fun k ↦ W₁ k ω) (fun k ↦ W₂ k ω) n) ℱ P := by
  have heq : (fun n ω ↦ aggregateWealth s₀ (fun k ↦ W₁ k ω) (fun k ↦ W₂ k ω) n) =
      s₀ • W₁ + (1 - s₀) • W₂ := by
    ext n ω; simp [aggregateWealth_def, smul_eq_mul]
  refine ⟨heq ▸ (h₁.martingale.smul s₀).add (h₂.martingale.smul (1 - s₀)), fun n ↦ ?_, ?_⟩
  · filter_upwards [h₁.ae_nonneg n, h₂.ae_nonneg n] with ω hw₁ hw₂
    exact aggregateWealth_nonneg hs0 hs1 hw₁ hw₂
  · simp only [aggregateWealth_def]
    rw [integral_add ((h₁.integrable 0).const_mul s₀) ((h₂.integrable 0).const_mul (1 - s₀)),
      integral_const_mul, integral_const_mul, h₁.integral_zero_eq_one, h₂.integral_zero_eq_one]
    ring

/-- Convex combinations of test supermartingales are test supermartingales for `s₀ ∈ [0, 1]`. -/
theorem isTestSupermartingale_aggregateWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {s₀ : ℝ} {W₁ W₂ : ℕ → Ω → ℝ}
    (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1)
    (h₁ : IsTestSupermartingale W₁ ℱ P) (h₂ : IsTestSupermartingale W₂ ℱ P) :
    IsTestSupermartingale
      (fun n ω ↦ aggregateWealth s₀ (fun k ↦ W₁ k ω) (fun k ↦ W₂ k ω) n) ℱ P := by
  have heq : (fun n ω ↦ aggregateWealth s₀ (fun k ↦ W₁ k ω) (fun k ↦ W₂ k ω) n) =
      s₀ • W₁ + (1 - s₀) • W₂ := by
    ext n ω; simp [aggregateWealth_def, smul_eq_mul]
  refine ⟨heq ▸ (h₁.supermartingale.smul_nonneg hs0).add
    (h₂.supermartingale.smul_nonneg (sub_nonneg.mpr hs1)), fun n ↦ ?_, ?_⟩
  · filter_upwards [h₁.ae_nonneg n, h₂.ae_nonneg n] with ω hw₁ hw₂
    exact aggregateWealth_nonneg hs0 hs1 hw₁ hw₂
  · simp only [aggregateWealth_def]
    rw [integral_add ((h₁.integrable 0).const_mul s₀) ((h₂.integrable 0).const_mul (1 - s₀)),
      integral_const_mul, integral_const_mul]
    have hmul₁ := mul_le_mul_of_nonneg_left h₁.integral_zero_le_one hs0
    have hmul₂ := mul_le_mul_of_nonneg_left h₂.integral_zero_le_one (sub_nonneg.mpr hs1)
    linarith

/-- Strong adaptedness of `bobWealth` when `X n` is `ℱ (n + 1)`-measurable. -/
theorem stronglyAdapted_bobWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (s₀ m₀ : ℝ)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n)) :
    StronglyAdapted ℱ (fun n ω ↦ bobWealth s₀ (fun i ↦ X i ω) m₀ n) := by
  simpa only [bobWealth_def] using stronglyAdapted_aggregateWealth
    (stronglyAdapted_uniformMixtureWealth m₀ hX_meas)
    (stronglyAdapted_ojMixtureWealth m₀ hX_meas)

/-- Under `[0, 1]`-valued observations with conditional mean `m₀ ∈ (0, 1)`, `bobWealth` is a
test martingale for every `s₀ ∈ [0, 1]`. -/
theorem isTestMartingale_bobWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {s₀ m₀ : ℝ} (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_cond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    IsTestMartingale (fun n ω ↦ bobWealth s₀ (fun i ↦ X i ω) m₀ n) ℱ P := by
  simpa only [bobWealth_def] using isTestMartingale_aggregateWealth hs0 hs1
    (isTestMartingale_uniformMixtureWealth hm0 hm1 hX_meas hX_range hX_cond)
    (isTestMartingale_ojMixtureWealth hm0 hm1 hX_meas hX_range hX_cond)

/-- Under `[0, 1]`-valued observations with conditional mean `m₀ ∈ (0, 1)`, `bobWealth` is a
test supermartingale for every `s₀ ∈ [0, 1]`. -/
theorem isTestSupermartingale_bobWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {s₀ m₀ : ℝ} (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_cond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    IsTestSupermartingale (fun n ω ↦ bobWealth s₀ (fun i ↦ X i ω) m₀ n) ℱ P :=
  (isTestMartingale_bobWealth hs0 hs1 hm0 hm1 hX_meas hX_range hX_cond).isTestSupermartingale

/-- Ville coverage `P.real {ω | villeEvent (bobWealth s₀ (X · ω) m₀) α} ≥ 1 - α` under
`[0, 1]`-valued observations with conditional mean `m₀ ∈ (0, 1)`. -/
theorem measureReal_villeEvent_bobWealth_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {s₀ m₀ α : ℝ} (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hα : 0 < α)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_cond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    1 - α ≤ P.real {ω | villeEvent (fun n ↦ bobWealth s₀ (fun i ↦ X i ω) m₀ n) α} :=
  measureReal_villeEvent_ge_of_isTestSupermartingale
    (isTestSupermartingale_bobWealth hs0 hs1 hm0 hm1 hX_meas hX_range hX_cond) hα

/-- Inclusion `villeEvent (aggregateWealth s₀ W₁ W₂) α → villeEvent W₁ (s₀ * α)` for
`s₀ ∈ (0, 1]`, `α > 0`, and nonnegative `W₂`. -/
theorem villeEvent_aggregateWealth_subset_left {s₀ α : ℝ} {W₁ W₂ : ℕ → ℝ}
    (hs0 : 0 < s₀) (hs1 : s₀ ≤ 1) (hα : 0 < α) (h₂ : ∀ n ≥ 1, 0 ≤ W₂ n)
    (hv : villeEvent (aggregateWealth s₀ W₁ W₂) α) :
    villeEvent W₁ (s₀ * α) := fun n hn ↦ by
  have hle : s₀ * W₁ n ≤ 1 / α := (aggregateWealth_ge_left hs1 (h₂ n hn)).trans (hv n hn)
  rw [le_div_iff₀ (mul_pos hs0 hα)]
  linarith [(le_div_iff₀ hα).mp hle]

/-- Inclusion `villeEvent (aggregateWealth s₀ W₁ W₂) α → villeEvent W₂ ((1 - s₀) * α)` for
`s₀ ∈ [0, 1)`, `α > 0`, and nonnegative `W₁`. -/
theorem villeEvent_aggregateWealth_subset_right {s₀ α : ℝ} {W₁ W₂ : ℕ → ℝ}
    (hs0 : 0 ≤ s₀) (hs1 : s₀ < 1) (hα : 0 < α) (h₁ : ∀ n ≥ 1, 0 ≤ W₁ n)
    (hv : villeEvent (aggregateWealth s₀ W₁ W₂) α) :
    villeEvent W₂ ((1 - s₀) * α) := fun n hn ↦ by
  have hs1' : 0 < 1 - s₀ := sub_pos.mpr hs1
  have hle : (1 - s₀) * W₂ n ≤ 1 / α := (aggregateWealth_ge_right hs0 (h₁ n hn)).trans (hv n hn)
  rw [le_div_iff₀ (mul_pos hs1' hα)]
  linarith [(le_div_iff₀ hα).mp hle]

/-- Inclusion `ℰ_α(bobWealth) ⊆ ℰ_{s₀ α}(W^{(1)})` on `[0, 1]`-valued sequences. -/
theorem villeEvent_bobWealth_subset_uniform {s₀ m₀ α : ℝ} {X : ℕ → ℝ}
    (hs0 : 0 < s₀) (hs1 : s₀ ≤ 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hα : 0 < α)
    (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1) (hv : villeEvent (bobWealth s₀ X m₀) α) :
    villeEvent (uniformMixtureWealth X m₀) (s₀ * α) :=
  villeEvent_aggregateWealth_subset_left hs0 hs1 hα
    (fun _ _ ↦ (ojMixtureWealth_pos hm0 hm1 fun i _ ↦ hX i).le) hv

/-- Inclusion `ℰ_α(bobWealth) ⊆ ℰ_{(1 - s₀) α}(W^{(2)})` on `[0, 1]`-valued sequences. -/
theorem villeEvent_bobWealth_subset_oj {s₀ m₀ α : ℝ} {X : ℕ → ℝ}
    (hs0 : 0 ≤ s₀) (hs1 : s₀ < 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hα : 0 < α)
    (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1) (hv : villeEvent (bobWealth s₀ X m₀) α) :
    villeEvent (ojMixtureWealth X m₀) ((1 - s₀) * α) :=
  villeEvent_aggregateWealth_subset_right hs0 hs1 hα
    (fun _ _ ↦ (uniformMixtureWealth_pos hm0 hm1 fun i _ ↦ hX i).le) hv

/-- Eventual boundedness of `bobWealth` implies eventual boundedness of `uniformMixtureWealth`
for `s₀ ∈ (0, 1]`. -/
theorem limsupBoundedEvent_uniform_of_bobWealth {s₀ m₀ : ℝ} {X : ℕ → ℝ}
    (hs0 : 0 < s₀) (hs1 : s₀ ≤ 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1) (hbdd : limsupBoundedEvent (bobWealth s₀ X m₀)) :
    limsupBoundedEvent (uniformMixtureWealth X m₀) := by
  obtain ⟨C, hC⟩ := limsupBoundedEvent_iff_exists_forall_le.mp hbdd
  refine limsupBoundedEvent_iff_exists_forall_le.mpr ⟨C / s₀, fun n ↦ ?_⟩
  exact (le_div_iff₀' hs0).mpr ((bobWealth_ge_uniform hs1 hm0 hm1 fun i _ ↦ hX i).trans (hC n))

/-- Eventual boundedness of `bobWealth` implies eventual boundedness of `ojMixtureWealth`
for `s₀ ∈ [0, 1)`. -/
theorem limsupBoundedEvent_oj_of_bobWealth {s₀ m₀ : ℝ} {X : ℕ → ℝ}
    (hs0 : 0 ≤ s₀) (hs1 : s₀ < 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1) (hbdd : limsupBoundedEvent (bobWealth s₀ X m₀)) :
    limsupBoundedEvent (ojMixtureWealth X m₀) := by
  obtain ⟨C, hC⟩ := limsupBoundedEvent_iff_exists_forall_le.mp hbdd
  have hs1' : 0 < 1 - s₀ := sub_pos.mpr hs1
  refine limsupBoundedEvent_iff_exists_forall_le.mpr ⟨C / (1 - s₀), fun n ↦ ?_⟩
  exact (le_div_iff₀' hs1').mpr
    ((bobWealth_ge_oj hs0 hm0 hm1 fun i _ ↦ hX i).trans (hC n))

/-- Pathwise reduction `lilEvent (bobWealth s₀ X m₀) → lilEvent (uniformMixtureWealth X m₀)`. -/
theorem lilEvent_uniform_of_bobWealth {s₀ m₀ : ℝ} {X : ℕ → ℝ}
    (hs0 : 0 < s₀) (hs1 : s₀ ≤ 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1) (hlil : lilEvent (bobWealth s₀ X m₀) X m₀) :
    lilEvent (uniformMixtureWealth X m₀) X m₀ :=
  ⟨hlil.1, limsupBoundedEvent_uniform_of_bobWealth hs0 hs1 hm0 hm1 hX hlil.2⟩

/-- Pathwise reduction `lilEvent (bobWealth s₀ X m₀) → lilEvent (ojMixtureWealth X m₀)`. -/
theorem lilEvent_oj_of_bobWealth {s₀ m₀ : ℝ} {X : ℕ → ℝ}
    (hs0 : 0 ≤ s₀) (hs1 : s₀ < 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1) (hlil : lilEvent (bobWealth s₀ X m₀) X m₀) :
    lilEvent (ojMixtureWealth X m₀) X m₀ :=
  ⟨hlil.1, limsupBoundedEvent_oj_of_bobWealth hs0 hs1 hm0 hm1 hX hlil.2⟩

private lemma prob_eq_one_of_ae_mem {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hae : ∀ᵐ ω ∂P, ω ∈ s) : P s = 1 := by
  have hc : P sᶜ = 0 := ae_iff.mp hae
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
    _ = P (s ∪ sᶜ) := by rw [Set.union_compl_self]
    _ ≤ P s + P sᶜ := measure_union_le s sᶜ
    _ = P s := by rw [hc, add_zero]

/-- Whenever `bobWealth` is a test supermartingale under `P` and `V_n → ∞` `P`-almost surely,
`lilEvent` holds `P`-almost surely and has `P`-measure `1`. -/
theorem ae_lilEvent_bobWealth_of_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {s₀ m₀ : ℝ} (hW : IsTestSupermartingale (fun n ω ↦ bobWealth s₀ (fun i ↦ X i ω) m₀ n) ℱ P)
    (hV : ∀ᵐ ω ∂P, Tendsto (intrinsicVariance (fun i ↦ X i ω) m₀) atTop atTop) :
    (∀ᵐ ω ∂P, lilEvent (bobWealth s₀ (fun i ↦ X i ω) m₀) (fun i ↦ X i ω) m₀) ∧
      P {ω | lilEvent (bobWealth s₀ (fun i ↦ X i ω) m₀) (fun i ↦ X i ω) m₀} = 1 := by
  have hae : ∀ᵐ ω ∂P, lilEvent (bobWealth s₀ (fun i ↦ X i ω) m₀) (fun i ↦ X i ω) m₀ :=
    (hV.and (ae_limsupBoundedEvent_of_supermartingale hW.supermartingale hW.ae_nonneg)).mono
      fun _ h ↦ h
  exact ⟨hae, prob_eq_one_of_ae_mem hae⟩

/-! ### `prop:BOB` Item 1: Pathwise regret and conditional `villeEvent` bound -/

/-- General convex-combination regret bound: for `s₀ ∈ (0, 1)` and
positive `W₁ n, W₂ n`, `R_n ≤ min (R_n^{(1)} - ln s₀) (R_n^{(2)} - ln (1 - s₀))`. -/
theorem aggregateWealth_regret_le_min {s₀ : ℝ} {W₁ W₂ X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hs0 : 0 < s₀) (hs1 : s₀ < 1) (h₁ : 0 < W₁ n) (h₂ : 0 < W₂ n) :
    regret (aggregateWealth s₀ W₁ W₂) X m₀ n ≤
      min (regret W₁ X m₀ n - Real.log s₀) (regret W₂ X m₀ n - Real.log (1 - s₀)) := by
  have hs1' : 0 < 1 - s₀ := sub_pos.mpr hs1
  have hleft : regret (aggregateWealth s₀ W₁ W₂) X m₀ n ≤
      regret W₁ X m₀ n - Real.log s₀ := by
    have hlog_ge : Real.log s₀ + Real.log (W₁ n) ≤ Real.log (aggregateWealth s₀ W₁ W₂ n) := by
      rw [← Real.log_mul hs0.ne' h₁.ne']
      exact Real.log_le_log (mul_pos hs0 h₁) (aggregateWealth_ge_left hs1.le h₂.le)
    rw [regret_def, regret_def]
    linarith
  have hright : regret (aggregateWealth s₀ W₁ W₂) X m₀ n ≤
      regret W₂ X m₀ n - Real.log (1 - s₀) := by
    have hlog_ge : Real.log (1 - s₀) + Real.log (W₂ n) ≤
        Real.log (aggregateWealth s₀ W₁ W₂ n) := by
      rw [← Real.log_mul hs1'.ne' h₂.ne']
      exact Real.log_le_log (mul_pos hs1' h₂) (aggregateWealth_ge_right hs0.le h₁.le)
    rw [regret_def, regret_def]
    linarith
  exact le_min hleft hright

/-- **Proposition `prop:BOB`, Item 1**:
for `s₀ ∈ (0, 1)`, `m₀ ∈ (0, 1)`, and `X_0, ..., X_{n-1} ∈ [0, 1]`, the regret of `bobWealth`
never exceeds `min (R_n^{(1)} - ln s₀) (R_n^{(2)} - ln (1 - s₀))`. -/
theorem bobWealth_regret_le_min {s₀ : ℝ} {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hs0 : 0 < s₀) (hs1 : s₀ < 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    regret (bobWealth s₀ X m₀) X m₀ n ≤
      min (regret (uniformMixtureWealth X m₀) X m₀ n - Real.log s₀)
        (regret (ojMixtureWealth X m₀) X m₀ n - Real.log (1 - s₀)) :=
  aggregateWealth_regret_le_min hs0 hs1 (uniformMixtureWealth_pos hm0 hm1 hX)
    (ojMixtureWealth_pos hm0 hm1 hX)

/-- Unconditional worst-case `O(ln n)` regret bound for `bobWealth`:
`R_n ≤ ln (1 + n) - ln s₀` for all `n ≥ 0`. -/
theorem bobWealth_regret_le_log_add_one {s₀ : ℝ} {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hs0 : 0 < s₀) (hs1 : s₀ < 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    regret (bobWealth s₀ X m₀) X m₀ n ≤ Real.log (1 + (n : ℝ)) - Real.log s₀ :=
  (bobWealth_regret_le_min hs0 hs1 hm0 hm1 hX).trans
    ((min_le_left _ _).trans
      (sub_le_sub_right (uniformMixture_regret_le_log_add_one hm0 hm1 hX) (Real.log s₀)))

private lemma singleBetWealth_trunc_eq_of_le {X : ℕ → ℝ} {m₀ lam : ℝ} {n k : ℕ} (hk : k ≤ n) :
    singleBetWealth (fun i ↦ if i < n then X i else m₀) m₀ lam k =
      singleBetWealth X m₀ lam k := by
  simp only [singleBetWealth_def]
  exact Finset.prod_congr rfl fun i hi ↦ by
    have hin : i < n := (Finset.mem_range.mp hi).trans_le hk
    simp [hin]

private lemma singleBetWealth_trunc_eq_of_ge {X : ℕ → ℝ} {m₀ lam : ℝ} {n k : ℕ} (hk : n ≤ k) :
    singleBetWealth (fun i ↦ if i < n then X i else m₀) m₀ lam k =
      singleBetWealth X m₀ lam n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction t with
  | zero => simp [singleBetWealth_trunc_eq_of_le le_rfl]
  | succ t ih =>
    rw [← add_assoc, singleBetWealth_succ, ih (Nat.le_add_right n t)]
    have hnot : ¬ (n + t < n) := by omega
    simp [hnot]

private lemma ojMixtureWealth_trunc_eq_of_le {X : ℕ → ℝ} {m₀ : ℝ} {n k : ℕ} (hk : k ≤ n) :
    ojMixtureWealth (fun i ↦ if i < n then X i else m₀) m₀ k = ojMixtureWealth X m₀ k := by
  rw [ojMixtureWealth_def, ojMixtureWealth_def]
  refine setIntegral_congr_fun measurableSet_Icc fun lam _ ↦ ?_
  rw [singleBetWealth_trunc_eq_of_le hk]

private lemma ojMixtureWealth_trunc_eq_of_ge {X : ℕ → ℝ} {m₀ : ℝ} {n k : ℕ} (hk : n ≤ k) :
    ojMixtureWealth (fun i ↦ if i < n then X i else m₀) m₀ k = ojMixtureWealth X m₀ n := by
  rw [ojMixtureWealth_def, ojMixtureWealth_def]
  refine setIntegral_congr_fun measurableSet_Icc fun lam _ ↦ ?_
  rw [singleBetWealth_trunc_eq_of_ge hk]

private lemma optimalWealth_trunc_eq {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ} :
    optimalWealth (fun i ↦ if i < n then X i else m₀) m₀ n = optimalWealth X m₀ n := by
  rw [optimalWealth_def, optimalWealth_def]
  congr 1
  exact Set.image_congr fun lam _ ↦ singleBetWealth_trunc_eq_of_le le_rfl

private lemma intrinsicVariance_trunc_eq {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ} :
    intrinsicVariance (fun i ↦ if i < n then X i else m₀) m₀ n = intrinsicVariance X m₀ n := by
  rw [intrinsicVariance_def, intrinsicVariance_def]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]

/-- **Proposition `prop:BOB`, Item 1 (`\label{eq:lil_agg}`, any `α > 0`)**:
for any `s₀, m₀ ∈ (0, 1)`, there exist `C₁, C₂ > 0` such that for every `α > 0` there exists `K`
with `R_n ≤ K + C₁ ln ln (14 e (1 + √V_n)) + C₂ ln ln ln (14 e (1 + √V_n))` on
`villeEvent (bobWealth s₀ X m₀) α`. -/
theorem bobWealth_regret_ville_of_pos {s₀ m₀ : ℝ}
    (hs0 : 0 < s₀) (hs1 : s₀ < 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {α : ℝ}, 0 < α → ∃ K : ℝ,
      ∀ (X : ℕ → ℝ) (n : ℕ), 1 ≤ n → (∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) →
        villeEvent (bobWealth s₀ X m₀) α →
        regret (bobWealth s₀ X m₀) X m₀ n ≤
          K + C₁ * Real.log (Real.log (14 * Real.exp 1 *
                (1 + √(intrinsicVariance X m₀ n)))) +
            C₂ * Real.log (Real.log (Real.log (14 * Real.exp 1 *
                (1 + √(intrinsicVariance X m₀ n))))) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hmain⟩ := ojMixture_fullRegret_ville_regret_bound_of_pos hm0 hm1
  refine ⟨C₁, hC₁, C₂, hC₂, fun {α} hα ↦ ?_⟩
  obtain ⟨K', hK'⟩ := hmain (mul_pos (sub_pos.mpr hs1) hα)
  refine ⟨K' - Real.log (1 - s₀), fun X n hn hX hv ↦ ?_⟩
  let X' : ℕ → ℝ := fun i ↦ if i < n then X i else m₀
  have hX' : ∀ i, X' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp only [X']; split_ifs with hi
    · exact hX i hi
    · exact ⟨hm0.le, hm1.le⟩
  have hv' : villeEvent (ojMixtureWealth X' m₀) ((1 - s₀) * α) := fun k hk ↦ by
    rcases le_total k n with hkn | hnk
    · rw [ojMixtureWealth_trunc_eq_of_le hkn, le_div_iff₀ (mul_pos (sub_pos.mpr hs1) hα)]
      have hsub := bobWealth_ge_oj hs0.le hm0 hm1 fun i hi ↦ hX i (hi.trans_le hkn)
      calc ojMixtureWealth X m₀ k * ((1 - s₀) * α)
          = (1 - s₀) * ojMixtureWealth X m₀ k * α := by ring
        _ ≤ bobWealth s₀ X m₀ k * α := mul_le_mul_of_nonneg_right hsub hα.le
        _ ≤ 1 := (le_div_iff₀ hα).mp (hv k hk)
    · rw [ojMixtureWealth_trunc_eq_of_ge hnk, le_div_iff₀ (mul_pos (sub_pos.mpr hs1) hα)]
      have hsub := bobWealth_ge_oj hs0.le hm0 hm1 hX
      calc ojMixtureWealth X m₀ n * ((1 - s₀) * α)
          = (1 - s₀) * ojMixtureWealth X m₀ n * α := by ring
        _ ≤ bobWealth s₀ X m₀ n * α := mul_le_mul_of_nonneg_right hsub hα.le
        _ ≤ 1 := (le_div_iff₀ hα).mp (hv n hn)
  have hreg_ub := hK' X' n hn (fun i _ ↦ hX' i) hv'
  have hreg_eq :
      regret (ojMixtureWealth X' m₀) X' m₀ n = regret (ojMixtureWealth X m₀) X m₀ n := by
    rw [regret_def, regret_def, optimalWealth_trunc_eq, ojMixtureWealth_trunc_eq_of_le le_rfl]
  rw [hreg_eq, intrinsicVariance_trunc_eq] at hreg_ub
  have hcomb := (bobWealth_regret_le_min hs0 hs1 hm0 hm1 hX).trans (min_le_right _ _)
  linarith

/-- **Proposition `prop:BOB`, Item 1 (`\label{eq:lil_agg}`, `α ∈ (0, 1]`)**:
for any `m₀, s₀ ∈ (0, 1)`, there exist `C₁, C₂ > 0` such that for every `α ∈ (0, 1]` there exists
`K` with `R_n ≤ K + C₁ ln ln (14 e (1 + √V_n)) + C₂ ln ln ln (14 e (1 + √V_n))` on
`villeEvent (bobWealth s₀ X m₀) α`. -/
theorem bobWealth_regret_ville :
    ∀ m₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ s₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ α ∈ Set.Ioc (0 : ℝ) 1, ∃ K : ℝ,
        ∀ (X : ℕ → ℝ) (n : ℕ), 1 ≤ n → (∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) →
          villeEvent (bobWealth s₀ X m₀) α →
          regret (bobWealth s₀ X m₀) X m₀ n ≤
            K + C₁ * Real.log (Real.log (14 * Real.exp 1 *
                  (1 + √(intrinsicVariance X m₀ n)))) +
              C₂ * Real.log (Real.log (Real.log (14 * Real.exp 1 *
                  (1 + √(intrinsicVariance X m₀ n))))) := by
  intro m₀ hm s₀ hs
  obtain ⟨C₁, hC₁, C₂, hC₂, h⟩ := bobWealth_regret_ville_of_pos hs.1 hs.2 hm.1 hm.2
  exact ⟨C₁, hC₁, C₂, hC₂, fun _ hα ↦ h hα.1⟩

/-! ### `prop:BOB` Item 2: Asymptotic growth-rate comparison -/

private lemma liminf_div_aggregateWealth_ge_component {s₀ : ℝ} {W₁ W₂ d : ℕ → ℝ}
    (hs0 : 0 < s₀) (hs1 : s₀ ≤ 1) (hW₁ : ∀ n, 0 < W₁ n) (hW₂ : ∀ n, 0 ≤ W₂ n)
    (hd_top : Tendsto d atTop atTop) :
    Filter.liminf (fun n ↦ ((Real.log (W₁ n) / d n : ℝ) : EReal)) atTop ≤
      Filter.liminf (fun n ↦ ((Real.log (aggregateWealth s₀ W₁ W₂ n) / d n : ℝ) : EReal))
        atTop := by
  let u : ℕ → EReal := fun n ↦ ((Real.log s₀ / d n : ℝ) : EReal)
  let v : ℕ → EReal := fun n ↦ ((Real.log (W₁ n) / d n : ℝ) : EReal)
  have hu_tend : Tendsto u atTop (𝓝 (0 : EReal)) := by
    have hr : Tendsto (fun n ↦ Real.log s₀ / d n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hd_top
    simpa only [u, EReal.coe_zero] using EReal.tendsto_coe.mpr hr
  have hu_liminf : Filter.liminf u atTop = 0 := hu_tend.liminf_eq
  have hadd_le : Filter.liminf v atTop ≤ Filter.liminf (u + v) atTop := by
    calc Filter.liminf v atTop = 0 + Filter.liminf v atTop := (zero_add _).symm
      _ = Filter.liminf u atTop + Filter.liminf v atTop := by rw [hu_liminf]
      _ ≤ Filter.liminf (u + v) atTop := EReal.le_liminf_add
  have hpt : ∀ᶠ n in atTop,
      (u + v) n ≤ ((Real.log (aggregateWealth s₀ W₁ W₂ n) / d n : ℝ) : EReal) := by
    filter_upwards [hd_top.eventually_gt_atTop 0] with n hdn
    simp only [Pi.add_apply, u, v, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hlog : Real.log s₀ + Real.log (W₁ n) ≤ Real.log (aggregateWealth s₀ W₁ W₂ n) := by
      rw [← Real.log_mul hs0.ne' (hW₁ n).ne']
      exact Real.log_le_log (mul_pos hs0 (hW₁ n)) (aggregateWealth_ge_left hs1 (hW₂ n))
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog hdn.le
  exact hadd_le.trans (Filter.liminf_le_liminf hpt)

/-- **Proposition `prop:BOB`, Item 2 (general growth-rate comparison)**:
for positive wealth sequences `W₁, W₂`, any sequence `d n → ∞`, and `s₀ ∈ (0, 1)`,
`max (liminf (ln W₁ n / d n)) (liminf (ln W₂ n / d n)) ≤`
`liminf (ln (aggregateWealth s₀ W₁ W₂ n) / d n)` in `EReal`. -/
theorem liminf_div_aggregateWealth_ge_max {s₀ : ℝ} {W₁ W₂ d : ℕ → ℝ}
    (hs0 : 0 < s₀) (hs1 : s₀ < 1) (hW₁ : ∀ n, 0 < W₁ n) (hW₂ : ∀ n, 0 < W₂ n)
    (hd_top : Tendsto d atTop atTop) :
    max (Filter.liminf (fun n ↦ ((Real.log (W₁ n) / d n : ℝ) : EReal)) atTop)
        (Filter.liminf (fun n ↦ ((Real.log (W₂ n) / d n : ℝ) : EReal)) atTop) ≤
      Filter.liminf (fun n ↦ ((Real.log (aggregateWealth s₀ W₁ W₂ n) / d n : ℝ) : EReal))
        atTop := by
  refine max_le (liminf_div_aggregateWealth_ge_component hs0 hs1.le hW₁ (fun n ↦ (hW₂ n).le) hd_top)
    ?_
  have hcomm : ∀ n, aggregateWealth s₀ W₁ W₂ n = aggregateWealth (1 - s₀) W₂ W₁ n := fun n ↦ by
    rw [aggregateWealth_def, aggregateWealth_def]; ring
  simp_rw [hcomm]
  exact liminf_div_aggregateWealth_ge_component (sub_pos.mpr hs1) (by linarith) hW₂
    (fun n ↦ (hW₁ n).le) hd_top

/-- **Proposition `prop:BOB`, Item 2 (`\label{eq:combgrowthrate}`, `G ≥ max G^{(1)} G^{(2)}`)**:
pathwise asymptotic growth-rate comparison for `bobWealth` normalized by `n`, valid for every
`[0, 1]`-valued sequence `X`, `s₀ ∈ (0, 1)`, and `m₀ ∈ (0, 1)`. -/
theorem liminf_bobWealth_div_nat_ge_max {s₀ m₀ : ℝ} {X : ℕ → ℝ}
    (hs0 : 0 < s₀) (hs1 : s₀ < 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1) :
    max
      (Filter.liminf
        (fun n : ℕ ↦ ((Real.log (uniformMixtureWealth X m₀ n) / (n : ℝ) : ℝ) : EReal)) atTop)
      (Filter.liminf
        (fun n : ℕ ↦ ((Real.log (ojMixtureWealth X m₀ n) / (n : ℝ) : ℝ) : EReal)) atTop) ≤
      Filter.liminf (fun n : ℕ ↦ ((Real.log (bobWealth s₀ X m₀ n) / (n : ℝ) : ℝ) : EReal))
        atTop :=
  liminf_div_aggregateWealth_ge_max hs0 hs1
    (fun _ ↦ uniformMixtureWealth_pos hm0 hm1 fun i _ ↦ hX i)
    (fun _ ↦ ojMixtureWealth_pos hm0 hm1 fun i _ ↦ hX i)
    tendsto_natCast_atTop_atTop

/-- Under the product measure `Q^ℕ` of any `[0, 1]`-supported probability measure `Q` with mean
`∫ x, x ∂Q ≠ m₀`, the intrinsic variance `V_n = ∑_{i < n} (X_i - m₀)^2` diverges to `+∞` almost
surely. -/
theorem ae_tendsto_intrinsicVariance_of_infinitePi {Q : ProbabilityMeasure ℝ}
    (hQ : Q ∈ probMeasuresOnIcc) {m₀ : ℝ} (hne : ∫ x, x ∂(Q : Measure ℝ) ≠ m₀) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure ℝ)),
      Tendsto (intrinsicVariance ω m₀) atTop atTop := by
  have hQ_ae : ∀ᵐ x ∂(Q : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 := mem_probMeasuresOnIcc_iff.mp hQ
  let g : ℝ → ℝ := fun x ↦ x - m₀
  let f : ℝ → ℝ := fun x ↦ (x - m₀) ^ 2
  have hg_int : Integrable g (Q : Measure ℝ) := by
    refine Integrable.of_bound
      ((continuous_id.sub continuous_const).measurable.aestronglyMeasurable) (1 + |m₀|) ?_
    filter_upwards [hQ_ae] with x hx
    rw [Real.norm_eq_abs]
    have : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    exact (abs_sub x m₀).trans (by linarith)
  have hf_int : Integrable f (Q : Measure ℝ) := by
    refine Integrable.of_bound
      (((continuous_id.sub continuous_const).pow 2).measurable.aestronglyMeasurable)
      ((1 + |m₀|) ^ 2) ?_
    filter_upwards [hQ_ae] with x hx
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (x - m₀)]
    have habs : |x - m₀| ≤ 1 + |m₀| :=
      (abs_sub x m₀).trans (by linarith [abs_le.mpr ⟨by linarith [hx.1], hx.2⟩])
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  set c : ℝ := ∫ x, g x ∂(Q : Measure ℝ)
  have hc_eq : c = (∫ x, x ∂(Q : Measure ℝ)) - m₀ := by
    have hid : Integrable (fun x : ℝ ↦ x) (Q : Measure ℝ) := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
      filter_upwards [hQ_ae] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
    rw [show c = ∫ x, (x - m₀) ∂(Q : Measure ℝ) from rfl, integral_sub hid (integrable_const m₀),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hc_ne : c ≠ 0 := hc_eq ▸ sub_ne_zero.mpr hne
  have hsq_le : c ^ 2 ≤ ∫ x, f x ∂(Q : Measure ℝ) := by
    have h0 : 0 ≤ ∫ x, (g x - c) ^ 2 ∂(Q : Measure ℝ) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hlin : Integrable (fun x ↦ 2 * c * g x) (Q : Measure ℝ) := hg_int.const_mul (2 * c)
    have hsub : Integrable (fun x ↦ f x - 2 * c * g x) (Q : Measure ℝ) := hf_int.sub hlin
    have hexp : (fun x ↦ (g x - c) ^ 2) = fun x ↦ f x - 2 * c * g x + c ^ 2 := by
      ext x; dsimp only [f, g]; ring
    rw [hexp, integral_add hsub (integrable_const _), integral_sub hf_int hlin,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
    change 0 ≤ (∫ x, f x ∂(Q : Measure ℝ)) - 2 * c * c + c ^ 2 at h0
    linarith
  have hμ_pos : 0 < ∫ x, f x ∂(Q : Measure ℝ) := (sq_pos_of_ne_zero hc_ne).trans_le hsq_le
  filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi (Q : Measure ℝ) hf_int] with ω hω
  have hdiv : Tendsto (fun n : ℕ ↦ intrinsicVariance ω m₀ n / (n : ℝ)) atTop
      (𝓝 (∫ x, f x ∂(Q : Measure ℝ))) := by
    refine hω.congr fun n ↦ ?_
    simp only [smul_eq_mul, inv_mul_eq_div, intrinsicVariance_def, f]
  have hmul := tendsto_natCast_atTop_atTop.atTop_mul_pos hμ_pos hdiv
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  field_simp [hn_pos.ne']

/-- Pathwise upper bound `bobWealth s₀ X m₀ n ≤ optimalWealth X m₀ n` on any `[0, 1]` sequence
when `s₀ ∈ [0, 1]` and `m₀ ∈ (0, 1)`. -/
theorem bobWealth_le_optimalWealth {s₀ m₀ : ℝ} {X : ℕ → ℝ} {n : ℕ}
    (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    bobWealth s₀ X m₀ n ≤ optimalWealth X m₀ n := by
  rw [bobWealth_def, aggregateWealth_def]
  nlinarith [uniformMixtureWealth_le_optimalWealth (X := X) (n := n) hm0 hm1,
    ojMixtureWealth_le_optimalWealth (X := X) (n := n) hm0 hm1]

/-- Universal nonnegativity `0 ≤ R_n` for `bobWealth` on `[0, 1]` paths. -/
theorem regret_bobWealth_nonneg {s₀ m₀ : ℝ} {X : ℕ → ℝ} {n : ℕ}
    (hs0 : 0 < s₀) (hs1 : s₀ < 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ regret (bobWealth s₀ X m₀) X m₀ n :=
  sub_nonneg.mpr <| Real.log_le_log (bobWealth_pos hs0.le hs1.le hm0 hm1 hX)
    (bobWealth_le_optimalWealth hs0.le hs1.le hm0 hm1)

/-- Optimal asymptotic growth rates `(KLinf(Q, m₀), KLinf(Q, m₀) / v)` for `bobWealth` against
every `[0, 1]`-supported alternative `Q` with mean `≠ m₀` (Section 5.3). -/
theorem ae_bobWealth_optimal_growthRates {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ probMeasuresOnIcc)
    {s₀ m₀ : ℝ} (hs0 : 0 < s₀) (hs1 : s₀ < 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hne : ∫ x, x ∂(Q : Measure ℝ) ≠ m₀) :
    let v : ℝ := ProbabilityTheory.variance (fun x : ℝ ↦ x) (Q : Measure ℝ) +
      (∫ x, x ∂(Q : Measure ℝ) - m₀) ^ 2
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure ℝ)),
      Tendsto (fun n : ℕ ↦ Real.log (bobWealth s₀ ω m₀ n) / (n : ℝ)) atTop
        (𝓝 (InformationTheory.klInfEq (Q : Measure ℝ) m₀).toReal) ∧
      Tendsto (fun n : ℕ ↦ Real.log (bobWealth s₀ ω m₀ n) / intrinsicVariance ω m₀ n) atTop
        (𝓝 ((InformationTheory.klInfEq (Q : Measure ℝ) m₀).toReal / v)) ∧
      Tendsto (fun n : ℕ ↦ regret (bobWealth s₀ ω m₀) ω m₀ n / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ regret (bobWealth s₀ ω m₀) ω m₀ n / intrinsicVariance ω m₀ n)
        atTop (𝓝 0) := by
  intro v
  filter_upwards [ae_iid_limits_of_probMeasuresOnIcc hQ hm0 hm1 hne,
    ae_uniformMixture_growthRates hQ hm0 hm1 hne] with
    ω ⟨hIcc, _, _, _, hV_top, _, _, hopt_n, hopt_V⟩ ⟨_, _, hr1_n, hr1_V, _⟩
  set C := -Real.log s₀
  have hr_n : Tendsto (fun n : ℕ ↦ regret (bobWealth s₀ ω m₀) ω m₀ n / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hr1_n.add (tendsto_const_div_atTop_nhds_zero_nat C))
      (Eventually.of_forall fun n ↦
        div_nonneg (regret_bobWealth_nonneg hs0 hs1 hm0 hm1 fun i _ ↦ hIcc i) (Nat.cast_nonneg n))
      (Eventually.of_forall fun n ↦ by
        rw [← add_div]
        exact div_le_div_of_nonneg_right
          ((bobWealth_regret_le_min hs0 hs1 hm0 hm1 fun i _ ↦ hIcc i).trans
            ((min_le_left _ _).trans_eq (sub_eq_add_neg _ _)))
          (Nat.cast_nonneg n))
  have hr_V : Tendsto (fun n : ℕ ↦
      regret (bobWealth s₀ ω m₀) ω m₀ n / intrinsicVariance ω m₀ n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hr1_V.add ((tendsto_const_nhds (x := C)).div_atTop hV_top))
      (Eventually.of_forall fun n ↦
        div_nonneg (regret_bobWealth_nonneg hs0 hs1 hm0 hm1 fun i _ ↦ hIcc i)
          (intrinsicVariance_nonneg ω m₀ n))
      (Eventually.of_forall fun n ↦ by
        rw [← add_div]
        exact div_le_div_of_nonneg_right
          ((bobWealth_regret_le_min hs0 hs1 hm0 hm1 fun i _ ↦ hIcc i).trans
            ((min_le_left _ _).trans_eq (sub_eq_add_neg _ _)))
          (intrinsicVariance_nonneg ω m₀ n))
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (bobWealth s₀ ω m₀ n) / (n : ℝ)) atTop
      (𝓝 (InformationTheory.klInfEq (Q : Measure ℝ) m₀).toReal) :=
    (by simpa using hopt_n.sub hr_n : Tendsto (fun n : ℕ ↦
      Real.log (optimalWealth ω m₀ n) / (n : ℝ) -
        regret (bobWealth s₀ ω m₀) ω m₀ n / (n : ℝ)) atTop
      (𝓝 (InformationTheory.klInfEq (Q : Measure ℝ) m₀).toReal)).congr fun _ ↦ by
      rw [regret_def, sub_div]; ring
  have hlog_V : Tendsto (fun n : ℕ ↦
      Real.log (bobWealth s₀ ω m₀ n) / intrinsicVariance ω m₀ n) atTop
      (𝓝 ((InformationTheory.klInfEq (Q : Measure ℝ) m₀).toReal / v)) :=
    (by simpa using hopt_V.sub hr_V : Tendsto (fun n : ℕ ↦
      Real.log (optimalWealth ω m₀ n) / intrinsicVariance ω m₀ n -
        regret (bobWealth s₀ ω m₀) ω m₀ n / intrinsicVariance ω m₀ n) atTop
      (𝓝 ((InformationTheory.klInfEq (Q : Measure ℝ) m₀).toReal / v))).congr fun _ ↦ by
      rw [regret_def, sub_div]; ring
  exact ⟨hlog_n, hlog_V, hr_n, hr_V⟩

/-- **Proposition `prop:BOB` stochastic summary under `Q^ℕ` (`Q ∈ probMeasuresOnIcc`,
`∫ x, x ∂Q ≠ m₀`)**: `Q^ℕ`-almost surely, every path satisfies the universal `O(ln n)` regret
bound, the asymptotic growth-rate comparison `G ≥ max G^{(1)} G^{(2)}`, and the optimal
asymptotic growth rate `(klInfEq Q m₀).toReal`. -/
theorem ae_bobWealth_prop_summary {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ probMeasuresOnIcc)
    {s₀ m₀ : ℝ} (hs0 : 0 < s₀) (hs1 : s₀ < 1) (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hne : ∫ x, x ∂(Q : Measure ℝ) ≠ m₀) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure ℝ)),
      (∀ n : ℕ, regret (bobWealth s₀ ω m₀) ω m₀ n ≤
        Real.log (1 + (n : ℝ)) - Real.log s₀) ∧
      max
        (Filter.liminf
          (fun n : ℕ ↦ ((Real.log (uniformMixtureWealth ω m₀ n) / (n : ℝ) : ℝ) : EReal))
          atTop)
        (Filter.liminf
          (fun n : ℕ ↦ ((Real.log (ojMixtureWealth ω m₀ n) / (n : ℝ) : ℝ) : EReal))
          atTop) ≤
        Filter.liminf (fun n : ℕ ↦ ((Real.log (bobWealth s₀ ω m₀ n) / (n : ℝ) : ℝ) : EReal))
          atTop ∧
      Tendsto (fun n : ℕ ↦ Real.log (bobWealth s₀ ω m₀ n) / (n : ℝ)) atTop
        (𝓝 (InformationTheory.klInfEq (Q : Measure ℝ) m₀).toReal) := by
  filter_upwards [ae_forall_mem_Icc_of_probMeasuresOnIcc hQ,
    ae_bobWealth_optimal_growthRates hQ hs0 hs1 hm0 hm1 hne] with ω hω ⟨hlog_n, _⟩
  exact ⟨fun _ ↦ bobWealth_regret_le_log_add_one hs0 hs1 hm0 hm1 fun i _ ↦ hω i,
    liminf_bobWealth_div_nat_ge_max hs0 hs1 hm0 hm1 hω, hlog_n⟩

end Papers.arxiv_2604_20172
