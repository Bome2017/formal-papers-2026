module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar,
   "Classifier-Based Nonparametric Sequential Hypothesis Testing", arXiv:2603.20135 (v1),
   https://arxiv.org/abs/2603.20135v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2603_20135.BettingDefs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Moments.SubGaussian

/-!
# Round-Wise Modal Class Identification, Hoeffding Concentration, and Borel–Cantelli Convergence

Non-asymptotic Hoeffding misidentification bounds, exponential decay rates, geometric tail-sum
bounds, and Borel–Cantelli almost-sure identification for `empiricalArgmax` and
`predictedClassAtRound` under a separable classifier, from Section 3.1.2 and Appendix C of
Chia-Yu Hsu and Shubhanshu Shekhar, *Classifier-Based Nonparametric Sequential Hypothesis Testing*
(`arXiv:2603.20135v1`).

## Main declarations

* Tie-broken misidentification decomposition and measurability:
  `Papers.arxiv_2603_20135.smallestArgmax_ne_iff`,
  `Papers.arxiv_2603_20135.exists_empiricalLabelProb_le_of_empiricalArgmax_ne`,
  `Papers.arxiv_2603_20135.exists_empiricalLabelProb_le_of_predictedClassAtRound_ne`,
  `Papers.arxiv_2603_20135.measurable_empiricalArgmax`,
  `Papers.arxiv_2603_20135.measurable_predictedClassAtRound`.
* Non-asymptotic Hoeffding bounds: `Papers.arxiv_2603_20135.onlineMeasure_empiricalArgmax_ne_le`,
  `Papers.arxiv_2603_20135.onlineMeasure_empiricalArgmax_ne_le_sum`,
  `Papers.arxiv_2603_20135.onlineMeasure_predictedClassAtRound_ne_le_sum`,
  `Papers.arxiv_2603_20135.onlineMeasure_predictedClassAtRound_ne_le`.
* Exponential rates, summability, and geometric tail sums:
  `Papers.arxiv_2603_20135.isBigO_predictedClassAtRound_ne_minSeparabilityGap`,
  `Papers.arxiv_2603_20135.isBigO_predictedClassAtRound_ne`,
  `Papers.arxiv_2603_20135.summable_measure_predictedClassAtRound_ne`,
  `Papers.arxiv_2603_20135.summable_measure_empiricalArgmax_ne`,
  `Papers.arxiv_2603_20135.tsum_onlineMeasure_predictedClassAtRound_ne_from_le`,
  `Papers.arxiv_2603_20135.onlineMeasure_exists_ge_predictedClassAtRound_ne_le_tsum`,
  `Papers.arxiv_2603_20135.tendsto_tsum_onlineMeasure_predictedClassAtRound_ne_from_atTop_zero`.
* Borel–Cantelli almost-sure identification:
  `Papers.arxiv_2603_20135.onlineMeasure_frequently_predictedClassAtRound_ne_eq_zero`,
  `Papers.arxiv_2603_20135.ae_eventually_predictedClassAtRound_eq`,
  `Papers.arxiv_2603_20135.onlineMeasure_eventually_predictedClassAtRound_eq_one`,
  `Papers.arxiv_2603_20135.ae_tendsto_predictedClassAtRound`,
  `Papers.arxiv_2603_20135.onlineMeasure_frequently_empiricalArgmax_ne_eq_zero`,
  `Papers.arxiv_2603_20135.ae_eventually_empiricalArgmax_eq`,
  `Papers.arxiv_2603_20135.onlineMeasure_eventually_empiricalArgmax_eq_one`,
  `Papers.arxiv_2603_20135.ae_tendsto_empiricalArgmax`.

## Source correspondence

* Section 3.1.2 and Appendix C.

## Formalization Notes

* Proposition 3.3 (`\label{theorem:identification}`, `arXiv:2603.20135v1`) writes
  $\mathbb{P}_\theta(\hat{j}_t \neq \theta) \in O(e^{-t})$ with unit decay exponent; since
  $\Delta_{\theta, m} \le 1$, the actual exponential decay rate is $O(e^{-c t})$ with a
  problem-dependent constant $c > 0$ such as $c = \Delta^*(g)^2 / 2$
  (`isBigO_predictedClassAtRound_ne`, `isBigO_predictedClassAtRound_ne_minSeparabilityGap`).
* Appendix C (`\label{proof:identification}`, `arXiv:2603.20135v1`) writes strict inequality
  $\hat{\mathbf{p}}_{t-1}[m] > \hat{\mathbf{p}}_{t-1}[\theta]$ in the union decomposition and omits
  the outer sum over $m \in \mathcal{L} \setminus \{\theta\}$ in the final Hoeffding display; under
  smallest-index tie-breaking, ties with $m < \theta$ require non-strict
  $\hat{\mathbf{p}}_{t-1}[\theta] \le \hat{\mathbf{p}}_{t-1}[m]$, and each pairwise indicator
  difference lies in $[-1, 1]$, giving variance proxy $1$ and union bound
  $\sum_{m \neq \theta} \exp(-(t - 1)\Delta_{\theta, m}^2 / 2)$
  (`onlineMeasure_predictedClassAtRound_ne_le_sum`).
-/

@[expose] public section

namespace Papers.arxiv_2603_20135

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Deterministic misidentification decomposition and measurability -/

section DeterministicDecomposition
/-- `smallestArgmax f ≠ θ` iff some label beats `θ` or a smaller label ties or beats `θ`. -/
theorem smallestArgmax_ne_iff {L : ℕ} {f : Fin (L + 1) → ℝ} {θ : Fin (L + 1)} :
    smallestArgmax f ≠ θ ↔ (∃ m, f θ < f m) ∨ ∃ m < θ, f θ ≤ f m := by
  rw [ne_eq, smallestArgmax_eq_iff, not_and_or]; push Not; rfl

/-- Whenever `smallestArgmax f ≠ θ`, some distinct label `m ≠ θ` satisfies `f θ ≤ f m`. -/
theorem exists_ne_and_le_of_smallestArgmax_ne {L : ℕ} {f : Fin (L + 1) → ℝ} {θ : Fin (L + 1)}
    (h : smallestArgmax f ≠ θ) : ∃ m : Fin (L + 1), m ≠ θ ∧ f θ ≤ f m :=
  ⟨smallestArgmax f, h, le_apply_smallestArgmax f θ⟩

/-- If `empiricalArgmax g X k ≠ θ`, some label `m ≠ θ` has empirical frequency at least `θ`'s. -/
theorem exists_empiricalLabelProb_le_of_empiricalArgmax_ne {𝒳 : Type*} {L : ℕ}
    (g : 𝒳 → Fin (L + 1)) (X : ℕ → 𝒳) (k : ℕ) {θ : Fin (L + 1)}
    (h : empiricalArgmax g X k ≠ θ) :
    ∃ m : Fin (L + 1), m ≠ θ ∧ empiricalLabelProb g X k θ ≤ empiricalLabelProb g X k m := by
  rw [empiricalArgmax_def, empiricalLabelArgmax_def] at h
  exact exists_ne_and_le_of_smallestArgmax_ne h

/-- For `1 ≤ k`, `empiricalLabelProb g X k θ ≤ empiricalLabelProb g X k m` is equivalent to
nonnegativity of the cumulative indicator difference over `Finset.range k`. -/
theorem empiricalLabelProb_le_iff_nonneg_sum {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1))
    (X : ℕ → 𝒳) {k : ℕ} (hk : 1 ≤ k) (θ m : Fin (L + 1)) :
    empiricalLabelProb g X k θ ≤ empiricalLabelProb g X k m ↔
      0 ≤ ∑ s ∈ Finset.range k,
        ((if g (X s) = m then (1 : ℝ) else 0) - (if g (X s) = θ then (1 : ℝ) else 0)) := by
  have hk0 : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [empiricalLabelProb_of_ne_zero g X hk0 θ, empiricalLabelProb_of_ne_zero g X hk0 m,
    mul_le_mul_iff_right₀ (inv_pos.mpr hk_pos), Finset.sum_sub_distrib, sub_nonneg]

/-- Union inclusion for misidentification of `empiricalArgmax g X k`. -/
theorem setOf_empiricalArgmax_ne_subset_biUnion {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1))
    (k : ℕ) (θ : Fin (L + 1)) :
    {X : ℕ → 𝒳 | empiricalArgmax g X k ≠ θ} ⊆ ⋃ m ∈ Finset.univ.erase θ,
      {X : ℕ → 𝒳 | empiricalLabelProb g X k θ ≤ empiricalLabelProb g X k m} := fun X hX ↦
  let ⟨m, hm, hle⟩ := exists_empiricalLabelProb_le_of_empiricalArgmax_ne g X k hX
  mem_iUnion₂.mpr ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩, hle⟩

/-- If `predictedClassAtRound g X t ≠ θ`, some `m ≠ θ` has empirical frequency at round `t - 1`
at least that of `θ`. -/
theorem exists_empiricalLabelProb_le_of_predictedClassAtRound_ne {𝒳 : Type*} {L : ℕ}
    (g : 𝒳 → Fin (L + 1)) (X : ℕ → 𝒳) (t : ℕ) {θ : Fin (L + 1)}
    (h : predictedClassAtRound g X t ≠ θ) :
    ∃ m : Fin (L + 1), m ≠ θ ∧
      empiricalLabelProb g X (t - 1) θ ≤ empiricalLabelProb g X (t - 1) m :=
  exists_empiricalLabelProb_le_of_empiricalArgmax_ne g X (t - 1) h

/-- For `2 ≤ t`, `predictedClassAtRound g X t ≠ θ` implies a nonnegative indicator-difference sum
over the first `t - 1` samples for some `m ≠ θ`. -/
theorem exists_nonneg_sum_of_predictedClassAtRound_ne {𝒳 : Type*} {L : ℕ}
    (g : 𝒳 → Fin (L + 1)) (X : ℕ → 𝒳) {t : ℕ} (ht : 2 ≤ t) {θ : Fin (L + 1)}
    (h : predictedClassAtRound g X t ≠ θ) :
    ∃ m : Fin (L + 1), m ≠ θ ∧ 0 ≤ ∑ s ∈ Finset.range (t - 1),
      ((if g (X s) = m then (1 : ℝ) else 0) - (if g (X s) = θ then (1 : ℝ) else 0)) :=
  let ⟨m, hm, hle⟩ := exists_empiricalLabelProb_le_of_predictedClassAtRound_ne g X t h
  ⟨m, hm, (empiricalLabelProb_le_iff_nonneg_sum g X (by omega) θ m).mp hle⟩

/-- When `L = 0`, `Fin (0 + 1)` has a single element, so `empiricalArgmax` always equals `θ`. -/
theorem empiricalArgmax_eq_of_zero {𝒳 : Type*} (g : 𝒳 → Fin (0 + 1)) (X : ℕ → 𝒳) (k : ℕ)
    (θ : Fin (0 + 1)) : empiricalArgmax g X k = θ := Fin.ext (by omega)
/-- When `L = 0`, `predictedClassAtRound` always equals `θ`. -/
theorem predictedClassAtRound_eq_of_zero {𝒳 : Type*} (g : 𝒳 → Fin (0 + 1)) (X : ℕ → 𝒳)
    (t : ℕ) (θ : Fin (0 + 1)) : predictedClassAtRound g X t = θ := Fin.ext (by omega)
/-- When `L = 0`, the misidentification event of `empiricalArgmax` is empty. -/
theorem setOf_empiricalArgmax_ne_eq_empty_of_zero {𝒳 : Type*} (g : 𝒳 → Fin (0 + 1))
    (k : ℕ) (θ : Fin (0 + 1)) : {X : ℕ → 𝒳 | empiricalArgmax g X k ≠ θ} = ∅ := by
  ext X; simp [empiricalArgmax_eq_of_zero g X k θ]
/-- When `L = 0`, the misidentification event of `predictedClassAtRound` is empty. -/
theorem setOf_predictedClassAtRound_ne_eq_empty_of_zero {𝒳 : Type*} (g : 𝒳 → Fin (0 + 1))
    (t : ℕ) (θ : Fin (0 + 1)) : {X : ℕ → 𝒳 | predictedClassAtRound g X t ≠ θ} = ∅ := by
  ext X; simp [predictedClassAtRound_eq_of_zero g X t θ]

/-- Measurability of `empiricalArgmax g · k` when `g` is measurable. -/
theorem measurable_empiricalArgmax {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (k : ℕ) :
    Measurable (fun X : ℕ → 𝒳 ↦ empiricalArgmax g X k) := by
  let extFin : (Fin k → Fin (L + 1)) → (ℕ → Fin (L + 1)) :=
    fun v s ↦ if hs : s < k then v ⟨s, hs⟩ else 0
  let proj : (ℕ → 𝒳) → (Fin k → Fin (L + 1)) := fun X i ↦ g (X (i : ℕ))
  have heq : (fun X : ℕ → 𝒳 ↦ empiricalArgmax g X k) =
      (fun v ↦ empiricalLabelArgmax (extFin v) k) ∘ proj := by
    funext X; simp only [Function.comp_apply, empiricalArgmax_def]
    exact empiricalLabelArgmax_congr fun i hi ↦ by simp only [extFin, proj, hi, ↓reduceDIte]
  rw [heq]; exact Measurable.of_discrete.comp
    (measurable_pi_iff.mpr fun i ↦ hg.comp (measurable_pi_apply (i : ℕ)))

/-- Measurability of `predictedClassAtRound g · t` when `g` is measurable. -/
theorem measurable_predictedClassAtRound {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (t : ℕ) :
    Measurable (fun X : ℕ → 𝒳 ↦ predictedClassAtRound g X t) :=
  measurable_empiricalArgmax hg (t - 1)
end DeterministicDecomposition

/-! ### Non-asymptotic Hoeffding misidentification bounds -/

section HoeffdingBounds
private def pairLabelDiff {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1)) (θ m : Fin (L + 1))
    (x : 𝒳) : ℝ := (if g x = m then (1 : ℝ) else 0) - (if g x = θ then (1 : ℝ) else 0)

private lemma pairLabelDiff_mem_Icc {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1))
    {θ m : Fin (L + 1)} (hm : m ≠ θ) (x : 𝒳) : pairLabelDiff g θ m x ∈ Icc (-1 : ℝ) 1 := by
  dsimp only [pairLabelDiff]; split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hm
  all_goals constructor <;> norm_num

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
  {P : Fin (L + 1) → Measure 𝒳} {g : 𝒳 → Fin (L + 1)}

private lemma measurable_pairLabelDiff (hg : Measurable g) (θ m : Fin (L + 1)) :
    Measurable (pairLabelDiff g θ m) :=
  (measurable_const.ite (hg (measurableSet_singleton m)) measurable_const).sub
    (measurable_const.ite (hg (measurableSet_singleton θ)) measurable_const)

private lemma integral_onlineMeasure_pairLabelDiff_eq (hg : Measurable g) (θ m : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] (i : ℕ) :
    (∫ X, pairLabelDiff g θ m (X i) ∂(onlineMeasure P θ)) = -confusionPairGap P g θ m := by
  have hind_eq (j : Fin (L + 1)) :
      (∫ x, (if g x = j then (1 : ℝ) else 0) ∂(P θ)) = confusionProb P g θ j := by
    have hms : MeasurableSet {x : 𝒳 | g x = j} := hg (measurableSet_singleton j)
    simp_rw [show ∀ x, (if g x = j then (1 : ℝ) else 0) =
      ({x : 𝒳 | g x = j}).indicator (fun _ ↦ (1 : ℝ)) x from fun x ↦ by simp [Set.indicator_apply]]
    rw [integral_indicator_const _ hms, smul_eq_mul, mul_one, confusionProb_def]
  have hint (j : Fin (L + 1)) : Integrable (fun x ↦ if g x = j then (1 : ℝ) else 0) (P θ) :=
    Integrable.of_mem_Icc 0 1
      (measurable_const.ite (hg (measurableSet_singleton j)) measurable_const).aemeasurable
      (ae_of_all _ fun _ ↦ by split_ifs <;> constructor <;> norm_num)
  have hbase : (∫ x, pairLabelDiff g θ m x ∂(P θ)) = -confusionPairGap P g θ m := by
    dsimp only [pairLabelDiff]
    rw [integral_sub (hint m) (hint θ), hind_eq m, hind_eq θ, confusionPairGap_def]; ring
  have hmap : (onlineMeasure P θ).map (fun X : ℕ → 𝒳 ↦ X i) = P θ := by
    rw [onlineMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ P θ) i
  rw [← hbase, ← hmap, integral_map (measurable_pi_apply i).aemeasurable
    (measurable_pairLabelDiff hg θ m).aestronglyMeasurable]

/-- One-sided Hoeffding bound on the probability that label `m ≠ θ` ties or beats `θ` after `k ≥ 1`
samples under `onlineMeasure P θ`. -/
theorem onlineMeasure_empiricalLabelProb_le_le_exp (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)]
    {m : Fin (L + 1)} (hm : m ≠ θ) {k : ℕ} (hk : 1 ≤ k) :
    (onlineMeasure P θ).real {X | empiricalLabelProb g X k θ ≤ empiricalLabelProb g X k m} ≤
      Real.exp (-(k : ℝ) * confusionPairGap P g θ m ^ 2 / 2) := by
  let a : ℕ → (ℕ → 𝒳) → ℝ := fun i X ↦ pairLabelDiff g θ m (X i) + confusionPairGap P g θ m
  have hindep : iIndepFun a (onlineMeasure P θ) := by
    rw [onlineMeasure_def]
    exact iIndepFun_infinitePi fun _ ↦ (measurable_pairLabelDiff hg θ m).add measurable_const
  have hv_one : ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by ext; simp; norm_num
  have hsubG (i : ℕ) : HasSubgaussianMGF (a i) 1 (onlineMeasure P θ) := by
    have hraw := hasSubgaussianMGF_of_mem_Icc (μ := onlineMeasure P θ) (a := -1) (b := 1)
      ((measurable_pairLabelDiff hg θ m).comp (measurable_pi_apply i)).aemeasurable
      (ae_of_all _ fun X ↦ pairLabelDiff_mem_Icc g hm (X i))
    rw [hv_one] at hraw; refine hraw.congr (ae_of_all _ fun X ↦ ?_)
    change pairLabelDiff g θ m (X i) - ∫ X', pairLabelDiff g θ m (X' i) ∂(onlineMeasure P θ) =
      pairLabelDiff g θ m (X i) + confusionPairGap P g θ m
    rw [integral_onlineMeasure_pairLabelDiff_eq hg θ m i, sub_neg_eq_add]
  have hΔ_nonneg : 0 ≤ (k : ℝ) * confusionPairGap P g θ m :=
    mul_nonneg (Nat.cast_nonneg k) (hsep.confusionPairGap_pos hm).le
  have hset : {X | empiricalLabelProb g X k θ ≤ empiricalLabelProb g X k m} =
      {X | (k : ℝ) * confusionPairGap P g θ m ≤ ∑ i ∈ Finset.range k, a i X} := by
    ext X; simp only [mem_ofPred_eq, empiricalLabelProb_le_iff_nonneg_sum g X hk θ m]
    have hsum : ∑ i ∈ Finset.range k, a i X =
        (∑ i ∈ Finset.range k, pairLabelDiff g θ m (X i)) + (k : ℝ) * confusionPairGap P g θ m := by
      simp only [a, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]; dsimp only [pairLabelDiff]; constructor <;> intro h <;> linarith
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hset]
  refine (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindep
    (fun i _ ↦ hsubG i) hΔ_nonneg).trans_eq ?_
  congr 1; simp only [NNReal.coe_one, mul_one]; field_simp [hk_ne]

/-- Non-asymptotic pairwise-sum Hoeffding bound on `empiricalArgmax` misidentification (`k ≥ 1`). -/
theorem onlineMeasure_empiricalArgmax_ne_le_sum (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)]
    {k : ℕ} (hk : 1 ≤ k) :
    (onlineMeasure P θ).real {X | empiricalArgmax g X k ≠ θ} ≤
      ∑ m ∈ Finset.univ.erase θ, Real.exp (-(k : ℝ) * confusionPairGap P g θ m ^ 2 / 2) :=
  (measureReal_mono (setOf_empiricalArgmax_ne_subset_biUnion g k θ) (measure_ne_top _ _)).trans <|
    (measureReal_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun _ hm ↦
      onlineMeasure_empiricalLabelProb_le_le_exp hg hsep θ (Finset.ne_of_mem_erase hm) hk

/-- Non-asymptotic uniform-gap Hoeffding bound on `empiricalArgmax` misidentification (`k ≥ 1`). -/
theorem onlineMeasure_empiricalArgmax_ne_le (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)]
    {k : ℕ} (hk : 1 ≤ k) :
    (onlineMeasure P θ).real {X | empiricalArgmax g X k ≠ θ} ≤
      (L : ℝ) * Real.exp (-(k : ℝ) * minSeparabilityGap P g ^ 2 / 2) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [setOf_empiricalArgmax_ne_eq_empty_of_zero, measureReal_empty]; simp
  · have hmin_pos := (isSeparableClassifier_iff_minSeparabilityGap_pos hL P g).mp hsep
    have hcard : (Finset.univ.erase θ).card = L := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ θ), Finset.card_univ, Fintype.card_fin]; omega
    refine (onlineMeasure_empiricalArgmax_ne_le_sum hg hsep θ hk).trans ?_
    calc ∑ m ∈ Finset.univ.erase θ, Real.exp (-(k : ℝ) * confusionPairGap P g θ m ^ 2 / 2)
        ≤ ∑ _m ∈ Finset.univ.erase θ, Real.exp (-(k : ℝ) * minSeparabilityGap P g ^ 2 / 2) := by
          refine Finset.sum_le_sum fun m hm ↦ Real.exp_le_exp.mpr ?_
          have hgap := minSeparabilityGap_le_confusionPairGap P g (Finset.ne_of_mem_erase hm)
          have hsq := sq_le_sq' (by linarith) hgap
          have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith
      _ = (L : ℝ) * Real.exp (-(k : ℝ) * minSeparabilityGap P g ^ 2 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Pairwise-sum Hoeffding bound on `predictedClassAtRound` misidentification for `t ≥ 1`. -/
theorem onlineMeasure_predictedClassAtRound_ne_le_sum (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)]
    {t : ℕ} (ht : 1 ≤ t) :
    (onlineMeasure P θ).real {X | predictedClassAtRound g X t ≠ θ} ≤
      ∑ m ∈ Finset.univ.erase θ,
        Real.exp (-((t - 1 : ℕ) : ℝ) * confusionPairGap P g θ m ^ 2 / 2) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [setOf_predictedClassAtRound_ne_eq_empty_of_zero, measureReal_empty]
    exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  · rcases eq_or_lt_of_le ht with rfl | ht2
    · have hprob : (onlineMeasure P θ).real {X | predictedClassAtRound g X 1 ≠ θ} ≤ 1 :=
        (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      have hcard : (Finset.univ.erase θ).card = L := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ θ), Finset.card_univ, Fintype.card_fin]; omega
      have hle : (1 : ℝ) ≤ ∑ _m ∈ Finset.univ.erase θ, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]; exact_mod_cast hL
      simpa using hprob.trans hle
    · exact onlineMeasure_empiricalArgmax_ne_le_sum hg hsep θ (k := t - 1) (by omega)

/-- Uniform-gap Hoeffding bound on `predictedClassAtRound` misidentification for all `t ≥ 1`. -/
theorem onlineMeasure_predictedClassAtRound_ne_le (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)]
    {t : ℕ} (ht : 1 ≤ t) :
    (onlineMeasure P θ).real {X | predictedClassAtRound g X t ≠ θ} ≤
      (L : ℝ) * Real.exp (-((t - 1 : ℕ) : ℝ) * minSeparabilityGap P g ^ 2 / 2) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [setOf_predictedClassAtRound_ne_eq_empty_of_zero, measureReal_empty]; simp
  · rcases eq_or_lt_of_le ht with rfl | ht2
    · have hprob : (onlineMeasure P θ).real {X | predictedClassAtRound g X 1 ≠ θ} ≤ 1 :=
        (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      have hL_real : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      simpa using hprob.trans hL_real
    · exact onlineMeasure_empiricalArgmax_ne_le hg hsep θ (k := t - 1) (by omega)
end HoeffdingBounds

/-! ### Exponential decay rates, summability, and geometric tail-sum bounds -/

section ExponentialRateAndTailSum
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
  {P : Fin (L + 1) → Measure 𝒳} {g : 𝒳 → Fin (L + 1)}

/-- Explicit exponential rate `O(exp(-(Δ*(g)^2 / 2) t))` with positive rate when `1 ≤ L`. -/
theorem isBigO_predictedClassAtRound_ne_minSeparabilityGap (hL : 1 ≤ L) (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    0 < minSeparabilityGap P g ^ 2 / 2 ∧
      (fun t : ℕ ↦ (onlineMeasure P θ).real {X | predictedClassAtRound g X t ≠ θ}) =O[atTop]
        (fun t : ℕ ↦ Real.exp (-(minSeparabilityGap P g ^ 2 / 2) * (t : ℝ))) := by
  let c := minSeparabilityGap P g ^ 2 / 2
  have hmin_pos := (isSeparableClassifier_iff_minSeparabilityGap_pos hL P g).mp hsep
  refine ⟨half_pos (sq_pos_of_pos hmin_pos),
    isBigO_iff.mpr ⟨(L : ℝ) * Real.exp c, eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩⟩
  have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht, Nat.cast_one]
  have hexp : Real.exp (-((t - 1 : ℕ) : ℝ) * minSeparabilityGap P g ^ 2 / 2) =
      Real.exp c * Real.exp (-c * (t : ℝ)) := by
    dsimp only [c]; rw [hsub, ← Real.exp_add]; congr 1; ring
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (onlineMeasure_predictedClassAtRound_ne_le hg hsep θ ht).trans_eq (by rw [hexp, mul_assoc])

/-- Repaired exponential misidentification decay `O(exp(-c t))` for some `c > 0`. -/
theorem isBigO_predictedClassAtRound_ne (hg : Measurable g) (hsep : IsSeparableClassifier P g)
    (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    ∃ c > (0 : ℝ),
      (fun t : ℕ ↦ (onlineMeasure P θ).real {X | predictedClassAtRound g X t ≠ θ}) =O[atTop]
        (fun t : ℕ ↦ Real.exp (-c * (t : ℝ))) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine ⟨1, zero_lt_one, isBigO_iff.mpr ⟨0, Eventually.of_forall fun t ↦ ?_⟩⟩
    rw [setOf_predictedClassAtRound_ne_eq_empty_of_zero, measureReal_empty]; simp
  · exact ⟨minSeparabilityGap P g ^ 2 / 2,
      isBigO_predictedClassAtRound_ne_minSeparabilityGap hL hg hsep θ⟩

/-- Exponential misidentification decay `O(exp(-c k))` for `empiricalArgmax`. -/
theorem isBigO_empiricalArgmax_ne (hg : Measurable g) (hsep : IsSeparableClassifier P g)
    (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    ∃ c > (0 : ℝ),
      (fun k : ℕ ↦ (onlineMeasure P θ).real {X | empiricalArgmax g X k ≠ θ}) =O[atTop]
        (fun k : ℕ ↦ Real.exp (-c * (k : ℝ))) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine ⟨1, zero_lt_one, isBigO_iff.mpr ⟨0, Eventually.of_forall fun k ↦ ?_⟩⟩
    rw [setOf_empiricalArgmax_ne_eq_empty_of_zero, measureReal_empty]; simp
  · let c := minSeparabilityGap P g ^ 2 / 2
    have hmin_pos := (isSeparableClassifier_iff_minSeparabilityGap_pos hL P g).mp hsep
    refine ⟨c, half_pos (sq_pos_of_pos hmin_pos),
      isBigO_iff.mpr ⟨(L : ℝ), eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩⟩
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (onlineMeasure_empiricalArgmax_ne_le hg hsep θ hk).trans_eq ?_
    dsimp only [c]; congr 2; ring

private lemma predictedClassAtRound_term_le_geom (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)]
    {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    (onlineMeasure P θ).real {X | predictedClassAtRound g X (K + n) ≠ θ} ≤
      (L : ℝ) * Real.exp (-((K - 1 : ℕ) : ℝ) * (minSeparabilityGap P g ^ 2 / 2)) *
        Real.exp (-(minSeparabilityGap P g ^ 2 / 2)) ^ n := by
  have hle := onlineMeasure_predictedClassAtRound_ne_le hg hsep θ (t := K + n) (by omega)
  have hsub : ((K + n - 1 : ℕ) : ℝ) = ((K - 1 : ℕ) : ℝ) + (n : ℝ) := by
    rw [show K + n - 1 = (K - 1) + n by omega, Nat.cast_add]
  refine hle.trans_eq ?_; rw [hsub, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma summable_onlineMeasure_real_predictedClassAtRound_ne_from (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)]
    {K : ℕ} (hK : 1 ≤ K) :
    Summable (fun n : ℕ ↦
      (onlineMeasure P θ).real {X | predictedClassAtRound g X (K + n) ≠ θ}) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp_rw [setOf_predictedClassAtRound_ne_eq_empty_of_zero, measureReal_empty]
    exact summable_zero
  · have hmin_pos := (isSeparableClassifier_iff_minSeparabilityGap_pos hL P g).mp hsep
    have hr1 : Real.exp (-(minSeparabilityGap P g ^ 2 / 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos (sq_pos_of_pos hmin_pos)))
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (predictedClassAtRound_term_le_geom hg hsep θ hK)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left _)

/-- Real summability of round-wise misidentification probabilities for all `L : ℕ`. -/
theorem summable_onlineMeasure_real_predictedClassAtRound_ne (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    Summable (fun t : ℕ ↦ (onlineMeasure P θ).real {X | predictedClassAtRound g X t ≠ θ}) := by
  rw [← summable_nat_add_iff 1]
  simpa [Nat.add_comm] using
    summable_onlineMeasure_real_predictedClassAtRound_ne_from hg hsep θ le_rfl

private lemma tsum_measure_ne_top_of_summable_real {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : ℕ → Set Ω}
    (hsum : Summable (fun n ↦ μ.real (s n))) : ∑' n : ℕ, μ (s n) ≠ ⊤ := by
  have heq (n : ℕ) : μ (s n) = ENNReal.ofReal (μ.real (s n)) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
  exact ENNReal.ofReal_ne_top

/-- `ℝ≥0∞`-finiteness of the total misidentification measure series for `predictedClassAtRound`. -/
theorem summable_measure_predictedClassAtRound_ne (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    ∑' t : ℕ, onlineMeasure P θ {X | predictedClassAtRound g X t ≠ θ} ≠ ⊤ :=
  tsum_measure_ne_top_of_summable_real (summable_onlineMeasure_real_predictedClassAtRound_ne
    hg hsep θ)

/-- `ℝ≥0∞`-finiteness of the total misidentification measure series for `empiricalArgmax`. -/
theorem summable_measure_empiricalArgmax_ne (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    ∑' k : ℕ, onlineMeasure P θ {X | empiricalArgmax g X k ≠ θ} ≠ ⊤ :=
  tsum_measure_ne_top_of_summable_real <| (summable_nat_add_iff 1).mpr
    (summable_onlineMeasure_real_predictedClassAtRound_ne hg hsep θ)

/-- Non-asymptotic geometric tail-sum bound on misidentification probabilities from `K ≥ 1`. -/
theorem tsum_onlineMeasure_predictedClassAtRound_ne_from_le (hL : 1 ≤ L) (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)]
    {K : ℕ} (hK : 1 ≤ K) :
    (∑' n : ℕ, (onlineMeasure P θ).real {X | predictedClassAtRound g X (K + n) ≠ θ}) ≤
      (L : ℝ) * Real.exp (-((K - 1 : ℕ) : ℝ) * minSeparabilityGap P g ^ 2 / 2) /
        (1 - Real.exp (-minSeparabilityGap P g ^ 2 / 2)) := by
  let c := minSeparabilityGap P g ^ 2 / 2
  let r := Real.exp (-c)
  have hmin_pos := (isSeparableClassifier_iff_minSeparabilityGap_pos hL P g).mp hsep
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos (sq_pos_of_pos hmin_pos)))
  have hf := summable_onlineMeasure_real_predictedClassAtRound_ne_from hg hsep θ hK
  have hg_sum := (summable_geometric_of_lt_one hr0 hr1).mul_left
    ((L : ℝ) * Real.exp (-((K - 1 : ℕ) : ℝ) * c))
  calc (∑' n : ℕ, (onlineMeasure P θ).real {X | predictedClassAtRound g X (K + n) ≠ θ})
      ≤ ∑' n : ℕ, (L : ℝ) * Real.exp (-((K - 1 : ℕ) : ℝ) * c) * r ^ n :=
        Summable.tsum_le_tsum (predictedClassAtRound_term_le_geom hg hsep θ hK) hf hg_sum
    _ = (L : ℝ) * Real.exp (-((K - 1 : ℕ) : ℝ) * c) * (1 - r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ = (L : ℝ) * Real.exp (-((K - 1 : ℕ) : ℝ) * minSeparabilityGap P g ^ 2 / 2) /
          (1 - Real.exp (-minSeparabilityGap P g ^ 2 / 2)) := by
        dsimp only [c, r]; rw [← div_eq_mul_inv]; ring_nf

/-- Union bound on the probability of any misidentification at or after round `K ≥ 1`. -/
theorem onlineMeasure_exists_ge_predictedClassAtRound_ne_le_tsum (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)]
    {K : ℕ} (hK : 1 ≤ K) :
    (onlineMeasure P θ).real {X | ∃ n ≥ K, predictedClassAtRound g X n ≠ θ} ≤
      ∑' n : ℕ, (onlineMeasure P θ).real {X | predictedClassAtRound g X (K + n) ≠ θ} := by
  let s : ℕ → Set (ℕ → 𝒳) := fun n ↦ {X | predictedClassAtRound g X (K + n) ≠ θ}
  have hsub : {X | ∃ n ≥ K, predictedClassAtRound g X n ≠ θ} ⊆ ⋃ n : ℕ, s n := fun X ⟨n, hn, hne⟩ ↦
    mem_iUnion.mpr ⟨n - K, by
      change X ∈ {X' | predictedClassAtRound g X' (K + (n - K)) ≠ θ}
      rwa [mem_ofPred_eq, Nat.add_sub_cancel' hn]⟩
  have hsum := summable_onlineMeasure_real_predictedClassAtRound_ne_from hg hsep θ hK
  have heq (n : ℕ) : onlineMeasure P θ (s n) = ENNReal.ofReal ((onlineMeasure P θ).real (s n)) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have h_enn : onlineMeasure P θ {X | ∃ n ≥ K, predictedClassAtRound g X n ≠ θ} ≤
      ENNReal.ofReal (∑' n : ℕ, (onlineMeasure P θ).real (s n)) :=
    (measure_mono hsub).trans <| (measure_iUnion_le s).trans_eq <|
      (tsum_congr heq).trans
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum).symm
  rw [measureReal_def, ← ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn

/-- The tail series `∑' n, (onlineMeasure P θ).real {X | predictedClassAtRound g X (K + n) ≠ θ}`
converges to `0` as `K → ∞`. -/
theorem tendsto_tsum_onlineMeasure_predictedClassAtRound_ne_from_atTop_zero (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    Tendsto (fun K : ℕ ↦
      ∑' n : ℕ, (onlineMeasure P θ).real {X | predictedClassAtRound g X (K + n) ≠ θ})
      atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp_rw [setOf_predictedClassAtRound_ne_eq_empty_of_zero, measureReal_empty, tsum_zero]
    exact tendsto_const_nhds
  · let c := minSeparabilityGap P g ^ 2 / 2
    have hc_pos : 0 < c :=
      half_pos (sq_pos_of_pos ((isSeparableClassifier_iff_minSeparabilityGap_pos hL P g).mp hsep))
    have hr1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos)
    have hexp : Tendsto (fun m : ℕ ↦ Real.exp (-(m : ℝ) * c)) atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c)).le hr1
      refine hpow.congr fun m ↦ ?_
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hshift : Tendsto (fun K : ℕ ↦ Real.exp (-((K - 1 : ℕ) : ℝ) * c)) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]; exact hexp
    have hbound : Tendsto (fun K : ℕ ↦
        (L : ℝ) * Real.exp (-((K - 1 : ℕ) : ℝ) * c) / (1 - Real.exp (-c))) atTop (𝓝 0) := by
      simpa using (hshift.const_mul (L : ℝ)).div_const (1 - Real.exp (-c))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ measureReal_nonneg)
      (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
    refine (tsum_onlineMeasure_predictedClassAtRound_ne_from_le hL hg hsep θ hK).trans_eq ?_
    dsimp only [c]; ring_nf
end ExponentialRateAndTailSum

/-! ### Borel–Cantelli almost-sure identification -/

section BorelCantelliIdentification
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
  {P : Fin (L + 1) → Measure 𝒳} {g : 𝒳 → Fin (L + 1)}

private lemma measureReal_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : ∀ᵐ ω ∂μ, ω ∈ s) : μ.real s = 1 := by
  have h0 : μ sᶜ = 0 := ae_iff.mp hs
  have h1 : (1 : ℝ≥0∞) ≤ μ s := by
    calc (1 : ℝ≥0∞) = μ (s ∪ sᶜ) := by rw [union_compl_self, measure_univ]
      _ ≤ μ s + μ sᶜ := measure_union_le s sᶜ
      _ = μ s := by rw [h0, add_zero]
  have heq : μ s = 1 := le_antisymm ((measure_mono (subset_univ s)).trans_eq measure_univ) h1
  simp [measureReal_def, heq]

/-- Misidentification of `predictedClassAtRound` infinitely often has measure zero. -/
theorem onlineMeasure_frequently_predictedClassAtRound_ne_eq_zero (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    onlineMeasure P θ {X | ∃ᶠ t in atTop, predictedClassAtRound g X t ≠ θ} = 0 :=
  measure_setOfPred_frequently_eq_zero (summable_measure_predictedClassAtRound_ne hg hsep θ)

/-- Equivalent `limsup` formulation of Borel–Cantelli for `predictedClassAtRound`. -/
theorem onlineMeasure_limsup_predictedClassAtRound_ne_eq_zero (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    onlineMeasure P θ (limsup (fun t : ℕ ↦ {X | predictedClassAtRound g X t ≠ θ}) atTop) = 0 :=
  measure_limsup_atTop_eq_zero (summable_measure_predictedClassAtRound_ne hg hsep θ)

/-- Under `onlineMeasure P θ`, `predictedClassAtRound g X t = θ` eventually almost surely. -/
theorem ae_eventually_predictedClassAtRound_eq (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    ∀ᵐ X ∂(onlineMeasure P θ), ∀ᶠ t in atTop, predictedClassAtRound g X t = θ := by
  rw [ae_iff]; simpa only [Filter.not_eventually] using
    onlineMeasure_frequently_predictedClassAtRound_ne_eq_zero hg hsep θ

/-- With probability `1`, there exists `T : ℕ` after which `predictedClassAtRound g X t = θ`. -/
theorem onlineMeasure_eventually_predictedClassAtRound_eq_one (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    (onlineMeasure P θ).real {X | ∃ T : ℕ, ∀ t ≥ T, predictedClassAtRound g X t = θ} = 1 :=
  measureReal_eq_one_of_ae <|
    (ae_eventually_predictedClassAtRound_eq hg hsep θ).mono fun _ ↦ eventually_atTop.mp

/-- Almost-sure convergence `predictedClassAtRound g X t → θ` under `onlineMeasure P θ`. -/
theorem ae_tendsto_predictedClassAtRound (hg : Measurable g) (hsep : IsSeparableClassifier P g)
    (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    ∀ᵐ X ∂(onlineMeasure P θ), Tendsto (fun t ↦ predictedClassAtRound g X t) atTop (𝓝 θ) :=
  (ae_eventually_predictedClassAtRound_eq hg hsep θ).mono fun _ hX ↦
    tendsto_const_nhds.congr' (EventuallyEq.symm hX)

/-- Misidentification of `empiricalArgmax` infinitely often has measure zero. -/
theorem onlineMeasure_frequently_empiricalArgmax_ne_eq_zero (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    onlineMeasure P θ {X | ∃ᶠ k in atTop, empiricalArgmax g X k ≠ θ} = 0 :=
  measure_setOfPred_frequently_eq_zero (summable_measure_empiricalArgmax_ne hg hsep θ)

/-- Under `onlineMeasure P θ`, `empiricalArgmax g X k = θ` eventually almost surely. -/
theorem ae_eventually_empiricalArgmax_eq (hg : Measurable g) (hsep : IsSeparableClassifier P g)
    (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    ∀ᵐ X ∂(onlineMeasure P θ), ∀ᶠ k in atTop, empiricalArgmax g X k = θ := by
  rw [ae_iff]; simpa only [Filter.not_eventually] using
    onlineMeasure_frequently_empiricalArgmax_ne_eq_zero hg hsep θ

/-- With probability `1`, there exists `K : ℕ` after which `empiricalArgmax g X k = θ`. -/
theorem onlineMeasure_eventually_empiricalArgmax_eq_one (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    (onlineMeasure P θ).real {X | ∃ K : ℕ, ∀ k ≥ K, empiricalArgmax g X k = θ} = 1 :=
  measureReal_eq_one_of_ae <|
    (ae_eventually_empiricalArgmax_eq hg hsep θ).mono fun _ ↦ eventually_atTop.mp

/-- Almost-sure convergence `empiricalArgmax g X k → θ` as `k → ∞` under `onlineMeasure P θ`. -/
theorem ae_tendsto_empiricalArgmax (hg : Measurable g) (hsep : IsSeparableClassifier P g)
    (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    ∀ᵐ X ∂(onlineMeasure P θ), Tendsto (fun k ↦ empiricalArgmax g X k) atTop (𝓝 θ) :=
  (ae_eventually_empiricalArgmax_eq hg hsep θ).mono fun _ hX ↦
    tendsto_const_nhds.congr' (EventuallyEq.symm hX)
end BorelCantelliIdentification

end Papers.arxiv_2603_20135
