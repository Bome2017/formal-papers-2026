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

public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2603_20135.BettingDefs

import PaperLib.Statistics.CoinBetting.MixtureMartingale
import PaperLib.Statistics.Sequential.ConfidenceSequence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Ville's Inequality, Online Null Supermartingales, E-Processes, and Wealth Bounds
Null-hypothesis supermartingale and e-process guarantees, Ville maximal inequalities, online
conditional expectations and sub-Gaussian MGF bounds, discretized grid and two-classifier wealth
mixtures, and pointwise/moment wealth bounds under standard Lean axioms for Chia-Yu Hsu and
Shubhanshu Shekhar, *Classifier-Based Nonparametric Sequential Hypothesis Testing*
(`arXiv:2603.20135v1`).
## Main declarations
* Fact A.1 & Ville calibration: `measureReal_exists_one_div_le_le_mul_integral`,
  `measureReal_exists_one_div_le_le_div`, `measureReal_wealthStoppingTime_lt_top_le`.
* Online stream & conditional MGF: `iIndepFun_onlineStream`, `indep_onlineFiltration_coord`,
  `condExp_classifierBetPayoff_onlineFiltration`, `hasSubgaussianMGF_sum_payoffMartingaleDiff`.
* Null e-processes & mixtures: `isTestSupermartingale_classifierWealthProcess`,
  `isEProcess_classifierWealthProcess`, `classifierStoppingTime_null_le`,
  `isEProcess_gridWealthProcess`, `gridStoppingTime_null_le`,
  `twoClassifierMixtureWealth_const_null_le`.
* Wealth bounds: `one_div_add_one_mul_fixedBetWealth_le_classifierWealthProcess`,
  `classifierWealthProcess_pos`, `classifierWealthProcess_le_two_pow`,
  `integral_classifierWealthProcess_le_two_pow`,
  `measureReal_one_div_le_classifierWealthProcess_le`.

## Source correspondence

* Appendix A, Fact A.1:
  `measureReal_exists_one_div_le_le_mul_integral`, `measureReal_exists_one_div_le_le_div`,
  `measureReal_wealthStoppingTime_lt_top_le`.
* Section 3.1.1 (`\label{subsubsec:proposed-stopping-rule}`, Remark 3.1), Section 5.4, Appendix
  B, and Appendix C: `isTestSupermartingale_classifierWealthProcess`,
  `isEProcess_classifierWealthProcess`, `classifierStoppingTime_null_le`,
  `isEProcess_gridWealthProcess`, `gridStoppingTime_null_le`,
  `twoClassifierMixtureWealth_const_null_le`,
  `one_div_add_one_mul_fixedBetWealth_le_classifierWealthProcess`,
  `integral_classifierWealthProcess_le_two_pow`,
  `measureReal_one_div_le_classifierWealthProcess_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_20135

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Ville's maximal inequalities and first-crossing calibration -/

section VilleBounds
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
/-- Sharp reciprocal Ville maximal inequality: for any nonnegative supermartingale `W` on a finite
measure space and any `0 < α`, `μ.real {ω | ∃ n : ℕ, 1 / α ≤ W n ω} ≤ α * ∫ ω, W 0 ω ∂μ`. -/
theorem measureReal_exists_one_div_le_le_mul_integral [IsFiniteMeasure μ] {W : ℕ → Ω → ℝ} (hW :
    Supermartingale W ℱ μ) (hnn : ∀ n, 0 ≤ᵐ[μ] W n) {α : ℝ} (hα : 0 < α) : μ.real {ω | ∃ n : ℕ, 1 /
    α ≤ W n ω} ≤ α * ∫ ω, W 0 ω ∂μ := (hW.measureReal_exists_ge_le_div hnn (one_div_pos.mpr
    hα)).trans_eq (by field_simp)
/-- Divided-by-`α` Ville corollary for `α ∈ Set.Ioo 0 1`: since `0 ≤ ∫ ω, W 0 ω ∂μ` and `α ≤ 1 / α`
on `(0, 1)`, `μ.real {ω | ∃ n : ℕ, 1 / α ≤ W n ω} ≤ (∫ ω, W 0 ω ∂μ) / α`. -/
theorem measureReal_exists_one_div_le_le_div [IsFiniteMeasure μ] {W : ℕ → Ω → ℝ} (hW :
    Supermartingale W ℱ μ) (hnn : ∀ n, 0 ≤ᵐ[μ] W n) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : μ.real {ω | ∃
    n : ℕ, 1 / α ≤ W n ω} ≤ (∫ ω, W 0 ω ∂μ) / α := by
  have hc0 : 0 ≤ ∫ ω, W 0 ω ∂μ := integral_nonneg_of_ae (hnn 0)
  have hα_le : α ≤ 1 / α := (le_div_iff₀ hα.1).mpr (by nlinarith [hα.1, hα.2])
  exact (measureReal_exists_one_div_le_le_mul_integral hW hnn hα.1).trans
    ((mul_le_mul_of_nonneg_right hα_le hc0).trans_eq (one_div_mul_eq_div _ _))
/-- Finite-time stopping probability bound `≤ α * ∫ ω, W 0 ω ∂μ` for `wealthStoppingTime W α`. -/
theorem measureReal_wealthStoppingTime_lt_top_le_mul_integral [IsFiniteMeasure μ] {W : ℕ → Ω → ℝ}
    (hW : Supermartingale W ℱ μ) (hnn : ∀ n, 0 ≤ᵐ[μ] W n) {α : ℝ} (hα : 0 < α) : μ.real {ω |
    wealthStoppingTime W α ω < ⊤} ≤ α * ∫ ω, W 0 ω ∂μ := by
  have hsub : {ω | wealthStoppingTime W α ω < ⊤} ⊆ {ω | ∃ n : ℕ, 1 / α ≤ W n ω} := fun ω hω ↦ by
    obtain ⟨n, _, hn⟩ := (wealthStoppingTime_lt_top_iff W α ω).mp hω; exact ⟨n, hn⟩
  exact (measureReal_mono hsub).trans (measureReal_exists_one_div_le_le_mul_integral hW hnn hα)
/-- Level-`α` stopping bound `μ.real {ω | wealthStoppingTime W α ω < ⊤} ≤ α` when `∫ ω, W 0 ω ∂μ ≤
1`. -/
theorem measureReal_wealthStoppingTime_lt_top_le [IsFiniteMeasure μ] {W : ℕ → Ω → ℝ} (hW :
    Supermartingale W ℱ μ) (hnn : ∀ n, 0 ≤ᵐ[μ] W n) (hinit : ∫ ω, W 0 ω ∂μ ≤ 1) {α : ℝ} (hα : 0 <
    α) : μ.real {ω | wealthStoppingTime W α ω < ⊤} ≤ α := by
  have hsub : {ω | wealthStoppingTime W α ω < ⊤} ⊆ {ω | ∃ n : ℕ, 1 / α ≤ W n ω} := fun ω hω ↦ by
    obtain ⟨n, _, hn⟩ := (wealthStoppingTime_lt_top_iff W α ω).mp hω; exact ⟨n, hn⟩
  exact (measureReal_mono hsub).trans (hW.measureReal_exists_one_div_le_le hnn hinit hα)
/-- Any e-process `E` has level-`α` first-crossing probability at most `α` for every `0 < α`. -/
theorem measureReal_wealthStoppingTime_lt_top_le_of_isEProcess {E : ℕ → Ω → ℝ} (hE : IsEProcess E ℱ
    μ) {α : ℝ} (hα : 0 < α) : μ.real {ω | wealthStoppingTime E α ω < ⊤} ≤ α := by
  have hsub : {ω | wealthStoppingTime E α ω < ⊤} ⊆ {ω | ∃ n : ℕ, 1 / α ≤ E n ω} := fun ω hω ↦ by
    obtain ⟨n, _, hn⟩ := (wealthStoppingTime_lt_top_iff E α ω).mp hω; exact ⟨n, hn⟩
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hE.measure_exists_one_div_le hα)
  exact (measureReal_mono hsub hfin).trans (hE.measureReal_exists_one_div_le hα)
end VilleBounds

/-! ### Online i.i.d. coordinate laws, step conditional expectations, and sub-Gaussian MGF -/

section OnlineConditionalExpectation
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
/-- Coordinate evaluation `X ↦ X k` is measure-preserving from `onlineMeasure P θ` to `P θ`. -/
theorem measurePreserving_onlineStream_eval (P : Fin (L + 1) → Measure 𝒳) (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] (k : ℕ) : MeasurePreserving (fun X : ℕ → 𝒳 ↦ X k) (onlineMeasure P
    θ) (P θ) := by
  rw [onlineMeasure_def]; exact measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ P θ) k
/-- At every step `k`, `{X | g (X k) = m}` has real `onlineMeasure P θ`-mass `confusionProb`. -/
theorem onlineMeasure_real_eq_confusionProb (P : Fin (L + 1) → Measure 𝒳) {g : 𝒳 → Fin (L + 1)} (hg
    : Measurable g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] (k : ℕ) (m : Fin (L + 1)) :
    (onlineMeasure P θ).real {X : ℕ → 𝒳 | g (X k) = m} = confusionProb P g θ m := by
  have hmp := measurePreserving_onlineStream_eval P θ k
  have hm : MeasurableSet {x : 𝒳 | g x = m} := hg (measurableSet_singleton m)
  rw [confusionProb_def, measureReal_def, measureReal_def, show {X : ℕ → 𝒳 | g (X k) = m} = (fun X
    : ℕ → 𝒳 ↦ X k) ⁻¹' {x | g x = m} from rfl, hmp.measure_preimage hm.nullMeasurableSet]
/-- Expectation of the step-`k` class-`m` indicator under `onlineMeasure P θ`. -/
theorem integral_indicator_onlineStream_eq_confusionProb (P : Fin (L + 1) → Measure 𝒳) {g : 𝒳 → Fin
    (L + 1)} (hg : Measurable g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] (k : ℕ) (m : Fin (L
    + 1)) : ∫ X, (if g (X k) = m then (1 : ℝ) else 0) ∂(onlineMeasure P θ) = confusionProb P g θ m
    := by
  have hm : MeasurableSet {X : ℕ → 𝒳 | g (X k) = m} := (hg.comp (measurable_pi_apply k))
    (measurableSet_singleton m)
  have heq : (fun X : ℕ → 𝒳 ↦ if g (X k) = m then (1 : ℝ) else 0) = {X : ℕ → 𝒳 | g (X k) =
    m}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext X; by_cases h : g (X k) = m <;> simp [h]
  rw [heq, integral_indicator_const _ hm, smul_eq_mul, mul_one, onlineMeasure_real_eq_confusionProb
    P hg θ k m]
/-- Coordinates `(fun k (X : ℕ → 𝒳) ↦ X k)` are mutually independent under `onlineMeasure P θ`. -/
theorem iIndepFun_onlineStream (P : Fin (L + 1) → Measure 𝒳) (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] : iIndepFun (fun k (X : ℕ → 𝒳) ↦ X k) (onlineMeasure P θ) := by
  rw [onlineMeasure_def]; exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ P θ) fun _ ↦ measurable_id
/-- Projected labels `(fun k (X : ℕ → 𝒳) ↦ g (X k))` are mutually independent under `onlineMeasure
P θ`. -/
theorem iIndepFun_classifierStream (P : Fin (L + 1) → Measure 𝒳) {g : 𝒳 → Fin (L + 1)} (hg :
    Measurable g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] : iIndepFun (fun k (X : ℕ → 𝒳) ↦ g
    (X k)) (onlineMeasure P θ) := (iIndepFun_onlineStream P θ).comp (fun _ ↦ g) (fun _ ↦ hg)
/-- Coordinate `X n` is independent of `onlineFiltration 𝒳 n` under `onlineMeasure P θ`. -/
theorem indep_onlineFiltration_coord (P : Fin (L + 1) → Measure 𝒳) (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] (n : ℕ) : Indep (onlineFiltration 𝒳 n) (MeasurableSpace.comap (fun
    X : ℕ → 𝒳 ↦ X n) inferInstance) (onlineMeasure P θ) := by
  rw [onlineFiltration_def]
  exact (iIndepFun_onlineStream P θ).indep_prefixFiltration (fun k ↦ measurable_pi_apply k) n
/-- Coordinate `X n` is independent of `classifierFiltration g hg n` under `onlineMeasure P θ`. -/
theorem indep_classifierFiltration_coord (P : Fin (L + 1) → Measure 𝒳) {g : 𝒳 → Fin (L + 1)} (hg :
    Measurable g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] (n : ℕ) : Indep
    (classifierFiltration g hg n) (MeasurableSpace.comap (fun X : ℕ → 𝒳 ↦ X n) inferInstance)
    (onlineMeasure P θ) := indep_of_indep_of_le_left (indep_onlineFiltration_coord P θ n)
    (classifierFiltration_le_onlineFiltration g hg n)
/-- Any real function of `empiricalArgmax g · n` is `classifierFiltration g hg n`-measurable. -/
theorem stronglyMeasurable_comp_empiricalArgmax {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (n : ℕ)
    (f : Fin (L + 1) → ℝ) : StronglyMeasurable[classifierFiltration g hg n] (fun X : ℕ → 𝒳 ↦ f
    (empiricalArgmax g X n)) := by
  simp_rw [empiricalArgmax_def]
  exact stronglyMeasurable_classifierFiltration_of_prefix
    (F := fun Z ↦ f (empiricalLabelArgmax Z n)) hg fun _ _ h ↦ by rw [empiricalLabelArgmax_congr h]
/-- `classifierBetPayoff g · s` is strongly measurable with respect to `classifierFiltration` at `s
+ 1`. -/
theorem stronglyMeasurable_classifierBetPayoff {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (s : ℕ) :
    StronglyMeasurable[classifierFiltration g hg (s + 1)] (fun X : ℕ → 𝒳 ↦ classifierBetPayoff g X
    s) := by
  simp_rw [classifierBetPayoff_def]
  exact stronglyMeasurable_classifierFiltration_of_prefix (F := fun Z ↦ labelBetPayoff Z s) hg fun
    _ _ h ↦ labelBetPayoff_congr fun i hi ↦ h i (Nat.lt_succ_of_le hi)
private lemma condExp_classifierBetPayoff_of_filtration (P : Fin (L + 1) → Measure 𝒳) {g : 𝒳 → Fin
    (L + 1)} (hg : Measurable g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] {ℱ : Filtration ℕ
    (inferInstance : MeasurableSpace (ℕ → 𝒳))} (hℱ_ge : classifierFiltration g hg ≤ ℱ) (hind : ∀ n,
    Indep (ℱ n) (MeasurableSpace.comap (fun X : ℕ → 𝒳 ↦ X n) inferInstance) (onlineMeasure P θ)) (n
    : ℕ) : (onlineMeasure P θ)[fun X ↦ classifierBetPayoff g X n | ℱ n] =ᵐ[onlineMeasure P θ] fun X
    ↦ -confusionLabelNullDiff P g θ (empiricalArgmax g X n) := by
  let μ := onlineMeasure P θ
  let indCoord (m : Fin (L + 1)) : (ℕ → 𝒳) → ℝ := fun X ↦ if g (X n) = m then 1 else 0
  let indSel (m : Fin (L + 1)) : (ℕ → 𝒳) → ℝ := fun X ↦ if empiricalArgmax g X n = m then 1 else 0
  have hC_sm (m : Fin (L + 1)) : StronglyMeasurable[MeasurableSpace.comap (fun X : ℕ → 𝒳 ↦ X n)
    inferInstance] (indCoord m) := (Measurable.ite (hg (measurableSet_singleton m))
    measurable_const measurable_const).stronglyMeasurable.comp_measurable (comap_measurable _)
  have hC_int (m : Fin (L + 1)) : Integrable (indCoord m) μ :=
    Integrable.of_bound ((hC_sm m).mono (measurable_pi_apply n).comap_le).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by
        dsimp [indCoord]; split_ifs <;> norm_num)
  have hC_ce (m : Fin (L + 1)) : μ[indCoord m | ℱ n] =ᵐ[μ] fun _ ↦ confusionProb P g θ m :=
    (condExp_indep_eq (measurable_pi_apply n).comap_le (ℱ.le n) (hC_sm m) (hind n).symm).trans
    (Eventually.of_forall fun _ ↦ integral_indicator_onlineStream_eq_confusionProb P hg θ n m)
  have hS_sm (m : Fin (L + 1)) : StronglyMeasurable[ℱ n] (indSel m) :=
    (stronglyMeasurable_comp_empiricalArgmax hg n (fun j ↦ if j = m then 1 else 0)).mono (hℱ_ge n)
  have hSC_int (m : Fin (L + 1)) : Integrable (indSel m * indCoord m) μ := Integrable.of_bound
    (((hS_sm m).mono (ℱ.le n)).aestronglyMeasurable.mul
      (hC_int m).aestronglyMeasurable) 1 (Eventually.of_forall fun _ ↦ by
        simp only [Pi.mul_apply, indSel, indCoord]; split_ifs <;> norm_num)
  have hterm (m : Fin (L + 1)) : μ[indSel m * indCoord m | ℱ n] =ᵐ[μ] fun X ↦ indSel m X *
    confusionProb P g θ m := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hS_sm m) (hSC_int m) (hC_int m),
      hC_ce m] with X h1 h2; rw [h1, Pi.mul_apply, h2]
  have hsum_eq : (fun X ↦ if g (X n) = empiricalArgmax g X n then (1 : ℝ) else 0) = ∑ m ∈
    (Finset.univ : Finset (Fin (L + 1))), indSel m * indCoord m := by
    ext X; simp only [Finset.sum_apply, Pi.mul_apply, indSel, indCoord]
    rw [Finset.sum_eq_single (empiricalArgmax g X n) (fun m _ hm ↦ by simp [hm.symm]) (fun h ↦
      False.elim (h (Finset.mem_univ _)))]; simp
  have hsum_ce : μ[fun X ↦ if g (X n) = empiricalArgmax g X n then (1 : ℝ) else 0 | ℱ n] =ᵐ[μ] fun
    X ↦ confusionProb P g θ (empiricalArgmax g X n) := by
    rw [hsum_eq]; refine (condExp_finsetSum (fun m _ ↦ hSC_int m) (ℱ n)).trans ?_
    filter_upwards [ae_all_iff.mpr hterm] with X hX
    simp only [Finset.sum_apply, hX, indSel]
    rw [Finset.sum_eq_single (empiricalArgmax g X n) (fun m _ hm ↦ by simp [hm.symm]) (fun h ↦
      False.elim (h (Finset.mem_univ _)))]; simp
  have hpay_eq : (fun X ↦ classifierBetPayoff g X n) = indCoord 0 - fun X ↦ if g (X n) =
    empiricalArgmax g X n then (1 : ℝ) else 0 := by
    ext X; simp only [Pi.sub_apply, classifierBetPayoff_def, labelBetPayoff_def,
      empiricalArgmax_def, indCoord]; congr 1
  have hsel_int : Integrable (fun X ↦ if g (X n) = empiricalArgmax g X n then (1 : ℝ) else 0) μ :=
    by
    rw [show (fun X ↦ if g (X n) = empiricalArgmax g X n then (1 : ℝ) else 0) = fun X ↦ ∑ m : Fin
      (L + 1), (indSel m * indCoord m) X by rw [hsum_eq]; ext; simp]
    exact integrable_finsetSum _ fun m _ ↦ hSC_int m
  rw [hpay_eq]
  filter_upwards [condExp_sub (hC_int 0) hsel_int (ℱ n), hC_ce 0, hsum_ce] with X h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, confusionLabelNullDiff_def]; ring
/-- Conditional expectation of `classifierBetPayoff g · n` given `classifierFiltration g hg n`. -/
theorem condExp_classifierBetPayoff_classifierFiltration (P : Fin (L + 1) → Measure 𝒳) {g : 𝒳 → Fin
    (L + 1)} (hg : Measurable g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] (n : ℕ) :
    (onlineMeasure P θ)[fun X ↦ classifierBetPayoff g X n | classifierFiltration g hg n]
    =ᵐ[onlineMeasure P θ] fun X ↦ -confusionLabelNullDiff P g θ (empiricalArgmax g X n) :=
    condExp_classifierBetPayoff_of_filtration P hg θ le_rfl (indep_classifierFiltration_coord P hg
    θ) n
/-- Conditional expectation of `classifierBetPayoff g · n` given `onlineFiltration 𝒳 n`. -/
theorem condExp_classifierBetPayoff_onlineFiltration (P : Fin (L + 1) → Measure 𝒳) {g : 𝒳 → Fin (L
    + 1)} (hg : Measurable g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] (n : ℕ) :
    (onlineMeasure P θ)[fun X ↦ classifierBetPayoff g X n | onlineFiltration 𝒳 n] =ᵐ[onlineMeasure
    P θ] fun X ↦ -confusionLabelNullDiff P g θ (empiricalArgmax g X n) :=
    condExp_classifierBetPayoff_of_filtration P hg θ (classifierFiltration_le_onlineFiltration g
    hg) (indep_onlineFiltration_coord P θ) n
/-- Centered partial sums of `classifierBetPayoff` have sub-Gaussian parameter `n`. -/
theorem hasSubgaussianMGF_sum_payoffMartingaleDiff (P : Fin (L + 1) → Measure 𝒳) {g : 𝒳 → Fin (L +
    1)} (hg : Measurable g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] (n : ℕ) :
    HasSubgaussianMGF (fun X ↦ ∑ s ∈ Finset.range n, (classifierBetPayoff g X s +
    confusionLabelNullDiff P g θ (empiricalArgmax g X s))) (n : ℝ≥0) (onlineMeasure P θ) := by
  let μ := onlineMeasure P θ; let c := confusionLabelNullDiff P g θ
  let D (s : ℕ) (X : ℕ → 𝒳) : ℝ := classifierBetPayoff g X s + c (empiricalArgmax g X s)
  let S (k : ℕ) (X : ℕ → 𝒳) : ℝ := ∑ s ∈ Finset.range k, D s X
  have hS_sm (k : ℕ) : StronglyMeasurable[onlineFiltration 𝒳 k] (S k) :=
    Finset.stronglyMeasurable_fun_sum (Finset.range k) fun s hs ↦
    (((stronglyMeasurable_classifierBetPayoff hg s).mono ((classifierFiltration g hg).mono
    (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))).add ((stronglyMeasurable_comp_empiricalArgmax hg
    s c).mono ((classifierFiltration g hg).mono (Finset.mem_range.mp hs).le))).mono
    (classifierFiltration_le_onlineFiltration g hg k)
  induction n with
  | zero => simp
  | succ k ih =>
    let Fk := onlineFiltration 𝒳 k
    let ind (m : Fin (L + 1)) (X : ℕ → 𝒳) : ℝ := if g (X k) = m then 1 else 0
    let U (j : Fin (L + 1)) (X : ℕ → 𝒳) : ℝ := (ind 0 X - ind j X) + c j
    have hm_ind (m : Fin (L + 1)) : Measurable (fun x : 𝒳 ↦ if g x = m then (1 : ℝ) else 0) :=
      Measurable.ite (hg (measurableSet_singleton m)) measurable_const measurable_const
    have hU_m (j : Fin (L + 1)) : Measurable[MeasurableSpace.comap (fun X : ℕ → 𝒳 ↦ X k)
      inferInstance] (U j) := (((hm_ind 0).sub (hm_ind j)).add measurable_const).comp
      (comap_measurable _)
    have hU_subG (j : Fin (L + 1)) : HasSubgaussianMGF (U j) 1 μ := by
      have hb : ∀ᵐ X ∂μ, U j X ∈ Set.Icc (-1 + c j) (1 + c j) := Eventually.of_forall fun _ ↦ by
        simp only [U, ind, Set.mem_Icc]; split_ifs <;> constructor <;> linarith
      have hi (m : Fin (L + 1)) : Integrable (ind m) μ :=
        Integrable.of_bound ((hm_ind m).comp (measurable_pi_apply k)).aestronglyMeasurable 1
          (Eventually.of_forall fun _ ↦ by
            dsimp [ind]; split_ifs <;> norm_num)
      have hint0 : ∫ X, U j X ∂μ = 0 := by
        change ∫ X, ((ind 0 - ind j) X + c j) ∂μ = 0
        rw [integral_add ((hi 0).sub (hi j)) (integrable_const _)]; simp only [Pi.sub_apply]
        rw [integral_sub (hi 0) (hi j), integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_indicator_onlineStream_eq_confusionProb P hg θ k 0,
          integral_indicator_onlineStream_eq_confusionProb P hg θ k j]; dsimp [c]
        rw [confusionLabelNullDiff_def]; ring
      have hpar : ((‖(1 + c j) - (-1 + c j)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
        rw [show (1 + c j) - (-1 + c j) = 2 by ring]; ext; push_cast; norm_num
      exact hpar ▸ hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero ((hU_m j).mono
        (measurable_pi_apply k).comap_le le_rfl).aemeasurable hb hint0
    let indSel (j : Fin (L + 1)) (X : ℕ → 𝒳) : ℝ := if empiricalArgmax g X k = j then 1 else 0
    have hindSel_m (j : Fin (L + 1)) : Measurable[Fk] (indSel j) :=
      ((stronglyMeasurable_comp_empiricalArgmax hg k (fun m ↦ if m = j then 1 else 0)).mono
      (classifierFiltration_le_onlineFiltration g hg k)).measurable
    let A (t : ℝ) (j : Fin (L + 1)) (X : ℕ → 𝒳) : ℝ := Real.exp (t * S k X) * indSel j X
    let B (t : ℝ) (j : Fin (L + 1)) (X : ℕ → 𝒳) : ℝ := Real.exp (t * U j X)
    have hA_m (t : ℝ) (j : Fin (L + 1)) : Measurable[Fk] (A t j) := (((hS_sm
      k).measurable.const_mul t).exp).mul (hindSel_m j)
    have hsel_sum (X : ℕ → 𝒳) (f : Fin (L + 1) → ℝ) : ∑ j : Fin (L + 1), indSel j X * f j = f
      (empiricalArgmax g X k) := by
      rw [Finset.sum_eq_single (empiricalArgmax g X k) (fun j _ hj ↦ by simp [indSel, hj.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp [indSel]
    have hdecomp (t : ℝ) (X : ℕ → 𝒳) : Real.exp (t * S (k + 1) X) = ∑ j, A t j X * B t j X := by
      have hDU : D k X = U (empiricalArgmax g X k) X := by
        simp [D, U, ind, classifierBetPayoff_def, labelBetPayoff_def, empiricalArgmax_def]
      rw [show S (k + 1) X = S k X + D k X from Finset.sum_range_succ (fun s ↦ D s X) k, mul_add,
        Real.exp_add, hDU, ← hsel_sum X (fun j ↦ Real.exp (t * U j X)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    have hA_int (t : ℝ) (j : Fin (L + 1)) : Integrable (A t j) μ := (ih.integrable_exp_mul t).mono'
      ((hA_m t j).mono ((onlineFiltration 𝒳).le k) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        simp only [A, indSel, Real.norm_eq_abs]; split_ifs
        · simp only [mul_one, abs_of_pos (Real.exp_pos _)]; exact le_rfl
        · simp [(Real.exp_pos _).le])
    have hterm (t : ℝ) (j : Fin (L + 1)) : Integrable (fun X ↦ A t j X * B t j X) μ ∧ ∫ X, A t j X
      * B t j X ∂μ ≤ Real.exp (t ^ 2 / 2) * ∫ X, A t j X ∂μ := by
      have hindAB : IndepFun (A t j) (B t j) μ := (IndepFun_iff_Indep _ _ μ).mpr
        (indep_of_indep_of_le_left (indep_of_indep_of_le_right (indep_onlineFiltration_coord P θ k)
        (((hU_m j).const_mul t).exp).comap_le) (hA_m t j).comap_le)
      have hB_int : Integrable (B t j) μ := (hU_subG j).integrable_exp_mul t
      refine ⟨hindAB.integrable_mul (hA_int t j) hB_int, ?_⟩
      change ∫ X, (A t j * B t j) X ∂μ ≤ Real.exp (t ^ 2 / 2) * ∫ X, A t j X ∂μ
      rw [hindAB.integral_mul_eq_mul_integral (hA_int t j).aestronglyMeasurable
        hB_int.aestronglyMeasurable, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [mgf, B] using (hU_subG j).mgf_le t)
        (integral_nonneg fun _ ↦ by simp only [A, indSel]; split_ifs <;> positivity)
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · change Integrable (fun X ↦ Real.exp (t * S (k + 1) X)) μ
      simp_rw [hdecomp t]; exact integrable_finsetSum _ fun j _ ↦ (hterm t j).1
    · have hsum_A (X : ℕ → 𝒳) : ∑ j : Fin (L + 1), A t j X = Real.exp (t * S k X) := by
        simpa [A, Finset.mul_sum] using congrArg (Real.exp (t * S k X) * ·) (hsel_sum X fun _ ↦ 1)
      change ∫ X, Real.exp (t * S (k + 1) X) ∂μ ≤ Real.exp (((k + 1 : ℕ) : ℝ≥0) * t ^ 2 / 2)
      simp_rw [hdecomp t]; rw [integral_finsetSum _ fun j _ ↦ (hterm t j).1]
      refine ((Finset.sum_le_sum fun j _ ↦ (hterm t j).2).trans_eq ?_).trans
        ((mul_le_mul_of_nonneg_left (ih.mgf_le t) (Real.exp_pos (t ^ 2 / 2)).le).trans_eq ?_)
      · rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ ↦ hA_int t j]
        simp_rw [hsum_A, mgf]; rfl
      · rw [← Real.exp_add]; push_cast; ring_nf
end OnlineConditionalExpectation

/-! ### Null test supermartingales, e-processes, and level-`α` error control -/

section NullSupermartingale
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
/-- Every separable classifier has `0` as the most likely label under `P 0`. -/
theorem IsSeparableClassifier.confusionProb_zero_le {P : Fin (L + 1) → Measure 𝒳} {g : 𝒳 → Fin (L +
    1)} (hsep : IsSeparableClassifier P g) (m : Fin (L + 1)) : confusionProb P g 0 m ≤
    confusionProb P g 0 0 := by
  rcases eq_or_ne m 0 with rfl | hm <;> [exact le_rfl; exact (hsep 0 m hm).le]
private lemma isTestSupermartingale_fixedBetWealth_of_filtration (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (h0 : ∀ m, confusionProb
    P g 0 m ≤ confusionProb P g 0 0) {ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → 𝒳))}
    (hℱ_ge : classifierFiltration g hg ≤ ℱ) (hind : ∀ n, Indep (ℱ n) (MeasurableSpace.comap (fun X
    : ℕ → 𝒳 ↦ X n) inferInstance) (onlineMeasure P 0)) {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 0)
    : IsTestSupermartingale (fixedBetWealth g lam) ℱ (onlineMeasure P 0) := by
  let Y : ℕ → (ℕ → 𝒳) → ℝ := fun n X ↦ -classifierBetPayoff g X n
  have heq : fixedBetWealth g lam = bettingWealthProcess Y (fun _ _ ↦ -lam) 0 := by
    ext n X; induction n with
    | zero => simp
    | succ n ih => rw [fixedBetWealth_succ, bettingWealthProcess_succ, ih]; simp only [Y]; ring
  rw [heq]
  have hY_meas (n : ℕ) : StronglyMeasurable[ℱ (n + 1)] (Y n) :=
    ((stronglyMeasurable_classifierBetPayoff hg n).mono (hℱ_ge (n + 1))).neg
  have hY_int (n : ℕ) : Integrable (Y n) (onlineMeasure P 0) := Integrable.of_bound ((hY_meas
    n).mono (ℱ.le (n + 1))).aestronglyMeasurable 1
      (Eventually.of_forall fun X ↦ by
        simp only [Y, Real.norm_eq_abs, abs_neg]; exact abs_classifierBetPayoff_le_one g X n)
  have hfac (n : ℕ) : 0 ≤ᵐ[onlineMeasure P 0] fun X ↦ 1 + (-lam) * (Y n X - 0) :=
    Eventually.of_forall fun X ↦ by
      obtain ⟨h1, h2⟩ := classifierBetPayoff_mem_Icc g X n
      simp only [Pi.zero_apply, Y, sub_zero]; nlinarith [hlam.1, hlam.2]
  have hcond (n : ℕ) : (onlineMeasure P 0)[Y n | ℱ n] ≤ᵐ[onlineMeasure P 0] fun _ ↦ (0 : ℝ) := by
    have hce := condExp_classifierBetPayoff_of_filtration P hg 0 hℱ_ge hind n
    rw [show Y n = -fun X ↦ classifierBetPayoff g X n from rfl]
    filter_upwards [condExp_neg (fun X ↦ classifierBetPayoff g X n) (ℱ n), hce] with X hneg hc
    rw [hneg, Pi.neg_apply, hc, neg_neg, confusionLabelNullDiff_def]
    linarith [h0 (empiricalArgmax g X n)]
  exact isTestSupermartingale_bettingWealthProcess hY_meas hY_int
    (fun _ ↦ stronglyMeasurable_const) hfac
    (fun _ ↦ Eventually.of_forall fun _ ↦ by
      simp only [Pi.zero_apply]; linarith [hlam.2]) hcond
/-- For `lam ∈ [-1, 0]` and `∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0`, `fixedBetWealth g
lam` is a test supermartingale on `classifierFiltration g hg`. -/
theorem isTestSupermartingale_fixedBetWealth_classifierFiltration (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (h0 : ∀ m, confusionProb
    P g 0 m ≤ confusionProb P g 0 0) {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 0) :
    IsTestSupermartingale (fixedBetWealth g lam) (classifierFiltration g hg) (onlineMeasure P 0) :=
    isTestSupermartingale_fixedBetWealth_of_filtration P hg h0 le_rfl
    (indep_classifierFiltration_coord P hg 0) hlam
/-- For `lam ∈ [-1, 0]` and `∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0`, `fixedBetWealth g
lam` is a test supermartingale on `onlineFiltration 𝒳`. -/
theorem isTestSupermartingale_fixedBetWealth (P : Fin (L + 1) → Measure 𝒳) [IsProbabilityMeasure (P
    0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (h0 : ∀ m, confusionProb P g 0 m ≤ confusionProb
    P g 0 0) {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 0) : IsTestSupermartingale (fixedBetWealth g
    lam) (onlineFiltration 𝒳) (onlineMeasure P 0) :=
    isTestSupermartingale_fixedBetWealth_of_filtration P hg h0
    (classifierFiltration_le_onlineFiltration g hg) (indep_onlineFiltration_coord P 0) hlam
/-- For `lam ∈ [-1, 0]`, `fixedBetWealth g lam` is an e-process on `classifierFiltration g hg`. -/
theorem isEProcess_fixedBetWealth_classifierFiltration (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (h0 : ∀ m, confusionProb
    P g 0 m ≤ confusionProb P g 0 0) {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 0) : IsEProcess
    (fixedBetWealth g lam) (classifierFiltration g hg) (onlineMeasure P 0) :=
    (isTestSupermartingale_fixedBetWealth_classifierFiltration P hg h0 hlam).isEProcess
/-- For `lam ∈ [-1, 0]`, `fixedBetWealth g lam` is an e-process on `onlineFiltration 𝒳`. -/
theorem isEProcess_fixedBetWealth (P : Fin (L + 1) → Measure 𝒳) [IsProbabilityMeasure (P 0)] {g : 𝒳
    → Fin (L + 1)} (hg : Measurable g) (h0 : ∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 0) : IsEProcess (fixedBetWealth g lam)
    (onlineFiltration 𝒳) (onlineMeasure P 0) := (isTestSupermartingale_fixedBetWealth P hg h0
    hlam).isEProcess
private lemma clampNegUnit_mem_Icc (lam : ℝ) : max (-1 : ℝ) (min 0 lam) ∈ Set.Icc (-1 : ℝ) 0 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
omit [MeasurableSpace 𝒳] in
private lemma classifierWealthProcess_eq_mixtureProcess (g : 𝒳 → Fin (L + 1)) :
    classifierWealthProcess g = mixtureProcess (uniformIccMeasure (-1 : ℝ) 0) (fun lam ↦
    fixedBetWealth g (max (-1) (min 0 lam))) := by
  ext n X
  have hunif : uniformIccMeasure (-1 : ℝ) 0 = volume.restrict (Set.Icc (-1 : ℝ) 0) := by
    rw [uniformIccMeasure_of_lt (by norm_num)]; simp
  have hclamp : EqOn (fun lam ↦ fixedBetWealth g (max (-1) (min 0 lam)) n X)
      (fun lam ↦ fixedBetWealth g lam n X) (Set.Icc (-1 : ℝ) 0) := fun lam hlam ↦ by
    dsimp only; rw [min_eq_right hlam.2, max_eq_right hlam.1]
  have hint_on : IntegrableOn (fun lam ↦ fixedBetWealth g lam n X) (Set.Icc (-1 : ℝ) 0) volume :=
    (continuous_fixedBetWealth g n X).continuousOn.integrableOn_Icc
  have hint : Integrable (fun lam ↦ fixedBetWealth g (max (-1) (min 0 lam)) n X) (volume.restrict
    (Set.Icc (-1 : ℝ) 0)) := hint_on.congr_fun hclamp.symm measurableSet_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 0)] fun lam ↦ fixedBetWealth g (max (-1) (min 0
    lam)) n X := Eventually.of_forall fun lam ↦ fixedBetWealth_nonneg g (clampNegUnit_mem_Icc lam)
    n X
  rw [mixtureProcess_apply, mixtureLProcess_apply, hunif, ← ofReal_integral_eq_lintegral_ofReal
    hint hnn, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), setIntegral_congr_fun
    measurableSet_Icc hclamp, classifierWealthProcess_eq_integral, intervalIntegral.integral_of_le
    (by norm_num), restrict_Ioc_eq_restrict_Icc]
private lemma measurable_uncurry_clampedFixedBetWealth {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) {ℱ
    : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → 𝒳))} (hℱ_ge : classifierFiltration g hg ≤
    ℱ) (n : ℕ) : Measurable[(inferInstance : MeasurableSpace ℝ).prod (ℱ n)] (Function.uncurry fun
    (lam : ℝ) (X : ℕ → 𝒳) ↦ fixedBetWealth g (max (-1) (min 0 lam)) n X) := by
  have hclamp_m : Measurable[(inferInstance : MeasurableSpace ℝ).prod (ℱ n)] (fun p : ℝ × (ℕ → 𝒳) ↦
    max (-1 : ℝ) (min 0 p.1)) := measurable_const.max (measurable_const.min measurable_fst)
  have hpay_m : ∀ s ∈ Finset.range n, Measurable[(inferInstance : MeasurableSpace ℝ).prod (ℱ n)]
    (fun p : ℝ × (ℕ → 𝒳) ↦ classifierBetPayoff g p.2 s) := fun s hs ↦
    (((stronglyMeasurable_classifierBetPayoff hg s).mono (classifierFiltration g hg |>.mono
    (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))).mono (hℱ_ge n)).measurable.comp measurable_snd
  rw [show (Function.uncurry fun (lam : ℝ) (X : ℕ → 𝒳) ↦
    fixedBetWealth g (max (-1) (min 0 lam)) n X) = fun p : ℝ × (ℕ → 𝒳) ↦
      ∏ s ∈ Finset.range n, (1 + max (-1 : ℝ) (min 0 p.1) * classifierBetPayoff g p.2 s) by
    ext ⟨lam, X⟩; simp [fixedBetWealth_def, fixedLabelWealth_def, classifierBetPayoff_def]]
  exact Finset.measurable_prod (Finset.range n) fun s hs ↦
    measurable_const.add (hclamp_m.mul (hpay_m s hs))
/-- Under `∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0`, `classifierWealthProcess g` is a
test supermartingale on `classifierFiltration g hg`. -/
theorem isTestSupermartingale_classifierWealthProcess_classifierFiltration (P : Fin (L + 1) →
    Measure 𝒳) [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (h0 : ∀ m,
    confusionProb P g 0 m ≤ confusionProb P g 0 0) : IsTestSupermartingale (classifierWealthProcess
    g) (classifierFiltration g hg) (onlineMeasure P 0) := by
  rw [classifierWealthProcess_eq_mixtureProcess g]
  exact isTestSupermartingale_mixtureProcess (measurable_uncurry_clampedFixedBetWealth hg le_rfl)
    fun lam ↦ isTestSupermartingale_fixedBetWealth_classifierFiltration P hg h0
    (clampNegUnit_mem_Icc lam)
/-- Under `∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0`, `classifierWealthProcess g` is a
test supermartingale on `onlineFiltration 𝒳`. -/
theorem isTestSupermartingale_classifierWealthProcess (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (h0 : ∀ m, confusionProb
    P g 0 m ≤ confusionProb P g 0 0) : IsTestSupermartingale (classifierWealthProcess g)
    (onlineFiltration 𝒳) (onlineMeasure P 0) := by
  rw [classifierWealthProcess_eq_mixtureProcess g]
  exact isTestSupermartingale_mixtureProcess (measurable_uncurry_clampedFixedBetWealth hg
    (classifierFiltration_le_onlineFiltration g hg)) fun lam ↦ isTestSupermartingale_fixedBetWealth
    P hg h0 (clampNegUnit_mem_Icc lam)
/-- Under `∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0`, `classifierWealthProcess g` is an
e-process on `classifierFiltration g hg`. -/
theorem isEProcess_classifierWealthProcess_classifierFiltration (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (h0 : ∀ m, confusionProb
    P g 0 m ≤ confusionProb P g 0 0) : IsEProcess (classifierWealthProcess g) (classifierFiltration
    g hg) (onlineMeasure P 0) :=
    (isTestSupermartingale_classifierWealthProcess_classifierFiltration P hg h0).isEProcess
/-- Under `∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0`, `classifierWealthProcess g` is an
e-process on `onlineFiltration 𝒳`. -/
theorem isEProcess_classifierWealthProcess (P : Fin (L + 1) → Measure 𝒳) [IsProbabilityMeasure (P
    0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (h0 : ∀ m, confusionProb P g 0 m ≤ confusionProb
    P g 0 0) : IsEProcess (classifierWealthProcess g) (onlineFiltration 𝒳) (onlineMeasure P 0) :=
    (isTestSupermartingale_classifierWealthProcess P hg h0).isEProcess
/-- Separable-classifier specialization of `isTestSupermartingale_classifierWealthProcess`. -/
theorem IsSeparableClassifier.isTestSupermartingale_classifierWealthProcess {P : Fin (L + 1) →
    Measure 𝒳} [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hsep : IsSeparableClassifier P
    g) (hg : Measurable g) : IsTestSupermartingale (classifierWealthProcess g) (onlineFiltration 𝒳)
    (onlineMeasure P 0) := Papers.arxiv_2603_20135.isTestSupermartingale_classifierWealthProcess
    P hg hsep.confusionProb_zero_le
/-- Separable-classifier specialization of `isEProcess_classifierWealthProcess`. -/
theorem IsSeparableClassifier.isEProcess_classifierWealthProcess {P : Fin (L + 1) → Measure 𝒳}
    [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hsep : IsSeparableClassifier P g) (hg :
    Measurable g) : IsEProcess (classifierWealthProcess g) (onlineFiltration 𝒳) (onlineMeasure P 0)
    := (hsep.isTestSupermartingale_classifierWealthProcess hg).isEProcess
/-- Level-`α` null guarantee under `∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0`. -/
theorem classifierStoppingTime_null_le_of_confusionProb_le (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (h0 : ∀ m, confusionProb
    P g 0 m ≤ confusionProb P g 0 0) {α : ℝ} (hα : 0 < α) : (onlineMeasure P 0).real {X |
    classifierStoppingTime g α X < ⊤} ≤ α := by
  simp_rw [classifierStoppingTime_def]
  exact measureReal_wealthStoppingTime_lt_top_le_of_isEProcess (isEProcess_classifierWealthProcess
    P hg h0) hα
/-- Anytime-valid level-`α` null guarantee for `classifierStoppingTime g α` under a separable
classifier `g`: `(onlineMeasure P 0).real {X | classifierStoppingTime g α X < ⊤} ≤ α`. -/
theorem classifierStoppingTime_null_le (P : Fin (L + 1) → Measure 𝒳) [IsProbabilityMeasure (P 0)]
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (hsep : IsSeparableClassifier P g) {α : ℝ} (hα : 0 <
    α) : (onlineMeasure P 0).real {X | classifierStoppingTime g α X < ⊤} ≤ α :=
    classifierStoppingTime_null_le_of_confusionProb_le P hg hsep.confusionProb_zero_le hα
end NullSupermartingale

/-! ### Discretized grid e-process and two-classifier wealth mixtures -/

section GridAndClassifierMixtures
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
private lemma isTestSupermartingale_sum_mul {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration
    ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ] {s : Finset ι} {w : ι → ℝ} {M : ι → ℕ → Ω → ℝ} (hw_nn
    : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i ≤ 1) (hM : ∀ i ∈ s, IsTestSupermartingale (M i) ℱ μ)
    : IsTestSupermartingale (fun n ω ↦ ∑ i ∈ s, w i * M i n ω) ℱ μ := by
  have hadp : StronglyAdapted ℱ (fun n ω ↦ ∑ i ∈ s, w i * M i n ω) := fun n ↦
    Finset.stronglyMeasurable_fun_sum s fun i hi ↦ ((hM i hi).stronglyAdapted n).const_mul (w i)
  have hint (n : ℕ) : Integrable (fun ω ↦ ∑ i ∈ s, w i * M i n ω) μ := integrable_finsetSum s fun i
    hi ↦ ((hM i hi).integrable n).const_mul (w i)
  have hstep (n : ℕ) {A : Set Ω} (hA : MeasurableSet[ℱ n] A) : ∫ ω in A, (∑ i ∈ s, w i * M i (n +
    1) ω) ∂μ ≤ ∫ ω in A, (∑ i ∈ s, w i * M i n ω) ∂μ := by
    rw [integral_finsetSum s fun i hi ↦ (((hM i hi).integrable (n + 1)).const_mul (w i)).restrict,
      integral_finsetSum s fun i hi ↦ (((hM i hi).integrable n).const_mul (w i)).restrict]
    refine Finset.sum_le_sum fun i hi ↦ ?_; rw [integral_const_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((hM i hi).supermartingale.setIntegral_le n.le_succ hA) (hw_nn
      i hi)
  have hnn (n : ℕ) : 0 ≤ᵐ[μ] fun ω ↦ ∑ i ∈ s, w i * M i n ω := by
    filter_upwards [s.eventually_all.mpr fun i hi ↦ (hM i hi).ae_nonneg n] with ω hω using
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nn i hi) (hω i hi)
  have hinit : ∫ ω, (∑ i ∈ s, w i * M i 0 ω) ∂μ ≤ 1 := by
    rw [integral_finsetSum s fun i hi ↦ ((hM i hi).integrable 0).const_mul (w i)]
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans hw_sum; rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hM i hi).integral_zero_le_one (hw_nn i hi)).trans_eq (mul_one
      _)
  exact ⟨supermartingale_of_setIntegral_succ_le hadp hint fun n _ hA ↦ hstep n hA, hnn, hinit⟩
/-- On a nonempty grid in `[-1, 0]`, `gridWealthProcess g grid` is a test supermartingale on
`classifierFiltration g hg` whenever `∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0`. -/
theorem isTestSupermartingale_gridWealthProcess_classifierFiltration (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (h0 : ∀ m, confusionProb
    P g 0 m ≤ confusionProb P g 0 0) {K : ℕ} (hK : 0 < K) {grid : Fin K → ℝ} (hgrid : ∀ i, grid i ∈
    Set.Icc (-1 : ℝ) 0) : IsTestSupermartingale (gridWealthProcess g grid) (classifierFiltration g
    hg) (onlineMeasure P 0) := by
  rw [show gridWealthProcess g grid = fun n X ↦ ∑ i : Fin K,
    (K : ℝ)⁻¹ * fixedBetWealth g (grid i) n X by
      ext; simp [gridWealthProcess_def, gridWealthComponent_def, Finset.mul_sum]]
  exact isTestSupermartingale_sum_mul (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg K))
    (by simp [Nat.cast_ne_zero.mpr hK.ne']) fun i _ ↦
      isTestSupermartingale_fixedBetWealth_classifierFiltration P hg h0 (hgrid i)
/-- On a nonempty grid in `[-1, 0]`, `gridWealthProcess g grid` is a test supermartingale on
`onlineFiltration 𝒳` whenever `∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0`. -/
theorem isTestSupermartingale_gridWealthProcess (P : Fin (L + 1) → Measure 𝒳) [IsProbabilityMeasure
    (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (h0 : ∀ m, confusionProb P g 0 m ≤
    confusionProb P g 0 0) {K : ℕ} (hK : 0 < K) {grid : Fin K → ℝ} (hgrid : ∀ i, grid i ∈ Set.Icc
    (-1 : ℝ) 0) : IsTestSupermartingale (gridWealthProcess g grid) (onlineFiltration 𝒳)
    (onlineMeasure P 0) := by
  rw [show gridWealthProcess g grid = fun n X ↦ ∑ i : Fin K,
    (K : ℝ)⁻¹ * fixedBetWealth g (grid i) n X by
      ext; simp [gridWealthProcess_def, gridWealthComponent_def, Finset.mul_sum]]
  exact isTestSupermartingale_sum_mul (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg K))
    (by simp [Nat.cast_ne_zero.mpr hK.ne']) fun i _ ↦
      isTestSupermartingale_fixedBetWealth P hg h0 (hgrid i)
/-- On a nonempty grid in `[-1, 0]`, `gridWealthProcess g grid` is an e-process on
`onlineFiltration 𝒳` whenever `∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0`. -/
theorem isEProcess_gridWealthProcess (P : Fin (L + 1) → Measure 𝒳) [IsProbabilityMeasure (P 0)] {g
    : 𝒳 → Fin (L + 1)} (hg : Measurable g) (h0 : ∀ m, confusionProb P g 0 m ≤ confusionProb P g 0
    0) {K : ℕ} (hK : 0 < K) {grid : Fin K → ℝ} (hgrid : ∀ i, grid i ∈ Set.Icc (-1 : ℝ) 0) :
    IsEProcess (gridWealthProcess g grid) (onlineFiltration 𝒳) (onlineMeasure P 0) :=
    (isTestSupermartingale_gridWealthProcess P hg h0 hK hgrid).isEProcess
/-- Level-`α` null guarantee for the discretized stopping rule `gridStoppingTime g grid α` under a
separable classifier `g`. -/
theorem gridStoppingTime_null_le (P : Fin (L + 1) → Measure 𝒳) [IsProbabilityMeasure (P 0)] {g : 𝒳
    → Fin (L + 1)} (hg : Measurable g) (hsep : IsSeparableClassifier P g) {K : ℕ} (hK : 0 < K)
    {grid : Fin K → ℝ} (hgrid : ∀ i, grid i ∈ Set.Icc (-1 : ℝ) 0) {α : ℝ} (hα : 0 < α) :
    (onlineMeasure P 0).real {X | gridStoppingTime g grid α X < ⊤} ≤ α := by
  simp_rw [gridStoppingTime_def]
  exact measureReal_wealthStoppingTime_lt_top_le_of_isEProcess (isEProcess_gridWealthProcess P hg
    hsep.confusionProb_zero_le hK hgrid) hα
/-- Constant-weight two-classifier mixture `twoClassifierMixtureWealth` with `0 ≤ w₁`, `0 ≤ w₂`,
`w₁ + w₂ ≤ 1` is a test supermartingale on `onlineFiltration 𝒳` under `onlineMeasure P 0`. -/
theorem isTestSupermartingale_twoClassifierMixtureWealth_const (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g₁ g₂ : 𝒳 → Fin (L + 1)} (hg₁ : Measurable g₁) (hg₂ : Measurable
    g₂) (hsep₁ : IsSeparableClassifier P g₁) (hsep₂ : IsSeparableClassifier P g₂) {w₁ w₂ : ℝ} (hw₁
    : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ ≤ 1) : IsTestSupermartingale (twoClassifierMixtureWealth
    g₁ g₂ (fun _ _ ↦ w₁) (fun _ _ ↦ w₂)) (onlineFiltration 𝒳) (onlineMeasure P 0) := by
  let w : Fin 2 → ℝ := ![w₁, w₂]
  let M : Fin 2 → ℕ → (ℕ → 𝒳) → ℝ := ![classifierWealthProcess g₁, classifierWealthProcess g₂]
  rw [show twoClassifierMixtureWealth g₁ g₂ (fun _ _ ↦ w₁) (fun _ _ ↦ w₂) =
    fun n X ↦ ∑ i : Fin 2, w i * M i n X by
      ext; simp [twoClassifierMixtureWealth_def, Fin.sum_univ_two, w, M]]
  refine isTestSupermartingale_sum_mul (fun i _ ↦ by fin_cases i <;> simpa [w]) (by simpa
    [Fin.sum_univ_two, w] using hw) fun i _ ↦ ?_
  fin_cases i
  · exact hsep₁.isTestSupermartingale_classifierWealthProcess hg₁
  · exact hsep₂.isTestSupermartingale_classifierWealthProcess hg₂
/-- Constant-weight `twoClassifierMixtureWealth` is a `Supermartingale` under `onlineMeasure P 0`.
-/
theorem supermartingale_twoClassifierMixtureWealth_const (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g₁ g₂ : 𝒳 → Fin (L + 1)} (hg₁ : Measurable g₁) (hg₂ : Measurable
    g₂) (hsep₁ : IsSeparableClassifier P g₁) (hsep₂ : IsSeparableClassifier P g₂) {w₁ w₂ : ℝ} (hw₁
    : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ ≤ 1) : Supermartingale (twoClassifierMixtureWealth g₁ g₂
    (fun _ _ ↦ w₁) (fun _ _ ↦ w₂)) (onlineFiltration 𝒳) (onlineMeasure P 0) :=
    (isTestSupermartingale_twoClassifierMixtureWealth_const P hg₁ hg₂ hsep₁ hsep₂ hw₁ hw₂
    hw).supermartingale
/-- Level-`α` null guarantee for constant-weight `twoClassifierMixtureWealth`. -/
theorem twoClassifierMixtureWealth_const_null_le (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g₁ g₂ : 𝒳 → Fin (L + 1)} (hg₁ : Measurable g₁) (hg₂ : Measurable
    g₂) (hsep₁ : IsSeparableClassifier P g₁) (hsep₂ : IsSeparableClassifier P g₂) {w₁ w₂ : ℝ} (hw₁
    : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ ≤ 1) {α : ℝ} (hα : 0 < α) : (onlineMeasure P 0).real {X
    | wealthStoppingTime (twoClassifierMixtureWealth g₁ g₂ (fun _ _ ↦ w₁) (fun _ _ ↦ w₂)) α X < ⊤}
    ≤ α := measureReal_wealthStoppingTime_lt_top_le_of_isEProcess
    (isTestSupermartingale_twoClassifierMixtureWealth_const P hg₁ hg₂ hsep₁ hsep₂ hw₁ hw₂
    hw).isEProcess hα
end GridAndClassifierMixtures

/-! ### Pointwise mixture dominance, $2^n$ wealth growth, and Markov tail bounds -/

section WealthMomentBounds
variable {𝒳 : Type*} {L : ℕ}
/-- Pointwise mixture dominance `(1 / (n + 1)) * fixedBetWealth g lam₀ n X ≤ W_n` on `[-1, 0]`. -/
theorem one_div_add_one_mul_fixedBetWealth_le_classifierWealthProcess (g : 𝒳 → Fin (L + 1)) (n : ℕ)
    (X : ℕ → 𝒳) {lam₀ : ℝ} (hlam₀ : lam₀ ∈ Set.Icc (-1 : ℝ) 0) : (1 / ((n : ℝ) + 1)) *
    fixedBetWealth g lam₀ n X ≤ classifierWealthProcess g n X := by
  let W₀ := fixedBetWealth g lam₀ n X
  have hint_sub : ∫ u in (0 : ℝ)..1, (1 - u) ^ n = 1 / ((n : ℝ) + 1) := by
    have hc := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ n) 1 (a := 0) (b := 1)
    simpa only [sub_self, sub_zero, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n)] using hc
  have hseg (e : ℝ) (he : e ∈ Set.Icc (-1 : ℝ) 0) : (1 / ((n : ℝ) + 1)) * W₀ ≤ ∫ u in (0 : ℝ)..1,
    fixedBetWealth g ((e - lam₀) * u + lam₀) n X := by
    have hc1 : Continuous (fun u : ℝ ↦ (1 - u) ^ n * W₀) := by fun_prop
    have hc2 : Continuous (fun u : ℝ ↦ fixedBetWealth g ((e - lam₀) * u + lam₀) n X) :=
      (continuous_fixedBetWealth g n X).comp (by fun_prop)
    rw [← hint_sub, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hc1.intervalIntegrable 0 1)
      (hc2.intervalIntegrable 0 1) fun u hu ↦ ?_
    dsimp only [W₀]
    rw [fixedBetWealth_def, fixedBetWealth_def, fixedLabelWealth_def, fixedLabelWealth_def, show (1
      - u) ^ n = ∏ _s ∈ Finset.range n, (1 - u) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun s _ ↦ ?_) (fun s _ ↦ ?_)
    · obtain ⟨hy1, hy2⟩ := labelBetPayoff_mem_Icc (fun r ↦ g (X r)) s
      exact mul_nonneg (by linarith [hu.2]) (by nlinarith [hlam₀.1, hlam₀.2])
    · let Y := labelBetPayoff (fun r ↦ g (X r)) s
      obtain ⟨hy1, hy2⟩ := labelBetPayoff_mem_Icc (fun r ↦ g (X r)) s
      have hid : 1 + ((e - lam₀) * u + lam₀) * Y - (1 - u) * (1 + lam₀ * Y) = u * (1 + e * Y) := by
        ring
      exact sub_nonneg.mp (hid ▸ mul_nonneg hu.1 (by dsimp [Y]; nlinarith [he.1, he.2]))
  have hcomp_l := intervalIntegral.smul_integral_comp_mul_add (f := fun lam ↦ fixedBetWealth g lam
    n X) (a := 0) (b := 1) (-1 - lam₀) lam₀
  have hcomp_r := intervalIntegral.smul_integral_comp_mul_add (f := fun lam ↦ fixedBetWealth g lam
    n X) (a := 0) (b := 1) (0 - lam₀) lam₀
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at hcomp_l hcomp_r
  rw [intervalIntegral.integral_symm (-1) lam₀] at hcomp_l
  have hl := (mul_le_mul_of_nonneg_left (hseg (-1) ⟨le_rfl, by norm_num⟩) (by linarith [hlam₀.1] :
    0 ≤ lam₀ + 1)).trans_eq (by rw [show (lam₀ + 1) * ∫ u in (0 : ℝ)..1, fixedBetWealth g ((-1 -
    lam₀) * u + lam₀) n X = -((-1 - lam₀) * ∫ u in (0 : ℝ)..1, fixedBetWealth g ((-1 - lam₀) * u +
    lam₀) n X) by ring, hcomp_l, neg_neg])
  have hr := (mul_le_mul_of_nonneg_left (hseg 0 ⟨by norm_num, le_rfl⟩) (by linarith [hlam₀.2] : 0 ≤
    0 - lam₀)).trans_eq hcomp_r
  rw [classifierWealthProcess_eq_integral, ← intervalIntegral.integral_add_adjacent_intervals (b :=
    lam₀) (intervalIntegrable_fixedBetWealth g n X) (intervalIntegrable_fixedBetWealth g n X)]
  have hsum_w : (1 / ((n : ℝ) + 1)) * W₀ =
      (lam₀ + 1) * ((1 / ((n : ℝ) + 1)) * W₀) + (0 - lam₀) * ((1 / ((n : ℝ) + 1)) * W₀) := by ring
  dsimp only [W₀] at hl hr hsum_w; linarith
/-- Strict positivity `0 < classifierWealthProcess g n X` for all `n` and streams `X`. -/
theorem classifierWealthProcess_pos (g : 𝒳 → Fin (L + 1)) (n : ℕ) (X : ℕ → 𝒳) : 0 <
    classifierWealthProcess g n X := by
  have hle := one_div_add_one_mul_fixedBetWealth_le_classifierWealthProcess g n X
    (lam₀ := 0) ⟨by norm_num, le_rfl⟩
  rw [show fixedBetWealth g 0 n X = 1 by simp [fixedBetWealth_def, fixedLabelWealth_def],
    mul_one] at hle; exact lt_of_lt_of_le (by positivity) hle
/-- Pointwise nonnegativity and `(2 : ℝ) ^ n` upper bound on `fixedBetWealth g lam n X` whenever
`|lam| ≤ 1`. -/
theorem fixedBetWealth_le_two_pow (g : 𝒳 → Fin (L + 1)) {lam : ℝ} (hlam : |lam| ≤ 1) (n : ℕ) (X : ℕ
    → 𝒳) : 0 ≤ fixedBetWealth g lam n X ∧ fixedBetWealth g lam n X ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : |lam * classifierBetPayoff g X n| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hlam (abs_classifierBetPayoff_le_one g X n) (abs_nonneg _) zero_le_one
        |>.trans_eq (one_mul 1))
    obtain ⟨hf1, hf2⟩ := abs_le.mp hmul; rw [fixedBetWealth_succ, pow_succ]
    exact ⟨mul_nonneg ih.1 (by linarith), mul_le_mul ih.2 (by linarith) (by linarith) (by
      positivity)⟩
/-- Pointwise upper bound `classifierWealthProcess g n X ≤ (2 : ℝ) ^ n`. -/
theorem classifierWealthProcess_le_two_pow (g : 𝒳 → Fin (L + 1)) (n : ℕ) (X : ℕ → 𝒳) :
    classifierWealthProcess g n X ≤ (2 : ℝ) ^ n := by
  rw [classifierWealthProcess_eq_integral]
  simpa using intervalIntegral.integral_mono_on (g := fun _ ↦ (2 : ℝ) ^ n) (by norm_num)
    (intervalIntegrable_fixedBetWealth g n X) intervalIntegrable_const fun lam hlam ↦
      (fixedBetWealth_le_two_pow g (abs_le.mpr ⟨hlam.1, hlam.2.trans zero_le_one⟩) n X).2

section MeasurableWealthMoment
variable [MeasurableSpace 𝒳]
/-- `classifierWealthProcess g n` is integrable under `onlineMeasure P θ` for every measurable `g`
and probability measure `P θ`. -/
theorem integrable_classifierWealthProcess (P : Fin (L + 1) → Measure 𝒳) (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (n : ℕ) :
    Integrable (classifierWealthProcess g n) (onlineMeasure P θ) :=
  Integrable.of_bound ((stronglyAdapted_classifierWealthProcess hg n).mono ((onlineFiltration 𝒳).le
    n)).aestronglyMeasurable ((2 : ℝ) ^ n)
    (Eventually.of_forall fun X ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (classifierWealthProcess_nonneg g n X)]
      exact classifierWealthProcess_le_two_pow g n X)
/-- Moment growth bound `∫ X, classifierWealthProcess g n X ∂(onlineMeasure P θ) ≤ (2 : ℝ) ^ n`. -/
theorem integral_classifierWealthProcess_le_two_pow (P : Fin (L + 1) → Measure 𝒳) (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (n : ℕ) : ∫ X,
    classifierWealthProcess g n X ∂(onlineMeasure P θ) ≤ (2 : ℝ) ^ n := (integral_mono
    (integrable_classifierWealthProcess P θ hg n) (integrable_const ((2 : ℝ) ^ n))
    (classifierWealthProcess_le_two_pow g n)).trans_eq (by simp)
/-- Markov inequality for `classifierWealthProcess g n` under any `onlineMeasure P θ` (`0 < α`). -/
theorem measureReal_one_div_le_classifierWealthProcess_le_mul_integral (P : Fin (L + 1) → Measure
    𝒳) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (n
    : ℕ) {α : ℝ} (hα : 0 < α) : (onlineMeasure P θ).real {X | 1 / α ≤ classifierWealthProcess g n
    X} ≤ α * ∫ X, classifierWealthProcess g n X ∂(onlineMeasure P θ) := by
  let μ := onlineMeasure P θ; have hint := integrable_classifierWealthProcess P θ hg n
  have hnn : 0 ≤ᵐ[μ] classifierWealthProcess g n := Eventually.of_forall
    (classifierWealthProcess_nonneg g n)
  have hset : {X | 1 / α ≤ classifierWealthProcess g n X} = {X | ENNReal.ofReal (1 / α) ≤
    ENNReal.ofReal (classifierWealthProcess g n X)} := by
    ext X; simp only [Set.mem_ofPred_eq]
    exact ⟨ENNReal.ofReal_le_ofReal, fun h ↦ (ENNReal.ofReal_le_ofReal_iff
      (classifierWealthProcess_nonneg g n X)).mp h⟩
  have hmk := mul_meas_ge_le_lintegral₀ hint.aemeasurable.ennreal_ofReal (ENNReal.ofReal (1 / α))
  rw [← hset, ← ofReal_integral_eq_lintegral_ofReal hint hnn] at hmk
  have hc_pos : 0 < 1 / α := one_div_pos.mpr hα
  have hreal := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top
    _ _)) ENNReal.ofReal_ne_top).mpr hmk
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le, ← measureReal_def, ENNReal.toReal_ofReal
    (integral_nonneg_of_ae hnn), mul_comm] at hreal
  exact ((le_div_iff₀ hc_pos).mpr hreal).trans_eq (by dsimp only [μ]; field_simp)
/-- Single-round crossing probability bound `≤ α * (2 : ℝ) ^ n` under any `onlineMeasure P θ`. -/
theorem measureReal_one_div_le_classifierWealthProcess_le (P : Fin (L + 1) → Measure 𝒳) (θ : Fin (L
    + 1)) [IsProbabilityMeasure (P θ)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (n : ℕ) {α : ℝ}
    (hα : 0 < α) : (onlineMeasure P θ).real {X | 1 / α ≤ classifierWealthProcess g n X} ≤ α * (2 :
    ℝ) ^ n := (measureReal_one_div_le_classifierWealthProcess_le_mul_integral P θ hg n hα).trans
    (mul_le_mul_of_nonneg_left (integral_classifierWealthProcess_le_two_pow P θ hg n) hα.le)
end MeasurableWealthMoment
end WealthMomentBounds

end Papers.arxiv_2603_20135
