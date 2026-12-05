module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Saco, "Fixed-Horizon
   Self-Normalized Inference for Adaptive Experiments via Martingale AIPW/DML with Logged
   Propensities", arXiv:2602.15559 (v1), https://arxiv.org/abs/2602.15559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2602_15559.Feasibility

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.Conditional
import TauCeti.Probability.Moments.Chebyshev

/-!
# Probability, Independence, and Gaussian Helpers for Adaptive Counterexample

This module collects the domain-general probability, conditional independence, Gaussian
anti-symmetry, and two-step Brownian sign-probability lemmas used by
`Papers.arxiv-2602.15559.CounterexampleAdaptiveSetup` and
`Papers.arxiv-2602.15559.CounterexampleAdaptive`.

## Main declarations

* `Papers.«arxiv-2602.15559».WienerSeq`, `Papers.«arxiv-2602.15559».RadSeq`,
  `Papers.«arxiv-2602.15559».SpaceΩ₀`: canonical sequence product space aliases.
* `Papers.«arxiv-2602.15559».measurable_bool_of_preimage_true`,
  `Papers.«arxiv-2602.15559».indep_sup_right_of_indep_of_sup_indep`,
  `Papers.«arxiv-2602.15559».condIndep_of_indep_sup`: measurability and independence helpers.
* `Papers.«arxiv-2602.15559».gaussianReal_Ioo_pos`,
  `Papers.«arxiv-2602.15559».gaussianReal_Ioi_pos`,
  `Papers.«arxiv-2602.15559».gaussianReal_Iio_pos`,
  `Papers.«arxiv-2602.15559».tendsto_prob_pos_of_div_sqrt_tendstoInDistribution`,
  `Papers.«arxiv-2602.15559».probReal_wiener_one_nonpos_two_pos`,
  `Papers.«arxiv-2602.15559».probReal_indep_gaussian_sum_pos_le`: Gaussian and Brownian
  probability bounds supporting the non-nested counterexample.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_15559

/-! ### Sequence Product Space Aliases -/

/-- Countable product of continuous paths on `[0, 1]`. -/
abbrev WienerSeq : Type := ℕ → C(unitInterval, ℝ)

/-- Countable product of `Fin 14`-tuples of Rademacher signs. -/
abbrev RadSeq : Type := ℕ → Fin 14 → ℝ

/-- Ambient product probability space `WienerSeq × RadSeq` for the adaptive counterexample. -/
abbrev SpaceΩ₀ : Type := WienerSeq × RadSeq

/-! ### Measurability and Independence Helpers -/

/-- A `Bool`-valued map is `m`-measurable if the preimage of `true` is `m`-measurable. -/
theorem measurable_bool_of_preimage_true {α : Type*} {m : MeasurableSpace α} {f : α → Bool}
    (h : MeasurableSet[m] {a | f a = true}) : Measurable[m] f := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun b _ ↦ ?_
  cases b
  · rw [show f ⁻¹' {false} = {a | f a = true}ᶜ by ext a; simp]
    exact h.compl
  · exact h

/-- Three-fold independence of `m₁` from `m₂ ⊔ m₃` given `Indep m₁ m₂` and
`Indep (m₁ ⊔ m₂) m₃`. -/
theorem indep_sup_right_of_indep_of_sup_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ m₂ m₃ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (h12 : Indep m₁ m₂ P) (h123 : Indep (m₁ ⊔ m₂) m₃ P) : Indep m₁ (m₂ ⊔ m₃) P := by
  refine IndepSets.indep hm₁ (sup_le hm₂ hm₃)
    (@MeasurableSpace.isPiSystem_measurableSet Ω m₁)
    (MeasurableSpace.isPiSystem_inter_measurableSet m₂ m₃)
    (@MeasurableSpace.generateFrom_measurableSet Ω m₁).symm
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet m₂ m₃) ?_
  rw [IndepSets_iff]
  rintro s₁ s hs₁ ⟨s₂, s₃, hs₂, hs₃, rfl⟩
  have hm₁₂_s₁s₂ : MeasurableSet[m₁ ⊔ m₂] (s₁ ∩ s₂) :=
    ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) _ hs₁).inter ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) _ hs₂)
  rw [Indep_iff] at h12 h123
  rw [← Set.inter_assoc, h123 (s₁ ∩ s₂) s₃ hm₁₂_s₁s₂ hs₃, h12 s₁ s₂ hs₁ hs₂,
    h123 s₂ s₃ ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) _ hs₂) hs₃, mul_assoc]

/-- Conditional independence `CondIndep mG mA mY` implied by joint independence
`Indep mA (mG ⊔ mY)`. -/
theorem condIndep_of_indep_sup {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {mG mA mY : MeasurableSpace Ω}
    (hmG : mG ≤ mΩ) (hmA : mA ≤ mΩ) (hmY : mY ≤ mΩ)
    (hInd : Indep mA (mG ⊔ mY) P) : CondIndep mG mA mY hmG P := by
  apply CondIndep.symm
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hmY hmG hmA fun H hH ↦ ?_
  have h1 : Indep mA (mY ⊔ mG) P := by rwa [sup_comm]
  have h2 : Indep mA mG P := indep_of_indep_of_le_right hInd le_sup_left
  have hce1 := condExp_indep_eq hmA (sup_le hmY hmG)
    (stronglyMeasurable_const (b := (1 : ℝ)).indicator hH) h1
  have hce2 := condExp_indep_eq hmA hmG
    (stronglyMeasurable_const (b := (1 : ℝ)).indicator hH) h2
  exact hce1.trans hce2.symm

/-! ### Gaussian Anti-Symmetry and Tail Probability Helpers -/

private lemma gaussianReal_isNegInvariant (v : ℝ≥0) : (gaussianReal 0 v).IsNegInvariant :=
  ⟨by simpa only [Measure.neg_def, neg_zero] using gaussianReal_map_neg (μ := 0) (v := v)⟩

private lemma gaussianReal_real_Ioi_zero {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Ioi 0) = 1 / 2 := by
  have := gaussianReal_isNegInvariant v
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have h1 : (gaussianReal 0 v).real (Set.Iic 0) = 1 / 2 := by
    rw [← cdf_eq_real]; exact cdf_zero_of_isNegInvariant (gaussianReal 0 v)
  have hadd := measureReal_add_measureReal_compl
    (measurableSet_Iic : MeasurableSet (Set.Iic (0 : ℝ))) (μ := gaussianReal 0 v)
  rw [probReal_univ, show (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 by ext x; simp] at hadd
  linarith

private lemma gaussianReal_real_Iic_zero {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Iic 0) = 1 / 2 := by
  have := gaussianReal_isNegInvariant v
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  rw [← cdf_eq_real]; exact cdf_zero_of_isNegInvariant (gaussianReal 0 v)

/-- Strict positivity of `gaussianReal 0 v` on any nonempty open interval `(a, b)` when
`v ≠ 0`. -/
theorem gaussianReal_Ioo_pos {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 v (Set.Ioo a b) := by
  rw [pos_iff_ne_zero]; intro h0
  have hvol : volume (Set.Ioo a b) = 0 := gaussianReal_absolutelyContinuous' 0 hv h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol; linarith

/-- Strict positivity of `gaussianReal 0 v` on `(a, ∞)` when `v ≠ 0`. -/
theorem gaussianReal_Ioi_pos {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    0 < gaussianReal 0 v (Set.Ioi a) :=
  (gaussianReal_Ioo_pos hv (by linarith : a < a + 1)).trans_le (measure_mono fun _ hx ↦ hx.1)

/-- Strict positivity of `gaussianReal 0 v` on `(-∞, a)` when `v ≠ 0`. -/
theorem gaussianReal_Iio_pos {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    0 < gaussianReal 0 v (Set.Iio a) :=
  (gaussianReal_Ioo_pos hv (by linarith : a - 1 < a)).trans_le (measure_mono fun _ hx ↦ hx.2)

private lemma tendsto_measureReal_le_of_tendstoInDistribution_gaussian {Ω₀ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X : ℕ → Ω₀ → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hX : ∀ n, AEMeasurable (X n) P₀)
    (hT : TendstoInDistribution X atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 v)) (x : ℝ) :
    Tendsto (fun n ↦ P₀.real {ω | X n ω ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 v) x : ℝ)) := by
  have hsup := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (m := 0) hv hX HasLaw.id).mp hT
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsup
  rw [Real.norm_eq_abs]
  have hbdd : BddAbove (Set.range fun y : ℝ ↦
      |P₀.real {ω | X n ω ≤ y} - (cdf (gaussianReal 0 v) y : ℝ)|) := by
    refine (bddAbove_range_abs_cdf_sub (P₀.map (X n)) (gaussianReal 0 v)).imp fun B hB ↦ ?_
    rintro _ ⟨y, rfl⟩
    refine hB ⟨y, ?_⟩
    dsimp only
    rw [Measure.cdf_map P₀ (X n) (hX n) y]
    rfl
  exact le_csSup hbdd ⟨x, rfl⟩

/-- If `S_n / √(D_n) ⇒ N(0, 1)`, then `P(D_n > 0) → 1` and `P(S_n > 0) → 1 / 2`. -/
theorem tendsto_prob_pos_of_div_sqrt_tendstoInDistribution {Ω₀ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {S D : ℕ → Ω₀ → ℝ} (hS : ∀ n, AEMeasurable (S n) P₀) (hD : ∀ n, AEMeasurable (D n) P₀)
    (hT : TendstoInDistribution (fun n ω ↦ S n ω / √(D n ω)) atTop (id : ℝ → ℝ)
      (fun _ ↦ P₀) (gaussianReal 0 1)) :
    Tendsto (fun n ↦ P₀.real {ω | 0 < D n ω}) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ P₀.real {ω | 0 < S n ω}) atTop (𝓝 (1 / 2)) := by
  let T : ℕ → Ω₀ → ℝ := fun n ω ↦ S n ω / √(D n ω)
  have hT_aem (n : ℕ) : AEMeasurable (T n) P₀ :=
    (hS n).div (Real.continuous_sqrt.measurable.comp_aemeasurable (hD n))
  have hD_nonpos : Tendsto (fun n ↦ P₀.real {ω | D n ω ≤ 0}) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    have hcont : Continuous (cdf (gaussianReal 0 1)) :=
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      Measure.continuous_cdf_of_noAtoms _
    have hlim_eps : Tendsto (fun ε : ℝ ↦ cdf (gaussianReal 0 1) ε - cdf (gaussianReal 0 1) (-ε))
        (𝓝[>] 0) (𝓝 0) := by
      have hc0 : ContinuousAt (fun ε : ℝ ↦
          cdf (gaussianReal 0 1) ε - cdf (gaussianReal 0 1) (-ε)) 0 :=
        hcont.continuousAt.sub (hcont.comp continuous_neg).continuousAt
      simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hε_lt, hε_pos⟩ :=
      ((hlim_eps.eventually (gt_mem_nhds (half_pos hη))).and self_mem_nhdsWithin).exists
    have hnull_map : NullSingletonClass (Measure.map id (gaussianReal 0 1)) := by
      simpa only [Measure.map_id] using nullSingletonClass_gaussianReal one_ne_zero
    have hgt := tendsto_measureReal_abs_gt_of_tendstoInDistribution hT hε_pos.le
    simp only [Measure.map_id] at hgt
    have hle : Tendsto (fun n ↦ P₀.real {ω | |T n ω| ≤ ε}) atTop
        (𝓝 (cdf (gaussianReal 0 1) ε - cdf (gaussianReal 0 1) (-ε))) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hgt
      have hsub_eq : 1 - (1 - cdf (gaussianReal 0 1) ε + cdf (gaussianReal 0 1) (-ε)) =
          cdf (gaussianReal 0 1) ε - cdf (gaussianReal 0 1) (-ε) := by ring
      rw [hsub_eq] at h1
      refine h1.congr fun n ↦ ?_
      change 1 - P₀.real {ω | ε < |T n ω|} = P₀.real {ω | |T n ω| ≤ ε}
      have hnm : NullMeasurableSet {ω | ε < |T n ω|} P₀ :=
        (continuous_abs.measurable.comp_aemeasurable (hT_aem n)).nullMeasurable measurableSet_Ioi
      rw [show {ω | |T n ω| ≤ ε} = {ω | ε < |T n ω|}ᶜ by ext ω; simp [not_lt],
        probReal_compl_eq_one_sub₀ hnm]
    filter_upwards [(tendsto_order.mp hle).2 (η / 2) (by linarith)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsub : {ω | D n ω ≤ 0} ⊆ {ω | |T n ω| ≤ ε} := fun ω hω ↦ by
      change D n ω ≤ 0 at hω
      change |S n ω / √(D n ω)| ≤ ε
      rw [Real.sqrt_eq_zero_of_nonpos hω, div_zero, abs_zero]
      exact hε_pos.le
    exact (measureReal_mono hsub).trans_lt (hn.trans_le (by linarith))
  have hD_pos : Tendsto (fun n ↦ P₀.real {ω | 0 < D n ω}) atTop (𝓝 1) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hD_nonpos).congr' (.of_forall fun n ↦ ?_)
      |>.trans (by simp)
    rw [show {ω | 0 < D n ω} = {ω | D n ω ≤ 0}ᶜ by ext ω; simp [not_le],
      probReal_compl_eq_one_sub₀ (nullMeasurableSet_le (hD n) aemeasurable_const)]
  refine ⟨hD_pos, ?_⟩
  have hT_pos : Tendsto (fun n ↦ P₀.real {ω | 0 < T n ω}) atTop (𝓝 (1 / 2)) := by
    have := gaussianReal_isNegInvariant 1
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hcdf0 := tendsto_measureReal_le_of_tendstoInDistribution_gaussian one_ne_zero hT_aem hT 0
    rw [cdf_zero_of_isNegInvariant (gaussianReal 0 1)] at hcdf0
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hcdf0).congr' (.of_forall fun n ↦ ?_)
      |>.trans (by norm_num)
    rw [show {ω | 0 < T n ω} = {ω | T n ω ≤ 0}ᶜ by ext ω; simp [not_le],
      probReal_compl_eq_one_sub₀ (nullMeasurableSet_le (hT_aem n) aemeasurable_const)]
  rw [Metric.tendsto_nhds]; intro η hη
  filter_upwards [(Metric.tendsto_nhds.mp hT_pos) (η / 2) (half_pos hη),
    (tendsto_order.mp hD_nonpos).2 (η / 2) (half_pos hη)] with n hnT hnD
  have h1 : P₀.real {ω | 0 < S n ω} ≤ P₀.real {ω | 0 < T n ω} + P₀.real {ω | D n ω ≤ 0} := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    by_cases hDω : 0 < D n ω
    · exact Or.inl (div_pos hω (Real.sqrt_pos.mpr hDω))
    · exact Or.inr (not_lt.mp hDω)
  have h2 : P₀.real {ω | 0 < T n ω} ≤ P₀.real {ω | 0 < S n ω} + P₀.real {ω | D n ω ≤ 0} := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    by_cases hDω : 0 < D n ω
    · exact Or.inl ((div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hDω)).mp hω)
    · exact Or.inr (not_lt.mp hDω)
  rw [Real.dist_eq] at hnT ⊢
  rw [abs_sub_lt_iff] at hnT ⊢
  constructor <;> linarith

private lemma probReal_wiener_one_two_pos :
    stdWienerInfinitePi.real
      {ω : WienerSeq | 0 < gluedWienerProcess 1 ω ∧ 0 < gluedWienerProcess 2 ω} = 3 / 8 := by
  let P₀ : Measure WienerSeq := stdWienerInfinitePi
  let W := gluedWienerProcess
  let A : WienerSeq → ℝ := W 1
  let B : WienerSeq → ℝ := W 2 - W 1
  have hA_meas : Measurable A := measurable_gluedWienerProcess 1
  have hB_meas : Measurable B :=
    (measurable_gluedWienerProcess 2).sub (measurable_gluedWienerProcess 1)
  have hA_law : HasLaw A (gaussianReal 0 1) P₀ := by
    have h0 := hasLaw_sub_gluedWienerProcess (zero_le : 0 ≤ (1 : ℝ≥0))
    rwa [tsub_zero, show gluedWienerProcess 1 - gluedWienerProcess 0 = gluedWienerProcess 1 by
      ext ω; simp [gluedWienerProcess_zero]] at h0
  have hB_law : HasLaw B (gaussianReal 0 1) P₀ := by
    have h12 := hasLaw_sub_gluedWienerProcess (by norm_num : (1 : ℝ≥0) ≤ 2)
    have h21 : (2 : ℝ≥0) - 1 = 1 := by ext; norm_num
    rw [h21] at h12
    simpa [B, W] using h12
  have hAB_ind : IndepFun A B P₀ :=
    hasIndepIncrements_gluedWienerProcess.indepFun_eval_sub zero_le (by norm_num)
      (.of_forall gluedWienerProcess_zero)
  let μ : Measure ℝ := gaussianReal 0 1
  let ν : Measure (ℝ × ℝ) := μ.prod μ
  have hmap_AB : P₀.map (fun ω ↦ (A ω, B ω)) = ν := by
    rw [hAB_ind.map_prod_eq_prod_map_map hA_meas.aemeasurable hB_meas.aemeasurable,
      hA_law.map_eq, hB_law.map_eq]
  let S : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.2, -p.1)
  have hS_meas : Measurable S := (measurable_snd.neg).prodMk (measurable_fst.neg)
  have hν_map_S : ν.map S = ν := by
    have hneg : μ.map (fun x : ℝ ↦ -x) = μ := by
      simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
    have hcomp : S = Prod.swap ∘ (Prod.map (fun x : ℝ ↦ -x) (fun y : ℝ ↦ -y)) := rfl
    rw [hcomp, ← Measure.map_map measurable_swap (measurable_neg.prodMap measurable_neg),
      ← Measure.map_prod_map μ μ measurable_neg measurable_neg, hneg, Measure.prod_swap]
  have hμ_null0 : μ {(0 : ℝ)} = 0 := by
    have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton 0
  have hν_snd0 : ν {p : ℝ × ℝ | p.2 = 0} = 0 := by
    change ν (Prod.snd ⁻¹' {(0 : ℝ)}) = 0
    rw [← Measure.map_apply measurable_snd (measurableSet_singleton 0), Measure.map_snd_prod,
      measure_univ, one_smul, hμ_null0]
  have hν_sum0 : ν {p : ℝ × ℝ | p.1 + p.2 = 0} = 0 := by
    have hW2_law : HasLaw (W 2) (gaussianReal 0 2) P₀ := by
      have h0 := hasLaw_sub_gluedWienerProcess (zero_le : 0 ≤ (2 : ℝ≥0))
      rwa [tsub_zero, show gluedWienerProcess 2 - gluedWienerProcess 0 = gluedWienerProcess 2 by
        ext ω; simp [gluedWienerProcess_zero]] at h0
    have : NullSingletonClass (gaussianReal 0 2) := nullSingletonClass_gaussianReal two_ne_zero
    change ν ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {(0 : ℝ)}) = 0
    have hadd_m : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
    rw [← Measure.map_apply hadd_m (measurableSet_singleton 0),
      ← hmap_AB, Measure.map_map hadd_m (hA_meas.prodMk hB_meas),
      show ((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ fun ω ↦ (A ω, B ω)) = W 2 by
        ext ω; simp [A, B, W],
      hW2_law.map_eq, measure_singleton]
  let Q₁ : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}
  let U : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 < 0}
  let U₁ : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 < 0 ∧ 0 < p.1 + p.2}
  let U₂ : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 < 0 ∧ p.1 + p.2 < 0}
  have hU₁_meas : MeasurableSet U₁ :=
    (measurable_fst measurableSet_Ioi).inter
      ((measurable_snd measurableSet_Iio).inter
        ((measurable_fst.add measurable_snd) measurableSet_Ioi))
  have hU₂_meas : MeasurableSet U₂ :=
    (measurable_fst measurableSet_Ioi).inter
      ((measurable_snd measurableSet_Iio).inter
        ((measurable_fst.add measurable_snd) measurableSet_Iio))
  have hQ₁_real : ν.real Q₁ = 1 / 4 := by
    have hprod : Q₁ = Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by ext p; simp [Q₁]
    dsimp only [ν]
    rw [hprod, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    simp only [← measureReal_def, μ, gaussianReal_real_Ioi_zero one_ne_zero]; norm_num
  have hU_real : ν.real U = 1 / 4 := by
    have hprod : U = Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ) := by ext p; simp [U]
    have hIio : μ.real (Set.Iio 0) = 1 / 2 := by
      rw [measureReal_congr (Iio_ae_eq_Iic' hμ_null0)]
      exact gaussianReal_real_Iic_zero one_ne_zero
    dsimp only [ν]
    rw [hprod, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    simp only [← measureReal_def, μ, gaussianReal_real_Ioi_zero one_ne_zero, hIio]; norm_num
  have hU₁_eq_U₂ : ν.real U₁ = ν.real U₂ := by
    have hpre : S ⁻¹' U₁ = U₂ := by
      ext ⟨x, y⟩; simp only [S, U₁, U₂, mem_preimage, mem_ofPred_eq, neg_pos, neg_lt_zero]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by linarith⟩
    simp only [measureReal_def]
    rw [← hpre, ← Measure.map_apply hS_meas hU₁_meas, hν_map_S]
  have hU_split : ν.real U = ν.real U₁ + ν.real U₂ := by
    have hae : U =ᵐ[ν] (U₁ ∪ U₂ : Set (ℝ × ℝ)) := by
      refine ae_iff.mpr (measure_mono_null (fun p hp ↦ ?_) hν_sum0)
      by_contra hsum
      change p.1 + p.2 ≠ 0 at hsum
      apply hp
      simp only [mem_union, mem_ofPred_eq, U, U₁, U₂]
      rcases lt_or_gt_of_ne hsum with hlt | hgt
      · exact ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2, hlt⟩,
          by rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩⟩
      · exact ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2, hgt⟩,
          by rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩⟩
    rw [measureReal_congr hae, measureReal_union _ hU₂_meas]
    exact Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [h1.2.2, h2.2.2]
  have hE_split : ν.real {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.1 + p.2} = ν.real Q₁ + ν.real U₁ := by
    have hae : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.1 + p.2} =ᵐ[ν] (Q₁ ∪ U₁ : Set (ℝ × ℝ)) := by
      refine ae_iff.mpr (measure_mono_null (fun p hp ↦ ?_) hν_snd0)
      by_contra hp2
      change p.2 ≠ 0 at hp2
      apply hp
      simp only [mem_union, mem_ofPred_eq, Q₁, U₁]
      rcases lt_or_gt_of_ne hp2 with hy | hy
      · refine ⟨fun ⟨hx, hs⟩ ↦ Or.inr ⟨hx, hy, hs⟩, ?_⟩
        rintro (⟨_, hy'⟩ | ⟨hx, _, hs⟩)
        · linarith
        · exact ⟨hx, hs⟩
      · refine ⟨fun ⟨hx, _⟩ ↦ Or.inl ⟨hx, hy⟩, ?_⟩
        rintro (⟨hx, hy'⟩ | ⟨_, hy', _⟩)
        · exact ⟨hx, by linarith⟩
        · linarith
    rw [measureReal_congr hae, measureReal_union _ hU₁_meas]
    exact Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [h1.2, h2.2.1]
  have htarget_eq :
      {ω : WienerSeq | 0 < W 1 ω ∧ 0 < W 2 ω} =
        (fun ω ↦ (A ω, B ω)) ⁻¹' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.1 + p.2} := by
    ext ω; simp [A, B, W]
  have hm_set : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.1 + p.2} :=
    (measurable_fst measurableSet_Ioi).inter ((measurable_fst.add measurable_snd) measurableSet_Ioi)
  rw [show {ω : WienerSeq | 0 < gluedWienerProcess 1 ω ∧ 0 < gluedWienerProcess 2 ω} =
      {ω : WienerSeq | 0 < W 1 ω ∧ 0 < W 2 ω} from rfl, htarget_eq, measureReal_def,
    ← Measure.map_apply (hA_meas.prodMk hB_meas) hm_set, hmap_AB, ← measureReal_def, hE_split]
  linarith

/-- Probability `P(W_1 ≤ 0, W_2 > 0) = 1 / 8` for standard Brownian motion. -/
theorem probReal_wiener_one_nonpos_two_pos :
    stdWienerInfinitePi.real
      {ω : WienerSeq | gluedWienerProcess 1 ω ≤ 0 ∧ 0 < gluedWienerProcess 2 ω} = 1 / 8 := by
  have hW2_law : HasLaw (gluedWienerProcess 2) (gaussianReal 0 2) stdWienerInfinitePi := by
    have h0 := hasLaw_sub_gluedWienerProcess (zero_le : 0 ≤ (2 : ℝ≥0))
    rwa [tsub_zero, show gluedWienerProcess 2 - gluedWienerProcess 0 = gluedWienerProcess 2 by
      ext ω; simp [gluedWienerProcess_zero]] at h0
  have hW2_pos : stdWienerInfinitePi.real {ω : WienerSeq | 0 < gluedWienerProcess 2 ω} = 1 / 2 := by
    change stdWienerInfinitePi.real (gluedWienerProcess 2 ⁻¹' Set.Ioi 0) = 1 / 2
    rw [measureReal_def, ← Measure.map_apply (measurable_gluedWienerProcess 2) measurableSet_Ioi,
      hW2_law.map_eq, ← measureReal_def]
    exact gaussianReal_real_Ioi_zero two_ne_zero
  have hsplit : {ω : WienerSeq | 0 < gluedWienerProcess 2 ω} =
      {ω : WienerSeq | 0 < gluedWienerProcess 1 ω ∧ 0 < gluedWienerProcess 2 ω} ∪
        {ω : WienerSeq | gluedWienerProcess 1 ω ≤ 0 ∧ 0 < gluedWienerProcess 2 ω} := by
    ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq]; constructor
    · intro h2; rcases lt_or_ge 0 (gluedWienerProcess 1 ω) with h1 | h1
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> exact h2
  have hdisj : Disjoint
      {ω : WienerSeq | 0 < gluedWienerProcess 1 ω ∧ 0 < gluedWienerProcess 2 ω}
      {ω : WienerSeq | gluedWienerProcess 1 ω ≤ 0 ∧ 0 < gluedWienerProcess 2 ω} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ not_lt_of_ge h2.1 h1.1
  have hm2 : MeasurableSet
      {ω : WienerSeq | gluedWienerProcess 1 ω ≤ 0 ∧ 0 < gluedWienerProcess 2 ω} :=
    ((measurable_gluedWienerProcess 1) measurableSet_Iic).inter
      ((measurable_gluedWienerProcess 2) measurableSet_Ioi)
  rw [hsplit, measureReal_union hdisj hm2, probReal_wiener_one_two_pos] at hW2_pos
  linarith

/-- Upper bound `P(W_1 > 0, W_1 + Z > 0) ≤ 0.315` for independent `W_1 ~ N(0, 1)` and
`Z ~ N(0, v)` with `v ≥ 2048`. -/
theorem probReal_indep_gaussian_sum_pos_le {W1 Z : WienerSeq → ℝ} {v : ℝ≥0}
    (hv : 2048 ≤ (v : ℝ)) (hW1 : HasLaw W1 (gaussianReal 0 1) stdWienerInfinitePi)
    (hZ : HasLaw Z (gaussianReal 0 v) stdWienerInfinitePi)
    (hInd : IndepFun W1 Z stdWienerInfinitePi) :
    stdWienerInfinitePi.real {ω : WienerSeq | 0 < W1 ω ∧ 0 < W1 ω + Z ω} ≤ 0.315 := by
  have hv_pos : (0 : ℝ) < v := by linarith
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
  let P_W : Measure WienerSeq := stdWienerInfinitePi
  let E₁ : Set WienerSeq := {ω | 0 < W1 ω ∧ 0 < Z ω}
  let E₂ : Set WienerSeq := {ω | 0 < W1 ω ∧ Z ω ∈ Set.Icc (-5 : ℝ) 0}
  let E₃ : Set WienerSeq := {ω | 5 ≤ ‖W1 ω‖}
  have hsub : {ω : WienerSeq | 0 < W1 ω ∧ 0 < W1 ω + Z ω} ⊆ (E₁ ∪ E₂) ∪ E₃ := by
    intro ω ⟨h1, hsum⟩
    by_cases hZ0 : 0 < Z ω
    · exact Or.inl (Or.inl ⟨h1, hZ0⟩)
    · by_cases h5 : 5 ≤ ‖W1 ω‖
      · exact Or.inr h5
      · have hWlt : W1 ω < 5 := by
          rw [Real.norm_of_nonneg h1.le] at h5; exact not_le.mp h5
        exact Or.inl (Or.inr ⟨h1, by linarith, not_lt.mp hZ0⟩)
  have hE₁ : P_W.real E₁ = 1 / 4 := by
    change P_W.real (W1 ⁻¹' Set.Ioi 0 ∩ Z ⁻¹' Set.Ioi 0) = 1 / 4
    rw [measureReal_def, hInd.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
      ENNReal.toReal_mul,
      ← Measure.map_apply_of_aemeasurable hW1.aemeasurable measurableSet_Ioi, hW1.map_eq,
      ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ioi, hZ.map_eq]
    simp only [← measureReal_def, gaussianReal_real_Ioi_zero one_ne_zero,
      gaussianReal_real_Ioi_zero hv_ne]
    norm_num
  have hIcc_le : (gaussianReal 0 v).real (Set.Icc (-5 : ℝ) 0) ≤ 0.05 := by
    have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv_ne
    have hsplit_cc : Set.Icc (-5 : ℝ) 0 = {(-5 : ℝ)} ∪ Set.Ioc (-5 : ℝ) 0 := by
      ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · intro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, h2⟩
      · rintro (rfl | ⟨h1, h2⟩) <;> constructor <;> linarith
    have hIoc_eq : (gaussianReal 0 v).real (Set.Ioc (-5 : ℝ) 0) =
        cdf (gaussianReal 0 v) 0 - cdf (gaussianReal 0 v) (-5) := by
      have hdiff : Set.Iic (0 : ℝ) \ Set.Iic (-5 : ℝ) = Set.Ioc (-5 : ℝ) 0 := by
        ext x; simp
      rw [← hdiff, measureReal_sdiff (Set.Iic_subset_Iic.mpr (by norm_num)) measurableSet_Iic,
        ← cdf_eq_real, ← cdf_eq_real]
    have h_cdf_le : cdf (gaussianReal 0 v) 0 - cdf (gaussianReal 0 v) (-5) ≤
        (√(2 * Real.pi * (v : ℝ)))⁻¹ * 5 := by
      refine (le_abs_self _).trans ?_
      simpa only [sub_neg_eq_add, zero_add, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)] using
        abs_cdf_gaussianReal_sub_le 0 hv_ne 0 (-5)
    have h100 : (100 : ℝ) ≤ √(2 * Real.pi * (v : ℝ)) := by
      have hpi := Real.pi_gt_three
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hdiv5 : (√(2 * Real.pi * (v : ℝ)))⁻¹ * 5 ≤ 0.05 := by
      rw [← div_eq_inv_mul, div_le_iff₀ (by linarith)]
      nlinarith
    have hnull5 : (gaussianReal 0 v).real {(-5 : ℝ)} = 0 := by
      simp [measureReal_def, measure_singleton]
    have hle_sum : (gaussianReal 0 v).real (Set.Icc (-5 : ℝ) 0) ≤
        (gaussianReal 0 v).real {(-5 : ℝ)} + (gaussianReal 0 v).real (Set.Ioc (-5 : ℝ) 0) := by
      rw [hsplit_cc]; exact measureReal_union_le _ _
    linarith
  have hE₂ : P_W.real E₂ ≤ 0.025 := by
    change P_W.real (W1 ⁻¹' Set.Ioi 0 ∩ Z ⁻¹' Set.Icc (-5) 0) ≤ 0.025
    rw [measureReal_def, hInd.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Icc,
      ENNReal.toReal_mul,
      ← Measure.map_apply_of_aemeasurable hW1.aemeasurable measurableSet_Ioi, hW1.map_eq,
      ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Icc, hZ.map_eq]
    simp only [← measureReal_def, gaussianReal_real_Ioi_zero one_ne_zero]
    nlinarith
  have hE₃ : P_W.real E₃ ≤ 0.04 := by
    have hsq_int : Integrable (fun ω ↦ ‖W1 ω‖ ^ 2) P_W := by
      have hsq : Integrable (fun ω ↦ W1 ω ^ 2) P_W := by
        refine (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
          hW1.aemeasurable).mp ?_
        rw [hW1.map_eq]; exact (memLp_id_gaussianReal 2).integrable_sq
      exact hsq.congr (.of_forall fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
    have hint_eq : ∫ ω, ‖W1 ω‖ ^ 2 ∂P_W = 1 := by
      have hm := integral_map (μ := P_W) hW1.aemeasurable (f := fun x : ℝ ↦ x ^ 2)
        (measurable_id.pow_const 2).aestronglyMeasurable
      rw [hW1.map_eq, TauCeti.Probability.integral_sq_gaussianReal] at hm
      simpa only [Real.norm_eq_abs, sq_abs, NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero] using hm.symm
    have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hsq_int (by norm_num : (0 : ℝ) < 5)
    rw [hint_eq] at hcheb
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans (by
      rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num)
  have hu : P_W.real {ω | 0 < W1 ω ∧ 0 < W1 ω + Z ω} ≤ P_W.real E₁ + P_W.real E₂ + P_W.real E₃ :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by
      linarith [measureReal_union_le (μ := P_W) E₁ E₂]))
  linarith

end Papers.arxiv_2602_15559

end
