module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28336.ConfidenceIntervals
public import Papers.arxiv_2609_28336.NonparametricBias
public import Papers.arxiv_2609_28336.NonparametricClasses
public import Papers.arxiv_2609_28336.ObsCondCoupling
public import Papers.arxiv_2609_28336.PhatConcentration

import Mathlib.Probability.Moments.SubGaussian

/-!
# Bounded Nonparametric Confidence Interval and Shared Tail-Bound Helpers

This module provides shared probability and elementary real-analysis helpers for the nonparametric
confidence interval upper bounds of Section 3.1.2 and Appendix D of Ma, Verchand, Gao, and
Samworth (`arXiv:2609.28336v1`), and formalizes the bounded nonparametric confidence interval:

- `ciBD`: bounded adaptive confidence interval
  $\widehat{\mathrm{CI}}^{(\mathrm{BD})}_{n,a,b,\alpha}$ (`eq:CI-BD`, `main.tex:647`).
- `prop_bounded_CI_coverage`, `ciBD_mem_ciClassNonparam`, `prop_bounded_CI_length`,
  `prop_bounded_CI`: coverage and finite-sample length guarantees (`main.tex:1863`).
- `prop_bounded_CI_asymp`: sharp `+ δ` uniform convergence in probability (`eq:BD-CI-asym-length`,
  `main.tex:616, 1918`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-! ### Shared Probability and Real-Analysis Helpers -/

section SharedHelpers

lemma p_ge_one_sub_eps {P : Measure ℝ} [IsProbabilityMeasure P] {ε₁ ε₂ : ℝ}
    {M : Measure RStar} (hM : M ∈ realisableModel P ε₁ ε₂) :
    1 - ε₁ - ε₂ ≤ M.real (RStar.ofReal '' Set.univ) := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  rw [realisableModel_def] at hM
  rcases hM with ⟨h1, h2, h12, Q, -, rfl⟩
  have hmU : MeasurableSet (RStar.ofReal '' Set.univ : Set RStar) :=
    RStar.measurableEmbedding_ofReal.measurableSet_image.mpr MeasurableSet.univ
  have hmap : (P.map RStar.ofReal) (RStar.ofReal '' Set.univ) = 1 := by
    rw [Measure.map_apply RStar.measurable_ofReal hmU,
      Set.preimage_image_eq Set.univ RStar.ofReal_injective, measure_univ]
  have hge : ENNReal.ofReal (1 - ε₁ - ε₂) ≤
      (ENNReal.ofReal (1 - ε₁ - ε₂) • P.map RStar.ofReal +
        ENNReal.ofReal ε₁ • Measure.dirac RStar.star +
        ENNReal.ofReal ε₂ • Q) (RStar.ofReal '' Set.univ) := by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hmap, mul_one]
    exact le_self_add.trans le_self_add
  rw [← ofReal_measureReal] at hge
  exact (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp hge

lemma measure_ge_one_sub_of_bad_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G B₁ B₂ : Set Ω} (hmG : MeasurableSet G)
    (hsub : Gᶜ ⊆ B₁ ∪ B₂) {β₁ β₂ α : ℝ} (h1 : μ.real B₁ ≤ β₁) (h2 : μ.real B₂ ≤ β₂)
    (hsum : β₁ + β₂ ≤ α) :
    ENNReal.ofReal (1 - α) ≤ μ G := by
  have hbad : μ.real Gᶜ ≤ α :=
    (measureReal_mono hsub).trans ((measureReal_union_le B₁ B₂).trans (by linarith))
  have hgood : 1 - α ≤ μ.real G := by
    have hc := probReal_compl_eq_one_sub (μ := μ) hmG
    linarith
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hgood

lemma measure_ge_one_sub_of_single_bad {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G B : Set Ω} (hmG : MeasurableSet G)
    (hsub : Gᶜ ⊆ B) {α : ℝ} (hB : μ.real B ≤ α) :
    ENNReal.ofReal (1 - α) ≤ μ G :=
  measure_ge_one_sub_of_bad_le μ hmG (hsub.trans Set.subset_union_left) hB
    (show μ.real (∅ : Set Ω) ≤ 0 by simp) (by linarith)

lemma pi_prob_pHat_pos_eq_zero {n : ℕ} (M : Measure RStar) [IsProbabilityMeasure M]
    (hp0 : M.real (RStar.ofReal '' Set.univ) = 0) :
    (Measure.pi fun _ : Fin n ↦ M) {z : Fin n → RStar | 0 < pHat z} = 0 := by
  have hM0 : M (RStar.ofReal '' Set.univ) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top M _)).mp hp0
  have hsub : {z : Fin n → RStar | 0 < pHat z} ⊆
      ⋃ i : Fin n, (Function.eval i) ⁻¹' (RStar.ofReal '' Set.univ) := by
    intro z hz
    change 0 < pHat z at hz
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_preimage, not_exists] at hnot
    have hobs0 : obsSet z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      apply hnot i
      cases hzi : z i with
      | ofReal x => exact ⟨x, trivial, hzi.symm⟩
      | star => rw [mem_obsSet, hzi] at hi; simp at hi
    rw [pHat_def, hobs0] at hz
    simp at hz
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [← Measure.map_apply (measurable_pi_apply i)
    (RStar.measurableEmbedding_ofReal.measurableSet_image.mpr MeasurableSet.univ),
    (measurePreserving_eval (fun _ : Fin n ↦ M) i).map_eq]
  exact hM0

lemma obsSet_card_eq_n_mul_pHat {n : ℕ} (hn : 1 ≤ n) (z : Fin n → RStar) :
    ((obsSet z).card : ℝ) = (n : ℝ) * pHat z := by
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [pHat_def]
  field_simp [hn_pos.ne']

lemma sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]

lemma sqrt_sub_le_sqrt_sub {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    Real.sqrt x - Real.sqrt y ≤ Real.sqrt (x - y) := by
  have h := sqrt_add_le_sqrt_add_sqrt hy (sub_nonneg.mpr hxy)
  rw [add_sub_cancel] at h
  linarith

lemma mul_log_two_div_le_two {u : ℝ} (hu : 0 < u) :
    u * Real.log (2 / u) ≤ 2 := by
  have h1 : Real.log (2 / u) ≤ 2 / u - 1 := Real.log_le_sub_one_of_pos (div_pos two_pos hu)
  have h2 : u * Real.log (2 / u) ≤ u * (2 / u - 1) := mul_le_mul_of_nonneg_left h1 hu.le
  have h3 : u * (2 / u - 1) = 2 - u := by field_simp [hu.ne']
  linarith

lemma pHat_mul_one_sub_le_quarter {n : ℕ} (z : Fin n → RStar) :
    pHat z * (1 - pHat z) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (pHat z - 1 / 2)]

lemma pHatMinus_ge_sub {n : ℕ} (α : ℝ) (z : Fin n → RStar) :
    pHat z - Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) -
      3 * Real.log (6 / α) / n ≤ pHatMinus n α z := by
  rw [pHatMinus_def]; exact le_max_left _ _

lemma pHatMinus_ge_two_ninths_of_window {n : ℕ} (hn : 1 ≤ n) {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hp_lb : 27 * Real.log (6 / α) / n ≤ p) {z : Fin n → RStar}
    (hlo : 2 * p / 3 ≤ pHat z) (hhi : pHat z ≤ 4 * p / 3) :
    2 * p / 9 ≤ pHatMinus n α z := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hL0 : 0 ≤ Real.log (6 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
  have hp0 : 0 ≤ p := le_trans (by positivity) hp_lb
  have hrad_le : 2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n ≤ (p / 3) ^ 2 := by
    have h1 : 1 - pHat z ≤ 1 := by linarith [pHat_nonneg z]
    have h2 : 2 * pHat z * (1 - pHat z) ≤ 3 * p := by
      have hq0 : 0 ≤ pHat z := pHat_nonneg z
      have h10 : 0 ≤ 1 - pHat z := sub_nonneg.mpr (pHat_le_one z)
      calc
        2 * pHat z * (1 - pHat z) ≤ 2 * (4 * p / 3) * 1 := by nlinarith
        _ ≤ 3 * p := by linarith
    have hdiv : Real.log (6 / α) / n ≤ p / 27 := by
      have hp' : 27 * (Real.log (6 / α) / n) ≤ p := by
        simpa [mul_div_assoc] using hp_lb
      linarith
    calc
      2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n
        ≤ (3 * p) * (Real.log (6 / α) / n) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ (3 * p) * (p / 27) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (p / 3) ^ 2 := by ring
  have hsq : Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) ≤ p / 3 := by
    calc
      Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n)
        ≤ Real.sqrt ((p / 3) ^ 2) := Real.sqrt_le_sqrt hrad_le
      _ = p / 3 := Real.sqrt_sq (by positivity)
  have hlin : 3 * Real.log (6 / α) / n ≤ p / 9 := by
    have hp' : 27 * (Real.log (6 / α) / n) ≤ p := by
      simpa [mul_div_assoc] using hp_lb
    have h3 : 3 * Real.log (6 / α) / n = 3 * (Real.log (6 / α) / n) := by ring
    linarith
  linarith [pHatMinus_ge_sub α z]

lemma subgaussian_pi_mean_tail {κ : Type} [Fintype κ] [Nonempty κ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μY : ℝ} {c : ℝ≥0}
    (hsg : HasSubgaussianMGF (fun x : ℝ ↦ x - μY) c ν) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ ↦ ν)
        {y : κ → ℝ | t < |(∑ i : κ, y i) / (Fintype.card κ : ℝ) - μY|} ≤
      ENNReal.ofReal
        (2 * Real.exp (-(Fintype.card κ : ℝ) * t ^ 2 / (2 * (c : ℝ)))) := by
  let μ : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ ν
  have hk_pos : (0 : ℝ) < Fintype.card κ := by positivity
  let X : κ → (κ → ℝ) → ℝ := fun i y ↦ y i - μY
  have hX_indep : iIndepFun X μ :=
    (iIndepFun_pi (μ := fun _ : κ ↦ ν) fun _ ↦ aemeasurable_id).comp
      (fun _ x ↦ x - μY) fun _ ↦ measurable_id.sub_const μY
  have hX_sg : ∀ i ∈ (Finset.univ : Finset κ), HasSubgaussianMGF (X i) c μ := fun i _ ↦ by
    have hmp := measurePreserving_eval (fun _ : κ ↦ ν) i
    have hcomp : HasSubgaussianMGF ((fun x : ℝ ↦ x - μY) ∘ Function.eval i) c μ := by
      refine ⟨?_, ?_⟩
      · intro s
        have h1 : Integrable (fun ω ↦ Real.exp (s * (ω - μY))) (μ.map (Function.eval i)) :=
          hmp.map_eq.symm ▸ hsg.integrable_exp_mul s
        have hme : AEMeasurable (Function.eval i : (κ → ℝ) → ℝ) μ :=
          (measurable_pi_apply i).aemeasurable
        exact (integrable_map_measure h1.aestronglyMeasurable hme).mp h1
      · intro s
        have h2 := hsg.mgf_le s
        have hmgf : mgf ((fun x : ℝ ↦ x - μY) ∘ Function.eval i) μ s =
            mgf (fun x : ℝ ↦ x - μY) ν s := by
          rw [mgf, mgf, ← hmp.map_eq,
            integral_map (measurable_pi_apply i).aemeasurable
              (((measurable_id.sub_const μY).const_mul s).exp.aestronglyMeasurable)]
          rfl
        rwa [hmgf]
    exact hcomp
  have hsum_c : (((∑ _i ∈ (Finset.univ : Finset κ), c) : ℝ≥0) : ℝ) =
      (Fintype.card κ : ℝ) * (c : ℝ) := by
    push_cast; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum_eq : ∀ y : κ → ℝ,
      (∑ i ∈ (Finset.univ : Finset κ), X i y) =
        (Fintype.card κ : ℝ) * ((∑ i : κ, y i) / (Fintype.card κ : ℝ) - μY) := fun y ↦ by
    dsimp [X]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hk_pos.ne']
  have hpos : μ.real {y : κ → ℝ | (Fintype.card κ : ℝ) * t ≤ ∑ i : κ, X i y} ≤
      Real.exp (-(Fintype.card κ : ℝ) * t ^ 2 / (2 * (c : ℝ))) := by
    have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_indep hX_sg
      (ε := (Fintype.card κ : ℝ) * t) (mul_nonneg hk_pos.le ht)
    rw [hsum_c] at h1
    refine h1.trans_eq ?_
    congr 1
    by_cases hc0 : (c : ℝ) = 0
    · simp [hc0]
    · field_simp [hk_pos.ne', hc0]
  have hneg : μ.real {y : κ → ℝ | (Fintype.card κ : ℝ) * t ≤ ∑ i : κ, -X i y} ≤
      Real.exp (-(Fintype.card κ : ℝ) * t ^ 2 / (2 * (c : ℝ))) := by
    have hneg_indep : iIndepFun (fun i y ↦ -X i y) μ :=
      hX_indep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
    have hneg_sg : ∀ i ∈ (Finset.univ : Finset κ), HasSubgaussianMGF (fun y ↦ -X i y) c μ :=
      fun i hi ↦ (hX_sg i hi).neg
    have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hneg_indep hneg_sg
      (ε := (Fintype.card κ : ℝ) * t) (mul_nonneg hk_pos.le ht)
    rw [hsum_c] at h1
    refine h1.trans_eq ?_
    congr 1
    by_cases hc0 : (c : ℝ) = 0
    · simp [hc0]
    · field_simp [hk_pos.ne', hc0]
  have hsub : {y : κ → ℝ | t < |(∑ i : κ, y i) / (Fintype.card κ : ℝ) - μY|} ⊆
      {y | (Fintype.card κ : ℝ) * t ≤ ∑ i : κ, X i y} ∪
      {y | (Fintype.card κ : ℝ) * t ≤ ∑ i : κ, -X i y} := by
    intro y hy
    change t < |(∑ i : κ, y i) / (Fintype.card κ : ℝ) - μY| at hy
    have hmul : (Fintype.card κ : ℝ) * t ≤ |∑ i : κ, X i y| := by
      rw [hsum_eq y, abs_mul, abs_of_pos hk_pos]
      exact mul_le_mul_of_nonneg_left hy.le hk_pos.le
    rcases le_abs.mp hmul with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [Finset.sum_neg_distrib] using h)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    μ.real {y : κ → ℝ | t < |(∑ i : κ, y i) / (Fintype.card κ : ℝ) - μY|}
      ≤ μ.real ({y | (Fintype.card κ : ℝ) * t ≤ ∑ i : κ, X i y} ∪
          {y | (Fintype.card κ : ℝ) * t ≤ ∑ i : κ, -X i y}) := measureReal_mono hsub
    _ ≤ μ.real {y | (Fintype.card κ : ℝ) * t ≤ ∑ i : κ, X i y} +
          μ.real {y | (Fintype.card κ : ℝ) * t ≤ ∑ i : κ, -X i y} := measureReal_union_le _ _
    _ ≤ Real.exp (-(Fintype.card κ : ℝ) * t ^ 2 / (2 * (c : ℝ))) +
          Real.exp (-(Fintype.card κ : ℝ) * t ^ 2 / (2 * (c : ℝ))) := add_le_add hpos hneg
    _ = 2 * Real.exp (-(Fintype.card κ : ℝ) * t ^ 2 / (2 * (c : ℝ))) := by ring

lemma tendsto_two_mul_exp_neg_mul_nat {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ 2 * Real.exp (-2 * (n : ℝ) * t ^ 2)) atTop (𝓝 0) := by
  have hc : 0 < 2 * t ^ 2 := by positivity
  have h1 : Tendsto (fun n : ℕ ↦ -(2 * t ^ 2) * (n : ℝ)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-2 * (n : ℝ) * t ^ 2)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ Real.exp (-2 * (n : ℝ) * t ^ 2)) =
        fun n : ℕ ↦ Real.exp (-(2 * t ^ 2) * (n : ℝ)) := by
      ext n; congr 1; ring
    rw [heq]
    exact Real.tendsto_exp_atBot.comp h1
  simpa using h2.const_mul 2

end SharedHelpers

/-! ### Bounded Nonparametric Confidence Interval (`eq:CI-BD`) -/

section BoundedCI

/-- Bounded nonparametric confidence interval
$\widehat{\mathrm{CI}}^{(\mathrm{BD})}_{n,a,b,\alpha}$ (`eq:CI-BD`, `main.tex:647`), guarded
by `(⊥, ⊤)` when `pHat z = 0`. -/
def ciBD (n : ℕ) (a b α : ℝ) : ConfidenceInterval n where
  lower z :=
    if pHat z = 0 then ⊥
    else ((pHatMinus n α z * xBar z + (1 - pHatMinus n α z) * a -
      (b - a) * Real.sqrt (Real.log (4 / α) / (2 * n * pHat z)) : ℝ) : EReal)
  upper z :=
    if pHat z = 0 then ⊤
    else ((pHatMinus n α z * xBar z + (1 - pHatMinus n α z) * b +
      (b - a) * Real.sqrt (Real.log (4 / α) / (2 * n * pHat z)) : ℝ) : EReal)
  measurable_lower := by
    have hm0 : MeasurableSet {z : Fin n → RStar | pHat z = 0} :=
      measurable_pHat (measurableSet_singleton 0)
    have hrad : Measurable (fun z : Fin n → RStar ↦
        (b - a) * Real.sqrt (Real.log (4 / α) / (2 * n * pHat z))) :=
      measurable_const.mul
        ((measurable_const.div (measurable_const.mul measurable_pHat)).sqrt)
    have hreal : Measurable (fun z : Fin n → RStar ↦
        pHatMinus n α z * xBar z + (1 - pHatMinus n α z) * a -
          (b - a) * Real.sqrt (Real.log (4 / α) / (2 * n * pHat z))) :=
      (((measurable_pHatMinus α).mul measurable_xBar).add
        ((measurable_const.sub (measurable_pHatMinus α)).mul measurable_const)).sub hrad
    exact Measurable.ite hm0 measurable_const (continuous_coe_real_ereal.measurable.comp hreal)
  measurable_upper := by
    have hm0 : MeasurableSet {z : Fin n → RStar | pHat z = 0} :=
      measurable_pHat (measurableSet_singleton 0)
    have hrad : Measurable (fun z : Fin n → RStar ↦
        (b - a) * Real.sqrt (Real.log (4 / α) / (2 * n * pHat z))) :=
      measurable_const.mul
        ((measurable_const.div (measurable_const.mul measurable_pHat)).sqrt)
    have hreal : Measurable (fun z : Fin n → RStar ↦
        pHatMinus n α z * xBar z + (1 - pHatMinus n α z) * b +
          (b - a) * Real.sqrt (Real.log (4 / α) / (2 * n * pHat z))) :=
      (((measurable_pHatMinus α).mul measurable_xBar).add
        ((measurable_const.sub (measurable_pHatMinus α)).mul measurable_const)).add hrad
    exact Measurable.ite hm0 measurable_const (continuous_coe_real_ereal.measurable.comp hreal)

lemma ciBD_lower_def (n : ℕ) (a b α : ℝ) (z : Fin n → RStar) :
    (ciBD n a b α).lower z =
      if pHat z = 0 then ⊥
      else ((pHatMinus n α z * xBar z + (1 - pHatMinus n α z) * a -
        (b - a) * Real.sqrt (Real.log (4 / α) / (2 * n * pHat z)) : ℝ) : EReal) := by
  rfl

lemma ciBD_upper_def (n : ℕ) (a b α : ℝ) (z : Fin n → RStar) :
    (ciBD n a b α).upper z =
      if pHat z = 0 then ⊤
      else ((pHatMinus n α z * xBar z + (1 - pHatMinus n α z) * b +
        (b - a) * Real.sqrt (Real.log (4 / α) / (2 * n * pHat z)) : ℝ) : EReal) := by
  rfl

lemma ciBD_length_of_pos {n : ℕ} {a b α : ℝ} {z : Fin n → RStar} (hz : pHat z ≠ 0) :
    (ciBD n a b α).length z =
      ENNReal.ofReal ((b - a) * (1 - pHatMinus n α z) +
        2 * (b - a) * Real.sqrt (Real.log (4 / α) / (2 * n * pHat z))) := by
  rw [ConfidenceInterval.length_def, ciBD_lower_def, ciBD_upper_def]
  simp only [hz, ↓reduceIte, intervalLength_coe_coe]
  congr 1; ring

/-- Coverage half of the bounded nonparametric proposition (`main.tex:1863`). -/
theorem prop_bounded_CI_coverage {n : ℕ} (hn : 1 ≤ n) {a b θ α : ℝ} (hab : a ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {ε₁ ε₂ : ℝ} (_hε : (ε₁, ε₂) ∈ epsFull)
    {P : Measure ℝ} (hP : P ∈ pBd θ a b)
    {M : Measure RStar} (hM : M ∈ realisableModel P ε₁ ε₂) :
    ENNReal.ofReal (1 - α) ≤
      (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciBD n a b α).set z} := by
  have hP' := hP
  rw [mem_pBd_iff] at hP'
  rcases hP' with ⟨hPprob, hPsupp, -⟩
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
  let p : ℝ := M.real (RStar.ofReal '' Set.univ)
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := M) (s := RStar.ofReal '' Set.univ)) with
    hp0 | hp_pos
  · have hnull : μ {z : Fin n → RStar | 0 < pHat z} = 0 := pi_prob_pHat_pos_eq_zero M hp0.symm
    have hsub : {z : Fin n → RStar | θ ∈ (ciBD n a b α).set z}ᶜ ⊆
        {z : Fin n → RStar | 0 < pHat z} := by
      intro z hz
      by_contra hnot
      change ¬ 0 < pHat z at hnot
      have hz0 : pHat z = 0 := le_antisymm (not_lt.mp hnot) (pHat_nonneg z)
      apply hz
      change θ ∈ (ciBD n a b α).set z
      rw [ConfidenceInterval.mem_set_iff, ciBD_lower_def, ciBD_upper_def]
      simp only [hz0, ↓reduceIte]
      exact ⟨bot_le, le_top⟩
    have hc0 : μ.real {z : Fin n → RStar | θ ∈ (ciBD n a b α).set z}ᶜ = 0 := by
      rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]
    have h1 : μ.real {z : Fin n → RStar | θ ∈ (ciBD n a b α).set z} = 1 := by
      have hc := probReal_compl_eq_one_sub (μ := μ) ((ciBD n a b α).measurableSet_mem θ)
      linarith
    rw [← ofReal_measureReal, h1]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hM_mnar : M ∈ mnar P := realisableModel_subset_mnar P ε₁ ε₂ hM
    let ν₀ : Measure ℝ := obsCondMeasure M
    have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_obsCondMeasure M hp_pos
    let μY : ℝ := ∫ y, y ∂ν₀
    have hbias := bounded_rv_bias hP hM_mnar
    dsimp only at hbias
    have hnu_supp : ν₀ (Set.Icc a b)ᶜ = 0 := by
      have hle : ν₀ (Set.Icc a b)ᶜ ≤ (ENNReal.ofReal p)⁻¹ * P (Set.Icc a b)ᶜ := by
        simpa [ν₀, p] using obsCondMeasure_le_smul hM_mnar (Set.Icc a b)ᶜ
      rw [hPsupp, mul_zero] at hle
      exact le_antisymm hle bot_le
    let B₀ : Set (Fin n → RStar) := {z : Fin n → RStar | 0 < pHat z ∧ (xBar z < a ∨ b < xBar z)}
    have hB0_null : μ B₀ = 0 := by
      have hM_out : M (RStar.ofReal '' (Set.Icc a b)ᶜ) = 0 := by
        have h1 : ν₀ (Set.Icc a b)ᶜ =
            (ENNReal.ofReal p)⁻¹ * M (RStar.ofReal '' (Set.Icc a b)ᶜ) :=
          obsCondMeasure_apply M (Set.Icc a b)ᶜ
        rw [hnu_supp] at h1
        have hinv_ne : (ENNReal.ofReal p)⁻¹ ≠ 0 := by simp [ENNReal.inv_eq_zero]
        exact (mul_eq_zero.mp h1.symm).resolve_left hinv_ne
      have hsub : B₀ ⊆ ⋃ i : Fin n, (Function.eval i) ⁻¹' (RStar.ofReal '' (Set.Icc a b)ᶜ) := by
        intro z ⟨hz_pos, hbad⟩
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_preimage, not_exists] at hnot
        have hobs_ne : (obsSet z).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [pHat_def, hemp] at hz_pos; simp at hz_pos
        have hcard_pos : (0 : ℝ) < (obsSet z).card := Nat.cast_pos.mpr hobs_ne.card_pos
        have hmem_all : ∀ i ∈ obsSet z, a ≤ (z i).toReal ∧ (z i).toReal ≤ b := fun i hi ↦ by
          cases hzi : z i with
          | star => rw [mem_obsSet, hzi] at hi; simp at hi
          | ofReal x =>
            have hx : x ∈ Set.Icc a b := by
              by_contra hxc
              exact hnot i ⟨x, hxc, hzi.symm⟩
            simpa [RStar.toReal_ofReal] using hx
        have hsum_lo : ((obsSet z).card : ℝ) * a ≤ ∑ i ∈ obsSet z, (z i).toReal := by
          calc
            ((obsSet z).card : ℝ) * a = ∑ _i ∈ obsSet z, a := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ i ∈ obsSet z, (z i).toReal :=
              Finset.sum_le_sum fun i hi ↦ (hmem_all i hi).1
        have hsum_hi : ∑ i ∈ obsSet z, (z i).toReal ≤ ((obsSet z).card : ℝ) * b := by
          calc
            ∑ i ∈ obsSet z, (z i).toReal ≤ ∑ _i ∈ obsSet z, b :=
              Finset.sum_le_sum fun i hi ↦ (hmem_all i hi).2
            _ = ((obsSet z).card : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]
        have hxlo : a ≤ xBar z := by rw [xBar_def, le_div_iff₀ hcard_pos]; linarith
        have hxhi : xBar z ≤ b := by rw [xBar_def, div_le_iff₀ hcard_pos]; linarith
        rcases hbad with h | h <;> linarith
      refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
      have hm_out : MeasurableSet (RStar.ofReal '' (Set.Icc a b)ᶜ) :=
        RStar.measurableEmbedding_ofReal.measurableSet_image.mpr measurableSet_Icc.compl
      rw [← Measure.map_apply (measurable_pi_apply i) hm_out,
        (measurePreserving_eval (fun _ : Fin n ↦ M) i).map_eq]
      exact hM_out
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hθ : θ = a := by
        have hm := mem_pBd_mean_mem_Icc hP; linarith [hm.1, hm.2]
      have hsub : {z : Fin n → RStar | θ ∈ (ciBD n a a α).set z}ᶜ ⊆ B₀ := by
        intro z hz
        by_contra hnot
        apply hz
        change θ ∈ (ciBD n a a α).set z
        rw [ConfidenceInterval.mem_set_iff, ciBD_lower_def, ciBD_upper_def]
        by_cases hz0 : pHat z = 0
        · simp only [hz0, ↓reduceIte]; exact ⟨bot_le, le_top⟩
        · simp only [hz0, ↓reduceIte]
          have hzpos : 0 < pHat z := lt_of_le_of_ne (pHat_nonneg z) (Ne.symm hz0)
          have hxab : a ≤ xBar z ∧ xBar z ≤ a := by
            by_contra h
            push Not at h
            exact hnot ⟨hzpos, by
              by_cases h1 : xBar z < a
              · exact Or.inl h1
              · exact Or.inr (h (not_lt.mp h1))⟩
          have hxa : xBar z = a := le_antisymm hxab.2 hxab.1
          simp only [hθ, hxa, sub_self, zero_mul, sub_zero, add_zero, EReal.coe_le_coe_iff]
          constructor <;> linarith
      have hc0 : μ.real {z : Fin n → RStar | θ ∈ (ciBD n a a α).set z}ᶜ = 0 := by
        rw [measureReal_def, measure_mono_null hsub hB0_null, ENNReal.toReal_zero]
      have h1 : μ.real {z : Fin n → RStar | θ ∈ (ciBD n a a α).set z} = 1 := by
        have hc := probReal_compl_eq_one_sub (μ := μ) ((ciBD n a a α).measurableSet_mem θ)
        linarith
      rw [← ofReal_measureReal, h1]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · let B₁ : Set (Fin n → RStar) :=
        {z : Fin n → RStar |
          Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) +
            3 * Real.log (6 / α) / n < |pHat z - p|}
      let r : ℕ → ℝ := fun k ↦ (b - a) * Real.sqrt (Real.log (4 / α) / (2 * k))
      let B₂ : Set (Fin n → RStar) :=
        {z : Fin n → RStar | 0 < pHat z ∧ r (obsSet z).card < |xBar z - μY|}
      have hB1 : μ.real B₁ ≤ α / 3 := empirical_bernstein_pHat hn hα0 hα1 M
      have hB2 : μ.real B₂ ≤ α / 2 := by
        have hcond : ∀ (κ : Type) [Fintype κ] [Nonempty κ],
            (Measure.pi fun _ : κ ↦ ν₀)
                {y : κ → ℝ | r (Fintype.card κ) <
                  |(∑ i : κ, y i) / (Fintype.card κ : ℝ) - μY|} ≤ ENNReal.ofReal (α / 2) := by
          intro κ _ _
          have hsg := hasSubgaussianMGF_of_mem_Icc (a := a) (b := b) (μ := ν₀)
            measurable_id.aemeasurable (ae_iff.mpr hnu_supp)
          have hsg' : HasSubgaussianMGF (fun x : ℝ ↦ x - μY) ((‖b - a‖₊ / 2) ^ 2) ν₀ := by
            simpa [μY] using hsg
          have hr_nn : 0 ≤ r (Fintype.card κ) :=
            mul_nonneg (sub_nonneg.mpr hlt.le) (Real.sqrt_nonneg _)
          refine (subgaussian_pi_mean_tail hsg' hr_nn).trans (ENNReal.ofReal_le_ofReal ?_)
          have hba : 0 < b - a := sub_pos.mpr hlt
          have hk_pos : (0 : ℝ) < Fintype.card κ := by positivity
          have hL4 : 0 ≤ Real.log (4 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
          have hc_val : (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (b - a) ^ 2 / 4 := by
            push_cast [Real.norm_of_nonneg hba.le]; ring
          have hr_sq : (r (Fintype.card κ)) ^ 2 =
              (b - a) ^ 2 * (Real.log (4 / α) / (2 * (Fintype.card κ : ℝ))) := by
            dsimp [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hexp_eq : -(Fintype.card κ : ℝ) * (r (Fintype.card κ)) ^ 2 /
              (2 * (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) = -Real.log (4 / α) := by
            rw [hc_val, hr_sq]; field_simp [hk_pos.ne', hba.ne']; ring
          rw [hexp_eq, Real.exp_neg, Real.exp_log (by positivity), inv_div]
          linarith
        have hpi := pi_prob_xBar_bad_le (n := n) M hp_pos r (α / 2) hcond
        rw [← ofReal_measureReal] at hpi
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpi
      have hsub : {z : Fin n → RStar | θ ∈ (ciBD n a b α).set z}ᶜ ⊆ B₁ ∪ (B₂ ∪ B₀) := by
        intro z hz
        by_contra hnot
        simp only [Set.mem_union, not_or] at hnot
        rcases hnot with ⟨h1, h2, h0⟩
        apply hz
        change θ ∈ (ciBD n a b α).set z
        rw [ConfidenceInterval.mem_set_iff, ciBD_lower_def, ciBD_upper_def]
        by_cases hz0 : pHat z = 0
        · simp only [hz0, ↓reduceIte]; exact ⟨bot_le, le_top⟩
        · simp only [hz0, ↓reduceIte, EReal.coe_le_coe_iff]
          have hzpos : 0 < pHat z := lt_of_le_of_ne (pHat_nonneg z) (Ne.symm hz0)
          have hgood1 : |pHat z - p| ≤
              Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) +
                3 * Real.log (6 / α) / n := not_lt.mp h1
          have hp_minus_le : pHatMinus n α z ≤ p := pHatMinus_le_of_good hp_pos.le hgood1
          have hdev : |xBar z - μY| ≤ r (obsSet z).card := by
            by_contra hgt; push Not at hgt; exact h2 ⟨hzpos, hgt⟩
          have hxab : a ≤ xBar z ∧ xBar z ≤ b := by
            by_contra h
            push Not at h
            exact h0 ⟨hzpos, by
              by_cases hlt1 : xBar z < a
              · exact Or.inl hlt1
              · exact Or.inr (h (not_lt.mp hlt1))⟩
          have hrad_eq : r (obsSet z).card =
              (b - a) * Real.sqrt (Real.log (4 / α) / (2 * n * pHat z)) := by
            dsimp [r]; rw [obsSet_card_eq_n_mul_pHat hn z]; ring_nf
          have hrad_nn : 0 ≤ (b - a) * Real.sqrt (Real.log (4 / α) / (2 * n * pHat z)) :=
            mul_nonneg (sub_nonneg.mpr hlt.le) (Real.sqrt_nonneg _)
          have hp1 : p ≤ 1 := measureReal_le_one
          rw [hrad_eq, abs_sub_le_iff] at hdev
          have hlo : pHatMinus n α z * xBar z + (1 - pHatMinus n α z) * a -
              (b - a) * Real.sqrt (Real.log (4 / α) / (2 * n * pHat z)) ≤ θ := by
            have hstep1 : pHatMinus n α z * xBar z + (1 - pHatMinus n α z) * a ≤
                p * xBar z + (1 - p) * a := by
              nlinarith [hxab.1, hp_minus_le]
            have hstep2 : p * xBar z -
                (b - a) * Real.sqrt (Real.log (4 / α) / (2 * n * pHat z)) ≤ p * μY := by
              nlinarith [hdev.1, hp_pos, hp1, hrad_nn]
            linarith [hbias.1]
          have hhi : θ ≤ pHatMinus n α z * xBar z + (1 - pHatMinus n α z) * b +
              (b - a) * Real.sqrt (Real.log (4 / α) / (2 * n * pHat z)) := by
            have hstep1 : p * xBar z + (1 - p) * b ≤
                pHatMinus n α z * xBar z + (1 - pHatMinus n α z) * b := by
              nlinarith [hxab.2, hp_minus_le]
            have hstep2 : p * μY ≤ p * xBar z +
                (b - a) * Real.sqrt (Real.log (4 / α) / (2 * n * pHat z)) := by
              nlinarith [hdev.2, hp_pos, hp1, hrad_nn]
            linarith [hbias.2]
          exact ⟨hlo, hhi⟩
      have hB20 : μ.real (B₂ ∪ B₀) ≤ α / 2 := by
        have h0r : μ.real B₀ = 0 := by rw [measureReal_def, hB0_null, ENNReal.toReal_zero]
        exact (measureReal_union_le B₂ B₀).trans (by linarith)
      exact measure_ge_one_sub_of_bad_le μ ((ciBD n a b α).measurableSet_mem θ) hsub hB1 hB20
        (by linarith)

/-- Membership of `ciBD` in `ciClassNonparam n α (pBdAll a b) epsFull`. -/
lemma ciBD_mem_ciClassNonparam {n : ℕ} (hn : 1 ≤ n) {a b α : ℝ} (hab : a ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ciBD n a b α ∈ ciClassNonparam n α (pBdAll a b) epsFull := by
  rw [mem_ciClassNonparam_iff]
  intro P hP _ ε₁ ε₂ hε M hM
  rw [mem_pBdAll_iff] at hP
  rcases hP with ⟨θ, -, hPθ⟩
  have hmean : (∫ x, x ∂P) = θ := (mem_pBd_iff.mp hPθ).2.2
  rw [hmean]
  exact prop_bounded_CI_coverage hn hab hα0 hα1 hε hPθ hM

/-- Length half of the bounded nonparametric proposition (`main.tex:1868`). -/
theorem prop_bounded_CI_length {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {a b θ : ℝ}, a ≤ b →
      ∀ {ε₁ ε₂ : ℝ}, (ε₁, ε₂) ∈ epsFull →
      ε₁ + ε₂ ≤ 1 - 8 * Real.log (4 / α) / n →
      ∀ {P : Measure ℝ}, P ∈ pBd θ a b →
      ∀ {M : Measure RStar}, M ∈ realisableModel P ε₁ ε₂ →
        ENNReal.ofReal (1 - α / 2) ≤
          (Measure.pi fun _ : Fin n ↦ M)
            {z | (ciBD n a b α).length z ≤
              ENNReal.ofReal (C * (b - a) * (1 / Real.sqrt n + ε₁ + ε₂))} := by
  let L4 : ℝ := Real.log (4 / α)
  let L6 : ℝ := Real.log (6 / α)
  have hL4_pos : 0 < L4 := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hL6_pos : 0 < L6 := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  let C : ℝ := 3 + Real.sqrt (L4 / 2) + Real.sqrt (L6 / 2) + 3 * L6 + 2 * Real.sqrt (2 * L4)
  refine ⟨C, by positivity, ?_⟩
  intro n hn a b θ hab ε₁ ε₂ hε hε_le P hP M hM
  have : IsProbabilityMeasure P := (mem_pBd_iff.mp hP).1
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
  let p : ℝ := M.real (RStar.ofReal '' Set.univ)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_ge_eps : 1 - ε₁ - ε₂ ≤ p := p_ge_one_sub_eps hM
  have hp_lb : 8 * L4 / n ≤ p := by linarith
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lb
  let B₃ : Set (Fin n → RStar) := {z | pHat z ≤ (1 - 1 / 2) * p}
  let B₄ : Set (Fin n → RStar) := {z | pHat z ≤ p - Real.sqrt (L4 / (2 * n))}
  have hB₃ : μ.real B₃ ≤ α / 4 := by
    refine (chernoff_pHat_lower hn M (by norm_num)).trans ?_
    have hexp : -(n : ℝ) * p * (1 / 2 : ℝ) ^ 2 / 2 ≤ -L4 := by
      have hnp : 8 * L4 ≤ (n : ℝ) * p := by rw [div_le_iff₀ hn_pos] at hp_lb; linarith
      nlinarith
    calc
      Real.exp (-(n : ℝ) * p * (1 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (-L4) :=
        Real.exp_le_exp.mpr hexp
      _ = α / 4 := by dsimp [L4]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hB₄ : μ.real B₄ ≤ α / 4 := by
    refine (hoeffding_pHat_le hn M (Real.sqrt_nonneg _)).trans ?_
    have hsq : Real.sqrt (L4 / (2 * n)) ^ 2 = L4 / (2 * n) := Real.sq_sqrt (by positivity)
    have hexp : -2 * (n : ℝ) * Real.sqrt (L4 / (2 * n)) ^ 2 = -L4 := by
      rw [hsq]; field_simp [hn_pos.ne']
    rw [hexp]
    dsimp [L4]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let G : Set (Fin n → RStar) :=
    {z | (ciBD n a b α).length z ≤ ENNReal.ofReal (C * (b - a) * (1 / Real.sqrt n + ε₁ + ε₂))}
  have hmG : MeasurableSet G := (ciBD n a b α).measurable_length measurableSet_Iic
  have hsub : Gᶜ ⊆ B₃ ∪ B₄ := by
    intro z hz
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨h3, h4⟩
    change ¬ pHat z ≤ (1 - 1 / 2) * p at h3
    change ¬ pHat z ≤ p - Real.sqrt (L4 / (2 * n)) at h4
    push Not at h3 h4
    have hpHat_ge : p / 2 < pHat z := by linarith
    have hpHat_pos : 0 < pHat z := lt_trans (by positivity) hpHat_ge
    apply hz
    change (ciBD n a b α).length z ≤ _
    rw [ciBD_length_of_pos hpHat_pos.ne']
    refine ENNReal.ofReal_le_ofReal ?_
    have h1_sub_p : 1 - p ≤ ε₁ + ε₂ := by linarith
    have h1_n_le : (1 : ℝ) / n ≤ 1 / Real.sqrt n := by
      have hsq_le : Real.sqrt n ≤ n := by
        calc
          Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
          _ = n := Real.sqrt_sq hn_pos.le
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn_pos) hsq_le
    have hterm1 : 1 - pHatMinus n α z ≤
        (ε₁ + ε₂) + (Real.sqrt (L4 / 2) + Real.sqrt (L6 / 2) + 3 * L6) * (1 / Real.sqrt n) := by
      have hq4 : 2 * pHat z * (1 - pHat z) * L6 / n ≤ L6 / (2 * n) := by
        have hq := pHat_mul_one_sub_le_quarter z
        have : 2 * pHat z * (1 - pHat z) * L6 ≤ (1 / 2) * L6 := by nlinarith
        calc
          2 * pHat z * (1 - pHat z) * L6 / n ≤ ((1 / 2) * L6) / n :=
            div_le_div_of_nonneg_right this hn_pos.le
          _ = L6 / (2 * n) := by ring
      have hsq6 : Real.sqrt (2 * pHat z * (1 - pHat z) * L6 / n) ≤
          Real.sqrt (L6 / 2) * (1 / Real.sqrt n) := by
        calc
          Real.sqrt (2 * pHat z * (1 - pHat z) * L6 / n)
            ≤ Real.sqrt (L6 / (2 * n)) := Real.sqrt_le_sqrt hq4
          _ = Real.sqrt ((L6 / 2) / n) := by congr 1; ring
          _ = Real.sqrt (L6 / 2) / Real.sqrt n := Real.sqrt_div (by positivity) n
          _ = Real.sqrt (L6 / 2) * (1 / Real.sqrt n) := by ring
      have hsq4 : Real.sqrt (L4 / (2 * n)) = Real.sqrt (L4 / 2) * (1 / Real.sqrt n) := by
        rw [show L4 / (2 * n) = (L4 / 2) / n by ring, Real.sqrt_div (by positivity) n]; ring
      have h3L6 : 3 * L6 / n ≤ 3 * L6 * (1 / Real.sqrt n) := by
        rw [show 3 * L6 / n = 3 * L6 * (1 / n) by ring]
        exact mul_le_mul_of_nonneg_left h1_n_le (by positivity)
      linarith [pHatMinus_ge_sub α z]
    have hterm2 : 2 * Real.sqrt (L4 / (2 * n * pHat z)) ≤
        2 * Real.sqrt (2 * L4) * (1 / Real.sqrt n) + 2 * (ε₁ + ε₂) := by
      have hdiv : L4 / (2 * n * pHat z) ≤ L4 / (n * p) :=
        div_le_div_of_nonneg_left hL4_pos.le (mul_pos hn_pos hp_pos) (by nlinarith)
      rcases le_or_gt (1 / 2 : ℝ) p with hp_half | hp_half
      · have hdiv2 : L4 / (n * p) ≤ (2 * L4) / n := by
          rw [div_le_div_iff₀ (mul_pos hn_pos hp_pos) hn_pos]
          nlinarith [mul_pos hL4_pos hn_pos]
        have hsq : Real.sqrt (L4 / (2 * n * pHat z)) ≤
            Real.sqrt (2 * L4) * (1 / Real.sqrt n) := by
          calc
            Real.sqrt (L4 / (2 * n * pHat z))
              ≤ Real.sqrt ((2 * L4) / n) := Real.sqrt_le_sqrt (hdiv.trans hdiv2)
            _ = Real.sqrt (2 * L4) / Real.sqrt n := Real.sqrt_div (by positivity) n
            _ = Real.sqrt (2 * L4) * (1 / Real.sqrt n) := by ring
        have hε_nn : 0 ≤ ε₁ + ε₂ := by
          rw [mem_epsFull_iff] at hε; linarith [hε.1, hε.2.1]
        linarith
      · have hnp : 8 * L4 ≤ (n : ℝ) * p := by rw [div_le_iff₀ hn_pos] at hp_lb; linarith
        have hdiv2 : L4 / (n * p) ≤ 1 / 4 := by
          rw [div_le_iff₀ (mul_pos hn_pos hp_pos)]; linarith
        have hsq : Real.sqrt (L4 / (2 * n * pHat z)) ≤ 1 / 2 := by
          calc
            Real.sqrt (L4 / (2 * n * pHat z)) ≤ Real.sqrt (1 / 4) :=
              Real.sqrt_le_sqrt (hdiv.trans hdiv2)
            _ = 1 / 2 := by
                rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hε_gt : (1 / 2 : ℝ) < ε₁ + ε₂ := by linarith
        have hnn : 0 ≤ 2 * Real.sqrt (2 * L4) * (1 / Real.sqrt n) := by positivity
        linarith
    have hsum : (1 - pHatMinus n α z) + 2 * Real.sqrt (L4 / (2 * n * pHat z)) ≤
        C * (1 / Real.sqrt n + ε₁ + ε₂) := by
      have hε_nn : 0 ≤ ε₁ + ε₂ := by rw [mem_epsFull_iff] at hε; linarith [hε.1, hε.2.1]
      have hsqn_nn : 0 ≤ 1 / Real.sqrt n := by positivity
      have hC1 : 3 ≤ C := by
        dsimp [C]
        linarith [Real.sqrt_nonneg (L4 / 2), Real.sqrt_nonneg (L6 / 2), hL6_pos,
          Real.sqrt_nonneg (2 * L4)]
      have hC2 : Real.sqrt (L4 / 2) + Real.sqrt (L6 / 2) + 3 * L6 + 2 * Real.sqrt (2 * L4) ≤ C := by
        dsimp [C]; linarith
      nlinarith [hC1, hC2, hterm1, hterm2, hε_nn, hsqn_nn]
    have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
    calc
      (b - a) * (1 - pHatMinus n α z) + 2 * (b - a) * Real.sqrt (L4 / (2 * n * pHat z))
        = (b - a) * ((1 - pHatMinus n α z) + 2 * Real.sqrt (L4 / (2 * n * pHat z))) := by ring
      _ ≤ (b - a) * (C * (1 / Real.sqrt n + ε₁ + ε₂)) :=
          mul_le_mul_of_nonneg_left hsum hba_nn
      _ = C * (b - a) * (1 / Real.sqrt n + ε₁ + ε₂) := by ring
  exact measure_ge_one_sub_of_bad_le μ hmG hsub hB₃ hB₄ (by linarith)

/-- Proposition (`main.tex:1863`): coverage and finite-sample length of `ciBD`. -/
theorem prop_bounded_CI {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∀ {n : ℕ}, 1 ≤ n → ∀ {a b θ : ℝ}, a ≤ b →
      ∀ {ε₁ ε₂ : ℝ}, (ε₁, ε₂) ∈ epsFull →
      ∀ {P : Measure ℝ}, P ∈ pBd θ a b →
      ∀ {M : Measure RStar}, M ∈ realisableModel P ε₁ ε₂ →
        ENNReal.ofReal (1 - α) ≤
          (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciBD n a b α).set z}) ∧
    (∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {a b θ : ℝ}, a ≤ b →
      ∀ {ε₁ ε₂ : ℝ}, (ε₁, ε₂) ∈ epsFull →
      ε₁ + ε₂ ≤ 1 - 8 * Real.log (4 / α) / n →
      ∀ {P : Measure ℝ}, P ∈ pBd θ a b →
      ∀ {M : Measure RStar}, M ∈ realisableModel P ε₁ ε₂ →
        ENNReal.ofReal (1 - α / 2) ≤
          (Measure.pi fun _ : Fin n ↦ M)
            {z | (ciBD n a b α).length z ≤
              ENNReal.ofReal (C * (b - a) * (1 / Real.sqrt n + ε₁ + ε₂))}) :=
  ⟨fun {_} hn {_ _ _} hab {_ _} hε {_} hP {_} hM ↦
      prop_bounded_CI_coverage hn hab hα0 hα1 hε hP hM,
    prop_bounded_CI_length hα0 hα1⟩

/-- Sharp `+ δ` uniform convergence in probability for `ciBD` (`eq:BD-CI-asym-length`,
`main.tex:616, 1918`). -/
theorem prop_bounded_CI_asymp {a b α ε₁ ε₂ δ : ℝ} (hab : a ≤ b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (_hε1 : 0 ≤ ε₁) (_hε2 : 0 ≤ ε₂) (hε12 : ε₁ + ε₂ < 1) (hδ : 0 < δ) :
    Tendsto
      (fun n : ℕ ↦
        ⨆ P ∈ pBdAll a b, ⨆ M ∈ realisableModel P ε₁ ε₂,
          (Measure.pi fun _ : Fin n ↦ M).real
            {z | ENNReal.ofReal ((b - a) * (ε₁ + ε₂) + δ) < (ciBD n a b α).length z})
      atTop (𝓝 0) := by
  let q : ℝ := 1 - (ε₁ + ε₂)
  have hq : 0 < q := sub_pos.mpr hε12
  let t : ℝ := min (q / 2) (δ / (2 * (b - a) + 1))
  have ht_pos : 0 < t := lt_min (by positivity) (div_pos hδ (by linarith))
  have ht_q : t ≤ q / 2 := min_le_left _ _
  have ht_δ : (b - a) * t ≤ δ / 2 := by
    have ht2 : t ≤ δ / (2 * (b - a) + 1) := min_le_right _ _
    have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
    calc
      (b - a) * t ≤ (b - a) * (δ / (2 * (b - a) + 1)) := mul_le_mul_of_nonneg_left ht2 hba0
      _ ≤ (b - a) * (δ / (2 * (b - a) + 1)) + δ / (2 * (2 * (b - a) + 1)) := by
          have : 0 ≤ δ / (2 * (2 * (b - a) + 1)) := by positivity
          linarith
      _ = δ / 2 := by field_simp [show (2 * (b - a) + 1 : ℝ) ≠ 0 by linarith]
  let L4 : ℝ := Real.log (4 / α)
  let L6 : ℝ := Real.log (6 / α)
  have hL4 : 0 ≤ L4 := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
  have hL6 : 0 ≤ L6 := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
  let K : ℝ := (b - a) * (Real.sqrt (L6 / 2) + 3 * L6 + 2 * Real.sqrt (L4 / q))
  have hK_nn : 0 ≤ K := mul_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hN_exists : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → K / Real.sqrt n ≤ δ / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * K / δ) ^ 2)
    refine ⟨max N 1, le_max_right _ _, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hgt : (2 * K / δ) ^ 2 < n := hN.trans_le (by exact_mod_cast (le_max_left N 1).trans hn)
    have hsq : 2 * K / δ ≤ Real.sqrt n := by
      calc
        2 * K / δ = Real.sqrt ((2 * K / δ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hgt.le
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]
    rw [div_le_iff₀ hδ] at hsq
    linarith
  rcases hN_exists with ⟨N, hN1, hN_bound⟩
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ (tendsto_two_mul_exp_neg_mul_nat ht_pos)
  · exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
      Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ measureReal_nonneg
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hn1 : 1 ≤ n := hN1.trans hn
    have hn_pos : (0 : ℝ) < n := by positivity
    refine Real.iSup_le (fun P ↦ Real.iSup_le (fun hP ↦
      Real.iSup_le (fun M ↦ Real.iSup_le (fun hM ↦ ?_) (by positivity))
        (by positivity)) (by positivity)) (by positivity)
    rw [mem_pBdAll_iff] at hP
    rcases hP with ⟨θ, -, hPθ⟩
    have : IsProbabilityMeasure P := (mem_pBd_iff.mp hPθ).1
    have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
    let p : ℝ := M.real (RStar.ofReal '' Set.univ)
    have hp_ge_q : q ≤ p := by
      have h1 := p_ge_one_sub_eps hM
      dsimp only [q, p]; linarith
    have hsub : {z : Fin n → RStar |
        ENNReal.ofReal ((b - a) * (ε₁ + ε₂) + δ) < (ciBD n a b α).length z} ⊆
        {z | t ≤ |pHat z - p|} := by
      intro z hz
      change ENNReal.ofReal ((b - a) * (ε₁ + ε₂) + δ) < (ciBD n a b α).length z at hz
      by_contra hlt
      change ¬ t ≤ |pHat z - p| at hlt; push Not at hlt
      have hpHat_ge : q / 2 ≤ pHat z := by
        have := (abs_sub_le_iff.mp hlt.le).2; linarith
      have hpHat_pos : 0 < pHat z := lt_of_lt_of_le (by positivity) hpHat_ge
      rw [ciBD_length_of_pos hpHat_pos.ne'] at hz
      have hlen_le : (b - a) * (1 - pHatMinus n α z) +
          2 * (b - a) * Real.sqrt (L4 / (2 * n * pHat z)) ≤ (b - a) * (ε₁ + ε₂) + δ := by
        have h1_n : (1 : ℝ) / n ≤ 1 / Real.sqrt n := by
          have hsq : Real.sqrt n ≤ n := by
            calc
              Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1])
              _ = n := Real.sqrt_sq hn_pos.le
          exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn_pos) hsq
        have hsq6 : Real.sqrt (2 * pHat z * (1 - pHat z) * L6 / n) ≤
            Real.sqrt (L6 / 2) / Real.sqrt n := by
          have hq4 : 2 * pHat z * (1 - pHat z) * L6 / n ≤ (L6 / 2) / n := by
            have hq_le := pHat_mul_one_sub_le_quarter z
            have : 2 * pHat z * (1 - pHat z) * L6 ≤ L6 / 2 := by nlinarith
            exact div_le_div_of_nonneg_right this hn_pos.le
          calc
            Real.sqrt (2 * pHat z * (1 - pHat z) * L6 / n)
              ≤ Real.sqrt ((L6 / 2) / n) := Real.sqrt_le_sqrt hq4
            _ = Real.sqrt (L6 / 2) / Real.sqrt n := Real.sqrt_div (by positivity) n
        have hsq4 : Real.sqrt (L4 / (2 * n * pHat z)) ≤ Real.sqrt (L4 / q) / Real.sqrt n := by
          have hdiv : L4 / (2 * n * pHat z) ≤ (L4 / q) / n := by
            rw [div_div, mul_comm q n]
            exact div_le_div_of_nonneg_left hL4 (mul_pos hn_pos hq) (by nlinarith)
          calc
            Real.sqrt (L4 / (2 * n * pHat z))
              ≤ Real.sqrt ((L4 / q) / n) := Real.sqrt_le_sqrt hdiv
            _ = Real.sqrt (L4 / q) / Real.sqrt n := Real.sqrt_div (by positivity) n
        have h3L6 : 3 * L6 / n ≤ 3 * L6 / Real.sqrt n := by
          rw [show 3 * L6 / n = 3 * L6 * (1 / n) by ring,
            show 3 * L6 / Real.sqrt n = 3 * L6 * (1 / Real.sqrt n) by ring]
          exact mul_le_mul_of_nonneg_left h1_n (by positivity)
        have h1m : 1 - pHatMinus n α z ≤
            (ε₁ + ε₂) + t + Real.sqrt (L6 / 2) / Real.sqrt n + 3 * L6 / Real.sqrt n := by
          have hpm := pHatMinus_ge_sub α z
          have hdiff : p - pHat z ≤ t := (abs_sub_le_iff.mp hlt.le).2
          linarith
        have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
        have hK_le : K / Real.sqrt n ≤ δ / 2 := hN_bound n hn
        have hK_eq : K / Real.sqrt n =
            (b - a) * (Real.sqrt (L6 / 2) / Real.sqrt n + 3 * L6 / Real.sqrt n +
              2 * (Real.sqrt (L4 / q) / Real.sqrt n)) := by
          dsimp [K]; ring
        have hmul1 := mul_le_mul_of_nonneg_left h1m hba0
        have hmul2 := mul_le_mul_of_nonneg_left hsq4 hba0
        linarith [hmul1, hmul2, ht_δ, hK_le, hK_eq]
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hlen_le) hz
    exact (measureReal_mono hsub).trans (hoeffding_pHat_abs_ge hn1 M ht_pos.le)

end BoundedCI

end Papers.arxiv_2609_28336
