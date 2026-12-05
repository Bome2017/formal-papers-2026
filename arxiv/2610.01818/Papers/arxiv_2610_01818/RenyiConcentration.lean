module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann McLatchie, Louis Sharrock, David T.
   Frazier, Jeremias Knoblauch, "Markov chain Monte Carlo for predictively oriented posteriors",
   arXiv:2610.01818 (v1), https://arxiv.org/abs/2610.01818v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01818.Defs
public import Papers.arxiv_2610_01818.FiniteParticleBias
public import Papers.arxiv_2610_01818.LogScoreBias

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Hellinger
import PaperLib.Probability.PacBayes.Basic
import PaperLib.Statistics.Bayesian.GibbsPosterior
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Mixture.Basic

/-!
# Rényi Divergence Predictive Generalisation Bounds

Rényi $\alpha$-divergence generalisation bounds for tempered logarithmic-score particle PrO
posteriors $\overline{Q}_{n,m}^{(\alpha)}$ with $\alpha \in (0, 1)$, proved directly from
`HasLogScoreMomentCondition`
at the exact $O(1/m)$ finite-particle rate $(18 C_{\log}) / m$, together with convexity of
Rényi $\alpha$-divergence in its first argument, metric-ball and countable specializations, and the
$m = \lceil \sqrt{n} \rceil$ parametric $O(n^{-1/2})$ corollary.

## Main declarations

* `toReal_renyiDiv_smul_add_smul_le`, `toReal_renyiDiv_finset_sum_le`: two-point and
  finite-mixture convexity of `(renyiDiv (ENNReal.ofReal α) · P₀).toReal` for $\alpha \in (0, 1)$.
* `expected_renyiDiv_particleProPosterior_le`,
  `expected_renyiDiv_particleProPosterior_continuousLogScoringRule_le`,
  `expected_renyiDiv_particleProPosterior_logScoringRule_of_countable_le`,
  `expected_renyiDiv_particleProPosterior_sqrt_le`: Theorem 2 proved directly from
  `HasLogScoreMomentCondition`
  with exact $(18 C_{\log}) / m$ rate, metric-ball and countable specializations, and the
  $m = \lceil \sqrt{n} \rceil$ parametric $O(n^{-1/2})$ corollary.

## Source correspondence

* `mcmc-pro-v3.tex` (`arXiv:2610.01818v1`):
  Section 6.3, Appendix A.4.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2610_01818

section CommonPrivateHelpers

private lemma integrable_finset_sum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fn s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma mp_integral_comp {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {ν : Measure α} {proj : Ω → α} (hmp : MeasurePreserving proj μ ν)
    {f : α → ℝ} (hf : Integrable f ν) : (∫ ω, f (proj ω) ∂μ) = ∫ y, f y ∂ν := by
  rw [← hmp.map_eq] at hf ⊢
  exact (integral_map hmp.aemeasurable hf.aestronglyMeasurable).symm

private lemma measure_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (t : Finset ι) (μ : ι → Measure Ω) (A : Set Ω) :
    (∑ i ∈ t, μ i) A = ∑ i ∈ t, μ i A := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, add_apply, ih]

end CommonPrivateHelpers

section RenyiPredictiveConcentration

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- For $0 < \alpha < 1$, the map
$\mu \mapsto (\mathrm{renyiDiv}\ (\mathrm{ENNReal.ofReal}\ \alpha)\ \mu\ P_0).\mathrm{toReal}$
is convex on probability measures with finite Rényi divergence to $P_0$. -/
theorem toReal_renyiDiv_smul_add_smul_le {P₁ P₂ P₀ : Measure 𝓧}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₀]
    {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hα₁ : α < 1)
    (hfin₁ : renyiDiv (ENNReal.ofReal α) P₁ P₀ ≠ ∞)
    (hfin₂ : renyiDiv (ENNReal.ofReal α) P₂ P₀ ≠ ∞) :
    (renyiDiv (ENNReal.ofReal α)
      (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) P₀).toReal ≤
      a * (renyiDiv (ENNReal.ofReal α) P₁ P₀).toReal +
        b * (renyiDiv (ENNReal.ofReal α) P₂ P₀).toReal := by
  have hconv := renyiDiv_smul_add_smul_le (P₁ := P₁) (P₂ := P₂) (Q₁ := P₀) (Q₂ := P₀)
    ha hb hab (α := ENNReal.ofReal α) (ENNReal.ofReal_le_one.mpr hα₁.le)
  have hP₀ : ENNReal.ofReal a • P₀ + ENNReal.ofReal b • P₀ = P₀ := by
    rw [← add_smul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_smul]
  rw [hP₀] at hconv
  have ht₁ : ENNReal.ofReal a * renyiDiv (ENNReal.ofReal α) P₁ P₀ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₁
  have ht₂ : ENNReal.ofReal b * renyiDiv (ENNReal.ofReal α) P₂ P₀ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₂
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht₁, ht₂⟩) hconv
  rwa [ENNReal.toReal_add ht₁ ht₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at htoReal

/-- Finite-mixture Jensen convexity of `(renyiDiv (ENNReal.ofReal α) · P₀).toReal` for
$0 < \alpha < 1$. -/
theorem toReal_renyiDiv_finset_sum_le {ι : Type*} {P₀ : Measure 𝓧} [IsProbabilityMeasure P₀]
    (s : Finset ι) {w : ι → ℝ} (P' : ι → Measure 𝓧) [∀ i, IsProbabilityMeasure (P' i)]
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) {α : ℝ} (hα₁ : α < 1)
    (hfin : ∀ i ∈ s, renyiDiv (ENNReal.ofReal α) (P' i) P₀ ≠ ∞) :
    (renyiDiv (ENNReal.ofReal α)
      (∑ i ∈ s, ENNReal.ofReal (w i) • P' i) P₀).toReal ≤
      ∑ i ∈ s, w i * (renyiDiv (ENNReal.ofReal α) (P' i) P₀).toReal := by
  classical
  have hprob_sum : ∀ {t : Finset ι} {u : ι → ℝ},
      (∀ i ∈ t, 0 ≤ u i) → (∑ i ∈ t, u i = 1) →
      IsProbabilityMeasure (∑ i ∈ t, ENNReal.ofReal (u i) • P' i) := fun hu_nn hu_sum ↦ ⟨by
    rw [measure_finset_sum_apply]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hu_nn, hu_sum, ENNReal.ofReal_one]⟩
  have hconv_ne_top : ∀ (t : Finset ι) (u : ι → ℝ), (∀ i ∈ t, 0 ≤ u i) → (∑ i ∈ t, u i = 1) →
      (∀ i ∈ t, renyiDiv (ENNReal.ofReal α) (P' i) P₀ ≠ ∞) →
      renyiDiv (ENNReal.ofReal α) (∑ i ∈ t, ENNReal.ofReal (u i) • P' i) P₀ ≠ ∞ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro u _ h0 _; simp at h0
    | @insert b t hb iht =>
      intro u hu_nn hu_sum hu_fin
      rw [Finset.sum_insert hb] at hu_sum
      set U : ℝ := ∑ i ∈ t, u i
      have hU_nn : 0 ≤ U := Finset.sum_nonneg fun i hi ↦ hu_nn i (Finset.mem_insert_of_mem hi)
      rcases eq_or_lt_of_le hU_nn with hU0 | hU_pos
      · have huz : ∀ i ∈ t, u i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
            hu_nn i (Finset.mem_insert_of_mem hi)).mp hU0.symm
        rw [Finset.sum_insert hb, Finset.sum_eq_zero fun i hi ↦ by simp [huz i hi], add_zero,
          show u b = 1 by linarith, ENNReal.ofReal_one, one_smul]
        exact hu_fin b (Finset.mem_insert_self b t)
      · set Qt : Measure 𝓧 := ∑ i ∈ t, ENNReal.ofReal (u i / U) • P' i
        have hQt_prob := hprob_sum (fun i hi ↦ div_nonneg (hu_nn i (Finset.mem_insert_of_mem hi))
          hU_pos.le) (by rw [← Finset.sum_div, div_self hU_pos.ne'])
        have hQt_fin := iht (fun i ↦ u i / U)
          (fun i hi ↦ div_nonneg (hu_nn i (Finset.mem_insert_of_mem hi)) hU_pos.le)
          (by rw [← Finset.sum_div, div_self hU_pos.ne'])
          (fun i hi ↦ hu_fin i (Finset.mem_insert_of_mem hi))
        have hdec : (∑ i ∈ insert b t, ENNReal.ofReal (u i) • P' i) =
            ENNReal.ofReal (u b) • P' b + ENNReal.ofReal U • Qt := by
          rw [Finset.sum_insert hb]; congr 1; dsimp [Qt]; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, ← ENNReal.ofReal_mul hU_pos.le, mul_div_cancel₀ _ hU_pos.ne']
        have hc := renyiDiv_smul_add_smul_le (P₁ := P' b) (P₂ := Qt) (Q₁ := P₀) (Q₂ := P₀)
          (hu_nn b (Finset.mem_insert_self b t)) hU_pos.le hu_sum
          (α := ENNReal.ofReal α) (ENNReal.ofReal_le_one.mpr hα₁.le)
        have hP₀' : ENNReal.ofReal (u b) • P₀ + ENNReal.ofReal U • P₀ = P₀ := by
          rw [← add_smul, ← ENNReal.ofReal_add (hu_nn b (Finset.mem_insert_self b t)) hU_pos.le,
            hu_sum, ENNReal.ofReal_one, one_smul]
        rw [hP₀'] at hc; rw [hdec]
        exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu_fin b (Finset.mem_insert_self b t)),
           ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQt_fin⟩) hc
  induction s using Finset.induction_on generalizing w with
  | empty => simp only [Finset.sum_empty] at hw_sum; norm_num at hw_sum
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hw_sum
    have hwa : 0 ≤ w a := hw_nn a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw_nn i (Finset.mem_insert_of_mem hi)
    set W : ℝ := ∑ i ∈ s, w i
    have hW_nn : 0 ≤ W := Finset.sum_nonneg hws
    rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
    · have hw_zero : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hws).mp hW0.symm
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Finset.sum_eq_zero (fun i hi ↦ by simp [hw_zero i hi]),
        Finset.sum_eq_zero (fun i hi ↦ by simp [hw_zero i hi]),
        show w a = 1 by linarith, ENNReal.ofReal_one, one_smul, add_zero, one_mul, add_zero]
    · set Q_mix : Measure 𝓧 := ∑ i ∈ s, ENNReal.ofReal (w i / W) • P' i
      have h_mix_prob := hprob_sum (fun i hi ↦ div_nonneg (hws i hi) hW_pos.le)
        (by rw [← Finset.sum_div, div_self hW_pos.ne'])
      have hdecomp : (∑ i ∈ insert a s, ENNReal.ofReal (w i) • P' i) =
          ENNReal.ofReal (w a) • P' a + ENNReal.ofReal W • Q_mix := by
        rw [Finset.sum_insert ha]; congr 1; dsimp [Q_mix]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, ← ENNReal.ofReal_mul hW_pos.le, mul_div_cancel₀ _ hW_pos.ne']
      have hfin_mix := hconv_ne_top s (fun i ↦ w i / W)
        (fun i hi ↦ div_nonneg (hws i hi) hW_pos.le)
        (by rw [← Finset.sum_div, div_self hW_pos.ne'])
        (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))
      have hih := ih (w := fun i ↦ w i / W) (fun i hi ↦ div_nonneg (hws i hi) hW_pos.le)
        (by rw [← Finset.sum_div, div_self hW_pos.ne'])
        (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))
      rw [hdecomp, Finset.sum_insert ha]
      have h2 := toReal_renyiDiv_smul_add_smul_le (P₁ := P' a) (P₂ := Q_mix) (P₀ := P₀)
        hwa hW_pos.le hw_sum hα₁ (hfin a (Finset.mem_insert_self a s)) hfin_mix
      have hmul_ih : W * (renyiDiv (ENNReal.ofReal α) Q_mix P₀).toReal ≤
          ∑ i ∈ s, w i * (renyiDiv (ENNReal.ofReal α) (P' i) P₀).toReal := by
        calc W * (renyiDiv (ENNReal.ofReal α) Q_mix P₀).toReal
            ≤ W * ∑ i ∈ s, (w i / W) * (renyiDiv (ENNReal.ofReal α) (P' i) P₀).toReal :=
              mul_le_mul_of_nonneg_left hih hW_pos.le
          _ = ∑ i ∈ s, w i * (renyiDiv (ENNReal.ofReal α) (P' i) P₀).toReal := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← mul_assoc, mul_div_cancel₀ _ hW_pos.ne']
      linarith

section DirectTheorem2Helpers

private lemma isProb_withDensity_of_int_one {ν : Measure 𝓧} {f : 𝓧 → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hf_int : Integrable f ν) (hf_one : ∫ y, f y ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (f y)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nn),
    hf_one, ENNReal.ofReal_one]⟩

private lemma ae_pos_of_withDensity (ν : Measure 𝓧) {p₀ : 𝓧 → ℝ}
    (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ y, 0 ≤ p₀ y) :
    ∀ᵐ y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)), 0 < p₀ y := by
  have hS : MeasurableSet {y | ¬ 0 < p₀ y} :=
    (measurableSet_lt measurable_const hp₀_meas).compl
  have hzero : (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)) {y | ¬ 0 < p₀ y} = 0 := by
    rw [withDensity_apply _ hS, setLIntegral_eq_zero_iff hS hp₀_meas.ennreal_ofReal]
    exact Filter.Eventually.of_forall fun y hy ↦ by
      simp [le_antisymm (not_lt.mp hy) (hp₀_nn y)]
  exact ae_iff.mpr hzero

private lemma empMix_meas {p : Θ → 𝓧 → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (m : ℕ) : Measurable (Function.uncurry fun (θ : Fin m → Θ) (y : 𝓧) ↦
      (m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y) :=
  (Finset.measurable_sum Finset.univ fun j _ ↦
    hp_meas.comp ((measurable_pi_apply j).comp measurable_fst |>.prodMk measurable_snd)).const_mul _

omit [MeasurableSpace Θ] [MeasurableSpace 𝓧] in
private lemma empMix_pos {p : Θ → 𝓧 → ℝ} (hp_pos : ∀ θ y, 0 < p θ y)
    {m : ℕ} (hm : 0 < m) (θ : Fin m → Θ) (y : 𝓧) :
    0 < (m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hm))
    (Finset.sum_pos (fun j _ ↦ hp_pos (θ j) y) ⟨⟨0, hm⟩, Finset.mem_univ _⟩)

private lemma isMarkovKernel_of_logScoreCond
    {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧} [SigmaFinite ν]
    {π₀ Q_star : Measure Θ} {C_log : ℝ}
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log) :
    IsMarkovKernel (densityKernel ν p) :=
  isMarkovKernel_densityKernel ν hcond.p_meas (fun θ y ↦ (hcond.p_pos θ y).le)
    (fun θ ↦ (hcond.p_int_one θ).2) (fun θ ↦ (hcond.p_int_one θ).1)

private lemma isProb_p0_of_logScoreCond
    {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧} [SigmaFinite ν]
    {π₀ Q_star : Measure Θ} {C_log : ℝ}
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log) :
    IsProbabilityMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)) :=
  isProb_withDensity_of_int_one hcond.p₀_nonneg hcond.p₀_int_one.1 hcond.p₀_int_one.2

private lemma hellinger_empMix_formula
    {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧} [SigmaFinite ν]
    {π₀ Q_star : Measure Θ} {C_log α : ℝ} {m : ℕ}
    (hm : 0 < m) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log) (θ : Fin m → Θ) :
    let P := densityKernel ν p
    let P₀ := ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)
    let p_bar : (Fin m → Θ) → 𝓧 → ℝ := fun θ y ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y
    hellingerIntegral α (inducedPredictive P (empiricalMeasure θ)) P₀ =
      ∫⁻ y, ENNReal.ofReal (p_bar θ y) ^ α * ENNReal.ofReal (p₀ y) ^ (1 - α) ∂ν ∧
    0 < hellingerIntegral α (inducedPredictive P (empiricalMeasure θ)) P₀ ∧
    hellingerIntegral α (inducedPredictive P (empiricalMeasure θ)) P₀ ≤ 1 := by
  let _ := hcond.isProb
  let P := densityKernel ν p
  let P₀ := ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)
  let p_bar : (Fin m → Θ) → 𝓧 → ℝ := fun θ y ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y
  have hP_mk : IsMarkovKernel P := isMarkovKernel_of_logScoreCond hcond
  have hP₀_prob : IsProbabilityMeasure P₀ := isProb_p0_of_logScoreCond hcond
  have hQθ_prob := isProbabilityMeasure_empiricalMeasure hm θ
  have hpred_prob := instIsProbabilityMeasureInducedPredictive P (empiricalMeasure θ)
  have hp_bar_meas : Measurable (p_bar θ) :=
    (empMix_meas hcond.p_meas m).comp (measurable_const.prodMk measurable_id)
  have hp_bar_pos : ∀ y, 0 < p_bar θ y := fun y ↦ empMix_pos hcond.p_pos hm θ y
  have hpred_eq : inducedPredictive P (empiricalMeasure θ) =
      ν.withDensity fun y ↦ ENNReal.ofReal (p_bar θ y) :=
    inducedPredictive_densityKernel_empiricalMeasure ν hcond.p_meas
      (fun θ' y ↦ (hcond.p_pos θ' y).le) hm θ
  have hH_eq : hellingerIntegral α (inducedPredictive P (empiricalMeasure θ)) P₀ =
      ∫⁻ y, ENNReal.ofReal (p_bar θ y) ^ α * ENNReal.ofReal (p₀ y) ^ (1 - α) ∂ν := by
    rw [hellingerIntegral_eq_lintegral_rnDeriv_mul (withDensity_absolutelyContinuous ν _) hα₀ hα₁]
    refine lintegral_congr_ae ?_
    have hrn1 : (inducedPredictive P (empiricalMeasure θ)).rnDeriv ν =ᵐ[ν]
        fun y ↦ ENNReal.ofReal (p_bar θ y) := by
      rw [hpred_eq]; exact Measure.rnDeriv_withDensity ν hp_bar_meas.ennreal_ofReal
    filter_upwards [hrn1, Measure.rnDeriv_withDensity ν hcond.p₀_meas.ennreal_ofReal] with y h1 h2
    rw [h1, h2]
  have hH_pos : 0 < hellingerIntegral α (inducedPredictive P (empiricalMeasure θ)) P₀ := by
    by_contra h0
    have h0' : ∫⁻ y, ENNReal.ofReal (p_bar θ y) ^ α * ENNReal.ofReal (p₀ y) ^ (1 - α) ∂ν = 0 :=
      hH_eq ▸ le_antisymm (not_lt.mp h0) bot_le
    rw [lintegral_eq_zero_iff (f := fun y ↦ ENNReal.ofReal (p_bar θ y) ^ α *
      ENNReal.ofReal (p₀ y) ^ (1 - α))
      ((hp_bar_meas.ennreal_ofReal.pow_const α).mul
        (hcond.p₀_meas.ennreal_ofReal.pow_const (1 - α)))] at h0'
    have hp₀_ae_zero : p₀ =ᵐ[ν] 0 := by
      filter_upwards [h0'] with y hy
      have h1 : ENNReal.ofReal (p_bar θ y) ^ α ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (hp_bar_pos y)) ENNReal.ofReal_ne_top).ne'
      have h2 := (mul_eq_zero.mp hy).resolve_left h1
      have h3 : ENNReal.ofReal (p₀ y) = 0 := by
        simpa [ENNReal.rpow_eq_zero_iff, sub_pos.mpr hα₁, not_lt.mpr (sub_pos.mpr hα₁).le] using h2
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp h3) (hcond.p₀_nonneg y)
    have hint0 : ∫ y, p₀ y ∂ν = 0 :=
      (integral_congr_ae hp₀_ae_zero).trans (integral_zero 𝓧 ℝ)
    linarith [hcond.p₀_int_one.2]
  exact ⟨hH_eq, hH_pos, hellingerIntegral_le_one hα₁.le⟩

private lemma renyiDiv_empMix_toReal_eq
    {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧} [SigmaFinite ν]
    {π₀ Q_star : Measure Θ} {C_log α : ℝ} {m : ℕ}
    (hm : 0 < m) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log) (θ : Fin m → Θ) :
    let P := densityKernel ν p
    let P₀ := ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)
    let H := hellingerIntegral α (inducedPredictive P (empiricalMeasure θ)) P₀
    (renyiDiv (ENNReal.ofReal α) (inducedPredictive P (empiricalMeasure θ)) P₀).toReal =
      -(1 - α)⁻¹ * Real.log (H.toReal) ∧
    Real.exp (-(1 - α) *
      (renyiDiv (ENNReal.ofReal α) (inducedPredictive P (empiricalMeasure θ)) P₀).toReal) =
      H.toReal := by
  let P := densityKernel ν p
  let P₀ := ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)
  let H := hellingerIntegral α (inducedPredictive P (empiricalMeasure θ)) P₀
  obtain ⟨_, hH_pos, hH_le⟩ := hellinger_empMix_formula hm hα₀ hα₁ hcond θ
  have hH_ne_top : H ≠ ∞ := (hH_le.trans_lt ENNReal.one_lt_top).ne
  have hH_toReal_pos : 0 < H.toReal := ENNReal.toReal_pos hH_pos.ne' hH_ne_top
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have hD_eq : renyiDiv (ENNReal.ofReal α) (inducedPredictive P (empiricalMeasure θ)) P₀ =
      ENNReal.ofReal (-(1 - α)⁻¹ * Real.log (H.toReal)) := by
    rw [renyiDiv_ofReal hα₀ hα₁.ne, ENNReal.log_pos_real hH_pos.ne' hH_ne_top,
      show ((α - 1)⁻¹ : ℝ) = -((1 - α)⁻¹ : ℝ) by rw [← inv_neg, neg_sub],
      ← EReal.coe_mul, EReal.real_coe_toENNReal]
  have hD_toReal : (renyiDiv (ENNReal.ofReal α)
      (inducedPredictive P (empiricalMeasure θ)) P₀).toReal =
      -(1 - α)⁻¹ * Real.log (H.toReal) := by
    rw [hD_eq, ENNReal.toReal_ofReal]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr h1α_pos.le))
      (Real.log_nonpos hH_toReal_pos.le
        ((ENNReal.toReal_mono ENNReal.one_ne_top hH_le).trans_eq ENNReal.toReal_one))
  refine ⟨hD_toReal, ?_⟩
  rw [hD_toReal, show -(1 - α) * (-(1 - α)⁻¹ * Real.log (H.toReal)) = Real.log (H.toReal) by
    field_simp [h1α_pos.ne'], Real.exp_log hH_toReal_pos]

private lemma renyiDiv_meanParticleMarginal_le_integral
    {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧} [SigmaFinite ν]
    {π₀ Q_star : Measure Θ} {C_log α : ℝ} {m : ℕ}
    (hm : 0 < m) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log)
    (Qm : Measure (Fin m → Θ)) [IsProbabilityMeasure Qm]
    (hd_int : Integrable (fun θ : Fin m → Θ ↦
      (renyiDiv (ENNReal.ofReal α)
        (inducedPredictive (densityKernel ν p) (empiricalMeasure θ))
        (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))).toReal) Qm) :
    (renyiDiv (ENNReal.ofReal α)
      (inducedPredictive (densityKernel ν p) (meanParticleMarginal Qm))
      (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))).toReal ≤
      ∫ θ : Fin m → Θ, (renyiDiv (ENNReal.ofReal α)
        (inducedPredictive (densityKernel ν p) (empiricalMeasure θ))
        (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))).toReal ∂Qm := by
  let _ := hcond.isProb
  let P := densityKernel ν p
  let P₀ := ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)
  let p_bar : (Fin m → Θ) → 𝓧 → ℝ := fun θ y ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y
  have hP_mk : IsMarkovKernel P := isMarkovKernel_of_logScoreCond hcond
  have hP₀_prob : IsProbabilityMeasure P₀ := isProb_p0_of_logScoreCond hcond
  have hQm_mean_prob : IsProbabilityMeasure (meanParticleMarginal Qm) :=
    isProbabilityMeasure_meanParticleMarginal hm Qm
  have hp_bar_meas : Measurable (Function.uncurry p_bar) := empMix_meas hcond.p_meas m
  let g_mix : 𝓧 → ℝ≥0∞ := fun y ↦ ∫⁻ θ, ENNReal.ofReal (p_bar θ y) ∂Qm
  have hmix_eq : inducedPredictive P (meanParticleMarginal Qm) = ν.withDensity g_mix := by
    rw [← empiricalPredictiveKernel_comp_eq]
    exact Measure.bind_eq_withDensity_of_ae_eq Qm ν hp_bar_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun θ ↦ by
        rw [empiricalPredictiveKernel_apply]
        exact inducedPredictive_densityKernel_empiricalMeasure ν hcond.p_meas
          (fun θ' y ↦ (hcond.p_pos θ' y).le) hm θ)
  have hmix_wd_prob : IsProbabilityMeasure (ν.withDensity g_mix) := by
    rw [← hmix_eq]; infer_instance
  have hg_mix_meas : Measurable g_mix :=
    Measurable.lintegral_prod_left (f := fun θ y ↦ ENNReal.ofReal (p_bar θ y))
      hp_bar_meas.ennreal_ofReal
  let H_mix := hellingerIntegral α (inducedPredictive P (meanParticleMarginal Qm)) P₀
  let H_emp : (Fin m → Θ) → ℝ≥0∞ := fun θ ↦
    hellingerIntegral α (inducedPredictive P (empiricalMeasure θ)) P₀
  have hH_mix_eq : H_mix = ∫⁻ y, g_mix y ^ α * ENNReal.ofReal (p₀ y) ^ (1 - α) ∂ν := by
    dsimp only [H_mix]
    rw [hmix_eq, hellingerIntegral_eq_lintegral_rnDeriv_mul (withDensity_absolutelyContinuous ν _)
      hα₀ hα₁]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_withDensity ν hg_mix_meas,
      Measure.rnDeriv_withDensity ν hcond.p₀_meas.ennreal_ofReal] with y hy1 hy2
    rw [hy1, hy2]
  have hH_emp_eq : ∀ θ, H_emp θ =
      ∫⁻ y, ENNReal.ofReal (p_bar θ y) ^ α * ENNReal.ofReal (p₀ y) ^ (1 - α) ∂ν := fun θ ↦
    (hellinger_empMix_formula hm hα₀ hα₁ hcond θ).1
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have hH_le : ∫⁻ θ, H_emp θ ∂Qm ≤ H_mix := by
    have hH_fun : H_emp = fun θ ↦
        ∫⁻ y, ENNReal.ofReal (p_bar θ y) ^ α * ENNReal.ofReal (p₀ y) ^ (1 - α) ∂ν :=
      funext hH_emp_eq
    have hprod_meas : Measurable (Function.uncurry fun (θ : Fin m → Θ) (y : 𝓧) ↦
        ENNReal.ofReal (p_bar θ y) ^ α * ENNReal.ofReal (p₀ y) ^ (1 - α)) :=
      (hp_bar_meas.ennreal_ofReal.pow_const α).mul
        ((hcond.p₀_meas.ennreal_ofReal.pow_const (1 - α)).comp measurable_snd)
    rw [hH_fun, lintegral_lintegral_swap hprod_meas.aemeasurable, hH_mix_eq]
    refine lintegral_mono fun y ↦ ?_
    have h_inner : Measurable (fun θ : Fin m → Θ ↦ ENNReal.ofReal (p_bar θ y) ^ α) :=
      (hp_bar_meas.ennreal_ofReal.comp (measurable_id.prodMk measurable_const)).pow_const α
    have hy_holder : ∫⁻ θ, ENNReal.ofReal (p_bar θ y) ^ α ∂Qm ≤ g_mix y ^ α := by
      have hf_meas : AEMeasurable (fun θ : Fin m → Θ ↦ ENNReal.ofReal (p_bar θ y)) Qm :=
        (hp_bar_meas.ennreal_ofReal.comp (measurable_id.prodMk measurable_const)).aemeasurable
      simpa [g_mix] using ENNReal.lintegral_mul_norm_pow_le hf_meas
        (aemeasurable_const : AEMeasurable (fun _ ↦ (1 : ℝ≥0∞)) Qm)
        hα₀.le h1α_pos.le (add_sub_cancel α 1)
    rw [lintegral_mul_const _ h_inner]
    exact mul_le_mul_of_nonneg_right hy_holder bot_le
  have hH_emp_le : ∀ θ, H_emp θ ≤ 1 := fun θ ↦ (hellinger_empMix_formula hm hα₀ hα₁ hcond θ).2.2
  have hH_emp_pos : ∀ θ, 0 < H_emp θ := fun θ ↦ (hellinger_empMix_formula hm hα₀ hα₁ hcond θ).2.1
  have hH_emp_ne_top : ∀ θ, H_emp θ ≠ ∞ := fun θ ↦ (hH_emp_le θ |>.trans_lt ENNReal.one_lt_top).ne
  have hH_mix_le : H_mix ≤ 1 := hellingerIntegral_le_one hα₁.le
  have hH_mix_ne_top : H_mix ≠ ∞ := (hH_mix_le.trans_lt ENNReal.one_lt_top).ne
  have hH_emp_meas : Measurable (fun θ ↦ (H_emp θ).toReal) := by
    have hH_fun : H_emp = fun θ ↦
        ∫⁻ y, ENNReal.ofReal (p_bar θ y) ^ α * ENNReal.ofReal (p₀ y) ^ (1 - α) ∂ν :=
      funext hH_emp_eq
    exact (hH_fun ▸ ((hp_bar_meas.ennreal_ofReal.pow_const α).mul
      ((hcond.p₀_meas.ennreal_ofReal.pow_const (1 - α)).comp
        measurable_snd)).lintegral_prod_right).ennreal_toReal
  have hH_emp_int : Integrable (fun θ ↦ (H_emp θ).toReal) Qm :=
    Integrable.of_mem_Icc 0 1 hH_emp_meas.aemeasurable (Filter.Eventually.of_forall fun θ ↦
      ⟨ENNReal.toReal_nonneg,
        (ENNReal.toReal_mono ENNReal.one_ne_top (hH_emp_le θ)).trans_eq ENNReal.toReal_one⟩)
  have hH_int_le : ∫ θ, (H_emp θ).toReal ∂Qm ≤ H_mix.toReal := by
    have h1 := ENNReal.toReal_mono hH_mix_ne_top hH_le
    have hof : (∫⁻ θ, H_emp θ ∂Qm).toReal = ∫ θ, (H_emp θ).toReal ∂Qm := by
      rw [lintegral_congr fun θ ↦ (ENNReal.ofReal_toReal (hH_emp_ne_top θ)).symm,
        ← ofReal_integral_eq_lintegral_ofReal hH_emp_int
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
    rwa [hof] at h1
  have hμH_pos : 0 < ∫ θ, (H_emp θ).toReal ∂Qm := by
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg) fun h0 ↦ ?_
    obtain ⟨θ₀, hθ₀⟩ := ((integral_eq_zero_iff_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
      hH_emp_int).mp h0.symm).exists
    exact (ENNReal.toReal_pos (hH_emp_pos θ₀).ne' (hH_emp_ne_top θ₀)).ne' hθ₀
  have hH_mix_pos : 0 < H_mix.toReal := hμH_pos.trans_le hH_int_le
  have hlog_emp_int : Integrable (fun θ ↦ Real.log ((H_emp θ).toReal)) Qm := by
    have h_eq : (fun θ ↦ Real.log ((H_emp θ).toReal)) = fun θ ↦ -(1 - α) *
        (renyiDiv (ENNReal.ofReal α) (inducedPredictive P (empiricalMeasure θ)) P₀).toReal := by
      ext θ; dsimp only [H_emp]
      rw [(renyiDiv_empMix_toReal_eq hm hα₀ hα₁ hcond θ).1]
      change Real.log _ = -(1 - α) * (-(1 - α)⁻¹ * Real.log (hellingerIntegral α
        (inducedPredictive P (empiricalMeasure θ)) P₀).toReal)
      field_simp [h1α_pos.ne']
    rw [h_eq]; exact hd_int.const_mul (-(1 - α))
  set μH : ℝ := ∫ θ, (H_emp θ).toReal ∂Qm
  have hlog_le : ∫ θ, Real.log ((H_emp θ).toReal) ∂Qm ≤ Real.log (H_mix.toReal) := by
    have hmono := integral_mono (hlog_emp_int.sub (integrable_const (Real.log μH)))
      ((hH_emp_int.div_const μH).sub (integrable_const 1)) fun θ ↦ by
        have hpos_θ := ENNReal.toReal_pos (hH_emp_pos θ).ne' (hH_emp_ne_top θ)
        have h1 := Real.log_le_sub_one_of_pos (div_pos hpos_θ hμH_pos)
        rwa [Real.log_div hpos_θ.ne' hμH_pos.ne'] at h1
    dsimp only [Pi.sub_apply] at hmono
    rw [integral_sub hlog_emp_int (integrable_const (Real.log μH)),
      integral_sub (hH_emp_int.div_const μH) (integrable_const 1),
      integral_div, integral_const, integral_const] at hmono
    simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
    change _ - Real.log μH ≤ μH / μH - 1 at hmono
    rw [div_self hμH_pos.ne', sub_self] at hmono
    exact (by linarith : ∫ θ, Real.log ((H_emp θ).toReal) ∂Qm ≤ Real.log μH).trans
      (Real.log_le_log hμH_pos hH_int_le)
  have hH_mix_ne_zero : H_mix ≠ 0 := fun h0 ↦ by
    rw [h0, ENNReal.toReal_zero] at hH_mix_pos; exact lt_irrefl 0 hH_mix_pos
  have hmix_toReal_eq : (renyiDiv (ENNReal.ofReal α) (inducedPredictive P (meanParticleMarginal Qm))
      P₀).toReal = -(1 - α)⁻¹ * Real.log (H_mix.toReal) := by
    have hlog_nn : 0 ≤ -(1 - α)⁻¹ * Real.log (H_mix.toReal) :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr h1α_pos.le))
        (Real.log_nonpos hH_mix_pos.le
          ((ENNReal.toReal_mono ENNReal.one_ne_top hH_mix_le).trans_eq ENNReal.toReal_one))
    rw [renyiDiv_ofReal hα₀ hα₁.ne, ENNReal.log_pos_real hH_mix_ne_zero hH_mix_ne_top,
      show ((α - 1)⁻¹ : ℝ) = -((1 - α)⁻¹ : ℝ) by rw [← inv_neg, neg_sub],
      ← EReal.coe_mul, EReal.real_coe_toENNReal, ENNReal.toReal_ofReal hlog_nn]
  have hrhs_eq : (∫ θ : Fin m → Θ, (renyiDiv (ENNReal.ofReal α)
      (inducedPredictive P (empiricalMeasure θ)) P₀).toReal ∂Qm) =
      -(1 - α)⁻¹ * ∫ θ, Real.log ((H_emp θ).toReal) ∂Qm := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦
      (renyiDiv_empMix_toReal_eq hm hα₀ hα₁ hcond θ).1)
  rw [hmix_toReal_eq, hrhs_eq]
  exact mul_le_mul_of_nonpos_left hlog_le (neg_nonpos.mpr (inv_nonneg.mpr h1α_pos.le))

private lemma klDiv_withDensity_eq_integral_log_diff
    {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧} [SigmaFinite ν]
    {π₀ Q_star : Measure Θ} {C_log : ℝ}
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log)
    (hkl_P0 : klDiv (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))
      (inducedPredictive (densityKernel ν p) Q_star) ≠ ∞) :
    let P₀ := ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)
    let P_star := inducedPredictive (densityKernel ν p) Q_star
    Integrable (fun y ↦ Real.log (p₀ y) - Real.log (∫ θ', p θ' y ∂Q_star)) P₀ ∧
    (klDiv P₀ P_star).toReal =
      ∫ y, (Real.log (p₀ y) - Real.log (∫ θ', p θ' y ∂Q_star)) ∂P₀ := by
  let _ := hcond.isProb
  let P := densityKernel ν p
  let P₀ := ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)
  let P_star := inducedPredictive P Q_star
  let p_star : 𝓧 → ℝ := fun y ↦ ∫ θ', p θ' y ∂Q_star
  have hP_mk : IsMarkovKernel P := isMarkovKernel_of_logScoreCond hcond
  have hP₀_prob : IsProbabilityMeasure P₀ := isProb_p0_of_logScoreCond hcond
  have hPstar_prob := instIsProbabilityMeasureInducedPredictive P Q_star
  have hp_star_pos : ∀ y, 0 < p_star y := fun y ↦ by
    refine lt_of_le_of_ne (integral_nonneg fun θ ↦ (hcond.p_pos θ y).le) fun h0 ↦ ?_
    obtain ⟨θ₀, hθ₀⟩ := ((integral_eq_zero_iff_of_nonneg (fun θ ↦ (hcond.p_pos θ y).le)
      (hcond.p_int_star y)).mp h0.symm).exists
    exact (hcond.p_pos θ₀ y).ne' hθ₀
  have hp_star_meas : Measurable p_star :=
    (StronglyMeasurable.integral_prod_left hcond.p_meas.stronglyMeasurable).measurable
  have hPstar_eq : P_star = ν.withDensity (fun y ↦ ENNReal.ofReal (p_star y)) :=
    inducedPredictive_densityKernel_eq_withDensity_integral ν hcond.p_meas
      (fun θ y ↦ (hcond.p_pos θ y).le) Q_star hcond.p_int_star
  have hkl_ne := klDiv_ne_top_iff.mp hkl_P0
  have hp₀_ae_pos := ae_pos_of_withDensity ν hcond.p₀_meas hcond.p₀_nonneg
  have hP0_ac_ν : P₀ ≪ ν := withDensity_absolutelyContinuous ν _
  have hrn_P0_Pstar : P₀.rnDeriv P_star =ᵐ[P₀]
      fun y ↦ ENNReal.ofReal (p₀ y) * (ENNReal.ofReal (p_star y))⁻¹ := by
    have h1 := Measure.rnDeriv_withDensity_right P₀ ν hp_star_meas.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun y ↦ (ENNReal.ofReal_pos.mpr (hp_star_pos y)).ne')
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
    have h1' : P₀.rnDeriv P_star =ᵐ[ν] fun y ↦ (ENNReal.ofReal (p_star y))⁻¹ * P₀.rnDeriv ν y :=
      hPstar_eq ▸ h1
    filter_upwards [hP0_ac_ν.ae_le h1',
      hP0_ac_ν.ae_le (Measure.rnDeriv_withDensity ν hcond.p₀_meas.ennreal_ofReal)] with y hy1 hy2
    rw [hy1, hy2, mul_comm]
  have hllr_ae : llr P₀ P_star =ᵐ[P₀] fun y ↦ Real.log (p₀ y) - Real.log (p_star y) := by
    filter_upwards [hrn_P0_Pstar, hp₀_ae_pos] with y hy hp₀y
    dsimp [llr]
    rw [hy, ← ENNReal.ofReal_inv_of_pos (hp_star_pos y), ← ENNReal.ofReal_mul hp₀y.le,
      ENNReal.toReal_ofReal (mul_nonneg hp₀y.le (inv_nonneg.mpr (hp_star_pos y).le)),
      ← div_eq_mul_inv, Real.log_div hp₀y.ne' (hp_star_pos y).ne']
  have hkl_eq : (klDiv P₀ P_star).toReal =
      ∫ y, (Real.log (p₀ y) - Real.log (p_star y)) ∂P₀ := by
    rw [toReal_klDiv_of_measure_eq hkl_ne.1 (by simp)]
    exact integral_congr_ae hllr_ae
  exact ⟨hkl_ne.2.congr hllr_ae, hkl_eq⟩

private lemma finiteParticleLoss_logScore_eq {p : Θ → 𝓧 → ℝ} {ν : Measure 𝓧} [SigmaFinite ν]
    {S : Measure 𝓧 → 𝓧 → ℝ} {α lam : ℝ} {n m : ℕ} (hn : 0 < n)
    (hlam_eq : (m : ℝ) * lam = α * (n : ℝ))
    (hS_emp : ∀ (θ : Fin m → Θ) (y : 𝓧),
      S (inducedPredictive (densityKernel ν p) (empiricalMeasure θ)) y =
        -Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y))
    (x : Fin n → 𝓧) (θ : Fin m → Θ) :
    (m : ℝ) * lam * finiteParticleLoss (densityKernel ν p) S x θ =
      -α * ∑ i : Fin n, Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) (x i)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  simp_rw [finiteParticleLoss_def, empiricalScore_def, hS_emp, Finset.sum_neg_distrib]
  rw [hlam_eq]; field_simp [hn_pos.ne']

private lemma measurable_renyiDiv_particleProPosterior
    {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧} [SigmaFinite ν]
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {S : Measure 𝓧 → 𝓧 → ℝ} {α lam : ℝ} {n m : ℕ}
    (hp_meas : Measurable (Function.uncurry p)) (hp_pos : ∀ θ y, 0 < p θ y)
    (hp₀_meas : Measurable p₀)
    (hp_int_one : ∀ θ, Integrable (p θ) ν ∧ ∫ x, p θ x ∂ν = 1)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hn : 0 < n) (hm : 0 < m)
    (hlam_eq : (m : ℝ) * lam = α * (n : ℝ))
    (hS_emp : ∀ (θ : Fin m → Θ) (y : 𝓧),
      S (inducedPredictive (densityKernel ν p) (empiricalMeasure θ)) y =
        -Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y)) :
    Measurable (fun x : Fin n → 𝓧 ↦
      (renyiDiv (ENNReal.ofReal α) (inducedPredictive (densityKernel ν p)
        (particleProPosterior (densityKernel ν p) S π₀ lam m x))
        (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))).toReal) := by
  let P := densityKernel ν p
  let P₀ := ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)
  let π_m : Measure (Fin m → Θ) := productPrior m π₀
  let p_bar : (Fin m → Θ) → 𝓧 → ℝ := fun θ y ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y
  have hp_bar_meas : Measurable (Function.uncurry p_bar) := empMix_meas hp_meas m
  let c_log : (Fin n → 𝓧) → (Fin m → Θ) → ℝ := fun x θ ↦
    -α * ∑ i : Fin n, Real.log (p_bar θ (x i))
  have hc_eq : ∀ x θ, (m : ℝ) * lam * finiteParticleLoss P S x θ = c_log x θ :=
    finiteParticleLoss_logScore_eq hn hlam_eq hS_emp
  have hc_joint : Measurable (Function.uncurry c_log) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (hp_bar_meas.comp (measurable_snd.prodMk
        ((measurable_pi_apply i).comp measurable_fst))).log).const_mul (-α)
  have hZ_meas : Measurable (fun x : Fin n → 𝓧 ↦ ∫ θ, Real.exp (-c_log x θ) ∂π_m) :=
    (StronglyMeasurable.integral_prod_right hc_joint.neg.exp.stronglyMeasurable).measurable
  have hdens_joint : Measurable (Function.uncurry fun (x : Fin n → 𝓧) (θ : Fin m → Θ) ↦
      ENNReal.ofReal ((∫ θ', Real.exp (-c_log x θ') ∂π_m)⁻¹ * Real.exp (-c_log x θ))) :=
    ENNReal.measurable_ofReal.comp ((hZ_meas.comp measurable_fst).inv.mul hc_joint.neg.exp)
  have hgibbs_wd : ∀ x : Fin n → 𝓧, particleProGibbs (m := m) P S π₀ lam x =
      π_m.withDensity (fun θ ↦ ENNReal.ofReal ((∫ θ', Real.exp (-c_log x θ') ∂π_m)⁻¹ *
        Real.exp (-c_log x θ))) := fun x ↦ by
    rw [particleProGibbs_def, gibbsPosterior_def, weightedGibbsPosterior_def]
    congr 1; ext θ
    rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
      ← gibbsPartition_def, gibbsPartition_eq_integral]
    simp_rw [hc_eq x]
    rfl
  have hgibbs_fin : ∀ x : Fin n → 𝓧,
      IsFiniteMeasure (particleProGibbs (m := m) P S π₀ lam x) := fun x ↦ by
    rw [hgibbs_wd x]; refine isFiniteMeasure_withDensity ?_
    by_cases hexp : Integrable (fun θ ↦ Real.exp (-c_log x θ)) π_m
    · have hprob := isProbabilityMeasure_gibbsPosterior (ψ₀ := π_m) (Φ := c_log x) hexp
      have h_eq : (∫⁻ a : Fin m → Θ, ENNReal.ofReal ((∫ θ', Real.exp (-c_log x θ') ∂π_m)⁻¹ *
          Real.exp (-c_log x a)) ∂π_m) = (gibbsPosterior π_m (c_log x)) Set.univ := by
        rw [gibbsPosterior_def, weightedGibbsPosterior_apply _ _ _ MeasurableSet.univ,
          Measure.restrict_univ]
        refine lintegral_congr fun θ ↦ ?_
        rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
          ← gibbsPartition_def, gibbsPartition_eq_integral]
      rw [h_eq, measure_univ]; exact ENNReal.one_ne_top
    · simp [integral_undef hexp]
  have hpost_fin : ∀ x : Fin n → 𝓧,
      IsFiniteMeasure (particleProPosterior P S π₀ lam m x) := fun x ↦ by
    have := hgibbs_fin x
    refine ⟨by
      rw [particleProPosterior_def, meanParticleMarginal_def, smul_apply, measure_finset_sum_apply,
        smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr hm))
        (ENNReal.sum_lt_top.mpr fun j _ ↦ by
          rw [particleMarginal_def]; exact measure_lt_top _ _)⟩
  let g_post : (Fin n → 𝓧) → 𝓧 → ℝ≥0∞ := fun x y ↦
    ∫⁻ θ : Fin m → Θ,
      ENNReal.ofReal ((∫ θ', Real.exp (-c_log x θ') ∂π_m)⁻¹ * Real.exp (-c_log x θ)) *
        ENNReal.ofReal (p_bar θ y) ∂π_m
  have hpost_pred_eq : ∀ x : Fin n → 𝓧,
      inducedPredictive P (particleProPosterior P S π₀ lam m x) = ν.withDensity (g_post x) :=
    fun x ↦ by
      have := hgibbs_fin x
      rw [particleProPosterior_def, ← empiricalPredictiveKernel_comp_eq]
      have hbind : (empiricalPredictiveKernel P m ∘ₘ particleProGibbs (m := m) P S π₀ lam x) =
          ν.withDensity fun y ↦ ∫⁻ θ, ENNReal.ofReal (p_bar θ y) ∂
            (particleProGibbs (m := m) P S π₀ lam x) :=
        Measure.bind_eq_withDensity_of_ae_eq (particleProGibbs (m := m) P S π₀ lam x)
          ν hp_bar_meas.ennreal_ofReal (Filter.Eventually.of_forall fun θ ↦ by
            rw [empiricalPredictiveKernel_apply]
            exact inducedPredictive_densityKernel_empiricalMeasure ν hp_meas
              (fun θ' y ↦ (hp_pos θ' y).le) hm θ)
      rw [hbind]; congr 1; ext y; dsimp [g_post]
      have hc_x : Measurable (c_log x) :=
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (hp_bar_meas.comp (measurable_id.prodMk measurable_const)).log).const_mul (-α)
      have h1 : Measurable fun θ : Fin m → Θ ↦
          ENNReal.ofReal ((∫ θ', Real.exp (-c_log x θ') ∂π_m)⁻¹ * Real.exp (-c_log x θ)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul hc_x.neg.exp)
      have h2 : Measurable fun θ : Fin m → Θ ↦ ENNReal.ofReal (p_bar θ y) :=
        hp_bar_meas.ennreal_ofReal.comp (measurable_id.prodMk measurable_const)
      rw [hgibbs_wd x, lintegral_withDensity_eq_lintegral_mul π_m h1 h2]
      rfl
  have hg_post_joint : Measurable (Function.uncurry g_post) := by
    have hinner : Measurable (fun z : (Fin m → Θ) × ((Fin n → 𝓧) × 𝓧) ↦
        ENNReal.ofReal ((∫ θ', Real.exp (-c_log z.2.1 θ') ∂π_m)⁻¹ *
          Real.exp (-c_log z.2.1 z.1)) * ENNReal.ofReal (p_bar z.1 z.2.2)) :=
      (hdens_joint.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
        (hp_bar_meas.ennreal_ofReal.comp
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    exact hinner.lintegral_prod_left'
  have hH_post_eq : ∀ x : Fin n → 𝓧,
      hellingerIntegral α (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀ =
        ∫⁻ y, g_post x y ^ α * ENNReal.ofReal (p₀ y) ^ (1 - α) ∂ν := fun x ↦ by
    have := hpost_fin x
    have hP_mk : IsMarkovKernel P := isMarkovKernel_densityKernel ν hp_meas
      (fun θ y ↦ (hp_pos θ y).le) (fun θ ↦ (hp_int_one θ).2) (fun θ ↦ (hp_int_one θ).1)
    have hx_fin : IsFiniteMeasure (inducedPredictive P (particleProPosterior P S π₀ lam m x)) :=
      ⟨by
        rw [inducedPredictive_def, Measure.bind_apply MeasurableSet.univ P.aemeasurable]
        simp_rw [measure_univ, lintegral_one]
        exact measure_lt_top _ _⟩
    have h_wd_fin : IsFiniteMeasure (ν.withDensity (g_post x)) := by
      rw [← hpost_pred_eq x]; exact hx_fin
    have hc_x : Measurable (c_log x) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (hp_bar_meas.comp (measurable_id.prodMk measurable_const)).log).const_mul (-α)
    have hdens_x : Measurable fun θ : Fin m → Θ ↦
        ENNReal.ofReal ((∫ θ', Real.exp (-c_log x θ') ∂π_m)⁻¹ * Real.exp (-c_log x θ)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul hc_x.neg.exp)
    have hg_x : Measurable (g_post x) :=
      Measurable.lintegral_prod_left
        (f := fun (θ : Fin m → Θ) (y : 𝓧) ↦
          ENNReal.ofReal ((∫ θ', Real.exp (-c_log x θ') ∂π_m)⁻¹ * Real.exp (-c_log x θ)) *
            ENNReal.ofReal (p_bar θ y))
        ((hdens_x.comp measurable_fst).mul hp_bar_meas.ennreal_ofReal)
    rw [hpost_pred_eq x, hellingerIntegral_eq_lintegral_rnDeriv_mul
      (withDensity_absolutelyContinuous ν _) hα₀ hα₁]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_withDensity ν hg_x,
      Measure.rnDeriv_withDensity ν hp₀_meas.ennreal_ofReal] with y hy1 hy2
    rw [hy1, hy2]
  have hH_post_meas : Measurable (fun x : Fin n → 𝓧 ↦
      hellingerIntegral α (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀) := by
    simp_rw [hH_post_eq]
    have hprod_meas : Measurable (fun z : (Fin n → 𝓧) × 𝓧 ↦
        g_post z.1 z.2 ^ α * ENNReal.ofReal (p₀ z.2) ^ (1 - α)) :=
      (hg_post_joint.pow_const α).mul
        ((hp₀_meas.ennreal_ofReal.pow_const (1 - α)).comp measurable_snd)
    exact hprod_meas.lintegral_prod_right
  have hrenyi_eq : (fun x : Fin n → 𝓧 ↦
      (renyiDiv (ENNReal.ofReal α)
        (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀).toReal) =
      fun x ↦ ((((α - 1)⁻¹ : ℝ) : EReal) *
        ENNReal.log (hellingerIntegral α
          (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀)).toENNReal.toReal :=
    funext fun x ↦ by rw [renyiDiv_ofReal hα₀ hα₁.ne]
  rw [hrenyi_eq]
  exact ((measurable_const.mul
    (ENNReal.measurable_log.comp hH_post_meas)).ereal_toENNReal).ennreal_toReal

private lemma log_pbar_integrable_productStar
    {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧} [SigmaFinite ν]
    {π₀ Q_star : Measure Θ} {C_log : ℝ} {m : ℕ} (hm : 0 < m)
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log) (y : 𝓧) :
    Integrable (fun θ : Fin m → Θ ↦ Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y))
      (productPrior m Q_star) := by
  let _ := hcond.isProb
  exact (((single_logScoreBias_density_le hm hcond y).2.1.sub
    (integrable_const (Real.log (∫ θ', p θ' y ∂Q_star)))).neg).congr
    (Filter.Eventually.of_forall fun θ ↦ by dsimp; ring)

end DirectTheorem2Helpers

/-- **Theorem 2**: Rényi $\alpha$-divergence
generalisation bound for the tempered logarithmic-score particle PrO posterior
$\overline{Q}_{n,m}^{(\alpha)}$ with $\alpha \in (0, 1)$, proved directly from
`HasLogScoreMomentCondition` at the exact $O(1/m)$ rate $(18 C_{\log}) / m$ with zero
auxiliary integrability binders. The hypothesis `hkl_P0` guards `(klDiv P₀ P_star).toReal`
against `ENNReal.toReal ⊤ = 0`. -/
theorem expected_renyiDiv_particleProPosterior_le
    {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧} [SigmaFinite ν]
    {π₀ Q_star : Measure Θ} [IsProbabilityMeasure π₀]
    {S : Measure 𝓧 → 𝓧 → ℝ} {C_log α lam : ℝ} {n m : ℕ}
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hn : 0 < n) (hm : 0 < m)
    (hlam_eq : (m : ℝ) * lam = α * (n : ℝ))
    (hkl_P0 : klDiv (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))
      (inducedPredictive (densityKernel ν p) Q_star) ≠ ∞)
    (hS_emp : ∀ (θ : Fin m → Θ) (y : 𝓧),
      S (inducedPredictive (densityKernel ν p) (empiricalMeasure θ)) y =
        -Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y)) :
    let P := densityKernel ν p
    let P₀ := ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)
    Integrable (fun x : Fin n → 𝓧 ↦
      (renyiDiv (ENNReal.ofReal α)
        (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀).toReal)
      (Measure.pi fun _ : Fin n ↦ P₀) ∧
    (∫ x : Fin n → 𝓧,
      (renyiDiv (ENNReal.ofReal α)
        (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀).toReal
      ∂(Measure.pi fun _ : Fin n ↦ P₀)) ≤
      (α / (1 - α)) * ((klDiv P₀ (inducedPredictive P Q_star)).toReal +
        (18 * C_log) / (m : ℝ)) +
        ((m : ℝ) * (klDiv Q_star π₀).toReal) / ((n : ℝ) * (1 - α)) := by
  let _ := hcond.isProb
  let P := densityKernel ν p
  let P₀ := ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)
  let Pn : Measure (Fin n → 𝓧) := Measure.pi fun _ : Fin n ↦ P₀
  let π_m : Measure (Fin m → Θ) := productPrior m π₀
  let p_bar : (Fin m → Θ) → 𝓧 → ℝ := fun θ y ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y
  let p_star : 𝓧 → ℝ := fun y ↦ ∫ θ', p θ' y ∂Q_star
  have hP_mk : IsMarkovKernel P := isMarkovKernel_of_logScoreCond hcond
  have hP₀_prob : IsProbabilityMeasure P₀ := isProb_p0_of_logScoreCond hcond
  have hPn_prob : IsProbabilityMeasure Pn :=
    Measure.pi.instIsProbabilityMeasure (fun _ : Fin n ↦ P₀)
  have hp_bar_meas : Measurable (Function.uncurry p_bar) := empMix_meas hcond.p_meas m
  have hp_bar_pos : ∀ θ y, 0 < p_bar θ y := empMix_pos hcond.p_pos hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  let H : (Fin m → Θ) → ℝ≥0∞ := fun θ ↦
    hellingerIntegral α (inducedPredictive P (empiricalMeasure θ)) P₀
  let dα : (Fin m → Θ) → ℝ := fun θ ↦
    (renyiDiv (ENNReal.ofReal α) (inducedPredictive P (empiricalMeasure θ)) P₀).toReal
  have hH_eq : ∀ θ, H θ =
      ∫⁻ y, ENNReal.ofReal (p_bar θ y) ^ α * ENNReal.ofReal (p₀ y) ^ (1 - α) ∂ν := fun θ ↦
    (hellinger_empMix_formula hm hα₀ hα₁ hcond θ).1
  have hH_pos : ∀ θ, 0 < H θ := fun θ ↦ (hellinger_empMix_formula hm hα₀ hα₁ hcond θ).2.1
  have hH_le : ∀ θ, H θ ≤ 1 := fun θ ↦ (hellinger_empMix_formula hm hα₀ hα₁ hcond θ).2.2
  have hH_ne_top : ∀ θ, H θ ≠ ∞ := fun θ ↦ (hH_le θ |>.trans_lt ENNReal.one_lt_top).ne
  have hH_meas : Measurable H := by
    have hH_fun : H = fun θ ↦
        ∫⁻ y, ENNReal.ofReal (p_bar θ y) ^ α * ENNReal.ofReal (p₀ y) ^ (1 - α) ∂ν :=
      funext hH_eq
    rw [hH_fun]
    exact ((hp_bar_meas.ennreal_ofReal.pow_const α).mul
      ((hcond.p₀_meas.ennreal_ofReal.pow_const (1 - α)).comp measurable_snd)).lintegral_prod_right
  let inv_p₀ : 𝓧 → ℝ≥0∞ := fun y ↦ if 0 < p₀ y then (ENNReal.ofReal (p₀ y))⁻¹ else 0
  have hinv_p₀_meas : Measurable inv_p₀ :=
    Measurable.ite (measurableSet_lt measurable_const hcond.p₀_meas)
      hcond.p₀_meas.ennreal_ofReal.inv measurable_const
  let g_e : (Fin n → 𝓧) × (Fin m → Θ) → ℝ≥0∞ := fun p_pair ↦
    (∏ i : Fin n, (ENNReal.ofReal (p_bar p_pair.2 (p_pair.1 i)) *
      inv_p₀ (p_pair.1 i)) ^ α) * (H p_pair.2)⁻¹ ^ n
  have hg_e_meas : Measurable g_e :=
    (Finset.measurable_prod Finset.univ fun i _ ↦
      ((hp_bar_meas.ennreal_ofReal.comp (measurable_snd.prodMk
          ((measurable_pi_apply i).comp measurable_fst))).mul
        (hinv_p₀_meas.comp ((measurable_pi_apply i).comp measurable_fst))).pow_const α).mul
      ((hH_meas.comp measurable_snd).inv.pow_const n)
  have hg_e_slice : ∀ θ : Fin m → Θ, ∫⁻ x : Fin n → 𝓧, g_e (x, θ) ∂Pn = 1 := fun θ ↦ by
    have hfactor_meas : ∀ i : Fin n, Measurable (fun y : 𝓧 ↦
        (ENNReal.ofReal (p_bar θ y) * inv_p₀ y) ^ α * (H θ)⁻¹) := fun _ ↦
      (((hp_bar_meas.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)).mul
        hinv_p₀_meas).pow_const α).mul measurable_const
    have hrew_prod : (fun x : Fin n → 𝓧 ↦ g_e (x, θ)) =
        fun x ↦ ∏ i : Fin n, ((ENNReal.ofReal (p_bar θ (x i)) * inv_p₀ (x i)) ^ α * (H θ)⁻¹) := by
      ext x; dsimp [g_e]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hrew_prod]; dsimp [Pn]
    rw [TauCeti.lintegral_fintype_prod_eq_prod _ hfactor_meas]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have h_inner_meas : Measurable (fun y : 𝓧 ↦ (ENNReal.ofReal (p_bar θ y) * inv_p₀ y) ^ α) :=
      ((hp_bar_meas.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)).mul
        hinv_p₀_meas).pow_const α
    rw [lintegral_mul_const _ h_inner_meas]
    have h_wd : ∫⁻ y, (ENNReal.ofReal (p_bar θ y) * inv_p₀ y) ^ α ∂P₀ = H θ := by
      dsimp [P₀]
      rw [lintegral_withDensity_eq_lintegral_mul ν hcond.p₀_meas.ennreal_ofReal h_inner_meas,
        hH_eq θ]
      refine lintegral_congr fun y ↦ ?_; dsimp [Pi.mul_apply]
      rcases le_or_gt (p₀ y) 0 with hy₀ | hy₀
      · simp [le_antisymm hy₀ (hcond.p₀_nonneg y), ENNReal.zero_rpow_of_pos h1α_pos]
      · simp only [inv_p₀, hy₀, ↓reduceIte]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
          mul_left_comm]
        nth_rw 1 [← ENNReal.rpow_one (ENNReal.ofReal (p₀ y))]
        rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hy₀).ne' ENNReal.ofReal_ne_top,
          ← sub_eq_add_neg]
    rw [h_wd, ENNReal.mul_inv_cancel (hH_pos θ).ne' (hH_ne_top θ)]
  let G_e : (Fin n → 𝓧) → ℝ≥0∞ := fun x ↦ ∫⁻ θ : Fin m → Θ, g_e (x, θ) ∂π_m
  have hG_e_meas : Measurable G_e := hg_e_meas.lintegral_prod_right'
  have hG_e_int : ∫⁻ x : Fin n → 𝓧, G_e x ∂Pn = 1 := by
    rw [lintegral_lintegral_swap hg_e_meas.aemeasurable]; simp_rw [hg_e_slice]; simp
  have hG_e_ne_top : ∀ᵐ x ∂Pn, G_e x < ∞ :=
    ae_lt_top hG_e_meas (by rw [hG_e_int]; exact ENNReal.one_ne_top)
  have hG_e_pos : ∀ x, (∀ i, 0 < p₀ (x i)) → 0 < G_e x := fun x hx ↦ by
    have hpt_pos : ∀ θ, 0 < g_e (x, θ) := fun θ ↦ by
      refine ENNReal.mul_pos (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
        (pow_ne_zero n (ENNReal.inv_ne_zero.mpr (hH_ne_top θ)))
      have hpos1 : 0 < ENNReal.ofReal (p_bar θ (x i)) := ENNReal.ofReal_pos.mpr (hp_bar_pos θ (x i))
      have hpos2 : 0 < inv_p₀ (x i) := by
        simp only [inv_p₀, hx i, ↓reduceIte]; exact ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
      have hne_top : ENNReal.ofReal (p_bar θ (x i)) * inv_p₀ (x i) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [inv_p₀, hx i])
      exact (ENNReal.rpow_pos (ENNReal.mul_pos hpos1.ne' hpos2.ne') hne_top).ne'
    by_contra h0
    have h0' : (∫⁻ θ : Fin m → Θ, g_e (x, θ) ∂π_m) = 0 := le_antisymm (not_lt.mp h0) bot_le
    rw [lintegral_eq_zero_iff (f := fun θ ↦ g_e (x, θ))
      (hg_e_meas.comp (measurable_const.prodMk measurable_id))] at h0'
    obtain ⟨θ₀, hθ₀⟩ := h0'.exists; exact (hpt_pos θ₀).ne' hθ₀
  have hp₀_ae_pos_P0 : ∀ᵐ y ∂P₀, 0 < p₀ y := ae_pos_of_withDensity ν hcond.p₀_meas hcond.p₀_nonneg
  have hx_ae_pos : ∀ᵐ x ∂Pn, ∀ i : Fin n, 0 < p₀ (x i) :=
    Filter.eventually_all.mpr fun i ↦
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ P₀) (i := i)).eventually hp₀_ae_pos_P0
  let c : (Fin n → 𝓧) → (Fin m → Θ) → ℝ := fun x θ ↦
    (m : ℝ) * lam * finiteParticleLoss P S x θ
  have hc_eq : ∀ x θ, c x θ = -α * ∑ i : Fin n, Real.log (p_bar θ (x i)) :=
    finiteParticleLoss_logScore_eq hn hlam_eq hS_emp
  have hc_meas : ∀ x, Measurable (c x) := fun x ↦ by
    have hc_fun : c x = fun θ ↦ -α * ∑ i : Fin n, Real.log (p_bar θ (x i)) := funext (hc_eq x)
    rw [hc_fun]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      (hp_bar_meas.comp (measurable_id.prodMk measurable_const)).log).const_mul (-α)
  have hgood : ∀ x : Fin n → 𝓧, (∀ i, 0 < p₀ (x i)) → G_e x < ∞ →
      Integrable (fun θ ↦ Real.exp (-c x θ)) π_m ∧
      IsProbabilityMeasure (particleProGibbs (m := m) P S π₀ lam x) ∧
      Integrable dα (particleProGibbs (m := m) P S π₀ lam x) ∧
      ((n : ℝ) * (1 - α)) * ∫ θ, dα θ ∂(particleProGibbs (m := m) P S π₀ lam x) ≤
        ((G_e x).toReal - 1) - Real.log (gibbsPartition π_m (c x)) +
          α * ∑ i : Fin n, Real.log (p₀ (x i)) := by
    intro x hx_pos hGx_lt
    have hexp_c_eq : ∀ θ : Fin m → Θ, Real.exp (-c x θ) = ∏ i : Fin n, p_bar θ (x i) ^ α :=
      fun θ ↦ by
        rw [hc_eq x θ, neg_mul, neg_neg, Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_congr rfl fun i _ ↦
          by rw [mul_comm α, Real.rpow_def_of_pos (hp_bar_pos θ (x i))]
    have hexp_c_ennreal_le : ∀ θ : Fin m → Θ,
        ENNReal.ofReal (Real.exp (-c x θ)) ≤
          (∏ i : Fin n, ENNReal.ofReal (p₀ (x i)) ^ α) * g_e (x, θ) := fun θ ↦ by
      rw [hexp_c_eq θ,
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg (hp_bar_pos θ (x i)).le α]
      have hprod_eq : (∏ i : Fin n, ENNReal.ofReal (p_bar θ (x i) ^ α)) =
          (∏ i : Fin n, ENNReal.ofReal (p₀ (x i)) ^ α) *
            ∏ i : Fin n, (ENNReal.ofReal (p_bar θ (x i)) * inv_p₀ (x i)) ^ α := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [inv_p₀, hx_pos i, ↓reduceIte]
        rw [← ENNReal.ofReal_rpow_of_pos (hp_bar_pos θ (x i)),
          ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, ENNReal.inv_rpow,
          ← mul_assoc (ENNReal.ofReal (p₀ (x i)) ^ α), mul_comm (ENNReal.ofReal (p₀ (x i)) ^ α),
          mul_assoc _ (ENNReal.ofReal (p₀ (x i)) ^ α),
          ENNReal.mul_inv_cancel
            (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (hx_pos i)) ENNReal.ofReal_ne_top).ne'
            (ENNReal.rpow_ne_top_of_nonneg hα₀.le ENNReal.ofReal_ne_top), mul_one]
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right' (one_le_pow₀ ((ENNReal.one_le_inv).mpr (hH_le θ)))) bot_le
    have hexp_int : Integrable (fun θ ↦ Real.exp (-c x θ)) π_m := by
      refine (lintegral_ofReal_ne_top_iff_integrable
        (Real.continuous_exp.measurable.comp (hc_meas x).neg).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).mp ?_
      have hconst_ne_top : (∏ i : Fin n, ENNReal.ofReal (p₀ (x i)) ^ α) ≠ ∞ :=
        ENNReal.prod_ne_top fun i _ ↦ ENNReal.rpow_ne_top_of_nonneg hα₀.le ENNReal.ofReal_ne_top
      have hlint_le : (∫⁻ θ, ENNReal.ofReal (Real.exp (-c x θ)) ∂π_m) ≤
          (∏ i : Fin n, ENNReal.ofReal (p₀ (x i)) ^ α) * G_e x :=
        (lintegral_mono hexp_c_ennreal_le).trans_eq
          (lintegral_const_mul _ (hg_e_meas.comp (measurable_const.prodMk measurable_id)))
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hconst_ne_top hGx_lt.ne) hlint_le
    have hZ_pos : 0 < gibbsPartition π_m (c x) := gibbsPartition_pos hexp_int
    have hQnm_prob : IsProbabilityMeasure (particleProGibbs (m := m) P S π₀ lam x) := by
      rw [particleProGibbs_def]; exact isProbabilityMeasure_gibbsPosterior hexp_int
    let Qnm := particleProGibbs (m := m) P S π₀ lam x
    have hGx_pos : 0 < (G_e x).toReal :=
      ENNReal.toReal_pos (hG_e_pos x hx_pos).ne' hGx_lt.ne
    let w_x : (Fin m → Θ) → ℝ := fun θ ↦
      gibbsPartition π_m (c x) * (∏ i : Fin n, p₀ (x i) ^ (-α)) *
        Real.exp ((n : ℝ) * (1 - α) * dα θ)
    have hg_e_real : ∀ θ, g_e (x, θ) =
        ENNReal.ofReal ((∏ i : Fin n, p₀ (x i) ^ (-α)) *
          Real.exp (-c x θ) * Real.exp ((n : ℝ) * (1 - α) * dα θ)) := fun θ ↦ by
      have hexp_d : Real.exp ((n : ℝ) * (1 - α) * dα θ) = (H θ).toReal⁻¹ ^ n := by
        rw [show (n : ℝ) * (1 - α) * dα θ = -((n : ℝ) * (-(1 - α) * dα θ)) by ring,
          Real.exp_neg, Real.exp_nat_mul, (renyiDiv_empMix_toReal_eq hm hα₀ hα₁ hcond θ).2,
          inv_pow]
      have hH_toReal_pos := ENNReal.toReal_pos (hH_pos θ).ne' (hH_ne_top θ)
      dsimp [g_e]
      rw [hexp_c_eq θ, hexp_d, ENNReal.ofReal_mul (mul_nonneg
            (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx_pos i).le (-α))
            (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hp_bar_pos θ (x i)).le α)),
        ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx_pos i).le (-α)),
        ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.rpow_nonneg (hx_pos i).le (-α)),
        ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.rpow_nonneg (hp_bar_pos θ (x i)).le α),
        ← Finset.prod_mul_distrib, ENNReal.ofReal_pow (inv_nonneg.mpr hH_toReal_pos.le),
        ENNReal.ofReal_inv_of_pos hH_toReal_pos, ENNReal.ofReal_toReal (hH_ne_top θ)]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [inv_p₀, hx_pos i, ↓reduceIte]
      rw [← ENNReal.ofReal_rpow_of_pos (hx_pos i),
        ← ENNReal.ofReal_rpow_of_pos (hp_bar_pos θ (x i)),
        ENNReal.rpow_neg, ← ENNReal.inv_rpow, ← ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, mul_comm]
    have hw_eq_prod : ∀ θ, w_x θ * gibbsDensity π_m (c x) θ = (g_e (x, θ)).toReal := fun θ ↦ by
      have hnn : 0 ≤ (∏ i : Fin n, p₀ (x i) ^ (-α)) *
          Real.exp (-c x θ) * Real.exp ((n : ℝ) * (1 - α) * dα θ) :=
        mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ ↦
          Real.rpow_nonneg (hx_pos i).le _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
      rw [hg_e_real θ, ENNReal.toReal_ofReal hnn, gibbsDensity_apply]
      dsimp [w_x]; field_simp [hZ_pos.ne']
    have hdα_meas : Measurable dα := by
      have h_eq : dα = fun θ ↦ -(1 - α)⁻¹ * Real.log (H θ).toReal :=
        funext fun θ ↦ (renyiDiv_empMix_toReal_eq hm hα₀ hα₁ hcond θ).1
      rw [h_eq]; exact ((hH_meas.ennreal_toReal).log).const_mul _
    have hw_meas : Measurable w_x := (hdα_meas.const_mul ((n : ℝ) * (1 - α))).exp.const_mul _
    have hw_pos : ∀ θ, 0 < w_x θ := fun θ ↦
      mul_pos (mul_pos hZ_pos (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx_pos i) _))
        (Real.exp_pos _)
    have hw_lin_eq : ∫⁻ θ, ENNReal.ofReal (w_x θ) ∂Qnm = G_e x := by
      change ∫⁻ θ, ENNReal.ofReal (w_x θ) ∂(particleProGibbs (m := m) P S π₀ lam x) = G_e x
      rw [particleProGibbs_def, gibbsPosterior_def, weightedGibbsPosterior_def,
        lintegral_withDensity_eq_lintegral_mul π_m
          (measurable_weightedGibbsDensity π_m measurable_const (hc_meas x)).ennreal_ofReal
          hw_meas.ennreal_ofReal]
      change (∫⁻ θ, _ ∂π_m) = ∫⁻ θ, g_e (x, θ) ∂π_m
      refine lintegral_congr fun θ ↦ ?_; dsimp [Pi.mul_apply]
      rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul, ← gibbsPartition_def,
        ← gibbsDensity_apply, ← ENNReal.ofReal_mul (by rw [gibbsDensity_apply]; positivity),
        mul_comm (gibbsDensity π_m (c x) θ), hw_eq_prod θ,
        ENNReal.ofReal_toReal (by rw [hg_e_real θ]; exact ENNReal.ofReal_ne_top)]
    have hw_int_Qnm : Integrable w_x Qnm :=
      (lintegral_ofReal_ne_top_iff_integrable hw_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ ↦ (hw_pos θ).le)).mp (hw_lin_eq ▸ hGx_lt.ne)
    have hw_integral_Qnm : ∫ θ, w_x θ ∂Qnm = (G_e x).toReal := by
      have h1 := ofReal_integral_eq_lintegral_ofReal hw_int_Qnm
        (Filter.Eventually.of_forall fun θ ↦ (hw_pos θ).le)
      rw [hw_lin_eq] at h1
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun θ ↦ (hw_pos θ).le)] at h2
    have hdα_pt : ∀ θ, 0 ≤ ((n : ℝ) * (1 - α)) * dα θ ∧
        ((n : ℝ) * (1 - α)) * dα θ ≤
          (w_x θ / (G_e x).toReal - 1) + (Real.log ((G_e x).toReal) -
            Real.log (gibbsPartition π_m (c x)) + α * ∑ i : Fin n, Real.log (p₀ (x i))) := by
      intro θ; refine ⟨mul_nonneg (mul_pos hn_pos h1α_pos).le ENNReal.toReal_nonneg, ?_⟩
      have hlog_w := Real.log_le_sub_one_of_pos (div_pos (hw_pos θ) hGx_pos)
      rw [Real.log_div (hw_pos θ).ne' hGx_pos.ne'] at hlog_w
      have hlog_wx : Real.log (w_x θ) =
          Real.log (gibbsPartition π_m (c x)) - α * ∑ i : Fin n, Real.log (p₀ (x i)) +
            ((n : ℝ) * (1 - α)) * dα θ := by
        dsimp [w_x]
        rw [Real.log_mul (mul_pos hZ_pos (Finset.prod_pos fun i _ ↦
              Real.rpow_pos_of_pos (hx_pos i) _)).ne' (Real.exp_pos _).ne',
          Real.log_mul hZ_pos.ne' (Finset.prod_pos fun i _ ↦
              Real.rpow_pos_of_pos (hx_pos i) _).ne',
          Real.log_prod (fun i _ ↦ (Real.rpow_pos_of_pos (hx_pos i) _).ne'),
          Real.log_exp]
        have hprod_log : ∑ i : Fin n, Real.log (p₀ (x i) ^ (-α)) =
            -α * ∑ i : Fin n, Real.log (p₀ (x i)) := by
          rw [Finset.sum_congr rfl fun i _ ↦ Real.log_rpow (hx_pos i) (-α), ← Finset.mul_sum]
        rw [hprod_log]; ring
      linarith
    have hn1α_pos : 0 < (n : ℝ) * (1 - α) := mul_pos hn_pos h1α_pos
    have hupp_int : Integrable (fun θ ↦ (w_x θ / (G_e x).toReal - 1) +
        (Real.log ((G_e x).toReal) - Real.log (gibbsPartition π_m (c x)) +
          α * ∑ i : Fin n, Real.log (p₀ (x i)))) Qnm :=
      ((hw_int_Qnm.div_const _).sub (integrable_const 1)).add (integrable_const _)
    have hdα_int : Integrable dα Qnm :=
      (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hn1α_pos.ne') _).mp (hupp_int.mono'
        (hdα_meas.const_mul _).aestronglyMeasurable (Filter.Eventually.of_forall fun θ ↦ by
          rw [Real.norm_of_nonneg (hdα_pt θ).1]; exact (hdα_pt θ).2))
    have h_int_bound : ((n : ℝ) * (1 - α)) * ∫ θ, dα θ ∂Qnm ≤
        ((G_e x).toReal - 1) - Real.log (gibbsPartition π_m (c x)) +
          α * ∑ i : Fin n, Real.log (p₀ (x i)) := by
      have hmono := integral_mono (hdα_int.const_mul _) hupp_int fun θ ↦ (hdα_pt θ).2
      have hw_sub : (∫ θ, (w_x θ / (G_e x).toReal - 1) ∂Qnm) = 0 := by
        rw [integral_sub (hw_int_Qnm.div_const _) (integrable_const 1), integral_div,
          hw_integral_Qnm, div_self hGx_pos.ne', integral_const, probReal_univ, smul_eq_mul,
          one_mul, sub_self]
      have hadd := integral_add ((hw_int_Qnm.div_const (G_e x).toReal).sub (integrable_const 1))
        (integrable_const (Real.log ((G_e x).toReal) - Real.log (gibbsPartition π_m (c x)) +
          α * ∑ i : Fin n, Real.log (p₀ (x i))))
      dsimp only [Pi.sub_apply] at hadd
      rw [integral_const_mul, hadd, hw_sub, zero_add, integral_const, probReal_univ, smul_eq_mul,
        one_mul] at hmono
      linarith [Real.log_le_sub_one_of_pos hGx_pos]
    exact ⟨hexp_int, hQnm_prob, hdα_int, h_int_bound⟩
  obtain ⟨hllr_int, hkl_P0_eq⟩ := klDiv_withDensity_eq_integral_log_diff hcond hkl_P0
  have hlog_p₀_sub_pstar_sum_int : Integrable (fun x : Fin n → 𝓧 ↦
      ∑ i : Fin n, (Real.log (p₀ (x i)) - Real.log (p_star (x i)))) Pn :=
    integrable_finset_sum_fn Finset.univ fun i _ ↦
      (measurePreserving_eval (fun _ : Fin n ↦ P₀) i).integrable_comp_of_integrable hllr_int
  have hbias_x_int : Integrable (fun x : Fin n → 𝓧 ↦
      ∑ i : Fin n, ∫ θ : Fin m → Θ,
        (-Real.log (p_bar θ (x i)) + Real.log (p_star (x i))) ∂productPrior m Q_star) Pn :=
    ((expected_logScoreBias_density_le hn hm hcond).1.const_mul (n : ℝ)).congr
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp; rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul])
  have hGx_toReal_int : Integrable (fun x : Fin n → 𝓧 ↦ (G_e x).toReal) Pn :=
    integrable_toReal_of_lintegral_ne_top hG_e_meas.aemeasurable
      (by rw [hG_e_int]; exact ENNReal.one_ne_top)
  have hGx_toReal_le : (∫ x : Fin n → 𝓧, (G_e x).toReal ∂Pn) ≤ 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hGx_toReal_int
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    have hle_G : (∫⁻ x, ENNReal.ofReal (G_e x).toReal ∂Pn) ≤ ∫⁻ x, G_e x ∂Pn :=
      lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le
    rw [← h1, hG_e_int] at hle_G; simpa [ENNReal.ofReal_le_one] using hle_G
  let U_bound : (Fin n → 𝓧) → ℝ := fun x ↦
    ((n : ℝ) * (1 - α))⁻¹ *
      (((G_e x).toReal - 1) +
        α * ∑ i : Fin n, ∫ θ : Fin m → Θ,
          (-Real.log (p_bar θ (x i)) + Real.log (p_star (x i))) ∂productPrior m Q_star +
        α * ∑ i : Fin n, (Real.log (p₀ (x i)) - Real.log (p_star (x i))) +
        (m : ℝ) * (klDiv Q_star π₀).toReal)
  have hU_bound_int : Integrable U_bound Pn :=
    ((((hGx_toReal_int.sub (integrable_const 1)).add (hbias_x_int.const_mul α)).add
      (hlog_p₀_sub_pstar_sum_int.const_mul α)).add (integrable_const _)).const_mul _
  have hdv_x : ∀ x : Fin n → 𝓧, (∀ i, 0 < p₀ (x i)) → G_e x < ∞ →
      -Real.log (gibbsPartition π_m (c x)) ≤
        -α * ∑ i : Fin n, ∫ θ : Fin m → Θ, Real.log (p_bar θ (x i)) ∂productPrior m Q_star +
          (m : ℝ) * (klDiv Q_star π₀).toReal := by
    intro x hx_pos hGx_lt
    obtain ⟨hexp_int, _, _, _⟩ := hgood x hx_pos hGx_lt
    have hlog_star_int : ∀ i : Fin n, Integrable (fun θ : Fin m → Θ ↦
        Real.log (p_bar θ (x i))) (productPrior m Q_star) :=
      fun i ↦ log_pbar_integrable_productStar hm hcond (x i)
    have hc_int_star : Integrable (c x) (productPrior m Q_star) := by
      rw [funext (hc_eq x)]
      exact (integrable_finset_sum_fn Finset.univ fun i _ ↦ hlog_star_int i).const_mul (-α)
    have hkl_prod_ne : klDiv (productPrior m Q_star) π_m ≠ ∞ := by
      dsimp [π_m]; rw [productPrior_def, productPrior_def, klDiv_pi_const, Fintype.card_fin]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hcond.kl_ne_top
    have hdv := donskerVaradhan_integral_le (Q := productPrior m Q_star) (P := π_m)
      hc_int_star.neg hexp_int hkl_prod_ne
    have hdv' : -(∫ θ, c x θ ∂productPrior m Q_star) ≤
        (klDiv (productPrior m Q_star) π_m).toReal + Real.log (∫ θ, Real.exp (-c x θ) ∂π_m) := by
      have hneg := integral_neg (μ := productPrior m Q_star) (c x)
      change (∫ θ, -(c x θ) ∂productPrior m Q_star) ≤ _ at hdv; rwa [hneg] at hdv
    have hkl_prod_eq : (klDiv (productPrior m Q_star) π_m).toReal =
        (m : ℝ) * (klDiv Q_star π₀).toReal := by
      dsimp [π_m]; rw [productPrior_def, productPrior_def, klDiv_pi_const, Fintype.card_fin,
        ENNReal.toReal_mul, ENNReal.toReal_natCast]
    have hc_int_eq : (∫ θ, c x θ ∂productPrior m Q_star) =
        -α * ∑ i : Fin n, ∫ θ, Real.log (p_bar θ (x i)) ∂productPrior m Q_star := by
      rw [funext (hc_eq x), integral_const_mul,
        integral_finset_sum_fn Finset.univ fun i _ ↦ hlog_star_int i]
    rw [gibbsPartition_eq_integral]; rw [hc_int_eq, hkl_prod_eq] at hdv'; linarith
  have hpred_ae_le : ∀ᵐ x ∂Pn,
      (renyiDiv (ENNReal.ofReal α)
        (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀).toReal ≤ U_bound x := by
    filter_upwards [hx_ae_pos, hG_e_ne_top] with x hx_pos hGx_lt
    obtain ⟨_, hQnm_prob, hdα_int, h_int_bound⟩ := hgood x hx_pos hGx_lt
    have hjen := renyiDiv_meanParticleMarginal_le_integral hm hα₀ hα₁ hcond
      (particleProGibbs (m := m) P S π₀ lam x) hdα_int
    have hdv := hdv_x x hx_pos hGx_lt
    have hsplit_sum : ∑ i : Fin n, ∫ θ : Fin m → Θ,
        (-Real.log (p_bar θ (x i)) + Real.log (p_star (x i))) ∂productPrior m Q_star =
        -(∑ i : Fin n, ∫ θ : Fin m → Θ, Real.log (p_bar θ (x i)) ∂productPrior m Q_star) +
          ∑ i : Fin n, Real.log (p_star (x i)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_int := log_pbar_integrable_productStar hm hcond (x i)
      have hadd := integral_add hi_int.neg (integrable_const (Real.log (p_star (x i))))
      have hneg := integral_neg (μ := productPrior m Q_star) (fun θ ↦ Real.log (p_bar θ (x i)))
      change (∫ θ, (-Real.log (p_bar θ (x i)) + Real.log (p_star (x i))) ∂productPrior m Q_star) =
        (∫ θ, -(Real.log (p_bar θ (x i))) ∂productPrior m Q_star) +
          ∫ _, Real.log (p_star (x i)) ∂productPrior m Q_star at hadd
      rwa [hneg, integral_const, probReal_univ, smul_eq_mul, one_mul] at hadd
    have hcomb : ((n : ℝ) * (1 - α)) * ∫ θ, dα θ ∂(particleProGibbs (m := m) P S π₀ lam x) ≤
        ((G_e x).toReal - 1) +
          α * ∑ i : Fin n, ∫ θ : Fin m → Θ,
            (-Real.log (p_bar θ (x i)) + Real.log (p_star (x i))) ∂productPrior m Q_star +
          α * ∑ i : Fin n, (Real.log (p₀ (x i)) - Real.log (p_star (x i))) +
          (m : ℝ) * (klDiv Q_star π₀).toReal := by
      rw [hsplit_sum, Finset.sum_sub_distrib]; linarith
    have hdiv := (le_div_iff₀' (mul_pos hn_pos h1α_pos)).mpr hcomb
    rw [div_eq_inv_mul] at hdiv; rw [particleProPosterior_def]; exact hjen.trans hdiv
  have hpred_meas := measurable_renyiDiv_particleProPosterior (π₀ := π₀)
    hcond.p_meas hcond.p_pos hcond.p₀_meas hcond.p_int_one hα₀ hα₁ hn hm hlam_eq hS_emp
  have hpred_int : Integrable (fun x : Fin n → 𝓧 ↦
      (renyiDiv (ENNReal.ofReal α)
        (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀).toReal) Pn :=
    hU_bound_int.mono' hpred_meas.aestronglyMeasurable
      (hpred_ae_le.mono fun x hx ↦ by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hx)
  refine ⟨hpred_int, ?_⟩
  have h_int_mono := integral_mono_ae hpred_int hU_bound_int hpred_ae_le
  have hU_eq : ∫ x : Fin n → 𝓧, U_bound x ∂Pn =
      ((n : ℝ) * (1 - α))⁻¹ *
        ((∫ x, (G_e x).toReal ∂Pn - 1) +
          α * (∫ x, ∑ i : Fin n, ∫ θ : Fin m → Θ,
            (-Real.log (p_bar θ (x i)) + Real.log (p_star (x i))) ∂productPrior m Q_star ∂Pn) +
          α * (∫ x, ∑ i : Fin n, (Real.log (p₀ (x i)) - Real.log (p_star (x i))) ∂Pn) +
          (m : ℝ) * (klDiv Q_star π₀).toReal) := by
    have h1 := integral_sub hGx_toReal_int (integrable_const (1 : ℝ))
    have h2 := integral_add (hGx_toReal_int.sub (integrable_const 1)) (hbias_x_int.const_mul α)
    have h3 := integral_add ((hGx_toReal_int.sub (integrable_const 1)).add
      (hbias_x_int.const_mul α)) (hlog_p₀_sub_pstar_sum_int.const_mul α)
    have h4 := integral_add (((hGx_toReal_int.sub (integrable_const 1)).add
      (hbias_x_int.const_mul α)).add (hlog_p₀_sub_pstar_sum_int.const_mul α))
      (integrable_const ((m : ℝ) * (klDiv Q_star π₀).toReal))
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4
    dsimp [U_bound]
    rw [integral_const_mul, h4, h3, h2, h1, integral_const_mul, integral_const_mul,
      integral_const, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have hbias_int_le : (∫ x : Fin n → 𝓧, ∑ i : Fin n, ∫ θ : Fin m → Θ,
      (-Real.log (p_bar θ (x i)) + Real.log (p_star (x i))) ∂productPrior m Q_star ∂Pn) ≤
      (n : ℝ) * ((18 * C_log) / (m : ℝ)) := by
    have hrew : (fun x : Fin n → 𝓧 ↦ ∑ i : Fin n, ∫ θ : Fin m → Θ,
        (-Real.log (p_bar θ (x i)) + Real.log (p_star (x i))) ∂productPrior m Q_star) =
        fun x ↦ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ θ : Fin m → Θ,
          (-Real.log (p_bar θ (x i)) + Real.log (p_star (x i))) ∂productPrior m Q_star) :=
      funext fun x ↦ by rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    rw [hrew, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (expected_logScoreBias_density_le hn hm hcond).2 hn_pos.le
  have hkl_sum_eq : (∫ x : Fin n → 𝓧,
      ∑ i : Fin n, (Real.log (p₀ (x i)) - Real.log (p_star (x i))) ∂Pn) =
      (n : ℝ) * (klDiv P₀ (inducedPredictive P Q_star)).toReal := by
    have hmp : ∀ i : Fin n, MeasurePreserving (Function.eval i) Pn P₀ :=
      fun i ↦ measurePreserving_eval (fun _ : Fin n ↦ P₀) i
    have hi_int : ∀ i : Fin n, Integrable (fun x : Fin n → 𝓧 ↦
        Real.log (p₀ (x i)) - Real.log (p_star (x i))) Pn :=
      fun i ↦ (hmp i).integrable_comp_of_integrable hllr_int
    rw [integral_finset_sum_fn Finset.univ fun i _ ↦ hi_int i]
    have hi_eq : ∀ i : Fin n, (∫ x : Fin n → 𝓧,
        Real.log (p₀ (x i)) - Real.log (p_star (x i)) ∂Pn) =
        (klDiv P₀ (inducedPredictive P Q_star)).toReal := fun i ↦
      (mp_integral_comp (hmp i) hllr_int).trans hkl_P0_eq.symm
    simp [hi_eq]
  rw [hU_eq, hkl_sum_eq] at h_int_mono
  have hnum_le : ((∫ x, (G_e x).toReal ∂Pn - 1) +
      α * (∫ x, ∑ i : Fin n, ∫ θ : Fin m → Θ,
        (-Real.log (p_bar θ (x i)) + Real.log (p_star (x i))) ∂productPrior m Q_star ∂Pn) +
      α * ((n : ℝ) * (klDiv P₀ (inducedPredictive P Q_star)).toReal) +
      (m : ℝ) * (klDiv Q_star π₀).toReal) ≤
      α * ((n : ℝ) * ((18 * C_log) / (m : ℝ))) +
        α * ((n : ℝ) * (klDiv P₀ (inducedPredictive P Q_star)).toReal) +
        (m : ℝ) * (klDiv Q_star π₀).toReal := by
    have h1 := mul_le_mul_of_nonneg_left hbias_int_le hα₀.le; linarith
  have hdiv_le : ((n : ℝ) * (1 - α))⁻¹ *
      (α * ((n : ℝ) * ((18 * C_log) / (m : ℝ))) +
        α * ((n : ℝ) * (klDiv P₀ (inducedPredictive P Q_star)).toReal) +
        (m : ℝ) * (klDiv Q_star π₀).toReal) =
      (α / (1 - α)) * ((klDiv P₀ (inducedPredictive P Q_star)).toReal +
        (18 * C_log) / (m : ℝ)) +
        ((m : ℝ) * (klDiv Q_star π₀).toReal) / ((n : ℝ) * (1 - α)) := by
    field_simp [hn_pos.ne', h1α_pos.ne']; ring
  exact h_int_mono.trans ((mul_le_mul_of_nonneg_left hnum_le (by positivity)).trans_eq hdiv_le)

end RenyiPredictiveConcentration

section RenyiPredictiveSpecializations

/-- **Theorem 2** (`\label{thm:predictive-concentration-kl}`, metric Borel specialization):
instantiates `expected_renyiDiv_particleProPosterior_le` directly for
`continuousLogScoringRule ν` with zero `hS_emp` evaluation binder when each density
$p_\theta$ is continuous. -/
theorem expected_renyiDiv_particleProPosterior_continuousLogScoringRule_le
    {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MetricSpace 𝓧] [MeasurableSpace 𝓧]
    [OpensMeasurableSpace 𝓧] {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧}
    [SigmaFinite ν] [Measure.IsOpenPosMeasure ν] [IsLocallyFiniteMeasure ν]
    {π₀ Q_star : Measure Θ} [IsProbabilityMeasure π₀] {C_log α lam : ℝ} {n m : ℕ}
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log)
    (hp_cont : ∀ θ, Continuous (p θ))
    (hα₀ : 0 < α) (hα₁ : α < 1) (hn : 0 < n) (hm : 0 < m)
    (hlam_eq : (m : ℝ) * lam = α * (n : ℝ))
    (hkl_P0 : klDiv (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))
      (inducedPredictive (densityKernel ν p) Q_star) ≠ ∞) :
    let P := densityKernel ν p
    let P₀ := ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)
    Integrable (fun x : Fin n → 𝓧 ↦
      (renyiDiv (ENNReal.ofReal α) (inducedPredictive P
        (particleProPosterior P (continuousLogScoringRule ν) π₀ lam m x)) P₀).toReal)
      (Measure.pi fun _ : Fin n ↦ P₀) ∧
    (∫ x : Fin n → 𝓧,
      (renyiDiv (ENNReal.ofReal α) (inducedPredictive P
        (particleProPosterior P (continuousLogScoringRule ν) π₀ lam m x)) P₀).toReal
      ∂(Measure.pi fun _ : Fin n ↦ P₀)) ≤
      (α / (1 - α)) * ((klDiv P₀ (inducedPredictive P Q_star)).toReal +
        (18 * C_log) / (m : ℝ)) +
        ((m : ℝ) * (klDiv Q_star π₀).toReal) / ((n : ℝ) * (1 - α)) :=
  expected_renyiDiv_particleProPosterior_le hcond hα₀ hα₁ hn hm hlam_eq hkl_P0
    (fun θ y ↦ continuousLogScoringRule_inducedPredictive_empiricalMeasure ν hcond.p_meas hp_cont
      (fun θ' z ↦ (hcond.p_pos θ' z).le) hm θ y)

/-- **Theorem 2** (`\label{thm:predictive-concentration-kl}`, countable-domain specialization):
instantiates `expected_renyiDiv_particleProPosterior_le` directly for `logScoringRule ν` on any
countable measurable space with positive $\sigma$-finite reference weights. -/
theorem expected_renyiDiv_particleProPosterior_logScoringRule_of_countable_le
    {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧] [Countable 𝓧]
    [MeasurableSingletonClass 𝓧] {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧}
    [SigmaFinite ν] {π₀ Q_star : Measure Θ} [IsProbabilityMeasure π₀]
    {C_log α lam : ℝ} {n m : ℕ}
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log)
    (hν_pos : ∀ y : 𝓧, ν {y} ≠ 0)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hn : 0 < n) (hm : 0 < m)
    (hlam_eq : (m : ℝ) * lam = α * (n : ℝ))
    (hkl_P0 : klDiv (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))
      (inducedPredictive (densityKernel ν p) Q_star) ≠ ∞) :
    let P := densityKernel ν p
    let P₀ := ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)
    Integrable (fun x : Fin n → 𝓧 ↦
      (renyiDiv (ENNReal.ofReal α) (inducedPredictive P
        (particleProPosterior P (logScoringRule ν) π₀ lam m x)) P₀).toReal)
      (Measure.pi fun _ : Fin n ↦ P₀) ∧
    (∫ x : Fin n → 𝓧,
      (renyiDiv (ENNReal.ofReal α) (inducedPredictive P
        (particleProPosterior P (logScoringRule ν) π₀ lam m x)) P₀).toReal
      ∂(Measure.pi fun _ : Fin n ↦ P₀)) ≤
      (α / (1 - α)) * ((klDiv P₀ (inducedPredictive P Q_star)).toReal +
        (18 * C_log) / (m : ℝ)) +
        ((m : ℝ) * (klDiv Q_star π₀).toReal) / ((n : ℝ) * (1 - α)) :=
  expected_renyiDiv_particleProPosterior_le hcond hα₀ hα₁ hn hm hlam_eq hkl_P0 (fun θ y ↦ by
    rw [inducedPredictive_densityKernel_empiricalMeasure ν hcond.p_meas
      (fun θ' z ↦ (hcond.p_pos θ' z).le) hm θ]
    exact logScoringRule_withDensity_eq_of_singleton_ne_zero ν
      (fun z ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ (hcond.p_pos (θ j) z).le))
      (hν_pos y))

end RenyiPredictiveSpecializations

section RenyiPredictiveSqrtCorollary

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- **Parametric $O(n^{-1/2})$ corollary of Theorem 2**:
choosing $m = \lceil \sqrt{n} \rceil$ and $\lambda = \alpha n / m$ balances the $O(1/m)$
finite-particle bias and the $O(m/n)$ KL penalty at the explicit $n^{-1/2}$ parametric excess rate
$(18\alpha C_{\log} + 2\,d_{\mathrm{KL}}(Q^\star; \Pi)) / ((1 - \alpha)\sqrt{n})$. -/
theorem expected_renyiDiv_particleProPosterior_sqrt_le
    {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧} [SigmaFinite ν]
    {π₀ Q_star : Measure Θ} [IsProbabilityMeasure π₀]
    {S : Measure 𝓧 → 𝓧 → ℝ} {C_log α : ℝ} {n : ℕ}
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hn : 0 < n)
    (hkl_P0 : klDiv (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))
      (inducedPredictive (densityKernel ν p) Q_star) ≠ ∞)
    (hS_emp : ∀ (θ : Fin ⌈Real.sqrt n⌉₊ → Θ) (y : 𝓧),
      S (inducedPredictive (densityKernel ν p) (empiricalMeasure θ)) y =
        -Real.log ((⌈Real.sqrt n⌉₊ : ℝ)⁻¹ * ∑ j : Fin ⌈Real.sqrt n⌉₊, p (θ j) y)) :
    let m : ℕ := ⌈Real.sqrt n⌉₊
    let lam : ℝ := α * (n : ℝ) / (m : ℝ)
    let P := densityKernel ν p
    let P₀ := ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)
    Integrable (fun x : Fin n → 𝓧 ↦
      (renyiDiv (ENNReal.ofReal α)
        (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀).toReal)
      (Measure.pi fun _ : Fin n ↦ P₀) ∧
    (∫ x : Fin n → 𝓧,
      (renyiDiv (ENNReal.ofReal α)
        (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀).toReal
      ∂(Measure.pi fun _ : Fin n ↦ P₀)) ≤
      (α / (1 - α)) * (klDiv P₀ (inducedPredictive P Q_star)).toReal +
        (18 * α * C_log + 2 * (klDiv Q_star π₀).toReal) / ((1 - α) * Real.sqrt n) := by
  have hP₀_prob : IsProbabilityMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)) :=
    isProb_p0_of_logScoreCond hcond
  have hC_log : 0 ≤ C_log := by
    have h1 : (1 : ℝ) ≤ ∫ x,
        ((∫ θ, (p θ x / ∫ θ', p θ' x ∂Q_star) ^ 4 ∂Q_star) ^ ((1 : ℝ) / 2) *
          (∫ θ, (Real.log (p θ x / ∫ θ', p θ' x ∂Q_star)) ^ 4 ∂Q_star) ^ ((1 : ℝ) / 4) + 1)
        ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p₀ x)) := by
      simpa using integral_mono (integrable_const (1 : ℝ)) hcond.moment_integrable fun x ↦
        le_add_of_nonneg_left (mul_nonneg
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _))
    linarith [hcond.moment_bdd]
  let m : ℕ := ⌈Real.sqrt n⌉₊
  let lam : ℝ := α * (n : ℝ) / (m : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hm_pos : 0 < m := Nat.one_le_ceil_iff.mpr hsqrt_pos
  have hlam_eq : (m : ℝ) * lam = α * (n : ℝ) := mul_div_cancel₀ _ (Nat.cast_pos.mpr hm_pos).ne'
  obtain ⟨hbase_int, hbase⟩ := expected_renyiDiv_particleProPosterior_le hcond hα₀ hα₁ hn hm_pos
    hlam_eq hkl_P0 hS_emp
  refine ⟨hbase_int, ?_⟩
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have hsqrt_le_m : Real.sqrt n ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le_two_sqrt : (m : ℝ) ≤ 2 * Real.sqrt n := by
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt n :=
      (Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hn))
    have hm_lt : (m : ℝ) < Real.sqrt n + 1 := by
      have := Nat.ceil_lt_add_one hsqrt_pos.le; exact_mod_cast this
    linarith
  have hterm1 : (α / (1 - α)) * ((18 * C_log) / (m : ℝ)) ≤
      (18 * α * C_log) / ((1 - α) * Real.sqrt n) := by
    have hinv : (m : ℝ)⁻¹ ≤ (Real.sqrt n)⁻¹ := inv_anti₀ hsqrt_pos hsqrt_le_m
    calc (α / (1 - α)) * ((18 * C_log) / (m : ℝ))
        = ((18 * α * C_log) / (1 - α)) * (m : ℝ)⁻¹ := by ring
      _ ≤ ((18 * α * C_log) / (1 - α)) * (Real.sqrt n)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (18 * α * C_log) / ((1 - α) * Real.sqrt n) := by field_simp [h1α_pos.ne', hsqrt_pos.ne']
  have hterm2 : ((m : ℝ) * (klDiv Q_star π₀).toReal) / ((n : ℝ) * (1 - α)) ≤
      (2 * (klDiv Q_star π₀).toReal) / ((1 - α) * Real.sqrt n) := by
    have hdiv_n : (m : ℝ) / (n : ℝ) ≤ 2 / Real.sqrt n := by
      calc (m : ℝ) / (n : ℝ)
          ≤ (2 * Real.sqrt n) / (n : ℝ) := div_le_div_of_nonneg_right hm_le_two_sqrt hn_pos.le
        _ = (2 * Real.sqrt n) / (Real.sqrt n * Real.sqrt n) := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = 2 / Real.sqrt n := by field_simp [hsqrt_pos.ne']
    calc ((m : ℝ) * (klDiv Q_star π₀).toReal) / ((n : ℝ) * (1 - α))
        = ((klDiv Q_star π₀).toReal / (1 - α)) * ((m : ℝ) / (n : ℝ)) := by
            field_simp [hn_pos.ne', h1α_pos.ne']
      _ ≤ ((klDiv Q_star π₀).toReal / (1 - α)) * (2 / Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hdiv_n (div_nonneg ENNReal.toReal_nonneg h1α_pos.le)
      _ = (2 * (klDiv Q_star π₀).toReal) / ((1 - α) * Real.sqrt n) := by
            field_simp [h1α_pos.ne', hsqrt_pos.ne']
  calc (∫ x : Fin n → 𝓧,
        (renyiDiv (ENNReal.ofReal α)
          (inducedPredictive (densityKernel ν p)
            (particleProPosterior (densityKernel ν p) S π₀ lam m x))
          (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))).toReal
        ∂(Measure.pi fun _ : Fin n ↦ ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)))
      ≤ (α / (1 - α)) * ((klDiv (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))
          (inducedPredictive (densityKernel ν p) Q_star)).toReal + (18 * C_log) / (m : ℝ)) +
          ((m : ℝ) * (klDiv Q_star π₀).toReal) / ((n : ℝ) * (1 - α)) := hbase
    _ = (α / (1 - α)) * (klDiv (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))
          (inducedPredictive (densityKernel ν p) Q_star)).toReal +
          ((α / (1 - α)) * ((18 * C_log) / (m : ℝ)) +
            ((m : ℝ) * (klDiv Q_star π₀).toReal) / ((n : ℝ) * (1 - α))) := by ring
    _ ≤ (α / (1 - α)) * (klDiv (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))
          (inducedPredictive (densityKernel ν p) Q_star)).toReal +
          ((18 * α * C_log) / ((1 - α) * Real.sqrt n) +
            (2 * (klDiv Q_star π₀).toReal) / ((1 - α) * Real.sqrt n)) :=
        add_le_add_right (add_le_add hterm1 hterm2) _
    _ = (α / (1 - α)) * (klDiv (ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))
          (inducedPredictive (densityKernel ν p) Q_star)).toReal +
          (18 * α * C_log + 2 * (klDiv Q_star π₀).toReal) / ((1 - α) * Real.sqrt n) := by ring

end RenyiPredictiveSqrtCorollary

end Papers.arxiv_2610_01818
