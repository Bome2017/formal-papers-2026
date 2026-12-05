module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "On the
   Nazarov--Shcheglova Conjecture for Sharp Sobolev Inequalities: The Case (n,p)=(3,2)",
   arXiv:2609.34516 (v1), https://arxiv.org/abs/2609.34516. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34516.ComponentEstimates

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Weak-`L^2(\mu)` Tail Estimate and Even Component Inequality

This module defines the weighted finite measure `d\mu(x) = \kappa_-(x)\,dx` on `(0, 1)`, proves
the strict weak-`L^2(\mu)` bound `\mu(\{x \in (0, 1) : \rho(x) > \lambda\}) < 1 / (4\lambda^2)`
(`\eqref{eq:q-weak-L2}`), deduces the strict set estimate
`\left(\int_E \rho\,d\mu\right)^2 < \mu(E)` (`\eqref{eq:q-set-estimate}`), and proves
Lemma 2.7 and Corollary 2.8.

## Main declarations

* `Papers.arxiv_2609_34516.even_integral_strict_lt`: Lemma 2.7.
* `Papers.arxiv_2609_34516.even_component_norm_sq_lt`: Corollary 2.8.

## Source correspondence

* `article.tex` (`arXiv:2609.34516v1`):
  * `\eqref{eq:q-mu-identities}`, `\eqref{eq:q-weak-L2}`, `\eqref{eq:q-set-estimate}`,
    `\label{lem:even-estimate}`: `even_integral_strict_lt`.
  * `\label{cor:even-component}`: `even_component_norm_sq_lt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2609_34516

open TauCeti

local instance instIsFiniteMeasureIooEven :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

private lemma ae_norm_coeFn_le_norm_top {μ : Measure ℝ} (g : Lp ℝ ∞ μ) :
    ∀ᵐ x ∂μ, ‖(g : ℝ → ℝ) x‖ ≤ ‖g‖ := by
  have hle : eLpNormEssSup (g : ℝ → ℝ) μ ≤ ENNReal.ofReal ‖g‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable g), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
  filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := (g : ℝ → ℝ)) (μ := μ)] with x hx
  have hx' : ‖(g : ℝ → ℝ) x‖ₑ ≤ ENNReal.ofReal ‖g‖ := hx.trans hle
  rw [← ofReal_norm] at hx'
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg g)).1 hx'

/-! ### Weighted measure `d\mu(x) = \kappa_-(x)\,dx` on `(0, 1)` -/

private def kappaMinusPosFn (x : ℝ) : ℝ :=
  if x ∈ Ioo (0 : ℝ) 1 then x * (1 - x) ^ 2 * (2 * x + 1) / 48 else 0

private lemma kappaMinusPosFn_measurable : Measurable kappaMinusPosFn :=
  Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

private lemma kappaMinusPosFn_nonneg (x : ℝ) : 0 ≤ kappaMinusPosFn x := by
  unfold kappaMinusPosFn
  split_ifs with hx
  · have hx0 : 0 ≤ x := (mem_Ioo.1 hx).1.le
    have hx1 : 0 ≤ 1 - x := by linarith [(mem_Ioo.1 hx).2]
    positivity
  · exact le_rfl

private lemma kappaMinusPosFn_le_one (x : ℝ) : kappaMinusPosFn x ≤ 1 := by
  unfold kappaMinusPosFn
  split_ifs with hx
  · have hx0 : 0 ≤ x := (mem_Ioo.1 hx).1.le
    have hx1 : x ≤ 1 := (mem_Ioo.1 hx).2.le
    have h1 : (1 - x) ^ 2 ≤ 1 := by nlinarith
    have h2 : 2 * x + 1 ≤ 3 := by linarith
    nlinarith
  · exact zero_le_one

private lemma kappaMinus_ae_eq_kappaMinusPosFn :
    kappaMinus =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] kappaMinusPosFn := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [kappaMinus_eq (mem_Ioo.1 hx).1 (mem_Ioo.1 hx).2]
  simp [kappaMinusPosFn, hx]

private def muKappa : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (kappaMinusPosFn x))

private lemma muKappa_apply {s : Set ℝ} (hs : MeasurableSet s) :
    muKappa s =
      ∫⁻ x in s, ENNReal.ofReal (kappaMinusPosFn x) ∂(volume.restrict (Ioo (0 : ℝ) 1)) :=
  withDensity_apply _ hs

private instance instIsFiniteMeasureMuKappa : IsFiniteMeasure muKappa := by
  refine ⟨?_⟩
  rw [muKappa_apply MeasurableSet.univ]
  have hle : ∫⁻ x in univ, ENNReal.ofReal (kappaMinusPosFn x) ∂(volume.restrict (Ioo (0 : ℝ) 1)) ≤
      ∫⁻ _ in univ, (1 : ℝ≥0∞) ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine setLIntegral_mono' MeasurableSet.univ fun x _ ↦ ?_
    exact ENNReal.ofReal_le_one.2 (kappaMinusPosFn_le_one x)
  exact hle.trans_lt (by simp)

private lemma muKappa_Ioo_eq_ofReal {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    muKappa (Ioo a b) = ENNReal.ofReal (weightW b - weightW a) := by
  rw [muKappa_apply measurableSet_Ioo]
  have hinter : (volume.restrict (Ioo (0 : ℝ) 1)).restrict (Ioo a b) =
      volume.restrict (Ioo a b) := by
    rw [Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 (fun _ hx ↦ mem_Ioo.2 ⟨lt_of_le_of_lt ha0 (mem_Ioo.1 hx).1,
        lt_of_lt_of_le (mem_Ioo.1 hx).2 hb1⟩)]
  rw [hinter]
  have hint : IntegrableOn kappaMinusPosFn (Ioo a b) volume := by
    refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const (by simp))
      kappaMinusPosFn_measurable.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (kappaMinusPosFn_nonneg x)]
    exact kappaMinusPosFn_le_one x
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ kappaMinusPosFn_nonneg)]
  congr 1
  have hae : kappaMinusPosFn =ᵐ[volume.restrict (Ioo a b)] kappaMinus := by
    have h01 := kappaMinus_ae_eq_kappaMinusPosFn
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h01 ⊢
    filter_upwards [h01] with x hx hmem
    exact (hx (Ioo_subset_Ioo ha0 hb1 hmem)).symm
  rw [integral_congr_ae hae, integral_kappaMinus_Ioo ha0 hab hb1]

private lemma muKappa_real_Ioo {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    muKappa.real (Ioo a b) = weightW b - weightW a := by
  rw [Measure.real, muKappa_Ioo_eq_ofReal ha0 hab hb1, ENNReal.toReal_ofReal]
  exact sub_nonneg.2 (weightW_strictMono.monotoneOn
    (mem_Icc.2 ⟨ha0, hab.trans hb1⟩) (mem_Icc.2 ⟨ha0.trans hab, hb1⟩) hab)

private lemma muKappa_real_Ioc_zero {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    muKappa.real (Ioc (0 : ℝ) b) = weightW b := by
  have hdiff : Ioc (0 : ℝ) b \ Ioo (0 : ℝ) b ⊆ {b} := by
    intro x hx
    obtain ⟨hx1, hnot⟩ := hx
    rw [mem_singleton_iff]
    by_contra hne
    exact hnot (mem_Ioo.2 ⟨(mem_Ioc.1 hx1).1, lt_of_le_of_ne (mem_Ioc.1 hx1).2 hne⟩)
  have hnull : muKappa {b} = 0 := by
    rw [muKappa_apply (measurableSet_singleton b)]
    exact setLIntegral_measure_zero _ _ (by simp)
  have heq : muKappa (Ioc (0 : ℝ) b) = muKappa (Ioo (0 : ℝ) b) := by
    refine le_antisymm ?_ (measure_mono Ioo_subset_Ioc_self)
    calc muKappa (Ioc (0 : ℝ) b)
        ≤ muKappa (Ioo (0 : ℝ) b ∪ {b}) := measure_mono (sdiff_subset_iff.1 hdiff)
      _ ≤ muKappa (Ioo (0 : ℝ) b) + muKappa {b} := measure_union_le _ _
      _ = muKappa (Ioo (0 : ℝ) b) := by rw [hnull, add_zero]
  rw [Measure.real, heq, ← Measure.real, muKappa_real_Ioo le_rfl hb0 hb1, weightW_zero, sub_zero]

/-! ### Continuity of `\rho` and the strict weak-`L^2(\mu)` estimate (`\eqref{eq:q-weak-L2}`) -/

private lemma kappaPlus_continuous : Continuous kappaPlus := by
  have heq : kappaPlus = fun x ↦ (1 / Real.sqrt 2) * ‖projRampR x + projRampR (-x)‖ :=
    funext kappaPlus_apply
  rw [heq]
  exact continuous_const.mul
    ((continuous_projRampR.add (continuous_projRampR.comp continuous_neg)).norm)

private lemma rhoFn_continuousOn : ContinuousOn rhoFn (Ioo (0 : ℝ) 1) := by
  have hcont : ContinuousOn
      (fun x : ℝ ↦ kappaPlus x / (x * (1 - x) ^ 2 * (2 * x + 1) / 48)) (Ioo (0 : ℝ) 1) := by
    refine kappaPlus_continuous.continuousOn.div (by fun_prop) fun x hx ↦ ?_
    have hx0 : 0 < x := (mem_Ioo.1 hx).1
    have hx1 : 0 < 1 - x := by linarith [(mem_Ioo.1 hx).2]
    positivity
  refine hcont.congr fun x hx ↦ ?_
  rw [rhoFn_apply]
  rw [kappaMinus_eq (mem_Ioo.1 hx).1 (mem_Ioo.1 hx).2]

private lemma rhoFn_nonneg_of_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ rhoFn x := by
  rw [rhoFn_apply]
  refine div_nonneg ?_ ?_
  · rw [kappaPlus_apply]; positivity
  · rw [kappaMinus_eq (mem_Ioo.1 hx).1 (mem_Ioo.1 hx).2]
    have hx0 : 0 ≤ x := (mem_Ioo.1 hx).1.le
    have hx1 : 0 ≤ 1 - x := by linarith [(mem_Ioo.1 hx).2]
    positivity

private lemma rhoFn_measurable : Measurable rhoFn := by
  have heq : rhoFn = fun x ↦ kappaPlus x / kappaMinus x := funext rhoFn_apply
  rw [heq]
  exact (kappaPlus_continuous.measurable).div kappaMinus_measurable_aux
where
  kappaMinus_measurable_aux : Measurable kappaMinus := by
    have heq : kappaMinus = fun x ↦
        ∫ y in Ioo (0 : ℝ) 1,
          (⟪projRampR x, projRampR y⟫_ℝ - ⟪projRampR x, projRampR (-y)⟫_ℝ) := by
      ext x
      simp only [kappaMinus_apply, gramKernelMinus_apply, gramKernel_apply]
    rw [heq]
    have hcont_ker : Continuous
        (fun p : ℝ × ℝ ↦ ⟪projRampR p.2, projRampR p.1⟫_ℝ - ⟪projRampR p.2, projRampR (-p.1)⟫_ℝ) :=
      (continuous_inner.comp ((continuous_projRampR.comp continuous_snd).prodMk
        (continuous_projRampR.comp continuous_fst))).sub
        (continuous_inner.comp ((continuous_projRampR.comp continuous_snd).prodMk
          ((continuous_projRampR.comp continuous_neg).comp continuous_fst)))
    exact (hcont_ker.stronglyMeasurable.integral_prod_left').measurable

private theorem muKappa_rho_gt_lt {lam : ℝ} (hlam : 0 < lam) :
    muKappa.real {x ∈ Ioo (0 : ℝ) 1 | lam < rhoFn x} < 1 / (4 * lam ^ 2) := by
  let c : ℝ := 1 / (8 * lam ^ 2)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let Eminus : Set ℝ := {x ∈ Ioc (0 : ℝ) (1 / 2) | lam < rhoFn x}
  let Eplus : Set ℝ := {x ∈ Ioo (1 / 2) 1 | lam < rhoFn x}
  have hunion : {x ∈ Ioo (0 : ℝ) 1 | lam < rhoFn x} = Eminus ∪ Eplus := by
    ext x
    simp only [Eminus, Eplus, mem_ofPred_eq, mem_union, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hrho⟩
      rcases le_or_gt x (1 / 2) with hx | hx
      · exact Or.inl ⟨⟨hx0, hx⟩, hrho⟩
      · exact Or.inr ⟨⟨hx, hx1⟩, hrho⟩
    · rintro (⟨⟨hx0, hx⟩, hrho⟩ | ⟨⟨hx, hx1⟩, hrho⟩)
      · exact ⟨⟨hx0, by linarith⟩, hrho⟩
      · exact ⟨⟨by linarith, hx1⟩, hrho⟩
  have hleft : muKappa.real Eminus < c := by
    by_cases hbig : weightW (1 / 2) < c
    · calc muKappa.real Eminus
          ≤ muKappa.real (Ioc (0 : ℝ) (1 / 2)) :=
            measureReal_mono (fun _ hx ↦ hx.1)
        _ = weightW (1 / 2) := muKappa_real_Ioc_zero (by norm_num) (by norm_num)
        _ < c := hbig
    · push Not at hbig
      have hW_cont : ContinuousOn weightW (Icc (0 : ℝ) (1 / 2)) := by
        rw [funext weightW_apply]; fun_prop
      have hmem_iv : c ∈ Icc (weightW 0) (weightW (1 / 2)) := by
        rw [weightW_zero]
        exact mem_Icc.2 ⟨hc_pos.le, hbig⟩
      obtain ⟨ξ, hξI, hWξ⟩ :=
        intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hW_cont hmem_iv
      have hξ0 : 0 < ξ := by
        by_contra h
        push Not at h
        have hξeq : ξ = 0 := le_antisymm h (mem_Icc.1 hξI).1
        rw [hξeq, weightW_zero] at hWξ
        linarith
      have hξ_tail : rhoFn ξ ^ 2 * weightW ξ < 1 / 8 :=
        rhoFn_sq_mul_weightW_lt hξ0 (mem_Icc.1 hξI).2
      have hrhoξ : rhoFn ξ < lam := by
        rw [hWξ] at hξ_tail
        have hsq : rhoFn ξ ^ 2 < lam ^ 2 := by
          have h1 : rhoFn ξ ^ 2 * (1 / (8 * lam ^ 2)) < 1 / 8 := hξ_tail
          have h2 : 0 < 8 * lam ^ 2 := by positivity
          rw [mul_one_div, div_lt_iff₀ h2] at h1
          linarith
        have hξ_mem : ξ ∈ Ioo (0 : ℝ) 1 := mem_Ioo.2 ⟨hξ0, by linarith [(mem_Icc.1 hξI).2]⟩
        nlinarith [rhoFn_nonneg_of_mem hξ_mem]
      have hnhds : {x : ℝ | rhoFn x < lam} ∈ 𝓝 ξ := by
        have hξ_mem : ξ ∈ Ioo (0 : ℝ) 1 := mem_Ioo.2 ⟨hξ0, by linarith [(mem_Icc.1 hξI).2]⟩
        exact (rhoFn_continuousOn.continuousAt (Ioo_mem_nhds hξ_mem.1 hξ_mem.2)).preimage_mem_nhds
          (Iio_mem_nhds hrhoξ)
      obtain ⟨ε, hε0, hball⟩ := Metric.mem_nhds_iff.1 hnhds
      set δ := min (ε / 2) (ξ / 2)
      have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
      have hδξ : δ < ξ := (min_le_right _ _).trans_lt (by linarith)
      have hsub : Eminus ⊆ Ioc (0 : ℝ) (ξ - δ) := by
        intro x hx
        have hx0 : 0 < x := (mem_Ioc.1 hx.1).1
        have hx12 : x ≤ 1 / 2 := (mem_Ioc.1 hx.1).2
        have hxtail : rhoFn x ^ 2 * weightW x < 1 / 8 := rhoFn_sq_mul_weightW_lt hx0 hx12
        have hWx : weightW x < weightW ξ := by
          rw [hWξ]
          have hlam2 : lam ^ 2 < rhoFn x ^ 2 := by nlinarith [hx.2]
          have hWnonneg : 0 ≤ weightW x := by
            rw [← weightW_zero]
            exact weightW_strictMono.monotoneOn (left_mem_Icc.2 zero_le_one)
              (mem_Icc.2 ⟨hx0.le, by linarith⟩) hx0.le
          have h1 : lam ^ 2 * weightW x < 1 / 8 := by nlinarith
          dsimp only [c]
          rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * lam ^ 2)]
          linarith
        have hx_lt_ξ : x < ξ := by
          by_contra h
          push Not at h
          exact not_lt.2 (weightW_strictMono.monotoneOn
            (mem_Icc.2 ⟨hξ0.le, by linarith [(mem_Icc.1 hξI).2]⟩)
            (mem_Icc.2 ⟨hx0.le, by linarith⟩) h) hWx
        refine mem_Ioc.2 ⟨hx0, ?_⟩
        by_contra hgt
        push Not at hgt
        have hdist : dist x ξ < ε := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          have hδle : δ ≤ ε / 2 := min_le_left _ _
          linarith
        have hrhox : rhoFn x < lam := hball hdist
        linarith [hx.2]
      calc muKappa.real Eminus
          ≤ muKappa.real (Ioc (0 : ℝ) (ξ - δ)) := measureReal_mono hsub
        _ = weightW (ξ - δ) :=
            muKappa_real_Ioc_zero (by linarith) (by linarith [(mem_Icc.1 hξI).2])
        _ < weightW ξ :=
            weightW_strictMono (mem_Icc.2 ⟨by linarith, by linarith [(mem_Icc.1 hξI).2]⟩)
              (mem_Icc.2 ⟨hξ0.le, by linarith [(mem_Icc.1 hξI).2]⟩) (by linarith)
        _ = c := hWξ
  have hright : muKappa.real Eplus ≤ c := by
    by_cases hbig : weightW 1 - weightW (1 / 2) < c
    · calc muKappa.real Eplus
          ≤ muKappa.real (Ioo (1 / 2) 1) := measureReal_mono (fun _ hx ↦ hx.1)
        _ = weightW 1 - weightW (1 / 2) := muKappa_real_Ioo (by norm_num) (by norm_num) le_rfl
        _ ≤ c := hbig.le
    · push Not at hbig
      let g : ℝ → ℝ := fun x ↦ weightW 1 - weightW x
      have hg_cont : ContinuousOn g (Icc (1 / 2 : ℝ) 1) := by
        dsimp only [g]; rw [funext weightW_apply]; fun_prop
      have hmem_iv : c ∈ Icc (g 1) (g (1 / 2)) := by
        dsimp only [g]
        rw [sub_self]
        exact mem_Icc.2 ⟨hc_pos.le, hbig⟩
      obtain ⟨ξ, hξI, hgξ⟩ :=
        intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1) hg_cont hmem_iv
      have hξ1 : ξ < 1 := by
        by_contra h
        push Not at h
        have hξeq : ξ = 1 := le_antisymm (mem_Icc.1 hξI).2 h
        dsimp only [g] at hgξ
        rw [hξeq, sub_self] at hgξ
        linarith
      have hsub : Eplus ⊆ Ioo ξ 1 := by
        intro x hx
        have hx12 : 1 / 2 < x := (mem_Ioo.1 hx.1).1
        have hx1 : x < 1 := (mem_Ioo.1 hx.1).2
        have hxtail : rhoFn x ^ 2 * (weightW 1 - weightW x) < 1 / 8 :=
          rhoFn_sq_mul_weightW_compl_lt hx12.le hx1
        have hgx : weightW 1 - weightW x < weightW 1 - weightW ξ := by
          change g x < g ξ
          rw [hgξ]
          have hlam2 : lam ^ 2 < rhoFn x ^ 2 := by nlinarith [hx.2]
          have hgnonneg : 0 ≤ weightW 1 - weightW x :=
            sub_nonneg.2 (weightW_strictMono.monotoneOn (mem_Icc.2 ⟨by linarith, hx1.le⟩)
              (right_mem_Icc.2 zero_le_one) hx1.le)
          have h1 : lam ^ 2 * (weightW 1 - weightW x) < 1 / 8 := by nlinarith
          dsimp only [c]
          rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * lam ^ 2)]
          linarith
        have hξx : ξ < x := by
          by_contra h
          push Not at h
          have hWle := weightW_strictMono.monotoneOn
            (mem_Icc.2 ⟨by linarith, hx1.le⟩)
            (mem_Icc.2 ⟨by linarith [(mem_Icc.1 hξI).1], hξ1.le⟩) h
          linarith
        exact mem_Ioo.2 ⟨hξx, hx1⟩
      calc muKappa.real Eplus
          ≤ muKappa.real (Ioo ξ 1) := measureReal_mono hsub
        _ = weightW 1 - weightW ξ :=
            muKappa_real_Ioo (by linarith [(mem_Icc.1 hξI).1]) hξ1.le le_rfl
        _ = c := hgξ
  calc muKappa.real {x ∈ Ioo (0 : ℝ) 1 | lam < rhoFn x}
      = muKappa.real (Eminus ∪ Eplus) := by rw [hunion]
    _ ≤ muKappa.real Eminus + muKappa.real Eplus := measureReal_union_le _ _
    _ < c + c := add_lt_add_of_lt_of_le hleft hright
    _ = 1 / (4 * lam ^ 2) := by dsimp only [c]; ring

/-! ### Set estimate (`\eqref{eq:q-set-estimate}`), Lemma 2.7, and Corollary 2.8 -/

private lemma integrableOn_rhoFn_muKappa :
    IntegrableOn rhoFn (Ioo (0 : ℝ) 1) muKappa := by
  have hprod_int : IntegrableOn (fun x ↦ kappaMinusPosFn x * rhoFn x) (Ioo (0 : ℝ) 1) volume := by
    have hae : (fun x ↦ kappaMinusPosFn x * rhoFn x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        kappaPlus := by
      filter_upwards [kappaMinus_ae_eq_kappaMinusPosFn, ae_restrict_mem measurableSet_Ioo]
        with x hx1 hx2
      rw [← hx1]
      rw [rhoFn_apply]
      have hk0 : kappaMinus x ≠ 0 := by
        rw [kappaMinus_eq (mem_Ioo.1 hx2).1 (mem_Ioo.1 hx2).2]
        have h1 : 0 < x := (mem_Ioo.1 hx2).1
        have h2 : 0 < 1 - x := by linarith [(mem_Ioo.1 hx2).2]
        positivity
      exact mul_div_cancel₀ _ hk0
    have hkp_int : IntegrableOn kappaPlus (Ioo (0 : ℝ) 1) volume :=
      kappaPlus_continuous.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    exact hkp_int.congr hae.symm
  refine ⟨rhoFn_measurable.aestronglyMeasurable, ?_⟩
  change (∫⁻ x in Ioo (0 : ℝ) 1, ‖rhoFn x‖ₑ ∂muKappa) < ⊤
  have hlint : ∫⁻ x in Ioo (0 : ℝ) 1, ‖rhoFn x‖ₑ ∂muKappa =
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (kappaMinusPosFn x * rhoFn x) := by
    calc ∫⁻ x in Ioo (0 : ℝ) 1, ‖rhoFn x‖ₑ ∂muKappa
        = ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (rhoFn x) ∂muKappa := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (rhoFn_nonneg_of_mem hx)]
      _ = ∫⁻ x in Ioo (0 : ℝ) 1,
            (ENNReal.ofReal (kappaMinusPosFn x) * ENNReal.ofReal (rhoFn x))
            ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
          unfold muKappa
          exact MeasureTheory.setLIntegral_withDensity_eq_setLIntegral_mul
            (volume.restrict (Ioo (0 : ℝ) 1)) (kappaMinusPosFn_measurable.ennreal_ofReal)
            (rhoFn_measurable.ennreal_ofReal) measurableSet_Ioo
      _ = ∫⁻ x in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (kappaMinusPosFn x * rhoFn x)
            ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
          exact (ENNReal.ofReal_mul (kappaMinusPosFn_nonneg x)).symm
      _ = ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (kappaMinusPosFn x * rhoFn x) := by
          rw [Measure.restrict_restrict_of_subset Subset.rfl]
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hprod_int (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (kappaMinusPosFn_nonneg x) (rhoFn_nonneg_of_mem hx))]
  exact ENNReal.ofReal_lt_top

private lemma lintegral_tail_inv_sq {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (1 / (4 * t ^ 2)) = ENNReal.ofReal (1 / (4 * a)) := by
  let s : ℕ → Set ℝ := fun n ↦ Ioc a (a + (n + 1 : ℝ))
  have hs_meas : ∀ n : ℕ, MeasurableSet (s n) := fun _ ↦ measurableSet_Ioc
  have hs_mono : Monotone s := fun m n hmn ↦ by
    refine Ioc_subset_Ioc_right ?_
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
    linarith
  have hs_union : (⋃ n : ℕ, s n) = Ioi a := by
    ext t
    simp only [s, mem_iUnion, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨_, ht, _⟩; exact ht
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt (t - a)
      refine ⟨n, ht, ?_⟩
      linarith
  let f : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (s n).indicator (fun t : ℝ ↦ ENNReal.ofReal (1 / (4 * t ^ 2)))
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    (Measurable.ennreal_ofReal (by fun_prop)).indicator (hs_meas n)
  have hf_mono : Monotone f := by
    intro m n hmn t
    dsimp only [f]
    by_cases ht : t ∈ s m
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hs_mono hmn ht)]
    · rw [Set.indicator_of_notMem ht]
      exact zero_le
  have hf_sup : (⨆ n : ℕ, f n) =
      (Ioi a).indicator (fun t : ℝ ↦ ENNReal.ofReal (1 / (4 * t ^ 2))) := by
    ext t
    rw [iSup_apply]
    by_cases ht : t ∈ Ioi a
    · rw [Set.indicator_of_mem ht]
      have ht_u : t ∈ ⋃ n : ℕ, s n := hs_union.symm ▸ ht
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 ht_u
      refine le_antisymm ?_ ?_
      · refine iSup_le fun n ↦ ?_
        dsimp only [f]
        by_cases htn : t ∈ s n
        · rw [Set.indicator_of_mem htn]
        · rw [Set.indicator_of_notMem htn]; exact zero_le
      · have hle := le_iSup (fun n ↦ f n t) n₀
        dsimp only [f] at hle
        rwa [Set.indicator_of_mem hn₀] at hle
    · rw [Set.indicator_of_notMem ht]
      have h0 : ∀ n : ℕ, f n t = 0 := fun n ↦ by
        dsimp only [f]
        rw [Set.indicator_of_notMem fun htn ↦ ht (hs_union ▸ mem_iUnion.2 ⟨n, htn⟩)]
      simp [h0]
  rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi, ← hf_sup]
  simp_rw [iSup_apply]
  rw [MeasureTheory.lintegral_iSup hf_meas hf_mono]
  have hterm : ∀ n : ℕ, ∫⁻ t, f n t =
      ENNReal.ofReal (1 / (4 * a) - 1 / (4 * (a + (n + 1 : ℝ)))) := by
    intro n
    dsimp only [f]
    rw [MeasureTheory.lintegral_indicator (hs_meas n)]
    set R := a + (n + 1 : ℝ)
    have haR : a ≤ R := by dsimp only [R]; linarith
    have hint_n : IntegrableOn (fun t : ℝ ↦ 1 / (4 * t ^ 2)) (Ioc a R) volume := by
      refine (ContinuousOn.integrableOn_Icc
        (f := fun t : ℝ ↦ 1 / (4 * t ^ 2)) ?_).mono_set Ioc_subset_Icc_self
      refine continuousOn_const.div (by fun_prop) fun t ht ↦ ?_
      have ht0 : 0 < t := ha.trans_le (mem_Icc.1 ht).1
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun _ ↦ by positivity)]
    congr 1
    rw [← intervalIntegral.integral_of_le haR]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -1 / (4 * t))
      (f' := fun t : ℝ ↦ 1 / (4 * t ^ 2))
      (fun t ht ↦ by
        rw [Set.uIcc_of_le haR] at ht
        have htne : t ≠ 0 := (ha.trans_le (mem_Icc.1 ht).1).ne'
        convert ((hasDerivAt_inv htne).const_mul (-1 / 4 : ℝ)) using 1 <;> ring)
      (intervalIntegrable_iff_integrableOn_Ioc_of_le haR |>.2 hint_n)
    rw [hftc]
    ring
  simp_rw [hterm]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos : 0 ≤ 1 / (4 * (a + (n + 1 : ℝ))) := by positivity
    linarith
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (4 * (ε : ℝ)))
    have hle_n := le_iSup
      (fun k : ℕ ↦ ENNReal.ofReal (1 / (4 * a) - 1 / (4 * (a + (k + 1 : ℝ))))) n
    have hbound : 1 / (4 * a) ≤
        (1 / (4 * a) - 1 / (4 * (a + (n + 1 : ℝ)))) + (ε : ℝ) := by
      have h1 : 0 < 4 * (ε : ℝ) := by positivity
      have h2 : 0 < 4 * (a + (n + 1 : ℝ)) := by positivity
      have hlt : 1 / (4 * (a + (n + 1 : ℝ))) ≤ (ε : ℝ) := by
        rw [div_le_iff₀ h2]
        rw [div_lt_iff₀ h1] at hn
        nlinarith
      linarith
    calc ENNReal.ofReal (1 / (4 * a))
        ≤ ENNReal.ofReal ((1 / (4 * a) - 1 / (4 * (a + (n + 1 : ℝ)))) + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal hbound
      _ = ENNReal.ofReal (1 / (4 * a) - 1 / (4 * (a + (n + 1 : ℝ)))) + ENNReal.ofReal (ε : ℝ) := by
          refine ENNReal.ofReal_add ?_ hε0.le
          have hle_den : 4 * a ≤ 4 * (a + (n + 1 : ℝ)) := by linarith
          exact sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) hle_den)
      _ ≤ (⨆ k : ℕ, ENNReal.ofReal (1 / (4 * a) - 1 / (4 * (a + (k + 1 : ℝ))))) + (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact add_le_add_left hle_n _

private lemma setIntegral_rhoFn_muKappa_lt {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Ioo (0 : ℝ) 1) (hm : 0 < muKappa.real E) :
    ∫ x in E, rhoFn x ∂muKappa < Real.sqrt (muKappa.real E) := by
  set m := muKappa.real E
  set lam0 := 1 / (2 * Real.sqrt m)
  have hlam0_pos : 0 < lam0 := by dsimp only [lam0]; positivity
  have hnonneg : ∀ᵐ x ∂muKappa.restrict E, 0 ≤ rhoFn x := by
    filter_upwards [ae_restrict_mem hE_meas] with x hx
    exact rhoFn_nonneg_of_mem (hE_sub hx)
  have hintE : IntegrableOn rhoFn E muKappa := integrableOn_rhoFn_muKappa.mono_set hE_sub
  have hlc : ∫ x in E, rhoFn x ∂muKappa =
      (∫⁻ t in Ioi (0 : ℝ), (muKappa.restrict E) {x | t < rhoFn x}).toReal := by
    rw [MeasureTheory.integral_eq_lintegral_pos_part_sub_lintegral_neg_part hintE]
    have hneg : ∫⁻ x in E, ENNReal.ofReal (-rhoFn x) ∂muKappa = 0 := by
      refine (lintegral_eq_zero_iff' (rhoFn_measurable.neg.ennreal_ofReal.aemeasurable)).2 ?_
      filter_upwards [hnonneg] with x hx
      exact ENNReal.ofReal_eq_zero.2 (by dsimp only [Pi.neg_apply]; linarith)
    rw [hneg, ENNReal.toReal_zero, sub_zero,
      MeasureTheory.lintegral_eq_lintegral_meas_lt _ hnonneg rhoFn_measurable.aemeasurable]
  let g : ℝ → ℝ≥0∞ := fun t ↦ if t ≤ lam0 then muKappa E else ENNReal.ofReal (1 / (4 * t ^ 2))
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ennreal_ofReal (by fun_prop))
  have hint_tail : IntegrableOn (fun t : ℝ ↦ 1 / (4 * t ^ 2)) (Ioi lam0) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦ 1 / (4 * t ^ 2)) (Ioi lam0) := by
      refine continuousOn_const.div (by fun_prop) fun t ht ↦ ?_
      have ht0 : 0 < t := hlam0_pos.trans (mem_Ioi.1 ht)
      positivity
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    have hcongr_norm : EqOn (fun t : ℝ ↦ ‖1 / (4 * t ^ 2)‖ₑ)
        (fun t : ℝ ↦ ENNReal.ofReal (1 / (4 * t ^ 2))) (Ioi lam0) := fun t _ ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi hcongr_norm,
      lintegral_tail_inv_sq hlam0_pos]
    exact ENNReal.ofReal_lt_top
  have hg_int : ∫⁻ t in Ioi (0 : ℝ), g t = ENNReal.ofReal (Real.sqrt m) := by
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) lam0 ∪ Ioi lam0 :=
      (Ioc_union_Ioi_eq_Ioi hlam0_pos.le).symm
    rw [hunion, MeasureTheory.lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    have h1 : ∫⁻ t in Ioc (0 : ℝ) lam0, g t = ENNReal.ofReal (m * lam0) := by
      have hcongr : EqOn g (fun _ ↦ muKappa E) (Ioc (0 : ℝ) lam0) := fun t ht ↦ by
        simp [g, (mem_Ioc.1 ht).2]
      rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
        setLIntegral_const, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_toReal (measure_ne_top muKappa E)]
      change ENNReal.ofReal m * ENNReal.ofReal lam0 = ENNReal.ofReal (m * lam0)
      exact (ENNReal.ofReal_mul hm.le).symm
    have h2 : ∫⁻ t in Ioi lam0, g t = ENNReal.ofReal (1 / (4 * lam0)) := by
      have hcongr : EqOn g (fun t ↦ ENNReal.ofReal (1 / (4 * t ^ 2))) (Ioi lam0) := fun t ht ↦ by
        simp [g, not_le.2 (mem_Ioi.1 ht)]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_tail_inv_sq hlam0_pos]
    rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [lam0]
    have hsq : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 hm).ne'
    calc m * (1 / (2 * Real.sqrt m)) + 1 / (4 * (1 / (2 * Real.sqrt m)))
        = (Real.sqrt m * Real.sqrt m) * (1 / (2 * Real.sqrt m)) + Real.sqrt m / 2 := by
            rw [Real.mul_self_sqrt hm.le]; field_simp; ring
      _ = Real.sqrt m := by field_simp; ring
  have hstrict_lint : ∫⁻ t in Ioi (0 : ℝ), (muKappa.restrict E) {x | t < rhoFn x} <
      ∫⁻ t in Ioi (0 : ℝ), g t := by
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) lam0 ∪ Ioi lam0 :=
      (Ioc_union_Ioi_eq_Ioi hlam0_pos.le).symm
    rw [hunion, MeasureTheory.lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same,
      MeasureTheory.lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    have hle1 : ∫⁻ t in Ioc (0 : ℝ) lam0, (muKappa.restrict E) {x | t < rhoFn x} ≤
        ∫⁻ t in Ioc (0 : ℝ) lam0, g t := by
      refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
      simp only [g, (mem_Ioc.1 ht).2, ↓reduceIte]
      rw [Measure.restrict_apply (measurableSet_lt measurable_const rhoFn_measurable)]
      exact measure_mono inter_subset_right
    have hlt2 : ∫⁻ t in Ioi lam0, (muKappa.restrict E) {x | t < rhoFn x} <
        ∫⁻ t in Ioi lam0, g t := by
      have hanti : Antitone (fun t : ℝ ↦ (muKappa.restrict E) {x | t < rhoFn x}) :=
        fun _ _ hle ↦ measure_mono fun _ hx ↦ lt_of_le_of_lt hle hx
      have hmeas_lhs : Measurable (fun t : ℝ ↦ ((muKappa.restrict E) {x | t < rhoFn x}).toReal) :=
        ENNReal.measurable_toReal.comp hanti.measurable
      have hfin_mu : ∀ t : ℝ, (muKappa.restrict E) {x | t < rhoFn x} ≠ ⊤ := fun t ↦
        ne_top_of_le_ne_top (measure_ne_top muKappa _)
          (Measure.restrict_apply_le _ _)
      have hpt_lt : ∀ t ∈ Ioi lam0,
          ((muKappa.restrict E) {x | t < rhoFn x}).toReal < 1 / (4 * t ^ 2) := by
        intro t ht
        have htpos : 0 < t := hlam0_pos.trans (mem_Ioi.1 ht)
        have hsub : {x | t < rhoFn x} ∩ E ⊆ {x ∈ Ioo (0 : ℝ) 1 | t < rhoFn x} :=
          fun x hx ↦ ⟨hE_sub hx.2, hx.1⟩
        have hle_mu : (muKappa.restrict E) {x | t < rhoFn x} ≤
            muKappa {x ∈ Ioo (0 : ℝ) 1 | t < rhoFn x} := by
          rw [Measure.restrict_apply (measurableSet_lt measurable_const rhoFn_measurable)]
          exact measure_mono hsub
        exact ((ENNReal.toReal_le_toReal (hfin_mu t) (measure_ne_top muKappa _)).2 hle_mu).trans_lt
          (muKappa_rho_gt_lt htpos)
      have hint_lhs : IntegrableOn
          (fun t : ℝ ↦ ((muKappa.restrict E) {x | t < rhoFn x}).toReal) (Ioi lam0) volume := by
        refine hint_tail.mono' hmeas_lhs.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact (hpt_lt t ht).le
      have hboch_lt : ∫ t in Ioi lam0, ((muKappa.restrict E) {x | t < rhoFn x}).toReal <
          ∫ t in Ioi lam0, 1 / (4 * t ^ 2) := by
        rw [← sub_pos, ← MeasureTheory.integral_sub hint_tail hint_lhs]
        refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              exact sub_nonneg.2 (hpt_lt t ht).le)
          (hint_tail.sub hint_lhs)).2 ?_
        have hsub_supp : Ioi lam0 ⊆
            Function.support (fun t : ℝ ↦
              1 / (4 * t ^ 2) - ((muKappa.restrict E) {x | t < rhoFn x}).toReal) ∩ Ioi lam0 := by
          intro t ht
          exact ⟨ne_of_gt (sub_pos.2 (hpt_lt t ht)), ht⟩
        exact lt_of_lt_of_le (by simp) (measure_mono hsub_supp)
      have hcongr_g : EqOn g (fun t ↦ ENNReal.ofReal (1 / (4 * t ^ 2))) (Ioi lam0) := fun t ht ↦ by
        simp [g, not_le.2 (mem_Ioi.1 ht)]
      have hcongr_lhs : EqOn (fun t : ℝ ↦ (muKappa.restrict E) {x | t < rhoFn x})
          (fun t : ℝ ↦ ENNReal.ofReal (((muKappa.restrict E) {x | t < rhoFn x}).toReal))
          (Ioi lam0) := fun t _ ↦ (ENNReal.ofReal_toReal (hfin_mu t)).symm
      have hrhs_pos : 0 < ∫ t in Ioi lam0, 1 / (4 * t ^ 2) :=
        lt_of_le_of_lt
          (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ ENNReal.toReal_nonneg)
          hboch_lt
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_g,
        setLIntegral_congr_fun measurableSet_Ioi hcongr_lhs,
        ← ofReal_integral_eq_lintegral_ofReal hint_tail (ae_of_all _ fun _ ↦ by positivity),
        ← ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      exact (ENNReal.ofReal_lt_ofReal_iff hrhs_pos).2 hboch_lt
    have htop1 : ∫⁻ t in Ioc (0 : ℝ) lam0, g t ≠ ⊤ := by
      have h1 : ∫⁻ t in Ioc (0 : ℝ) lam0, g t ≤ ∫⁻ t in Ioi (0 : ℝ), g t :=
        lintegral_mono_set Ioc_subset_Ioi_self
      rw [hg_int] at h1
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
    exact ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top htop1 hle1) hle1 hlt2
  rw [hlc]
  exact (ENNReal.toReal_lt_toReal
    (ne_top_of_lt (hstrict_lint.trans_eq hg_int))
    (hg_int ▸ ENNReal.ofReal_ne_top)).2 hstrict_lint |>.trans_eq
    (by rw [hg_int, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)])

private lemma setIntegral_rhoFn_muKappa_le {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Ioo (0 : ℝ) 1) :
    ∫ x in E, rhoFn x ∂muKappa ≤ Real.sqrt (muKappa.real E) := by
  by_cases hm : muKappa.real E = 0
  · have hE0 : muKappa E = 0 := (measureReal_eq_zero_iff (measure_ne_top muKappa E)).1 hm
    rw [hm, Real.sqrt_zero, MeasureTheory.setIntegral_measure_zero _ hE0]
  · exact (setIntegral_rhoFn_muKappa_lt hE_meas hE_sub
      (lt_of_le_of_ne measureReal_nonneg (Ne.symm hm))).le

/-- Lemma 2.7: for every `h \in L^\infty(0, 1)` with
`0 \le h(x) \le 1` a.e. and `\|h\|_{L^\infty(0, 1)} > 0`,
`\left(\int_0^1 \kappa_+(x) h(x)\,dx\right)^2 < \int_0^1 \kappa_-(x) h(x)\,dx`. -/
theorem even_integral_strict_lt (h : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hnonneg : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (h : ℝ → ℝ))
    (hle1 : (h : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (1 : ℝ))
    (hne : 0 < ‖h‖) :
    (∫ x in Ioo (0 : ℝ) 1, kappaPlus x * (h : ℝ → ℝ) x) ^ 2 <
      ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (h : ℝ → ℝ) x := by
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  have hmeas_h : Measurable (h : ℝ → ℝ) := Lp.stronglyMeasurable h |>.measurable
  have hid1 : ∫ x in Ioo (0 : ℝ) 1, kappaPlus x * (h : ℝ → ℝ) x =
      ∫ x, rhoFn x * (h : ℝ → ℝ) x ∂muKappa := by
    unfold muKappa
    rw [TauCeti.Probability.integral_withDensity_ofReal kappaMinusPosFn_measurable.aemeasurable
      (ae_of_all _ kappaMinusPosFn_nonneg)]
    refine integral_congr_ae ?_
    filter_upwards [kappaMinus_ae_eq_kappaMinusPosFn, ae_restrict_mem measurableSet_Ioo]
      with x hx1 hx2
    rw [smul_eq_mul, ← hx1]
    rw [rhoFn_apply]
    have hk0 : kappaMinus x ≠ 0 := by
      rw [kappaMinus_eq (mem_Ioo.1 hx2).1 (mem_Ioo.1 hx2).2]
      have h1 : 0 < x := (mem_Ioo.1 hx2).1
      have h2 : 0 < 1 - x := by linarith [(mem_Ioo.1 hx2).2]
      positivity
    rw [← mul_assoc, mul_div_cancel₀ _ hk0]
  have hid2 : ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (h : ℝ → ℝ) x =
      ∫ x, (h : ℝ → ℝ) x ∂muKappa := by
    unfold muKappa
    rw [TauCeti.Probability.integral_withDensity_ofReal kappaMinusPosFn_measurable.aemeasurable
      (ae_of_all _ kappaMinusPosFn_nonneg)]
    refine integral_congr_ae ?_
    filter_upwards [kappaMinus_ae_eq_kappaMinusPosFn] with x hx1
    rw [smul_eq_mul, ← hx1]
  let μ₁ := muKappa.restrict (Ioo (0 : ℝ) 1)
  let E : ℝ → Set ℝ := fun t ↦ {x ∈ Ioo (0 : ℝ) 1 | t < (h : ℝ → ℝ) x}
  have hE_meas : ∀ t : ℝ, MeasurableSet (E t) := fun t ↦
    measurableSet_Ioo.inter (measurableSet_lt measurable_const hmeas_h)
  have hE_sub : ∀ t : ℝ, E t ⊆ Ioo (0 : ℝ) 1 := fun _ _ hx ↦ hx.1
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.2 < (h : ℝ → ℝ) p.1 then rhoFn p.1 else 0
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_lt measurable_snd (hmeas_h.comp measurable_fst))
      (rhoFn_measurable.comp measurable_fst) measurable_const
  have hF_int : Integrable F (μ₁.prod μ₀) := by
    refine Integrable.mono' (g := fun p : ℝ × ℝ ↦ rhoFn p.1)
      (integrableOn_rhoFn_muKappa.comp_fst (ν := μ₀)) hF_meas.aestronglyMeasurable ?_
    have hm1 : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₀), p.1 ∈ Ioo (0 : ℝ) 1 :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hm1] with p hp
    dsimp only [F]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (rhoFn_nonneg_of_mem hp)]
    · rw [norm_zero]
      exact rhoFn_nonneg_of_mem hp
  have hfub1 : ∫ x, rhoFn x * (h : ℝ → ℝ) x ∂muKappa =
      ∫ t in Ioo (0 : ℝ) 1, ∫ x in E t, rhoFn x ∂muKappa := by
    have hrestrict : ∫ x, rhoFn x * (h : ℝ → ℝ) x ∂muKappa =
        ∫ x in Ioo (0 : ℝ) 1, rhoFn x * (h : ℝ → ℝ) x ∂muKappa := by
      have hzero : muKappa (Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [muKappa_apply measurableSet_Ioo.compl]
        exact setLIntegral_measure_zero _ _ (by simp)
      have hae_in : ∀ᵐ x ∂muKappa, x ∈ Ioo (0 : ℝ) 1 := ae_iff.2 hzero
      exact (MeasureTheory.setIntegral_eq_integral_of_ae_compl_eq_zero
        (hae_in.mono fun _ hx hnot ↦ absurd hx hnot)).symm
    have hinner_x : (fun x ↦ ∫ t in Ioo (0 : ℝ) 1, F (x, t)) =ᵐ[μ₁]
        fun x ↦ rhoFn x * (h : ℝ → ℝ) x := by
      have hae0 : ∀ᵐ x ∂μ₁, 0 ≤ (h : ℝ → ℝ) x := by
        unfold μ₁ muKappa
        exact ae_restrict_of_ae ((ae_withDensity_iff (kappaMinusPosFn_measurable.ennreal_ofReal)).2
          (by filter_upwards [hnonneg] with x hx _; exact hx))
      have hae1 : ∀ᵐ x ∂μ₁, (h : ℝ → ℝ) x ≤ 1 := by
        unfold μ₁ muKappa
        exact ae_restrict_of_ae ((ae_withDensity_iff (kappaMinusPosFn_measurable.ennreal_ofReal)).2
          (by filter_upwards [hle1] with x hx _; exact hx))
      filter_upwards [hae0, hae1] with x hx0 hx1
      have hite : EqOn (fun t ↦ F (x, t))
          ((Ioo (0 : ℝ) ((h : ℝ → ℝ) x)).indicator (fun _ ↦ rhoFn x)) (Ioo (0 : ℝ) 1) := by
        intro t ht
        dsimp only [F]
        by_cases htx : t < (h : ℝ → ℝ) x
        · have htmem : t ∈ Ioo (0 : ℝ) ((h : ℝ → ℝ) x) := mem_Ioo.2 ⟨(mem_Ioo.1 ht).1, htx⟩
          simp [htx, htmem]
        · have htmem : t ∉ Ioo (0 : ℝ) ((h : ℝ → ℝ) x) := fun hm ↦ htx (mem_Ioo.1 hm).2
          simp [htx, htmem]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hite,
        MeasureTheory.integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.2 (fun _ ht ↦ mem_Ioo.2 ⟨(mem_Ioo.1 ht).1, (mem_Ioo.1 ht).2.trans_le hx1⟩),
        MeasureTheory.integral_const, Measure.real, Measure.restrict_apply_univ,
        Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hx0, smul_eq_mul, mul_comm]
    rw [hrestrict, ← integral_congr_ae hinner_x]
    change (∫ x, ∫ t, Function.curry F x t ∂μ₀ ∂μ₁) = _
    rw [MeasureTheory.integral_integral_swap (f := Function.curry F) hF_int]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only [Function.curry]
    have hite : EqOn (fun x ↦ F (x, t)) ((E t).indicator rhoFn) (Ioo (0 : ℝ) 1) := by
      intro x hx
      by_cases ht : t < (h : ℝ → ℝ) x
      · have hxE : x ∈ E t := ⟨hx, ht⟩
        rw [Set.indicator_of_mem hxE]
        dsimp only [F]
        simp only [ite_eq_left_iff, not_lt]
        exact fun hle ↦ absurd ht (not_lt.2 hle)
      · have hxE : x ∉ E t := fun hE ↦ ht hE.2
        rw [Set.indicator_of_notMem hxE]
        dsimp only [F]
        simp only [ite_eq_right_iff]
        exact fun hlt ↦ absurd hlt ht
    change (∫ x in Ioo (0 : ℝ) 1, F (x, t) ∂muKappa) = _
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hite,
      MeasureTheory.integral_indicator (hE_meas t),
      Measure.restrict_restrict (hE_meas t), inter_eq_left.2 (hE_sub t)]
  let G : ℝ × ℝ → ℝ := fun p ↦ if p.2 < (h : ℝ → ℝ) p.1 then 1 else 0
  have hG_meas : Measurable G :=
    Measurable.ite (measurableSet_lt measurable_snd (hmeas_h.comp measurable_fst))
      measurable_const measurable_const
  have hG_int : Integrable G (μ₁.prod μ₀) := by
    refine Integrable.mono' (g := fun _ : ℝ × ℝ ↦ (1 : ℝ)) (integrable_const _)
      hG_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp only [G]
    split_ifs <;> norm_num
  have hfub2 : ∫ x, (h : ℝ → ℝ) x ∂muKappa =
      ∫ t in Ioo (0 : ℝ) 1, muKappa.real (E t) := by
    have hrestrict : ∫ x, (h : ℝ → ℝ) x ∂muKappa =
        ∫ x in Ioo (0 : ℝ) 1, (h : ℝ → ℝ) x ∂muKappa := by
      have hzero : muKappa (Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [muKappa_apply measurableSet_Ioo.compl]
        exact setLIntegral_measure_zero _ _ (by simp)
      have hae_in : ∀ᵐ x ∂muKappa, x ∈ Ioo (0 : ℝ) 1 := ae_iff.2 hzero
      exact (MeasureTheory.setIntegral_eq_integral_of_ae_compl_eq_zero
        (hae_in.mono fun _ hx hnot ↦ absurd hx hnot)).symm
    have hinner_x : (fun x ↦ ∫ t in Ioo (0 : ℝ) 1, G (x, t)) =ᵐ[μ₁] (h : ℝ → ℝ) := by
      have hae0 : ∀ᵐ x ∂μ₁, 0 ≤ (h : ℝ → ℝ) x := by
        unfold μ₁ muKappa
        exact ae_restrict_of_ae ((ae_withDensity_iff (kappaMinusPosFn_measurable.ennreal_ofReal)).2
          (by filter_upwards [hnonneg] with x hx _; exact hx))
      have hae1 : ∀ᵐ x ∂μ₁, (h : ℝ → ℝ) x ≤ 1 := by
        unfold μ₁ muKappa
        exact ae_restrict_of_ae ((ae_withDensity_iff (kappaMinusPosFn_measurable.ennreal_ofReal)).2
          (by filter_upwards [hle1] with x hx _; exact hx))
      filter_upwards [hae0, hae1] with x hx0 hx1
      have hite : EqOn (fun t ↦ G (x, t))
          ((Ioo (0 : ℝ) ((h : ℝ → ℝ) x)).indicator (fun _ ↦ (1 : ℝ))) (Ioo (0 : ℝ) 1) := by
        intro t ht
        dsimp only [G]
        by_cases htx : t < (h : ℝ → ℝ) x
        · have htmem : t ∈ Ioo (0 : ℝ) ((h : ℝ → ℝ) x) := mem_Ioo.2 ⟨(mem_Ioo.1 ht).1, htx⟩
          simp [htx, htmem]
        · have htmem : t ∉ Ioo (0 : ℝ) ((h : ℝ → ℝ) x) := fun hm ↦ htx (mem_Ioo.1 hm).2
          simp [htx, htmem]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hite,
        MeasureTheory.integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.2 (fun _ ht ↦ mem_Ioo.2 ⟨(mem_Ioo.1 ht).1, (mem_Ioo.1 ht).2.trans_le hx1⟩),
        MeasureTheory.integral_const, Measure.real, Measure.restrict_apply_univ,
        Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hx0, smul_eq_mul, mul_one]
    rw [hrestrict, ← integral_congr_ae hinner_x]
    change (∫ x, ∫ t, Function.curry G x t ∂μ₀ ∂μ₁) = _
    rw [MeasureTheory.integral_integral_swap (f := Function.curry G) hG_int]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only [Function.curry]
    have hite : EqOn (fun x ↦ G (x, t)) ((E t).indicator (fun _ ↦ (1 : ℝ))) (Ioo (0 : ℝ) 1) := by
      intro x hx
      by_cases ht : t < (h : ℝ → ℝ) x
      · have hxE : x ∈ E t := ⟨hx, ht⟩
        rw [Set.indicator_of_mem hxE]
        dsimp only [G]
        simp only [ite_eq_left_iff, not_lt]
        exact fun hle ↦ absurd ht (not_lt.2 hle)
      · have hxE : x ∉ E t := fun hE ↦ ht hE.2
        rw [Set.indicator_of_notMem hxE]
        dsimp only [G]
        simp only [ite_eq_right_iff]
        exact fun hlt ↦ absurd hlt ht
    change (∫ x in Ioo (0 : ℝ) 1, G (x, t) ∂muKappa) = _
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hite,
      MeasureTheory.integral_indicator (hE_meas t),
      Measure.restrict_restrict (hE_meas t), inter_eq_left.2 (hE_sub t),
      MeasureTheory.integral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.real, Measure.restrict_apply_univ]
  set ε := min (‖h‖ / 2) (1 / 2)
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hEε_pos : 0 < muKappa.real (E ε) := by
    have hvol_pos : μ₀ {x | ε < |(h : ℝ → ℝ) x|} ≠ 0 := by
      intro hzero
      have hbound : ‖h‖ ≤ ε := by
        rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable h)]
        refine ENNReal.toReal_le_of_le_ofReal hε0.le (eLpNormEssSup_le_of_ae_bound ?_)
        have hae : ∀ᵐ x ∂μ₀, ¬ ε < |(h : ℝ → ℝ) x| := ae_iff.2 (by simpa using hzero)
        filter_upwards [hae] with x hx
        rw [Real.norm_eq_abs]
        exact not_lt.1 hx
      have hlt : ε < ‖h‖ := (min_le_left _ _).trans_lt (by linarith)
      linarith
    have hvol_Eε : μ₀ (E ε) ≠ 0 := by
      intro hzero
      apply hvol_pos
      refine measure_mono_null_ae ?_ hzero
      filter_upwards [hnonneg, ae_restrict_mem measurableSet_Ioo] with x hx0 hxI hxabs
      rw [abs_of_nonneg hx0] at hxabs
      exact ⟨hxI, hxabs⟩
    have hmu_ne : muKappa (E ε) ≠ 0 := by
      rw [muKappa_apply (hE_meas ε)]
      intro hlint0
      have hae0 := (lintegral_eq_zero_iff'
        (kappaMinusPosFn_measurable.ennreal_ofReal.aemeasurable)).1 hlint0
      apply hvol_Eε
      rw [← Measure.restrict_apply_univ]
      refine measure_mono_null_ae ?_ (ae_iff.1 hae0)
      filter_upwards [ae_restrict_mem (hE_meas ε)] with x hx _ hκ0
      have hxI := hE_sub ε hx
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, kappaMinusPosFn, hxI, ↓reduceIte] at hκ0
      have hx_pos : 0 < x := (mem_Ioo.1 hxI).1
      have h1x_pos : 0 < 1 - x := by linarith [(mem_Ioo.1 hxI).2]
      have hpos : 0 < x * (1 - x) ^ 2 * (2 * x + 1) / 48 := by positivity
      linarith
    exact lt_of_le_of_ne measureReal_nonneg (Ne.symm ((measureReal_eq_zero_iff
      (measure_ne_top muKappa (E ε))).not.2 hmu_ne))
  have hint_f1 : IntegrableOn (fun t ↦ ∫ x in E t, rhoFn x ∂muKappa) (Ioo (0 : ℝ) 1) volume := by
    have hint_swap : Integrable (fun t ↦ ∫ x, F (x, t) ∂μ₁) μ₀ := (hF_int.swap).integral_prod_left
    refine hint_swap.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    have hite : EqOn (fun x ↦ F (x, t)) ((E t).indicator rhoFn) (Ioo (0 : ℝ) 1) := by
      intro x hx
      by_cases ht : t < (h : ℝ → ℝ) x
      · have hxE : x ∈ E t := ⟨hx, ht⟩
        rw [Set.indicator_of_mem hxE]
        dsimp only [F]
        simp only [ite_eq_left_iff, not_lt]
        exact fun hle ↦ absurd ht (not_lt.2 hle)
      · have hxE : x ∉ E t := fun hE ↦ ht hE.2
        rw [Set.indicator_of_notMem hxE]
        dsimp only [F]
        simp only [ite_eq_right_iff]
        exact fun hlt ↦ absurd hlt ht
    change (∫ x in Ioo (0 : ℝ) 1, F (x, t) ∂muKappa) = _
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hite,
      MeasureTheory.integral_indicator (hE_meas t),
      Measure.restrict_restrict (hE_meas t), inter_eq_left.2 (hE_sub t)]
  have hm_meas : Measurable (fun t : ℝ ↦ muKappa.real (E t)) := by
    have hsw_str : StronglyMeasurable (fun t ↦ ∫ x, G (x, t) ∂μ₁) :=
      hG_meas.stronglyMeasurable.integral_prod_left' (μ := μ₁)
    have hsw_meas : Measurable (fun t ↦ ∫ x, G (x, t) ∂μ₁) := hsw_str.measurable
    have heq_fn : (fun t : ℝ ↦ muKappa.real (E t)) = (fun t ↦ ∫ x, G (x, t) ∂μ₁) := by
      ext t
      have hite : EqOn (fun x ↦ G (x, t)) ((E t).indicator (fun _ ↦ (1 : ℝ))) (Ioo (0 : ℝ) 1) := by
        intro x hx
        by_cases ht : t < (h : ℝ → ℝ) x
        · have hxE : x ∈ E t := ⟨hx, ht⟩
          rw [Set.indicator_of_mem hxE]
          dsimp only [G]
          simp only [ite_eq_left_iff, not_lt]
          exact fun hle ↦ absurd ht (not_lt.2 hle)
        · have hxE : x ∉ E t := fun hE ↦ ht hE.2
          rw [Set.indicator_of_notMem hxE]
          dsimp only [G]
          simp only [ite_eq_right_iff]
          exact fun hlt ↦ absurd hlt ht
      change muKappa.real (E t) = ∫ x in Ioo (0 : ℝ) 1, G (x, t) ∂muKappa
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hite,
        MeasureTheory.integral_indicator (hE_meas t),
        Measure.restrict_restrict (hE_meas t), inter_eq_left.2 (hE_sub t),
        MeasureTheory.integral_const, smul_eq_mul, mul_one,
        Measure.real, Measure.real, Measure.restrict_apply_univ]
    rw [heq_fn]
    exact hsw_meas
  have hint_f2 : IntegrableOn (fun t ↦ Real.sqrt (muKappa.real (E t))) (Ioo (0 : ℝ) 1) volume := by
    refine Integrable.mono' (g := fun _ ↦ Real.sqrt (muKappa.real univ))
      (integrableOn_const (by simp)) hm_meas.sqrt.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (measureReal_mono (subset_univ _))
  have hstrict_t : ∫ t in Ioo (0 : ℝ) 1, ∫ x in E t, rhoFn x ∂muKappa <
      ∫ t in Ioo (0 : ℝ) 1, Real.sqrt (muKappa.real (E t)) := by
    rw [← sub_pos, ← MeasureTheory.integral_sub hint_f2 hint_f1]
    refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t ↦ sub_nonneg.2 (setIntegral_rhoFn_muKappa_le (hE_meas t) (hE_sub t)))
      (hint_f2.sub hint_f1)).2 ?_
    have hsub_supp : Ioo (0 : ℝ) ε ⊆
        Function.support (fun t ↦ Real.sqrt (muKappa.real (E t)) -
          ∫ x in E t, rhoFn x ∂muKappa) ∩ Ioo (0 : ℝ) 1 := by
      intro t ht
      refine ⟨?_, Ioo_subset_Ioo le_rfl hε1.le ht⟩
      have hsub : E ε ⊆ E t := fun x hx ↦ ⟨hx.1, (mem_Ioo.1 ht).2.trans hx.2⟩
      have hm_pos : 0 < muKappa.real (E t) := hEε_pos.trans_le (measureReal_mono hsub)
      exact ne_of_gt (sub_pos.2 (setIntegral_rhoFn_muKappa_lt (hE_meas t) (hE_sub t) hm_pos))
    exact lt_of_lt_of_le (by simp [hε0]) (measure_mono hsub_supp)
  have hcs : (∫ t in Ioo (0 : ℝ) 1, Real.sqrt (muKappa.real (E t))) ^ 2 ≤
      ∫ t in Ioo (0 : ℝ) 1, muKappa.real (E t) := by
    set c := ∫ t in Ioo (0 : ℝ) 1, Real.sqrt (muKappa.real (E t))
    have hint_mu : IntegrableOn (fun t ↦ muKappa.real (E t)) (Ioo (0 : ℝ) 1) volume := by
      refine Integrable.mono' (g := fun _ ↦ muKappa.real univ)
        (integrableOn_const (by simp)) hm_meas.aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
    have hnonneg_var : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, (Real.sqrt (muKappa.real (E t)) - c) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ t : ℝ, (Real.sqrt (muKappa.real (E t)) - c) ^ 2 =
        muKappa.real (E t) - 2 * c * Real.sqrt (muKappa.real (E t)) + c ^ 2 := fun t ↦ by
      have hsq : Real.sqrt (muKappa.real (E t)) ^ 2 = muKappa.real (E t) :=
        Real.sq_sqrt measureReal_nonneg
      nlinarith
    simp_rw [hexp] at hnonneg_var
    rw [MeasureTheory.integral_add
      (f := fun t ↦ muKappa.real (E t) - 2 * c * Real.sqrt (muKappa.real (E t)))
      (g := fun _ ↦ c ^ 2)
      (hint_mu.sub (hint_f2.const_mul (2 * c)))
      (integrableOn_const (by simp)),
      MeasureTheory.integral_sub
        (f := fun t ↦ muKappa.real (E t))
        (g := fun t ↦ 2 * c * Real.sqrt (muKappa.real (E t)))
        hint_mu (hint_f2.const_mul (2 * c)),
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const] at hnonneg_var
    have hvol1 : μ₀.real univ = 1 := by simp [μ₀, Measure.real]
    rw [smul_eq_mul, hvol1, one_mul] at hnonneg_var
    change 0 ≤ (∫ t in Ioo (0 : ℝ) 1, muKappa.real (E t)) - 2 * c * c + c ^ 2 at hnonneg_var
    linarith
  have hint_nonneg : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, ∫ x in E t, rhoFn x ∂muKappa := by
    refine integral_nonneg fun t ↦ ?_
    refine MeasureTheory.setIntegral_nonneg (hE_meas t) fun x hx ↦ ?_
    exact rhoFn_nonneg_of_mem (hE_sub t hx)
  rw [hid1, hid2, hfub1, hfub2]
  exact (pow_lt_pow_left₀ hstrict_t hint_nonneg two_ne_zero).trans_le hcs

/-- Corollary 2.8: for every `b \in L^\infty(0, 1)` with
`\|b\|_{L^\infty(0, 1)} > 0`,
`\|\int_0^1 b(x) (r_x + r_{-x})\,dx\|_{L^2(-1, 1)}^2 <
2 \|b\|_{L^\infty(0, 1)} \int_0^1 \kappa_-(x) |b(x)|\,dx`. -/
theorem even_component_norm_sq_lt (b : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hb : 0 < ‖b‖) :
    ‖∫ x in Ioo (0 : ℝ) 1, (b : ℝ → ℝ) x • (projRampR x + projRampR (-x))‖ ^ 2 <
      2 * ‖b‖ * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * |(b : ℝ → ℝ) x| := by
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  set M := ‖b‖
  let h : Lp ℝ ∞ μ₀ := (M⁻¹ : ℝ) • abs b
  have hh_coe : (h : ℝ → ℝ) =ᵐ[μ₀] fun x ↦ |(b : ℝ → ℝ) x| / M := by
    filter_upwards [Lp.coeFn_smul (M⁻¹ : ℝ) (abs b), Lp.coeFn_abs b] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, div_eq_inv_mul]
  have hh_nonneg : (0 : ℝ → ℝ) ≤ᵐ[μ₀] (h : ℝ → ℝ) := by
    filter_upwards [hh_coe] with x hx
    rw [Pi.zero_apply, hx]
    positivity
  have hh_le1 : (h : ℝ → ℝ) ≤ᵐ[μ₀] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hh_coe, ae_norm_coeFn_le_norm_top b] with x hx hbx
    rw [hx, div_le_one hb]
    rw [Real.norm_eq_abs] at hbx
    exact hbx
  have habs_norm : ‖abs b‖ = ‖b‖ := by
    refine le_antisymm ?_ ?_
    · rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg b) (eLpNormEssSup_le_of_ae_bound ?_)
      filter_upwards [Lp.coeFn_abs b, ae_norm_coeFn_le_norm_top b] with x hx hbx
      rw [hx, Real.norm_eq_abs, abs_abs]
      exact hbx
    · rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (eLpNormEssSup_le_of_ae_bound ?_)
      filter_upwards [Lp.coeFn_abs b, ae_norm_coeFn_le_norm_top (abs b)] with x hx hbx
      rw [hx, Real.norm_eq_abs, abs_abs] at hbx
      exact hbx
  have hh_norm : ‖h‖ = 1 := by
    dsimp only [h]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb), habs_norm,
      inv_mul_cancel₀ hb.ne']
  have heven := even_integral_strict_lt h hh_nonneg hh_le1 (by rw [hh_norm]; exact zero_lt_one)
  have hleft_eq : ∫ x in Ioo (0 : ℝ) 1, kappaPlus x * (h : ℝ → ℝ) x =
      (∫ x in Ioo (0 : ℝ) 1, kappaPlus x * |(b : ℝ → ℝ) x|) / M := by
    have hcongr : ∫ x in Ioo (0 : ℝ) 1, kappaPlus x * (h : ℝ → ℝ) x =
        ∫ x in Ioo (0 : ℝ) 1, M⁻¹ * (kappaPlus x * |(b : ℝ → ℝ) x|) := by
      refine integral_congr_ae ?_
      filter_upwards [hh_coe] with x hx
      rw [hx]
      ring
    rw [hcongr, MeasureTheory.integral_const_mul, div_eq_inv_mul]
  have hright_eq : ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (h : ℝ → ℝ) x =
      (∫ x in Ioo (0 : ℝ) 1, kappaMinus x * |(b : ℝ → ℝ) x|) / M := by
    have hcongr : ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (h : ℝ → ℝ) x =
        ∫ x in Ioo (0 : ℝ) 1, M⁻¹ * (kappaMinus x * |(b : ℝ → ℝ) x|) := by
      refine integral_congr_ae ?_
      filter_upwards [hh_coe] with x hx
      rw [hx]
      ring
    rw [hcongr, MeasureTheory.integral_const_mul, div_eq_inv_mul]
  rw [hleft_eq, hright_eq, div_pow, div_lt_div_iff₀ (sq_pos_of_pos hb) hb] at heven
  have hkey : (∫ x in Ioo (0 : ℝ) 1, kappaPlus x * |(b : ℝ → ℝ) x|) ^ 2 <
      M * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * |(b : ℝ → ℝ) x| := by
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hb
    nlinarith [show (∫ x in Ioo (0 : ℝ) 1, kappaPlus x * |(b : ℝ → ℝ) x|) ^ 2 * M <
      (∫ x in Ioo (0 : ℝ) 1, kappaMinus x * |(b : ℝ → ℝ) x|) * M ^ 2 by exact heven]
  have hboch : ‖∫ x in Ioo (0 : ℝ) 1, (b : ℝ → ℝ) x • (projRampR x + projRampR (-x))‖ ≤
      Real.sqrt 2 * ∫ x in Ioo (0 : ℝ) 1, kappaPlus x * |(b : ℝ → ℝ) x| := by
    calc ‖∫ x in Ioo (0 : ℝ) 1, (b : ℝ → ℝ) x • (projRampR x + projRampR (-x))‖
        ≤ ∫ x in Ioo (0 : ℝ) 1, ‖(b : ℝ → ℝ) x • (projRampR x + projRampR (-x))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ x in Ioo (0 : ℝ) 1, Real.sqrt 2 * (kappaPlus x * |(b : ℝ → ℝ) x|) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_eq_abs, kappaPlus_apply]
          have hsq : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 :=
            mul_one_div_cancel (Real.sqrt_ne_zero'.2 zero_lt_two)
          calc |(b : ℝ → ℝ) x| * ‖projRampR x + projRampR (-x)‖
              = (Real.sqrt 2 * (1 / Real.sqrt 2)) *
                  (|(b : ℝ → ℝ) x| * ‖projRampR x + projRampR (-x)‖) := by
                  rw [hsq, one_mul]
            _ = Real.sqrt 2 *
                  ((1 / Real.sqrt 2) * ‖projRampR x + projRampR (-x)‖ * |(b : ℝ → ℝ) x|) := by
                  ring
      _ = Real.sqrt 2 * ∫ x in Ioo (0 : ℝ) 1, kappaPlus x * |(b : ℝ → ℝ) x| :=
          MeasureTheory.integral_const_mul _ _
  have hboch_sq : ‖∫ x in Ioo (0 : ℝ) 1, (b : ℝ → ℝ) x • (projRampR x + projRampR (-x))‖ ^ 2 ≤
      2 * (∫ x in Ioo (0 : ℝ) 1, kappaPlus x * |(b : ℝ → ℝ) x|) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hboch 2
    rw [mul_pow, Real.sq_sqrt zero_le_two] at h1
    exact h1
  linarith

end Papers.arxiv_2609_34516

end
