module

/- Source paper attribution (adapted work):
Title: Asymptotically optimal sequential change detection for bounded means
Authors: Ashwin Ram, Aaditya Ramdas
Source: arXiv:2602.05272 (v1), https://arxiv.org/abs/2602.05272
Copyright: Copyright (c) 2026 Ashwin Ram, Aaditya Ramdas
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2602_05272.BoundedMeanDetector
public import Papers.arxiv_2602_05272.UniversalLowerBound

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Pointwise and Uniform Minimax Asymptotic Optimality for Bounded Means

This module completes the bounded-mean optimality theorem, the general
bounded-interval affine reduction, and an explicit unconditional non-degenerate witness for Ashwin
Ram and Aaditya Ramdas (`arXiv:2602.05272v1`):

1. **Pointwise asymptotic optimality (`\label{thm:bm-opt}`, Statement 2)**: for any baseline
   `m ∈ (0, 1)`, any countable family `(lam i, w i)` with `lam i ∈ (0, 1)`, dense range in
   `(0, 1)`, `0 < w i`, and `HasSum w 1`, and every post-change law `Q ∈ postChangeBoundedMean m`,
   the composite worst-case detection delay `compositeCADD (preChangeBoundedMean m) Q` of
   `boundedMeanDetector m lam w γ` is eventually finite and satisfies
   `(compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal / Real.log γ →
     1 / (klInfBoundedMean Q m).toReal`
   (`tendsto_toReal_compositeCADD_boundedMeanDetector_div_log`,
   `tendsto_compositeCADD_boundedMeanDetector_div_log`).
2. **Uniform minimax optimality on separated classes (`\label{thm:bm-opt}`, Statement 3)**:
   for every separation `Δ ∈ (0, 1 - m)` and tolerance `ε ∈ (0, 1 / 2)`, a finite mesh
   `S : Finset ι` with uniform positive weight floor `w_min > 0` captures `(1 - ε)` of
   `(klInfBoundedMean Q m).toReal` uniformly over all `Q ∈ postChangeBoundedMean (m + Δ)`
   (`exists_finset_uniform_betting_fraction`), yielding
   `sSup_{Q ∈ postChangeBoundedMean (m + Δ)} ((klInfBoundedMean Q m).toReal *
     (compositeCADD ...).toReal / Real.log γ) → 1`
   (`tendsto_sSup_toReal_klInf_mul_compositeCADD_boundedMeanDetector_div_log`,
   `tendsto_iSup_klInf_mul_compositeCADD_boundedMeanDetector_div_log`), together with the combined
   three-part theorem `boundedMeanDetector_asymptotic_optimality`.
3. **General bounded interval `[a, b]` affine reduction**: for any `a < b`, the affine measurable
   equivalence `unitIntervalEquiv a b hab : Set.Icc a b ≃ᵐ Set.Icc (0 : ℝ) 1` maps
   `preChangeIntervalMean a b m` onto `preChangeBoundedMean ((m - a) / (b - a))`,
   `postChangeIntervalMean a b m` onto `postChangeBoundedMean ((m - a) / (b - a))`, and preserves
   Kullback–Leibler divergence and composite `klInf` identically
   (`klInf_map_unitIntervalEquiv`).
4. **Unconditional non-degenerate joint-hypothesis witness**: explicit countable dense dyadic
   betting grid `dyadicBettingGrid` in `(0, 1)` and positive summable weights `dyadicBettingWeight`
   (`hasSum_dyadicBettingWeight`), together with a non-Dirac two-point witness
   `exists_nontrivial_boundedMean_optimality_witness` jointly instantiating ARL calibration, the
   universal pointwise and minimax lower bounds, and pointwise and uniform minimax optimality.

## Main declarations

* `Papers.arxiv_2602_05272.eventually_compositeCADD_boundedMeanDetector_ne_top`,
  `Papers.arxiv_2602_05272.eventually_toReal_compositeCADD_boundedMeanDetector_div_log_le`,
  `Papers.arxiv_2602_05272.tendsto_toReal_compositeCADD_boundedMeanDetector_div_log`,
  `Papers.arxiv_2602_05272.tendsto_compositeCADD_boundedMeanDetector_div_log`.
* `Papers.arxiv_2602_05272.exists_finset_uniform_betting_fraction`,
  `Papers.arxiv_2602_05272.eventually_uniform_toReal_compositeCADD_boundedMeanDetector_le`,
  `Papers.arxiv_2602_05272.tendsto_iSup_klInf_mul_compositeCADD_boundedMeanDetector_div_log`,
  `Papers.arxiv_2602_05272.boundedMeanDetector_asymptotic_optimality`, and
`Papers.arxiv_2602_05272.tendsto_sSup_toReal_klInf_mul_compositeCADD_boundedMeanDetector_div_log`
* `Papers.arxiv_2602_05272.unitIntervalEquiv`,
  `Papers.arxiv_2602_05272.unitIntervalEquiv_apply`,
  `Papers.arxiv_2602_05272.unitIntervalEquiv_symm_apply`,
  `Papers.arxiv_2602_05272.intervalMean`, `Papers.arxiv_2602_05272.intervalMean_def`,
  `Papers.arxiv_2602_05272.preChangeIntervalMean`,
  `Papers.arxiv_2602_05272.preChangeIntervalMean_def`,
  `Papers.arxiv_2602_05272.mem_preChangeIntervalMean_iff`,
  `Papers.arxiv_2602_05272.postChangeIntervalMean`,
  `Papers.arxiv_2602_05272.postChangeIntervalMean_def`,
  `Papers.arxiv_2602_05272.mem_postChangeIntervalMean_iff`,
  `Papers.arxiv_2602_05272.unitMean_map_unitIntervalEquiv`,
  `Papers.arxiv_2602_05272.mem_preChangeIntervalMean_iff_map`,
  `Papers.arxiv_2602_05272.mem_postChangeIntervalMean_iff_map`,
  `Papers.arxiv_2602_05272.klInf_map_unitIntervalEquiv`.
* `Papers.arxiv_2602_05272.dyadicBettingGrid`, `Papers.arxiv_2602_05272.dyadicBettingGrid_def`,
  `Papers.arxiv_2602_05272.dyadicBettingWeight`,
  `Papers.arxiv_2602_05272.dyadicBettingWeight_def`,
  `Papers.arxiv_2602_05272.dyadicBettingGrid_mem_Ioo`,
  `Papers.arxiv_2602_05272.subset_closure_range_dyadicBettingGrid`,
  `Papers.arxiv_2602_05272.dyadicBettingWeight_pos`,
  `Papers.arxiv_2602_05272.hasSum_dyadicBettingWeight`,
  `Papers.arxiv_2602_05272.exists_nontrivial_boundedMean_optimality_witness`.

## Source correspondence

From `arXiv:2602.05272v1` (`miscellaneous/bounded_mean.tex` and
`colt_appendix/omitted_proofs.tex`):

* `\label{thm:bm-opt}` (Statement 2):
  `Papers.arxiv_2602_05272.eventually_compositeCADD_boundedMeanDetector_ne_top`,
  `Papers.arxiv_2602_05272.eventually_toReal_compositeCADD_boundedMeanDetector_div_log_le`,
  `Papers.arxiv_2602_05272.tendsto_toReal_compositeCADD_boundedMeanDetector_div_log`,
  `Papers.arxiv_2602_05272.tendsto_compositeCADD_boundedMeanDetector_div_log`.
* `\label{eq:unif-goodlambda}`, `\label{eq:approx-max}`:
  `Papers.arxiv_2602_05272.exists_finset_uniform_betting_fraction`.
* `\label{thm:bm-opt}` (Statement 3):
  `Papers.arxiv_2602_05272.eventually_uniform_toReal_compositeCADD_boundedMeanDetector_le`,
  `Papers.arxiv_2602_05272.tendsto_iSup_klInf_mul_compositeCADD_boundedMeanDetector_div_log`, and
`Papers.arxiv_2602_05272.tendsto_sSup_toReal_klInf_mul_compositeCADD_boundedMeanDetector_div_log`
* `\label{thm:bm-opt}` (combined three-part theorem):
  `Papers.arxiv_2602_05272.boundedMeanDetector_asymptotic_optimality`.
* `miscellaneous/bounded_mean.tex` (concluding `[a, b]` remark):
  `Papers.arxiv_2602_05272.unitIntervalEquiv`, `Papers.arxiv_2602_05272.intervalMean`,
  `Papers.arxiv_2602_05272.preChangeIntervalMean`,
  `Papers.arxiv_2602_05272.postChangeIntervalMean`,
  `Papers.arxiv_2602_05272.unitMean_map_unitIntervalEquiv`,
  `Papers.arxiv_2602_05272.mem_preChangeIntervalMean_iff_map`,
  `Papers.arxiv_2602_05272.mem_postChangeIntervalMean_iff_map`,
  `Papers.arxiv_2602_05272.klInf_map_unitIntervalEquiv`.
* `\label{sec:bounded-mean}` (footnote 1 dyadic dense mixture and non-degenerate witness):
  `Papers.arxiv_2602_05272.dyadicBettingGrid`,
  `Papers.arxiv_2602_05272.dyadicBettingWeight`,
  `Papers.arxiv_2602_05272.dyadicBettingGrid_mem_Ioo`,
  `Papers.arxiv_2602_05272.subset_closure_range_dyadicBettingGrid`,
  `Papers.arxiv_2602_05272.dyadicBettingWeight_pos`,
  `Papers.arxiv_2602_05272.hasSum_dyadicBettingWeight`,
  `Papers.arxiv_2602_05272.exists_nontrivial_boundedMean_optimality_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05272

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Pointwise Asymptotic Optimality (`\label{thm:bm-opt}`, Statement 2) -/

section PointwiseOptimality

private lemma measurable_log_bettingFactor_coord (m lam_val : ℝ) (j : ℕ) :
    Measurable (fun ω : ℕ → Set.Icc (0 : ℝ) 1 ↦
      Real.log (bettingFactor m lam_val (ω j))) :=
  ((measurable_bettingFactor m lam_val).log).comp (measurable_pi_apply j)

private lemma iIndepFun_log_bettingFactor_noChangeLaw (Q : Measure (Set.Icc (0 : ℝ) 1))
    [IsProbabilityMeasure Q] (m lam_val : ℝ) :
    iIndepFun (fun j (ω : ℕ → Set.Icc (0 : ℝ) 1) ↦
      Real.log (bettingFactor m lam_val (ω j))) (noChangeLaw Q) :=
  (iIndepFun_coord_noChangeLaw Q).comp (fun _ x ↦ Real.log (bettingFactor m lam_val x))
    (fun _ ↦ (measurable_bettingFactor m lam_val).log)

private lemma identDistrib_log_bettingFactor_noChangeLaw (Q : Measure (Set.Icc (0 : ℝ) 1))
    [IsProbabilityMeasure Q] (m lam_val : ℝ) (j : ℕ) :
    IdentDistrib
      (fun ω : ℕ → Set.Icc (0 : ℝ) 1 ↦ Real.log (bettingFactor m lam_val (ω j)))
      (fun ω : ℕ → Set.Icc (0 : ℝ) 1 ↦ Real.log (bettingFactor m lam_val (ω 0)))
      (noChangeLaw Q) (noChangeLaw Q) := by
  have hmeas : Measurable (fun x : Set.Icc (0 : ℝ) 1 ↦ Real.log (bettingFactor m lam_val x)) :=
    (measurable_bettingFactor m lam_val).log
  exact
    { aemeasurable_fst := (hmeas.comp (measurable_pi_apply j)).aemeasurable
      aemeasurable_snd := (hmeas.comp (measurable_pi_apply 0)).aemeasurable
      map_eq := by
        change (noChangeLaw Q).map
            ((fun x : Set.Icc (0 : ℝ) 1 ↦ Real.log (bettingFactor m lam_val x)) ∘
              fun ω : ℕ → Set.Icc (0 : ℝ) 1 ↦ ω j) =
          (noChangeLaw Q).map
            ((fun x : Set.Icc (0 : ℝ) 1 ↦ Real.log (bettingFactor m lam_val x)) ∘
              fun ω : ℕ → Set.Icc (0 : ℝ) 1 ↦ ω 0)
        rw [← Measure.map_map hmeas (measurable_pi_apply j),
          ← Measure.map_map hmeas (measurable_pi_apply 0),
          map_coord_noChangeLaw, map_coord_noChangeLaw] }

private lemma integral_log_bettingFactor_noChangeLaw_zero (Q : Measure (Set.Icc (0 : ℝ) 1))
    [IsProbabilityMeasure Q] (m lam_val : ℝ) :
    (∫ ω : ℕ → Set.Icc (0 : ℝ) 1,
      Real.log (bettingFactor m lam_val (ω 0)) ∂noChangeLaw Q) =
      expectLogBet Q m lam_val := by
  have hmeas : StronglyMeasurable
      (fun x : Set.Icc (0 : ℝ) 1 ↦ Real.log (bettingFactor m lam_val x)) :=
    ((measurable_bettingFactor m lam_val).log).stronglyMeasurable
  have hmap := integral_map (measurable_pi_apply 0).aemeasurable hmeas.aestronglyMeasurable
    (μ := noChangeLaw Q)
  rw [map_coord_noChangeLaw] at hmap
  exact hmap.symm.trans (expectLogBet_def Q m lam_val).symm

/-- **Eventual finiteness of composite CADD**: for `m ∈ (0, 1)`, any countable dense betting
grid `lam : ι → ℝ` in `(0, 1)` with positive weights `w` summing to `1`, and any
`Q ∈ postChangeBoundedMean m`,
`compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)` is eventually finite as
`γ → ∞`. -/
theorem eventually_compositeCADD_boundedMeanDetector_ne_top {ι : Type*} [Countable ι] {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) {lam w : ι → ℝ} (hlam_mem : ∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1)
    (hlam_dense : Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.range lam)) (hw_pos : ∀ i, 0 < w i)
    (hw_one : HasSum w 1) {Q : Measure (Set.Icc (0 : ℝ) 1)} (hQ : Q ∈ postChangeBoundedMean m) :
    ∀ᶠ γ : ℝ in atTop,
      compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ) ≠ ⊤ := by
  have _ : IsProbabilityMeasure Q := (mem_postChangeBoundedMean_iff.mp hQ).1
  obtain ⟨_, ⟨⟨i₀, rfl⟩, hlam₀⟩, hge⟩ :=
    exists_mul_le_expectLogBet_of_dense hm hQ hlam_dense (by norm_num : (0 : ℝ) < 1 / 2)
  have hd_pos : 0 < expectLogBet Q m (lam i₀) := by
    have hI_pos := klInfBoundedMean_toReal_pos hm hQ
    linarith
  filter_upwards [eventually_gt_atTop (w i₀)] with γ hγ_gt
  have hγ : 0 < γ := (hw_pos i₀).trans hγ_gt
  have hu : 0 < Real.log (γ / w i₀) := Real.log_pos ((one_lt_div (hw_pos i₀)).mpr hγ_gt)
  have hlt : ∫⁻ ω', ENat.toENNReal (walkCrossingTime
      (fun j ω'' ↦ Real.log (bettingFactor m (lam i₀) (ω'' j)))
      (Real.log (γ / w i₀)) ω') ∂noChangeLaw Q < ⊤ := by
    refine lintegral_walkCrossingTime_lt_top (a := Real.log (1 - lam i₀)) (b := Real.log (1 / m))
      (measurable_log_bettingFactor_coord m (lam i₀))
      (iIndepFun_log_bettingFactor_noChangeLaw Q m (lam i₀))
      (identDistrib_log_bettingFactor_noChangeLaw Q m (lam i₀)) ?_ ?_ hu
    · rwa [integral_log_bettingFactor_noChangeLaw_zero]
    · exact Eventually.of_forall fun ω ↦
        log_bettingFactor_mem_Icc hm ⟨hlam₀.1.le, hlam₀.2⟩ (ω 0)
  have hle := compositeCADD_boundedMeanDetector_le_lintegral_walkCrossingTime
    hm (fun i ↦ ⟨(hlam_mem i).1.le, (hlam_mem i).2.le⟩) (hlam_mem i₀).2
    (fun i ↦ (hw_pos i).le) hw_one.summable (hw_pos i₀) Q hγ
  exact (hle.trans_lt hlt).ne

/-- **Quantitative asymptotic upper bound on normalized CADD**: for every
`c > 1 / (klInfBoundedMean Q m).toReal`,
`(compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal / Real.log γ ≤ c`
eventually as `γ → ∞`. -/
theorem eventually_toReal_compositeCADD_boundedMeanDetector_div_log_le {ι : Type*} [Countable ι]
    {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) {lam w : ι → ℝ}
    (hlam_mem : ∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1)
    (hlam_dense : Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.range lam)) (hw_pos : ∀ i, 0 < w i)
    (hw_one : HasSum w 1) {Q : Measure (Set.Icc (0 : ℝ) 1)} (hQ : Q ∈ postChangeBoundedMean m)
    {c : ℝ} (hc : 1 / (klInfBoundedMean Q m).toReal < c) :
    ∀ᶠ γ : ℝ in atTop,
      (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal /
        Real.log γ ≤ c := by
  have _ : IsProbabilityMeasure Q := (mem_postChangeBoundedMean_iff.mp hQ).1
  let I_Q : ℝ := (klInfBoundedMean Q m).toReal
  have hI_pos : 0 < I_Q := klInfBoundedMean_toReal_pos hm hQ
  have hc_pos : 0 < c := (one_div_pos.mpr hI_pos).trans hc
  have hinv_lt : 1 / c < I_Q := by
    rw [div_lt_iff₀ hc_pos]
    have h1 := (div_lt_iff₀ hI_pos).mp hc
    linarith
  let η : ℝ := (I_Q - 1 / c) / 2
  have hη : 0 < η := sub_pos.mpr hinv_lt |> fun h ↦ half_pos h
  obtain ⟨_, ⟨⟨iη, rfl⟩, hlamη⟩, hd_ge⟩ :=
    exists_dense_betting_fraction hm hQ hlam_dense hη
  let d : ℝ := expectLogBet Q m (lam iη)
  have hd_gt : 1 / c < d := by dsimp [d, η] at *; linarith
  have hd_pos : 0 < d := (one_div_pos.mpr hc_pos).trans hd_gt
  have hinv_d_lt : 1 / d < c := by
    rw [div_lt_iff₀ hd_pos]
    have h1 := (div_lt_iff₀ hc_pos).mp hd_gt
    linarith
  let Y : ℕ → (ℕ → Set.Icc (0 : ℝ) 1) → ℝ :=
    fun j ω ↦ Real.log (bettingFactor m (lam iη) (ω j))
  have hY_meas : ∀ j, Measurable (Y j) := measurable_log_bettingFactor_coord m (lam iη)
  have hY_indep : iIndepFun Y (noChangeLaw Q) :=
    iIndepFun_log_bettingFactor_noChangeLaw Q m (lam iη)
  have hY_ident : ∀ j, IdentDistrib (Y j) (Y 0) (noChangeLaw Q) (noChangeLaw Q) :=
    identDistrib_log_bettingFactor_noChangeLaw Q m (lam iη)
  have hY_mean : ∫ ω, Y 0 ω ∂noChangeLaw Q = d :=
    integral_log_bettingFactor_noChangeLaw_zero Q m (lam iη)
  have hY_bdd : ∀ᵐ ω ∂noChangeLaw Q,
      Y 0 ω ∈ Set.Icc (Real.log (1 - lam iη)) (Real.log (1 / m)) :=
    Eventually.of_forall fun ω ↦ log_bettingFactor_mem_Icc hm ⟨hlamη.1.le, hlamη.2⟩ (ω 0)
  have hwalk_lim : Tendsto
      (fun u : ℝ ↦ (∫⁻ ω, ENat.toENNReal (walkCrossingTime Y u ω) ∂noChangeLaw Q).toReal / u)
      atTop (𝓝 (1 / d)) := by
    simpa only [hY_mean] using
      tendsto_walkCrossingTime_expectation_div hY_meas hY_indep hY_ident (hY_mean ▸ hd_pos) hY_bdd
  have hu_tendsto : Tendsto (fun γ : ℝ ↦ Real.log (γ / w iη)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (hw_pos iη))
  have hratio1 : Tendsto
      (fun γ : ℝ ↦
        (∫⁻ ω, ENat.toENNReal (walkCrossingTime Y (Real.log (γ / w iη)) ω) ∂noChangeLaw Q).toReal /
          Real.log (γ / w iη))
      atTop (𝓝 (1 / d)) :=
    hwalk_lim.comp hu_tendsto
  have hratio2 : Tendsto (fun γ : ℝ ↦ Real.log (γ / w iη) / Real.log γ) atTop (𝓝 1) := by
    have hlog_div_lim : Tendsto (fun γ : ℝ ↦ 1 - Real.log (w iη) / Real.log γ) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    refine hlog_div_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ1
    have hγ0 : 0 < γ := zero_lt_one.trans hγ1
    have hlog_ne : Real.log γ ≠ 0 := (Real.log_pos hγ1).ne'
    rw [Real.log_div hγ0.ne' (hw_pos iη).ne', sub_div, div_self hlog_ne]
  have hprod_lim : Tendsto
      (fun γ : ℝ ↦
        ((∫⁻ ω, ENat.toENNReal (walkCrossingTime Y (Real.log (γ / w iη)) ω) ∂noChangeLaw Q).toReal /
          Real.log (γ / w iη)) * (Real.log (γ / w iη) / Real.log γ))
      atTop (𝓝 (1 / d)) := by
    simpa only [mul_one] using hratio1.mul hratio2
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop (w iη),
    hprod_lim.eventually (gt_mem_nhds hinv_d_lt)] with γ hγ1 hγw hprod_lt
  have hγ0 : 0 < γ := zero_lt_one.trans hγ1
  have hlog_pos : 0 < Real.log γ := Real.log_pos hγ1
  have hu_pos : 0 < Real.log (γ / w iη) := Real.log_pos ((one_lt_div (hw_pos iη)).mpr hγw)
  have hwalk_lt_top :
      ∫⁻ ω, ENat.toENNReal (walkCrossingTime Y (Real.log (γ / w iη)) ω) ∂noChangeLaw Q < ⊤ :=
    lintegral_walkCrossingTime_lt_top hY_meas hY_indep hY_ident (hY_mean ▸ hd_pos) hY_bdd hu_pos
  have hcadd_le := compositeCADD_boundedMeanDetector_le_lintegral_walkCrossingTime
    hm (fun i ↦ ⟨(hlam_mem i).1.le, (hlam_mem i).2.le⟩) (hlam_mem iη).2
    (fun i ↦ (hw_pos i).le) hw_one.summable (hw_pos iη) Q hγ0
  have htoReal_le :
      (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal ≤
        (∫⁻ ω, ENat.toENNReal (walkCrossingTime Y (Real.log (γ / w iη)) ω) ∂noChangeLaw Q).toReal :=
    ENNReal.toReal_mono hwalk_lt_top.ne hcadd_le
  calc (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal /
          Real.log γ
      ≤ (∫⁻ ω, ENat.toENNReal (walkCrossingTime Y (Real.log (γ / w iη)) ω) ∂noChangeLaw Q).toReal /
          Real.log γ := div_le_div_of_nonneg_right htoReal_le hlog_pos.le
    _ = ((∫⁻ ω, ENat.toENNReal (walkCrossingTime Y (Real.log (γ / w iη)) ω) ∂noChangeLaw Q).toReal /
          Real.log (γ / w iη)) * (Real.log (γ / w iη) / Real.log γ) := by
        rw [div_mul_div_cancel₀ hu_pos.ne']
    _ ≤ c := hprod_lt.le

/-- **Pointwise asymptotic optimality (`\label{thm:bm-opt}`, Statement 2, `ℝ` form)**:
for `m ∈ (0, 1)`, dense `lam` in `(0, 1)`, positive `w` with `HasSum w 1`, and
`Q ∈ postChangeBoundedMean m`, the normalized CADD
`(compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal / Real.log γ`
converges to `1 / (klInfBoundedMean Q m).toReal` as `γ → ∞`. -/
theorem tendsto_toReal_compositeCADD_boundedMeanDetector_div_log {ι : Type*} [Countable ι] {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) {lam w : ι → ℝ} (hlam_mem : ∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1)
    (hlam_dense : Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.range lam)) (hw_pos : ∀ i, 0 < w i)
    (hw_one : HasSum w 1) {Q : Measure (Set.Icc (0 : ℝ) 1)} (hQ : Q ∈ postChangeBoundedMean m) :
    Tendsto
      (fun γ : ℝ ↦
        (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal /
          Real.log γ)
      atTop (𝓝 (1 / (klInfBoundedMean Q m).toReal)) := by
  have _ : IsProbabilityMeasure Q := (mem_postChangeBoundedMean_iff.mp hQ).1
  let I_Q : ℝ := (klInfBoundedMean Q m).toReal
  have hI_pos : 0 < I_Q := klInfBoundedMean_toReal_pos hm hQ
  have hI_fin : klInf Q (preChangeBoundedMean m) < ⊤ :=
    klInfBoundedMean_def Q m ▸ klInfBoundedMean_lt_top hm hQ
  have hI_enn_pos : 0 < klInf Q (preChangeBoundedMean m) :=
    klInfBoundedMean_def Q m ▸ klInfBoundedMean_pos hQ
  have h𝓜 : ∀ P ∈ preChangeBoundedMean m, IsProbabilityMeasure P :=
    fun _ hP ↦ (mem_preChangeBoundedMean_iff.mp hP).1
  have hT_stop : ∀ γ > 0, IsStoppingTime (obsFiltration (Set.Icc (0 : ℝ) 1))
      (boundedMeanDetector m lam w γ) := fun γ _ ↦ isStoppingTime_boundedMeanDetector m lam w γ
  have hT_arl : ∀ γ > 0, ENNReal.ofReal γ ≤
      worstCaseARL (preChangeBoundedMean m) (boundedMeanDetector m lam w γ) := fun γ _ ↦
    ofReal_le_worstCaseARL_boundedMeanDetector hm
      (fun i ↦ ⟨(hlam_mem i).1.le, (hlam_mem i).2.le⟩) (fun i ↦ (hw_pos i).le) hw_one γ
  have hfin := eventually_compositeCADD_boundedMeanDetector_ne_top hm hlam_mem hlam_dense hw_pos
    hw_one hQ
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let a' : ℝ := (a + 1 / I_Q) / 2
    have ha_lt : a < a' := by dsimp [a']; linarith
    have ha'_lt : a' < 1 / (klInf Q (preChangeBoundedMean m)).toReal := by
      dsimp [a', I_Q]; rw [← klInfBoundedMean_def]; linarith
    by_cases ha'0 : a' ≤ 0
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ1
      have hnonneg : 0 ≤
          (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal /
            Real.log γ :=
        div_nonneg ENNReal.toReal_nonneg (Real.log_pos hγ1).le
      exact ha_lt.trans_le (ha'0.trans hnonneg)
    · push Not at ha'0
      filter_upwards [eventually_gt_atTop (1 : ℝ), hfin,
        eventually_le_compositeCADD_div_log h𝓜 hT_stop hT_arl hI_enn_pos hI_fin ha'_lt]
        with γ hγ1 htop hle
      have hlog_pos : 0 < Real.log γ := Real.log_pos hγ1
      have hrhs_top :
          compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ) /
            ENNReal.ofReal (Real.log γ) ≠ ⊤ :=
        ENNReal.div_ne_top htop (ENNReal.ofReal_pos.mpr hlog_pos).ne'
      have hto := ENNReal.toReal_mono hrhs_top hle
      rw [ENNReal.toReal_ofReal ha'0.le, ENNReal.toReal_div,
        ENNReal.toReal_ofReal hlog_pos.le] at hto
      exact ha_lt.trans_le hto
  · let b' : ℝ := (1 / I_Q + b) / 2
    have hb'_gt : 1 / I_Q < b' := by dsimp [b']; linarith
    have hb'_lt : b' < b := by dsimp [b']; linarith
    filter_upwards [eventually_toReal_compositeCADD_boundedMeanDetector_div_log_le
      hm hlam_mem hlam_dense hw_pos hw_one hQ hb'_gt] with γ hle
    exact hle.trans_lt hb'_lt

/-- **Pointwise asymptotic optimality (`\label{thm:bm-opt}`, Statement 2, `ℝ≥0∞` form)**:
the normalized `ℝ≥0∞` composite CADD
`compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ) /
  ENNReal.ofReal (Real.log γ)`
converges to `ENNReal.ofReal (1 / (klInfBoundedMean Q m).toReal)` as `γ → ∞`. -/
theorem tendsto_compositeCADD_boundedMeanDetector_div_log {ι : Type*} [Countable ι] {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) {lam w : ι → ℝ} (hlam_mem : ∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1)
    (hlam_dense : Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.range lam)) (hw_pos : ∀ i, 0 < w i)
    (hw_one : HasSum w 1) {Q : Measure (Set.Icc (0 : ℝ) 1)} (hQ : Q ∈ postChangeBoundedMean m) :
    Tendsto
      (fun γ : ℝ ↦
        compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ) /
          ENNReal.ofReal (Real.log γ))
      atTop (𝓝 (ENNReal.ofReal (1 / (klInfBoundedMean Q m).toReal))) := by
  have hreal := tendsto_toReal_compositeCADD_boundedMeanDetector_div_log
    hm hlam_mem hlam_dense hw_pos hw_one hQ
  have hofReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  refine hofReal.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_compositeCADD_boundedMeanDetector_ne_top hm hlam_mem hlam_dense hw_pos hw_one hQ]
    with γ hγ1 htop
  have hlog_pos : 0 < Real.log γ := Real.log_pos hγ1
  have hdiv_top :
      compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ) /
        ENNReal.ofReal (Real.log γ) ≠ ⊤ :=
    ENNReal.div_ne_top htop (ENNReal.ofReal_pos.mpr hlog_pos).ne'
  simp only [Function.comp_def, ENNReal.ofReal_div_of_pos hlog_pos, ENNReal.ofReal_toReal htop]

end PointwiseOptimality

/-! ### 2. Uniform Minimax Optimality on Separated Classes (`\label{thm:bm-opt}`, Statement 3) -/

section UniformMinimaxOptimality

/-- **Finite uniform betting mesh**: for any `m ∈ (0, 1)`,
separation `Δ ∈ (0, 1 - m)`, and tolerance `ε ∈ (0, 1 / 2)`, there exist a nonempty finite subset
`S : Finset ι` and a uniform positive weight floor `w_min > 0` such that every
`Q ∈ postChangeBoundedMean (m + Δ)` admits an index `i ∈ S` satisfying
`(1 - ε) * (klInfBoundedMean Q m).toReal ≤ expectLogBet Q m (lam i)` and `w_min ≤ w i`. -/
theorem exists_finset_uniform_betting_fraction {ι : Type*} {m Δ ε : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hΔ : Δ ∈ Set.Ioo (0 : ℝ) (1 - m))
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) {lam w : ι → ℝ}
    (hlam_dense : Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.range lam)) (hw_pos : ∀ i, 0 < w i) :
    ∃ (S : Finset ι) (w_min : ℝ), S.Nonempty ∧ 0 < w_min ∧
      ∀ Q ∈ postChangeBoundedMean (m + Δ),
        ∃ i ∈ S, (1 - ε) * (klInfBoundedMean Q m).toReal ≤ expectLogBet Q m (lam i) ∧
          w_min ≤ w i := by
  let ε' : ℝ := ε / 2
  have hε'_pos : 0 < ε' := half_pos hε.1
  have hε'_lt : ε' < 1 / 4 := by dsimp [ε']; linarith [hε.2]
  have h1ε'_pos : 0 < 1 - ε' := by linarith
  let I_low : ℝ := 2 * Δ ^ 2
  have hI_low_pos : 0 < I_low := by dsimp [I_low]; exact mul_pos two_pos (sq_pos_of_pos hΔ.1)
  have hslope_pos : 0 < 1 / m - 1 := sub_pos.mpr (one_lt_one_div hm.1 hm.2)
  let lam_low : ℝ := (1 - ε') * I_low / (1 / m - 1)
  have hlam_low_pos : 0 < lam_low := div_pos (mul_pos h1ε'_pos hI_low_pos) hslope_pos
  have hlam_low_lt_one : lam_low < 1 := by
    obtain ⟨Q₀, hQ₀⟩ := nonempty_postChangeBoundedMean (by linarith [hΔ.2] : m + Δ < 1)
    obtain ⟨hQ₀_prob, hQ₀_mean⟩ := mem_postChangeBoundedMean_iff.mp hQ₀
    have hQ₀_m : Q₀ ∈ postChangeBoundedMean m :=
      postChangeBoundedMean_anti (by linarith [hΔ.1]) hQ₀
    have hI_ge : I_low ≤ (klInfBoundedMean Q₀ m).toReal := by
      have hfin := (klInfBoundedMean_lt_top hm hQ₀_m).ne
      have hle := ENNReal.toReal_mono hfin
        (@ofReal_two_mul_sq_le_klInfBoundedMean Q₀ hQ₀_prob m Δ hΔ.1.le hQ₀_mean.le)
      rwa [ENNReal.toReal_ofReal hI_low_pos.le] at hle
    obtain ⟨lam₀, hlam₀, hmul_le⟩ := exists_mul_le_expectLogBet hm hQ₀_m hε'_pos
    have hlin := expectLogBet_le_mul_one_div_sub_one Q₀ hm ⟨hlam₀.1.le, hlam₀.2⟩
    have hlow_le : lam_low ≤ lam₀ := by
      rw [div_le_iff₀ hslope_pos]
      calc (1 - ε') * I_low ≤ (1 - ε') * (klInfBoundedMean Q₀ m).toReal :=
            mul_le_mul_of_nonneg_left hI_ge h1ε'_pos.le
        _ ≤ expectLogBet Q₀ m lam₀ := hmul_le
        _ ≤ lam₀ * (1 / m - 1) := hlin
    exact hlow_le.trans_lt hlam₀.2
  let δ : ℝ := ε' * lam_low / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt_one : δ < 1 := by dsimp [δ]; nlinarith
  let J : ℕ := ⌊1 / δ⌋₊
  have hJ_pos : 1 ≤ J := Nat.le_floor (by norm_cast; exact (one_le_div hδ_pos).mpr hδ_lt_one.le)
  have hJ_le : (J : ℝ) * δ ≤ 1 := (le_div_iff₀ hδ_pos).mp (Nat.floor_le (by positivity))
  have hgrid : ∀ j ∈ Finset.Icc 1 J,
      ∃ i : ι, (j : ℝ) * δ - δ / 2 < lam i ∧ lam i < (j : ℝ) * δ := by
    intro j hj
    obtain ⟨hj1, hjJ⟩ := Finset.mem_Icc.mp hj
    have hj1_real : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
    have hjJ_real : (j : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hjJ
    obtain ⟨_, ⟨i, rfl⟩, hlo, hhi⟩ := exists_mem_Ioo_of_subset_closure hlam_dense
      (a := (j : ℝ) * δ - δ / 2) (b := (j : ℝ) * δ)
      (by nlinarith) (by linarith) ((mul_le_mul_of_nonneg_right hjJ_real hδ_pos.le).trans hJ_le)
    exact ⟨i, hlo, hhi⟩
  choose i_of hi_lo hi_hi using fun j (hj : j ∈ Finset.Icc 1 J) ↦ hgrid j hj
  classical
  let S : Finset ι := (Finset.Icc 1 J).attach.image fun j ↦ i_of j.1 j.2
  have hS_ne : S.Nonempty := by
    refine ⟨i_of 1 (Finset.mem_Icc.mpr ⟨le_rfl, hJ_pos⟩), ?_⟩
    exact Finset.mem_image.mpr ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hJ_pos⟩⟩,
      Finset.mem_attach _ _, rfl⟩
  let w_min : ℝ := S.inf' hS_ne w
  have hw_min_pos : 0 < w_min := (Finset.lt_inf'_iff hS_ne).mpr fun i _ ↦ hw_pos i
  refine ⟨S, w_min, hS_ne, hw_min_pos, fun Q hQ ↦ ?_⟩
  obtain ⟨hQ_prob, hQ_mean⟩ := mem_postChangeBoundedMean_iff.mp hQ
  have hQ_m : Q ∈ postChangeBoundedMean m :=
    postChangeBoundedMean_anti (by linarith [hΔ.1]) hQ
  have hI_ge : I_low ≤ (klInfBoundedMean Q m).toReal := by
    have hfin := (klInfBoundedMean_lt_top hm hQ_m).ne
    have hle := ENNReal.toReal_mono hfin
      (@ofReal_two_mul_sq_le_klInfBoundedMean Q hQ_prob m Δ hΔ.1.le hQ_mean.le)
    rwa [ENNReal.toReal_ofReal hI_low_pos.le] at hle
  obtain ⟨lam_Q, hlam_Q, hmul_le⟩ := exists_mul_le_expectLogBet hm hQ_m hε'_pos
  have hlin := expectLogBet_le_mul_one_div_sub_one Q hm ⟨hlam_Q.1.le, hlam_Q.2⟩
  have hlam_Q_ge : lam_low ≤ lam_Q := by
    rw [div_le_iff₀ hslope_pos]
    calc (1 - ε') * I_low ≤ (1 - ε') * (klInfBoundedMean Q m).toReal :=
          mul_le_mul_of_nonneg_left hI_ge h1ε'_pos.le
      _ ≤ expectLogBet Q m lam_Q := hmul_le
      _ ≤ lam_Q * (1 / m - 1) := hlin
  let j_star : ℕ := ⌊lam_Q / δ⌋₊
  have hj_star_ge1 : 1 ≤ j_star :=
    Nat.le_floor (by norm_cast; refine (one_le_div hδ_pos).mpr ?_; dsimp [δ]; nlinarith)
  have hj_star_leJ : j_star ≤ J :=
    Nat.floor_mono (div_le_div_of_nonneg_right hlam_Q.2.le hδ_pos.le)
  have hj_mem : j_star ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨hj_star_ge1, hj_star_leJ⟩
  let i_star : ι := i_of j_star hj_mem
  have hi_star_mem : i_star ∈ S :=
    Finset.mem_image.mpr ⟨⟨j_star, hj_mem⟩, Finset.mem_attach _ _, rfl⟩
  have hj_floor_le : (j_star : ℝ) * δ ≤ lam_Q :=
    (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hlam_Q.1.le hδ_pos.le))
  have hlt_floor_succ : lam_Q < ((j_star : ℝ) + 1) * δ := by
    have hlt := Nat.lt_floor_add_one (lam_Q / δ)
    rw [div_lt_iff₀ hδ_pos] at hlt
    simpa only [Nat.cast_add, Nat.cast_one] using hlt
  have hlam_star_le : lam i_star ≤ lam_Q := (hi_hi j_star hj_mem).le.trans hj_floor_le
  have hlam_star_ge : (1 - ε') * lam_Q ≤ lam i_star := by
    have h1 := hi_lo j_star hj_mem
    have hδ_bound : (3 / 2) * δ ≤ ε' * lam_Q := by dsimp [δ]; nlinarith
    linarith
  let t : ℝ := lam i_star / lam_Q
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by nlinarith) hlam_Q.1.le, (div_le_one hlam_Q.1).mpr hlam_star_le⟩
  have ht_ge : 1 - ε' ≤ t := (le_div_iff₀ hlam_Q.1).mpr hlam_star_ge
  have hconc := mul_expectLogBet_le Q hm ht_mem ⟨hlam_Q.1.le, hlam_Q.2⟩
  rw [div_mul_cancel₀ _ hlam_Q.1.ne'] at hconc
  have hI_pos_Q : 0 < (klInfBoundedMean Q m).toReal := klInfBoundedMean_toReal_pos hm hQ_m
  have hsq_ge : 1 - ε ≤ (1 - ε') * (1 - ε') := by
    dsimp [ε']; nlinarith [hε.1]
  have hfinal_le : (1 - ε) * (klInfBoundedMean Q m).toReal ≤ expectLogBet Q m (lam i_star) := by
    calc (1 - ε) * (klInfBoundedMean Q m).toReal
        ≤ ((1 - ε') * (1 - ε')) * (klInfBoundedMean Q m).toReal :=
          mul_le_mul_of_nonneg_right hsq_ge hI_pos_Q.le
      _ = (1 - ε') * ((1 - ε') * (klInfBoundedMean Q m).toReal) := by ring
      _ ≤ t * expectLogBet Q m lam_Q := mul_le_mul ht_ge hmul_le
          (mul_nonneg h1ε'_pos.le hI_pos_Q.le) (by linarith)
      _ ≤ expectLogBet Q m (lam i_star) := hconc
  exact ⟨i_star, hi_star_mem, hfinal_le, Finset.inf'_le w hi_star_mem⟩

/-- **Uniform finite-threshold CADD upper bound over `postChangeBoundedMean (m + Δ)`**: for any
`m ∈ (0, 1)`, `Δ ∈ (0, 1 - m)`, and `ε ∈ (0, 1 / 2)`, there exists `C > 0` such that
eventually as `γ → ∞`, every `Q ∈ postChangeBoundedMean (m + Δ)` satisfies
`compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ) ≠ ⊤` and
`(klInfBoundedMean Q m).toReal *
  (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal ≤
  (Real.log γ + C) / (1 - ε)`. -/
theorem eventually_uniform_toReal_compositeCADD_boundedMeanDetector_le {ι : Type*} [Countable ι]
    {m Δ ε : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hΔ : Δ ∈ Set.Ioo (0 : ℝ) (1 - m))
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) {lam w : ι → ℝ}
    (hlam_mem : ∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1)
    (hlam_dense : Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.range lam)) (hw_pos : ∀ i, 0 < w i)
    (hw_one : HasSum w 1) :
    ∃ C : ℝ, ∀ᶠ γ : ℝ in atTop, ∀ Q ∈ postChangeBoundedMean (m + Δ),
      compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ) ≠ ⊤ ∧
        (klInfBoundedMean Q m).toReal *
          (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal ≤
            (Real.log γ + C) / (1 - ε) := by
  obtain ⟨S, w_min, hS_ne, hw_min_pos, hmesh⟩ :=
    exists_finset_uniform_betting_fraction hm hΔ hε hlam_dense hw_pos
  let a_min : ℝ := S.inf' hS_ne fun i ↦ Real.log (1 - lam i)
  let b_m : ℝ := Real.log (1 / m)
  let C : ℝ := Real.log (1 / w_min) + b_m
  refine ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop (max 1 (1 / w_min))] with γ hγ_max Q hQ
  have hγ1 : 1 < γ := (le_max_left _ _).trans_lt hγ_max
  have hγw_min : 1 / w_min < γ := (le_max_right _ _).trans_lt hγ_max
  have hγ0 : 0 < γ := zero_lt_one.trans hγ1
  have _ : IsProbabilityMeasure Q := (mem_postChangeBoundedMean_iff.mp hQ).1
  have hQ_m : Q ∈ postChangeBoundedMean m :=
    postChangeBoundedMean_anti (by linarith [hΔ.1]) hQ
  obtain ⟨i, hiS, hdrift_ge, hwi_ge⟩ := hmesh Q hQ
  have hI_pos : 0 < (klInfBoundedMean Q m).toReal := klInfBoundedMean_toReal_pos hm hQ_m
  have h1ε_pos : 0 < 1 - ε := by linarith [hε.2]
  have hd_pos : 0 < expectLogBet Q m (lam i) :=
    (mul_pos h1ε_pos hI_pos).trans_le hdrift_ge
  have hu_pos : 0 < Real.log (γ / w i) := by
    refine Real.log_pos ((one_lt_div (hw_pos i)).mpr ?_)
    have h1 : 1 / w i ≤ 1 / w_min := one_div_le_one_div_of_le hw_min_pos hwi_ge
    have hwi_le_one : w i ≤ 1 := by
      have hts := Summable.le_tsum hw_one.summable i fun j _ ↦ (hw_pos j).le
      rwa [hw_one.tsum_eq] at hts
    have h2 : 1 ≤ 1 / w i := (one_le_div (hw_pos i)).mpr hwi_le_one
    linarith
  have hu_le : Real.log (γ / w i) ≤ Real.log γ + Real.log (1 / w_min) := by
    calc Real.log (γ / w i)
        ≤ Real.log (γ / w_min) :=
          Real.log_le_log (div_pos hγ0 (hw_pos i))
            (div_le_div_of_nonneg_left hγ0.le hw_min_pos hwi_ge)
      _ = Real.log (γ * (1 / w_min)) := by rw [div_eq_mul_one_div]
      _ = Real.log γ + Real.log (1 / w_min) :=
          Real.log_mul hγ0.ne' (one_div_pos.mpr hw_min_pos).ne'
  let Y : ℕ → (ℕ → Set.Icc (0 : ℝ) 1) → ℝ :=
    fun j ω ↦ Real.log (bettingFactor m (lam i) (ω j))
  have hY_meas : ∀ j, Measurable (Y j) := measurable_log_bettingFactor_coord m (lam i)
  have hY_indep : iIndepFun Y (noChangeLaw Q) :=
    iIndepFun_log_bettingFactor_noChangeLaw Q m (lam i)
  have hY_ident : ∀ j, IdentDistrib (Y j) (Y 0) (noChangeLaw Q) (noChangeLaw Q) :=
    identDistrib_log_bettingFactor_noChangeLaw Q m (lam i)
  have hY_mean : ∫ ω, Y 0 ω ∂noChangeLaw Q = expectLogBet Q m (lam i) :=
    integral_log_bettingFactor_noChangeLaw_zero Q m (lam i)
  have hY_bdd : ∀ᵐ ω ∂noChangeLaw Q, Y 0 ω ∈ Set.Icc a_min b_m := by
    refine Eventually.of_forall fun ω ↦ ?_
    have hmem := log_bettingFactor_mem_Icc hm ⟨(hlam_mem i).1.le, (hlam_mem i).2⟩ (ω 0)
    exact ⟨(Finset.inf'_le (fun r ↦ Real.log (1 - lam r)) hiS).trans hmem.1, hmem.2⟩
  have hwalk_lt_top :
      ∫⁻ ω, ENat.toENNReal (walkCrossingTime Y (Real.log (γ / w i)) ω) ∂noChangeLaw Q < ⊤ :=
    lintegral_walkCrossingTime_lt_top hY_meas hY_indep hY_ident (hY_mean ▸ hd_pos) hY_bdd hu_pos
  have hcadd_le := compositeCADD_boundedMeanDetector_le_lintegral_walkCrossingTime
    hm (fun r ↦ ⟨(hlam_mem r).1.le, (hlam_mem r).2.le⟩) (hlam_mem i).2
    (fun r ↦ (hw_pos r).le) hw_one.summable (hw_pos i) Q hγ0
  have hcadd_ne_top :
      compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ) ≠ ⊤ :=
    (hcadd_le.trans_lt hwalk_lt_top).ne
  refine ⟨hcadd_ne_top, ?_⟩
  have hwalk_bound := (walkCrossingTime_expectation_bounds
    hY_meas hY_indep hY_ident (hY_mean ▸ hd_pos) hY_bdd hu_pos).2
  rw [hY_mean] at hwalk_bound
  have htoReal_le :
      (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal ≤
        (Real.log γ + C) / ((1 - ε) * (klInfBoundedMean Q m).toReal) := by
    calc (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal
        ≤ (∫⁻ ω, ENat.toENNReal
            (walkCrossingTime Y (Real.log (γ / w i)) ω) ∂noChangeLaw Q).toReal :=
          ENNReal.toReal_mono hwalk_lt_top.ne hcadd_le
      _ ≤ (Real.log (γ / w i) + b_m) / expectLogBet Q m (lam i) := hwalk_bound
      _ ≤ (Real.log γ + C) / ((1 - ε) * (klInfBoundedMean Q m).toReal) := by
          have hnum_nn : 0 ≤ Real.log (γ / w i) + b_m := by
            have hb_nn : 0 ≤ b_m := Real.log_nonneg (one_le_one_div hm.1 hm.2.le)
            linarith
          have hnum_le : Real.log (γ / w i) + b_m ≤ Real.log γ + C := by dsimp [C]; linarith
          exact div_le_div₀ (hnum_nn.trans hnum_le) hnum_le (mul_pos h1ε_pos hI_pos) hdrift_ge
  calc (klInfBoundedMean Q m).toReal *
          (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal
      ≤ (klInfBoundedMean Q m).toReal *
          ((Real.log γ + C) / ((1 - ε) * (klInfBoundedMean Q m).toReal)) :=
        mul_le_mul_of_nonneg_left htoReal_le hI_pos.le
    _ = (Real.log γ + C) / (1 - ε) := by field_simp [hI_pos.ne', h1ε_pos.ne']

/-- **Uniform minimax asymptotic optimality (`\label{thm:bm-opt}`, Statement 3, `ℝ` `sSup` form)**:
for any `m ∈ (0, 1)` and separation `Δ ∈ (0, 1 - m)`,
`sSup ((fun Q ↦ (klInfBoundedMean Q m).toReal *
  (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal /
  Real.log γ) '' postChangeBoundedMean (m + Δ)) → 1`
as `γ → ∞`. -/
theorem tendsto_sSup_toReal_klInf_mul_compositeCADD_boundedMeanDetector_div_log {ι : Type*}
    [Countable ι] {m Δ : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hΔ : Δ ∈ Set.Ioo (0 : ℝ) (1 - m))
    {lam w : ι → ℝ} (hlam_mem : ∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1)
    (hlam_dense : Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.range lam)) (hw_pos : ∀ i, 0 < w i)
    (hw_one : HasSum w 1) :
    Tendsto
      (fun γ : ℝ ↦ sSup
        ((fun Q ↦ (klInfBoundedMean Q m).toReal *
          (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal /
            Real.log γ) '' postChangeBoundedMean (m + Δ)))
      atTop (𝓝 1) := by
  have h𝓜 : ∀ P ∈ preChangeBoundedMean m, IsProbabilityMeasure P :=
    fun _ hP ↦ (mem_preChangeBoundedMean_iff.mp hP).1
  have hT_stop : ∀ γ > 0, IsStoppingTime (obsFiltration (Set.Icc (0 : ℝ) 1))
      (boundedMeanDetector m lam w γ) := fun γ _ ↦ isStoppingTime_boundedMeanDetector m lam w γ
  have hT_arl : ∀ γ > 0, ENNReal.ofReal γ ≤
      worstCaseARL (preChangeBoundedMean m) (boundedMeanDetector m lam w γ) := fun γ _ ↦
    ofReal_le_worstCaseARL_boundedMeanDetector hm
      (fun i ↦ ⟨(hlam_mem i).1.le, (hlam_mem i).2.le⟩) (fun i ↦ (hw_pos i).le) hw_one γ
  obtain ⟨Q₀, hQ₀⟩ := nonempty_postChangeBoundedMean (by linarith [hΔ.2] : m + Δ < 1)
  obtain ⟨hQ₀_prob, -⟩ := mem_postChangeBoundedMean_iff.mp hQ₀
  have hQ₀_m : Q₀ ∈ postChangeBoundedMean m :=
    postChangeBoundedMean_anti (by linarith [hΔ.1]) hQ₀
  have h𝒬 : ∃ Q ∈ postChangeBoundedMean (m + Δ),
      IsProbabilityMeasure Q ∧ 0 < klInf Q (preChangeBoundedMean m) ∧
        klInf Q (preChangeBoundedMean m) < ⊤ ∧
        ∀ᶠ γ : ℝ in atTop,
          compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ) ≠ ⊤ :=
    ⟨Q₀, hQ₀, hQ₀_prob, klInfBoundedMean_def Q₀ m ▸ klInfBoundedMean_pos hQ₀_m,
      klInfBoundedMean_def Q₀ m ▸ klInfBoundedMean_lt_top hm hQ₀_m,
      eventually_compositeCADD_boundedMeanDetector_ne_top hm hlam_mem hlam_dense hw_pos hw_one
        hQ₀_m⟩
  obtain ⟨C₄, hC₄⟩ := eventually_uniform_toReal_compositeCADD_boundedMeanDetector_le hm hΔ
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) hlam_mem hlam_dense hw_pos hw_one
  have hbdd : ∀ᶠ γ : ℝ in atTop, BddAbove
      ((fun Q ↦ (klInf Q (preChangeBoundedMean m)).toReal *
        (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal /
          Real.log γ) '' postChangeBoundedMean (m + Δ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hC₄] with γ hγ1 hunif
    have hlog_pos : 0 < Real.log γ := Real.log_pos hγ1
    refine ⟨((Real.log γ + C₄) / (1 - 1 / 4)) / Real.log γ, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    dsimp only
    rw [← klInfBoundedMean_def]
    exact div_le_div_of_nonneg_right (hunif Q hQ).2 hlog_pos.le
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let a' : ℝ := (a + 1) / 2
    have ha_lt : a < a' := by dsimp [a']; linarith
    have ha'_lt : a' < 1 := by dsimp [a']; linarith
    filter_upwards [eventually_le_sSup_toReal_klInf_mul_compositeCADD_div_log
      h𝓜 hT_stop hT_arl h𝒬 hbdd ha'_lt] with γ hle
    simp_rw [← klInfBoundedMean_def] at hle
    exact ha_lt.trans_le hle
  · let ε : ℝ := min (1 / 4) ((b - 1) / (2 * b))
    have hb_pos : 0 < b := zero_lt_one.trans hb
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε_lt : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have h1ε_pos : 0 < 1 - ε := by linarith
    have hinv_lt_b : 1 / (1 - ε) < b := by
      rw [div_lt_iff₀ h1ε_pos]
      have hε_le : ε ≤ (b - 1) / (2 * b) := min_le_right _ _
      have h1 : ε * (2 * b) ≤ b - 1 := (le_div_iff₀ (by positivity)).mp hε_le
      nlinarith
    obtain ⟨C, hC⟩ := eventually_uniform_toReal_compositeCADD_boundedMeanDetector_le hm hΔ
      ⟨hε_pos, hε_lt⟩ hlam_mem hlam_dense hw_pos hw_one
    have hlim_rhs : Tendsto (fun γ : ℝ ↦ (Real.log γ + C) / ((1 - ε) * Real.log γ))
        atTop (𝓝 (1 / (1 - ε))) := by
      have hlim2 : Tendsto (fun γ : ℝ ↦ 1 / (1 - ε) + (C / (1 - ε)) * (Real.log γ)⁻¹)
          atTop (𝓝 (1 / (1 - ε))) := by
        simpa only [Function.comp_def, mul_zero, add_zero] using
          (tendsto_const_nhds (x := 1 / (1 - ε))).add
            ((tendsto_const_nhds (x := C / (1 - ε))).mul
              (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop))
      refine hlim2.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ1
      have hlog_ne : Real.log γ ≠ 0 := (Real.log_pos hγ1).ne'
      field_simp [hlog_ne, h1ε_pos.ne']
    filter_upwards [eventually_gt_atTop (1 : ℝ), hC,
      hlim_rhs.eventually (gt_mem_nhds hinv_lt_b)] with γ hγ1 hunif hrhs_lt
    have hlog_pos : 0 < Real.log γ := Real.log_pos hγ1
    have hsSup_le : sSup
        ((fun Q ↦ (klInfBoundedMean Q m).toReal *
          (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal /
            Real.log γ) '' postChangeBoundedMean (m + Δ)) ≤
        (Real.log γ + C) / ((1 - ε) * Real.log γ) := by
      refine csSup_le ⟨_, Q₀, hQ₀, rfl⟩ ?_
      rintro _ ⟨Q, hQ, rfl⟩
      calc (klInfBoundedMean Q m).toReal *
              (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal /
                Real.log γ
          ≤ ((Real.log γ + C) / (1 - ε)) / Real.log γ :=
            div_le_div_of_nonneg_right (hunif Q hQ).2 hlog_pos.le
        _ = (Real.log γ + C) / ((1 - ε) * Real.log γ) := div_div _ _ _
    exact hsSup_le.trans_lt hrhs_lt

/-- **Uniform minimax asymptotic optimality (`\label{thm:bm-opt}`, Statement 3, `ℝ≥0∞` form)**:
for any `m ∈ (0, 1)` and separation `Δ ∈ (0, 1 - m)`,
`⨆ Q ∈ postChangeBoundedMean (m + Δ), (klInfBoundedMean Q m *
  compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)) /
  ENNReal.ofReal (Real.log γ) → 1`
as `γ → ∞`. -/
theorem tendsto_iSup_klInf_mul_compositeCADD_boundedMeanDetector_div_log {ι : Type*}
    [Countable ι] {m Δ : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hΔ : Δ ∈ Set.Ioo (0 : ℝ) (1 - m))
    {lam w : ι → ℝ} (hlam_mem : ∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1)
    (hlam_dense : Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.range lam)) (hw_pos : ∀ i, 0 < w i)
    (hw_one : HasSum w 1) :
    Tendsto
      (fun γ : ℝ ↦ ⨆ Q ∈ postChangeBoundedMean (m + Δ),
        (klInfBoundedMean Q m *
          compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)) /
            ENNReal.ofReal (Real.log γ))
      atTop (𝓝 1) := by
  have hreal := tendsto_sSup_toReal_klInf_mul_compositeCADD_boundedMeanDetector_div_log
    hm hΔ hlam_mem hlam_dense hw_pos hw_one
  have hofReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  simp only [Function.comp_def, ENNReal.ofReal_one] at hofReal
  obtain ⟨Q₀, hQ₀⟩ := nonempty_postChangeBoundedMean (by linarith [hΔ.2] : m + Δ < 1)
  obtain ⟨C₄, hC₄⟩ := eventually_uniform_toReal_compositeCADD_boundedMeanDetector_le hm hΔ
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) hlam_mem hlam_dense hw_pos hw_one
  refine hofReal.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hC₄] with γ hγ1 hunif
  have hlog_pos : 0 < Real.log γ := Real.log_pos hγ1
  have hbdd : BddAbove
      ((fun Q ↦ (klInfBoundedMean Q m).toReal *
        (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal /
          Real.log γ) '' postChangeBoundedMean (m + Δ)) := by
    refine ⟨((Real.log γ + C₄) / (1 - 1 / 4)) / Real.log γ, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact div_le_div_of_nonneg_right (hunif Q hQ).2 hlog_pos.le
  have hterm_eq : ∀ Q ∈ postChangeBoundedMean (m + Δ),
      (klInfBoundedMean Q m *
        compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)) /
          ENNReal.ofReal (Real.log γ) =
        ENNReal.ofReal ((klInfBoundedMean Q m).toReal *
          (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal /
            Real.log γ) := by
    intro Q hQ
    have hQ_m : Q ∈ postChangeBoundedMean m :=
      postChangeBoundedMean_anti (by linarith [hΔ.1]) hQ
    have hI_fin := (klInfBoundedMean_lt_top hm hQ_m).ne
    have hC_fin := (hunif Q hQ).1
    conv_lhs => rw [← ENNReal.ofReal_toReal hI_fin, ← ENNReal.ofReal_toReal hC_fin]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_div_of_pos hlog_pos]
  apply le_antisymm
  · refine ENNReal.ofReal_le_of_le_toReal ?_
    let S_set : Set ℝ :=
      (fun Q ↦ (klInfBoundedMean Q m).toReal *
        (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal /
          Real.log γ) '' postChangeBoundedMean (m + Δ)
    have htop_ne : (⨆ Q ∈ postChangeBoundedMean (m + Δ),
        (klInfBoundedMean Q m *
          compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)) /
            ENNReal.ofReal (Real.log γ)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := sSup S_set)) (iSup₂_le fun Q hQ ↦ ?_)
      rw [hterm_eq Q hQ]
      exact ENNReal.ofReal_le_ofReal (le_csSup hbdd (mem_image_of_mem _ hQ))
    refine csSup_le ⟨_, Q₀, hQ₀, rfl⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hle : ENNReal.ofReal ((klInfBoundedMean Q m).toReal *
        (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal /
          Real.log γ) ≤
        ⨆ R ∈ postChangeBoundedMean (m + Δ),
          (klInfBoundedMean R m *
            compositeCADD (preChangeBoundedMean m) R (boundedMeanDetector m lam w γ)) /
              ENNReal.ofReal (Real.log γ) := by
      rw [← hterm_eq Q hQ]
      exact le_biSup (fun R ↦ (klInfBoundedMean R m *
        compositeCADD (preChangeBoundedMean m) R (boundedMeanDetector m lam w γ)) /
          ENNReal.ofReal (Real.log γ)) hQ
    have htr := ENNReal.toReal_mono htop_ne hle
    rwa [ENNReal.toReal_ofReal (div_nonneg
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hlog_pos.le)] at htr
  · refine iSup₂_le fun Q hQ ↦ ?_
    rw [hterm_eq Q hQ]
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd (mem_image_of_mem _ hQ))

/-- **Asymptotic optimality of the mixture Shiryaev–Roberts bounded-mean detector**: for any
baseline `m ∈ (0, 1)`, any countable betting grid
`lam : ι → ℝ` with values in `(0, 1)` and dense range in `(0, 1)`, and any positive weights
`w : ι → ℝ` with `HasSum w 1`, the detector `boundedMeanDetector m lam w γ` satisfies:
1. **ARL calibration**: `ENNReal.ofReal γ ≤ worstCaseARL (preChangeBoundedMean m)
   (boundedMeanDetector m lam w γ)` for every `γ > 0`;
2. **Pointwise asymptotic optimality**: for every `Q ∈ postChangeBoundedMean m`, the normalized
   composite CADD converges as `γ → ∞` to `(klInfBoundedMean Q m)⁻¹` (both in `ℝ≥0∞` and `ℝ`);
3. **Uniform minimax asymptotic optimality**: for every separation `Δ ∈ (0, 1 - m)`, the
   worst-case normalized product `klInfBoundedMean Q m * compositeCADD ... / log γ` over
   `Q ∈ postChangeBoundedMean (m + Δ)` converges to `1` as `γ → ∞` (both in `ℝ≥0∞` and `ℝ`). -/
theorem boundedMeanDetector_asymptotic_optimality {ι : Type*} [Countable ι] {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) {lam w : ι → ℝ} (hlam_mem : ∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1)
    (hlam_dense : Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.range lam)) (hw_pos : ∀ i, 0 < w i)
    (hw_one : HasSum w 1) :
    (∀ γ > 0, ENNReal.ofReal γ ≤
      worstCaseARL (preChangeBoundedMean m) (boundedMeanDetector m lam w γ)) ∧
    (∀ Q ∈ postChangeBoundedMean m,
      Tendsto
        (fun γ : ℝ ↦
          compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ) /
            ENNReal.ofReal (Real.log γ))
        atTop (𝓝 (ENNReal.ofReal (1 / (klInfBoundedMean Q m).toReal))) ∧
      Tendsto
        (fun γ : ℝ ↦
          (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal /
            Real.log γ)
        atTop (𝓝 (1 / (klInfBoundedMean Q m).toReal))) ∧
    (∀ Δ ∈ Set.Ioo (0 : ℝ) (1 - m),
      Tendsto
        (fun γ : ℝ ↦ ⨆ Q ∈ postChangeBoundedMean (m + Δ),
          (klInfBoundedMean Q m *
            compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)) /
              ENNReal.ofReal (Real.log γ))
        atTop (𝓝 1) ∧
      Tendsto
        (fun γ : ℝ ↦ sSup
          ((fun Q ↦ (klInfBoundedMean Q m).toReal *
            (compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)).toReal /
              Real.log γ) '' postChangeBoundedMean (m + Δ)))
        atTop (𝓝 1)) :=
  ⟨fun γ _ ↦ ofReal_le_worstCaseARL_boundedMeanDetector hm
      (fun i ↦ ⟨(hlam_mem i).1.le, (hlam_mem i).2.le⟩) (fun i ↦ (hw_pos i).le) hw_one γ,
    fun _ hQ ↦
      ⟨tendsto_compositeCADD_boundedMeanDetector_div_log hm hlam_mem hlam_dense hw_pos hw_one hQ,
        tendsto_toReal_compositeCADD_boundedMeanDetector_div_log
          hm hlam_mem hlam_dense hw_pos hw_one hQ⟩,
    fun _ hΔ ↦
      ⟨tendsto_iSup_klInf_mul_compositeCADD_boundedMeanDetector_div_log
          hm hΔ hlam_mem hlam_dense hw_pos hw_one,
        tendsto_sSup_toReal_klInf_mul_compositeCADD_boundedMeanDetector_div_log
          hm hΔ hlam_mem hlam_dense hw_pos hw_one⟩⟩

end UniformMinimaxOptimality

/-! ### 3. General Bounded Interval `[a, b]` Affine Reduction -/

section BoundedIntervalReduction

/-- Canonical affine measurable equivalence `Set.Icc a b ≃ᵐ Set.Icc (0 : ℝ) 1` sending
`x ↦ (x - a) / (b - a)` with inverse `y ↦ a + y * (b - a)`. -/
noncomputable def unitIntervalEquiv (a b : ℝ) (hab : a < b) :
    Set.Icc a b ≃ᵐ Set.Icc (0 : ℝ) 1 where
  toFun x := ⟨((x : ℝ) - a) / (b - a),
    ⟨div_nonneg (sub_nonneg.mpr x.2.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right x.2.2 a)⟩⟩
  invFun y := ⟨a + (y : ℝ) * (b - a),
    ⟨by nlinarith [y.2.1, sub_pos.mpr hab], by nlinarith [y.2.2, sub_pos.mpr hab]⟩⟩
  left_inv x := Subtype.ext <| by
    dsimp only; rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; ring
  right_inv y := Subtype.ext <| by
    dsimp only; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.mpr hab).ne']
  measurable_toFun :=
    Measurable.subtype_mk ((measurable_subtype_coe.sub measurable_const).div_const _)
  measurable_invFun :=
    Measurable.subtype_mk
      (measurable_const.add (measurable_subtype_coe.mul measurable_const))

@[simp, grind =]
theorem unitIntervalEquiv_apply (a b : ℝ) (hab : a < b) (x : Set.Icc a b) :
    ((unitIntervalEquiv a b hab x : Set.Icc (0 : ℝ) 1) : ℝ) = ((x : ℝ) - a) / (b - a) := by
  rfl

@[simp, grind =]
theorem unitIntervalEquiv_symm_apply (a b : ℝ) (hab : a < b) (y : Set.Icc (0 : ℝ) 1) :
    (((unitIntervalEquiv a b hab).symm y : Set.Icc a b) : ℝ) = a + (y : ℝ) * (b - a) := by
  rfl

/-- Expected value `∫ x, (x : ℝ) ∂P` of a measure `P` supported on `Set.Icc a b`. -/
noncomputable def intervalMean (a b : ℝ) (P : Measure (Set.Icc a b)) : ℝ :=
  ∫ x : Set.Icc a b, (x : ℝ) ∂P

/-- Definitional expansion of `intervalMean`. -/
theorem intervalMean_def (a b : ℝ) (P : Measure (Set.Icc a b)) :
    intervalMean a b P = ∫ x : Set.Icc a b, (x : ℝ) ∂P := by
  rfl

/-- Pre-change bounded-mean class `𝒫_{a, b, m} = {P ∈ Δ([a, b]) : E_P[X_1] ≤ m}` on
`Set.Icc a b`. -/
def preChangeIntervalMean (a b m : ℝ) : Set (Measure (Set.Icc a b)) :=
  {P | IsProbabilityMeasure P ∧ intervalMean a b P ≤ m}

/-- Definitional expansion of `preChangeIntervalMean`. -/
theorem preChangeIntervalMean_def (a b m : ℝ) :
    preChangeIntervalMean a b m = {P | IsProbabilityMeasure P ∧ intervalMean a b P ≤ m} := by
  rfl

@[simp, grind =]
theorem mem_preChangeIntervalMean_iff {a b m : ℝ} {P : Measure (Set.Icc a b)} :
    P ∈ preChangeIntervalMean a b m ↔ IsProbabilityMeasure P ∧ intervalMean a b P ≤ m := by
  rw [preChangeIntervalMean_def]; rfl

/-- Post-change bounded-mean class `𝒬_{a, b, m} = {Q ∈ Δ([a, b]) : m < E_Q[X_1]}` on
`Set.Icc a b`. -/
def postChangeIntervalMean (a b m : ℝ) : Set (Measure (Set.Icc a b)) :=
  {Q | IsProbabilityMeasure Q ∧ m < intervalMean a b Q}

/-- Definitional expansion of `postChangeIntervalMean`. -/
theorem postChangeIntervalMean_def (a b m : ℝ) :
    postChangeIntervalMean a b m = {Q | IsProbabilityMeasure Q ∧ m < intervalMean a b Q} := by
  rfl

@[simp, grind =]
theorem mem_postChangeIntervalMean_iff {a b m : ℝ} {Q : Measure (Set.Icc a b)} :
    Q ∈ postChangeIntervalMean a b m ↔ IsProbabilityMeasure Q ∧ m < intervalMean a b Q := by
  rw [postChangeIntervalMean_def]; rfl

/-- Coordinate inclusion `x ↦ (x : ℝ)` on `Set.Icc a b` is integrable under any finite measure. -/
theorem integrable_coe_Icc {a b : ℝ} (P : Measure (Set.Icc a b)) [IsFiniteMeasure P] :
    Integrable (fun x : Set.Icc a b ↦ (x : ℝ)) P :=
  Integrable.of_bound continuous_subtype_val.aestronglyMeasurable (max |a| |b|) <|
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      rcases abs_cases (x : ℝ) with ⟨hval, _⟩ | ⟨hval, _⟩
      · rw [hval]; exact x.2.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
      · rw [hval]; exact (neg_le_neg x.2.1).trans ((neg_le_abs a).trans (le_max_left |a| |b|))

/-- Pushing a probability measure `P` on `Set.Icc a b` forward along `unitIntervalEquiv a b hab`
scales its mean affinely:
`unitMean (P.map (unitIntervalEquiv a b hab)) = (intervalMean a b P - a) / (b - a)`. -/
theorem unitMean_map_unitIntervalEquiv {a b : ℝ} (hab : a < b)
    (P : Measure (Set.Icc a b)) [IsProbabilityMeasure P] :
    unitMean (P.map (unitIntervalEquiv a b hab)) = (intervalMean a b P - a) / (b - a) := by
  rw [unitMean_def, integral_map (unitIntervalEquiv a b hab).measurable.aemeasurable
    continuous_subtype_val.aestronglyMeasurable]
  have hfn : (fun x : Set.Icc a b ↦ ((unitIntervalEquiv a b hab x : Set.Icc (0 : ℝ) 1) : ℝ)) =
      fun x : Set.Icc a b ↦ (1 / (b - a)) * (x : ℝ) - a / (b - a) := funext fun x ↦ by
    rw [unitIntervalEquiv_apply]; ring
  rw [hfn, integral_sub ((integrable_coe_Icc P).const_mul (1 / (b - a))) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, ← intervalMean_def]
  ring

private lemma isProbabilityMeasure_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (P : Measure α) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (P.map e) :=
  ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Pre-change class correspondence under `unitIntervalEquiv a b hab`:
`P ∈ preChangeIntervalMean a b m ↔
  P.map (unitIntervalEquiv a b hab) ∈ preChangeBoundedMean ((m - a) / (b - a))`. -/
theorem mem_preChangeIntervalMean_iff_map {a b m : ℝ} (hab : a < b)
    (P : Measure (Set.Icc a b)) [IsProbabilityMeasure P] :
    P ∈ preChangeIntervalMean a b m ↔
      P.map (unitIntervalEquiv a b hab) ∈ preChangeBoundedMean ((m - a) / (b - a)) := by
  have _ : IsProbabilityMeasure (P.map (unitIntervalEquiv a b hab)) :=
    isProbabilityMeasure_map_equiv (unitIntervalEquiv a b hab) P
  simp only [mem_preChangeIntervalMean_iff, mem_preChangeBoundedMean_iff,
    unitMean_map_unitIntervalEquiv hab P]
  exact ⟨fun ⟨_, hmean⟩ ↦ ⟨inferInstance, div_le_div_of_nonneg_right (sub_le_sub_right hmean a)
      (sub_pos.mpr hab).le⟩,
    fun ⟨_, hmean⟩ ↦ ⟨inferInstance, by
      have h1 := (div_le_div_iff_of_pos_right (sub_pos.mpr hab)).mp hmean
      linarith⟩⟩

/-- Post-change class correspondence under `unitIntervalEquiv a b hab`:
`Q ∈ postChangeIntervalMean a b m ↔
  Q.map (unitIntervalEquiv a b hab) ∈ postChangeBoundedMean ((m - a) / (b - a))`. -/
theorem mem_postChangeIntervalMean_iff_map {a b m : ℝ} (hab : a < b)
    (Q : Measure (Set.Icc a b)) [IsProbabilityMeasure Q] :
    Q ∈ postChangeIntervalMean a b m ↔
      Q.map (unitIntervalEquiv a b hab) ∈ postChangeBoundedMean ((m - a) / (b - a)) := by
  have _ : IsProbabilityMeasure (Q.map (unitIntervalEquiv a b hab)) :=
    isProbabilityMeasure_map_equiv (unitIntervalEquiv a b hab) Q
  simp only [mem_postChangeIntervalMean_iff, mem_postChangeBoundedMean_iff,
    unitMean_map_unitIntervalEquiv hab Q]
  exact ⟨fun ⟨_, hmean⟩ ↦ ⟨inferInstance, div_lt_div_of_pos_right (sub_lt_sub_right hmean a)
      (sub_pos.mpr hab)⟩,
    fun ⟨_, hmean⟩ ↦ ⟨inferInstance, by
      have h1 := (div_lt_div_iff_of_pos_right (sub_pos.mpr hab)).mp hmean
      linarith⟩⟩

/-- Kullback–Leibler divergence is invariant under pushforward by any `MeasurableEquiv`
for finite measures. -/
theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (Q P : Measure α) [IsFiniteMeasure Q] [IsFiniteMeasure P] :
    InformationTheory.klDiv (Q.map e) (P.map e) = InformationTheory.klDiv Q P := by
  have _ : IsFiniteMeasure (Q.map e) := Measure.isFiniteMeasure_map Q e
  have _ : IsFiniteMeasure (P.map e) := Measure.isFiniteMeasure_map P e
  refine le_antisymm (InformationTheory.klDiv_map_le Q P e.measurable) ?_
  have h1 := InformationTheory.klDiv_map_le (Q.map e) (P.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at h1

/-- **Affine invariance of composite `klInf` on `[a, b]`**: for any `a < b`, `m : ℝ`, and
probability measure `Q` on `Set.Icc a b`,
`klInf (Q.map (unitIntervalEquiv a b hab)) (preChangeBoundedMean ((m - a) / (b - a))) =
  klInf Q (preChangeIntervalMean a b m)`. -/
theorem klInf_map_unitIntervalEquiv {a b m : ℝ} (hab : a < b)
    (Q : Measure (Set.Icc a b)) [IsProbabilityMeasure Q] :
    klInf (Q.map (unitIntervalEquiv a b hab))
        (preChangeBoundedMean ((m - a) / (b - a))) =
      klInf Q (preChangeIntervalMean a b m) := by
  let e := unitIntervalEquiv a b hab
  rw [klInf_def, klInf_def]
  apply le_antisymm
  · refine le_iInf₂ fun P hP ↦ ?_
    have _ : IsProbabilityMeasure P := (mem_preChangeIntervalMean_iff.mp hP).1
    rw [← klDiv_map_measurableEquiv e Q P]
    exact iInf₂_le (P.map e) ((mem_preChangeIntervalMean_iff_map hab P).mp hP)
  · refine le_iInf₂ fun P' hP' ↦ ?_
    have _ : IsProbabilityMeasure P' := (mem_preChangeBoundedMean_iff.mp hP').1
    let P : Measure (Set.Icc a b) := P'.map e.symm
    have _ : IsProbabilityMeasure P := isProbabilityMeasure_map_equiv e.symm P'
    have hP'_eq : P.map e = P' := by
      dsimp [P]
      rw [Measure.map_map e.measurable e.symm.measurable,
        MeasurableEquiv.self_comp_symm, Measure.map_id]
    have hP_mem : P ∈ preChangeIntervalMean a b m :=
      (mem_preChangeIntervalMean_iff_map hab P).mpr (hP'_eq ▸ hP')
    calc ⨅ P₁ ∈ preChangeIntervalMean a b m, InformationTheory.klDiv Q P₁
        ≤ InformationTheory.klDiv Q P := iInf₂_le P hP_mem
      _ = InformationTheory.klDiv (Q.map e) (P.map e) := (klDiv_map_measurableEquiv e Q P).symm
      _ = InformationTheory.klDiv (Q.map e) P' := by rw [hP'_eq]

end BoundedIntervalReduction

/-! ### 4. Unconditional Non-Degenerate Joint-Hypothesis Witness -/

section NonDegenerateWitness

/-- Explicit dyadic rational enumeration `ℕ → ℝ` covering `(0, 1)`, obtained by unpairing
`n : ℕ` into `(k, d)` and evaluating `((k % (2 ^ (d + 1) - 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (d + 1)`. -/
noncomputable def dyadicBettingGrid (n : ℕ) : ℝ :=
  let p := Nat.unpair n
  ((p.1 % (2 ^ (p.2 + 1) - 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (p.2 + 1)

/-- Definitional expansion of `dyadicBettingGrid`. -/
theorem dyadicBettingGrid_def (n : ℕ) :
    dyadicBettingGrid n =
      let p := Nat.unpair n
      ((p.1 % (2 ^ (p.2 + 1) - 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (p.2 + 1) := by
  rfl

/-- Geometric mixture weights `n ↦ (1 / 2 : ℝ) ^ (n + 1)` on `ℕ`. -/
noncomputable def dyadicBettingWeight (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1)

/-- Definitional expansion of `dyadicBettingWeight`. -/
theorem dyadicBettingWeight_def (n : ℕ) :
    dyadicBettingWeight n = (1 / 2 : ℝ) ^ (n + 1) := by
  rfl

/-- Every point of `dyadicBettingGrid` lies strictly inside `(0, 1)`. -/
theorem dyadicBettingGrid_mem_Ioo (n : ℕ) : dyadicBettingGrid n ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [dyadicBettingGrid_def]
  set p := Nat.unpair n
  have hpow : 1 ≤ 2 ^ (p.2 + 1) := Nat.one_le_two_pow
  have hmod : p.1 % (2 ^ (p.2 + 1) - 1) < 2 ^ (p.2 + 1) - 1 := Nat.mod_lt _ (by omega)
  have hnum_lt : p.1 % (2 ^ (p.2 + 1) - 1) + 1 < 2 ^ (p.2 + 1) := by omega
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (p.2 + 1) := by positivity
  refine ⟨div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hden_pos, (div_lt_one hden_pos).mpr ?_⟩
  have hcast : ((p.1 % (2 ^ (p.2 + 1) - 1) + 1 : ℕ) : ℝ) < ((2 ^ (p.2 + 1) : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hnum_lt
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast

/-- The range of `dyadicBettingGrid` is dense in `(0, 1)`. -/
theorem subset_closure_range_dyadicBettingGrid :
    Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.range dyadicBettingGrid) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min ε (min x (1 - x))
  have hδ_pos : 0 < δ := lt_min hε (lt_min hx.1 (sub_pos.mpr hx.2))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  have hk1 : (1 : ℝ) / (2 : ℝ) ^ (k + 1) < δ := by
    calc (1 : ℝ) / (2 : ℝ) ^ (k + 1)
        = (1 / 2 : ℝ) ^ (k + 1) := (one_div_pow 2 (k + 1)).symm
      _ ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
      _ < δ := hk
  let N : ℕ := 2 ^ (k + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hN_inv_x : 1 / (N : ℝ) < x := by
    have h1 : (1 : ℝ) / (N : ℝ) < δ := by simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hk1
    exact h1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hN_inv_one_sub : 1 / (N : ℝ) < 1 - x := by
    have h1 : (1 : ℝ) / (N : ℝ) < δ := by simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hk1
    exact h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hxN_gt : 1 < x * (N : ℝ) := (div_lt_iff₀ hN_pos).mp hN_inv_x
  have hxN_lt : x * (N : ℝ) < (N : ℝ) - 1 := by
    have h1 : 1 < (1 - x) * (N : ℝ) := (div_lt_iff₀ hN_pos).mp hN_inv_one_sub
    linarith
  let j : ℕ := ⌊x * (N : ℝ)⌋₊
  have hj_ge : 1 ≤ j := Nat.le_floor (by norm_cast; exact hxN_gt.le)
  have hj_real_le : (j : ℝ) ≤ x * (N : ℝ) := Nat.floor_le (by positivity)
  have hj_lt_N_sub : j < N - 1 := by
    have h1 : (j : ℝ) < (N : ℝ) - 1 := hj_real_le.trans_lt hxN_lt
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ N), Nat.cast_one]
    exact Nat.cast_lt.mp (hcast ▸ h1)
  let a : ℕ := j - 1
  have ha_lt : a < 2 ^ (k + 1) - 1 := show j - 1 < N - 1 by omega
  have ha_succ : a + 1 = j := by dsimp [a]; omega
  let n : ℕ := Nat.pair a k
  have hgrid_eq : dyadicBettingGrid n = (j : ℝ) / (N : ℝ) := by
    rw [dyadicBettingGrid_def]
    simp only [n, Nat.unpair_pair, Nat.mod_eq_of_lt ha_lt, ha_succ]
    simp [N]
  have h_le_x : (j : ℝ) / (N : ℝ) ≤ x := (div_le_iff₀ hN_pos).mpr hj_real_le
  have hx_lt_succ : x < (j : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x * (N : ℝ))
    change x * (N : ℝ) < (j : ℝ) + 1 at hlt
    rw [← lt_div_iff₀ hN_pos, add_div] at hlt
    exact hlt
  refine ⟨dyadicBettingGrid n, ⟨n, rfl⟩, ?_⟩
  rw [hgrid_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h_le_x)]
  have hinv_lt_ε : (1 : ℝ) / (N : ℝ) < ε := by
    have h1 : (1 : ℝ) / (N : ℝ) < δ := by simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hk1
    exact h1.trans_le (min_le_left _ _)
  linarith

/-- Every dyadic mixture weight is strictly positive. -/
theorem dyadicBettingWeight_pos (n : ℕ) : 0 < dyadicBettingWeight n := by
  rw [dyadicBettingWeight_def]; positivity

/-- The dyadic mixture weights sum to `1`. -/
theorem hasSum_dyadicBettingWeight : HasSum dyadicBettingWeight 1 := by
  have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hmul := hgeom.mul_left (1 / 2 : ℝ)
  have hfun : (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) = dyadicBettingWeight := by
    ext n; rw [dyadicBettingWeight_def, ← pow_succ']
  rw [hfun] at hmul
  convert hmul using 1
  norm_num

/-- **Unconditional non-degenerate joint-hypothesis witness**: instantiates `m = 1 / 2`,
`Δ = 1 / 8`, the countable dense dyadic betting grid `dyadicBettingGrid`, the positive summable
weights `dyadicBettingWeight`, and the non-Dirac two-point law
`Q = (1 / 4) δ_0 + (3 / 4) δ_1` on `Set.Icc (0 : ℝ) 1`, proving non-degeneracy (`Q {0} ≠ 0` and
`Q {1} ≠ 0`), strict mean separation (`Q ∈ postChangeBoundedMean (m + Δ)`), strict positivity and
finiteness of `klInfBoundedMean Q m`, ARL calibration (`\label{thm:bm-opt}`, Statement 1),
universal pointwise and minimax CADD lower bounds, and pointwise and uniform minimax asymptotic
optimality
(`\label{thm:bm-opt}`, Statements 2 and 3). -/
theorem exists_nontrivial_boundedMean_optimality_witness :
    let m : ℝ := 1 / 2
    let Δ : ℝ := 1 / 8
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
    let Q : Measure (Set.Icc (0 : ℝ) 1) :=
      ENNReal.ofReal (1 / 4) • Measure.dirac x₀ + ENNReal.ofReal (3 / 4) • Measure.dirac x₁
    Q {x₀} ≠ 0 ∧ Q {x₁} ≠ 0 ∧
    Q ∈ postChangeBoundedMean (m + Δ) ∧ Q ∈ postChangeBoundedMean m ∧
    0 < klInfBoundedMean Q m ∧ klInfBoundedMean Q m < ⊤ ∧
    (∀ γ > 0, ENNReal.ofReal γ ≤
      worstCaseARL (preChangeBoundedMean m)
        (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ)) ∧
    ((klInfBoundedMean Q m)⁻¹ ≤ Filter.liminf (fun γ : ℝ ↦
        compositeCADD (preChangeBoundedMean m) Q
          (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ) /
          ENNReal.ofReal (Real.log γ)) atTop ∧
     1 / (klInfBoundedMean Q m).toReal ≤ Filter.liminf (fun γ : ℝ ↦
        (compositeCADD (preChangeBoundedMean m) Q
          (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ)).toReal /
          Real.log γ) atTop) ∧
    ((1 : ℝ≥0∞) ≤ Filter.liminf (fun γ : ℝ ↦ ⨆ R ∈ postChangeBoundedMean (m + Δ),
        (klInfBoundedMean R m * compositeCADD (preChangeBoundedMean m) R
          (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ)) /
          ENNReal.ofReal (Real.log γ)) atTop ∧
     1 ≤ Filter.liminf (fun γ : ℝ ↦ sSup ((fun R ↦ (klInfBoundedMean R m).toReal *
        (compositeCADD (preChangeBoundedMean m) R
          (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ)).toReal /
          Real.log γ) '' postChangeBoundedMean (m + Δ))) atTop) ∧
    (Tendsto (fun γ : ℝ ↦ compositeCADD (preChangeBoundedMean m) Q
        (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ) /
        ENNReal.ofReal (Real.log γ))
      atTop (𝓝 (ENNReal.ofReal (1 / (klInfBoundedMean Q m).toReal))) ∧
     Tendsto (fun γ : ℝ ↦ (compositeCADD (preChangeBoundedMean m) Q
        (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ)).toReal / Real.log γ)
      atTop (𝓝 (1 / (klInfBoundedMean Q m).toReal))) ∧
    (Tendsto (fun γ : ℝ ↦ ⨆ R ∈ postChangeBoundedMean (m + Δ),
        (klInfBoundedMean R m * compositeCADD (preChangeBoundedMean m) R
          (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ)) /
          ENNReal.ofReal (Real.log γ)) atTop (𝓝 1) ∧
     Tendsto (fun γ : ℝ ↦ sSup ((fun R ↦ (klInfBoundedMean R m).toReal *
        (compositeCADD (preChangeBoundedMean m) R
          (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ)).toReal /
          Real.log γ) '' postChangeBoundedMean (m + Δ))) atTop (𝓝 1)) := by
  intro m Δ x₀ x₁ Q
  have hx₀₁ : x₀ ≠ x₁ := by
    intro h
    have hval : (x₀ : ℝ) = (x₁ : ℝ) := congrArg Subtype.val h
    norm_num [x₀, x₁] at hval
  have hQ_x₀ : Q {x₀} ≠ 0 := by
    simp only [Q, add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ (measurableSet_singleton x₀),
      Measure.dirac_apply' _ (measurableSet_singleton x₀),
      Set.indicator_of_mem (Set.mem_singleton x₀),
      Set.indicator_of_notMem (by simpa only [Set.mem_singleton_iff] using hx₀₁.symm)]
    simp
  have hQ_x₁ : Q {x₁} ≠ 0 := by
    simp only [Q, add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ (measurableSet_singleton x₁),
      Measure.dirac_apply' _ (measurableSet_singleton x₁),
      Set.indicator_of_notMem (by simpa only [Set.mem_singleton_iff] using hx₀₁),
      Set.indicator_of_mem (Set.mem_singleton x₁)]
    simp
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    simp only [Q, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  have hQ_mean : unitMean Q = 3 / 4 := by
    let μ₀ : Measure (Set.Icc (0 : ℝ) 1) := ENNReal.ofReal (1 / 4) • Measure.dirac x₀
    let μ₁ : Measure (Set.Icc (0 : ℝ) 1) := ENNReal.ofReal (3 / 4) • Measure.dirac x₁
    have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
    have _ : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
    have hQ_eq : Q = μ₀ + μ₁ := rfl
    rw [unitMean_def, hQ_eq,
      integral_add_measure (integrable_coe_unitInterval μ₀) (integrable_coe_unitInterval μ₁)]
    have h0 : ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∂μ₀ = 0 := by
      simp [μ₀, integral_smul_measure, x₀]
    have h1 : ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∂μ₁ = 3 / 4 := by
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by norm_num)]
      simp [x₁]
    rw [h0, h1, zero_add]
  have hQ_mem_Δ : Q ∈ postChangeBoundedMean (m + Δ) :=
    mem_postChangeBoundedMean_iff.mpr ⟨hQ_prob, by rw [hQ_mean]; norm_num [m, Δ]⟩
  have hQ_mem : Q ∈ postChangeBoundedMean m :=
    postChangeBoundedMean_anti (by norm_num [m, Δ]) hQ_mem_Δ
  have hm : m ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [m]
  have hΔ : Δ ∈ Set.Ioo (0 : ℝ) (1 - m) := by norm_num [m, Δ]
  have hI_pos : 0 < klInfBoundedMean Q m := klInfBoundedMean_pos hQ_mem
  have hI_fin : klInfBoundedMean Q m < ⊤ := klInfBoundedMean_lt_top hm hQ_mem
  have h𝓜 : ∀ P ∈ preChangeBoundedMean m, IsProbabilityMeasure P :=
    fun _ hP ↦ (mem_preChangeBoundedMean_iff.mp hP).1
  have hT_stop : ∀ γ > 0, IsStoppingTime (obsFiltration (Set.Icc (0 : ℝ) 1))
      (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ) :=
    fun γ _ ↦ isStoppingTime_boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ
  obtain ⟨h_arl, h_pt, h_unif⟩ := boundedMeanDetector_asymptotic_optimality hm
    dyadicBettingGrid_mem_Ioo subset_closure_range_dyadicBettingGrid
    dyadicBettingWeight_pos hasSum_dyadicBettingWeight
  obtain ⟨h_pt_enn, h_pt_real⟩ := h_pt Q hQ_mem
  obtain ⟨h_unif_enn, h_unif_real⟩ := h_unif Δ hΔ
  have hfin := eventually_compositeCADD_boundedMeanDetector_ne_top hm
    dyadicBettingGrid_mem_Ioo subset_closure_range_dyadicBettingGrid
    dyadicBettingWeight_pos hasSum_dyadicBettingWeight hQ_mem
  have h_lb_pt_enn : (klInfBoundedMean Q m)⁻¹ ≤ Filter.liminf (fun γ : ℝ ↦
      compositeCADD (preChangeBoundedMean m) Q
        (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ) /
        ENNReal.ofReal (Real.log γ)) atTop := by
    rw [klInfBoundedMean_def]
    exact inv_klInf_le_liminf_compositeCADD_div_log h𝓜 hT_stop h_arl
      (klInfBoundedMean_def Q m ▸ hI_pos) (klInfBoundedMean_def Q m ▸ hI_fin)
  have h_lb_pt_real : 1 / (klInfBoundedMean Q m).toReal ≤ Filter.liminf (fun γ : ℝ ↦
      (compositeCADD (preChangeBoundedMean m) Q
        (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ)).toReal /
        Real.log γ) atTop := by
    rw [klInfBoundedMean_def]
    exact one_div_toReal_klInf_le_liminf_toReal_compositeCADD_div_log h𝓜 hT_stop h_arl
      (klInfBoundedMean_def Q m ▸ hI_pos) (klInfBoundedMean_def Q m ▸ hI_fin)
      hfin h_pt_real.isCoboundedUnder_ge
  have h_lb_unif_enn : (1 : ℝ≥0∞) ≤ Filter.liminf (fun γ : ℝ ↦
      ⨆ R ∈ postChangeBoundedMean (m + Δ), (klInfBoundedMean R m *
        compositeCADD (preChangeBoundedMean m) R
          (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ)) /
        ENNReal.ofReal (Real.log γ)) atTop := by
    have h𝒬 : ∃ R ∈ postChangeBoundedMean (m + Δ), IsProbabilityMeasure R ∧
        0 < klInf R (preChangeBoundedMean m) ∧ klInf R (preChangeBoundedMean m) < ⊤ :=
      ⟨Q, hQ_mem_Δ, hQ_prob, klInfBoundedMean_def Q m ▸ hI_pos,
        klInfBoundedMean_def Q m ▸ hI_fin⟩
    simpa only [← klInfBoundedMean_def] using
      one_le_liminf_iSup_klInf_mul_compositeCADD_div_log h𝓜 hT_stop h_arl h𝒬
  have h_lb_unif_real : 1 ≤ Filter.liminf (fun γ : ℝ ↦ sSup
      ((fun R ↦ (klInfBoundedMean R m).toReal * (compositeCADD (preChangeBoundedMean m) R
        (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ)).toReal /
        Real.log γ) '' postChangeBoundedMean (m + Δ))) atTop := by
    have h𝒬 : ∃ R₀ ∈ postChangeBoundedMean (m + Δ), IsProbabilityMeasure R₀ ∧
        0 < klInf R₀ (preChangeBoundedMean m) ∧ klInf R₀ (preChangeBoundedMean m) < ⊤ ∧
        ∀ᶠ γ : ℝ in atTop, compositeCADD (preChangeBoundedMean m) R₀
          (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ) ≠ ⊤ :=
      ⟨Q, hQ_mem_Δ, hQ_prob, klInfBoundedMean_def Q m ▸ hI_pos,
        klInfBoundedMean_def Q m ▸ hI_fin, hfin⟩
    obtain ⟨C₄, hC₄⟩ := eventually_uniform_toReal_compositeCADD_boundedMeanDetector_le hm hΔ
      (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2))
      dyadicBettingGrid_mem_Ioo subset_closure_range_dyadicBettingGrid
      dyadicBettingWeight_pos hasSum_dyadicBettingWeight
    have hbdd : ∀ᶠ γ : ℝ in atTop, BddAbove
        ((fun R ↦ (klInf R (preChangeBoundedMean m)).toReal *
          (compositeCADD (preChangeBoundedMean m) R
            (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ)).toReal /
            Real.log γ) '' postChangeBoundedMean (m + Δ)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ), hC₄] with γ hγ1 hunif
      have hlog_pos : 0 < Real.log γ := Real.log_pos hγ1
      refine ⟨((Real.log γ + C₄) / (1 - 1 / 4)) / Real.log γ, ?_⟩
      rintro _ ⟨R, hR, rfl⟩
      dsimp only
      rw [← klInfBoundedMean_def]
      exact div_le_div_of_nonneg_right (hunif R hR).2 hlog_pos.le
    have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun γ : ℝ ↦ sSup
        ((fun R ↦ (klInf R (preChangeBoundedMean m)).toReal *
          (compositeCADD (preChangeBoundedMean m) R
            (boundedMeanDetector m dyadicBettingGrid dyadicBettingWeight γ)).toReal /
            Real.log γ) '' postChangeBoundedMean (m + Δ))) := by
      simpa only [← klInfBoundedMean_def] using h_unif_real.isCoboundedUnder_ge
    simpa only [← klInfBoundedMean_def] using
      one_le_liminf_sSup_toReal_klInf_mul_compositeCADD_div_log h𝓜 hT_stop h_arl h𝒬 hbdd hcobdd
  exact ⟨hQ_x₀, hQ_x₁, hQ_mem_Δ, hQ_mem, hI_pos, hI_fin, h_arl,
    ⟨h_lb_pt_enn, h_lb_pt_real⟩, ⟨h_lb_unif_enn, h_lb_unif_real⟩,
    ⟨h_pt_enn, h_pt_real⟩, ⟨h_unif_enn, h_unif_real⟩⟩

end NonDegenerateWitness

end Papers.arxiv_2602_05272
