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

public import PaperLib.Statistics.Nonparametric.DvoretzkyKieferWolfowitzExt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2609_28336.Basic
public import Papers.arxiv_2609_28336.PhatConcentration
public import Papers.arxiv_2609_28336.RStarDkw
public import Papers.arxiv_2609_28336.SampleStats

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Missing-Data Dvoretzky–Kiefer–Wolfowitz–Massart–Reeve Inequality

This module formalizes Lemma `lemma:dkw-missing` of Ma, Verchand, Gao, and Samworth
(`arXiv:2609.28336v1`, Appendix H): for `Z₁, ..., Zₙ ~ M ∈ realisableModel P ε₁ ε₂` with
`ε₁ + ε₂ ≤ 1 - log(4 / α) / n`, the empirical sub-CDF `empCdf` and empirical survival proportion
`empSurv` concentrate uniformly around `M.real (RStar.ofReal '' Set.Iic t)` and
`M.real (RStar.ofReal '' Set.Ioi t)` within `3 √((1 - ε₁) log(4 / α) / n)` with probability at
least `1 - α`.

- `dkw_missing_cdf_of_prob`, `dkw_missing_surv_of_prob`: distribution-level uniform bounds in
  terms of the observed probability `p = M.real (RStar.ofReal '' Set.univ)`.
- `dkw_missing`: Lemma `lemma:dkw-missing` on `realisableModel P ε₁ ε₂`.
- `dkw_missing_exists`: complement bad-event form for union bounds.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

section CouplingHelpers

private def bernoulliBool (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliBool {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBool p) := ⟨by
  simp only [bernoulliBool, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]⟩

private def obsCondMeasure (M : Measure RStar) : Measure ℝ :=
  (ENNReal.ofReal (M.real (RStar.ofReal '' Set.univ)))⁻¹ • M.comap RStar.ofReal

private lemma obsCondMeasure_apply (M : Measure RStar) {B : Set ℝ} :
    obsCondMeasure M B =
      (ENNReal.ofReal (M.real (RStar.ofReal '' Set.univ)))⁻¹ * M (RStar.ofReal '' B) := by
  simp only [obsCondMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    RStar.measurableEmbedding_ofReal.comap_apply]

private lemma isProbabilityMeasure_obsCondMeasure (M : Measure RStar) [IsProbabilityMeasure M]
    (hp : 0 < M.real (RStar.ofReal '' Set.univ)) :
    IsProbabilityMeasure (obsCondMeasure M) := ⟨by
  have hp_ne : M (RStar.ofReal '' Set.univ) ≠ 0 := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_ne_zero_iff.mpr hp
  rw [obsCondMeasure_apply M, ofReal_measureReal]
  exact ENNReal.inv_mul_cancel hp_ne (measure_ne_top M _)⟩

private lemma measureReal_ofReal_Iic_eq (M : Measure RStar) [IsProbabilityMeasure M]
    (hp : 0 < M.real (RStar.ofReal '' Set.univ)) (t : ℝ) :
    M.real (RStar.ofReal '' Set.Iic t) =
      M.real (RStar.ofReal '' Set.univ) * cdf (obsCondMeasure M) t := by
  have : IsProbabilityMeasure (obsCondMeasure M) :=
    isProbabilityMeasure_obsCondMeasure M hp
  have hp_ne : M.real (RStar.ofReal '' Set.univ) ≠ 0 := hp.ne'
  rw [cdf_eq_real, measureReal_def (μ := obsCondMeasure M), obsCondMeasure_apply M,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le,
    ← measureReal_def (μ := M)]
  field_simp [hp_ne]

private lemma measureReal_ofReal_Ioi_eq (M : Measure RStar) [IsProbabilityMeasure M]
    (hp : 0 < M.real (RStar.ofReal '' Set.univ)) (t : ℝ) :
    M.real (RStar.ofReal '' Set.Ioi t) =
      M.real (RStar.ofReal '' Set.univ) * (1 - cdf (obsCondMeasure M) t) := by
  have h1 := measureReal_ofReal_Iic_add_Ioi M t
  rw [measureReal_ofReal_Iic_eq M hp t] at h1
  linarith

private def coupleMap {n : ℕ} : (Fin n → Bool) × (Fin n → ℝ) → (Fin n → RStar) :=
  fun bx i ↦ if bx.1 i then RStar.ofReal (bx.2 i) else RStar.star

private lemma measurable_coupleMap {n : ℕ} : Measurable (coupleMap (n := n)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hm_cond : MeasurableSet {bx : (Fin n → Bool) × (Fin n → ℝ) | bx.1 i = true} := by
    change MeasurableSet ((fun bx : (Fin n → Bool) × (Fin n → ℝ) ↦ bx.1 i) ⁻¹' {true})
    exact ((measurable_pi_apply i).comp measurable_fst) (measurableSet_singleton true)
  exact Measurable.ite hm_cond
    (RStar.measurable_ofReal.comp ((measurable_pi_apply i).comp measurable_snd)) measurable_const

private lemma lintegral_bernoulliBool {p : ℝ} (f : Bool → ℝ≥0∞) :
    ∫⁻ b : Bool, f b ∂bernoulliBool p =
      ENNReal.ofReal p * f true + ENNReal.ofReal (1 - p) * f false := by
  simp [bernoulliBool]

private lemma map_coupleMap_eq_pi {n : ℕ} (M : Measure RStar) [IsProbabilityMeasure M]
    (hp : 0 < M.real (RStar.ofReal '' Set.univ)) :
    let p := M.real (RStar.ofReal '' Set.univ)
    let μB : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ bernoulliBool p
    let μX : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ obsCondMeasure M
    (μB.prod μX).map coupleMap = Measure.pi fun _ : Fin n ↦ M := by
  intro p μB μX
  classical
  have : IsProbabilityMeasure (bernoulliBool p) :=
    isProbabilityMeasure_bernoulliBool measureReal_nonneg measureReal_le_one
  have : IsProbabilityMeasure (obsCondMeasure M) :=
    isProbabilityMeasure_obsCondMeasure M hp
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas_pi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply measurable_coupleMap hmeas_pi]
  have hmeas_pre : MeasurableSet (coupleMap ⁻¹' Set.univ.pi s) :=
    measurable_coupleMap hmeas_pi
  rw [Measure.prod_apply hmeas_pre]
  let g : Fin n → Bool → ℝ≥0∞ := fun i flag ↦
    obsCondMeasure M (if flag = true then RStar.ofReal ⁻¹' s i
      else if RStar.star ∈ s i then Set.univ else ∅)
  have hslice : ∀ b : Fin n → Bool,
      μX (Prod.mk b ⁻¹' (coupleMap ⁻¹' Set.univ.pi s)) = ∏ i : Fin n, g i (b i) := by
    intro b
    have hpre_eq : Prod.mk b ⁻¹' (coupleMap ⁻¹' Set.univ.pi s) =
        Set.univ.pi fun i ↦ if b i = true then RStar.ofReal ⁻¹' s i
          else if RStar.star ∈ s i then Set.univ else ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, coupleMap]
      refine forall_congr' fun i ↦ ?_
      cases hbi : b i <;> simp
    rw [hpre_eq, Measure.pi_pi]
  simp_rw [hslice]
  have hg_meas : ∀ i : Fin n, Measurable (g i) := fun _ ↦ measurable_of_finite _
  have hprod := TauCeti.lintegral_fintype_prod_eq_prod
    (μ := fun _ : Fin n ↦ bernoulliBool p) hg_meas
  dsimp only [μB]
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [lintegral_bernoulliBool (g i)]
  have htrue : ENNReal.ofReal p * obsCondMeasure M (RStar.ofReal ⁻¹' s i) =
      M (s i ∩ RStar.ofReal '' Set.univ) := by
    rw [obsCondMeasure_apply M, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top, one_mul]
    congr 1
    ext z; cases z <;> simp [RStar.ofReal_injective.eq_iff]
  have hfalse : ENNReal.ofReal (1 - p) *
      obsCondMeasure M (if RStar.star ∈ s i then Set.univ else ∅) =
      M (s i \ RStar.ofReal '' Set.univ) := by
    have hdiff_eq : s i \ RStar.ofReal '' Set.univ =
        if RStar.star ∈ s i then {RStar.star} else ∅ := by
      ext z; cases z <;> split_ifs <;> simp_all
    have hcompl_star : M ({RStar.star} : Set RStar) = ENNReal.ofReal (1 - p) := by
      have h1 := measure_add_measure_compl (μ := M) RStar.measurableSet_singleton_star
      have hcomp : ({RStar.star} : Set RStar)ᶜ = RStar.ofReal '' Set.univ := by
        ext z; cases z <;> simp
      rw [hcomp, measure_univ, ← ofReal_measureReal (μ := M) (s := RStar.ofReal '' Set.univ)] at h1
      have hsub := congrArg (· - ENNReal.ofReal p) h1
      rw [ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top, ← ENNReal.ofReal_one] at hsub
      exact hsub.trans (ENNReal.ofReal_sub 1 hp.le).symm
    rw [hdiff_eq]
    by_cases hmem : RStar.star ∈ s i
    · simp only [hmem, ↓reduceIte, measure_univ, mul_one, hcompl_star]
    · simp only [hmem, ↓reduceIte, measure_empty, mul_zero]
  dsimp [g]
  rw [htrue, hfalse, measure_inter_add_sdiff (s i)
    (RStar.measurableEmbedding_ofReal.measurableSet_image.mpr MeasurableSet.univ)]

private lemma map_bernoulliBool_toRStar {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let toRStarB : Bool → RStar := fun flag ↦ if flag then RStar.ofReal 0 else RStar.star
    let M0 : Measure RStar := ENNReal.ofReal p • Measure.dirac (RStar.ofReal 0) +
      ENNReal.ofReal (1 - p) • Measure.dirac RStar.star
    IsProbabilityMeasure M0 ∧
      M0.real (RStar.ofReal '' Set.univ) = p ∧
      (Measure.pi fun _ : Fin n ↦ bernoulliBool p).map (fun b i ↦ toRStarB (b i)) =
        Measure.pi fun _ : Fin n ↦ M0 := by
  intro toRStarB M0
  have : IsProbabilityMeasure (bernoulliBool p) := isProbabilityMeasure_bernoulliBool hp0 hp1
  have hM0_prob : IsProbabilityMeasure M0 := ⟨by
    simp only [M0, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]⟩
  have hM0_p : M0.real (RStar.ofReal '' Set.univ) = p := by
    have hmeas := RStar.measurableEmbedding_ofReal.measurableSet_image.mpr MeasurableSet.univ
    have h0 : RStar.ofReal 0 ∈ RStar.ofReal '' Set.univ := ⟨0, trivial, rfl⟩
    have hstar : RStar.star ∉ RStar.ofReal '' Set.univ := by
      rintro ⟨x, -, hx⟩; exact RStar.ofReal_ne_star x hx
    simp only [M0, measureReal_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas, Set.indicator_of_mem h0,
      Set.indicator_of_notMem hstar]
    simp [ENNReal.toReal_ofReal hp0]
  have hm : Measurable toRStarB := measurable_of_finite toRStarB
  have hmap1 : (bernoulliBool p).map toRStarB = M0 := by
    rw [bernoulliBool, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
      Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm true, Measure.map_dirac' hm false]
    rfl
  have hmap_pi : (Measure.pi fun _ : Fin n ↦ bernoulliBool p).map (fun b i ↦ toRStarB (b i)) =
      Measure.pi fun _ : Fin n ↦ M0 := by
    have : IsProbabilityMeasure ((bernoulliBool p).map toRStarB) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
        (isProbabilityMeasure_bernoulliBool hp0 hp1)
    have hpi := Measure.pi_map_pi (μ := fun _ : Fin n ↦ bernoulliBool p) (f := fun _ ↦ toRStarB)
      (fun _ ↦ hm.aemeasurable)
    simpa [hmap1] using hpi
  exact ⟨hM0_prob, hM0_p, hmap_pi⟩

end CouplingHelpers

section DkwMissing

private lemma empCdf_eventually_eq_right {n : ℕ} (z : Fin n → RStar) (x : ℝ) :
    ∃ δ > 0, ∀ y ∈ Set.Ico x (x + δ), empCdf z y = empCdf z x := by
  let S_gt := (obsSet z).filter fun i ↦ x < (z i).toReal
  by_cases hgt : S_gt.Nonempty
  · let m := S_gt.inf' hgt fun i ↦ (z i).toReal
    have hm_gt : x < m := (Finset.lt_inf'_iff hgt).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
    refine ⟨m - x, sub_pos.mpr hm_gt, fun y hy ↦ ?_⟩
    rw [empCdf_def, empCdf_def]
    congr 1
    refine congrArg (fun k : ℕ ↦ (k : ℝ)) (congrArg Finset.card ?_)
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hir, hiy⟩
      refine ⟨hir, ?_⟩
      by_contra hlt
      push Not at hlt
      have him : i ∈ S_gt := Finset.mem_filter.mpr ⟨mem_obsSet.mpr hir, hlt⟩
      have hmle : m ≤ (z i).toReal := Finset.inf'_le _ him
      linarith [hy.2]
    · rintro ⟨hir, hix⟩
      exact ⟨hir, hix.trans hy.1⟩
  · refine ⟨1, one_pos, fun y hy ↦ ?_⟩
    rw [empCdf_def, empCdf_def]
    congr 1
    refine congrArg (fun k : ℕ ↦ (k : ℝ)) (congrArg Finset.card ?_)
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hir, -⟩
      refine ⟨hir, ?_⟩
      by_contra hlt
      push Not at hlt
      exact hgt ⟨i, Finset.mem_filter.mpr ⟨mem_obsSet.mpr hir, hlt⟩⟩
    · rintro ⟨hir, hix⟩
      exact ⟨hir, hix.trans hy.1⟩

private lemma empSurv_eventually_eq_right {n : ℕ} (z : Fin n → RStar) (x : ℝ) :
    ∃ δ > 0, ∀ y ∈ Set.Ico x (x + δ), empSurv z y = empSurv z x := by
  obtain ⟨δ, hδ, h⟩ := empCdf_eventually_eq_right z x
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  linarith [h y hy, empCdf_add_empSurv z y, empCdf_add_empSurv z x]

private lemma sSup_range_eq_sSup_rat_of_rc {f : ℝ → ℝ}
    (hrc : ∀ t : ℝ, ContinuousWithinAt f (Set.Ici t) t) (hbdd : BddAbove (Set.range f)) :
    sSup (Set.range f) = sSup (Set.range fun q : ℚ ↦ f q) := by
  have hbddQ : BddAbove (Set.range fun q : ℚ ↦ f q) := by
    rcases hbdd with ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨q, rfl⟩; exact hM ⟨q, rfl⟩⟩
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, _, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto t
    choose q hq1 hq2 using fun k ↦ exists_rat_btwn (hu_gt k)
    have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝[≥] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
          (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le))
        (Eventually.of_forall fun k ↦ (hq1 k).le)
    exact le_of_tendsto ((hrc t).tendsto.comp hq_lim)
      (Eventually.of_forall fun k ↦ le_csSup hbddQ ⟨q k, rfl⟩)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    exact le_csSup hbdd ⟨q, rfl⟩

private lemma measurable_sup_abs_empCdf {n : ℕ} (M : Measure RStar) [IsProbabilityMeasure M]
    (hp : 0 < M.real (RStar.ofReal '' Set.univ)) :
    Measurable (fun z : Fin n → RStar ↦
      sSup (Set.range fun t : ℝ ↦ |empCdf z t - M.real (RStar.ofReal '' Set.Iic t)|)) := by
  have : IsProbabilityMeasure (obsCondMeasure M) := isProbabilityMeasure_obsCondMeasure M hp
  have heq : (fun z : Fin n → RStar ↦
      sSup (Set.range fun t : ℝ ↦ |empCdf z t - M.real (RStar.ofReal '' Set.Iic t)|)) =
      fun z : Fin n → RStar ↦ ⨆ q : ℚ, |empCdf z q - M.real (RStar.ofReal '' Set.Iic q)| := by
    ext z
    have hbdd : BddAbove (Set.range fun t : ℝ ↦
        |empCdf z t - M.real (RStar.ofReal '' Set.Iic t)|) := by
      refine ⟨1, by
        rintro _ ⟨t, rfl⟩
        rw [abs_le]
        constructor <;> linarith [empCdf_nonneg z t, empCdf_le_pHat z t, pHat_le_one z,
          measureReal_nonneg (μ := M) (s := RStar.ofReal '' Set.Iic t),
          measureReal_le_one (μ := M) (s := RStar.ofReal '' Set.Iic t)]⟩
    have hrc : ∀ t : ℝ, ContinuousWithinAt
        (fun s ↦ |empCdf z s - M.real (RStar.ofReal '' Set.Iic s)|) (Set.Ici t) t := by
      intro t
      have hrc1 : ContinuousWithinAt (empCdf z) (Set.Ici t) t := by
        obtain ⟨δ, hδ, h⟩ := empCdf_eventually_eq_right z t
        refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_ rfl
        rw [eventuallyEq_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds (by linarith : t < t + δ)] with y hy hyt
        exact h y ⟨hyt, hy⟩
      have hrc2 : ContinuousWithinAt (fun s ↦ M.real (RStar.ofReal '' Set.Iic s))
          (Set.Ici t) t := by
        simp_rw [measureReal_ofReal_Iic_eq M hp]
        exact continuousWithinAt_const.mul ((cdf (obsCondMeasure M)).right_continuous t)
      exact (hrc1.sub hrc2).abs
    exact sSup_range_eq_sSup_rat_of_rc hrc hbdd
  rw [heq]
  exact Measurable.iSup fun q : ℚ ↦
    continuous_abs.measurable.comp ((measurable_empCdf (q : ℝ)).sub measurable_const)

private lemma measurable_sup_abs_empSurv {n : ℕ} (M : Measure RStar) [IsProbabilityMeasure M]
    (hp : 0 < M.real (RStar.ofReal '' Set.univ)) :
    Measurable (fun z : Fin n → RStar ↦
      sSup (Set.range fun t : ℝ ↦ |empSurv z t - M.real (RStar.ofReal '' Set.Ioi t)|)) := by
  have : IsProbabilityMeasure (obsCondMeasure M) := isProbabilityMeasure_obsCondMeasure M hp
  have heq : (fun z : Fin n → RStar ↦
      sSup (Set.range fun t : ℝ ↦ |empSurv z t - M.real (RStar.ofReal '' Set.Ioi t)|)) =
      fun z : Fin n → RStar ↦ ⨆ q : ℚ, |empSurv z q - M.real (RStar.ofReal '' Set.Ioi q)| := by
    ext z
    have hbdd : BddAbove (Set.range fun t : ℝ ↦
        |empSurv z t - M.real (RStar.ofReal '' Set.Ioi t)|) := by
      refine ⟨1, by
        rintro _ ⟨t, rfl⟩
        rw [abs_le]
        constructor <;> linarith [empSurv_nonneg z t, empSurv_le_pHat z t, pHat_le_one z,
          measureReal_nonneg (μ := M) (s := RStar.ofReal '' Set.Ioi t),
          measureReal_le_one (μ := M) (s := RStar.ofReal '' Set.Ioi t)]⟩
    have hrc : ∀ t : ℝ, ContinuousWithinAt
        (fun s ↦ |empSurv z s - M.real (RStar.ofReal '' Set.Ioi s)|) (Set.Ici t) t := by
      intro t
      have hrc1 : ContinuousWithinAt (empSurv z) (Set.Ici t) t := by
        obtain ⟨δ, hδ, h⟩ := empSurv_eventually_eq_right z t
        refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_ rfl
        rw [eventuallyEq_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds (by linarith : t < t + δ)] with y hy hyt
        exact h y ⟨hyt, hy⟩
      have hrc2 : ContinuousWithinAt (fun s ↦ M.real (RStar.ofReal '' Set.Ioi s))
          (Set.Ici t) t := by
        simp_rw [measureReal_ofReal_Ioi_eq M hp]
        exact continuousWithinAt_const.mul
          (continuousWithinAt_const.sub ((cdf (obsCondMeasure M)).right_continuous t))
      exact (hrc1.sub hrc2).abs
    exact sSup_range_eq_sSup_rat_of_rc hrc hbdd
  rw [heq]
  exact Measurable.iSup fun q : ℚ ↦
    continuous_abs.measurable.comp ((measurable_empSurv (q : ℝ)).sub measurable_const)

private lemma empCdf_couple_eq {n : ℕ} (b : Fin n → Bool) (x : Fin n → ℝ) (t : ℝ)
    (hκ : Nonempty {i : Fin n // b i = true}) :
    let k : ℕ := Fintype.card {i : Fin n // b i = true}
    empCdf (coupleMap (b, x)) t =
      ((k : ℝ) / n) * empiricalCdfOfFintype (fun i : {i : Fin n // b i = true} ↦ x i.1) t := by
  intro k
  by_cases hn : n = 0
  · subst hn; exact (Fin.elim0 (Classical.arbitrary {i : Fin 0 // b i = true}).1)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos).ne'
  rw [empiricalCdfOfFintype_apply]
  change empCdf (coupleMap (b, x)) t =
    ((k : ℝ) / n) * ((k : ℝ)⁻¹ * ∑ i : {i : Fin n // b i = true}, (Set.Iic t).indicator 1 (x i.1))
  have hkk : ((k : ℝ) / n) * (k : ℝ)⁻¹ = (n : ℝ)⁻¹ := by field_simp [hk_ne]
  rw [← mul_assoc, hkk, empCdf_def, div_eq_inv_mul]
  congr 1
  classical
  have hind : ∀ i : {i : Fin n // b i = true},
      (Set.Iic t).indicator (1 : ℝ → ℝ) (x i.1) = if x i.1 ≤ t then (1 : ℝ) else 0 := fun i ↦ by
    by_cases h : x i.1 ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr h), Pi.one_apply]
      simp only [h, ↓reduceIte]
    · rw [Set.indicator_of_notMem (by simpa using h)]
      simp only [h, ↓reduceIte]
  have hsum_ind : ∑ i : {i : Fin n // b i = true}, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i.1) =
      ((Finset.univ.filter fun i : {i : Fin n // b i = true} ↦ x i.1 ≤ t).card : ℝ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hind i, Finset.sum_boole]
  rw [hsum_ind]
  congr 1
  symm
  refine Finset.card_bij (fun (j : {i : Fin n // b i = true}) _ ↦ j.1) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simp [coupleMap, j.2, hj]
  · intro j₁ _ j₂ _ h
    exact Subtype.ext h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hbi : b i = true := by
      cases h : b i <;> simp_all [coupleMap]
    refine ⟨⟨i, hbi⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [coupleMap, hbi] using hi.2

private lemma empSurv_couple_eq {n : ℕ} (b : Fin n → Bool) (x : Fin n → ℝ) (t : ℝ)
    (hκ : Nonempty {i : Fin n // b i = true}) :
    let k : ℕ := Fintype.card {i : Fin n // b i = true}
    empSurv (coupleMap (b, x)) t =
      ((k : ℝ) / n) *
        (1 - empiricalCdfOfFintype (fun i : {i : Fin n // b i = true} ↦ x i.1) t) := by
  intro k
  have hsum := empCdf_add_empSurv (coupleMap (b, x)) t
  have hpHat : pHat (coupleMap (b, x)) = (k : ℝ) / n := by
    rw [pHat_def, obsSet_def]
    congr 1
    have hcard : (Finset.univ.filter fun i : Fin n ↦ (coupleMap (b, x) i).isReal = true).card =
        Fintype.card {i : Fin n // b i = true} := by
      rw [Fintype.card_subtype]
      congr 1
      ext i
      cases hbi : b i <;> simp [coupleMap, hbi]
    exact congrArg Nat.cast hcard
  rw [hpHat, empCdf_couple_eq b x t hκ] at hsum
  linarith

private lemma dkw_missing_sup_core {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (M : Measure RStar) [IsProbabilityMeasure M]
    (hp : Real.log (4 / α) / n ≤ M.real (RStar.ofReal '' Set.univ)) :
    let p := M.real (RStar.ofReal '' Set.univ)
    let r := 3 * Real.sqrt (p * Real.log (4 / α) / n)
    (Measure.pi fun _ : Fin n ↦ M)
        {z | r ≤ sSup (Set.range fun t : ℝ ↦ |empCdf z t - M.real (RStar.ofReal '' Set.Iic t)|)} ≤
        ENNReal.ofReal α ∧
      (Measure.pi fun _ : Fin n ↦ M)
        {z | r ≤ sSup (Set.range fun t : ℝ ↦ |empSurv z t - M.real (RStar.ofReal '' Set.Ioi t)|)} ≤
        ENNReal.ofReal α := by
  intro p r
  let L : ℝ := Real.log (4 / α)
  have hL_ge_1 : 1 < L := by
    have he : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    have h4 : 4 ≤ 4 / α := by rw [le_div_iff₀ hα0]; nlinarith
    have hlt : Real.exp 1 < 4 / α := he.trans_le h4
    rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (by positivity)]
  have hL0 : 0 ≤ L := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_pos : 0 < p := lt_of_lt_of_le (div_pos (by linarith) hn_pos) hp
  have hp0 : 0 ≤ p := hp_pos.le
  have hp1 : p ≤ 1 := measureReal_le_one
  let u : ℝ := Real.sqrt (p * L / n)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hLp_le : L / n ≤ u := by
    have h1 : (L / n) ^ 2 ≤ p * L / n := by
      have hLn0 : 0 ≤ L / n := by positivity
      calc
        (L / n) ^ 2 = (L / n) * (L / n) := sq _
        _ ≤ p * (L / n) := mul_le_mul_of_nonneg_right hp hLn0
        _ = p * L / n := by ring
    exact Real.le_sqrt_of_sq_le h1
  have hu_le_p : u ≤ p := by
    refine Real.sqrt_le_iff.mpr ⟨hp0, ?_⟩
    calc
      p * L / n = p * (L / n) := by ring
      _ ≤ p * p := mul_le_mul_of_nonneg_left hp hp0
      _ = p ^ 2 := (sq p).symm
  let δ₁ : ℝ := L / (3 * n) + Real.sqrt ((L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n)
  have h19 : Real.sqrt 19 < 219 / 50 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hδ1_le : δ₁ ≤ (269 / 150) * u := by
    have hterm1 : L / (3 * n) ≤ (1 / 3) * u := by
      have : L / (3 * n) = (1 / 3) * (L / n) := by ring
      linarith [this]
    have hterm2 : Real.sqrt ((L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n) ≤
        (Real.sqrt 19 / 3) * u := by
      have hrad : (L / (3 * n)) ^ 2 + 2 * p * (1 - p) * L / n ≤ (19 / 9) * (p * L / n) := by
        have hsq1 : (L / (3 * n)) ^ 2 ≤ u ^ 2 / 9 := by
          have : (L / (3 * n)) ^ 2 = ((L / n) / 3) ^ 2 := by ring
          rw [this, Real.sq_sqrt (by positivity)]
          have : (L / n) ^ 2 ≤ p * L / n := by
            calc
              (L / n) ^ 2 = (L / n) * (L / n) := sq _
              _ ≤ p * (L / n) := mul_le_mul_of_nonneg_right hp (by positivity)
              _ = p * L / n := by ring
          linarith [show ((L / n) / 3) ^ 2 = (L / n) ^ 2 / 9 by ring]
        have hsq2 : 2 * p * (1 - p) * L / n ≤ 2 * u ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          have h1p : 1 - p ≤ 1 := by linarith
          have hpLn : 0 ≤ p * L / n := by positivity
          calc
            2 * p * (1 - p) * L / n = 2 * (1 - p) * (p * L / n) := by ring
            _ ≤ 2 * 1 * (p * L / n) := by gcongr
            _ = 2 * (p * L / n) := by ring
        rw [Real.sq_sqrt (by positivity)] at hsq1 hsq2
        linarith
      have hsq19 : (Real.sqrt 19 / 3) * u = Real.sqrt ((19 / 9) * (p * L / n)) := by
        rw [show (19 / 9 : ℝ) * (p * L / n) = (19 / 9) * u ^ 2 by
          rw [Real.sq_sqrt (by positivity)], Real.sqrt_mul (by norm_num),
          Real.sqrt_sq hu_pos.le, show (19 / 9 : ℝ) = 19 / 3 ^ 2 by norm_num,
          Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [hsq19]
      exact Real.sqrt_le_sqrt hrad
    have hcoef : (1 / 3 + Real.sqrt 19 / 3 : ℝ) * u ≤ (269 / 150) * u := by
      gcongr; linarith
    linarith [hterm1, hterm2, hcoef]
  let μB : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ bernoulliBool p
  let μX : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ obsCondMeasure M
  let GoodB : (Fin n → Bool) → Prop := fun b ↦
    |((Fintype.card {i : Fin n // b i = true} : ℝ) / n) - p| < δ₁
  have : IsProbabilityMeasure (bernoulliBool p) := isProbabilityMeasure_bernoulliBool hp0 hp1
  have : IsProbabilityMeasure (obsCondMeasure M) := isProbabilityMeasure_obsCondMeasure M hp_pos
  have hbadB_bound : μB {b | ¬ GoodB b} ≤ ENNReal.ofReal (α / 2) := by
    let toRStarB : Bool → RStar := fun flag ↦ if flag then RStar.ofReal 0 else RStar.star
    let M0 : Measure RStar := ENNReal.ofReal p • Measure.dirac (RStar.ofReal 0) +
      ENNReal.ofReal (1 - p) • Measure.dirac RStar.star
    obtain ⟨hM0_prob, hM0_p, hmapB⟩ := map_bernoulliBool_toRStar (n := n) hp0 hp1
    have hpreB : {b : Fin n → Bool | ¬ GoodB b} =
        (fun b i ↦ toRStarB (b i)) ⁻¹' {z : Fin n → RStar | δ₁ ≤ |pHat z - p|} := by
      ext b
      simp only [GoodB, not_lt, Set.mem_ofPred_eq, Set.mem_preimage]
      have hpHat_b : pHat (fun i ↦ toRStarB (b i)) =
          (Fintype.card {i : Fin n // b i = true} : ℝ) / n := by
        rw [pHat_def, obsSet_def, Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun i : Fin n ↦ (toRStarB (b i)).isReal = true) =
            Finset.univ.filter fun i : Fin n ↦ b i = true := by
          ext i; cases hbi : b i <;> simp [toRStarB, hbi]
        rw [hfilt]
      rw [hpHat_b]
    have hmeasB : Measurable (fun (b : Fin n → Bool) (i : Fin n) ↦ toRStarB (b i)) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_of_finite toRStarB).comp (measurable_pi_apply i)
    have hbern := bernstein_pHat_abs_ge hn M0 hL0
    rw [hM0_p] at hbern
    have hexp : 2 * Real.exp (-L) = α / 2 := by
      dsimp [L]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring
    rw [hexp] at hbern
    have hle_enn : (Measure.pi fun _ : Fin n ↦ M0) {z : Fin n → RStar | δ₁ ≤ |pHat z - p|} ≤
        ENNReal.ofReal (α / 2) := by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hbern
    have hmeas_set : MeasurableSet {z : Fin n → RStar | δ₁ ≤ |pHat z - p|} :=
      (continuous_abs.measurable.comp (measurable_pHat.sub measurable_const)) measurableSet_Ici
    rwa [hpreB, ← Measure.map_apply hmeasB hmeas_set, hmapB]
  have E_sup (f : (Fin n → RStar) → ℝ) (hf : Measurable f)
      (hzero : ∀ b x, Fintype.card {i : Fin n // b i = true} = 0 → f (coupleMap (b, x)) ≤ p)
      (hpos : ∀ (b : Fin n → Bool) (x : Fin n → ℝ) (hκ : Nonempty {i : Fin n // b i = true}),
        f (coupleMap (b, x)) ≤ ((Fintype.card {i : Fin n // b i = true} : ℝ) / n) *
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype
              (fun i : {i : Fin n // b i = true} ↦ x i.1) : Measure ℝ)
            (obsCondMeasure M) +
          |((Fintype.card {i : Fin n // b i = true} : ℝ) / n) - p|) :
      (Measure.pi fun _ : Fin n ↦ M) {z | r ≤ f z} ≤ ENNReal.ofReal α := by
    have hmeas_E : MeasurableSet {z : Fin n → RStar | r ≤ f z} := hf measurableSet_Ici
    have hmeas_pre : MeasurableSet (coupleMap ⁻¹' {z : Fin n → RStar | r ≤ f z}) :=
      measurable_coupleMap hmeas_E
    rw [← map_coupleMap_eq_pi M hp_pos, Measure.map_apply measurable_coupleMap hmeas_E,
      Measure.prod_apply hmeas_pre]
    have hslice_le : ∀ b : Fin n → Bool,
        μX (Prod.mk b ⁻¹' (coupleMap ⁻¹' {z : Fin n → RStar | r ≤ f z})) ≤
          if GoodB b then ENNReal.ofReal (α / 2) else 1 := by
      intro b
      by_cases hb : GoodB b
      · simp only [hb, ↓reduceIte]
        let κ := {i : Fin n // b i = true}
        let k : ℕ := Fintype.card κ
        by_cases hk0 : k = 0
        · have hempty : Prod.mk b ⁻¹' (coupleMap ⁻¹' {z : Fin n → RStar | r ≤ f z}) = ∅ := by
            ext x
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
              not_le]
            have hkp : |((k : ℝ) / n) - p| < δ₁ := hb
            have h0p : p < δ₁ := by
              have hk_real : (k : ℝ) = 0 := by simp [hk0]
              rw [hk_real, zero_div, zero_sub, abs_neg, abs_of_pos hp_pos] at hkp
              exact hkp
            have hr_eq : r = 3 * u := rfl
            have hfp := hzero b x hk0
            linarith [hfp, h0p, hδ1_le, hu_pos, hr_eq]
          rw [hempty, measure_empty]
          exact bot_le
        · have hκ : Nonempty κ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hk0)
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
          let εX : ℝ := Real.sqrt (L / (2 * k))
          have hεX0 : 0 ≤ εX := Real.sqrt_nonneg _
          let emb : κ ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
          have hmp_sub := TauCeti.measurePreserving_pi_comp_embedding
            (fun _ : Fin n ↦ obsCondMeasure M) emb
          have hsub_ks : Prod.mk b ⁻¹' (coupleMap ⁻¹' {z : Fin n → RStar | r ≤ f z}) ⊆
              (fun x : Fin n → ℝ ↦ fun i : κ ↦ x (emb i)) ⁻¹'
                {y : κ → ℝ | εX < kolmogorovSmirnovDist
                  (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ)
                  (obsCondMeasure M)} := by
            intro x hx
            change r ≤ f (coupleMap (b, x)) at hx
            change εX < kolmogorovSmirnovDist
              (TauCeti.Probability.empiricalMeasureOfFintype
                (fun i : κ ↦ x i.1) : Measure ℝ) (obsCondMeasure M)
            by_contra hle_ks
            push Not at hle_ks
            have hkn_lt : (k : ℝ) / n < (419 / 150) * p := by
              have hgb : |((k : ℝ) / n) - p| < δ₁ := hb
              have hsub1 := (abs_lt.mp hgb).2
              linarith [hδ1_le, hu_le_p]
            have hprod_le : ((k : ℝ) / n) * εX ≤ (179 / 150) * u := by
              have hkn0 : 0 ≤ (k : ℝ) / n := by positivity
              have hsq_le : (((k : ℝ) / n) * εX) ^ 2 ≤ ((179 / 150) * u) ^ 2 := by
                have hεX_sq : εX ^ 2 = L / (2 * k) := Real.sq_sqrt (by positivity)
                calc
                  (((k : ℝ) / n) * εX) ^ 2 = ((k : ℝ) / n) ^ 2 * εX ^ 2 := mul_pow _ _ _
                  _ = ((k : ℝ) / n) ^ 2 * (L / (2 * k)) := by rw [hεX_sq]
                  _ = ((k : ℝ) / n) * (L / (2 * n)) := by field_simp [hk_pos.ne', hn_pos.ne']
                  _ ≤ ((419 / 150) * p) * (L / (2 * n)) := by gcongr
                  _ = (419 / 300) * (p * L / n) := by ring
                  _ ≤ (179 / 150) ^ 2 * (p * L / n) := by gcongr; norm_num
                  _ = ((179 / 150) * u) ^ 2 := by
                      rw [mul_pow, Real.sq_sqrt (by positivity)]
              have hrhs0 : 0 ≤ (179 / 150) * u := by positivity
              rw [← Real.sqrt_sq (mul_nonneg hkn0 hεX0), ← Real.sqrt_sq hrhs0]
              exact Real.sqrt_le_sqrt hsq_le
            have hf_le := hpos b x hκ
            have hf1 : ((k : ℝ) / n) * kolmogorovSmirnovDist
                (TauCeti.Probability.empiricalMeasureOfFintype
                  (fun i : κ ↦ x i.1) : Measure ℝ) (obsCondMeasure M) ≤
                ((k : ℝ) / n) * εX := by
              gcongr
            have hgb_lt : |((k : ℝ) / n) - p| < δ₁ := hb
            have hr_eq : r = 3 * u := rfl
            linarith [hf_le, hf1, hprod_le, hgb_lt, hδ1_le, hu_pos, hr_eq]
          have hdkw := dkw_two_sided_lt (κ := κ) (obsCondMeasure M) hεX0
          have hexp_eq : 2 * Real.exp (-2 * (Fintype.card κ : ℝ) * εX ^ 2) = α / 2 := by
            have hεX_sq : εX ^ 2 = L / (2 * k) := Real.sq_sqrt (by positivity)
            have hk_eq : (Fintype.card κ : ℝ) = k := rfl
            rw [hk_eq, hεX_sq]
            have harg : -2 * (k : ℝ) * (L / (2 * k)) = -L := by
              field_simp [hk_pos.ne']
            rw [harg]
            dsimp [L]
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
            ring
          rw [hexp_eq] at hdkw
          have hmeas_ks : MeasurableSet {y : κ → ℝ | εX < kolmogorovSmirnovDist
              (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) (obsCondMeasure M)} :=
            (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype (obsCondMeasure M))
              measurableSet_Ioi
          calc
            μX (Prod.mk b ⁻¹' (coupleMap ⁻¹' {z | r ≤ f z}))
              ≤ μX ((fun x : Fin n → ℝ ↦ fun i : κ ↦ x (emb i)) ⁻¹'
                  {y : κ → ℝ | εX < kolmogorovSmirnovDist
                    (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ)
                    (obsCondMeasure M)}) :=
                measure_mono hsub_ks
            _ = (Measure.pi fun _ : κ ↦ obsCondMeasure M)
                  {y : κ → ℝ | εX < kolmogorovSmirnovDist
                    (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ)
                    (obsCondMeasure M)} := by
                rw [← Measure.map_apply hmp_sub.measurable hmeas_ks, hmp_sub.map_eq]
            _ ≤ ENNReal.ofReal (α / 2) := by
                rw [← ofReal_measureReal]
                exact ENNReal.ofReal_le_ofReal hdkw
      · simp only [hb, ↓reduceIte]
        exact measure_mono (Set.subset_univ _) |>.trans_eq measure_univ
    have hm_bad : MeasurableSet {b' : Fin n → Bool | ¬ GoodB b'} := (Set.toFinite _).measurableSet
    calc
      ∫⁻ b, μX (Prod.mk b ⁻¹' (coupleMap ⁻¹' {z | r ≤ f z})) ∂μB
        ≤ ∫⁻ b, (if GoodB b then ENNReal.ofReal (α / 2) else 1) ∂μB :=
          lintegral_mono hslice_le
      _ ≤ ∫⁻ b, ENNReal.ofReal (α / 2) + ({b' | ¬ GoodB b'}).indicator (fun _ ↦ 1) b ∂μB := by
          refine lintegral_mono fun b ↦ ?_
          by_cases hb : GoodB b <;> simp [hb]
      _ = ENNReal.ofReal (α / 2) + μB {b | ¬ GoodB b} := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator hm_bad, setLIntegral_const, one_mul]
      _ ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := add_le_add le_rfl hbadB_bound
      _ = ENNReal.ofReal α := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  constructor
  · refine E_sup
      (fun z ↦ sSup (Set.range fun t : ℝ ↦ |empCdf z t - M.real (RStar.ofReal '' Set.Iic t)|))
      (measurable_sup_abs_empCdf M hp_pos) ?_ ?_
    · intro b x hk0
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      have hemp0 : empCdf (coupleMap (b, x)) t = 0 := by
        rw [empCdf_def]
        have hzero_f : (Finset.univ.filter fun i : Fin n ↦
            (coupleMap (b, x) i).isReal = true ∧ (coupleMap (b, x) i).toReal ≤ t).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ h
          have hk_e : IsEmpty {j : Fin n // b j = true} := Fintype.card_eq_zero_iff.mp hk0
          cases hbi : b i with
          | true => exact hk_e.false ⟨i, hbi⟩
          | false => simp [coupleMap, hbi] at h
        rw [hzero_f, Nat.cast_zero, zero_div]
      dsimp only
      rw [hemp0, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (Set.image_mono (Set.subset_univ _))
    · intro b x hκ
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      let κ := {i : Fin n // b i = true}
      let y : κ → ℝ := fun i ↦ x i.1
      dsimp only
      rw [empCdf_couple_eq b x t hκ, measureReal_ofReal_Iic_eq M hp_pos t]
      have hsplit : ((Fintype.card κ : ℝ) / n) * empiricalCdfOfFintype y t -
          p * cdf (obsCondMeasure M) t =
          ((Fintype.card κ : ℝ) / n) * (empiricalCdfOfFintype y t - cdf (obsCondMeasure M) t) +
            (((Fintype.card κ : ℝ) / n) - p) * cdf (obsCondMeasure M) t := by ring
      rw [hsplit]
      have h1 : |((Fintype.card κ : ℝ) / n) *
            (empiricalCdfOfFintype y t - cdf (obsCondMeasure M) t)| ≤
          ((Fintype.card κ : ℝ) / n) * kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) (obsCondMeasure M) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        gcongr
        exact abs_cdf_sub_le_kolmogorovSmirnovDist _ _ t
      have h2 : |(((Fintype.card κ : ℝ) / n) - p) * cdf (obsCondMeasure M) t| ≤
          |((Fintype.card κ : ℝ) / n) - p| := by
        rw [abs_mul, abs_of_nonneg (cdf_nonneg _ t)]
        exact mul_le_of_le_one_right (abs_nonneg _) (cdf_le_one _ t)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · refine E_sup
      (fun z ↦ sSup (Set.range fun t : ℝ ↦ |empSurv z t - M.real (RStar.ofReal '' Set.Ioi t)|))
      (measurable_sup_abs_empSurv M hp_pos) ?_ ?_
    · intro b x hk0
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      have hemp0 : empSurv (coupleMap (b, x)) t = 0 := by
        rw [empSurv_def]
        have hzero_f : (Finset.univ.filter fun i : Fin n ↦
            (coupleMap (b, x) i).isReal = true ∧ t < (coupleMap (b, x) i).toReal).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ h
          have hk_e : IsEmpty {j : Fin n // b j = true} := Fintype.card_eq_zero_iff.mp hk0
          cases hbi : b i with
          | true => exact hk_e.false ⟨i, hbi⟩
          | false => simp [coupleMap, hbi] at h
        rw [hzero_f, Nat.cast_zero, zero_div]
      dsimp only
      rw [hemp0, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (Set.image_mono (Set.subset_univ _))
    · intro b x hκ
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      let κ := {i : Fin n // b i = true}
      let y : κ → ℝ := fun i ↦ x i.1
      dsimp only
      rw [empSurv_couple_eq b x t hκ, measureReal_ofReal_Ioi_eq M hp_pos t]
      have hsplit : ((Fintype.card κ : ℝ) / n) * (1 - empiricalCdfOfFintype y t) -
          p * (1 - cdf (obsCondMeasure M) t) =
          ((Fintype.card κ : ℝ) / n) * (cdf (obsCondMeasure M) t - empiricalCdfOfFintype y t) +
            (((Fintype.card κ : ℝ) / n) - p) * (1 - cdf (obsCondMeasure M) t) := by ring
      rw [hsplit]
      have h1 : |((Fintype.card κ : ℝ) / n) *
            (cdf (obsCondMeasure M) t - empiricalCdfOfFintype y t)| ≤
          ((Fintype.card κ : ℝ) / n) * kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) (obsCondMeasure M) := by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
        gcongr
        exact abs_cdf_sub_le_kolmogorovSmirnovDist _ _ t
      have h2 : |(((Fintype.card κ : ℝ) / n) - p) * (1 - cdf (obsCondMeasure M) t)| ≤
          |((Fintype.card κ : ℝ) / n) - p| := by
        have h1c_nn : 0 ≤ 1 - cdf (obsCondMeasure M) t := sub_nonneg.mpr (cdf_le_one _ t)
        have h1c_le : 1 - cdf (obsCondMeasure M) t ≤ 1 := by
          linarith [cdf_nonneg (obsCondMeasure M) t]
        rw [abs_mul, abs_of_nonneg h1c_nn]
        exact mul_le_of_le_one_right (abs_nonneg _) h1c_le
      exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Uniform missing-data DKWMR bound for `empCdf` in terms of `p = M(R)`. -/
lemma dkw_missing_cdf_of_prob {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (M : Measure RStar) [IsProbabilityMeasure M]
    (hp : Real.log (4 / α) / n ≤ M.real (RStar.ofReal '' Set.univ)) :
    let p := M.real (RStar.ofReal '' Set.univ)
    ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M)
      {z | sSup (Set.range fun t : ℝ ↦ |empCdf z t - M.real (RStar.ofReal '' Set.Iic t)|) <
        3 * Real.sqrt (p * Real.log (4 / α) / n)} := by
  intro p
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog : 0 < Real.log (4 / α) := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hp_pos : 0 < p := lt_of_lt_of_le (div_pos hlog hn_pos) hp
  have hm : MeasurableSet
      {z : Fin n → RStar | 3 * Real.sqrt (p * Real.log (4 / α) / n) ≤
        sSup (Set.range fun t : ℝ ↦ |empCdf z t - M.real (RStar.ofReal '' Set.Iic t)|)} :=
    (measurable_sup_abs_empCdf M hp_pos) measurableSet_Ici
  have hcompl : {z : Fin n → RStar |
      sSup (Set.range fun t : ℝ ↦ |empCdf z t - M.real (RStar.ofReal '' Set.Iic t)|) <
        3 * Real.sqrt (p * Real.log (4 / α) / n)} =
      {z : Fin n → RStar | 3 * Real.sqrt (p * Real.log (4 / α) / n) ≤
        sSup (Set.range fun t : ℝ ↦ |empCdf z t - M.real (RStar.ofReal '' Set.Iic t)|)}ᶜ := by
    ext z; simp [not_le]
  rw [hcompl, prob_compl_eq_one_sub hm, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hα0.le]
  exact tsub_le_tsub_left (dkw_missing_sup_core hn hα0 hα1 M hp).1 _

/-- Uniform missing-data DKWMR bound for `empSurv` in terms of `p = M(R)`. -/
lemma dkw_missing_surv_of_prob {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (M : Measure RStar) [IsProbabilityMeasure M]
    (hp : Real.log (4 / α) / n ≤ M.real (RStar.ofReal '' Set.univ)) :
    let p := M.real (RStar.ofReal '' Set.univ)
    ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M)
      {z | sSup (Set.range fun t : ℝ ↦ |empSurv z t - M.real (RStar.ofReal '' Set.Ioi t)|) <
        3 * Real.sqrt (p * Real.log (4 / α) / n)} := by
  intro p
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog : 0 < Real.log (4 / α) := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hp_pos : 0 < p := lt_of_lt_of_le (div_pos hlog hn_pos) hp
  have hm : MeasurableSet
      {z : Fin n → RStar | 3 * Real.sqrt (p * Real.log (4 / α) / n) ≤
        sSup (Set.range fun t : ℝ ↦ |empSurv z t - M.real (RStar.ofReal '' Set.Ioi t)|)} :=
    (measurable_sup_abs_empSurv M hp_pos) measurableSet_Ici
  have hcompl : {z : Fin n → RStar |
      sSup (Set.range fun t : ℝ ↦ |empSurv z t - M.real (RStar.ofReal '' Set.Ioi t)|) <
        3 * Real.sqrt (p * Real.log (4 / α) / n)} =
      {z : Fin n → RStar | 3 * Real.sqrt (p * Real.log (4 / α) / n) ≤
        sSup (Set.range fun t : ℝ ↦ |empSurv z t - M.real (RStar.ofReal '' Set.Ioi t)|)}ᶜ := by
    ext z; simp [not_le]
  rw [hcompl, prob_compl_eq_one_sub hm, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hα0.le]
  exact tsub_le_tsub_left (dkw_missing_sup_core hn hα0 hα1 M hp).2 _

/-- Lemma `lemma:dkw-missing` (Appendix H): for `1 ≤ n`, `α ∈ (0, 1]`,
`ε₁ + ε₂ ≤ 1 - log(4 / α) / n`, and `M ∈ realisableModel P ε₁ ε₂`, both `empCdf` and `empSurv`
converge uniformly within `3 √((1 - ε₁) log(4 / α) / n)` with probability at least `1 - α`. -/
lemma dkw_missing {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {P : Measure ℝ} [IsProbabilityMeasure P] {ε₁ ε₂ : ℝ} {M : Measure RStar}
    (hM : M ∈ realisableModel P ε₁ ε₂) (h12 : ε₁ + ε₂ ≤ 1 - Real.log (4 / α) / n) :
    (ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M)
      {z | sSup (Set.range fun t : ℝ ↦ |empCdf z t - M.real (RStar.ofReal '' Set.Iic t)|) <
        3 * Real.sqrt ((1 - ε₁) * Real.log (4 / α) / n)}) ∧
      (ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M)
        {z | sSup (Set.range fun t : ℝ ↦ |empSurv z t - M.real (RStar.ofReal '' Set.Ioi t)|) <
          3 * Real.sqrt ((1 - ε₁) * Real.log (4 / α) / n)}) := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  have hb := (mem_realisableModel_iff_measure P hM.1 hM.2.1 hM.2.2.1).mp hM |>.2 Set.univ
    MeasurableSet.univ
  simp only [measure_univ, mul_one] at hb
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog : 0 ≤ Real.log (4 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
  have hM_lo : Real.log (4 / α) / n ≤ M.real (RStar.ofReal '' Set.univ) := by
    have h1le : Real.log (4 / α) / n ≤ 1 - ε₁ - ε₂ := by linarith
    have h1 : ENNReal.ofReal (Real.log (4 / α) / n) ≤ M (RStar.ofReal '' Set.univ) :=
      (ENNReal.ofReal_le_ofReal h1le).trans hb.1
    rw [← ofReal_measureReal (μ := M) (s := RStar.ofReal '' Set.univ)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp h1
  have hM_hi : M.real (RStar.ofReal '' Set.univ) ≤ 1 - ε₁ := by
    have h1 : M (RStar.ofReal '' Set.univ) ≤ ENNReal.ofReal (1 - ε₁) := hb.2
    rw [← ofReal_measureReal] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hM.2.1, hM.2.2.1])).mp h1
  have hrad_le : 3 * Real.sqrt (M.real (RStar.ofReal '' Set.univ) * Real.log (4 / α) / n) ≤
      3 * Real.sqrt ((1 - ε₁) * Real.log (4 / α) / n) := by
    gcongr
  refine ⟨(dkw_missing_cdf_of_prob hn hα0 hα1 M hM_lo).trans (measure_mono fun z hz ↦ ?_),
    (dkw_missing_surv_of_prob hn hα0 hα1 M hM_lo).trans (measure_mono fun z hz ↦ ?_)⟩
  · exact lt_of_lt_of_le hz hrad_le
  · exact lt_of_lt_of_le hz hrad_le

/-- Pointwise-existence bad-event form of `lemma:dkw-missing` for union bounds. -/
lemma dkw_missing_exists {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {P : Measure ℝ} [IsProbabilityMeasure P] {ε₁ ε₂ : ℝ} {M : Measure RStar}
    (hM : M ∈ realisableModel P ε₁ ε₂) (h12 : ε₁ + ε₂ ≤ 1 - Real.log (4 / α) / n) :
    (Measure.pi fun _ : Fin n ↦ M)
        {z | ∃ t : ℝ, 3 * Real.sqrt ((1 - ε₁) * Real.log (4 / α) / n) ≤
          |empCdf z t - M.real (RStar.ofReal '' Set.Iic t)|} ≤ ENNReal.ofReal α ∧
      (Measure.pi fun _ : Fin n ↦ M)
        {z | ∃ t : ℝ, 3 * Real.sqrt ((1 - ε₁) * Real.log (4 / α) / n) ≤
          |empSurv z t - M.real (RStar.ofReal '' Set.Ioi t)|} ≤ ENNReal.ofReal α := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  have hb := (mem_realisableModel_iff_measure P hM.1 hM.2.1 hM.2.2.1).mp hM |>.2 Set.univ
    MeasurableSet.univ
  simp only [measure_univ, mul_one] at hb
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog : 0 ≤ Real.log (4 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
  have hM_lo : Real.log (4 / α) / n ≤ M.real (RStar.ofReal '' Set.univ) := by
    have h1le : Real.log (4 / α) / n ≤ 1 - ε₁ - ε₂ := by linarith
    have h1 : ENNReal.ofReal (Real.log (4 / α) / n) ≤ M (RStar.ofReal '' Set.univ) :=
      (ENNReal.ofReal_le_ofReal h1le).trans hb.1
    rw [← ofReal_measureReal (μ := M) (s := RStar.ofReal '' Set.univ)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp h1
  have hM_hi : M.real (RStar.ofReal '' Set.univ) ≤ 1 - ε₁ := by
    have h1 : M (RStar.ofReal '' Set.univ) ≤ ENNReal.ofReal (1 - ε₁) := hb.2
    rw [← ofReal_measureReal] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hM.2.1, hM.2.2.1])).mp h1
  have hrad_le : 3 * Real.sqrt (M.real (RStar.ofReal '' Set.univ) * Real.log (4 / α) / n) ≤
      3 * Real.sqrt ((1 - ε₁) * Real.log (4 / α) / n) := by
    gcongr
  have hcore := dkw_missing_sup_core hn hα0 hα1 M hM_lo
  constructor
  · refine (measure_mono fun z hz ↦ ?_).trans hcore.1
    rcases hz with ⟨t, ht⟩
    have hbdd : BddAbove (Set.range fun s : ℝ ↦
        |empCdf z s - M.real (RStar.ofReal '' Set.Iic s)|) := by
      refine ⟨1, by
        rintro _ ⟨s, rfl⟩
        rw [abs_le]
        constructor <;> linarith [empCdf_nonneg z s, empCdf_le_pHat z s, pHat_le_one z,
          measureReal_nonneg (μ := M) (s := RStar.ofReal '' Set.Iic s),
          measureReal_le_one (μ := M) (s := RStar.ofReal '' Set.Iic s)]⟩
    exact (hrad_le.trans ht).trans (le_csSup hbdd ⟨t, rfl⟩)
  · refine (measure_mono fun z hz ↦ ?_).trans hcore.2
    rcases hz with ⟨t, ht⟩
    have hbdd : BddAbove (Set.range fun s : ℝ ↦
        |empSurv z s - M.real (RStar.ofReal '' Set.Ioi s)|) := by
      refine ⟨1, by
        rintro _ ⟨s, rfl⟩
        rw [abs_le]
        constructor <;> linarith [empSurv_nonneg z s, empSurv_le_pHat z s, pHat_le_one z,
          measureReal_nonneg (μ := M) (s := RStar.ofReal '' Set.Ioi s),
          measureReal_le_one (μ := M) (s := RStar.ofReal '' Set.Ioi s)]⟩
    exact (hrad_le.trans ht).trans (le_csSup hbdd ⟨t, rfl⟩)

end DkwMissing

end Papers.arxiv_2609_28336
