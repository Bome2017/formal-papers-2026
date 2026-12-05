module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas van der Jagt, Geurt Jongbloed,
   Martina Vittorietti, "Inverting Poisson-Laguerre tessellations", arXiv:2606.02065 (v1),
   https://arxiv.org/abs/2606.02065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02065.TessellationMoments

import Mathlib.MeasureTheory.Integral.Prod

/-! # Edge-Corrected WLS Inversion and Weight-Distribution Estimation

Formalization of the edge-corrected weighted least-squares estimator, simulation weight
distributions, observed self-inclusion point process, reconstructed extreme-point process, and
recursive plug-in estimator for the weight distribution function in `arXiv:2606.02065v1`.

## Main declarations
- `simUniformWeightCdf`, `simUniformWeightMeasure`, `cdfOfMeasure_simUniformWeightMeasure`,
  `simDiscreteWeightCdf`, `simDiscreteWeightMeasure`, `cdfOfMeasure_simDiscreteWeightMeasure`
- `etaZero`, `expectedSelfInclusionCount`, `expectedSelfInclusionCount_eq`
- `interiorCellMeasure`, `edgeCorrectedWlsObj`, `edgeCorrectedWlsObj_eq_orig`,
  `edgeCorrectedDenom`, `barLambda`, `barC`, `edgeCorrectedDenom_pos_of_two_generators`,
  `barLambda_barC_isMinOn`
- `extremePoints`, `reconstructedPointProcess`, `barGn`, `barGn_nonneg`, `barGn_of_nonpos`,
  `barGn_monotone`, `barFnZeroSeq`, `barFnZeroSeq_zero`, `barFnZeroSeq_succ`,
  `barFnZeroSeq_nonneg`, `barFnZeroSeq_mono`, `barFnZero`, `barFnZero_mono`, `barFnZero_apply_jump`

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`): Section 4 (`\eta^*`, line 336;
`(13)` / `\label{inversion_point_process}`, line 396) and Section 6 (`lines 793–984`:
edge-corrected WLS at line 800, simulation CDFs `(23)`–`(24)` at lines 931–934, `P_n` at
line 935, and estimators `(25)`–`(26)` at lines 957–966). -/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace ENNReal NNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2606_02065

/-- Uniform simulation weight cumulative distribution function on `(0, 1]`. -/
def simUniformWeightCdf (z : ℝ) : ℝ := if z < 0 then 0 else if z < 1 then z else 1
/-- Definitional equality for `simUniformWeightCdf`. -/
lemma simUniformWeightCdf_def (z : ℝ) :
    simUniformWeightCdf z = if z < 0 then 0 else if z < 1 then z else 1 := by rfl

/-- Uniform simulation weight measure on `(0, 1]`. -/
def simUniformWeightMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 1)
/-- Definitional equality for `simUniformWeightMeasure`. -/
lemma simUniformWeightMeasure_def :
    simUniformWeightMeasure = volume.restrict (Set.Ioc 0 1) := by rfl

/-- `simUniformWeightMeasure` is a probability measure. -/
lemma isProbabilityMeasure_simUniformWeightMeasure :
    IsProbabilityMeasure simUniformWeightMeasure :=
  ⟨by rw [simUniformWeightMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one]⟩

/-- `simUniformWeightMeasure` is finite on compact sets. -/
lemma isFiniteMeasureOnCompacts_simUniformWeightMeasure :
    IsFiniteMeasureOnCompacts simUniformWeightMeasure :=
  have := isProbabilityMeasure_simUniformWeightMeasure; inferInstance

/-- `simUniformWeightMeasure` assigns zero mass to `(-∞, 0]`. -/
lemma simUniformWeightMeasure_Iic_zero : simUniformWeightMeasure (Set.Iic 0) = 0 := by
  rw [simUniformWeightMeasure_def, Measure.restrict_apply measurableSet_Iic,
    show Set.Iic (0 : ℝ) ∩ Set.Ioc 0 1 = ∅ by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]; grind,
    measure_empty]

/-- `simUniformWeightMeasure` assigns positive mass to `(0, ∞)`. -/
lemma simUniformWeightMeasure_Ioi_zero_ne_zero : simUniformWeightMeasure (Set.Ioi 0) ≠ 0 := by
  have heq : Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := Set.inter_eq_right.mpr fun _ hx ↦ hx.1
  rw [simUniformWeightMeasure_def, Measure.restrict_apply measurableSet_Ioi, heq, Real.volume_Ioc,
    sub_zero, ENNReal.ofReal_one]; exact one_ne_zero

/-- `cdfOfMeasure simUniformWeightMeasure` equals `simUniformWeightCdf` everywhere on `ℝ`. -/
theorem cdfOfMeasure_simUniformWeightMeasure (z : ℝ) :
    cdfOfMeasure simUniformWeightMeasure z = simUniformWeightCdf z := by
  rw [cdfOfMeasure_def, Measure.real, simUniformWeightMeasure_def,
    Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self, Real.volume_Ioc,
    sub_zero, simUniformWeightCdf_def]
  split_ifs with h0 h1
  · rw [ENNReal.ofReal_eq_zero.mpr ((min_le_left _ _).trans h0.le), ENNReal.toReal_zero]
  · rw [min_eq_left h1.le, ENNReal.toReal_ofReal (not_lt.mp h0)]
  · rw [min_eq_right (not_lt.mp h1), ENNReal.ofReal_one, ENNReal.toReal_one]

/-- Three-point discrete simulation weight cumulative distribution function. -/
def simDiscreteWeightCdf (z : ℝ) : ℝ :=
  (1 / 100 : ℝ) * (if 1 ≤ z then 1 else 0) + (4 / 100 : ℝ) * (if 8 ≤ z then 1 else 0) +
    (95 / 100 : ℝ) * (if 10 ≤ z then 1 else 0)
/-- Definitional equality for `simDiscreteWeightCdf`. -/
lemma simDiscreteWeightCdf_def (z : ℝ) :
    simDiscreteWeightCdf z = (1 / 100 : ℝ) * (if 1 ≤ z then 1 else 0) +
      (4 / 100 : ℝ) * (if 8 ≤ z then 1 else 0) +
      (95 / 100 : ℝ) * (if 10 ≤ z then 1 else 0) := by rfl

/-- Three-point discrete simulation weight measure supported on `{1, 8, 10}`. -/
def simDiscreteWeightMeasure : Measure ℝ :=
  (1 / 100 : ℝ≥0∞) • Measure.dirac 1 + (4 / 100 : ℝ≥0∞) • Measure.dirac 8 +
    (95 / 100 : ℝ≥0∞) • Measure.dirac 10
/-- Definitional equality for `simDiscreteWeightMeasure`. -/
lemma simDiscreteWeightMeasure_def :
    simDiscreteWeightMeasure = (1 / 100 : ℝ≥0∞) • Measure.dirac 1 +
      (4 / 100 : ℝ≥0∞) • Measure.dirac 8 + (95 / 100 : ℝ≥0∞) • Measure.dirac 10 := by rfl

private lemma simDiscreteWeightMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    simDiscreteWeightMeasure s = ENNReal.ofReal (1 / 100 : ℝ) * s.indicator 1 1 +
      ENNReal.ofReal (4 / 100 : ℝ) * s.indicator 1 8 +
      ENNReal.ofReal (95 / 100 : ℝ) * s.indicator 1 10 := by
  have hw (n : ℕ) : ((n : ℝ≥0∞) / 100) = ENNReal.ofReal ((n : ℝ) / 100) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 100)]; simp
  simp only [simDiscreteWeightMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  rw [show (1 / 100 : ℝ≥0∞) = ENNReal.ofReal (1 / 100 : ℝ) by simp,
    show (4 / 100 : ℝ≥0∞) = ENNReal.ofReal (4 / 100 : ℝ) by simpa using hw 4,
    show (95 / 100 : ℝ≥0∞) = ENNReal.ofReal (95 / 100 : ℝ) by simpa using hw 95]

/-- `simDiscreteWeightMeasure` is a probability measure. -/
lemma isProbabilityMeasure_simDiscreteWeightMeasure :
    IsProbabilityMeasure simDiscreteWeightMeasure := by
  constructor; rw [simDiscreteWeightMeasure_apply MeasurableSet.univ]
  simp only [mem_univ, indicator_of_mem, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- `simDiscreteWeightMeasure` is finite on compact sets. -/
lemma isFiniteMeasureOnCompacts_simDiscreteWeightMeasure :
    IsFiniteMeasureOnCompacts simDiscreteWeightMeasure :=
  have := isProbabilityMeasure_simDiscreteWeightMeasure; inferInstance

/-- `simDiscreteWeightMeasure` assigns zero mass to `(-∞, 0]`. -/
lemma simDiscreteWeightMeasure_Iic_zero : simDiscreteWeightMeasure (Set.Iic 0) = 0 := by
  rw [simDiscreteWeightMeasure_apply measurableSet_Iic]; norm_num [Set.indicator_of_notMem]

/-- `simDiscreteWeightMeasure` assigns positive mass to `(0, ∞)`. -/
lemma simDiscreteWeightMeasure_Ioi_zero_ne_zero : simDiscreteWeightMeasure (Set.Ioi 0) ≠ 0 := by
  have := isProbabilityMeasure_simDiscreteWeightMeasure
  have hadd := measure_union (Set.Iic_disjoint_Ioi (a := (0 : ℝ)) le_rfl)
    measurableSet_Ioi (μ := simDiscreteWeightMeasure)
  rw [Set.Iic_union_Ioi, measure_univ, simDiscreteWeightMeasure_Iic_zero, zero_add] at hadd
  rw [← hadd]; exact one_ne_zero

/-- `cdfOfMeasure simDiscreteWeightMeasure` equals `simDiscreteWeightCdf` everywhere on `ℝ`. -/
theorem cdfOfMeasure_simDiscreteWeightMeasure (z : ℝ) :
    cdfOfMeasure simDiscreteWeightMeasure z = simDiscreteWeightCdf z := by
  rw [cdfOfMeasure_def, Measure.real, simDiscreteWeightMeasure_apply measurableSet_Ioc,
    simDiscreteWeightCdf_def]
  have hterm (c a : ℝ) (ha : 0 < a) :
      ENNReal.ofReal c * (Set.Ioc 0 z).indicator (1 : ℝ → ℝ≥0∞) a =
        ENNReal.ofReal (c * if a ≤ z then 1 else 0) := by
    by_cases haz : a ≤ z <;> simp [Set.mem_Ioc, ha, haz]
  rw [hterm _ 1 (by norm_num), hterm _ 8 (by norm_num), hterm _ 10 (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.toReal_ofReal (by positivity)]

/-- Point process of self-included generators `η⁰ = {(x, h) ∈ η : x ∈ C((x, h), η)}`. -/
def etaZero {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  μ.restrict {p | p.1 ∈ Metric.laguerreCell μ.support p}
/-- Definitional equality for `etaZero`. -/
lemma etaZero_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    etaZero μ = μ.restrict {p | p.1 ∈ Metric.laguerreCell μ.support p} := by rfl

/-- `etaZero μ` is dominated by `μ`. -/
lemma etaZero_le {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : etaZero μ ≤ μ := by
  rw [etaZero_def]; exact Measure.restrict_le_self

/-- Expected number of observed self-included generators in `W × (0, ∞)`. -/
def expectedSelfInclusionCount {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (W : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ ω, ((etaZero (N ω)) (W ×ˢ Set.Ioi 0)).toReal ∂P
/-- Definitional equality for `expectedSelfInclusionCount`. -/
lemma expectedSelfInclusionCount_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (W : Set (EuclideanSpace ℝ (Fin d))) :
    expectedSelfInclusionCount P N W = ∫ ω, ((etaZero (N ω)) (W ×ˢ Set.Ioi 0)).toReal ∂P := by rfl

/-- Exact `ℝ≥0∞` expectation formula for observed self-included generators in `W × (0, ∞)`. -/
theorem expectedSelfInclusionCount_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : MeasurableSet W) :
    ∫⁻ ω, (etaZero (N ω)) (W ×ˢ Set.Ioi 0) ∂P =
      volume W * ∫⁻ h in Set.Ioi (0 : ℝ), radialPhi d Fmeas h 0 ∂Fmeas := by
  let E := EuclideanSpace ℝ (Fin d) × ℝ
  have := isFiniteMeasureOnCompacts_volume_prod (d := d) Fmeas
  have hself : MeasurableSet {q : E × Measure E | q.1.1 ∈ Metric.laguerreCell q.2.support q.1} :=
    (measurableSet_mem_laguerreCell_support d).preimage
      (measurable_snd.prodMk (measurable_fst.prodMk (measurable_fst.comp measurable_fst)))
  let S : Set (E × Measure E) :=
    {q | q.1 ∈ W ×ˢ Set.Ioi (0 : ℝ) ∧ q.1.1 ∈ Metric.laguerreCell q.2.support q.1}
  have hS : MeasurableSet S := ((hW.prod measurableSet_Ioi).preimage measurable_fst).inter hself
  let g : E × Measure E → ℝ≥0∞ := S.indicator 1
  have hrepr (ω : Ω) : (etaZero (N ω)) (W ×ˢ Set.Ioi 0) = ∫⁻ p, g (p, N ω) ∂(N ω) := by
    have hslice : MeasurableSet {p : E | p.1 ∈ Metric.laguerreCell (N ω).support p} :=
      hself.preimage (measurable_id.prodMk measurable_const)
    rw [etaZero_def, Measure.restrict_apply (hW.prod measurableSet_Ioi),
      ← lintegral_indicator_one ((hW.prod measurableSet_Ioi).inter hslice)]
    refine lintegral_congr fun p ↦ ?_; dsimp only [g]
    by_cases hp : p ∈ W ×ˢ Set.Ioi (0 : ℝ) ∧ p.1 ∈ Metric.laguerreCell (N ω).support p
    · rw [indicator_of_mem (show p ∈ (W ×ˢ Set.Ioi 0) ∩ _ from hp),
        indicator_of_mem (show (p, N ω) ∈ S from hp)]; rfl
    · rw [indicator_of_notMem (show p ∉ (W ×ˢ Set.Ioi 0) ∩ _ from hp),
        indicator_of_notMem (show (p, N ω) ∉ S from hp)]
  have hinner (p : E) : ∫⁻ ω, g (p, N ω + Measure.dirac p) ∂P =
      (W ×ˢ Set.Ioi (0 : ℝ)).indicator (fun q ↦ radialPhi d Fmeas q.2 0) p := by
    by_cases hp : p ∈ W ×ˢ Set.Ioi (0 : ℝ)
    · rw [indicator_of_mem hp]
      let Eω : Set Ω := {ω | p.1 ∈ Metric.laguerreCell (N ω).support p}
      have heq : ∀ ω, g (p, N ω + Measure.dirac p) = Eω.indicator (1 : Ω → ℝ≥0∞) ω := fun ω ↦ by
        have hcell : Metric.laguerreCell (N ω + Measure.dirac p).support p =
            Metric.laguerreCell (N ω).support p := by
          rw [laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self]
        dsimp only [g]; by_cases hmem : ω ∈ Eω
        · rw [indicator_of_mem (show (p, N ω + Measure.dirac p) ∈ S from ⟨hp, by rwa [hcell]⟩),
            indicator_of_mem hmem]; rfl
        · rw [indicator_of_notMem (show (p, N ω + Measure.dirac p) ∉ S from fun h ↦ hmem
            (by change p.1 ∈ Metric.laguerreCell (N ω).support p; rw [← hcell]; exact h.2)),
            indicator_of_notMem hmem]
      rw [lintegral_congr heq, lintegral_indicator_one (show MeasurableSet Eω from
        hself.preimage (measurable_const.prodMk hN.measurable))]
      have hincl := ennreal_point_inclusion_probability hF0 hN p.1 0 p.2
      simp only [add_zero, norm_zero] at hincl; rw [hincl, radialPhi_def, kernInt_def]
    · rw [indicator_of_notMem hp, lintegral_congr fun ω ↦ indicator_of_notMem
        (show (p, N ω + Measure.dirac p) ∉ S from fun h ↦ hp h.1) _, lintegral_zero]
  simp_rw [hrepr]
  rw [hN.lintegral_mecke (measurable_one.indicator hS), lintegral_congr hinner,
    lintegral_indicator (hW.prod measurableSet_Ioi), ← Measure.prod_restrict,
    lintegral_prod _ (measurable_radialPhi_of d Fmeas measurable_snd measurable_const).aemeasurable]
  dsimp only; rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- Restriction of `f_0(μ)` to generators whose Laguerre cells lie entirely inside `W`. -/
def interiorCellMeasure {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (μ.map (f0 lam0 c0)).restrict {p | Metric.laguerreCell (μ.map (f0 lam0 c0)).support p ⊆ W}
/-- Definitional equality for `interiorCellMeasure`. -/
lemma interiorCellMeasure_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    interiorCellMeasure W lam0 c0 μ = (μ.map (f0 lam0 c0)).restrict
      {p | Metric.laguerreCell (μ.map (f0 lam0 c0)).support p ⊆ W} := by rfl

/-- Edge-corrected weighted least-squares objective summing over cells contained in `W`. -/
def edgeCorrectedWlsObj {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (volume.real W)⁻¹ * ∫ p, cellVol (μ.map (f0 lam0 c0)) p *
    ‖lam • p.1 + c - cellCentroid (μ.map (f0 lam0 c0)) p‖ ^ 2 ∂(interiorCellMeasure W lam0 c0 μ)
/-- Definitional equality for `edgeCorrectedWlsObj`. -/
lemma edgeCorrectedWlsObj_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    edgeCorrectedWlsObj W lam0 c0 μ lam c = (volume.real W)⁻¹ *
      ∫ p in {p | Metric.laguerreCell (μ.map (f0 lam0 c0)).support p ⊆ W},
        cellVol (μ.map (f0 lam0 c0)) p *
          ‖lam • p.1 + c - cellCentroid (μ.map (f0 lam0 c0)) p‖ ^ 2 ∂(μ.map (f0 lam0 c0)) := by rfl

/-- Change-of-variables identity rewriting `edgeCorrectedWlsObj` as an integral over `μ`. -/
theorem edgeCorrectedWlsObj_eq_orig {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    edgeCorrectedWlsObj W lam0 c0 μ lam c = (volume.real W)⁻¹ *
      ∫ p in {p | Metric.laguerreCell μ.support p ⊆ W},
        cellVol μ p * ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - cellCentroid μ p‖ ^ 2 ∂μ := by
  rw [edgeCorrectedWlsObj_def]; let E := EuclideanSpace ℝ (Fin d) × ℝ
  let e : E ≃ᵐ E :=
    { toFun := f0 lam0 c0
      invFun := fun q ↦ ((fInv lam0 c0 q).1, (fInv lam0 c0 q).2 - (1 + lam0⁻¹) * ‖c0‖ ^ 2)
      left_inv := fun p ↦ by dsimp only; rw [fInv_f0_eq hlam0.ne']; ext <;> simp
      right_inv := fun q ↦ by
        dsimp only
        rw [show ((fInv lam0 c0 q).1, (fInv lam0 c0 q).2 - (1 + lam0⁻¹) * ‖c0‖ ^ 2) =
            Metric.laguerreTransform lam0 c0 (-((1 + lam0⁻¹) * ‖c0‖ ^ 2)) q by
          simp [fInv_apply, Metric.laguerreTransform_apply, sub_eq_add_neg], f0_def]
        have hcomp := Metric.laguerreTransform_comp lam0⁻¹ lam0 (-(lam0⁻¹ • c0)) c0 0
          (-((1 + lam0⁻¹) * ‖c0‖ ^ 2)) q
        rw [inv_mul_cancel₀ hlam0.ne'] at hcomp
        rw [hcomp, Metric.laguerreTransform_apply, add_neg_cancel]
        refine Prod.ext (by simp) ?_
        simp only [one_mul, sub_self, zero_mul, sub_zero, mul_neg, mul_zero, inner_neg_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_right, add_zero]
        field_simp [hlam0.ne']; ring
      measurable_toFun := (continuous_f0 lam0 c0).measurable
      measurable_invFun := (measurable_fst.comp (continuous_fInv lam0 c0).measurable).prodMk
        ((measurable_snd.comp (continuous_fInv lam0 c0).measurable).sub measurable_const) }
  have he' : (e : E → E) = f0 lam0 c0 := rfl
  have hpre : e ⁻¹' {p | Metric.laguerreCell (μ.map e).support p ⊆ W} =
      {p | Metric.laguerreCell μ.support p ⊆ W} := by
    ext p; simp only [mem_preimage, mem_ofPred_eq, he', laguerreCell_support_map_f0 hlam0]; rfl
  have hf : (fun p ↦ cellVol (μ.map e) (e p) * ‖lam • (e p).1 + c - cellCentroid (μ.map e)
      (e p)‖ ^ 2) = fun p ↦ cellVol μ p *
        ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - cellCentroid μ p‖ ^ 2 := by
    ext1 p; rw [he', cellVol_map_f0 hlam0, cellCentroid_map_f0 hlam0, f0_apply]
  rw [show μ.map (f0 lam0 c0) = μ.map e from rfl, e.measurableEmbedding.setIntegral_map
    (fun p ↦ cellVol (μ.map e) p * ‖lam • p.1 + c - cellCentroid (μ.map e) p‖ ^ 2) _, hpre, hf]

/-- Weighted variance denominator for the edge-corrected WLS estimator. -/
def edgeCorrectedDenom {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
  let μ₀ := μ.map (f0 lam0 c0); let ν := interiorCellMeasure W lam0 c0 μ
  (∫ p, cellVol μ₀ p ∂ν) * (∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν) - ‖∫ p, cellVol μ₀ p • p.1 ∂ν‖ ^ 2
/-- Definitional equality for `edgeCorrectedDenom`. -/
lemma edgeCorrectedDenom_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    let μ₀ := μ.map (f0 lam0 c0); let ν := interiorCellMeasure W lam0 c0 μ
    edgeCorrectedDenom W lam0 c0 μ = (∫ p, cellVol μ₀ p ∂ν) *
      (∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν) - ‖∫ p, cellVol μ₀ p • p.1 ∂ν‖ ^ 2 := by rfl

/-- Closed-form edge-corrected WLS scale estimator `\bar{λ}_n`. -/
def barLambda {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
  let μ₀ := μ.map (f0 lam0 c0); let ν := interiorCellMeasure W lam0 c0 μ
  ((∫ p, cellVol μ₀ p ∂ν) * (∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p, p.1⟫ ∂ν) -
    ⟪∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν, ∫ p, cellVol μ₀ p • p.1 ∂ν⟫) /
    edgeCorrectedDenom W lam0 c0 μ
/-- Definitional equality for `barLambda`. -/
lemma barLambda_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    let μ₀ := μ.map (f0 lam0 c0); let ν := interiorCellMeasure W lam0 c0 μ
    barLambda W lam0 c0 μ = ((∫ p, cellVol μ₀ p ∂ν) *
      (∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p, p.1⟫ ∂ν) -
      ⟪∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν, ∫ p, cellVol μ₀ p • p.1 ∂ν⟫) /
      edgeCorrectedDenom W lam0 c0 μ := by rfl

/-- Closed-form edge-corrected WLS shift estimator `\bar{c}_n`. -/
def barC {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    EuclideanSpace ℝ (Fin d) :=
  let μ₀ := μ.map (f0 lam0 c0); let ν := interiorCellMeasure W lam0 c0 μ
  let V := ∫ p, cellVol μ₀ p ∂ν
  V⁻¹ • (∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν) -
    barLambda W lam0 c0 μ • (V⁻¹ • ∫ p, cellVol μ₀ p • p.1 ∂ν)
/-- Definitional equality for `barC`. -/
lemma barC_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    let μ₀ := μ.map (f0 lam0 c0); let ν := interiorCellMeasure W lam0 c0 μ
    let V := ∫ p, cellVol μ₀ p ∂ν
    barC W lam0 c0 μ = V⁻¹ • (∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν) -
      barLambda W lam0 c0 μ • (V⁻¹ • ∫ p, cellVol μ₀ p • p.1 ∂ν) := by rfl

private lemma integral_wls_quad {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hv0 : ∀ p, 0 ≤ v p) (hvm : Measurable v) (hum : Measurable u) (hv : Integrable v ν)
    (hx2 : Integrable (fun p ↦ v p * ‖p.1‖ ^ 2) ν) (hu2 : Integrable (fun p ↦ v p * ‖u p‖ ^ 2) ν)
    (l : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p ↦ v p * ‖l • p.1 + a - u p‖ ^ 2) ν ∧
      ∫ p, v p * ‖l • p.1 + a - u p‖ ^ 2 ∂ν =
        l ^ 2 * (∫ p, v p * ‖p.1‖ ^ 2 ∂ν) + (∫ p, v p ∂ν) * ‖a‖ ^ 2 + (∫ p, v p * ‖u p‖ ^ 2 ∂ν) +
          2 * l * ⟪∫ p, v p • p.1 ∂ν, a⟫ - 2 * l * (∫ p, v p * ⟪u p, p.1⟫ ∂ν) -
          2 * ⟪∫ p, v p • u p ∂ν, a⟫ := by
  have hlin (w : _ → EuclideanSpace ℝ (Fin d)) (hwm : Measurable w)
      (hw2 : Integrable (fun p ↦ v p * ‖w p‖ ^ 2) ν) :
      Integrable (fun p ↦ v p * ⟪w p, a⟫) ν ∧ ∫ p, v p * ⟪w p, a⟫ ∂ν = ⟪∫ p, v p • w p ∂ν, a⟫ := by
    have hw : Integrable (fun p ↦ v p • w p) ν :=
      (hv.add hw2).mono' (hvm.smul hwm).aestronglyMeasurable (.of_forall fun p ↦ by
        dsimp only [Pi.add_apply]; rw [norm_smul, Real.norm_of_nonneg (hv0 p)]
        nlinarith [hv0 p, sq_nonneg (‖w p‖ - 1)])
    rw [show (fun p ↦ v p * ⟪w p, a⟫) = fun p ↦ (innerSL ℝ a) (v p • w p) by
      ext1 p; rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]]
    exact ⟨(innerSL ℝ a).integrable_comp hw,
      by rw [ContinuousLinearMap.integral_comp_comm _ hw, innerSL_apply_apply, real_inner_comm]⟩
  obtain ⟨hxa, h_xa⟩ := hlin Prod.fst measurable_fst hx2; obtain ⟨hua, h_ua⟩ := hlin u hum hu2
  have hux : Integrable (fun p ↦ v p * ⟪u p, p.1⟫) ν := (hu2.add hx2).mono'
    (hvm.mul (continuous_inner.measurable.comp (hum.prodMk measurable_fst))).aestronglyMeasurable
    (.of_forall fun p ↦ by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hv0 p)]
      nlinarith [hv0 p, abs_real_inner_le_norm (u p) p.1, sq_nonneg (‖u p‖ - ‖p.1‖)])
  let f1 p := l ^ 2 * (v p * ‖p.1‖ ^ 2); let f2 p := v p * ‖a‖ ^ 2; let f3 p := v p * ‖u p‖ ^ 2
  let f4 p := (2 * l) * (v p * ⟪p.1, a⟫); let f5 p := (2 * l) * (v p * ⟪u p, p.1⟫)
  let f6 p := 2 * (v p * ⟪u p, a⟫)
  have i1 := hx2.const_mul (l ^ 2); have i2 := hv.mul_const (‖a‖ ^ 2)
  have i4 := hxa.const_mul (2 * l); have i5 := hux.const_mul (2 * l); have i6 := hua.const_mul 2
  have hexp : (fun p ↦ v p * ‖l • p.1 + a - u p‖ ^ 2) = ((((f1 + f2) + f3) + f4) - f5) - f6 := by
    ext1 p; dsimp only [Pi.add_apply, Pi.sub_apply, f1, f2, f3, f4, f5, f6]
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (u p) p.1,
      real_inner_comm a (u p)]; ring
  have hadd {g1 g2 : _ → ℝ} (h1 : Integrable g1 ν) (h2 : Integrable g2 ν) :
      ∫ p, (g1 + g2) p ∂ν = ∫ p, g1 p ∂ν + ∫ p, g2 p ∂ν := integral_add h1 h2
  have hsub {g1 g2 : _ → ℝ} (h1 : Integrable g1 ν) (h2 : Integrable g2 ν) :
      ∫ p, (g1 - g2) p ∂ν = ∫ p, g1 p ∂ν - ∫ p, g2 p ∂ν := integral_sub h1 h2
  refine ⟨hexp ▸ ((((i1.add i2).add hu2).add i4).sub i5).sub i6, ?_⟩
  rw [hexp, hsub ((((i1.add i2).add hu2).add i4).sub i5) i6, hsub (((i1.add i2).add hu2).add i4) i5,
    hadd ((i1.add i2).add hu2) i4, hadd (i1.add i2) hu2, hadd i1 i2, integral_const_mul,
    integral_mul_const, integral_const_mul, integral_const_mul, integral_const_mul, h_xa, h_ua]

private lemma integral_wls_sub_eq {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hv0 : ∀ p, 0 ≤ v p) (hvm : Measurable v) (hum : Measurable u) (hv : Integrable v ν)
    (hx2 : Integrable (fun p ↦ v p * ‖p.1‖ ^ 2) ν) (hu2 : Integrable (fun p ↦ v p * ‖u p‖ ^ 2) ν)
    (hDpos : 0 < (∫ p, v p ∂ν) * (∫ p, v p * ‖p.1‖ ^ 2 ∂ν) - ‖∫ p, v p • p.1 ∂ν‖ ^ 2)
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    let V := ∫ p, v p ∂ν; let X := ∫ p, v p • p.1 ∂ν; let C := ∫ p, v p • u p ∂ν
    let D := V * (∫ p, v p * ‖p.1‖ ^ 2 ∂ν) - ‖X‖ ^ 2
    let lamBar := (V * (∫ p, v p * ⟪u p, p.1⟫ ∂ν) - ⟪C, X⟫) / D
    let cBar := V⁻¹ • C - lamBar • (V⁻¹ • X)
    (∫ p, v p * ‖lam • p.1 + c - u p‖ ^ 2 ∂ν) - (∫ p, v p * ‖lamBar • p.1 + cBar - u p‖ ^ 2 ∂ν) =
      (D / V) * (lam - lamBar) ^ 2 + V * ‖lam • (V⁻¹ • X) + c - V⁻¹ • C‖ ^ 2 := by
  intro V X C D lamBar cBar
  have hVpos : 0 < V := lt_of_le_of_ne (integral_nonneg hv0) fun h0 ↦ not_lt_of_ge (show D ≤ 0 by
    dsimp only [D]; rw [← h0, zero_mul, zero_sub]; exact neg_nonpos.mpr (sq_nonneg _)) hDpos
  have hquad (l : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
      ∫ p, v p * ‖l • p.1 + a - u p‖ ^ 2 ∂ν = l ^ 2 * (∫ p, v p * ‖p.1‖ ^ 2 ∂ν) + V * ‖a‖ ^ 2 +
        (∫ p, v p * ‖u p‖ ^ 2 ∂ν) + 2 * l * ⟪X, a⟫ - 2 * l * (∫ p, v p * ⟪u p, p.1⟫ ∂ν) -
        2 * ⟪C, a⟫ := (integral_wls_quad hv0 hvm hum hv hx2 hu2 l a).2
  have hsub : V * (∫ p, v p * ⟪u p, p.1⟫ ∂ν) = D * lamBar + ⟪C, X⟫ := by
    linarith [mul_div_cancel₀ (V * (∫ p, v p * ⟪u p, p.1⟫ ∂ν) - ⟪C, X⟫) hDpos.ne']
  rw [hquad lam c, hquad lamBar cBar]; dsimp only [cBar]
  simp only [norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_add_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm c C,
    real_inner_self_eq_norm_sq, mul_pow, sq_abs]
  rw [real_inner_comm C X]; field_simp [hVpos.ne']
  have hD : D = V * (∫ p, v p * ‖p.1‖ ^ 2 ∂ν) - ‖X‖ ^ 2 := rfl
  linear_combination -2 * (lam - lamBar) * hsub + (lam - lamBar) ^ 2 * hD

/-- Positivity of `edgeCorrectedDenom` when two generators with distinct locations in
`μ.map (f0 lam0 c0)` carry finite positive atom mass and have positive-volume cells in `W`. -/
theorem edgeCorrectedDenom_pos_of_two_generators {d : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hV : Integrable (fun p ↦ cellVol (μ.map (f0 lam0 c0)) p) (interiorCellMeasure W lam0 c0 μ))
    (hX2 : Integrable (fun p ↦ cellVol (μ.map (f0 lam0 c0)) p * ‖p.1‖ ^ 2)
      (interiorCellMeasure W lam0 c0 μ))
    {p₁ p₂ : EuclideanSpace ℝ (Fin d) × ℝ} (hne : p₁.1 ≠ p₂.1)
    (hp₁S : Metric.laguerreCell (μ.map (f0 lam0 c0)).support p₁ ⊆ W)
    (hp₂S : Metric.laguerreCell (μ.map (f0 lam0 c0)).support p₂ ⊆ W)
    (hμ₁_pos : 0 < (μ.map (f0 lam0 c0)) {p₁}) (hμ₁_fin : (μ.map (f0 lam0 c0)) {p₁} ≠ ∞)
    (hμ₂_pos : 0 < (μ.map (f0 lam0 c0)) {p₂}) (hμ₂_fin : (μ.map (f0 lam0 c0)) {p₂} ≠ ∞)
    (hv₁ : 0 < cellVol (μ.map (f0 lam0 c0)) p₁) (hv₂ : 0 < cellVol (μ.map (f0 lam0 c0)) p₂) :
    0 < edgeCorrectedDenom W lam0 c0 μ := by
  let μ₀ := μ.map (f0 lam0 c0); let ν := interiorCellMeasure W lam0 c0 μ
  let V := ∫ p, cellVol μ₀ p ∂ν; let X := ∫ p, cellVol μ₀ p • p.1 ∂ν; let μx := V⁻¹ • X
  have hsing (p : _ × ℝ) (hpS : Metric.laguerreCell μ₀.support p ⊆ W) (f : _ → ℝ) :
      ∫ q in ({p} : Set _), f q ∂ν = (μ₀ {p}).toReal * f p := by
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
      show ν {p} = μ₀ {p} by
        dsimp only [ν]
        rw [interiorCellMeasure_def, Measure.restrict_apply (measurableSet_singleton p)]
        congr 1; ext x; simp only [mem_inter_iff, mem_singleton_iff, and_iff_left_iff_imp]
        rintro rfl; exact hpS]
  have hVpos : 0 < V := lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos hμ₁_pos.ne' hμ₁_fin) hv₁) <| by
    rw [← hsing p₁ hp₁S]; exact setIntegral_le_integral hV (.of_forall fun p ↦ cellVol_nonneg μ₀ p)
  have hu0 : Integrable (fun p ↦ cellVol μ₀ p * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) ν := by
    simp only [norm_zero, zero_pow two_ne_zero, mul_zero]; exact integrable_zero _ _ _
  obtain ⟨hint_q, hval_q⟩ := integral_wls_quad (cellVol_nonneg μ₀)
    ((measurable_cellVol d).comp (measurable_const.prodMk measurable_id)) measurable_const
    hV hX2 hu0 1 (-μx)
  have hfun : (fun q ↦ cellVol μ₀ q * ‖(1 : ℝ) • q.1 + (-μx) - 0‖ ^ 2) =
      fun q ↦ cellVol μ₀ q * ‖q.1 - μx‖ ^ 2 := by ext1 q; rw [one_smul, sub_zero, ← sub_eq_add_neg]
  rw [hfun] at hint_q hval_q
  obtain ⟨p, hpS, hμp_pos, hμp_fin, hvp, hp_ne⟩ : ∃ p, Metric.laguerreCell μ₀.support p ⊆ W ∧
      0 < μ₀ {p} ∧ μ₀ {p} ≠ ∞ ∧ 0 < cellVol μ₀ p ∧ p.1 ≠ μx :=
    if h1 : p₁.1 = μx then ⟨p₂, hp₂S, hμ₂_pos, hμ₂_fin, hv₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    else ⟨p₁, hp₁S, hμ₁_pos, hμ₁_fin, hv₁, h1⟩
  have hpos_cent : 0 < ∫ q, cellVol μ₀ q * ‖q.1 - μx‖ ^ 2 ∂ν :=
    lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos hμp_pos.ne' hμp_fin)
      (mul_pos hvp (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne))))) <| by
      rw [← hsing p hpS (fun q ↦ cellVol μ₀ q * ‖q.1 - μx‖ ^ 2)]
      exact setIntegral_le_integral hint_q
        (.of_forall fun q ↦ mul_nonneg (cellVol_nonneg μ₀ q) (sq_nonneg _))
  have hcent : ∫ q, cellVol μ₀ q * ‖q.1 - μx‖ ^ 2 ∂ν = edgeCorrectedDenom W lam0 c0 μ / V := by
    rw [hval_q, edgeCorrectedDenom_def]; dsimp only [μx, V, X, ν, μ₀]
    simp only [one_pow, one_mul, norm_neg, norm_zero, zero_pow two_ne_zero, mul_zero,
      integral_zero, inner_zero_left, smul_zero, add_zero, sub_zero, inner_neg_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    field_simp [show (∫ p, cellVol (μ.map (f0 lam0 c0)) p ∂interiorCellMeasure W lam0 c0 μ) ≠ 0
      from hVpos.ne']; ring
  rw [hcent] at hpos_cent; exact (div_pos_iff_of_pos_right hVpos).mp hpos_cent

/-- `(barLambda, barC)` is the unique global minimizer of `edgeCorrectedWlsObj` under positive
window volume, positive denominator, and integrable interior cell moments. -/
theorem barLambda_barC_isMinOn {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWpos : 0 < volume.real W) (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hV : Integrable (fun p ↦ cellVol (μ.map (f0 lam0 c0)) p) (interiorCellMeasure W lam0 c0 μ))
    (hX2 : Integrable (fun p ↦ cellVol (μ.map (f0 lam0 c0)) p * ‖p.1‖ ^ 2)
      (interiorCellMeasure W lam0 c0 μ))
    (hC2 : Integrable (fun p ↦ cellVol (μ.map (f0 lam0 c0)) p *
      ‖cellCentroid (μ.map (f0 lam0 c0)) p‖ ^ 2) (interiorCellMeasure W lam0 c0 μ))
    (hDpos : 0 < edgeCorrectedDenom W lam0 c0 μ) :
    IsMinOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ edgeCorrectedWlsObj W lam0 c0 μ q.1 q.2)
        Set.univ (barLambda W lam0 c0 μ, barC W lam0 c0 μ) ∧
      ∀ lam c, edgeCorrectedWlsObj W lam0 c0 μ lam c =
          edgeCorrectedWlsObj W lam0 c0 μ (barLambda W lam0 c0 μ) (barC W lam0 c0 μ) →
        lam = barLambda W lam0 c0 μ ∧ c = barC W lam0 c0 μ := by
  let μ₀ := μ.map (f0 lam0 c0); let ν := interiorCellMeasure W lam0 c0 μ
  let V := ∫ p, cellVol μ₀ p ∂ν; let X := ∫ p, cellVol μ₀ p • p.1 ∂ν
  let C := ∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν
  have hDpos' : 0 < V * (∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν) - ‖X‖ ^ 2 := by
    simpa only [edgeCorrectedDenom_def] using hDpos
  have hVpos : 0 < V := lt_of_le_of_ne (integral_nonneg (cellVol_nonneg μ₀)) fun h0 ↦
    not_lt_of_ge (show V * (∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν) - ‖X‖ ^ 2 ≤ 0 by
      rw [← h0, zero_mul, zero_sub]; exact neg_nonpos.mpr (sq_nonneg _)) hDpos'
  have hdiff (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
      edgeCorrectedWlsObj W lam0 c0 μ lam c -
          edgeCorrectedWlsObj W lam0 c0 μ (barLambda W lam0 c0 μ) (barC W lam0 c0 μ) =
        (volume.real W)⁻¹ * ((edgeCorrectedDenom W lam0 c0 μ / V) *
          (lam - barLambda W lam0 c0 μ) ^ 2 + V * ‖lam • (V⁻¹ • X) + c - V⁻¹ • C‖ ^ 2) := by
    change (volume.real W)⁻¹ * (∫ p, cellVol μ₀ p * ‖lam • p.1 + c - cellCentroid μ₀ p‖ ^ 2 ∂ν) -
      (volume.real W)⁻¹ * (∫ p, cellVol μ₀ p *
        ‖barLambda W lam0 c0 μ • p.1 + barC W lam0 c0 μ - cellCentroid μ₀ p‖ ^ 2 ∂ν) = _
    rw [← mul_sub]; congr 1
    exact integral_wls_sub_eq (cellVol_nonneg μ₀)
      ((measurable_cellVol d).comp (measurable_const.prodMk measurable_id))
      ((measurable_cellCentroid d).comp (measurable_const.prodMk measurable_id))
      hV hX2 hC2 hDpos' lam c
  refine ⟨fun ⟨lam, c⟩ _ ↦ ?_, fun lam c heq ↦ ?_⟩
  · change edgeCorrectedWlsObj W lam0 c0 μ (barLambda W lam0 c0 μ) (barC W lam0 c0 μ) ≤ _
    linarith [hdiff lam c, mul_nonneg (inv_nonneg.mpr hWpos.le) (add_nonneg
      (mul_nonneg (div_nonneg hDpos.le hVpos.le) (sq_nonneg (lam - barLambda W lam0 c0 μ)))
      (mul_nonneg hVpos.le (sq_nonneg ‖lam • (V⁻¹ • X) + c - V⁻¹ • C‖)))]
  · have hzero := hdiff lam c; rw [heq, sub_self] at hzero
    have hsum0 := (mul_eq_zero.mp hzero.symm).resolve_left (inv_ne_zero hWpos.ne')
    have h1 : (edgeCorrectedDenom W lam0 c0 μ / V) * (lam - barLambda W lam0 c0 μ) ^ 2 = 0 := by
      linarith [mul_nonneg (div_nonneg hDpos.le hVpos.le) (sq_nonneg (lam - barLambda W lam0 c0 μ)),
        mul_nonneg hVpos.le (sq_nonneg ‖lam • (V⁻¹ • X) + c - V⁻¹ • C‖)]
    have hlam : lam = barLambda W lam0 c0 μ := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp h1).resolve_left (div_pos hDpos hVpos).ne'))
    have hvec : lam • (V⁻¹ • X) + c - V⁻¹ • C = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (show V * ‖lam • (V⁻¹ • X) + c - V⁻¹ • C‖ ^ 2 = 0 by linarith)).resolve_left
        hVpos.ne'))
    rw [hlam] at hvec
    exact ⟨hlam, by rw [barC_def]; exact eq_sub_of_add_eq' (sub_eq_zero.mp hvec)⟩

/-- Point process of extreme points `η^* = {(x, h) ∈ η : C((x, h), η) ≠ ∅}`. -/
def extremePoints {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  μ.restrict {p | (Metric.laguerreCell μ.support p).Nonempty}
/-- Definitional equality for `extremePoints`. -/
lemma extremePoints_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    extremePoints μ = μ.restrict {p | (Metric.laguerreCell μ.support p).Nonempty} := by rfl

/-- Reconstructed weighted generator process `f(f_0(η); \hat{λ}, \hat{c}) ∩ (W × (0, ∞))`. -/
def reconstructedPointProcess {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d)) (lamHat : ℝ) (cHat : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  ((μ.map (f0 lam0 c0)).map (fInv lamHat cHat)).restrict (W ×ˢ Set.Ioi 0)
/-- Definitional equality for `reconstructedPointProcess`. -/
lemma reconstructedPointProcess_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d)) (lamHat : ℝ) (cHat : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    reconstructedPointProcess W lam0 c0 lamHat cHat μ =
      ((μ.map (f0 lam0 c0)).map (fInv lamHat cHat)).restrict (W ×ˢ Set.Ioi 0) := by rfl

/-- Empirical self-inclusion intensity estimator `\bar{G}_n(z)` on `ηHat`. -/
def barGn {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (ηHat : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (z : ℝ) : ℝ :=
  (volume.real W)⁻¹ * (etaZero ηHat).real (W ×ˢ Set.Ioc 0 z)
/-- Definitional equality for `barGn`. -/
lemma barGn_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (ηHat : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (z : ℝ) :
    barGn W ηHat z = (volume.real W)⁻¹ * (etaZero ηHat).real (W ×ˢ Set.Ioc 0 z) := by rfl

/-- Nonnegativity of `barGn`. -/
lemma barGn_nonneg {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (ηHat : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (z : ℝ) : 0 ≤ barGn W ηHat z := by
  rw [barGn_def]; exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) measureReal_nonneg

/-- `barGn` vanishes for nonpositive arguments `z ≤ 0`. -/
lemma barGn_of_nonpos {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (ηHat : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) {z : ℝ} (hz : z ≤ 0) :
    barGn W ηHat z = 0 := by
  rw [barGn_def, Set.Ioc_eq_empty_of_le hz, Set.prod_empty, measureReal_empty, mul_zero]

/-- Monotonicity of `barGn` when `ηHat (W × (0, z])` is finite for every `z : ℝ`. -/
lemma barGn_monotone {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (ηHat : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hfin : ∀ z : ℝ, ηHat (W ×ˢ Set.Ioc 0 z) ≠ ∞) : Monotone (barGn W ηHat) := by
  intro a b hab; rw [barGn_def, barGn_def]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.prod_mono Subset.rfl
    (Set.Ioc_subset_Ioc_right hab)) ((etaZero_le ηHat _).trans_lt
    (lt_top_iff_ne_top.mpr (hfin b))).ne) (inv_nonneg.mpr measureReal_nonneg)

/-- Recursive sequence of jump values `\bar{F}_n^0(\hat{h}_i)` via `Nat.rec`. -/
def barFnZeroSeq (d : ℕ) (h : ℕ → ℝ) (g : ℝ → ℝ) (i : ℕ) : ℝ :=
  (Nat.rec (motive := fun _ ↦ ℕ → ℝ) (fun _ ↦ 0)
    (fun k prev j ↦ if j = k + 1 then prev k + (g (h (k + 1)) - g (h k)) *
      Real.exp (unitBallVol d * ∑ l ∈ Finset.Icc 1 k,
        (h (k + 1) - h l) ^ ((d : ℝ) / 2) * (prev l - prev (l - 1))) else prev j) i) i
/-- Definitional equality for `barFnZeroSeq`. -/
lemma barFnZeroSeq_def (d : ℕ) (h : ℕ → ℝ) (g : ℝ → ℝ) (i : ℕ) :
    barFnZeroSeq d h g i = (Nat.rec (motive := fun _ ↦ ℕ → ℝ) (fun _ ↦ 0)
      (fun k prev j ↦ if j = k + 1 then prev k + (g (h (k + 1)) - g (h k)) *
        Real.exp (unitBallVol d * ∑ l ∈ Finset.Icc 1 k,
          (h (k + 1) - h l) ^ ((d : ℝ) / 2) * (prev l - prev (l - 1))) else prev j) i) i := by rfl

private def barFnZeroTable (d : ℕ) (h : ℕ → ℝ) (g : ℝ → ℝ) : ℕ → ℕ → ℝ :=
  Nat.rec (fun _ ↦ 0) fun k prev j ↦ if j = k + 1 then prev k + (g (h (k + 1)) - g (h k)) *
    Real.exp (unitBallVol d * ∑ l ∈ Finset.Icc 1 k,
      (h (k + 1) - h l) ^ ((d : ℝ) / 2) * (prev l - prev (l - 1))) else prev j

private lemma barFnZeroTable_stable (d : ℕ) (h : ℕ → ℝ) (g : ℝ → ℝ) :
    ∀ n j, j ≤ n → barFnZeroTable d h g n j = barFnZeroTable d h g j j
  | 0, j, hj => by obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; rfl
  | n + 1, j, hj => by
      rcases eq_or_lt_of_le hj with rfl | hlt
      · rfl
      · exact (ite_eq_right_iff.mpr fun heq ↦ absurd heq (Nat.ne_of_lt hlt)).trans
          (barFnZeroTable_stable d h g n j (Nat.lt_succ_iff.mp hlt))

/-- Base value `\bar{F}_n^0(\hat{h}_0) = 0`. -/
lemma barFnZeroSeq_zero (d : ℕ) (h : ℕ → ℝ) (g : ℝ → ℝ) : barFnZeroSeq d h g 0 = 0 := by rfl

/-- Recursive step formula for `\bar{F}_n^0(\hat{h}_{k+1})`. -/
lemma barFnZeroSeq_succ (d : ℕ) (h : ℕ → ℝ) (g : ℝ → ℝ) (k : ℕ) :
    barFnZeroSeq d h g (k + 1) = barFnZeroSeq d h g k + (g (h (k + 1)) - g (h k)) *
      Real.exp (unitBallVol d * ∑ j ∈ Finset.Icc 1 k, (h (k + 1) - h j) ^ ((d : ℝ) / 2) *
        (barFnZeroSeq d h g j - barFnZeroSeq d h g (j - 1))) := by
  change (if k + 1 = k + 1 then _ else _) = _
  rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]; congr 1; congr 2; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  change _ * (barFnZeroTable d h g k j - barFnZeroTable d h g k (j - 1)) = _
  rw [barFnZeroTable_stable d h g k j hjk,
    barFnZeroTable_stable d h g k (j - 1) ((Nat.sub_le j 1).trans hjk)]; rfl

private lemma barFnZeroSeq_mono_upto {d m : ℕ} {h : ℕ → ℝ} {g : ℝ → ℝ}
    (hh : ∀ i j, i ≤ j → j ≤ m → h i ≤ h j) (hg : Monotone g) :
    ∀ {i j}, i ≤ j → j ≤ m → barFnZeroSeq d h g i ≤ barFnZeroSeq d h g j := by
  intro i j hij hjm; induction j with
  | zero => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij; exact le_rfl
  | succ k ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · refine (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hjm)).trans ?_
        rw [barFnZeroSeq_succ]
        exact le_add_of_nonneg_right
          (mul_nonneg (sub_nonneg.mpr (hg (hh k (k + 1) (Nat.le_succ k) hjm))) (Real.exp_pos _).le)

/-- Monotonicity of `barFnZeroSeq d h g` when `h` and `g` are monotone. -/
theorem barFnZeroSeq_mono {d : ℕ} {h : ℕ → ℝ} {g : ℝ → ℝ}
    (hh : Monotone h) (hg : Monotone g) : Monotone (barFnZeroSeq d h g) :=
  fun _ j hij ↦ barFnZeroSeq_mono_upto (m := j) (fun _ _ hab _ ↦ hh hab) hg hij le_rfl

/-- Nonnegativity of `barFnZeroSeq d h g i` when `h` is monotone on `{0, ..., i}` and `g` is
monotone. -/
theorem barFnZeroSeq_nonneg {d : ℕ} {h : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : Monotone g) {i : ℕ} (hh : ∀ a b, a ≤ b → b ≤ i → h a ≤ h b) :
    0 ≤ barFnZeroSeq d h g i := by
  rw [← barFnZeroSeq_zero d h g]; exact barFnZeroSeq_mono_upto hh hg (Nat.zero_le i) le_rfl

/-- Piecewise-constant distribution estimator `\bar{F}_n^0` with jumps `h 1 ≤ ... ≤ h m`. -/
def barFnZero (d m : ℕ) (h : ℕ → ℝ) (g : ℝ → ℝ) (z : ℝ) : ℝ :=
  barFnZeroSeq d h g (((Finset.Icc 1 m).filter fun i ↦ h i ≤ z).sup id)
/-- Definitional equality for `barFnZero`. -/
lemma barFnZero_def (d m : ℕ) (h : ℕ → ℝ) (g : ℝ → ℝ) (z : ℝ) :
    barFnZero d m h g z =
      barFnZeroSeq d h g (((Finset.Icc 1 m).filter fun i ↦ h i ≤ z).sup id) := by rfl

/-- Monotonicity of `barFnZero d m h g` for monotone `h` on `{0, ..., m}` and monotone `g`. -/
theorem barFnZero_mono {d m : ℕ} {h : ℕ → ℝ} {g : ℝ → ℝ}
    (hh : ∀ i j, i ≤ j → j ≤ m → h i ≤ h j) (hg : Monotone g) : Monotone (barFnZero d m h g) := by
  intro z₁ z₂ hz; rw [barFnZero_def, barFnZero_def]
  exact barFnZeroSeq_mono_upto hh hg (Finset.sup_mono fun i hi ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.trans hz⟩)
    (Finset.sup_le fun i hi ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2)

/-- `barFnZero` agrees with `barFnZeroSeq` at every jump location `h k` (`1 ≤ k ≤ m`). -/
theorem barFnZero_apply_jump {d m : ℕ} {h : ℕ → ℝ} {g : ℝ → ℝ}
    (hh : ∀ i j, i ≤ j → j ≤ m → h i ≤ h j) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    barFnZero d m h g (h k) = barFnZeroSeq d h g k := by
  rw [barFnZero_def]
  let S := (Finset.Icc 1 m).filter fun i ↦ h i ≤ h k; let r := S.sup id
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkm⟩, le_rfl⟩
  have hrm : r ≤ m := Finset.sup_le fun i hi ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
  obtain ⟨r', hr'S, hr'eq⟩ := Finset.exists_mem_eq_sup S ⟨k, hkS⟩ id
  have hhr_le : h r ≤ h k := by rw [show r = r' from hr'eq]; exact (Finset.mem_filter.mp hr'S).2
  have hconst : ∀ j, k ≤ j → j ≤ r → barFnZeroSeq d h g j = barFnZeroSeq d h g k := fun j ↦ by
    induction j with
    | zero => omega
    | succ t ih =>
        intro hkj hjr; rcases eq_or_lt_of_le hkj with rfl | hlt
        · rfl
        · have hkt : k ≤ t := Nat.lt_succ_iff.mp hlt
          have hht : h t = h k := le_antisymm ((hh t r (Nat.le_of_succ_le hjr) hrm).trans hhr_le)
            (hh k t hkt ((Nat.le_of_succ_le hjr).trans hrm))
          have hht1 : h (t + 1) = h k := le_antisymm ((hh (t + 1) r hjr hrm).trans hhr_le)
            (hh k (t + 1) (hkt.trans (Nat.le_succ t)) (hjr.trans hrm))
          rw [barFnZeroSeq_succ, hht1, hht, sub_self, zero_mul, add_zero]
          exact ih hkt (Nat.le_of_succ_le hjr)
  exact hconst r (Finset.le_sup (f := id) hkS) le_rfl

end Papers.arxiv_2606_02065
end
