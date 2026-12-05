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

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2609_28336.Basic
public import Papers.arxiv_2609_28336.ConfidenceIntervals
public import Papers.arxiv_2609_28336.SampleStats

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2609_28336.Auxiliary
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Tail Evaluations and Extreme-Value Bounds (`Zmin`, `Zmax`)

This module proves the extreme-value concentration inequalities and Gaussian tail evaluations from
Appendices B, C, and H of Ma, Verchand, Gao, and Samworth (`arXiv:2609.28336v1`):

- `normalDist_real_Iic`, `normalDist_real_Ioi`, `normalDist_real_Iio`, `normalDist_Ioi_self`,
  `normalDist_Iio_self`.
- `realisableModel_Zmax_le_of_prob`, `realisableModel_Zmin_ge_of_prob`,
  `realisableModel_Zmax_le_theta`, and `realisableModel_Zmin_ge_theta`.
- `max_min_bounds` (`lemma:max-min`) and `max_min_2_bounds` (`lemma:max-min-2`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

section ExtremeValues

private lemma rStar_isReal_neg (z : RStar) : z.neg.isReal = z.isReal := by
  cases z <;> rfl

private lemma rStar_toReal_neg (z : RStar) : z.neg.toReal = -z.toReal := by
  cases z <;> simp

lemma normalDist_real_Iic (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    (normalDist θ σ).real (Set.Iic x) = 1 - gaussianQ ((x - θ) / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  have hnorm : normalDist θ σ = gaussianReal θ v := rfl
  rw [hnorm, ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one θ hv x]
  have hsq : Real.sqrt (v : ℝ) = σ := by
    change Real.sqrt (σ ^ 2) = σ
    exact Real.sqrt_sq hσ.le
  rw [hsq, gaussianQ_eq_one_sub_cdf]
  ring

lemma normalDist_real_Ioi (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    (normalDist θ σ).real (Set.Ioi x) = gaussianQ ((x - θ) / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  have hnorm : normalDist θ σ = gaussianReal θ v := rfl
  rw [hnorm, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf θ hv x]
  have hsq : Real.sqrt (v : ℝ) = σ := by
    change Real.sqrt (σ ^ 2) = σ
    exact Real.sqrt_sq hσ.le
  rw [hsq, show (θ - x) / σ = -((x - θ) / σ) by ring]
  exact (gaussianQ_eq_cdf_neg _).symm

lemma normalDist_real_Iio (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    (normalDist θ σ).real (Set.Iio x) = gaussianQ ((θ - x) / σ) := by
  have hmap : (normalDist θ σ).map (-·) = normalDist (-θ) σ := normalDist_map_neg θ σ
  have hpre : (-· : ℝ → ℝ) ⁻¹' Set.Ioi (-x) = Set.Iio x := by ext y; simp
  rw [← hpre, measureReal_def, ← Measure.map_apply measurable_neg measurableSet_Ioi, hmap,
    ← measureReal_def, normalDist_real_Ioi (-θ) hσ (-x)]
  congr 1; ring

lemma normalDist_Ioi_self (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (normalDist θ σ).real (Set.Ioi θ) = 1 / 2 := by
  rw [normalDist_real_Ioi θ hσ θ, sub_self, zero_div, gaussianQ_zero]

lemma normalDist_Iio_self (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (normalDist θ σ).real (Set.Iio θ) = 1 / 2 := by
  rw [normalDist_real_Iio θ hσ θ, sub_self, zero_div, gaussianQ_zero]

/-- For any distribution `P` with `P (Ioi a) ≥ q` (`q ≥ 0`), `1 ≤ n`, and
`M ∈ realisableModel P ε₁ ε₂` satisfying `δ / n ≤ (1 - ε₁ - ε₂) * q` (`0 ≤ δ`),
we have `P(Zmax ≤ a) ≤ exp(-δ)`. -/
lemma realisableModel_Zmax_le_of_prob {n : ℕ} (hn : 1 ≤ n) {P : Measure ℝ} [IsProbabilityMeasure P]
    {ε₁ ε₂ : ℝ} {M : Measure RStar} (hM : M ∈ realisableModel P ε₁ ε₂)
    {a q δ : ℝ} (hq : ENNReal.ofReal q ≤ P (Set.Ioi a)) (hq0 : 0 ≤ q)
    (hcond : δ / n ≤ (1 - ε₁ - ε₂) * q) :
    (Measure.pi fun _ : Fin n ↦ M) {z | Zmax z ≤ (a : EReal)} ≤ ENNReal.ofReal (Real.exp (-δ)) := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  have h1 : 0 ≤ ε₁ := hM.1
  have h2 : 0 ≤ ε₂ := hM.2.1
  have h12 : ε₁ + ε₂ ≤ 1 := hM.2.2.1
  have hbounds := (mem_realisableModel_iff_measure P h1 h2 h12).mp hM |>.2
  let S : Set RStar := (RStar.ofReal '' Set.Ioi a)ᶜ
  have hS_meas : MeasurableSet S :=
    (RStar.measurableEmbedding_ofReal.measurableSet_image.mpr measurableSet_Ioi).compl
  have hsub : {z : Fin n → RStar | Zmax z ≤ (a : EReal)} ⊆ Set.pi Set.univ fun _ : Fin n ↦ S := by
    intro z hz i _
    simp only [S, Set.mem_compl_iff, Set.mem_image, Set.mem_Ioi, not_exists, not_and]
    intro x hx hzx
    have hle := (Zmax_le_coe_iff z a).mp hz
    have him : i ∈ obsSet z := mem_obsSet.mpr (by rw [← hzx]; rfl)
    have hle_x := hle.2 i him
    rw [← hzx, RStar.toReal_ofReal] at hle_x
    linarith
  have hMS : M S ≤ ENNReal.ofReal (1 - (1 - ε₁ - ε₂) * q) := by
    have hMimg : ENNReal.ofReal ((1 - ε₁ - ε₂) * q) ≤ M (RStar.ofReal '' Set.Ioi a) := by
      calc
        ENNReal.ofReal ((1 - ε₁ - ε₂) * q)
          = ENNReal.ofReal (1 - ε₁ - ε₂) * ENNReal.ofReal q := ENNReal.ofReal_mul (by linarith)
        _ ≤ ENNReal.ofReal (1 - ε₁ - ε₂) * P (Set.Ioi a) := by gcongr
        _ ≤ M (RStar.ofReal '' Set.Ioi a) := (hbounds (Set.Ioi a) measurableSet_Ioi).1
    have hcompl : M S = 1 - M (RStar.ofReal '' Set.Ioi a) :=
      prob_compl_eq_one_sub (μ := M)
        (RStar.measurableEmbedding_ofReal.measurableSet_image.mpr measurableSet_Ioi)
    rw [hcompl, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (mul_nonneg (by linarith) hq0)]
    exact tsub_le_tsub_left hMimg (ENNReal.ofReal 1)
  have hS_exp : 1 - (1 - ε₁ - ε₂) * q ≤ Real.exp (-δ / n) := by
    have h1_le : 1 - (1 - ε₁ - ε₂) * q ≤ 1 - δ / n := by linarith
    have hexp := Real.add_one_le_exp (-δ / n)
    have hnd : -δ / (n : ℝ) = -(δ / n) := by ring
    linarith
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    (Measure.pi fun _ : Fin n ↦ M) {z | Zmax z ≤ (a : EReal)}
      ≤ (Measure.pi fun _ : Fin n ↦ M) (Set.pi Set.univ fun _ : Fin n ↦ S) := measure_mono hsub
    _ = (M S) ^ n := by
        rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (ENNReal.ofReal (Real.exp (-δ / n))) ^ n := by
        exact pow_le_pow_left' (hMS.trans (ENNReal.ofReal_le_ofReal hS_exp)) n
    _ = ENNReal.ofReal (Real.exp (-δ)) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2
        field_simp [hn_pos]

/-- Symmetric lower bound for `Zmin`: for any distribution `P` with `P (Iio a) ≥ q` (`q ≥ 0`),
`1 ≤ n`, and `M ∈ realisableModel P ε₁ ε₂` satisfying `δ / n ≤ (1 - ε₁ - ε₂) * q`,
we have `P(a ≤ Zmin) ≤ exp(-δ)`. -/
lemma realisableModel_Zmin_ge_of_prob {n : ℕ} (hn : 1 ≤ n) {P : Measure ℝ} [IsProbabilityMeasure P]
    {ε₁ ε₂ : ℝ} {M : Measure RStar} (hM : M ∈ realisableModel P ε₁ ε₂)
    {a q δ : ℝ} (hq : ENNReal.ofReal q ≤ P (Set.Iio a)) (hq0 : 0 ≤ q)
    (hcond : δ / n ≤ (1 - ε₁ - ε₂) * q) :
    (Measure.pi fun _ : Fin n ↦ M) {z | (a : EReal) ≤ Zmin z} ≤ ENNReal.ofReal (Real.exp (-δ)) := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  let negVec : (Fin n → RStar) → (Fin n → RStar) := fun z i ↦ RStar.neg (z i)
  have hneg_meas : Measurable negVec :=
    measurable_pi_iff.mpr fun i ↦ RStar.measurable_neg.comp (measurable_pi_apply i)
  have hmap_pi : (Measure.pi fun _ : Fin n ↦ M).map negVec =
      Measure.pi fun _ : Fin n ↦ M.map RStar.neg := by
    dsimp [negVec]
    exact Measure.pi_map_pi (μ := fun _ : Fin n ↦ M) (f := fun _ ↦ RStar.neg)
      (fun _ ↦ RStar.measurable_neg.aemeasurable)
  have hMneg : M.map RStar.neg ∈ realisableModel (P.map (-·)) ε₁ ε₂ := realisableModel_map_neg hM
  have hqneg : ENNReal.ofReal q ≤ (P.map (-·)) (Set.Ioi (-a)) := by
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    have hpre : (-· : ℝ → ℝ) ⁻¹' Set.Ioi (-a) = Set.Iio a := by ext y; simp
    rwa [hpre]
  have hZ_sub : {z : Fin n → RStar | (a : EReal) ≤ Zmin z} ⊆
      negVec ⁻¹' {w : Fin n → RStar | Zmax w ≤ ((-a : ℝ) : EReal)} := by
    intro z hz
    change (a : EReal) ≤ Zmin z at hz
    change Zmax (negVec z) ≤ ((-a : ℝ) : EReal)
    rw [Zmax_le_coe_iff]
    rw [coe_le_Zmin_iff] at hz
    rcases hz with ⟨hobs, hmin⟩
    have hobs_neg : (obsSet (negVec z)).Nonempty := by
      rcases hobs with ⟨i, hi⟩
      refine ⟨i, mem_obsSet.mpr ?_⟩
      simpa [negVec, rStar_isReal_neg] using mem_obsSet.mp hi
    refine ⟨hobs_neg, fun i hi ↦ ?_⟩
    have hi0 : i ∈ obsSet z := by
      rw [mem_obsSet] at hi ⊢
      simpa [negVec, rStar_isReal_neg] using hi
    have hneg_val : (negVec z i).toReal = -(z i).toReal := rStar_toReal_neg (z i)
    linarith [hmin i hi0]
  have hmeas_set : MeasurableSet {w : Fin n → RStar | Zmax w ≤ ((-a : ℝ) : EReal)} :=
    measurable_Zmax measurableSet_Iic
  have : IsProbabilityMeasure (P.map (-·)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  calc
    (Measure.pi fun _ : Fin n ↦ M) {z | (a : EReal) ≤ Zmin z}
      ≤ (Measure.pi fun _ : Fin n ↦ M)
          (negVec ⁻¹' {w | Zmax w ≤ ((-a : ℝ) : EReal)}) := measure_mono hZ_sub
    _ = ((Measure.pi fun _ : Fin n ↦ M).map negVec)
          {w | Zmax w ≤ ((-a : ℝ) : EReal)} := (Measure.map_apply hneg_meas hmeas_set).symm
    _ = (Measure.pi fun _ : Fin n ↦ M.map RStar.neg)
          {w | Zmax w ≤ ((-a : ℝ) : EReal)} := by rw [hmap_pi]
    _ ≤ ENNReal.ofReal (Real.exp (-δ)) :=
        realisableModel_Zmax_le_of_prob hn hMneg hqneg hq0 hcond

/-- Bound `P(Zmax ≤ θ) ≤ α / 4` (Eq. `eq:Zmax<theta` / `eq:Zmax<theta-2`) whenever `1 ≤ n`,
`α ∈ (0, 1]`, `1 - ε₁ - ε₂ ≥ 4 * logb 2 (8 / α) / n`, and `P (Ioi θ) ≥ 1 / 2`. -/
lemma realisableModel_Zmax_le_theta {n : ℕ} (hn : 1 ≤ n) {P : Measure ℝ} [IsProbabilityMeasure P]
    {θ α ε₁ ε₂ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {M : Measure RStar} (hM : M ∈ realisableModel P ε₁ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
    (hP_half : ENNReal.ofReal (1 / 2) ≤ P (Set.Ioi θ)) :
    (Measure.pi fun _ : Fin n ↦ M) {z | Zmax z ≤ (θ : EReal)} ≤ ENNReal.ofReal (α / 4) := by
  have hlog_ge : 2 * Real.log (4 / α) ≤ 2 * Real.logb 2 (8 / α) := by
    have h8_gt : (1 : ℝ) < 8 / α := by
      rw [one_lt_div hα0]; linarith
    have hlog_pos : 0 < Real.log (8 / α) := Real.log_pos h8_gt
    have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hle1 : Real.log (4 / α) ≤ Real.log (8 / α) :=
      Real.log_le_log (by positivity) (by gcongr; norm_num)
    have hle2 : Real.log (8 / α) ≤ Real.logb 2 (8 / α) := by
      rw [Real.logb]
      exact (le_div_iff₀ hlog2_pos).mpr (by nlinarith)
    linarith
  have hcond : Real.log (4 / α) / n ≤ (1 - ε₁ - ε₂) * (1 / 2) := by
    have hn0 : (0 : ℝ) < n := by positivity
    have h2 : 4 * Real.logb 2 (8 / α) / n ≤ 1 - ε₁ - ε₂ := by linarith
    have hlogb_nn : 0 ≤ Real.logb 2 (8 / α) :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        (by rw [le_div_iff₀ hα0]; linarith : (1 : ℝ) ≤ 8 / α)
    have h3 : 2 * Real.log (4 / α) / n ≤ 1 - ε₁ - ε₂ := by
      have hdiv1 : 2 * Real.log (4 / α) / n ≤ 2 * Real.logb 2 (8 / α) / n :=
        div_le_div_of_nonneg_right hlog_ge hn0.le
      have hdiv2 : 2 * Real.logb 2 (8 / α) / n ≤ 4 * Real.logb 2 (8 / α) / n :=
        div_le_div_of_nonneg_right (by linarith) hn0.le
      linarith
    linarith [show (2 * Real.log (4 / α) / n) * (1 / 2) = Real.log (4 / α) / n by ring]
  have hres := realisableModel_Zmax_le_of_prob hn hM hP_half (by norm_num) hcond
  have hexp : Real.exp (-Real.log (4 / α)) = α / 4 := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  rwa [hexp] at hres

/-- Symmetric lower bound `P(θ ≤ Zmin) ≤ α / 4` whenever `1 ≤ n`, `α ∈ (0, 1]`,
`1 - ε₁ - ε₂ ≥ 4 * logb 2 (8 / α) / n`, and `P (Iio θ) ≥ 1 / 2`. -/
lemma realisableModel_Zmin_ge_theta {n : ℕ} (hn : 1 ≤ n) {P : Measure ℝ} [IsProbabilityMeasure P]
    {θ α ε₁ ε₂ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {M : Measure RStar} (hM : M ∈ realisableModel P ε₁ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
    (hP_half : ENNReal.ofReal (1 / 2) ≤ P (Set.Iio θ)) :
    (Measure.pi fun _ : Fin n ↦ M) {z | (θ : EReal) ≤ Zmin z} ≤ ENNReal.ofReal (α / 4) := by
  have hlog_ge : 2 * Real.log (4 / α) ≤ 2 * Real.logb 2 (8 / α) := by
    have h8_gt : (1 : ℝ) < 8 / α := by rw [one_lt_div hα0]; linarith
    have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hle1 : Real.log (4 / α) ≤ Real.log (8 / α) :=
      Real.log_le_log (by positivity) (by gcongr; norm_num)
    have hle2 : Real.log (8 / α) ≤ Real.logb 2 (8 / α) := by
      rw [Real.logb]
      exact (le_div_iff₀ hlog2_pos).mpr (by nlinarith [Real.log_pos h8_gt])
    linarith
  have hcond : Real.log (4 / α) / n ≤ (1 - ε₁ - ε₂) * (1 / 2) := by
    have hn0 : (0 : ℝ) < n := by positivity
    have h2 : 4 * Real.logb 2 (8 / α) / n ≤ 1 - ε₁ - ε₂ := by linarith
    have hlogb_nn : 0 ≤ Real.logb 2 (8 / α) :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        (by rw [le_div_iff₀ hα0]; linarith : (1 : ℝ) ≤ 8 / α)
    have h3 : 2 * Real.log (4 / α) / n ≤ 1 - ε₁ - ε₂ := by
      have hdiv1 : 2 * Real.log (4 / α) / n ≤ 2 * Real.logb 2 (8 / α) / n :=
        div_le_div_of_nonneg_right hlog_ge hn0.le
      have hdiv2 : 2 * Real.logb 2 (8 / α) / n ≤ 4 * Real.logb 2 (8 / α) / n :=
        div_le_div_of_nonneg_right (by linarith) hn0.le
      linarith
    linarith [show (2 * Real.log (4 / α) / n) * (1 / 2) = Real.log (4 / α) / n by ring]
  have hres := realisableModel_Zmin_ge_of_prob hn hM hP_half (by norm_num) hcond
  have hexp : Real.exp (-Real.log (4 / α)) = α / 4 := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  rwa [hexp] at hres

private lemma realisableModel_Zmax_gt_bound {n : ℕ} (hn : 1 ≤ n)
    {θ σ α ε₁ ε₂ c₁ c₂ : ℝ} (hσ : 0 < σ) (hα0 : 0 < α)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - Real.log c₁ / n) (hc1 : 1 < c₁)
    (hc2_gt1 : 1 ≤ c₂ * n * (1 - ε₁) / α)
    (hc1_eq : c₁⁻¹ ≤ α / 8)
    (hc2_eq : α / (2 * c₂) ≤ α / 8) :
    (Measure.pi fun _ : Fin n ↦ M)
        {z | ((θ + σ * Real.sqrt (2 * Real.log (c₂ * n * (1 - ε₁) / α)) : ℝ) : EReal) <
          Zmax z} ≤
      ENNReal.ofReal (α / 4) := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  have h1 : 0 ≤ ε₁ := hM.1
  have h2 : 0 ≤ ε₂ := hM.2.1
  have h12m : ε₁ + ε₂ ≤ 1 := hM.2.2.1
  have hbounds := (mem_realisableModel_iff_measure (normalDist θ σ) h1 h2 h12m).mp hM |>.2
  let t : ℝ := Real.sqrt (2 * Real.log (c₂ * n * (1 - ε₁) / α))
  let a : ℝ := θ + σ * t
  have hsub : {z : Fin n → RStar | (a : EReal) < Zmax z} ⊆
      {z : Fin n → RStar | ∀ i : Fin n, z i = RStar.star} ∪
        ⋃ i : Fin n, {z : Fin n → RStar | z i ∈ RStar.ofReal '' Set.Ioi a} := by
    intro z hz
    by_cases hobs : (obsSet z).Nonempty
    · right
      have hnot : ¬ Zmax z ≤ (a : EReal) := not_le.mpr hz
      rw [Zmax_le_coe_iff] at hnot
      push Not at hnot
      obtain ⟨i, hi, hgt⟩ := hnot hobs
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      cases hzi : z i with
      | star =>
        rw [mem_obsSet, hzi] at hi
        simp at hi
      | ofReal x =>
        rw [hzi, RStar.toReal_ofReal] at hgt
        exact ⟨x, hgt, hzi.symm⟩
    · left
      intro i
      cases hzi : z i with
      | star => rfl
      | ofReal x =>
        exfalso
        exact hobs ⟨i, mem_obsSet.mpr (by rw [hzi]; rfl)⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1e_pos : 0 < 1 - ε₁ := by
    have hlog_pos : 0 < Real.log c₁ := Real.log_pos hc1
    have hdiv_pos : 0 < Real.log c₁ / n := div_pos hlog_pos hn_pos
    linarith [show 0 ≤ ε₂ from h2, show ε₁ + ε₂ ≤ 1 - Real.log c₁ / n from h12]
  have hstar_le : (Measure.pi fun _ : Fin n ↦ M)
      {z : Fin n → RStar | ∀ i : Fin n, z i = RStar.star} ≤ ENNReal.ofReal (α / 8) := by
    have heq : {z : Fin n → RStar | ∀ i : Fin n, z i = RStar.star} =
        Set.pi Set.univ fun _ : Fin n ↦ ({RStar.star} : Set RStar) := by
      ext z; simp
    rw [heq, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hMstar : M ({RStar.star} : Set RStar) ≤ ENNReal.ofReal (1 - Real.log c₁ / n) := by
      have hcomp : ({RStar.star} : Set RStar) = (RStar.ofReal '' Set.univ)ᶜ := by
        ext z; cases z <;> simp
      have himg := (hbounds Set.univ MeasurableSet.univ).1
      simp only [measure_univ, mul_one] at himg
      rw [hcomp, prob_compl_eq_one_sub
        (RStar.measurableEmbedding_ofReal.measurableSet_image.mpr MeasurableSet.univ),
        ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (div_nonneg (Real.log_nonneg hc1.le) hn_pos.le)]
      refine tsub_le_tsub_left (le_trans (ENNReal.ofReal_le_ofReal ?_) himg) (ENNReal.ofReal 1)
      linarith
    have h1_le_exp : 1 - Real.log c₁ / n ≤ Real.exp (-Real.log c₁ / n) := by
      have hexp := Real.add_one_le_exp (-Real.log c₁ / n)
      have hnd : -Real.log c₁ / (n : ℝ) = -(Real.log c₁ / n) := by ring
      linarith
    calc
      M {RStar.star} ^ n ≤ (ENNReal.ofReal (Real.exp (-Real.log c₁ / n))) ^ n :=
        pow_le_pow_left' (hMstar.trans (ENNReal.ofReal_le_ofReal h1_le_exp)) n
      _ = ENNReal.ofReal (Real.exp (-Real.log c₁)) := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
          congr 2; field_simp [hn_ne]
      _ = ENNReal.ofReal (c₁⁻¹) := by
          rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans hc1)]
      _ ≤ ENNReal.ofReal (α / 8) := ENNReal.ofReal_le_ofReal hc1_eq
  have hi_le : ∀ i : Fin n,
      (Measure.pi fun _ : Fin n ↦ M) {z : Fin n → RStar | z i ∈ RStar.ofReal '' Set.Ioi a} ≤
        ENNReal.ofReal (1 - ε₁) * ENNReal.ofReal (gaussianQ t) := fun i ↦ by
    have hev : {z : Fin n → RStar | z i ∈ RStar.ofReal '' Set.Ioi a} =
        (Function.eval i) ⁻¹' (RStar.ofReal '' Set.Ioi a) := rfl
    rw [hev, ← Measure.map_apply (measurable_pi_apply i)
      (RStar.measurableEmbedding_ofReal.measurableSet_image.mpr measurableSet_Ioi),
      (measurePreserving_eval (fun _ : Fin n ↦ M) i).map_eq]
    refine (hbounds (Set.Ioi a) measurableSet_Ioi).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [← ofReal_measureReal, normalDist_real_Ioi θ hσ a, show (a - θ) / σ = t by
      dsimp [a]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hσ.ne']]
  have hQ_le : gaussianQ t ≤ 1 / 2 * (α / (c₂ * n * (1 - ε₁))) := by
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    refine (gaussianQ_le_half_exp ht0).trans ?_
    have hlog_nn : 0 ≤ Real.log (c₂ * n * (1 - ε₁) / α) := Real.log_nonneg hc2_gt1
    have hsq : t ^ 2 = 2 * Real.log (c₂ * n * (1 - ε₁) / α) :=
      Real.sq_sqrt (mul_nonneg two_pos.le hlog_nn)
    rw [hsq, show -(2 * Real.log (c₂ * n * (1 - ε₁) / α)) / 2 =
        -Real.log (c₂ * n * (1 - ε₁) / α) by ring, Real.exp_neg,
      Real.exp_log (lt_of_lt_of_le zero_lt_one hc2_gt1), inv_div]
  have hsum_le : (Measure.pi fun _ : Fin n ↦ M)
      (⋃ i : Fin n, {z : Fin n → RStar | z i ∈ RStar.ofReal '' Set.Ioi a}) ≤
      ENNReal.ofReal (α / 8) := by
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    calc
      ∑ i : Fin n, (Measure.pi fun _ : Fin n ↦ M)
          {z : Fin n → RStar | z i ∈ RStar.ofReal '' Set.Ioi a}
        ≤ ∑ _i : Fin n, ENNReal.ofReal (1 - ε₁) * ENNReal.ofReal (gaussianQ t) :=
          Finset.sum_le_sum fun i _ ↦ hi_le i
      _ = ENNReal.ofReal ((n : ℝ) * (1 - ε₁) * gaussianQ t) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h1e_pos.le,
            ← ENNReal.ofReal_mul hn_pos.le, mul_assoc]
      _ ≤ ENNReal.ofReal (α / (2 * c₂)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hc2_pos : 0 < c₂ := by
            by_contra hc2_np
            push Not at hc2_np
            have : c₂ * n * (1 - ε₁) / α ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg hc2_np hn_pos.le) h1e_pos.le) hα0.le
            linarith
          have hmul := mul_le_mul_of_nonneg_left hQ_le
            (mul_nonneg hn_pos.le h1e_pos.le)
          refine hmul.trans_eq ?_
          field_simp [hn_ne, h1e_pos.ne', hc2_pos.ne']
      _ ≤ ENNReal.ofReal (α / 8) := ENNReal.ofReal_le_ofReal hc2_eq
  calc
    (Measure.pi fun _ : Fin n ↦ M) {z | (a : EReal) < Zmax z}
      ≤ (Measure.pi fun _ : Fin n ↦ M) {z | ∀ i, z i = RStar.star} +
          (Measure.pi fun _ : Fin n ↦ M)
            (⋃ i, {z | z i ∈ RStar.ofReal '' Set.Ioi a}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (α / 8) + ENNReal.ofReal (α / 8) := add_le_add hstar_le hsum_le
    _ = ENNReal.ofReal (α / 4) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

private lemma realisableModel_Zmin_lt_bound {n : ℕ} (hn : 1 ≤ n)
    {θ σ α ε₁ ε₂ c₁ c₂ : ℝ} (hσ : 0 < σ) (hα0 : 0 < α)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - Real.log c₁ / n) (hc1 : 1 < c₁)
    (hc2_gt1 : 1 ≤ c₂ * n * (1 - ε₁) / α)
    (hc1_eq : c₁⁻¹ ≤ α / 8)
    (hc2_eq : α / (2 * c₂) ≤ α / 8) :
    (Measure.pi fun _ : Fin n ↦ M)
        {z | Zmin z < ((θ - σ * Real.sqrt (2 * Real.log (c₂ * n * (1 - ε₁) / α)) : ℝ) : EReal)} ≤
      ENNReal.ofReal (α / 4) := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  let negVec : (Fin n → RStar) → (Fin n → RStar) := fun z i ↦ RStar.neg (z i)
  have hneg_meas : Measurable negVec :=
    measurable_pi_iff.mpr fun i ↦ RStar.measurable_neg.comp (measurable_pi_apply i)
  have hmap_pi : (Measure.pi fun _ : Fin n ↦ M).map negVec =
      Measure.pi fun _ : Fin n ↦ M.map RStar.neg := by
    dsimp [negVec]
    exact Measure.pi_map_pi (μ := fun _ : Fin n ↦ M) (f := fun _ ↦ RStar.neg)
      (fun _ ↦ RStar.measurable_neg.aemeasurable)
  have hMneg : M.map RStar.neg ∈ realisableModel (normalDist (-θ) σ) ε₁ ε₂ := by
    simpa [normalDist_map_neg] using realisableModel_map_neg hM
  let rad : ℝ := σ * Real.sqrt (2 * Real.log (c₂ * n * (1 - ε₁) / α))
  have hsub : {z : Fin n → RStar | Zmin z < ((θ - rad : ℝ) : EReal)} ⊆
      negVec ⁻¹' {w : Fin n → RStar | ((-θ + rad : ℝ) : EReal) < Zmax w} := by
    intro z hz
    change Zmin z < ((θ - rad : ℝ) : EReal) at hz
    change ((-θ + rad : ℝ) : EReal) < Zmax (negVec z)
    rw [← not_le] at hz ⊢
    intro hle
    apply hz
    rw [Zmax_le_coe_iff] at hle
    rw [coe_le_Zmin_iff]
    rcases hle with ⟨hobs, hmax⟩
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rcases hobs with ⟨i, hi⟩
      exact ⟨i, mem_obsSet.mpr (by simpa [negVec, rStar_isReal_neg] using mem_obsSet.mp hi)⟩
    · have hi_neg : i ∈ obsSet (negVec z) :=
        mem_obsSet.mpr (by simpa [negVec, rStar_isReal_neg] using mem_obsSet.mp hi)
      have h1 := hmax i hi_neg
      rw [show (negVec z i).toReal = -(z i).toReal from rStar_toReal_neg (z i)] at h1
      linarith
  have hmeas_set : MeasurableSet
      {w : Fin n → RStar | ((-θ + rad : ℝ) : EReal) < Zmax w} :=
    measurable_Zmax measurableSet_Ioi
  calc
    (Measure.pi fun _ : Fin n ↦ M) {z | Zmin z < ((θ - rad : ℝ) : EReal)}
      ≤ (Measure.pi fun _ : Fin n ↦ M)
          (negVec ⁻¹' {w | ((-θ + rad : ℝ) : EReal) < Zmax w}) := measure_mono hsub
    _ = ((Measure.pi fun _ : Fin n ↦ M).map negVec)
          {w | ((-θ + rad : ℝ) : EReal) < Zmax w} :=
        (Measure.map_apply hneg_meas hmeas_set).symm
    _ = (Measure.pi fun _ : Fin n ↦ M.map RStar.neg)
          {w | ((-θ + rad : ℝ) : EReal) < Zmax w} := by rw [hmap_pi]
    _ ≤ ENNReal.ofReal (α / 4) :=
        realisableModel_Zmax_gt_bound hn hσ hα0 hMneg h12 hc1 hc2_gt1 hc1_eq hc2_eq

/-- Lemma `lemma:max-min`: for `1 ≤ n`, `σ > 0`, `α ∈ (0, 1]`, `ε ∈ [0, 1 - log(8/α)/n]`, and
`M ∈ realisableModel (normalDist θ σ) 0 ε`,
`P(Zmax > θ + σ √(2 log(4n/α))) ≤ α/4` and `P(Zmin < θ - σ √(2 log(4n/α))) ≤ α/4`. -/
lemma max_min_bounds {n : ℕ} (hn : 1 ≤ n) {θ σ α ε : ℝ} (hσ : 0 < σ)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) 0 ε)
    (hε : ε ≤ 1 - Real.log (8 / α) / n) :
    (Measure.pi fun _ : Fin n ↦ M)
        {z | ((θ + σ * Real.sqrt (2 * Real.log (4 * n / α)) : ℝ) : EReal) < Zmax z} ≤
        ENNReal.ofReal (α / 4) ∧
      (Measure.pi fun _ : Fin n ↦ M)
        {z | Zmin z < ((θ - σ * Real.sqrt (2 * Real.log (4 * n / α)) : ℝ) : EReal)} ≤
        ENNReal.ofReal (α / 4) := by
  have hc1 : 1 < 8 / α := by rw [one_lt_div hα0]; linarith
  have hc2_gt1 : 1 ≤ 4 * (n : ℝ) * (1 - (0 : ℝ)) / α := by
    rw [sub_zero, mul_one, le_div_iff₀ hα0]
    nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have h12 : (0 : ℝ) + ε ≤ 1 - Real.log (8 / α) / n := by simpa using hε
  have hc1_eq : (8 / α)⁻¹ ≤ α / 8 := by rw [inv_div]
  have hc2_eq : α / (2 * 4) ≤ α / 8 := by norm_num
  refine ⟨?_, ?_⟩
  · simpa only [sub_zero, mul_one] using
      realisableModel_Zmax_gt_bound hn hσ hα0 hM h12 hc1 hc2_gt1 hc1_eq hc2_eq
  · simpa only [sub_zero, mul_one] using
      realisableModel_Zmin_lt_bound hn hσ hα0 hM h12 hc1 hc2_gt1 hc1_eq hc2_eq

/-- Lemma `lemma:max-min-2`: for `1 ≤ n`, `σ > 0`, `α ∈ (0, 1]`, `ε₁, ε₂ ∈ [0, 1]` with
`ε₁ + ε₂ ≤ 1 - log(16/α)/n`, and `M ∈ realisableModel (normalDist θ σ) ε₁ ε₂`,
`P(Zmax > θ + σ √(2 log(12 n (1 - ε₁) / α))) ≤ α / 4` and
`P(Zmin < θ - σ √(2 log(12 n (1 - ε₁) / α))) ≤ α / 4`. -/
lemma max_min_2_bounds {n : ℕ} (hn : 1 ≤ n) {θ σ α ε₁ ε₂ : ℝ} (hσ : 0 < σ)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) ε₁ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1 - Real.log (16 / α) / n) :
    (Measure.pi fun _ : Fin n ↦ M)
        {z | ((θ + σ * Real.sqrt (2 * Real.log (12 * n * (1 - ε₁) / α)) : ℝ) : EReal) < Zmax z} ≤
        ENNReal.ofReal (α / 4) ∧
      (Measure.pi fun _ : Fin n ↦ M)
        {z | Zmin z < ((θ - σ * Real.sqrt (2 * Real.log (12 * n * (1 - ε₁) / α)) : ℝ) : EReal)} ≤
        ENNReal.ofReal (α / 4) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2 : 0 ≤ ε₂ := hM.2.1
  have hc1 : (1 : ℝ) < 16 / α := by rw [one_lt_div hα0]; linarith
  have hlog16 : 1 ≤ Real.log (16 / α) := by
    have he : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    have hlt : Real.exp 1 ≤ 16 / α := by
      have : (16 : ℝ) ≤ 16 / α := by rw [le_div_iff₀ hα0]; nlinarith
      linarith
    rwa [← Real.log_exp 1, Real.log_le_log_iff (Real.exp_pos 1) (by positivity)]
  have h1e : 1 / (n : ℝ) ≤ 1 - ε₁ := by
    have : Real.log (16 / α) / n ≥ 1 / n := div_le_div_of_nonneg_right hlog16 hn_pos.le
    linarith
  have hc2_gt1 : 1 ≤ 12 * (n : ℝ) * (1 - ε₁) / α := by
    rw [le_div_iff₀ hα0]
    have : 12 * (n : ℝ) * (1 - ε₁) ≥ 12 := by
      calc
        12 * (n : ℝ) * (1 - ε₁) ≥ 12 * (n : ℝ) * (1 / n) := by gcongr
        _ = 12 := by field_simp [hn_pos.ne']
    linarith
  have hc1_eq : (16 / α)⁻¹ ≤ α / 8 := by rw [inv_div]; linarith
  have hc2_eq : α / (2 * 12) ≤ α / 8 := by linarith
  exact ⟨realisableModel_Zmax_gt_bound hn hσ hα0 hM h12 hc1 hc2_gt1 hc1_eq hc2_eq,
    realisableModel_Zmin_lt_bound hn hσ hα0 hM h12 hc1 hc2_gt1 hc1_eq hc2_eq⟩

end ExtremeValues

end Papers.arxiv_2609_28336
