module
/- Source paper attribution (adapted work):
Authors: Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
Title: Norm of the generalized Hilbert operator on weighted Bergman spaces.
Source: arXiv:2609.04833v1, https://arxiv.org/abs/2609.04833v1.
Copyright (c) 2026 Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode).
Distributed WITHOUT WARRANTY OF ANY KIND (CC BY 4.0 Section 5).
Modifications: Adapted and formalized in Lean 4 by Formal Papers; no endorsement by the original
authors is implied. -/

public import Papers.arxiv_2609_04833.Boundedness

import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanComposition
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Slice Operators $T_s$ and Minkowski Integral Inequality for $\mathcal{H}_b$

Formalizes the bounded slice operators $T_s$ (`genHilbertSliceCLM`) for $s \in (0, 1)$
and Minkowski's integral inequality for `genHilbertCLM` in both raw and normalized
weighted Bergman norms.

## Main declarations

* `Papers.«arxiv-2609.04833».differentiableOn_genHilbertSliceOp`, `memLp_genHilbertSliceOp`,
  `genHilbertSliceCLM`, `genHilbertSliceCLM_def`, `genHilbertSliceCLM_apply_of_mem`,
  `genHilbertSliceCLM_apply_of_notMem`:
  bounded slice operators $T_s(f)(z) = w_s(z) f(\varphi_s(z))$ on
  `Complex.DiskWeightedBergmanSpace p α` for $s \in (0, 1)$.
* `Papers.«arxiv-2609.04833».enorm_genHilbertCLM_le_lintegral`,
  `norm_genHilbertCLM_le_integral_of_bound`, `norm_genHilbertCLM_le_integral`,
  `weightedBergmanNorm_genHilbertCLM_le_integral_of_bound`, `norm_genHilbertCLM_le_of_slice_eq`:
  Minkowski's integral inequality for `genHilbertCLM` on `(0, 1)`.

## Source correspondence

Formalizes the slice operator setup and Minkowski's integral inequality at the beginning of
Section 3 (lines 781–796: `\label{eq1}`) of
`GeneralizedhilbertOperators+20260802.tex`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2609_04833

private lemma norm_factor_pos_sl {p α : ℝ} [Fact (-1 < α)] : 0 < (α + 1) ^ (1 / p) :=
  Real.rpow_pos_of_pos (by linarith [(Fact.out : -1 < α)]) _

private lemma ofReal_norm_eq_lintegral_rpow_sl {p α : ℝ} [Fact (1 ≤ p)]
    (hp0 : 0 < p) (g : DiskWeightedBergmanSpace p α) :
    ENNReal.ofReal ‖g‖ =
      (∫⁻ z, ‖(g : ℂ → ℂ) z‖ₑ ^ p ∂weightedDiskAreaMeasure α) ^ (1 / p) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have heLp : eLpNorm (g : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) =
      (∫⁻ z, ‖(g : ℂ → ℂ) z‖ₑ ^ p ∂weightedDiskAreaMeasure α) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      g.memLp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  rw [DiskWeightedBergmanSpace.norm_eq_eLpNorm, heLp, ENNReal.ofReal_toReal]
  rw [← heLp]
  exact g.memLp.eLpNorm_ne_top

section SliceOperators

/-- Holomorphicity of the slice output `genHilbertSliceOp b s f` on `ball (0 : ℂ) 1` for
`s ∈ (0, 1)`. -/
theorem differentiableOn_genHilbertSliceOp {b p α : ℝ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (f : DiskWeightedBergmanSpace p α) :
    DifferentiableOn ℂ (genHilbertSliceOp b s f) (ball (0 : ℂ) 1) :=
  ((differentiableOn_genHilbertSliceWeight b hs).mul
    (f.differentiableOn.comp (differentiableOn_genHilbertSliceMap hs)
      (mapsTo_ball_genHilbertSliceMap hs))).congr fun _ _ ↦ (genHilbertSliceOp_def b s f _).symm

/-- For `s ∈ (0, 1)`, the slice output `genHilbertSliceOp b s f` belongs to
$L^p(\mathbb{D}, \mathrm{d}A_\alpha)$ for every `f : DiskWeightedBergmanSpace p α`. -/
theorem memLp_genHilbertSliceOp {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (f : DiskWeightedBergmanSpace p α) :
    MemLp (genHilbertSliceOp b s f) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  let g := DiskWeightedBergmanSpace.compOp p α
    (differentiableOn_genHilbertSliceMap hs) (mapsTo_ball_genHilbertSliceMap hs) f
  have hdiff := differentiableOn_genHilbertSliceOp (b := b) hs f
  have hmeas := aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
    (α := α) hdiff.continuousOn
  refine (g.memLp.norm.const_mul (s⁻¹ * (1 - s) ^ b)).mono' hmeas ?_
  filter_upwards [ae_mem_ball_weightedDiskAreaMeasure α] with z hz
  have hden := norm_sliceDen_gt hs hz
  have hw_bd : ‖genHilbertSliceWeight b s z‖ ≤ s⁻¹ * (1 - s) ^ b := by
    rw [genHilbertSliceWeight_def, norm_div, Complex.norm_of_nonneg (Real.rpow_nonneg h1s.le b),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hs.1 hden.le) (Real.rpow_nonneg h1s.le b)
  rw [genHilbertSliceOp_def, norm_mul,
    ← DiskWeightedBergmanSpace.compOp_apply_of_mem p α _ _ f hz]
  exact mul_le_mul_of_nonneg_right hw_bd (norm_nonneg _)

private lemma norm_genHilbertSliceOp_bound {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (f : DiskWeightedBergmanSpace p α) :
    ‖DiskWeightedBergmanSpace.mkOfDifferentiableOn p α (genHilbertSliceOp b s f)
        (differentiableOn_genHilbertSliceOp hs f) (memLp_genHilbertSliceOp hs f)‖ ≤
      s⁻¹ * (1 - s) ^ b * ((1 + s) / (1 - s)) ^ ((α + 2) / p) * ‖f‖ := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  let Cφ := DiskWeightedBergmanSpace.compOp p α
    (differentiableOn_genHilbertSliceMap hs) (mapsTo_ball_genHilbertSliceMap hs)
  let F : DiskWeightedBergmanSpace p α :=
    DiskWeightedBergmanSpace.mkOfDifferentiableOn p α (genHilbertSliceOp b s f)
      (differentiableOn_genHilbertSliceOp hs f) (memLp_genHilbertSliceOp hs f)
  have hbd_eLp : eLpNorm (F : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ≤
      ENNReal.ofReal (s⁻¹ * (1 - s) ^ b) *
        eLpNorm (Cφ f : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
    rw [← Real.eNorm_of_nonneg (mul_nonneg (inv_nonneg.mpr hs.1.le) (Real.rpow_nonneg h1s.le b)),
      ← eLpNorm_const_smul (s⁻¹ * (1 - s) ^ b) (Cφ f : ℂ → ℂ)]
    refine eLpNorm_mono_ae F.memLp.aestronglyMeasurable ?_
    filter_upwards [ae_mem_ball_weightedDiskAreaMeasure α] with z hz
    dsimp only [F]
    rw [DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz,
      genHilbertSliceOp_def, norm_mul, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hs.1.le) (Real.rpow_nonneg h1s.le b)),
      DiskWeightedBergmanSpace.compOp_apply_of_mem p α _ _ f hz]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [genHilbertSliceWeight_def, norm_div, Complex.norm_of_nonneg (Real.rpow_nonneg h1s.le b),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hs.1 (norm_sliceDen_gt hs hz).le)
      (Real.rpow_nonneg h1s.le b)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Cφ f).memLp.eLpNorm_ne_top) hbd_eLp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hs.1.le)
      (Real.rpow_nonneg h1s.le b)),
    ← DiskWeightedBergmanSpace.norm_eq_eLpNorm, ← DiskWeightedBergmanSpace.norm_eq_eLpNorm]
    at hreal
  have hCφ_bd : ‖Cφ‖ ≤ ((1 + s) / (1 - s)) ^ ((α + 2) / p) := by
    simpa [Cφ, genHilbertSliceMap_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs.1] using
      DiskWeightedBergmanSpace.norm_compOp_le p α
        (differentiableOn_genHilbertSliceMap hs) (mapsTo_ball_genHilbertSliceMap hs)
  have hCφf : ‖Cφ f‖ ≤ ((1 + s) / (1 - s)) ^ ((α + 2) / p) * ‖f‖ :=
    (Cφ.le_opNorm f).trans (mul_le_mul_of_nonneg_right hCφ_bd (norm_nonneg f))
  exact hreal.trans (mul_le_mul_of_nonneg_left hCφf
    (mul_nonneg (inv_nonneg.mpr hs.1.le) (Real.rpow_nonneg h1s.le b)) |>.trans_eq
    (mul_assoc _ _ _).symm)

/-- Bounded slice operator $T_s(f)(z) = w_s(z) f(\varphi_s(z))$ on
`DiskWeightedBergmanSpace p α` for $s \in (0, 1)$. -/
def genHilbertSliceCLM (b p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ DiskWeightedBergmanSpace.mkOfDifferentiableOn p α (genHilbertSliceOp b s f)
        (differentiableOn_genHilbertSliceOp hs f) (memLp_genHilbertSliceOp hs f)
      map_add' := fun f g ↦ DiskWeightedBergmanSpace.ext fun z hz ↦ by
        rw [DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz,
          DiskWeightedBergmanSpace.add_apply,
          DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz,
          DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz,
          genHilbertSliceOp_def, genHilbertSliceOp_def, genHilbertSliceOp_def,
          DiskWeightedBergmanSpace.add_apply, mul_add]
      map_smul' := fun c f ↦ DiskWeightedBergmanSpace.ext fun z hz ↦ by
        rw [DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz,
          RingHom.id_apply, DiskWeightedBergmanSpace.smul_apply,
          DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz,
          genHilbertSliceOp_def, genHilbertSliceOp_def, DiskWeightedBergmanSpace.smul_apply]
        ring }
    (s⁻¹ * (1 - s) ^ b * ((1 + s) / (1 - s)) ^ ((α + 2) / p))
    (fun f ↦ by exact norm_genHilbertSliceOp_bound hs f)

/-- Definitional expansion of `genHilbertSliceCLM`. -/
theorem genHilbertSliceCLM_def {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (f : DiskWeightedBergmanSpace p α) (z : ℂ) :
    genHilbertSliceCLM b p α hs f z =
      (ball (0 : ℂ) 1).indicator (genHilbertSliceOp b s f) z := rfl

@[simp, grind =]
theorem genHilbertSliceCLM_apply_of_mem {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (f : DiskWeightedBergmanSpace p α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    genHilbertSliceCLM b p α hs f z = genHilbertSliceOp b s f z := by
  rw [genHilbertSliceCLM_def, indicator_of_mem hz]

/-- Outside `ball 0 1`, `genHilbertSliceCLM b p α hs f` vanishes. -/
@[grind =]
theorem genHilbertSliceCLM_apply_of_notMem {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (f : DiskWeightedBergmanSpace p α)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    genHilbertSliceCLM b p α hs f z = 0 :=
  (genHilbertSliceCLM b p α hs f).eq_zero_of_notMem hz

/-- **Minkowski's integral inequality for `genHilbertCLM`** in `ℝ≥0∞` form:
`ENNReal.ofReal ‖genHilbertCLM b p α hp hbp f‖ ≤`
`∫⁻ s in Ioo 0 1, ENNReal.ofReal (if hs : s ∈ Ioo 0 1 then ‖genHilbertSliceCLM b p α hs f‖ else 0)`.
-/
theorem enorm_genHilbertCLM_le_lintegral {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α) :
    ENNReal.ofReal ‖genHilbertCLM b p α hp hbp f‖ ≤
      ∫⁻ s in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (if hs : s ∈ Ioo (0 : ℝ) 1 then ‖genHilbertSliceCLM b p α hs f‖ else 0) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℂ → ℝ → ℝ≥0∞ := fun z s ↦
    if z ∈ ball (0 : ℂ) 1 ∧ s ∈ Ioo (0 : ℝ) 1 then ‖genHilbertSliceOp b s f z‖ₑ else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    have hcont : ContinuousOn (fun q : ℂ × ℝ ↦ genHilbertSliceOp b q.2 f q.1)
        (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
      have hpow : ContinuousOn (fun q : ℂ × ℝ ↦ (1 - q.2) ^ b)
          (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
        (continuousOn_const.sub continuousOn_snd).rpow_const
          fun q (hq : q ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) ↦ Or.inl (sub_pos.mpr hq.2.2).ne'
      have hden : ContinuousOn (fun q : ℂ × ℝ ↦ ((q.2 : ℂ) - 1) * q.1 + 1)
          (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
        (((Complex.continuous_ofReal.continuousOn.comp continuousOn_snd
          (fun _ _ ↦ mem_univ _)).sub continuousOn_const).mul continuousOn_fst).add
          continuousOn_const
      have hw : ContinuousOn (fun q : ℂ × ℝ ↦ genHilbertSliceWeight b q.2 q.1)
          (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
        (Complex.continuous_ofReal.continuousOn.comp hpow (fun _ _ ↦ mem_univ _)).div hden
          fun q hq ↦ sliceDen_ne_zero hq.2 hq.1
      have hφ : ContinuousOn (fun q : ℂ × ℝ ↦ genHilbertSliceMap q.2 q.1)
          (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
        (Complex.continuous_ofReal.continuousOn.comp continuousOn_snd (fun _ _ ↦ mem_univ _)).div
          hden fun q hq ↦ sliceDen_ne_zero hq.2 hq.1
      exact hw.mul (f.continuousOn.comp hφ fun q hq ↦ mapsTo_ball_genHilbertSliceMap hq.2 hq.1)
    have hpiece : Measurable ((ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator
        (fun q : ℂ × ℝ ↦ genHilbertSliceOp b q.2 f q.1)) := by
      rw [← piecewise_eq_indicator]
      exact hcont.measurable_piecewise continuousOn_const
        (isOpen_ball.prod isOpen_Ioo).measurableSet
    have heq_F : Function.uncurry F = fun q : ℂ × ℝ ↦
        ‖(ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator
          (fun q' : ℂ × ℝ ↦ genHilbertSliceOp b q'.2 f q'.1) q‖ₑ := by
      ext ⟨z, s⟩
      by_cases hmem : (z, s) ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hmem]
        dsimp only [Function.uncurry_apply_pair, F]
        split_ifs with h_if
        · rfl
        · exact absurd ⟨hmem.1, hmem.2⟩ h_if
      · rw [Set.indicator_of_notMem hmem, eNorm_zero]
        dsimp only [Function.uncurry_apply_pair, F]
        rw [ite_eq_right_iff]
        intro h
        exact absurd ⟨h.1, h.2⟩ hmem
    rw [heq_F]
    exact hpiece.eNorm
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := weightedDiskAreaMeasure α) (ν := ν)
    hF_meas.aemeasurable hp.le
  have hL : ENNReal.ofReal ‖genHilbertCLM b p α hp hbp f‖ ≤
      (∫⁻ z, (∫⁻ s, F z s ∂ν) ^ p ∂weightedDiskAreaMeasure α) ^ (1 / p) := by
    rw [ofReal_norm_eq_lintegral_rpow_sl hp0]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono
      fun z hz ↦ ENNReal.rpow_le_rpow ?_ hp0.le)) (by positivity)
    rw [genHilbertCLM_apply_of_mem hp hbp f hz,
      genHilbertIntegral_eq_integral_genHilbertSliceOp hbp f hz,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun s hs ↦ ?_))
    dsimp only [F]
    split_ifs with h_if
    · rfl
    · exact absurd ⟨hz, hs⟩ h_if
  have hR : ∫⁻ s, (∫⁻ z, F z s ^ p ∂weightedDiskAreaMeasure α) ^ (1 / p) ∂ν =
      ∫⁻ s in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (if hs : s ∈ Ioo (0 : ℝ) 1 then ‖genHilbertSliceCLM b p α hs f‖ else 0) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp only [hs, ↓reduceDIte]
    rw [ofReal_norm_eq_lintegral_rpow_sl hp0]
    congr 1
    refine lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
    dsimp only [F]
    split_ifs with h_if
    · rw [genHilbertSliceCLM_apply_of_mem hs f hz]
    · exact absurd ⟨hz, hs⟩ h_if
  exact hL.trans (hmink.trans_eq hR)

/-- Dominated Minkowski inequality for `genHilbertCLM`: if `g` is integrable on `(0, 1)` and
`‖genHilbertSliceCLM b p α hs f‖ ≤ g s` for all `s ∈ (0, 1)`, then
`‖genHilbertCLM b p α hp hbp f‖ ≤ ∫ s in Ioo 0 1, g s`. -/
theorem norm_genHilbertCLM_le_integral_of_bound {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α)
    {g : ℝ → ℝ} (hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) volume)
    (hg_bd : ∀ s (hs : s ∈ Ioo (0 : ℝ) 1), ‖genHilbertSliceCLM b p α hs f‖ ≤ g s) :
    ‖genHilbertCLM b p α hp hbp f‖ ≤ ∫ s in Ioo (0 : ℝ) 1, g s := by
  have hg_nn : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ g s :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (norm_nonneg _).trans (hg_bd s hs)
  have hle : ENNReal.ofReal ‖genHilbertCLM b p α hp hbp f‖ ≤
      ENNReal.ofReal (∫ s in Ioo (0 : ℝ) 1, g s) := by
    refine (enorm_genHilbertCLM_le_lintegral hp hbp f).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
    exact setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun s hs ↦ by
      simp only [hs, ↓reduceDIte]
      exact ENNReal.ofReal_le_ofReal (hg_bd s hs))
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hg_nn)).mp hle

/-- **Minkowski's integral inequality for `genHilbertCLM`** when
`s ↦ ‖genHilbertSliceCLM b p α hs f‖` is integrable on `(0, 1)`. -/
theorem norm_genHilbertCLM_le_integral {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α)
    (hint : IntegrableOn
      (fun s : ℝ ↦ if hs : s ∈ Ioo (0 : ℝ) 1 then ‖genHilbertSliceCLM b p α hs f‖ else 0)
      (Ioo (0 : ℝ) 1) volume) :
    ‖genHilbertCLM b p α hp hbp f‖ ≤
      ∫ s in Ioo (0 : ℝ) 1,
        if hs : s ∈ Ioo (0 : ℝ) 1 then ‖genHilbertSliceCLM b p α hs f‖ else 0 :=
  norm_genHilbertCLM_le_integral_of_bound hp hbp f hint fun s hs ↦ by
    simp only [hs, ↓reduceDIte, le_rfl]

/-- **Minkowski's integral inequality** in normalized norm `weightedBergmanNorm`: if `g` is
integrable on `(0, 1)` and `weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ≤ g s`
for all `s ∈ (0, 1)`, then
`weightedBergmanNorm p α (genHilbertCLM b p α hp hbp f) ≤ ∫ s in Ioo 0 1, g s`. -/
theorem weightedBergmanNorm_genHilbertCLM_le_integral_of_bound {b p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] (hp : 1 < p) (hbp : α + 2 < p * (b + 1))
    (f : DiskWeightedBergmanSpace p α) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) volume)
    (hg_bd : ∀ s (hs : s ∈ Ioo (0 : ℝ) 1),
      weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ≤ g s) :
    weightedBergmanNorm p α (genHilbertCLM b p α hp hbp f) ≤ ∫ s in Ioo (0 : ℝ) 1, g s := by
  have hc := norm_factor_pos_sl (p := p) (α := α)
  have hbd : ‖genHilbertCLM b p α hp hbp f‖ ≤
      ∫ s in Ioo (0 : ℝ) 1, ((α + 1) ^ (1 / p))⁻¹ * g s :=
    norm_genHilbertCLM_le_integral_of_bound hp hbp f (hg_int.const_mul _) fun s hs ↦ by
      rw [le_inv_mul_iff₀ hc]
      simpa [weightedBergmanNorm_def] using hg_bd s hs
  rw [integral_const_mul, le_inv_mul_iff₀ hc] at hbd
  simpa [weightedBergmanNorm_def] using hbd

/-- **Minkowski's integral inequality** for an arbitrary family
`F : ℝ → DiskWeightedBergmanSpace p α` agreeing with `genHilbertSliceOp b s f` on `ball (0 : ℂ) 1`
for `s ∈ (0, 1)`. -/
theorem norm_genHilbertCLM_le_of_slice_eq {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α)
    (F : ℝ → DiskWeightedBergmanSpace p α)
    (hF_eq : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, F s z = genHilbertSliceOp b s f z)
    (hF_int : IntegrableOn (fun s ↦ ‖F s‖) (Ioo (0 : ℝ) 1) volume) :
    ‖genHilbertCLM b p α hp hbp f‖ ≤ ∫ s in Ioo (0 : ℝ) 1, ‖F s‖ :=
  norm_genHilbertCLM_le_integral_of_bound hp hbp f hF_int fun s hs ↦ by
    have heq : genHilbertSliceCLM b p α hs f = F s :=
      DiskWeightedBergmanSpace.ext fun z hz ↦ by
        rw [genHilbertSliceCLM_apply_of_mem hs f hz, hF_eq s hs z hz]
    rw [heq]

end SliceOperators

end Papers.arxiv_2609_04833

end
