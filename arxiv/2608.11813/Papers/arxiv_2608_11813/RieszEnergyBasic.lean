module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung-Soo Byun, Yong-Woo Lee, Eui Yoo,
   "Confinement transitions in half-space constrained Riesz gases", arXiv:2608.11813 (v1),
   https://arxiv.org/abs/2608.11813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11813.Defs
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Riesz Energy Foundations: `erealIntegral` Bridge, Coercivity, and Existence

This module provides the foundational variational properties for the weighted Riesz energy
functional `I_V[μ]` of *Confinement transitions in half-space constrained Riesz gases*
(`arXiv:2608.11813v1`):

1. Lower-bounded `erealIntegral` bridge and quadratic coercivity of the symmetrized Riesz energy.
2. Continuity and lower semicontinuity of `rieszKernel`, `quadPotential`, and `halfSpacePotential`.
3. Portmanteau lower semicontinuity for nonnegative lower semicontinuous functions on pseudometric
   spaces, finite-energy uniform ball measures, and existence of equilibrium measures via
   Prokhorov's theorem.

## Main declarations

- `Papers.«arxiv-2608.11813».erealIntegral_eq_add_lintegral_sub`
- `Papers.«arxiv-2608.11813».erealIntegral_of_integrable`
- `Papers.«arxiv-2608.11813».integrable_of_erealIntegral_ne_top`
- `Papers.«arxiv-2608.11813».rieszKernel_add_potential_coercive`
- `Papers.«arxiv-2608.11813».rieszEnergy_eq_coe_integral_add`
- `Papers.«arxiv-2608.11813».lintegral_le_liminf_of_tendsto_probabilityMeasure`
- `Papers.«arxiv-2608.11813».rieszEnergy_ball_ne_top`
- `Papers.«arxiv-2608.11813».exists_isRieszEquilibriumMeasure_of_lsc`
- `Papers.«arxiv-2608.11813».exists_isRieszEquilibriumMeasure_quad`
- `Papers.«arxiv-2608.11813».exists_isRieszEquilibriumMeasure_halfSpace`

## Source correspondence

- `main.tex` (`arXiv:2608.11813v1`):
  Eq. `def of energy functional` and Section 3 (existence of equilibrium measures).
-/

public section

namespace Papers.arxiv_2608_11813

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

/-! ### Section 1: `erealIntegral` API and coercivity bridge -/

private lemma ereal_sub_toENNReal_add_neg {y : EReal} {m : ℝ} (hm : (m : EReal) ≤ y) :
    (y - (m : EReal)).toENNReal + (-y).toENNReal + ENNReal.ofReal m =
      y.toENNReal + ENNReal.ofReal (-m) := by
  induction y using EReal.rec with
  | bot => exact absurd hm (not_le_of_gt (EReal.bot_lt_coe m))
  | top => simp
  | coe r =>
    have hmr : m ≤ r := EReal.coe_le_coe_iff.mp hm
    rw [← EReal.coe_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
      EReal.real_coe_toENNReal]
    rcases le_total 0 r with hr | hr <;> rcases le_total 0 m with hm0 | hm0
    · rw [ENNReal.ofReal_of_nonpos (by linarith : -r ≤ 0),
        ENNReal.ofReal_of_nonpos (by linarith : -m ≤ 0), add_zero, add_zero,
        ← ENNReal.ofReal_add (by linarith) hm0]
      congr 1; ring
    · rw [ENNReal.ofReal_of_nonpos (by linarith : -r ≤ 0), ENNReal.ofReal_of_nonpos hm0,
        add_zero, add_zero, ← ENNReal.ofReal_add hr (by linarith)]
      congr 1
    · have hr0 : r = 0 := by linarith
      have hm0' : m = 0 := by linarith
      simp [hr0, hm0']
    · rw [ENNReal.ofReal_of_nonpos hm0, ENNReal.ofReal_of_nonpos hr, add_zero, zero_add,
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring

private lemma ereal_coe_ennreal_eq_coe_toReal {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    (a : EReal) = ((a.toReal : ℝ) : EReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal ha]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

/-- For a probability measure `P` and an `AEMeasurable` function `f : α → EReal` bounded below by
`m : ℝ`, `erealIntegral P f` shifts cleanly to a nonnegative Lebesgue integral plus `m`. -/
theorem erealIntegral_eq_add_lintegral_sub {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {f : α → EReal} (hf : AEMeasurable f P)
    {m : ℝ} (hm : ∀ z, (m : EReal) ≤ f z) :
    erealIntegral P f =
      ((∫⁻ z, (f z - (m : EReal)).toENNReal ∂P : ℝ≥0∞) : EReal) + (m : EReal) := by
  rw [erealIntegral_def]
  have hf_sub : AEMeasurable (fun z ↦ (f z - (m : EReal)).toENNReal) P :=
    (hf.sub_const (m : EReal)).ereal_toENNReal
  set A := ∫⁻ z, (f z - (m : EReal)).toENNReal ∂P
  set B := ∫⁻ z, (-f z).toENNReal ∂P
  set C := ∫⁻ z, (f z).toENNReal ∂P
  have hB_le : B ≤ ENNReal.ofReal (-m) := by
    calc B ≤ ∫⁻ _, ENNReal.ofReal (-m) ∂P := lintegral_mono fun z ↦ by
          have h1 : -f z ≤ ((-m : ℝ) : EReal) := by
            simpa [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hm z)
          exact (EReal.toENNReal_le_toENNReal h1).trans (by simp)
      _ = ENNReal.ofReal (-m) := by simp
  have hB_ne : B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB_le
  have hEq : A + B + ENNReal.ofReal m = C + ENNReal.ofReal (-m) := by
    have hpt := lintegral_congr (μ := P) fun z ↦ ereal_sub_toENNReal_add_neg (hm z)
    rw [lintegral_add_right _ measurable_const, lintegral_add_left' hf_sub,
      lintegral_add_right _ measurable_const, lintegral_const, lintegral_const,
      measure_univ, mul_one, mul_one] at hpt
    exact hpt
  by_cases hA : A = ⊤
  · have hC : C = ⊤ := by
      have h1 : C + ENNReal.ofReal (-m) = ⊤ := by rw [← hEq, hA, top_add, top_add]
      exact (ENNReal.add_eq_top.mp h1).resolve_right ENNReal.ofReal_ne_top
    rw [hA, hC, EReal.coe_ennreal_top, EReal.top_add_coe, ereal_coe_ennreal_eq_coe_toReal hB_ne,
      EReal.top_sub_coe]
  · have hC_ne : C ≠ ⊤ := by
      intro hC
      have h1 : A + B + ENNReal.ofReal m = ⊤ := by rw [hEq, hC, top_add]
      rcases ENNReal.add_eq_top.mp h1 with hAB | hm_top
      · rcases ENNReal.add_eq_top.mp hAB with hA' | hB'
        · exact hA hA'
        · exact hB_ne hB'
      · exact ENNReal.ofReal_ne_top hm_top
    have hR : A.toReal + B.toReal + (ENNReal.ofReal m).toReal =
        C.toReal + (ENNReal.ofReal (-m)).toReal := by
      have h1 := congrArg ENNReal.toReal hEq
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hA, hB_ne⟩) ENNReal.ofReal_ne_top,
        ENNReal.toReal_add hA hB_ne, ENNReal.toReal_add hC_ne ENNReal.ofReal_ne_top] at h1
      exact h1
    have hm_split : (ENNReal.ofReal m).toReal - (ENNReal.ofReal (-m)).toReal = m := by
      rcases le_total 0 m with hm0 | hm0
      · rw [ENNReal.toReal_ofReal hm0, ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero,
          sub_zero]
      · rw [ENNReal.ofReal_of_nonpos hm0, ENNReal.toReal_zero,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ -m)]
        ring
    rw [ereal_coe_ennreal_eq_coe_toReal hC_ne, ereal_coe_ennreal_eq_coe_toReal hB_ne,
      ereal_coe_ennreal_eq_coe_toReal hA, ← EReal.coe_sub, ← EReal.coe_add]
    congr 1; linarith

/-- If `f : α → EReal` is finite a.e. and its `.toReal` part is integrable, then `erealIntegral`
equals the Bochner integral cast to `EReal`. -/
theorem erealIntegral_of_integrable {α : Type*} [MeasurableSpace α] (P : Measure α)
    {f : α → EReal} (hbot : ∀ᵐ z ∂P, f z ≠ ⊥) (htop : ∀ᵐ z ∂P, f z ≠ ⊤)
    (hint : Integrable (fun z ↦ (f z).toReal) P) :
    erealIntegral P f = ((∫ z, (f z).toReal ∂P : ℝ) : EReal) := by
  rw [erealIntegral_def]
  have hpos_ae : (fun z ↦ (f z).toENNReal) =ᵐ[P] fun z ↦ ENNReal.ofReal (f z).toReal := by
    filter_upwards [hbot, htop] with z hb ht
    conv_lhs => rw [← EReal.coe_toReal ht hb]
    exact EReal.real_coe_toENNReal _
  have hneg_ae : (fun z ↦ (-f z).toENNReal) =ᵐ[P] fun z ↦ ENNReal.ofReal (-(f z).toReal) := by
    filter_upwards [hbot, htop] with z hb ht
    conv_lhs => rw [← EReal.coe_toReal ht hb]
    rw [← EReal.coe_neg]
    exact EReal.real_coe_toENNReal _
  rw [lintegral_congr_ae hpos_ae, lintegral_congr_ae hneg_ae]
  have hfin_pos : ∫⁻ z, ENNReal.ofReal (f z).toReal ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top hint.hasFiniteIntegral.ne (lintegral_mono fun z ↦ ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hfin_neg : ∫⁻ z, ENNReal.ofReal (-(f z).toReal) ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top hint.hasFiniteIntegral.ne (lintegral_mono fun z ↦ ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, EReal.coe_sub,
    ereal_coe_ennreal_eq_coe_toReal hfin_pos, ereal_coe_ennreal_eq_coe_toReal hfin_neg]

/-- If a lower-bounded `AEMeasurable` function has `erealIntegral P f ≠ ⊤` on a probability space,
then `f` is finite a.e. and `z ↦ (f z).toReal` is integrable. -/
theorem integrable_of_erealIntegral_ne_top {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {f : α → EReal} (hf : AEMeasurable f P)
    {m : ℝ} (hm : ∀ z, (m : EReal) ≤ f z) (hne : erealIntegral P f ≠ ⊤) :
    (∀ᵐ z ∂P, f z ≠ ⊤) ∧ Integrable (fun z ↦ (f z).toReal) P := by
  rw [erealIntegral_eq_add_lintegral_sub P hf hm] at hne
  have hlt : ∫⁻ z, (f z - (m : EReal)).toENNReal ∂P < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at hne
    exact hne rfl
  have hf_sub : AEMeasurable (fun z ↦ (f z - (m : EReal)).toENNReal) P :=
    (hf.sub_const (m : EReal)).ereal_toENNReal
  have hae_top : ∀ᵐ z ∂P, f z ≠ ⊤ := by
    filter_upwards [ae_lt_top' hf_sub hlt.ne] with z hz htop
    rw [htop, EReal.top_sub_coe, EReal.toENNReal_top] at hz
    exact lt_irrefl ⊤ hz
  refine ⟨hae_top, hf.ereal_toReal.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ z, ‖(f z).toReal‖ₑ ∂P ≤
      ∫⁻ z, ((f z - (m : EReal)).toENNReal + ENNReal.ofReal |m|) ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae_top] with z hzt
    have hzb : f z ≠ ⊥ := fun h ↦ absurd (h ▸ hm z) (not_le_of_gt (EReal.bot_lt_coe m))
    have hmr : m ≤ (f z).toReal := by
      have := hm z; rwa [← EReal.coe_toReal hzt hzb, EReal.coe_le_coe_iff] at this
    have hsub : (f z - (m : EReal)).toENNReal = ENNReal.ofReal ((f z).toReal - m) := by
      conv_lhs => rw [← EReal.coe_toReal hzt hzb]
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    rw [hsub, ← ofReal_norm, ← ENNReal.ofReal_add (by linarith) (abs_nonneg m)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs]
    rcases le_total 0 (f z).toReal with h0 | h0 <;> rcases le_total 0 m with hm0 | hm0
    · rw [abs_of_nonneg h0, abs_of_nonneg hm0]; linarith
    · rw [abs_of_nonneg h0, abs_of_nonpos hm0]; linarith
    · rw [abs_of_nonpos h0, abs_of_nonneg hm0]; linarith
    · rw [abs_of_nonpos h0, abs_of_nonpos hm0]; linarith
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨hlt, ENNReal.ofReal_lt_top⟩

/-- Whenever `rieszKernel s x ≠ ⊤`, it coincides with `(rieszKernelReal s x : EReal)`. -/
theorem rieszKernel_eq_coe_of_ne_top {d : ℕ} {s : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : rieszKernel s x ≠ ⊤) : rieszKernel s x = ((rieszKernelReal s x : ℝ) : EReal) := by
  by_cases h0 : x = 0
  · subst h0
    by_cases hs : s < 0
    · exact rieszKernel_of_neg hs 0
    · exact absurd (rieszKernel_zero_of_nonneg (not_lt.mp hs)) hx
  · exact rieszKernel_of_ne_zero s h0

/-- Continuity of `rieszKernel s : EuclideanSpace ℝ (Fin d) → EReal` for every `s : ℝ`. -/
theorem continuous_rieszKernel {d : ℕ} (s : ℝ) :
    Continuous (rieszKernel (d := d) s) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hs : s < 0
  · have heq : rieszKernel (d := d) s = fun y ↦ (((1 / s) * ‖y‖ ^ (-s) : ℝ) : EReal) := by
      funext y
      rw [rieszKernel_of_neg hs, rieszKernelReal_of_ne_zero hs.ne]
    rw [heq]
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / s) * ‖y‖ ^ (-s)) :=
      continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith))
    exact (EReal.continuous_coe_iff.mpr hcont).continuousAt
  · have hs0 : 0 ≤ s := not_lt.mp hs
    by_cases hx : x = 0
    · subst hx
      rw [ContinuousAt, rieszKernel_zero_of_nonneg hs0, EReal.tendsto_nhds_top_iff_real]
      intro M
      rcases eq_or_lt_of_le hs0 with rfl | hpos
      · refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (Real.exp_pos (-M))) fun y hy ↦ ?_
        rw [Metric.mem_ball, dist_zero_right] at hy
        by_cases hy0 : y = 0
        · subst hy0; rw [rieszKernel_zero_of_nonneg le_rfl]; exact EReal.coe_lt_top M
        · rw [rieszKernel_of_ne_zero 0 hy0, rieszKernelReal_zero, EReal.coe_lt_coe_iff]
          have hlog : Real.log ‖y‖ < -M := by
            rw [← Real.log_exp (-M)]
            exact Real.log_lt_log (norm_pos_iff.mpr hy0) hy
          linarith
      · set K := max M 0 + 1
        have hK : 0 < K := by positivity
        have hδ : 0 < (s * K) ^ (-(1 / s)) := Real.rpow_pos_of_pos (mul_pos hpos hK) _
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun y hy ↦ ?_
        rw [Metric.mem_ball, dist_zero_right] at hy
        by_cases hy0 : y = 0
        · subst hy0; rw [rieszKernel_zero_of_nonneg hs0]; exact EReal.coe_lt_top M
        · rw [rieszKernel_of_ne_zero s hy0, rieszKernelReal_of_ne_zero hpos.ne',
            EReal.coe_lt_coe_iff]
          have hpow : (s * K) ^ (1 : ℝ) < ‖y‖ ^ (-s) := by
            have h1 : ((s * K) ^ (-(1 / s))) ^ (-s) < ‖y‖ ^ (-s) :=
              Real.rpow_lt_rpow_of_neg (norm_pos_iff.mpr hy0) hy (neg_lt_zero.mpr hpos)
            rw [← Real.rpow_mul (mul_pos hpos hK).le] at h1
            have hexp : -(1 / s) * -s = 1 := by field_simp [hpos.ne']
            rwa [hexp] at h1
          rw [Real.rpow_one] at hpow
          have hKM : M < K := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
          have h2 : K < (1 / s) * ‖y‖ ^ (-s) := by
            rw [one_div, inv_mul_eq_div, lt_div_iff₀ hpos]; linarith
          exact hKM.trans h2
    · have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦
          ((rieszKernelReal s y : ℝ) : EReal)) x := by
        refine (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.comp ?_
        rcases eq_or_lt_of_le hs0 with rfl | hpos
        · have heq : rieszKernelReal (d := d) 0 = fun y ↦ -Real.log ‖y‖ := by
            funext y; exact rieszKernelReal_zero y
          rw [heq]
          exact ((Real.continuousAt_log (norm_ne_zero_iff.mpr hx)).comp
            continuous_norm.continuousAt).neg
        · have heq : rieszKernelReal (d := d) s = fun y ↦ (1 / s) * ‖y‖ ^ (-s) := by
            funext y; exact rieszKernelReal_of_ne_zero hpos.ne' y
          rw [heq]
          exact continuousAt_const.mul
            ((continuous_norm.continuousAt).rpow_const (Or.inl (norm_ne_zero_iff.mpr hx)))
      refine hcont.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact (rieszKernel_of_ne_zero s hy).symm

/-- Lower semicontinuity of `rieszKernel s`. -/
theorem lowerSemicontinuous_rieszKernel {d : ℕ} (s : ℝ) :
    LowerSemicontinuous (rieszKernel (d := d) s) :=
  (continuous_rieszKernel s).lowerSemicontinuous

/-- Measurability of `rieszKernel s`. -/
theorem measurable_rieszKernel {d : ℕ} (s : ℝ) : Measurable (rieszKernel (d := d) s) :=
  (lowerSemicontinuous_rieszKernel s).measurable

/-- Measurability of `rieszKernelReal s`. -/
theorem measurable_rieszKernelReal {d : ℕ} (s : ℝ) : Measurable (rieszKernelReal (d := d) s) := by
  by_cases hs : s = 0
  · subst hs
    have heq : rieszKernelReal (d := d) 0 = fun x ↦ -Real.log ‖x‖ := by
      funext x; exact rieszKernelReal_zero x
    rw [heq]; fun_prop
  · have heq : rieszKernelReal (d := d) s = fun x ↦ (1 / s) * ‖x‖ ^ (-s) := by
      funext x; exact rieszKernelReal_of_ne_zero hs x
    rw [heq]; fun_prop

/-- Lower semicontinuity of `quadPotential C`. -/
theorem lowerSemicontinuous_quadPotential {d : ℕ} (C : ℝ) :
    LowerSemicontinuous (quadPotential (d := d) C) := by
  have heq : quadPotential (d := d) C = fun x ↦ ((C * ‖x‖ ^ 2 : ℝ) : EReal) := by
    funext x; exact quadPotential_def C x
  rw [heq]
  exact (EReal.continuous_coe_iff.mpr (continuous_const.mul (continuous_norm.pow 2)))
    |>.lowerSemicontinuous

/-- Measurability of `quadPotential C`. -/
theorem measurable_quadPotential {d : ℕ} (C : ℝ) : Measurable (quadPotential (d := d) C) :=
  (lowerSemicontinuous_quadPotential C).measurable

/-- Lower semicontinuity of `halfSpacePotential m s a`. -/
theorem lowerSemicontinuous_halfSpacePotential (m : ℕ) (s a : ℝ) :
    LowerSemicontinuous (halfSpacePotential m s a) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  by_cases hy : y = ⊤
  · subst hy
    have : halfSpacePotential m s a ⁻¹' Ioi ⊤ = ∅ := by ext x; simp
    rw [this]; exact isOpen_empty
  · have hset : halfSpacePotential m s a ⁻¹' Ioi y =
        {x | x (Fin.last m) < a} ∪
          (quadPotential (d := m + 1) (quadConst (m + 1) s) ⁻¹' Ioi y) := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_union, mem_ofPred_eq, quadPotential_def]
      by_cases hxa : a ≤ x (Fin.last m)
      · rw [halfSpacePotential_of_ge hxa]
        simp [not_lt.mpr hxa]
      · have hlt : x (Fin.last m) < a := not_le.mp hxa
        rw [halfSpacePotential_of_lt hlt]
        simp [hlt, lt_top_iff_ne_top.mpr hy]
    rw [hset]
    exact (isOpen_lt (EuclideanSpace.proj (Fin.last m)).continuous continuous_const).union
      ((lowerSemicontinuous_iff_isOpen_preimage.mp
        (lowerSemicontinuous_quadPotential (d := m + 1) (quadConst (m + 1) s))) y)

/-- Measurability of `halfSpacePotential m s a`. -/
theorem measurable_halfSpacePotential (m : ℕ) (s a : ℝ) :
    Measurable (halfSpacePotential m s a) :=
  (lowerSemicontinuous_halfSpacePotential m s a).measurable

private lemma norm_sub_sq_le_two_mul_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have h2 : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y]) h1
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma rpow_le_eps_mul_sq_add {p ε r : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hε : 0 < ε)
    (hr : 0 ≤ r) : r ^ p ≤ ε * r ^ 2 + (1 / ε) ^ (p / (2 - p)) := by
  set R := (1 / ε) ^ (1 / (2 - p))
  have hRpos : 0 < R := Real.rpow_pos_of_pos (div_pos one_pos hε) _
  have hRp : R ^ p = (1 / ε) ^ (p / (2 - p)) := by
    rw [← Real.rpow_mul (div_pos one_pos hε).le]; congr 1; ring
  have hR2p : R ^ (2 - p) = 1 / ε := by
    rw [← Real.rpow_mul (div_pos one_pos hε).le, one_div_mul_cancel (by linarith), Real.rpow_one]
  by_cases hle : r ≤ R
  · have h1 : r ^ p ≤ R ^ p := Real.rpow_le_rpow hr hle hp0.le
    rw [hRp] at h1
    nlinarith [sq_nonneg r]
  · have hlt : R < r := not_le.mp hle
    have h2 : r ^ p * R ^ (2 - p) ≤ r ^ p * r ^ (2 - p) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hRpos.le hlt.le (by linarith))
        (Real.rpow_nonneg hr p)
    rw [← Real.rpow_add (hRpos.trans hlt), show p + (2 - p) = (2 : ℝ) by ring,
      Real.rpow_two, hR2p, mul_one_div, div_le_iff₀ hε] at h2
    have h4 : 0 ≤ (1 / ε) ^ (p / (2 - p)) := Real.rpow_nonneg (div_pos one_pos hε).le _
    linarith

/-- For any `s > -2` and any `δ > 0`, the Riesz kernel satisfies the quadratic lower bound
`g_s(x - y) ≥ -δ (‖x‖^2 + ‖y‖^2) - M`. -/
theorem rieszKernel_lower_bound {d : ℕ} {s δ : ℝ} (hs : -2 < s) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      ((-δ * (‖x‖ ^ 2 + ‖y‖ ^ 2) - M : ℝ) : EReal) ≤ rieszKernel s (x - y) := by
  by_cases hpos : 0 < s
  · refine ⟨0, le_rfl, fun x y ↦ ?_⟩
    by_cases hxy : x - y = 0
    · rw [hxy, rieszKernel_zero_of_nonneg hpos.le]; exact le_top
    · rw [rieszKernel_of_ne_zero s hxy, rieszKernelReal_of_ne_zero hpos.ne', EReal.coe_le_coe_iff]
      have h1 : 0 ≤ (1 / s) * ‖x - y‖ ^ (-s) := by positivity
      have h2 : -δ * (‖x‖ ^ 2 + ‖y‖ ^ 2) - 0 ≤ 0 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
      linarith
  · by_cases hs0 : s = 0
    · subst hs0
      refine ⟨max (-(1 + Real.log δ) / 2) 0, le_max_right _ _, fun x y ↦ ?_⟩
      by_cases hxy : x - y = 0
      · rw [hxy, rieszKernel_zero_of_nonneg le_rfl]; exact le_top
      · rw [rieszKernel_of_ne_zero 0 hxy, rieszKernelReal_zero, EReal.coe_le_coe_iff]
        have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
        have hlog_le : Real.log (δ * ‖x - y‖ ^ 2) ≤ δ * ‖x - y‖ ^ 2 - 1 :=
          Real.log_le_sub_one_of_pos (mul_pos hδ (sq_pos_of_pos hr))
        rw [Real.log_mul hδ.ne' (sq_pos_of_pos hr).ne', Real.log_pow] at hlog_le
        have hsq := norm_sub_sq_le_two_mul_add x y
        have hM : -(1 + Real.log δ) / 2 ≤ max (-(1 + Real.log δ) / 2) 0 := le_max_left _ _
        push_cast at hlog_le
        nlinarith
    · have hneg : s < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs0
      set p := -s
      have hp0 : 0 < p := by linarith
      have hp2 : p < 2 := by linarith
      set ε := δ * p / 2
      have hε : 0 < ε := by positivity
      refine ⟨(1 / p) * (1 / ε) ^ (p / (2 - p)), by positivity, fun x y ↦ ?_⟩
      rw [rieszKernel_of_neg hneg, rieszKernelReal_of_ne_zero hneg.ne, EReal.coe_le_coe_iff]
      have hpow := rpow_le_eps_mul_sq_add hp0 hp2 hε (norm_nonneg (x - y))
      have hsq := norm_sub_sq_le_two_mul_add x y
      have hinv : 1 / s = -(1 / p) := by simp only [p]; field_simp [hneg.ne]
      rw [hinv]
      have hmul : (1 / p) * ‖x - y‖ ^ p ≤
          (1 / p) * (ε * ‖x - y‖ ^ 2 + (1 / ε) ^ (p / (2 - p))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      have hεp : (1 / p) * ε = δ / 2 := by simp only [ε]; field_simp [hp0.ne']
      nlinarith

/-- Quadratic coercivity of the symmetrized Riesz energy kernel `K_V(x, y)` whenever `s > -2` and
`V(x) ≥ C ‖x‖^2` (`C > 0`). -/
theorem rieszKernel_add_potential_coercive {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV : ∀ x, quadPotential C x ≤ V x) :
    ∃ c₁ > 0, ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      ((c₁ * (‖x‖ ^ 2 + ‖y‖ ^ 2) - c₂ : ℝ) : EReal) ≤
        rieszKernel s (x - y) + ((1 / 2 : ℝ) : EReal) * (V x + V y) := by
  obtain ⟨M, hM0, hM⟩ := rieszKernel_lower_bound (d := d) hs (show 0 < C / 4 by linarith)
  refine ⟨C / 4, by linarith, M, hM0, fun x y ↦ ?_⟩
  have hVx : ((C * ‖x‖ ^ 2 : ℝ) : EReal) ≤ V x := by simpa [quadPotential_def] using hV x
  have hVy : ((C * ‖y‖ ^ 2 : ℝ) : EReal) ≤ V y := by simpa [quadPotential_def] using hV y
  have hVsum : (((C / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) : ℝ) : EReal) ≤
      ((1 / 2 : ℝ) : EReal) * (V x + V y) := by
    have h1 : ((C * ‖x‖ ^ 2 + C * ‖y‖ ^ 2 : ℝ) : EReal) ≤ V x + V y := by
      rw [EReal.coe_add]; exact add_le_add hVx hVy
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : EReal) ≤ ((1 / 2 : ℝ) : EReal) by norm_num)
    refine le_trans ?_ h2
    rw [← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr (by ring_nf; rfl)
  refine le_trans ?_ (add_le_add (hM x y) hVsum)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  ring_nf; rfl

/-- Measurability of the symmetrized Riesz energy integrand `K_V`. -/
theorem measurable_symmKernel {d : ℕ} (s : ℝ)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV : Measurable V) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2)) :=
  ((measurable_rieszKernel s).comp (measurable_fst.sub measurable_snd)).add
    (measurable_const.mul ((hV.comp measurable_fst).add (hV.comp measurable_snd)))

private lemma rieszEnergy_finite_properties {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hfin : rieszEnergy s V μ ≠ ⊤) :
    Integrable (fun x ↦ ‖x‖ ^ 2) μ ∧
      μ {x | V x = ⊤} = 0 ∧
      Integrable (fun x ↦ (V x).toReal) μ ∧
      (∀ᵐ p ∂(μ.prod μ), rieszKernel s (p.1 - p.2) ≠ ⊤) ∧
      Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod μ) ∧
      rieszEnergy s V μ =
        ((∫ p, rieszKernelReal s (p.1 - p.2) ∂(μ.prod μ) + ∫ x, (V x).toReal ∂μ : ℝ) : EReal) := by
  obtain ⟨c₁, hc₁, c₂, _, hcoerc⟩ := rieszKernel_add_potential_coercive hs hC hV
  let K : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EReal :=
    fun p ↦ rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2)
  have hK_meas : Measurable K := measurable_symmKernel s hV_meas
  have hK_lb : ∀ p, ((-c₂ : ℝ) : EReal) ≤ K p := fun p ↦ by
    refine le_trans ?_ (hcoerc p.1 p.2)
    rw [EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
  have hK_ne : erealIntegral (μ.prod μ) K ≠ ⊤ := by rwa [← rieszEnergy_def]
  obtain ⟨hK_top, hK_int⟩ := integrable_of_erealIntegral_ne_top (μ.prod μ) hK_meas.aemeasurable
    hK_lb hK_ne
  have hV_nonneg : ∀ x, (0 : EReal) ≤ V x := fun x ↦ by
    refine le_trans ?_ (hV x)
    rw [quadPotential_def, ← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
  have hV_ne_bot : ∀ x, V x ≠ ⊥ := fun x h ↦
    absurd (h ▸ hV_nonneg x) (not_le_of_gt (EReal.bot_lt_coe 0))
  have hK_parts : ∀ᵐ p ∂(μ.prod μ),
      rieszKernel s (p.1 - p.2) ≠ ⊤ ∧ V p.1 ≠ ⊤ ∧ V p.2 ≠ ⊤ := by
    filter_upwards [hK_top] with p hp
    have hVsum_nb : ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) ≠ ⊥ := by
      have hnn : (0 : EReal) ≤ ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) :=
        mul_nonneg (by norm_num) (add_nonneg (hV_nonneg p.1) (hV_nonneg p.2))
      intro hbot; exact absurd (hbot ▸ hnn) (not_le_of_gt (EReal.bot_lt_coe 0))
    have hhalf_pos : (0 : EReal) < ((1 / 2 : ℝ) : EReal) := by norm_num
    have h1 : rieszKernel s (p.1 - p.2) ≠ ⊤ := by
      intro htop; apply hp
      change rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) = ⊤
      rw [htop, EReal.top_add_of_ne_bot hVsum_nb]
    have h2 : V p.1 ≠ ⊤ := by
      intro htop; apply hp
      change rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) = ⊤
      rw [htop, EReal.top_add_of_ne_bot (hV_ne_bot p.2), EReal.mul_top_of_pos hhalf_pos,
        EReal.add_top_of_ne_bot (rieszKernel_ne_bot _ _)]
    have h3 : V p.2 ≠ ⊤ := by
      intro htop; apply hp
      change rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) = ⊤
      rw [htop, EReal.add_top_of_ne_bot (hV_ne_bot p.1), EReal.mul_top_of_pos hhalf_pos,
        EReal.add_top_of_ne_bot (rieszKernel_ne_bot _ _)]
    exact ⟨h1, h2, h3⟩
  have hV_ae_top : ∀ᵐ x ∂μ, V x ≠ ⊤ := by
    have hprod := Measure.ae_ae_of_ae_prod (hK_parts.mono fun _ h ↦ h.2.1)
    filter_upwards [hprod] with x hx
    exact hx.exists.choose_spec
  have hV_null : μ {x | V x = ⊤} = 0 := by
    rw [ae_iff] at hV_ae_top
    simpa only [Classical.not_not] using hV_ae_top
  have hnorm_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) (μ.prod μ) := by
    refine Integrable.mono' ((hK_int.add (integrable_const c₂)).div_const c₁) (by fun_prop) ?_
    filter_upwards [hK_top] with p hpt
    have hpb : K p ≠ ⊥ := fun h ↦ absurd (h ▸ hK_lb p) (not_le_of_gt (EReal.bot_lt_coe (-c₂)))
    have hle : c₁ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) - c₂ ≤ (K p).toReal := by
      have h1 : ((c₁ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) - c₂ : ℝ) : EReal) ≤ K p := hcoerc p.1 p.2
      rwa [← EReal.coe_toReal hpt hpb, EReal.coe_le_coe_iff] at h1
    rw [Real.norm_of_nonneg (by positivity), le_div_iff₀ hc₁]
    dsimp only [Pi.add_apply]; linarith
  have hnorm_int : Integrable (fun x ↦ ‖x‖ ^ 2) μ := by
    have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ ^ 2) (μ.prod μ) :=
      hnorm_prod.mono' (by fun_prop) (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg ‖p.2‖])
    exact h1.prod_left_ae.exists.choose_spec
  have hK_toReal_ae : ∀ᵐ p ∂(μ.prod μ),
      (K p).toReal =
        rieszKernelReal s (p.1 - p.2) + (1 / 2) * ((V p.1).toReal + (V p.2).toReal) := by
    filter_upwards [hK_parts] with p ⟨hk, hv1, hv2⟩
    have hKeq : K p = ((rieszKernelReal s (p.1 - p.2) +
        (1 / 2) * ((V p.1).toReal + (V p.2).toReal) : ℝ) : EReal) := by
      change rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) = _
      conv_lhs =>
        rw [rieszKernel_eq_coe_of_ne_top hk, ← EReal.coe_toReal hv1 (hV_ne_bot p.1),
          ← EReal.coe_toReal hv2 (hV_ne_bot p.2), ← EReal.coe_add, ← EReal.coe_mul,
          ← EReal.coe_add]
    rw [hKeq, EReal.toReal_coe]
  obtain ⟨M, _, hM⟩ := rieszKernel_lower_bound (d := d) hs one_pos
  have hV_prod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (V p.1).toReal) (μ.prod μ) := by
    have hdom := ((hK_int.add hnorm_prod).add (integrable_const M)).const_mul 2
    refine hdom.mono' ((hV_meas.ereal_toReal.comp measurable_fst).aestronglyMeasurable) ?_
    filter_upwards [hK_parts, hK_toReal_ae] with p ⟨hk, _, _⟩ hKeq
    have hV1nn : 0 ≤ (V p.1).toReal := EReal.toReal_nonneg (hV_nonneg p.1)
    have hV2nn : 0 ≤ (V p.2).toReal := EReal.toReal_nonneg (hV_nonneg p.2)
    have hklb : -(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) - M ≤ rieszKernelReal s (p.1 - p.2) := by
      have := hM p.1 p.2
      rw [rieszKernel_eq_coe_of_ne_top hk, EReal.coe_le_coe_iff] at this
      linarith
    rw [Real.norm_of_nonneg hV1nn]
    dsimp only [Pi.add_apply]; linarith
  have hV_int : Integrable (fun x ↦ (V x).toReal) μ := hV_prod_int.prod_left_ae.exists.choose_spec
  have hV_prod2_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (V p.2).toReal) (μ.prod μ) :=
    hV_int.comp_snd μ
  have hV_half_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ((V p.1).toReal + (V p.2).toReal)) (μ.prod μ) :=
    (hV_prod_int.add hV_prod2_int).const_mul (1 / 2)
  have hg_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod μ) := by
    refine (hK_int.sub hV_half_int).congr ?_
    filter_upwards [hK_toReal_ae] with p hp
    dsimp only [Pi.sub_apply]; linarith
  have henergy : rieszEnergy s V μ =
      ((∫ p, rieszKernelReal s (p.1 - p.2) ∂(μ.prod μ) + ∫ x, (V x).toReal ∂μ : ℝ) : EReal) := by
    rw [rieszEnergy_def,
      erealIntegral_of_integrable (μ.prod μ)
        (ae_of_all _ fun p h ↦ absurd (h ▸ hK_lb p) (not_le_of_gt (EReal.bot_lt_coe (-c₂))))
        hK_top hK_int]
    congr 1
    rw [integral_congr_ae hK_toReal_ae, integral_add hg_int hV_half_int,
      integral_const_mul, integral_add hV_prod_int hV_prod2_int,
      integral_prod _ hV_prod_int, integral_prod _ hV_prod2_int]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  exact ⟨hnorm_int, hV_null, hV_int, hK_parts.mono fun _ h ↦ h.1, hg_int, henergy⟩

/-- Any probability measure with finite Riesz energy under a quadratically coercive potential has
finite second moment. -/
theorem integrable_norm_sq_of_rieszEnergy_ne_top {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hfin : rieszEnergy s V μ ≠ ⊤) : Integrable (fun x ↦ ‖x‖ ^ 2) μ :=
  (rieszEnergy_finite_properties hs hC hV_meas hV hfin).1

/-- Any probability measure with finite Riesz energy puts zero mass on `{V = ⊤}`. -/
theorem measure_potential_eq_top_of_rieszEnergy_ne_top {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hfin : rieszEnergy s V μ ≠ ⊤) : μ {x | V x = ⊤} = 0 :=
  (rieszEnergy_finite_properties hs hC hV_meas hV hfin).2.1

/-- Any probability measure with finite Riesz energy has integrable external potential
`x ↦ (V x).toReal`. -/
theorem integrable_potential_toReal_of_rieszEnergy_ne_top {d : ℕ} {s C : ℝ} (hs : -2 < s)
    (hC : 0 < C) {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hfin : rieszEnergy s V μ ≠ ⊤) : Integrable (fun x ↦ (V x).toReal) μ :=
  (rieszEnergy_finite_properties hs hC hV_meas hV hfin).2.2.1

/-- Any probability measure with finite Riesz energy has `rieszKernel s (p.1 - p.2) ≠ ⊤` a.e. on
`μ × μ`. -/
theorem ae_rieszKernel_ne_top_self_of_rieszEnergy_ne_top {d : ℕ} {s C : ℝ} (hs : -2 < s)
    (hC : 0 < C) {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hfin : rieszEnergy s V μ ≠ ⊤) :
    ∀ᵐ p ∂(μ.prod μ), rieszKernel s (p.1 - p.2) ≠ ⊤ :=
  (rieszEnergy_finite_properties hs hC hV_meas hV hfin).2.2.2.1

/-- Any probability measure with finite Riesz energy has integrable Riesz interaction kernel on
`μ × μ`. -/
theorem integrable_rieszKernelReal_self_of_rieszEnergy_ne_top {d : ℕ} {s C : ℝ} (hs : -2 < s)
    (hC : 0 < C) {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hfin : rieszEnergy s V μ ≠ ⊤) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      rieszKernelReal s (p.1 - p.2)) (μ.prod μ) :=
  (rieszEnergy_finite_properties hs hC hV_meas hV hfin).2.2.2.2.1

/-- Splitting of finite Riesz energy `I_V[μ]` into the Bochner double interaction integral plus the
external potential integral. -/
theorem rieszEnergy_eq_coe_integral_add {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hfin : rieszEnergy s V μ ≠ ⊤) :
    rieszEnergy s V μ =
      ((∫ p, rieszKernelReal s (p.1 - p.2) ∂(μ.prod μ) + ∫ x, (V x).toReal ∂μ : ℝ) : EReal) :=
  (rieszEnergy_finite_properties hs hC hV_meas hV hfin).2.2.2.2.2

/-! ### Section 2: Portmanteau and existence of equilibrium measures -/

/-- Portmanteau lower semicontinuity for nonnegative lower semicontinuous `f : X → ℝ≥0∞` under
weak convergence of probability measures on a pseudometric space. -/
theorem lintegral_le_liminf_of_tendsto_probabilityMeasure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    ∫⁻ x, f x ∂(μ : Measure X) ≤
      atTop.liminf (fun n ↦ ∫⁻ x, f x ∂(μs n : Measure X)) := by
  have hsup : ∀ x, f x = ⨆ k : ℕ, min (f x) (k : ℝ≥0∞) := fun x ↦ by
    apply le_antisymm
    · rcases eq_or_ne (f x) ⊤ with htop | hne
      · rw [htop]; simp only [min_eq_right le_top, ENNReal.iSup_natCast, le_refl]
      · obtain ⟨k, hk⟩ := exists_nat_gt (f x).toReal
        refine le_iSup_of_le k ?_
        have hfk : f x ≤ (k : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hk.le
        rw [min_eq_left hfk]
    · exact iSup_le fun k ↦ min_le_left _ _
  have hmono : Monotone fun k : ℕ ↦ fun x ↦ min (f x) (k : ℝ≥0∞) := fun j k hjk x ↦
    min_le_min_left _ (Nat.cast_le.mpr hjk)
  have hmeas_k : ∀ k : ℕ, Measurable fun x ↦ min (f x) (k : ℝ≥0∞) := fun k ↦
    hf.measurable.min measurable_const
  calc ∫⁻ x, f x ∂(μ : Measure X)
      = ∫⁻ x, ⨆ k : ℕ, min (f x) (k : ℝ≥0∞) ∂(μ : Measure X) := by
        simp_rw [← hsup]
    _ = ⨆ k : ℕ, ∫⁻ x, min (f x) (k : ℝ≥0∞) ∂(μ : Measure X) :=
        lintegral_iSup hmeas_k hmono
    _ ≤ atTop.liminf (fun n ↦ ∫⁻ x, f x ∂(μs n : Measure X)) := by
        refine iSup_le fun k ↦ ?_
        let g : X → ℝ := fun x ↦ (min (f x) (k : ℝ≥0∞)).toReal
        have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ ENNReal.toReal_nonneg
        have hg_eq : ∀ x, min (f x) (k : ℝ≥0∞) = ENNReal.ofReal (g x) := fun x ↦
          (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top k)
            (min_le_right _ _))).symm
        have hg_meas : Measurable g := (hmeas_k k).ennreal_toReal
        have h_open : ∀ t : ℝ, IsOpen {x | t < g x} := fun t ↦ by
          by_cases ht0 : t < 0
          · have : {x | t < g x} = Set.univ :=
              Set.eq_univ_iff_forall.mpr fun x ↦ lt_of_lt_of_le ht0 (hg_nn x)
            rw [this]; exact isOpen_univ
          · by_cases htk : t < (k : ℝ)
            · have : {x | t < g x} = f ⁻¹' Ioi (ENNReal.ofReal t) := by
                ext x
                simp only [mem_ofPred_eq, mem_preimage, mem_Ioi, g]
                have hmin_ne : min (f x) (k : ℝ≥0∞) ≠ ⊤ :=
                  ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (min_le_right _ _)
                rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg (not_lt.mp ht0),
                  ENNReal.ofReal_toReal hmin_ne, lt_min_iff]
                have htk' : ENNReal.ofReal t < (k : ℝ≥0∞) := by
                  rw [← ENNReal.ofReal_natCast]
                  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [not_lt.mp ht0])).mpr htk
                exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, htk'⟩⟩
              rw [this]
              exact (lowerSemicontinuous_iff_isOpen_preimage.mp hf) _
            · have : {x | t < g x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
                have hle : g x ≤ (k : ℝ) := by
                  have h1 := ENNReal.toReal_mono (ENNReal.natCast_ne_top k)
                    (min_le_right (f x) (k : ℝ≥0∞))
                  simpa [g] using h1
                linarith [mem_ofPred_eq.mp hx, not_lt.mp htk]
              rw [this]; exact isOpen_empty
        have hstep1 : ∫⁻ x, ENNReal.ofReal (g x) ∂(μ : Measure X) ≤
            atTop.liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (g x) ∂(μs n : Measure X)) := by
          simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hg_nn)
            hg_meas.aemeasurable]
          calc ∫⁻ t in Ioi (0 : ℝ), (μ : Measure X) {x | t < g x}
              ≤ ∫⁻ t in Ioi (0 : ℝ),
                  atTop.liminf (fun n ↦ (μs n : Measure X) {x | t < g x}) :=
                lintegral_mono fun t ↦
                  ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ (h_open t)
            _ ≤ atTop.liminf (fun n ↦ ∫⁻ t in Ioi (0 : ℝ),
                  (μs n : Measure X) {x | t < g x}) :=
                lintegral_liminf_le fun n ↦ Antitone.measurable fun s t hst ↦
                  measure_mono fun x hx ↦ lt_of_le_of_lt hst hx
        simp_rw [hg_eq]
        exact hstep1.trans (Filter.liminf_le_liminf (Eventually.of_forall fun n ↦
          lintegral_mono fun x ↦ by rw [← hg_eq x]; exact min_le_left _ _))

private lemma ereal_coe_add_lt_add {a b : ℝ} {u v : EReal}
    (hu : (a : EReal) < u) (hv : (b : EReal) < v) :
    ((a + b : ℝ) : EReal) < u + v := by
  induction u using EReal.rec with
  | bot => exact absurd hu (not_lt_of_ge bot_le)
  | top =>
    induction v using EReal.rec with
    | bot => exact absurd hv (not_lt_of_ge bot_le)
    | top => rw [EReal.top_add_top]; exact EReal.coe_lt_top _
    | coe w => rw [EReal.top_add_coe]; exact EReal.coe_lt_top _
  | coe z =>
    induction v using EReal.rec with
    | bot => exact absurd hv (not_lt_of_ge bot_le)
    | top => rw [EReal.coe_add_top]; exact EReal.coe_lt_top _
    | coe w =>
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith [EReal.coe_lt_coe_iff.mp hu, EReal.coe_lt_coe_iff.mp hv]

private lemma lowerSemicontinuous_ereal_add {X : Type*} [TopologicalSpace X]
    {f g : X → EReal} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hfb : ∀ x, f x ≠ ⊥) (hgb : ∀ x, g x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ f x + g x) := by
  intro x y hy
  cases y with
  | top => exact absurd hy (not_lt_of_ge le_top)
  | bot =>
    filter_upwards with z
    induction hfz : f z using EReal.rec with
    | bot => exact absurd hfz (hfb z)
    | top =>
      induction hgz : g z using EReal.rec with
      | bot => exact absurd hgz (hgb z)
      | top => simp
      | coe w => simp
    | coe v =>
      induction hgz : g z using EReal.rec with
      | bot => exact absurd hgz (hgb z)
      | top => simp
      | coe w => rw [← EReal.coe_add]; exact EReal.bot_lt_coe _
  | coe r =>
    have hsplit : ∃ a b : ℝ, r < a + b ∧ (a : EReal) < f x ∧ (b : EReal) < g x := by
      induction hfx : f x using EReal.rec with
      | bot => exact absurd hfx (hfb x)
      | top =>
        induction hgx : g x using EReal.rec with
        | bot => exact absurd hgx (hgb x)
        | top => exact ⟨r, 1, by linarith, EReal.coe_lt_top _, EReal.coe_lt_top _⟩
        | coe w =>
          exact ⟨r - w + 2, w - 1, by linarith, EReal.coe_lt_top _,
            EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | coe v =>
        induction hgx : g x using EReal.rec with
        | bot => exact absurd hgx (hgb x)
        | top =>
          exact ⟨v - 1, r - v + 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith),
            EReal.coe_lt_top _⟩
        | coe w =>
          have hlt : r < v + w := by
            have h1 : (r : EReal) < (v : EReal) + (w : EReal) := by
              simpa [hfx, hgx] using hy
            rwa [← EReal.coe_add, EReal.coe_lt_coe_iff] at h1
          exact ⟨v - (v + w - r) / 3, w - (v + w - r) / 3, by linarith,
            EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    obtain ⟨a, b, hab, ha, hb⟩ := hsplit
    filter_upwards [hf x a ha, hg x b hb] with z hfz hgz
    exact (EReal.coe_lt_coe_iff.mpr hab).trans (ereal_coe_add_lt_add hfz hgz)

private lemma lowerSemicontinuous_sub_toENNReal {X : Type*} [TopologicalSpace X]
    {f : X → EReal} (hf : LowerSemicontinuous f) (m : ℝ) :
    LowerSemicontinuous (fun x ↦ (f x - (m : EReal)).toENNReal) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro t
  cases t with
  | top =>
    have : (fun x ↦ (f x - (m : EReal)).toENNReal) ⁻¹' Ioi ⊤ = ∅ := by ext x; simp
    rw [this]; exact isOpen_empty
  | coe r =>
    have hset : (fun x ↦ (f x - (m : EReal)).toENNReal) ⁻¹' Ioi (r : ℝ≥0∞) =
        f ⁻¹' Ioi (((m + (r : ℝ) : ℝ) : EReal)) := by
      ext x
      simp only [mem_preimage, mem_Ioi]
      induction hfx : f x using EReal.rec with
      | bot =>
        have hbot : (⊥ : EReal) - (m : EReal) = ⊥ := by
          rw [sub_eq_add_neg, EReal.bot_add]
        simp [hbot]
      | top =>
        rw [EReal.top_sub_coe, EReal.toENNReal_top]
        exact ⟨fun _ ↦ EReal.coe_lt_top _, fun _ ↦ ENNReal.coe_lt_top⟩
      | coe v =>
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal, EReal.coe_lt_coe_iff]
        constructor
        · intro h
          have h1 : (r : ℝ) < v - m := by
            by_contra hle
            have hle' : ENNReal.ofReal (v - m) ≤ (r : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_coe_nnreal]
              exact ENNReal.ofReal_le_ofReal (not_lt.mp hle)
            exact not_lt_of_ge hle' h
          linarith
        · intro h
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [r.coe_nonneg])).mpr (by linarith)
    rw [hset]
    exact (lowerSemicontinuous_iff_isOpen_preimage.mp hf) _

private lemma lowerSemicontinuous_mul_const_ereal {X : Type*} [TopologicalSpace X]
    {f : X → EReal} (hf : LowerSemicontinuous f) {c : ℝ} (hc : 0 < c) :
    LowerSemicontinuous (fun x ↦ (c : EReal) * f x) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  cases y with
  | top =>
    have : (fun x ↦ (c : EReal) * f x) ⁻¹' Ioi ⊤ = ∅ := by ext x; simp
    rw [this]; exact isOpen_empty
  | bot =>
    have hset : (fun x ↦ (c : EReal) * f x) ⁻¹' Ioi ⊥ = f ⁻¹' Ioi ⊥ := by
      ext x
      simp only [mem_preimage, mem_Ioi]
      induction f x using EReal.rec with
      | bot => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)]
      | top => simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]
      | coe v =>
        rw [← EReal.coe_mul]
        exact ⟨fun _ ↦ EReal.bot_lt_coe _, fun _ ↦ EReal.bot_lt_coe _⟩
    rw [hset]
    exact (lowerSemicontinuous_iff_isOpen_preimage.mp hf) ⊥
  | coe r =>
    have hset : (fun x ↦ (c : EReal) * f x) ⁻¹' Ioi (r : EReal) =
        f ⁻¹' Ioi ((r / c : ℝ) : EReal) := by
      ext x
      simp only [mem_preimage, mem_Ioi]
      induction f x using EReal.rec with
      | bot => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)]
      | top => simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc), EReal.coe_lt_top]
      | coe v =>
        rw [← EReal.coe_mul, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, div_lt_iff₀ hc]
        ring_nf
    rw [hset]
    exact (lowerSemicontinuous_iff_isOpen_preimage.mp hf) _

/-- The normalized Lebesgue measure on any open ball `Metric.ball x₀ δ` (`δ > 0`) in `ℝ^d`
(`d ≥ 1`) has finite Riesz energy whenever `s < d` and `V` is bounded above on the ball. -/
theorem rieszEnergy_ball_ne_top {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : s < d)
    {V : EuclideanSpace ℝ (Fin d) → EReal}
    {x₀ : EuclideanSpace ℝ (Fin d)} {δ M_V : ℝ} (hδ : 0 < δ)
    (hV_ub : ∀ x ∈ Metric.ball x₀ δ, V x ≤ (M_V : EReal)) :
    let μ := (volume (Metric.ball x₀ δ))⁻¹ • volume.restrict (Metric.ball x₀ δ)
    IsProbabilityMeasure μ ∧ rieszEnergy s V μ ≠ ⊤ := by
  intro μ
  have hvol_pos : 0 < volume (Metric.ball x₀ δ) := measure_ball_pos volume x₀ hδ
  have hvol_ne_top : volume (Metric.ball x₀ δ) ≠ ⊤ := measure_ball_lt_top.ne
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp [μ, ENNReal.inv_mul_cancel hvol_pos.ne' hvol_ne_top]
  refine ⟨hprob, ?_⟩
  rw [rieszEnergy_def, erealIntegral_def]
  have hne_top_pos : ∫⁻ p, (rieszKernel s (p.1 - p.2) +
      ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2)).toENNReal ∂(μ.prod μ) ≠ ⊤ := by
    have hker_int : ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * δ),
        (rieszKernel s z).toENNReal ∂volume < ⊤ := by
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
        have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
        infer_instance
      have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d :=
        finrank_euclideanSpace_fin
      by_cases hneg : s < 0
      · have h0 : ∀ z, (rieszKernel (d := d) s z).toENNReal = 0 := fun z ↦ by
          rw [rieszKernel_of_neg hneg, rieszKernelReal_of_ne_zero hneg.ne, EReal.real_coe_toENNReal]
          exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonneg_of_nonpos zero_le_one hneg.le)
            (Real.rpow_nonneg (norm_nonneg z) _))
        simp [h0]
      · have hs0 : 0 ≤ s := not_lt.mp hneg
        have hdom_rpow : ∀ {α : ℝ}, 0 < α → α < d →
            IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-α))
              (Metric.ball 0 (2 * δ)) volume := fun {α} hα0 hαd ↦ by
          have hsub := (TauCeti.integrableOn_fun_norm_sub_addHaar
            (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
            (f := fun r : ℝ ↦ r ^ (-α)) (c := 0) (r := 2 * δ)).mpr
          simp only [sub_zero] at hsub
          refine hsub ?_
          have hint_Ioo : IntegrableOn (fun y : ℝ ↦ y ^ ((d : ℝ) - 1 - α))
              (Ioo 0 (2 * δ)) volume :=
            (intervalIntegral.intervalIntegrable_rpow'
              (r := (d : ℝ) - 1 - α) (a := 0) (b := 2 * δ) (by linarith)).1.mono_set
              Ioo_subset_Ioc_self
          refine hint_Ioo.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
          have hexp : (d : ℝ) - 1 - α = ((d - 1 : ℕ) : ℝ) + -α := by
            rw [Nat.cast_sub hd, Nat.cast_one]; ring
          rw [hfinrank, smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hy.1, hexp]
        rcases eq_or_lt_of_le hs0 with rfl | hpos
        · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
          have hint := hdom_rpow (α := 1 / 2) (by norm_num) (by linarith)
          refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hint.const_mul 2).hasFiniteIntegral
          have h0_null : volume ({(0 : EuclideanSpace ℝ (Fin d))} : Set _) = 0 :=
            measure_singleton 0
          filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h0_null)] with z hz
          have hz0 : z ≠ 0 := hz
          rw [rieszKernel_of_ne_zero 0 hz0, rieszKernelReal_zero, EReal.real_coe_toENNReal,
            ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          have hlog : -Real.log ‖z‖ ≤ 2 * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
            have h1 : Real.log (‖z‖ ^ (-(1 / 2 : ℝ))) ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) :=
              (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr _)).trans (by linarith)
            rw [Real.log_rpow hr] at h1
            linarith
          exact hlog.trans (le_abs_self _)
        · have hint := hdom_rpow hpos hs
          refine lt_of_le_of_lt (lintegral_mono_ae ?_)
            (hint.const_mul (1 / s)).hasFiniteIntegral
          have h0_null : volume ({(0 : EuclideanSpace ℝ (Fin d))} : Set _) = 0 :=
            measure_singleton 0
          filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h0_null)] with z hz
          have hz0 : z ≠ 0 := hz
          rw [rieszKernel_of_ne_zero s hz0, rieszKernelReal_of_ne_zero hpos.ne',
            EReal.real_coe_toENNReal, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    have hpt : ∀ p ∈ Metric.ball x₀ δ ×ˢ Metric.ball x₀ δ,
        (rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2)).toENNReal ≤
          (rieszKernel s (p.1 - p.2)).toENNReal + ENNReal.ofReal (max M_V 0) := by
      intro p ⟨hp1, hp2⟩
      have h1 : ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) ≤ ((max M_V 0 : ℝ) : EReal) := by
        have hs1 : V p.1 + V p.2 ≤ ((max M_V 0 + max M_V 0 : ℝ) : EReal) := by
          rw [EReal.coe_add]
          exact add_le_add
            ((hV_ub p.1 hp1).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
            ((hV_ub p.2 hp2).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
        have h2 := mul_le_mul_of_nonneg_left hs1
          (show (0 : EReal) ≤ ((1 / 2 : ℝ) : EReal) by norm_num)
        refine h2.trans ?_
        rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; ring_nf; rfl
      refine (EReal.toENNReal_le_toENNReal (add_le_add_right h1 _)).trans ?_
      induction hkx : rieszKernel s (p.1 - p.2) using EReal.rec with
      | bot => exact absurd hkx (rieszKernel_ne_bot _ _)
      | top => simp
      | coe r =>
        rw [← EReal.coe_add, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
        exact ENNReal.ofReal_add_le
    have hmem : ∀ᵐ x ∂μ, x ∈ Metric.ball x₀ δ := by
      rw [ae_iff]
      change μ (Metric.ball x₀ δ)ᶜ = 0
      simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball.compl,
        compl_inter_self, measure_empty, mul_zero]
    have hprod_ae : ∀ᵐ p ∂(μ.prod μ), p ∈ Metric.ball x₀ δ ×ˢ Metric.ball x₀ δ :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_ball.prod measurableSet_ball)).mpr
        (by filter_upwards [hmem] with x hx; filter_upwards [hmem] with y hy; exact ⟨hx, hy⟩)
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae (hprod_ae.mono hpt))
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    refine ENNReal.add_ne_top.mpr ⟨?_, ENNReal.ofReal_ne_top⟩
    have hm_ker : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (rieszKernel s (p.1 - p.2)).toENNReal) (μ.prod μ) :=
      ((measurable_rieszKernel s).comp (measurable_fst.sub measurable_snd)).ereal_toENNReal
        |>.aemeasurable
    rw [lintegral_prod _ hm_ker]
    have hinner : ∀ x ∈ Metric.ball x₀ δ,
        ∫⁻ y, (rieszKernel s (x - y)).toENNReal ∂μ ≤
          (volume (Metric.ball x₀ δ))⁻¹ *
            ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * δ),
              (rieszKernel s z).toENNReal ∂volume := by
      intro x hx
      rw [lintegral_smul_measure, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hsub : Metric.ball x₀ δ ⊆ Metric.ball x (2 * δ) := fun y hy ↦ by
        rw [Metric.mem_ball] at hx hy ⊢
        calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
          _ = dist y x₀ + dist x x₀ := by rw [dist_comm x₀ x]
          _ < δ + δ := add_lt_add hy hx
          _ = 2 * δ := by ring
      calc ∫⁻ y in Metric.ball x₀ δ, (rieszKernel s (x - y)).toENNReal ∂volume
          ≤ ∫⁻ y in Metric.ball x (2 * δ), (rieszKernel s (x - y)).toENNReal ∂volume :=
            lintegral_mono_set hsub
        _ = ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * δ),
              (rieszKernel s z).toENNReal ∂volume := by
            have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y)
                volume volume := Measure.measurePreserving_sub_left volume x
            have hpre : (fun y ↦ x - y) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * δ) =
                Metric.ball x (2 * δ) := by
              ext y; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
            rw [← hpre]
            exact hmp.setLIntegral_comp_preimage_emb
              (Homeomorph.subLeft x).measurableEmbedding
              (fun z ↦ (rieszKernel s z).toENNReal) (Metric.ball 0 (2 * δ))
    have hbound := lintegral_mono_ae (hmem.mono hinner)
    rw [lintegral_const, measure_univ, mul_one] at hbound
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hvol_pos.ne') hker_int.ne) hbound
  intro htop
  cases hb : ∫⁻ x, (-(rieszKernel s (x.1 - x.2) +
      ((1 / 2 : ℝ) : EReal) * (V x.1 + V x.2))).toENNReal ∂(μ.prod μ) with
  | top =>
    rw [ereal_coe_ennreal_eq_coe_toReal hne_top_pos, hb, EReal.coe_ennreal_top,
      sub_eq_add_neg, EReal.neg_top, EReal.add_bot] at htop
    exact bot_ne_top htop
  | coe r =>
    rw [ereal_coe_ennreal_eq_coe_toReal hne_top_pos, hb,
      ereal_coe_ennreal_eq_coe_toReal ENNReal.coe_ne_top, ← EReal.coe_sub] at htop
    exact EReal.coe_ne_top _ htop

/-- General existence of a Riesz equilibrium measure for any lower semicontinuous, quadratically
coercive potential `V` admitting at least one finite-energy probability measure. -/
theorem exists_isRieszEquilibriumMeasure_of_lsc {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_lsc : LowerSemicontinuous V)
    (hV : ∀ x, quadPotential C x ≤ V x)
    (hfin : ∃ μ₀ : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ₀ ∧ rieszEnergy s V μ₀ ≠ ⊤) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsRieszEquilibriumMeasure s V μ := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨c₁, hc₁, c₂, _, hcoerc⟩ := rieszKernel_add_potential_coercive hs hC hV
  have hV_meas : Measurable V := hV_lsc.measurable
  let K : E × E → EReal :=
    fun p ↦ rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2)
  have hK_meas : Measurable K := measurable_symmKernel s hV_meas
  have hK_lb : ∀ p, ((-c₂ : ℝ) : EReal) ≤ K p := fun p ↦ by
    refine le_trans ?_ (hcoerc p.1 p.2)
    rw [EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
  have hV_nonneg : ∀ x, (0 : EReal) ≤ V x := fun x ↦ by
    refine le_trans ?_ (hV x)
    rw [quadPotential_def, ← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
  have hV_nb : ∀ x, V x ≠ ⊥ := fun x h ↦
    absurd (h ▸ hV_nonneg x) (not_le_of_gt (EReal.bot_lt_coe 0))
  have hK_lsc : LowerSemicontinuous K := by
    have h1 : LowerSemicontinuous (fun p : E × E ↦ rieszKernel s (p.1 - p.2)) :=
      (lowerSemicontinuous_rieszKernel s).comp (continuous_fst.sub continuous_snd)
    have h2 : LowerSemicontinuous (fun p : E × E ↦ V p.1 + V p.2) :=
      lowerSemicontinuous_ereal_add (hV_lsc.comp continuous_fst) (hV_lsc.comp continuous_snd)
        (fun p ↦ hV_nb p.1) (fun p ↦ hV_nb p.2)
    have h3 : LowerSemicontinuous (fun p : E × E ↦ ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2)) :=
      lowerSemicontinuous_mul_const_ereal h2 (by norm_num)
    exact lowerSemicontinuous_ereal_add h1 h3 (fun p ↦ rieszKernel_ne_bot _ _) (fun p h ↦ by
      have hnn : (0 : EReal) ≤ ((1 / 2 : ℝ) : EReal) * (V p.1 + V p.2) :=
        mul_nonneg (by norm_num) (add_nonneg (hV_nonneg p.1) (hV_nonneg p.2))
      exact absurd (h ▸ hnn) (not_le_of_gt (EReal.bot_lt_coe 0)))
  have hI_lb : ∀ (μ : ProbabilityMeasure E),
      ((-c₂ : ℝ) : EReal) ≤ rieszEnergy s V (μ : Measure E) := fun μ ↦ by
    rw [rieszEnergy_def, erealIntegral_eq_add_lintegral_sub ((μ : Measure E).prod μ)
      hK_meas.aemeasurable hK_lb]
    calc ((-c₂ : ℝ) : EReal) = (0 : EReal) + ((-c₂ : ℝ) : EReal) := (zero_add _).symm
      _ ≤ _ := add_le_add_left (EReal.coe_ennreal_nonneg _) _
  set I_inf : EReal := ⨅ (μ : ProbabilityMeasure E), rieszEnergy s V (μ : Measure E)
  have hI_ge : ((-c₂ : ℝ) : EReal) ≤ I_inf := le_iInf hI_lb
  have hI_nb : I_inf ≠ ⊥ := fun h ↦ absurd (h ▸ hI_ge) (not_le_of_gt (EReal.bot_lt_coe (-c₂)))
  obtain ⟨μ₀, hμ₀_prob, hμ₀_fin⟩ := hfin
  have hI_nt : I_inf ≠ ⊤ := by
    have hle : I_inf ≤ rieszEnergy s V μ₀ :=
      iInf_le (fun μ : ProbabilityMeasure E ↦ rieszEnergy s V (μ : Measure E))
        ⟨μ₀, hμ₀_prob⟩
    exact ne_top_of_le_ne_top hμ₀_fin hle
  set E₀ : ℝ := I_inf.toReal
  have hI_eq : I_inf = (E₀ : EReal) := (EReal.coe_toReal hI_nt hI_nb).symm
  have hE0_ge : -c₂ ≤ E₀ := by
    have := hI_ge; rwa [hI_eq, EReal.coe_le_coe_iff] at this
  have hseq : ∀ n : ℕ, ∃ μ : ProbabilityMeasure E,
      rieszEnergy s V (μ : Measure E) ≤ ((E₀ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := fun n ↦ by
    have hlt : I_inf < ((E₀ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [hI_eq, EReal.coe_lt_coe_iff]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨μ, hμ⟩ := iInf_lt_iff.mp hlt
    exact ⟨μ, hμ.le⟩
  choose μs hμs using hseq
  set M : ℝ := (E₀ + 1 + c₂) / (2 * c₁) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ (E₀ + 1 + c₂) / (2 * c₁) := div_nonneg (by linarith) (by positivity)
    linarith
  have hmom : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(μs n : Measure E) ≤ ENNReal.ofReal M := by
    intro n
    have hE_le : rieszEnergy s V (μs n : Measure E) ≤ ((E₀ + 1 : ℝ) : EReal) := by
      refine (hμs n).trans (EReal.coe_le_coe_iff.mpr ?_)
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hlint_le : ∫⁻ p, (K p - ((-c₂ : ℝ) : EReal)).toENNReal
        ∂((μs n : Measure E).prod (μs n : Measure E)) ≤ ENNReal.ofReal (E₀ + 1 + c₂) := by
      rw [rieszEnergy_def, erealIntegral_eq_add_lintegral_sub _ hK_meas.aemeasurable hK_lb] at hE_le
      cases hval : ∫⁻ p, (K p - ((-c₂ : ℝ) : EReal)).toENNReal
          ∂((μs n : Measure E).prod (μs n : Measure E)) with
      | top =>
        rw [hval, EReal.coe_ennreal_top, EReal.top_add_coe] at hE_le
        exact absurd hE_le (not_le_of_gt (EReal.coe_lt_top _))
      | coe r =>
        rw [hval] at hE_le
        have hE_le' : ((r : ℝ) : EReal) + ((-c₂ : ℝ) : EReal) ≤ ((E₀ + 1 : ℝ) : EReal) := hE_le
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hE_le'
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have hpt : ∀ p : E × E,
        ENNReal.ofReal (c₁ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ≤ (K p - ((-c₂ : ℝ) : EReal)).toENNReal := by
      intro p
      have h1 : ((c₁ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) : ℝ) : EReal) ≤ K p - ((-c₂ : ℝ) : EReal) := by
        have hp := hcoerc p.1 p.2
        cases hkp : K p with
        | bot => exact absurd (hkp ▸ hK_lb p) (not_le_of_gt (EReal.bot_lt_coe (-c₂)))
        | top => simp
        | coe v =>
          have hv : c₁ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) - c₂ ≤ v := by
            have : ((c₁ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) - c₂ : ℝ) : EReal) ≤ (v : EReal) :=
              hkp ▸ hp
            exact EReal.coe_le_coe_iff.mp this
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
      rw [← EReal.real_coe_toENNReal]
      exact EReal.toENNReal_le_toENNReal h1
    have h1 := (lintegral_mono hpt).trans hlint_le
    have h2 : ∫⁻ p, ENNReal.ofReal (c₁ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
        ∂((μs n : Measure E).prod (μs n : Measure E)) =
        ENNReal.ofReal (2 * c₁) * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(μs n : Measure E) := by
      have hsplit : ∀ p : E × E, ENNReal.ofReal (c₁ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) =
          ENNReal.ofReal c₁ * ENNReal.ofReal (‖p.1‖ ^ 2) +
            ENNReal.ofReal c₁ * ENNReal.ofReal (‖p.2‖ ^ 2) := fun p ↦ by
        rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hc₁.le, ENNReal.ofReal_mul hc₁.le]
      simp_rw [hsplit]
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
        lintegral_const_mul _ (by fun_prop),
        lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
      simp only [lintegral_const, measure_univ, mul_one]
      rw [show (2 : ℝ) * c₁ = c₁ + c₁ by ring, ENNReal.ofReal_add hc₁.le hc₁.le, add_mul]
    rw [h2] at h1
    calc ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(μs n : Measure E)
        ≤ ENNReal.ofReal (E₀ + 1 + c₂) / ENNReal.ofReal (2 * c₁) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by linarith)).ne')
            (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact h1
      _ = ENNReal.ofReal ((E₀ + 1 + c₂) / (2 * c₁)) := by
          rw [ENNReal.ofReal_div_of_pos (by positivity)]
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (by simp [M])
  have htight :
      IsTightMeasureSet {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ Set.range μs} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hεtop : ε = ⊤
    · subst hεtop; exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    · set R := Real.sqrt (M / ε.toReal + 1)
      have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
      have hR2 : R ^ 2 = M / ε.toReal + 1 := Real.sq_sqrt (by positivity)
      have hRpos : 0 < R ^ 2 := by positivity
      have hRnn : 0 ≤ R := Real.sqrt_nonneg _
      refine ⟨Metric.closedBall (0 : E) R, isCompact_closedBall 0 R, ?_⟩
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      have hsub : (Metric.closedBall (0 : E) R)ᶜ ⊆
          {x : E | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖x‖ ^ 2)} := fun x hx ↦ by
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [norm_nonneg x]) hx.le)
      have hmarkov := mul_meas_ge_le_lintegral₀ (μ := (μs n : Measure E))
        (f := fun x ↦ ENNReal.ofReal (‖x‖ ^ 2)) (by fun_prop) (ENNReal.ofReal (R ^ 2))
      have hle1 : ENNReal.ofReal (R ^ 2) * (μs n : Measure E) (Metric.closedBall (0 : E) R)ᶜ ≤
          ENNReal.ofReal M :=
        (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
          (hmarkov.trans (hmom n))
      have hle2 : (μs n : Measure E) (Metric.closedBall (0 : E) R)ᶜ ≤
          ENNReal.ofReal (M / R ^ 2) := by
        rw [ENNReal.ofReal_div_of_pos hRpos,
          ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hRpos).ne')
            (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hle1
      refine hle2.trans ?_
      rw [← ENNReal.ofReal_toReal hεtop]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hRpos, hR2]
      have h1 : ε.toReal * (M / ε.toReal + 1) = M + ε.toReal := by field_simp [hεr.ne']
      linarith
  have hcomp : IsCompact (closure (Set.range μs)) := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨μ, -, φ, hφ_mono, hφ_tendsto⟩ :=
    hcomp.isSeqCompact (fun n ↦ subset_closure (mem_range_self n))
  have hprod_tendsto : Tendsto (fun n ↦ (μs (φ n)).prod (μs (φ n))) atTop (𝓝 (μ.prod μ)) :=
    (ProbabilityMeasure.continuous_prod.comp
      (continuous_id.prodMk continuous_id)).continuousAt.tendsto.comp hφ_tendsto
  have hport := lintegral_le_liminf_of_tendsto_probabilityMeasure hprod_tendsto
    (lowerSemicontinuous_sub_toENNReal hK_lsc (-c₂))
  have hlim_le : atTop.liminf (fun n ↦ ∫⁻ p, (K p - ((-c₂ : ℝ) : EReal)).toENNReal
      ∂((μs (φ n) : Measure E).prod (μs (φ n) : Measure E))) ≤ ENNReal.ofReal (E₀ + c₂) := by
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (E₀ + c₂ + 1 / ((φ n : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal (E₀ + c₂))) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      have h1 : Tendsto (fun n : ℕ ↦ E₀ + c₂ + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (E₀ + c₂ + 0)) :=
        tendsto_const_nhds.add h0
      rw [add_zero] at h1
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
    rw [← htend.liminf_eq]
    refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
    have hEn := hμs (φ n)
    rw [rieszEnergy_def, erealIntegral_eq_add_lintegral_sub _ hK_meas.aemeasurable hK_lb] at hEn
    cases hval : ∫⁻ p, (K p - ((-c₂ : ℝ) : EReal)).toENNReal
        ∂((μs (φ n) : Measure E).prod (μs (φ n) : Measure E)) with
    | top =>
      rw [hval, EReal.coe_ennreal_top, EReal.top_add_coe] at hEn
      exact absurd hEn (not_le_of_gt (EReal.coe_lt_top _))
    | coe r =>
      rw [hval] at hEn
      have hEn' : ((r : ℝ) : EReal) + ((-c₂ : ℝ) : EReal) ≤
          ((E₀ + 1 / ((φ n : ℝ) + 1) : ℝ) : EReal) := hEn
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hEn'
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hμ_le_inf : rieszEnergy s V (μ : Measure E) ≤ I_inf := by
    have h1 := hport.trans hlim_le
    rw [rieszEnergy_def, erealIntegral_eq_add_lintegral_sub _ hK_meas.aemeasurable hK_lb, hI_eq]
    calc ((∫⁻ p, (K p - ((-c₂ : ℝ) : EReal)).toENNReal
            ∂((μ : Measure E).prod (μ : Measure E)) : ℝ≥0∞) : EReal) + ((-c₂ : ℝ) : EReal)
        ≤ ((ENNReal.ofReal (E₀ + c₂) : ℝ≥0∞) : EReal) + ((-c₂ : ℝ) : EReal) :=
          add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h1) _
      _ = ((E₀ + c₂ : ℝ) : EReal) + ((-c₂ : ℝ) : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith)]
      _ = (E₀ : EReal) := by rw [← EReal.coe_add]; congr 1; ring
  refine ⟨(μ : Measure E), ?_⟩
  rw [isRieszEquilibriumMeasure_iff]
  refine ⟨μ.prop, ne_top_of_le_ne_top hI_nt hμ_le_inf, fun ν hν ↦ ?_⟩
  exact hμ_le_inf.trans (iInf_le (fun ρ : ProbabilityMeasure E ↦ rieszEnergy s V (ρ : Measure E))
    ⟨ν, hν⟩)

/-- Existence of a Riesz equilibrium measure for the quadratic potential `V(x) = C ‖x‖^2` with
`d ≥ 1`, `s ∈ (-2, d)`, and `C > 0`. -/
theorem exists_isRieszEquilibriumMeasure_quad {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : -2 < s) (hs_high : s < d) (hC : 0 < C) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsRieszEquilibriumMeasure s (quadPotential C) μ := by
  refine exists_isRieszEquilibriumMeasure_of_lsc hs_low hC (lowerSemicontinuous_quadPotential C)
    (fun _ ↦ le_rfl) ?_
  have hball := rieszEnergy_ball_ne_top hd hs_high (V := quadPotential C)
    (x₀ := (0 : EuclideanSpace ℝ (Fin d))) (δ := 1) (M_V := C) one_pos fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [quadPotential_def, EReal.coe_le_coe_iff]
      have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      nlinarith
  exact ⟨_, hball.1, hball.2⟩

/-- Existence of a Riesz equilibrium measure for the half-space constrained potential `V_a` on
`ℝ^{m+1}` with `s ∈ (-2, m + 1)` and `a : ℝ`. -/
theorem exists_isRieszEquilibriumMeasure_halfSpace (m : ℕ) {s a : ℝ}
    (hs_low : -2 < s) (hs_high : s < ((m + 1 : ℕ) : ℝ)) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin (m + 1))),
      IsRieszEquilibriumMeasure s (halfSpacePotential m s a) μ := by
  have hC : 0 < quadConst (m + 1) s := quadConst_pos hs_low hs_high
  have hcoerc : ∀ x, quadPotential (quadConst (m + 1) s) x ≤ halfSpacePotential m s a x := by
    intro x
    by_cases hx : a ≤ x (Fin.last m)
    · rw [halfSpacePotential_of_ge hx, quadPotential_def]
    · rw [halfSpacePotential_of_lt (not_le.mp hx)]; exact le_top
  refine exists_isRieszEquilibriumMeasure_of_lsc hs_low hC
    (lowerSemicontinuous_halfSpacePotential m s a) hcoerc ?_
  set x₀ := appendCoord m 0 (a + 2)
  have hball := rieszEnergy_ball_ne_top (Nat.succ_pos m) hs_high
    (V := halfSpacePotential m s a) (x₀ := x₀) (δ := 1)
    (M_V := quadConst (m + 1) s * (|a + 2| + 1) ^ 2) one_pos fun x hx ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hcoord : |x (Fin.last m) - x₀ (Fin.last m)| ≤ ‖x - x₀‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - x₀) (Fin.last m)
      have hx0_last : x₀ (Fin.last m) = a + 2 := appendCoord_last m 0 (a + 2)
      have hge : a ≤ x (Fin.last m) := by
        have := (abs_sub_le_iff.mp (hcoord.trans hx.le)).2
        linarith
      rw [halfSpacePotential_of_ge hge, EReal.coe_le_coe_iff]
      have hx0_norm : ‖x₀‖ = |a + 2| := by
        have hsq : ‖x₀‖ ^ 2 = (a + 2) ^ 2 := by simp [x₀]
        rw [← Real.sqrt_sq (norm_nonneg x₀), hsq, Real.sqrt_sq_eq_abs]
      have hnorm : ‖x‖ ≤ |a + 2| + 1 := by
        calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
          _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ 1 + |a + 2| := by linarith
          _ = |a + 2| + 1 := by ring
      have hsq_le : ‖x‖ ^ 2 ≤ (|a + 2| + 1) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg x, abs_nonneg (a + 2)]) hnorm
      exact mul_le_mul_of_nonneg_left hsq_le hC.le
  exact ⟨_, hball.1, hball.2⟩

end Papers.arxiv_2608_11813
