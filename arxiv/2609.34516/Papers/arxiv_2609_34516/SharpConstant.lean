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

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2609_34516.EvenEstimate
public import Papers.arxiv_2609_34516.Rescaling

/-!
# Sharp Constant `\lambda_3(3, 1, 2, 1)` and Extremal Sign Characterization (Section 3, Step 1)

This module proves Step 1 and the operator-extremal characterization of Section 3 of
Jleli--Samet (`arXiv:2609.34516v1`):

1. **Sharp operator norm and Sobolev constant (`\eqref{eq:sharp-cst}`)**:
   `\|A^*\|_{\infty \to 2} = C_* = 1 / (4\sqrt{10})` and
   `\lambda_3(3, 1, 2, 1) = 1 / (32\sqrt{5})`.
2. **Characterization of extremals for `A^*`
   (`\eqref{eq:conseq1-equality}`--`\eqref{eq:value-c}`)**:
   On the closed unit ball of `L^\infty(-1, 1)`, `\|A^* g\|_{L^2(-1, 1)} = 1 / (4\sqrt{10})` if and
   only if `g = \pm g_0`, where `g_0(t) = \mathrm{sgn}(t)` (`\eqref{eq:def-g0}`).

## Main declarations

* `Papers.arxiv_2609_34516.sgnLInfty`: sign function `g_0(t) = \mathrm{sgn}(t)` in
  `L^\infty(-1, 1)`.
* `Papers.arxiv_2609_34516.opNorm_operatorAStar_eq`,
  `Papers.arxiv_2609_34516.constantCStar_eq`,
  `Papers.arxiv_2609_34516.lambda3_3_1_2_1_eq`: sharp constant values
  (`1 / (4\sqrt{10})` and `1 / (32\sqrt{5})`).
* `Papers.arxiv_2609_34516.extremal_operatorAStar_iff`: characterization `g = \pm g_0`.

## Source correspondence

* `article.tex` (`arXiv:2609.34516v1`):
  * Section 3, Step 1 (`\eqref{eq:est-mod-ag-bg}`--`\eqref{eq:sharp-cst}`): `sgnLInfty`,
    `opNorm_operatorAStar_eq`, `constantCStar_eq`, `lambda3_3_1_2_1_eq`.
  * Section 3, Step 2 (`\eqref{eq:conseq1-equality}`--`\eqref{eq:value-c}`):
    `extremal_operatorAStar_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2609_34516

open TauCeti

local instance instIsFiniteMeasureIooSharp :
    IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := ⟨by simp⟩

local instance instIsFiniteMeasureIooPosSharp :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

private lemma lp_top_norm_le_of_ae {μ : Measure ℝ} (f : Lp ℝ ∞ μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖(f : ℝ → ℝ) x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound h)

private lemma ae_norm_coeFn_le_norm_top' {μ : Measure ℝ} (f : Lp ℝ ∞ μ) :
    ∀ᵐ x ∂μ, ‖(f : ℝ → ℝ) x‖ ≤ ‖f‖ := by
  have h1 : eLpNormEssSup (f : ℝ → ℝ) μ ≠ ⊤ := by
    have hlt := Lp.eLpNorm_lt_top f
    rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable f), lt_top_iff_ne_top] at hlt
  have h2 := ae_le_eLpNormEssSup (f := (f : ℝ → ℝ)) (μ := μ)
  filter_upwards [h2] with x hx
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_mono h1 hx

/-! ### Step 1: Sign function `g_0` and the sharp constant `\lambda_3(3, 1, 2, 1)` -/

private lemma measurable_real_sign : Measurable Real.sign := by
  have h : Real.sign = fun r : ℝ ↦ if r < 0 then -1 else if 0 < r then 1 else 0 := by
    ext r
    rcases lt_trichotomy r 0 with h | rfl | h
    · simp [Real.sign_of_neg h, h]
    · simp
    · simp [Real.sign_of_pos h, h, not_lt.2 h.le]
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

private lemma memLp_sign_IooM11 :
    MemLp (fun t : ℝ ↦ Real.sign t) ∞ (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  refine MemLp.of_bound measurable_real_sign.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases lt_trichotomy t 0 with h | h | h
  · simp [Real.sign_of_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h]

/-- The sign function `g_0(t) = \mathrm{sgn}(t)` in `L^\infty(-1, 1)`
(`\eqref{eq:def-g0}`). -/
def sgnLInfty : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  memLp_sign_IooM11.toLp (fun t : ℝ ↦ Real.sign t)

theorem sgnLInfty_coeFn_ae :
    (sgnLInfty : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun t : ℝ ↦ Real.sign t :=
  memLp_sign_IooM11.coeFn_toLp

theorem norm_sgnLInfty : ‖sgnLInfty‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine lp_top_norm_le_of_ae sgnLInfty zero_le_one ?_
    filter_upwards [sgnLInfty_coeFn_ae] with t ht
    rw [ht, Real.norm_eq_abs]
    rcases lt_trichotomy t 0 with h | h | h
    · simp [Real.sign_of_neg h]
    · simp [h]
    · simp [Real.sign_of_pos h]
  · by_contra hlt
    push Not at hlt
    have hae := ae_norm_coeFn_le_norm_top' sgnLInfty
    have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := fun _ hx ↦
      mem_Ioo.2 ⟨by linarith [(mem_Ioo.1 hx).1], (mem_Ioo.1 hx).2⟩
    have hne : NeBot (ae (volume.restrict (Ioo (0 : ℝ) 1))) := ae_neBot.2 (by simp)
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := (ae_restrict_of_ae_restrict_of_subset hsub
      (sgnLInfty_coeFn_ae.and hae) |>.and (ae_restrict_mem measurableSet_Ioo)).exists
    rw [ht1] at ht2
    dsimp only at ht2
    rw [Real.sign_of_pos (mem_Ioo.1 ht3).1, Real.norm_eq_abs, abs_one] at ht2
    linarith

private lemma volume_map_neg_sharp : Measure.map (Neg.neg : ℝ → ℝ) volume = volume := by
  have : IsLocallyFiniteMeasure (Measure.map (Neg.neg : ℝ → ℝ) volume) := by
    refine ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1),
      Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1), ?_⟩⟩
    rw [Measure.map_apply measurable_neg measurableSet_Ioo]
    have hpre' : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (x - 1) (x + 1) = Ioo (-x - 1) (-x + 1) := by
      ext t
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro ht <;> constructor <;> linarith
    rw [hpre', Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  refine Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_
  rw [Measure.map_apply measurable_neg measurableSet_Ioc]
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioc a b = Ico (-b) (-a) := by
    ext t
    simp only [mem_preimage, mem_Ioc, mem_Ico]
    constructor <;> intro ht <;> constructor <;> linarith
  rw [hpre, Real.volume_Ico, Real.volume_Ioc]
  ring_nf

private lemma measurePreserving_neg_01_m10 :
    MeasurePreserving Neg.neg (volume.restrict (Ioo (0 : ℝ) 1))
      (volume.restrict (Ioo (-1 : ℝ) 0)) := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (-1 : ℝ) 0 = Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro ht <;> constructor <;> linarith
  refine ⟨measurable_neg, ?_⟩
  rw [← hpre, ← Measure.restrict_map measurable_neg measurableSet_Ioo, volume_map_neg_sharp]

private lemma measurePreserving_neg_m10_01 :
    MeasurePreserving Neg.neg (volume.restrict (Ioo (-1 : ℝ) 0))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
    ext t
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro ht <;> constructor <;> linarith
  refine ⟨measurable_neg, ?_⟩
  rw [← hpre, ← Measure.restrict_map measurable_neg measurableSet_Ioo, volume_map_neg_sharp]

theorem oddPart_sgnLInfty :
    (oddPart sgnLInfty : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (1 : ℝ) := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := fun _ hx ↦
    mem_Ioo.2 ⟨by linarith [(mem_Ioo.1 hx).1], (mem_Ioo.1 hx).2⟩
  have hneg : (fun x : ℝ ↦ (sgnLInfty : ℝ → ℝ) (-x)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x : ℝ ↦ Real.sign (-x) := by
    have hmp := measurePreserving_neg_01_m10
    have hsub' : Ioo (-1 : ℝ) 0 ⊆ Ioo (-1 : ℝ) 1 := fun _ hx ↦
      mem_Ioo.2 ⟨(mem_Ioo.1 hx).1, by linarith [(mem_Ioo.1 hx).2]⟩
    exact hmp.quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset hsub' sgnLInfty_coeFn_ae)
  filter_upwards [oddPart_coeFn_ae sgnLInfty,
    ae_restrict_of_ae_restrict_of_subset hsub sgnLInfty_coeFn_ae, hneg,
    ae_restrict_mem measurableSet_Ioo] with x ha h1 h2 hx
  rw [ha, h1, h2, Real.sign_of_pos (mem_Ioo.1 hx).1,
    Real.sign_of_neg (by linarith [(mem_Ioo.1 hx).1])]
  norm_num

theorem evenPart_sgnLInfty : evenPart sgnLInfty = 0 := by
  apply Lp.ext
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := fun _ hx ↦
    mem_Ioo.2 ⟨by linarith [(mem_Ioo.1 hx).1], (mem_Ioo.1 hx).2⟩
  have hneg : (fun x : ℝ ↦ (sgnLInfty : ℝ → ℝ) (-x)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x : ℝ ↦ Real.sign (-x) := by
    have hmp := measurePreserving_neg_01_m10
    have hsub' : Ioo (-1 : ℝ) 0 ⊆ Ioo (-1 : ℝ) 1 := fun _ hx ↦
      mem_Ioo.2 ⟨(mem_Ioo.1 hx).1, by linarith [(mem_Ioo.1 hx).2]⟩
    exact hmp.quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset hsub' sgnLInfty_coeFn_ae)
  filter_upwards [evenPart_coeFn_ae sgnLInfty,
    ae_restrict_of_ae_restrict_of_subset hsub sgnLInfty_coeFn_ae, hneg,
    ae_restrict_mem measurableSet_Ioo, Lp.coeFn_zero ℝ ∞ _] with x hb h1 h2 hx hz
  rw [hb, h1, h2, hz, Real.sign_of_pos (mem_Ioo.1 hx).1,
    Real.sign_of_neg (by linarith [(mem_Ioo.1 hx).1])]
  norm_num

theorem norm_sq_operatorAStar_sgnLInfty :
    ‖operatorAStar sgnLInfty‖ ^ 2 = 1 / 160 := by
  rw [norm_sq_operatorAStar_decomp sgnLInfty]
  have heven0 : ‖∫ x in Ioo (0 : ℝ) 1,
      (evenPart sgnLInfty : ℝ → ℝ) x • (projRampR x + projRampR (-x))‖ ^ 2 = 0 := by
    have hcongr : ∫ x in Ioo (0 : ℝ) 1,
        (evenPart sgnLInfty : ℝ → ℝ) x • (projRampR x + projRampR (-x)) =
        ∫ _ in Ioo (0 : ℝ) 1, (0 : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) := by
      refine integral_congr_ae ?_
      have h0 := evenPart_sgnLInfty ▸ Lp.coeFn_zero ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1))
      filter_upwards [h0] with x hx
      rw [hx, Pi.zero_apply, zero_smul]
    rw [hcongr, MeasureTheory.integral_zero, norm_zero, sq, zero_mul]
  have hodd : ‖∫ x in Ioo (0 : ℝ) 1,
      (oddPart sgnLInfty : ℝ → ℝ) x • (projRampR x - projRampR (-x))‖ ^ 2 =
      2 * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (oddPart sgnLInfty : ℝ → ℝ) x ^ 2 :=
    (odd_component_norm_sq_eq_iff (oddPart sgnLInfty)).2 ⟨1, oddPart_sgnLInfty⟩
  have hk : ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (oddPart sgnLInfty : ℝ → ℝ) x ^ 2 =
      ∫ x in Ioo (0 : ℝ) 1, kappaMinus x := by
    refine integral_congr_ae ?_
    filter_upwards [oddPart_sgnLInfty] with x hx
    rw [hx]
    ring
  rw [heven0, add_zero, hodd, hk,
    integral_kappaMinus_Ioo le_rfl zero_le_one le_rfl, weightW_one, weightW_zero]
  norm_num

private lemma abs_half_sub_add_abs_half_add (u v : ℝ) :
    |(u - v) / 2| + |(u + v) / 2| = max |u| |v| := by
  rw [abs_div, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  rcases le_total |u| |v| with hm | hm
  · rw [max_eq_right hm]
    rcases le_total 0 (u - v) with h1 | h1 <;> rcases le_total 0 (u + v) with h2 | h2 <;>
      rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    all_goals
      try rw [abs_of_nonneg h1] at *
      try rw [abs_of_nonpos h1] at *
      try rw [abs_of_nonneg h2] at *
      try rw [abs_of_nonpos h2] at *
      try rw [abs_of_nonneg hu] at *
      try rw [abs_of_nonpos hu] at *
      try rw [abs_of_nonneg hv] at *
      try rw [abs_of_nonpos hv] at *
      linarith
  · rw [max_eq_left hm]
    rcases le_total 0 (u - v) with h1 | h1 <;> rcases le_total 0 (u + v) with h2 | h2 <;>
      rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    all_goals
      try rw [abs_of_nonneg h1] at *
      try rw [abs_of_nonpos h1] at *
      try rw [abs_of_nonneg h2] at *
      try rw [abs_of_nonpos h2] at *
      try rw [abs_of_nonneg hu] at *
      try rw [abs_of_nonpos hu] at *
      try rw [abs_of_nonneg hv] at *
      try rw [abs_of_nonpos hv] at *
      linarith

private lemma ae_abs_odd_add_abs_even_le_one
    {g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))} (hg : ‖g‖ ≤ 1) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      |(oddPart g : ℝ → ℝ) x| + |(evenPart g : ℝ → ℝ) x| ≤ 1 := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := fun _ hx ↦
    mem_Ioo.2 ⟨by linarith [(mem_Ioo.1 hx).1], (mem_Ioo.1 hx).2⟩
  have hmp := measurePreserving_neg_01_m10
  have hsub' : Ioo (-1 : ℝ) 0 ⊆ Ioo (-1 : ℝ) 1 := fun _ hx ↦
    mem_Ioo.2 ⟨(mem_Ioo.1 hx).1, by linarith [(mem_Ioo.1 hx).2]⟩
  have hae_pos : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), |(g : ℝ → ℝ) x| ≤ 1 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (ae_norm_coeFn_le_norm_top' g)] with x hx
    simpa [Real.norm_eq_abs] using hx.trans hg
  have hae_neg : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), |(g : ℝ → ℝ) (-x)| ≤ 1 := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset hsub' (ae_norm_coeFn_le_norm_top' g))] with x hx
    simpa [Real.norm_eq_abs] using hx.trans hg
  filter_upwards [oddPart_coeFn_ae g, evenPart_coeFn_ae g, hae_pos, hae_neg] with x ha hb h1 h2
  rw [ha, hb, abs_half_sub_add_abs_half_add]
  exact max_le h1 h2

private lemma norm_evenPart_le_one
    {g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))} (hg : ‖g‖ ≤ 1) :
    ‖evenPart g‖ ≤ 1 := by
  refine lp_top_norm_le_of_ae (evenPart g) zero_le_one ?_
  filter_upwards [ae_abs_odd_add_abs_even_le_one hg] with x hx
  rw [Real.norm_eq_abs]
  linarith [abs_nonneg ((oddPart g : ℝ → ℝ) x)]

private lemma integrableOn_kappaMinus_mul_abs (b : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn (fun x ↦ kappaMinus x * |(b : ℝ → ℝ) x|) (Ioo (0 : ℝ) 1) volume := by
  have hcont : Continuous (fun x : ℝ ↦ x * (1 - x) ^ 2 * (2 * x + 1) / 48) := by fun_prop
  have haes : AEStronglyMeasurable (fun x ↦ kappaMinus x * |(b : ℝ → ℝ) x|)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hae : (fun x ↦ kappaMinus x * |(b : ℝ → ℝ) x|) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ (x * (1 - x) ^ 2 * (2 * x + 1) / 48) * |(b : ℝ → ℝ) x| := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [kappaMinus_eq (mem_Ioo.1 hx).1 (mem_Ioo.1 hx).2]
    have haes0 : AEStronglyMeasurable
        ((fun x : ℝ ↦ x * (1 - x) ^ 2 * (2 * x + 1) / 48) * (fun x : ℝ ↦ ‖(b : ℝ → ℝ) x‖))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      AEStronglyMeasurable.mul
        (f := fun x : ℝ ↦ x * (1 - x) ^ 2 * (2 * x + 1) / 48)
        (g := fun x : ℝ ↦ ‖(b : ℝ → ℝ) x‖)
        hcont.aestronglyMeasurable (Lp.aestronglyMeasurable b).norm
    exact haes0.congr (hae.symm.trans (ae_of_all _ fun x ↦ by simp))
  refine Integrable.mono' (g := fun _ ↦ 1 * ‖b‖) (integrableOn_const (by simp)) haes ?_
  filter_upwards [ae_norm_coeFn_le_norm_top' b, ae_restrict_mem measurableSet_Ioo] with x hb hx
  rw [kappaMinus_eq (mem_Ioo.1 hx).1 (mem_Ioo.1 hx).2, Real.norm_eq_abs, abs_mul, abs_abs]
  have hx0 : 0 ≤ x := (mem_Ioo.1 hx).1.le
  have hx1 : 0 ≤ 1 - x := by linarith [(mem_Ioo.1 hx).2]
  have hk_nonneg : 0 ≤ x * (1 - x) ^ 2 * (2 * x + 1) / 48 := by positivity
  have hk_le : x * (1 - x) ^ 2 * (2 * x + 1) / 48 ≤ 1 := by
    have h1 : x ≤ 1 := (mem_Ioo.1 hx).2.le
    have h2 : (1 - x) ^ 2 ≤ 1 := by nlinarith
    have h3 : 2 * x + 1 ≤ 3 := by linarith
    nlinarith
  rw [abs_of_nonneg hk_nonneg]
  rw [Real.norm_eq_abs] at hb
  exact mul_le_mul hk_le hb (abs_nonneg _) zero_le_one

private lemma integrableOn_kappaMinus_mul_sq' (a : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn (fun x ↦ kappaMinus x * (a : ℝ → ℝ) x ^ 2) (Ioo (0 : ℝ) 1) volume := by
  have hcont : Continuous (fun x : ℝ ↦ x * (1 - x) ^ 2 * (2 * x + 1) / 48) := by fun_prop
  have haes : AEStronglyMeasurable (fun x ↦ kappaMinus x * (a : ℝ → ℝ) x ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hae : (fun x ↦ kappaMinus x * (a : ℝ → ℝ) x ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ (x * (1 - x) ^ 2 * (2 * x + 1) / 48) * (a : ℝ → ℝ) x ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [kappaMinus_eq (mem_Ioo.1 hx).1 (mem_Ioo.1 hx).2]
    have haes0 : AEStronglyMeasurable
        ((fun x : ℝ ↦ x * (1 - x) ^ 2 * (2 * x + 1) / 48) * ((a : ℝ → ℝ) ^ 2))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      AEStronglyMeasurable.mul
        (f := fun x : ℝ ↦ x * (1 - x) ^ 2 * (2 * x + 1) / 48)
        (g := ((a : ℝ → ℝ) ^ 2))
        hcont.aestronglyMeasurable ((Lp.aestronglyMeasurable a).pow 2)
    exact haes0.congr (hae.symm.trans (ae_of_all _ fun x ↦ by simp))
  refine Integrable.mono' (g := fun _ ↦ 1 * ‖a‖ ^ 2) (integrableOn_const (by simp)) haes ?_
  filter_upwards [ae_norm_coeFn_le_norm_top' a, ae_restrict_mem measurableSet_Ioo] with x ha hx
  rw [kappaMinus_eq (mem_Ioo.1 hx).1 (mem_Ioo.1 hx).2, Real.norm_eq_abs, abs_mul, abs_pow]
  have hx0 : 0 ≤ x := (mem_Ioo.1 hx).1.le
  have hx1 : 0 ≤ 1 - x := by linarith [(mem_Ioo.1 hx).2]
  have hk_nonneg : 0 ≤ x * (1 - x) ^ 2 * (2 * x + 1) / 48 := by positivity
  have hk_le : x * (1 - x) ^ 2 * (2 * x + 1) / 48 ≤ 1 := by
    have h1 : x ≤ 1 := (mem_Ioo.1 hx).2.le
    have h2 : (1 - x) ^ 2 ≤ 1 := by nlinarith
    have h3 : 2 * x + 1 ≤ 3 := by linarith
    nlinarith
  rw [abs_of_nonneg hk_nonneg]
  rw [Real.norm_eq_abs] at ha
  have ha' : |(a : ℝ → ℝ) x| ^ 2 ≤ ‖a‖ ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg ((a : ℝ → ℝ) x), norm_nonneg a]) ha
  exact mul_le_mul hk_le ha' (sq_nonneg _) zero_le_one

private lemma integrableOn_kappaMinus_01 :
    IntegrableOn kappaMinus (Ioo (0 : ℝ) 1) volume := by
  have hcont : Continuous (fun x : ℝ ↦ x * (1 - x) ^ 2 * (2 * x + 1) / 48) := by fun_prop
  refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
  intro x hx
  exact (kappaMinus_eq (mem_Ioo.1 hx).1 (mem_Ioo.1 hx).2).symm

private lemma even_component_norm_sq_le_for_any (b : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖∫ x in Ioo (0 : ℝ) 1, (b : ℝ → ℝ) x • (projRampR x + projRampR (-x))‖ ^ 2 ≤
      2 * ‖b‖ * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * |(b : ℝ → ℝ) x| := by
  by_cases hb0 : ‖b‖ = 0
  · have hb_eq : b = 0 := norm_eq_zero.1 hb0
    have hcongr : ∫ x in Ioo (0 : ℝ) 1, (b : ℝ → ℝ) x • (projRampR x + projRampR (-x)) =
        ∫ _ in Ioo (0 : ℝ) 1, (0 : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) := by
      refine integral_congr_ae ?_
      have h0 := hb_eq ▸ Lp.coeFn_zero ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1))
      filter_upwards [h0] with x hx
      rw [hx, Pi.zero_apply, zero_smul]
    rw [hcongr, MeasureTheory.integral_zero, norm_zero, hb0]
    norm_num
  · exact (even_component_norm_sq_lt b (lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb0))).le

private lemma norm_sq_operatorAStar_le_of_norm_le_one
    {g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))} (hg : ‖g‖ ≤ 1) :
    ‖operatorAStar g‖ ^ 2 ≤ 1 / 160 := by
  have hdecomp := norm_sq_operatorAStar_decomp g
  have hodd := odd_component_norm_sq_le (oddPart g)
  have heven := even_component_norm_sq_le_for_any (evenPart g)
  have hb_norm : ‖evenPart g‖ ≤ 1 := norm_evenPart_le_one hg
  have hb_int_nonneg : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * |(evenPart g : ℝ → ℝ) x| := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [kappaMinus_eq (mem_Ioo.1 hx).1 (mem_Ioo.1 hx).2]
    have hx0 : 0 ≤ x := (mem_Ioo.1 hx).1.le
    have hx1 : 0 ≤ 1 - x := by linarith [(mem_Ioo.1 hx).2]
    positivity
  have h1 : 2 * ‖evenPart g‖ * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * |(evenPart g : ℝ → ℝ) x| ≤
      2 * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * |(evenPart g : ℝ → ℝ) x| := by
    nlinarith
  have hsum : (2 * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (oddPart g : ℝ → ℝ) x ^ 2) +
      (2 * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * |(evenPart g : ℝ → ℝ) x|) =
      2 * ∫ x in Ioo (0 : ℝ) 1,
        kappaMinus x * ((oddPart g : ℝ → ℝ) x ^ 2 + |(evenPart g : ℝ → ℝ) x|) := by
    rw [← mul_add, ← integral_add (integrableOn_kappaMinus_mul_sq' (oddPart g))
      (integrableOn_kappaMinus_mul_abs (evenPart g))]
    refine congrArg (2 * ·) (integral_congr_ae (ae_of_all _ fun x ↦ by ring))
  have hint_sum : IntegrableOn
      (fun x ↦ kappaMinus x * ((oddPart g : ℝ → ℝ) x ^ 2 + |(evenPart g : ℝ → ℝ) x|))
      (Ioo (0 : ℝ) 1) volume :=
    ((integrableOn_kappaMinus_mul_sq' (oddPart g)).add
      (integrableOn_kappaMinus_mul_abs (evenPart g))).congr_fun
      (fun x _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioo
  have hpt : ∫ x in Ioo (0 : ℝ) 1,
      kappaMinus x * ((oddPart g : ℝ → ℝ) x ^ 2 + |(evenPart g : ℝ → ℝ) x|) ≤
      ∫ x in Ioo (0 : ℝ) 1, kappaMinus x := by
    refine integral_mono_ae hint_sum integrableOn_kappaMinus_01 ?_
    filter_upwards [ae_abs_odd_add_abs_even_le_one hg,
      ae_restrict_mem measurableSet_Ioo] with x hle hx
    have hk_nonneg : 0 ≤ kappaMinus x := by
      rw [kappaMinus_eq (mem_Ioo.1 hx).1 (mem_Ioo.1 hx).2]
      have hx0 : 0 ≤ x := (mem_Ioo.1 hx).1.le
      have hx1 : 0 ≤ 1 - x := by linarith [(mem_Ioo.1 hx).2]
      positivity
    have ha_le : |(oddPart g : ℝ → ℝ) x| ≤ 1 := by linarith [abs_nonneg ((evenPart g : ℝ → ℝ) x)]
    have ha_sq : (oddPart g : ℝ → ℝ) x ^ 2 ≤ |(oddPart g : ℝ → ℝ) x| := by
      nlinarith [sq_abs ((oddPart g : ℝ → ℝ) x), abs_nonneg ((oddPart g : ℝ → ℝ) x)]
    calc kappaMinus x * ((oddPart g : ℝ → ℝ) x ^ 2 + |(evenPart g : ℝ → ℝ) x|)
        ≤ kappaMinus x * 1 := mul_le_mul_of_nonneg_left (by linarith) hk_nonneg
      _ = kappaMinus x := mul_one _
  have hkap : ∫ x in Ioo (0 : ℝ) 1, kappaMinus x = 1 / 320 := by
    rw [integral_kappaMinus_Ioo le_rfl zero_le_one le_rfl, weightW_one, weightW_zero]
    norm_num
  linarith

/-- Step 1 (`\eqref{eq:Astar-upper}`--`\eqref{norm-A-starg-zero-L2}`):
`\|A^*\|_{\infty \to 2} = \frac{1}{4\sqrt{10}}`. -/
theorem opNorm_operatorAStar_eq :
    ‖operatorAStar‖ = 1 / (4 * Real.sqrt 10) := by
  have hpos : (0 : ℝ) < 1 / (4 * Real.sqrt 10) := by positivity
  have hsq_val : (1 / (4 * Real.sqrt 10)) ^ 2 = 1 / 160 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hpos.le fun g ↦ ?_
    by_cases hg0 : ‖g‖ = 0
    · rw [hg0, mul_zero]
      rw [norm_eq_zero.1 hg0, map_zero, norm_zero]
    · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
      let g1 : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1)) := (‖g‖⁻¹ : ℝ) • g
      have hg1_norm : ‖g1‖ ≤ 1 := by
        dsimp only [g1]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg_pos), inv_mul_cancel₀ hg0]
      have hsq := norm_sq_operatorAStar_le_of_norm_le_one hg1_norm
      have hlin : ‖operatorAStar g1‖ = ‖g‖⁻¹ * ‖operatorAStar g‖ := by
        dsimp only [g1]
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg_pos)]
      rw [hlin, mul_pow] at hsq
      have hsq' : ‖operatorAStar g‖ ^ 2 ≤ (1 / (4 * Real.sqrt 10) * ‖g‖) ^ 2 := by
        rw [mul_pow, hsq_val]
        have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos hg_pos
        have hmul : (‖g‖⁻¹) ^ 2 * ‖operatorAStar g‖ ^ 2 * ‖g‖ ^ 2 ≤ (1 / 160) * ‖g‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq hg2.le
        have hcancel : (‖g‖⁻¹) ^ 2 * ‖operatorAStar g‖ ^ 2 * ‖g‖ ^ 2 = ‖operatorAStar g‖ ^ 2 := by
          field_simp [hg0]
        linarith
      nlinarith [norm_nonneg (operatorAStar g), mul_nonneg hpos.le (norm_nonneg g)]
  · have h1 := operatorAStar.le_opNorm sgnLInfty
    rw [norm_sgnLInfty, mul_one] at h1
    have h2 : ‖operatorAStar sgnLInfty‖ = 1 / (4 * Real.sqrt 10) := by
      have hsq := norm_sq_operatorAStar_sgnLInfty
      nlinarith [norm_nonneg (operatorAStar sgnLInfty), hpos]
    linarith

/-- Step 1: `C_* = \frac{1}{4\sqrt{10}}`. -/
theorem constantCStar_eq : constantCStar = 1 / (4 * Real.sqrt 10) := by
  rw [constantCStar_eq_opNorm_operatorA, ← opNorm_operatorAStar_eq_opNorm_operatorA,
    opNorm_operatorAStar_eq]

/-- Main sharp Sobolev constant (`\eqref{eq:sharp-cst}`):
`\lambda_3(3, 1, 2, 1) = \frac{1}{32\sqrt{5}}`. -/
theorem lambda3_3_1_2_1_eq : lambda3 3 1 2 1 = 1 / (32 * Real.sqrt 5) := by
  rw [lambda3_3_1_2_1_eq_of_CStar, constantCStar_eq]
  have h10 : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have hs5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  rw [h10]
  field_simp [hs2, hs5]
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-! ### Step 2a: Extremal characterization for `A^*` -/

/-- Step 2 (`\eqref{eq:conseq1-equality}`--`\eqref{eq:value-c}`): on the closed unit ball of
`L^\infty(-1, 1)`, `\|A^* g\|_{L^2(-1, 1)} = \frac{1}{4\sqrt{10}}` if and only if
`g = \pm g_0`. -/
theorem extremal_operatorAStar_iff
    {g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))} (hg : ‖g‖ ≤ 1) :
    ‖operatorAStar g‖ = 1 / (4 * Real.sqrt 10) ↔ g = sgnLInfty ∨ g = -sgnLInfty := by
  have hpos : (0 : ℝ) < 1 / (4 * Real.sqrt 10) := by positivity
  have hsq_val : (1 / (4 * Real.sqrt 10)) ^ 2 = 1 / 160 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · intro heq
    have hsq_eq : ‖operatorAStar g‖ ^ 2 = 1 / 160 := by rw [heq, hsq_val]
    have hdecomp := norm_sq_operatorAStar_decomp g
    have hodd := odd_component_norm_sq_le (oddPart g)
    have heven := even_component_norm_sq_le_for_any (evenPart g)
    have hb_norm : ‖evenPart g‖ ≤ 1 := norm_evenPart_le_one hg
    have hb_int_nonneg : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * |(evenPart g : ℝ → ℝ) x| := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [kappaMinus_eq (mem_Ioo.1 hx).1 (mem_Ioo.1 hx).2]
      have hx0 : 0 ≤ x := (mem_Ioo.1 hx).1.le
      have hx1 : 0 ≤ 1 - x := by linarith [(mem_Ioo.1 hx).2]
      positivity
    have h1 : 2 * ‖evenPart g‖ * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * |(evenPart g : ℝ → ℝ) x| ≤
        2 * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * |(evenPart g : ℝ → ℝ) x| := by
      nlinarith
    have hsum : (2 * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (oddPart g : ℝ → ℝ) x ^ 2) +
        (2 * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * |(evenPart g : ℝ → ℝ) x|) =
        2 * ∫ x in Ioo (0 : ℝ) 1,
          kappaMinus x * ((oddPart g : ℝ → ℝ) x ^ 2 + |(evenPart g : ℝ → ℝ) x|) := by
      rw [← mul_add, ← integral_add (integrableOn_kappaMinus_mul_sq' (oddPart g))
        (integrableOn_kappaMinus_mul_abs (evenPart g))]
      refine congrArg (2 * ·) (integral_congr_ae (ae_of_all _ fun x ↦ by ring))
    have hint_sum : IntegrableOn
        (fun x ↦ kappaMinus x * ((oddPart g : ℝ → ℝ) x ^ 2 + |(evenPart g : ℝ → ℝ) x|))
        (Ioo (0 : ℝ) 1) volume :=
      ((integrableOn_kappaMinus_mul_sq' (oddPart g)).add
        (integrableOn_kappaMinus_mul_abs (evenPart g))).congr_fun
        (fun x _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioo
    have hpt : ∫ x in Ioo (0 : ℝ) 1,
        kappaMinus x * ((oddPart g : ℝ → ℝ) x ^ 2 + |(evenPart g : ℝ → ℝ) x|) ≤
        ∫ x in Ioo (0 : ℝ) 1, kappaMinus x := by
      refine integral_mono_ae hint_sum integrableOn_kappaMinus_01 ?_
      filter_upwards [ae_abs_odd_add_abs_even_le_one hg,
        ae_restrict_mem measurableSet_Ioo] with x hle hx
      have hk_nonneg : 0 ≤ kappaMinus x := by
        rw [kappaMinus_eq (mem_Ioo.1 hx).1 (mem_Ioo.1 hx).2]
        have hx0 : 0 ≤ x := (mem_Ioo.1 hx).1.le
        have hx1 : 0 ≤ 1 - x := by linarith [(mem_Ioo.1 hx).2]
        positivity
      have ha_le : |(oddPart g : ℝ → ℝ) x| ≤ 1 := by linarith [abs_nonneg ((evenPart g : ℝ → ℝ) x)]
      have ha_sq : (oddPart g : ℝ → ℝ) x ^ 2 ≤ |(oddPart g : ℝ → ℝ) x| := by
        nlinarith [sq_abs ((oddPart g : ℝ → ℝ) x), abs_nonneg ((oddPart g : ℝ → ℝ) x)]
      calc kappaMinus x * ((oddPart g : ℝ → ℝ) x ^ 2 + |(evenPart g : ℝ → ℝ) x|)
          ≤ kappaMinus x * 1 := mul_le_mul_of_nonneg_left (by linarith) hk_nonneg
        _ = kappaMinus x := mul_one _
    have hkap : ∫ x in Ioo (0 : ℝ) 1, kappaMinus x = 1 / 320 := by
      rw [integral_kappaMinus_Ioo le_rfl zero_le_one le_rfl, weightW_one, weightW_zero]
      norm_num
    have heven_eq : ‖∫ x in Ioo (0 : ℝ) 1,
        (evenPart g : ℝ → ℝ) x • (projRampR x + projRampR (-x))‖ ^ 2 =
        2 * ‖evenPart g‖ * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * |(evenPart g : ℝ → ℝ) x| := by
      linarith
    have hodd_eq : ‖∫ x in Ioo (0 : ℝ) 1,
        (oddPart g : ℝ → ℝ) x • (projRampR x - projRampR (-x))‖ ^ 2 =
        2 * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (oddPart g : ℝ → ℝ) x ^ 2 := by
      linarith
    have hb_norm_zero : ‖evenPart g‖ = 0 := by
      by_contra hne
      have hb_pos : 0 < ‖evenPart g‖ :=
        lt_of_le_of_ne (norm_nonneg (evenPart g)) (Ne.symm hne)
      exact (even_component_norm_sq_lt (evenPart g) hb_pos).ne heven_eq
    have hb_zero : evenPart g = 0 := norm_eq_zero.1 hb_norm_zero
    obtain ⟨c, hc⟩ := (odd_component_norm_sq_eq_iff (oddPart g)).1 hodd_eq
    have heven_int0 : ‖∫ x in Ioo (0 : ℝ) 1,
        (evenPart g : ℝ → ℝ) x • (projRampR x + projRampR (-x))‖ ^ 2 = 0 := by
      have hcongr : ∫ x in Ioo (0 : ℝ) 1,
          (evenPart g : ℝ → ℝ) x • (projRampR x + projRampR (-x)) =
          ∫ _ in Ioo (0 : ℝ) 1, (0 : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) := by
        refine integral_congr_ae ?_
        have h0 := hb_zero ▸ Lp.coeFn_zero ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1))
        filter_upwards [h0] with x hx
        rw [hx, Pi.zero_apply, zero_smul]
      rw [hcongr, MeasureTheory.integral_zero, norm_zero, sq, zero_mul]
    have hc_int : ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (oddPart g : ℝ → ℝ) x ^ 2 =
        c ^ 2 * (1 / 320) := by
      have hcongr : ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (oddPart g : ℝ → ℝ) x ^ 2 =
          ∫ x in Ioo (0 : ℝ) 1, c ^ 2 * kappaMinus x := by
        refine integral_congr_ae ?_
        filter_upwards [hc] with x hx
        rw [hx]
        ring
      rw [hcongr, MeasureTheory.integral_const_mul, hkap]
    have hc_sq : c ^ 2 = 1 := by linarith
    have hc_cases : c = 1 ∨ c = -1 := sq_eq_one_iff.1 hc_sq
    have hae_pos : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ c := by
      have h0 := hb_zero ▸ Lp.coeFn_zero ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1))
      filter_upwards [oddPart_coeFn_ae g, evenPart_coeFn_ae g, h0, hc] with x ha hb hbz hcx
      rw [ha] at hcx
      rw [hbz, Pi.zero_apply] at hb
      linarith
    have hae_neg : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)] fun _ ↦ -c := by
      have hmp' := measurePreserving_neg_m10_01
      have h0 := hb_zero ▸ Lp.coeFn_zero ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1))
      have hae2 := hmp'.quasiMeasurePreserving.ae
        (oddPart_coeFn_ae g |>.and (evenPart_coeFn_ae g |>.and (h0.and hc)))
      filter_upwards [hae2] with x ⟨ha, hb, hbz, hcx⟩
      simp only [neg_neg, Pi.zero_apply] at ha hb hbz hcx
      linarith
    have hae_sgn : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun x ↦ c * Real.sign x := by
      change ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 1), (g : ℝ → ℝ) x = c * Real.sign x
      rw [ae_restrict_iff' measurableSet_Ioo]
      have h0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := ae_iff.2 (by simp)
      have hae_pos' := (ae_restrict_iff' measurableSet_Ioo).1 hae_pos
      have hae_neg' := (ae_restrict_iff' measurableSet_Ioo).1 hae_neg
      filter_upwards [hae_pos', hae_neg', h0] with x hp hn hx0 hx
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · rw [Real.sign_of_neg hlt, hn ⟨(mem_Ioo.1 hx).1, hlt⟩]
        ring
      · exact absurd rfl hx0
      · rw [Real.sign_of_pos hgt, hp ⟨hgt, (mem_Ioo.1 hx).2⟩]
        ring
    rcases hc_cases with rfl | rfl
    · left
      apply Lp.ext
      filter_upwards [hae_sgn, sgnLInfty_coeFn_ae] with x h1 h2
      rw [h1, one_mul, h2]
    · right
      apply Lp.ext
      filter_upwards [hae_sgn, Lp.coeFn_neg sgnLInfty, sgnLInfty_coeFn_ae] with x h1 h2 h3
      rw [h1, h2, Pi.neg_apply, h3]
      ring
  · rintro (rfl | rfl)
    · have hsq := norm_sq_operatorAStar_sgnLInfty
      nlinarith [norm_nonneg (operatorAStar sgnLInfty), hpos]
    · rw [map_neg, norm_neg]
      have hsq := norm_sq_operatorAStar_sgnLInfty
      nlinarith [norm_nonneg (operatorAStar sgnLInfty), hpos]

end Papers.arxiv_2609_34516

end
