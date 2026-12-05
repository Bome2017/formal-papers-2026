module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406, https://arxiv.org/abs/2609.33406. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Singular Quadrature and Interpolation Estimates for L1 Caputo Bounds

Supporting calculus, integration-by-parts, and power-integral estimates for piecewise-$C^2$
Banach-space-valued functions on subintervals of $((l - 1)\tau, l\tau)$, used in
`GradedMesh.lean`, `TruncationError.lean`, and `LocalBarrier.lean` to prove the temporal truncation
error and barrier estimates of Section 3.1 and Section 4 of `arXiv:2609.33406v1`.

## Main declarations

- `Papers.«arxiv-2609.33406».integral_deriv_eq_sub_of_sing_bound`,
  `Papers.«arxiv-2609.33406».intervalIntegrable_rpow_smul_deriv_of_sing_bound`: integrability and
  FTC on subintervals with endpoint singularities.
- `Papers.«arxiv-2609.33406».norm_sub_secant_deriv_le`,
  `Papers.«arxiv-2609.33406».norm_sub_secant_first_gt_one`,
  `Papers.«arxiv-2609.33406».norm_sub_secant_first_le_one`: secant interpolation error bounds.
- `Papers.«arxiv-2609.33406».norm_integral_rpow_smul_sub_secant_ibp_le`: integration-by-parts
  error bound for singular weights.
- `Papers.«arxiv-2609.33406».integral_rpow_le_piecewise`,
  `Papers.«arxiv-2609.33406».integral_sub_rpow_mul_rpow_eq`: elementary power-integral bounds.

## Source correspondence

- `2026_SFRD_Eqs.tex` (Section 3.1, Lemma `lem-r`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2609_33406

section CalculusHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `deriv w` is continuous on `Ioo a b` when `ContDiffOn ℝ 2 w (Ioo a b)`. -/
lemma continuousOn_deriv_of_contDiffOn_two {a b : ℝ} {w : ℝ → E}
    (hw : ContDiffOn ℝ 2 w (Ioo a b)) : ContinuousOn (deriv w) (Ioo a b) := by
  refine (hw.continuousOn_iteratedDerivWithin (m := 1) (by norm_num)
    isOpen_Ioo.uniqueDiffOn).congr fun s hs ↦ ?_
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hs, iteratedDeriv_one]

/-- `iteratedDeriv 2 w` is continuous on `Ioo a b` when `ContDiffOn ℝ 2 w (Ioo a b)`. -/
lemma continuousOn_iteratedDeriv_two_of_contDiffOn {a b : ℝ} {w : ℝ → E}
    (hw : ContDiffOn ℝ 2 w (Ioo a b)) : ContinuousOn (iteratedDeriv 2 w) (Ioo a b) := by
  refine (hw.continuousOn_iteratedDerivWithin (m := 2) le_rfl
    isOpen_Ioo.uniqueDiffOn).congr fun s hs ↦ ?_
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hs]

/-- For `s ∈ Ioo a b`, `w` has `HasDerivAt w (deriv w s) s` and `deriv w` has
`HasDerivAt (deriv w) (iteratedDeriv 2 w s) s`. -/
lemma hasDerivAt_of_contDiffOn_two {a b s : ℝ} {w : ℝ → E}
    (hw : ContDiffOn ℝ 2 w (Ioo a b)) (hs : s ∈ Ioo a b) :
    HasDerivAt w (deriv w s) s ∧ HasDerivAt (deriv w) (iteratedDeriv 2 w s) s := by
  have h1 : DifferentiableAt ℝ w s :=
    ((hw.differentiableOn (by decide : (2 : WithTop ℕ∞) ≠ 0)) s hs).differentiableAt
      (Ioo_mem_nhds hs.1 hs.2)
  have hd_within : DifferentiableOn ℝ (iteratedDerivWithin 1 w (Ioo a b)) (Ioo a b) :=
    hw.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) isOpen_Ioo.uniqueDiffOn
  have hd_eq : Set.EqOn (deriv w) (iteratedDerivWithin 1 w (Ioo a b)) (Ioo a b) := fun x hx ↦ by
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hx, iteratedDeriv_one]
  have hd_diff : DifferentiableAt ℝ (deriv w) s :=
    ((hd_within.congr hd_eq) s hs).differentiableAt (Ioo_mem_nhds hs.1 hs.2)
  refine ⟨h1.hasDerivAt, ?_⟩
  rw [show iteratedDeriv 2 w s = deriv (deriv w) s by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact hd_diff.hasDerivAt

/-- Interval integrability of `deriv w` on `[c, d] ⊆ [a, b]` under a singular bound
`‖deriv w s‖ ≤ C * (1 + (s - a) ^ (σ - 1))` with `σ > 0`. -/
theorem intervalIntegrable_deriv_of_sing_bound {a b c d C σ : ℝ} {w : ℝ → E}
    (hC : 0 ≤ C) (hσ : 0 < σ) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hw_c2 : ContDiffOn ℝ 2 w (Ioo a b))
    (hw_d1 : ∀ s ∈ Ioo a b, ‖deriv w s‖ ≤ C * (1 + (s - a) ^ (σ - 1))) :
    IntervalIntegrable (deriv w) volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd]
  have hmeas : AEStronglyMeasurable (deriv w) (volume.restrict (Ioo c d)) :=
    ((continuousOn_deriv_of_contDiffOn_two hw_c2).mono fun s hs ↦
      ⟨hac.trans_lt (mem_Ioo.mp hs).1, (mem_Ioo.mp hs).2.trans_le hdb⟩).aestronglyMeasurable
      measurableSet_Ioo
  have hdom : IntervalIntegrable (fun s : ℝ ↦ C * (1 + (s - a) ^ (σ - 1))) volume c d := by
    refine (intervalIntegrable_const.add ?_).const_mul C
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := c - a) (b := d - a)
      (r := σ - 1) (by linarith)).comp_sub_right a
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd] at hdom
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [mem_Ioo] at hs
  have hs_in : s ∈ Ioo a b := ⟨hac.trans_lt hs.1, hs.2.trans_le hdb⟩
  have hnn : 0 ≤ C * (1 + (s - a) ^ (σ - 1)) :=
    mul_nonneg hC (add_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr (hac.trans hs.1.le)) _))
  simpa [Real.norm_of_nonneg hnn] using hw_d1 s hs_in

/-- Interval integrability of `(T - s) ^ (-β) • deriv w s` on `[c, d] ⊆ [a, b]` with `d ≤ T`
and `β < 1`, `0 < σ`. -/
theorem intervalIntegrable_rpow_smul_deriv_of_sing_bound {a b c d T β C σ : ℝ} {w : ℝ → E}
    (hβ : β < 1) (hC : 0 ≤ C) (hσ : 0 < σ) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hdT : d ≤ T) (hw_c2 : ContDiffOn ℝ 2 w (Ioo a b))
    (hw_d1 : ∀ s ∈ Ioo a b, ‖deriv w s‖ ≤ C * (1 + (s - a) ^ (σ - 1))) :
    IntervalIntegrable (fun s : ℝ ↦ (T - s) ^ (-β) • deriv w s) volume c d := by
  rcases eq_or_lt_of_le hcd with rfl | hcd_lt
  · exact IntervalIntegrable.refl
  · let mid := (c + d) / 2
    have hcm : c < mid := by dsimp [mid]; linarith
    have hmd : mid < d := by dsimp [mid]; linarith
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (T - s) ^ (-β) • deriv w s) volume c mid := by
      have hderiv := intervalIntegrable_deriv_of_sing_bound hC hσ hac hcm.le (hmd.le.trans hdb)
        hw_c2 hw_d1
      have hpow : ContinuousOn (fun s : ℝ ↦ (T - s) ^ (-β)) (uIcc c mid) := by
        refine (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ Or.inl ?_
        rw [uIcc_of_le hcm.le] at hs
        have hlt : s < T := hs.2.trans_lt (hmd.trans_le hdT)
        exact sub_ne_zero.mpr hlt.ne'
      exact hderiv.continuousOn_smul hpow
    have h2 : IntervalIntegrable (fun s : ℝ ↦ (T - s) ^ (-β) • deriv w s) volume mid d := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hmd.le]
      have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (T - s) ^ (-β) • deriv w s)
          (volume.restrict (Ioo mid d)) := by
        have hc_d : ContinuousOn (deriv w) (Ioo mid d) :=
          (continuousOn_deriv_of_contDiffOn_two hw_c2).mono
            (fun s hs ↦ ⟨hac.trans_lt (hcm.trans hs.1), hs.2.trans_le hdb⟩)
        have hc_p : ContinuousOn (fun s : ℝ ↦ (T - s) ^ (-β)) (Ioo mid d) :=
          (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
            Or.inl (sub_ne_zero.mpr (ne_of_gt (hs.2.trans_le hdT)))
        exact (hc_p.smul hc_d).aestronglyMeasurable measurableSet_Ioo
      let M := C * (1 + max ((mid - a) ^ (σ - 1)) ((d - a) ^ (σ - 1)))
      have hM_nn : 0 ≤ M := mul_nonneg hC (add_nonneg zero_le_one
        (le_max_of_le_left (Real.rpow_nonneg (sub_nonneg.mpr (hac.trans hcm.le)) _)))
      have hdom : IntervalIntegrable (fun s : ℝ ↦ M * (T - s) ^ (-β)) volume mid d := by
        refine IntervalIntegrable.const_mul ?_ M
        simpa [sub_sub] using (intervalIntegral.intervalIntegrable_rpow' (a := T - d) (b := T - mid)
          (r := -β) (by linarith)).comp_sub_left T |>.symm
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hmd.le] at hdom
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [mem_Ioo] at hs
      have hs_ab : s ∈ Ioo a b := ⟨hac.trans_lt (hcm.trans hs.1), hs.2.trans_le hdb⟩
      have hpow_le : (s - a) ^ (σ - 1) ≤ max ((mid - a) ^ (σ - 1)) ((d - a) ^ (σ - 1)) := by
        rcases le_or_gt (σ - 1) 0 with hle | hgt
        · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (hac.trans_lt hcm))
            (by linarith [hs.1]) hle)
        · exact le_max_of_le_right (Real.rpow_le_rpow
            (sub_nonneg.mpr (hac.trans (hcm.le.trans hs.1.le))) (by linarith [hs.2]) hgt.le)
      have hnorm : ‖(T - s) ^ (-β) • deriv w s‖ ≤ M * (T - s) ^ (-β) := by
        have hTs : 0 ≤ (T - s) ^ (-β) := Real.rpow_nonneg (sub_nonneg.mpr (hs.2.le.trans hdT)) _
        rw [norm_smul, Real.norm_of_nonneg hTs, mul_comm]
        have h1add : 1 + (s - a) ^ (σ - 1) ≤
            1 + max ((mid - a) ^ (σ - 1)) ((d - a) ^ (σ - 1)) := by linarith
        exact mul_le_mul_of_nonneg_right
          ((hw_d1 s hs_ab).trans (mul_le_mul_of_nonneg_left h1add hC)) hTs
      have hT_nn : 0 ≤ M * (T - s) ^ (-β) :=
        mul_nonneg hM_nn (Real.rpow_nonneg (sub_nonneg.mpr (hs.2.le.trans hdT)) _)
      simpa [Real.norm_of_nonneg hT_nn] using hnorm
    exact h1.trans h2

variable [CompleteSpace E]

/-- Fundamental theorem of calculus for `w` on `[c, d] ⊆ [a, b]` under continuity on `[a, b]`
and singular derivative bound `‖deriv w s‖ ≤ C * (1 + (s - a) ^ (σ - 1))` (`σ > 0`). -/
theorem integral_deriv_eq_sub_of_sing_bound {a b c d C σ : ℝ} {w : ℝ → E}
    (hC : 0 ≤ C) (hσ : 0 < σ) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hw_cont : ContinuousOn w (Icc a b)) (hw_c2 : ContDiffOn ℝ 2 w (Ioo a b))
    (hw_d1 : ∀ s ∈ Ioo a b, ‖deriv w s‖ ≤ C * (1 + (s - a) ^ (σ - 1))) :
    ∫ s in c..d, deriv w s = w d - w c :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd
    (hw_cont.mono (Icc_subset_Icc hac hdb))
    (fun _s hs ↦ (hasDerivAt_of_contDiffOn_two hw_c2 ⟨hac.trans_lt hs.1, hs.2.trans_le hdb⟩).1)
    (intervalIntegrable_deriv_of_sing_bound hC hσ hac hcd hdb hw_c2 hw_d1)

/-- Interior secant derivative and interpolation error bounds on `[c, d] ⊆ (a, b]` with `a < c`. -/
theorem norm_sub_secant_deriv_le {a b c d M : ℝ} {w : ℝ → E}
    (hac : a < c) (hcd : c < d) (hdb : d ≤ b) (hM : 0 ≤ M)
    (hw_cont : ContinuousOn w (Icc c d)) (hw_c2 : ContDiffOn ℝ 2 w (Ioo a b))
    (hw_d2 : ∀ r ∈ Ioo c d, ‖iteratedDeriv 2 w r‖ ≤ M) :
    (∀ s ∈ Ioo c d, ‖deriv w s - (d - c)⁻¹ • (w d - w c)‖ ≤ (d - c) * M) ∧
      (∀ s ∈ Icc c d, ‖w s - w c - ((s - c) / (d - c)) • (w d - w c)‖ ≤ (d - c) ^ 2 * M) := by
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hc_sub : ∀ r ∈ Ioo c d, HasDerivAt w (deriv w r) r ∧
      HasDerivAt (deriv w) (iteratedDeriv 2 w r) r := fun r hr ↦
    hasDerivAt_of_contDiffOn_two hw_c2 ⟨hac.trans hr.1, hr.2.trans_le hdb⟩
  have hderiv_sub : ∀ s ∈ Ioo c d, ∀ r ∈ Ioo c d, ‖deriv w s - deriv w r‖ ≤ (d - c) * M := by
    intro s hs r hr
    have hdiff_on : ∀ t ∈ Icc (min s r) (max s r),
        HasDerivWithinAt (deriv w) (iteratedDeriv 2 w t) (Icc (min s r) (max s r)) t :=
      fun t ht ↦ (hc_sub t ⟨(lt_min hs.1 hr.1).trans_le ht.1,
        ht.2.trans_lt (max_lt hs.2 hr.2)⟩).2.hasDerivWithinAt
    have hbd := (convex_Icc (min s r) (max s r)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv w) (f' := iteratedDeriv 2 w) hdiff_on (fun t ht ↦ hw_d2 t
        ⟨(lt_min hs.1 hr.1).trans_le ht.1, ht.2.trans_lt (max_lt hs.2 hr.2)⟩)
      (mem_Icc.mpr ⟨min_le_right s r, le_max_right s r⟩)
      (mem_Icc.mpr ⟨min_le_left s r, le_max_left s r⟩)
    have hdist : ‖s - r‖ ≤ d - c := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hs.1, hs.2, hr.1, hr.2]
    exact hbd.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdist hM)
  have hd_int : IntervalIntegrable (deriv w) volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le]
    let mid := (c + d) / 2
    have hmid : mid ∈ Ioo c d := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    let C0 := ‖deriv w mid‖ + (d - c) * M
    have hmeas : AEStronglyMeasurable (deriv w) (volume.restrict (Ioo c d)) :=
      ((continuousOn_deriv_of_contDiffOn_two hw_c2).mono fun s hs ↦
        ⟨hac.trans (mem_Ioo.mp hs).1, (mem_Ioo.mp hs).2.trans_le hdb⟩).aestronglyMeasurable
        measurableSet_Ioo
    refine (integrableOn_const (C := C0) measure_Ioo_lt_top.ne).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [mem_Ioo] at hs
    have hle := hderiv_sub s hs mid hmid
    have hnorm : ‖deriv w s‖ ≤ C0 := by
      have : ‖deriv w s‖ ≤ ‖deriv w s - deriv w mid‖ + ‖deriv w mid‖ := by
        simpa using norm_add_le (deriv w s - deriv w mid) (deriv w mid)
      linarith
    have hC0 : 0 ≤ C0 := add_nonneg (norm_nonneg _) (mul_nonneg hdc.le hM)
    simpa [Real.norm_of_nonneg hC0] using hnorm
  have hftc : ∫ r in c..d, deriv w r = w d - w c :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd.le hw_cont
      (fun r hr ↦ (hc_sub r hr).1) hd_int
  have hd_le : ∀ s ∈ Ioo c d, ‖deriv w s - (d - c)⁻¹ • (w d - w c)‖ ≤ (d - c) * M := by
    intro s hs
    have hconst : deriv w s = (d - c)⁻¹ • ∫ _r in c..d, deriv w s := by
      rw [intervalIntegral.integral_const, smul_smul, inv_mul_cancel₀ hdc.ne', one_smul]
    have hsub : deriv w s - (d - c)⁻¹ • (w d - w c) =
        (d - c)⁻¹ • ∫ r in c..d, (deriv w s - deriv w r) := by
      conv_lhs => rw [hconst, ← hftc]
      rw [← smul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const hd_int]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdc.le)]
    have hint_ae :
        ∫ r in c..d, (deriv w s - deriv w r) = ∫ r in Ioo c d, (deriv w s - deriv w r) := by
      rw [intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo]
    rw [hint_ae]
    have hnorm_int : ‖∫ r in Ioo c d, (deriv w s - deriv w r)‖ ≤
        ((d - c) * M) * (volume (Ioo c d)).toReal :=
      norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun r hr ↦ hderiv_sub s hs r hr
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal hdc.le] at hnorm_int
    calc (d - c)⁻¹ * ‖∫ r in Ioo c d, (deriv w s - deriv w r)‖
        ≤ (d - c)⁻¹ * ((d - c) * M * (d - c)) :=
          mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr hdc.le)
      _ = (d - c) * M := by field_simp [hdc.ne']
  refine ⟨hd_le, fun s hs ↦ ?_⟩
  let g : ℝ → E := fun r ↦ w r - w c - ((r - c) / (d - c)) • (w d - w c)
  have hg_cont : ContinuousOn g (Icc c s) := by
    refine (hw_cont.mono (Icc_subset_Icc le_rfl hs.2)).sub continuousOn_const |>.sub ?_
    exact ((continuousOn_id.sub continuousOn_const).div_const _).smul continuousOn_const
  have hg_deriv : ∀ r ∈ Ioo c s, HasDerivAt g (deriv w r - (d - c)⁻¹ • (w d - w c)) r := by
    intro r hr
    have h1 := (hc_sub r ⟨hr.1, hr.2.trans_le hs.2⟩).1
    have h2 : HasDerivAt (fun x : ℝ ↦ ((x - c) / (d - c)) • (w d - w c))
        ((d - c)⁻¹ • (w d - w c)) r := by
      simpa [one_div] using (((hasDerivAt_id' r).sub_const c).div_const (d - c)).smul_const
        (w d - w c)
    exact (h1.sub_const (w c)).sub h2
  have hg_int : IntervalIntegrable (fun r ↦ deriv w r - (d - c)⁻¹ • (w d - w c)) volume c s :=
    (hd_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hcd.le]; exact hs))).sub
      intervalIntegrable_const
  have hg_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hg_cont hg_deriv hg_int
  have hgc : g c = 0 := by simp [g]
  rw [hgc, sub_zero] at hg_eq
  rw [show w s - w c - ((s - c) / (d - c)) • (w d - w c) = g s from rfl, ← hg_eq,
    intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
  have hnorm_int : ‖∫ r in Ioo c s, (deriv w r - (d - c)⁻¹ • (w d - w c))‖ ≤
      ((d - c) * M) * (volume (Ioo c s)).toReal :=
    norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun r hr ↦
      hd_le r ⟨hr.1, hr.2.trans_le hs.2⟩
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs.1)] at hnorm_int
  calc ‖∫ r in Ioo c s, (deriv w r - (d - c)⁻¹ • (w d - w c))‖
      ≤ (d - c) * M * (s - c) := hnorm_int
    _ ≤ (d - c) * M * (d - c) := by gcongr; exact hs.2
    _ = (d - c) ^ 2 * M := by ring

/-- First-step secant error bounds on `[a, d] ⊆ [a, b]` when `1 < σ` (`σ - 2 > -1`). -/
theorem norm_sub_secant_first_gt_one {a b d C σ : ℝ} {w : ℝ → E}
    (had : a < d) (hdb : d ≤ b) (hC : 0 ≤ C) (hσ : 1 < σ)
    (hw_cont : ContinuousOn w (Icc a d)) (hw_c2 : ContDiffOn ℝ 2 w (Ioo a b))
    (hw_d1 : ∀ r ∈ Ioo a b, ‖deriv w r‖ ≤ C * (1 + (r - a) ^ (σ - 1)))
    (hw_d2 : ∀ r ∈ Ioo a b, ‖iteratedDeriv 2 w r‖ ≤ C * (1 + (r - a) ^ (σ - 2))) :
    let I₂ := C * ((d - a) + (d - a) ^ (σ - 1) / (σ - 1))
    (∀ s ∈ Ioo a d, ‖deriv w s - (d - a)⁻¹ • (w d - w a)‖ ≤ I₂) ∧
      (∀ s ∈ Icc a d, ‖w s - w a - ((s - a) / (d - a)) • (w d - w a)‖ ≤ (d - a) * I₂) := by
  intro I₂
  have hda : 0 < d - a := sub_pos.mpr had
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have hI₂_nn : 0 ≤ I₂ := mul_nonneg hC (add_nonneg hda.le
    (div_nonneg (Real.rpow_nonneg hda.le _) hσ1.le))
  have hd2_int : IntervalIntegrable (fun r : ℝ ↦ C * (1 + (r - a) ^ (σ - 2))) volume a d := by
    refine (intervalIntegrable_const.add ?_).const_mul C
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := d - a)
      (r := σ - 2) (by linarith)).comp_sub_right a
  have hI₂_eq : ∫ r in a..d, C * (1 + (r - a) ^ (σ - 2)) = I₂ := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const]
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
        intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (σ - 2)) a, sub_self,
        integral_rpow (Or.inl (by linarith)), show σ - 2 + 1 = σ - 1 by ring,
        Real.zero_rpow hσ1.ne', sub_zero]
    · simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := d - a)
        (r := σ - 2) (by linarith)).comp_sub_right a
  have hderiv_sub : ∀ s ∈ Ioo a d, ∀ r ∈ Ioo a d, ‖deriv w s - deriv w r‖ ≤ I₂ := by
    intro s hs r hr
    have ha_min : a < min s r := lt_min hs.1 hr.1
    have hmax_d : max s r < d := max_lt hs.2 hr.2
    have hd2_sub : IntervalIntegrable (fun t ↦ iteratedDeriv 2 w t) volume (min s r) (max s r) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le min_le_max]
      exact (continuousOn_iteratedDeriv_two_of_contDiffOn hw_c2).mono
        (fun t ht ↦ ⟨ha_min.trans_le ht.1, ht.2.trans_lt (hmax_d.trans_le hdb)⟩)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (min_le_max (a := s) (b := r))
      ((continuousOn_deriv_of_contDiffOn_two hw_c2).mono
        (fun t ht ↦ ⟨ha_min.trans_le ht.1, ht.2.trans_lt (hmax_d.trans_le hdb)⟩))
      (fun t ht ↦ (hasDerivAt_of_contDiffOn_two hw_c2
        ⟨ha_min.trans ht.1, ht.2.trans (hmax_d.trans_le hdb)⟩).2) hd2_sub
    have hnorm_sub : ‖deriv w s - deriv w r‖ = ‖∫ t in min s r..max s r, iteratedDeriv 2 w t‖ := by
      rcases le_total s r with hsr | hrs
      · rw [min_eq_left hsr, max_eq_right hsr] at hftc ⊢
        rw [hftc, norm_sub_rev]
      · rw [min_eq_right hrs, max_eq_left hrs] at hftc ⊢
        rw [hftc]
    rw [hnorm_sub]
    calc ‖∫ t in min s r..max s r, iteratedDeriv 2 w t‖
        ≤ ∫ t in min s r..max s r, ‖iteratedDeriv 2 w t‖ :=
          intervalIntegral.norm_integral_le_integral_norm min_le_max
      _ ≤ ∫ t in min s r..max s r, C * (1 + (t - a) ^ (σ - 2)) := by
          refine intervalIntegral.integral_mono_on min_le_max hd2_sub.norm
            (hd2_int.mono_set (by
              rw [uIcc_of_le min_le_max, uIcc_of_le had.le]
              exact Icc_subset_Icc ha_min.le hmax_d.le))
            fun t ht ↦ hw_d2 t ⟨ha_min.trans_le ht.1, ht.2.trans_lt (hmax_d.trans_le hdb)⟩
      _ ≤ ∫ t in a..d, C * (1 + (t - a) ^ (σ - 2)) := by
          refine intervalIntegral.integral_mono_interval ha_min.le min_le_max hmax_d.le ?_ hd2_int
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact mul_nonneg hC (add_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _))
      _ = I₂ := hI₂_eq
  have hd_le : ∀ s ∈ Ioo a d, ‖deriv w s - (d - a)⁻¹ • (w d - w a)‖ ≤ I₂ := by
    intro s hs
    have hbd_c : ∀ c ∈ Ioo a s, ‖(d - c) • deriv w s - (w d - w c)‖ ≤ (d - c) * I₂ := by
      intro c hc
      have hcd : c < d := hc.2.trans hs.2
      have hftc : ∫ r in c..d, deriv w r = w d - w c :=
        integral_deriv_eq_sub_of_sing_bound (b := d) hC (by linarith) hc.1.le hcd.le le_rfl
          hw_cont (hw_c2.mono (Ioo_subset_Ioo_right hdb))
          fun r hr ↦ hw_d1 r ⟨hr.1, hr.2.trans_le hdb⟩
      have hconst : (d - c) • deriv w s = ∫ _r in c..d, deriv w s := by
        rw [intervalIntegral.integral_const]
      rw [hconst, ← hftc, ← intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegrable_deriv_of_sing_bound hC (by linarith) hc.1.le hcd.le hdb hw_c2 hw_d1),
        intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo]
      have hint := norm_setIntegral_le_of_norm_le_const (C := I₂) (measure_Ioo_lt_top (μ := volume))
        fun r hr ↦ hderiv_sub s hs r ⟨hc.1.trans hr.1, hr.2⟩
      simp only [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.le)]
        at hint
      linarith [hint]
    have hlim_l : Tendsto (fun c : ℝ ↦ ‖(d - c) • deriv w s - (w d - w c)‖) (𝓝[>] a)
        (𝓝 ‖(d - a) • deriv w s - (w d - w a)‖) := by
      have hw_c : Tendsto w (𝓝[>] a) (𝓝 (w a)) := by
        have hle : 𝓝[>] a ≤ 𝓝[Icc a d] a :=
          nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT had) fun _ hx ↦
            ⟨hx.1.le, hx.2.le⟩)
        exact (hw_cont a ⟨le_rfl, had.le⟩).tendsto.mono_left hle
      exact ((((tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds).smul
        tendsto_const_nhds).sub (tendsto_const_nhds.sub hw_c)).norm
    have hlim_r : Tendsto (fun c : ℝ ↦ (d - c) * I₂) (𝓝[>] a) (𝓝 ((d - a) * I₂)) :=
      ((tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
    have hle_mul : ‖(d - a) • deriv w s - (w d - w a)‖ ≤ (d - a) * I₂ :=
      le_of_tendsto_of_tendsto hlim_l hlim_r
        (by filter_upwards [Ioo_mem_nhdsGT hs.1] with c hc; exact hbd_c c hc)
    have hsmul : deriv w s - (d - a)⁻¹ • (w d - w a) =
        (d - a)⁻¹ • ((d - a) • deriv w s - (w d - w a)) := by
      conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ hda.ne', one_smul]
    rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hda.le)]
    calc (d - a)⁻¹ * ‖(d - a) • deriv w s - (w d - w a)‖
        ≤ (d - a)⁻¹ * ((d - a) * I₂) := mul_le_mul_of_nonneg_left hle_mul (inv_nonneg.mpr hda.le)
      _ = I₂ := by field_simp [hda.ne']
  refine ⟨hd_le, fun s hs ↦ ?_⟩
  let g : ℝ → E := fun r ↦ w r - w a - ((r - a) / (d - a)) • (w d - w a)
  have hg_cont : ContinuousOn g (Icc a s) := by
    refine (hw_cont.mono (Icc_subset_Icc le_rfl hs.2)).sub continuousOn_const |>.sub ?_
    exact ((continuousOn_id.sub continuousOn_const).div_const _).smul continuousOn_const
  have hg_deriv : ∀ r ∈ Ioo a s, HasDerivAt g (deriv w r - (d - a)⁻¹ • (w d - w a)) r := by
    intro r hr
    have h1 := (hasDerivAt_of_contDiffOn_two hw_c2 ⟨hr.1, hr.2.trans_le (hs.2.trans hdb)⟩).1
    have h2 : HasDerivAt (fun x : ℝ ↦ ((x - a) / (d - a)) • (w d - w a))
        ((d - a)⁻¹ • (w d - w a)) r := by
      simpa [one_div] using (((hasDerivAt_id' r).sub_const a).div_const (d - a)).smul_const
        (w d - w a)
    exact (h1.sub_const (w a)).sub h2
  have hg_int : IntervalIntegrable (fun r ↦ deriv w r - (d - a)⁻¹ • (w d - w a)) volume a s :=
    (intervalIntegrable_deriv_of_sing_bound hC (by linarith) le_rfl hs.1 (hs.2.trans hdb)
      hw_c2 hw_d1).sub intervalIntegrable_const
  have hg_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hg_cont hg_deriv hg_int
  have hgc : g a = 0 := by simp [g]
  rw [hgc, sub_zero] at hg_eq
  rw [show w s - w a - ((s - a) / (d - a)) • (w d - w a) = g s from rfl, ← hg_eq,
    intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
  have hnorm_int : ‖∫ r in Ioo a s, (deriv w r - (d - a)⁻¹ • (w d - w a))‖ ≤
      I₂ * (volume (Ioo a s)).toReal :=
    norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun r hr ↦
      hd_le r ⟨hr.1, hr.2.trans_le hs.2⟩
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs.1)] at hnorm_int
  calc ‖∫ r in Ioo a s, (deriv w r - (d - a)⁻¹ • (w d - w a))‖
      ≤ I₂ * (s - a) := hnorm_int
    _ ≤ I₂ * (d - a) := mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) hI₂_nn
    _ = (d - a) * I₂ := mul_comm _ _

/-- First-step secant interpolation bound on `[a, d] ⊆ [a, b]` when `0 < σ ≤ 1`. -/
theorem norm_sub_secant_first_le_one {a b d C σ : ℝ} {w : ℝ → E}
    (had : a < d) (hdb : d ≤ b) (hC : 0 ≤ C) (hσ : 0 < σ)
    (hw_cont : ContinuousOn w (Icc a d)) (hw_c2 : ContDiffOn ℝ 2 w (Ioo a b))
    (hw_d1 : ∀ r ∈ Ioo a b, ‖deriv w r‖ ≤ C * (1 + (r - a) ^ (σ - 1))) :
    let I₁ := C * ((d - a) + (d - a) ^ σ / σ)
    ‖w d - w a‖ ≤ I₁ ∧
      ∀ s ∈ Icc a d, ‖w s - w a - ((s - a) / (d - a)) • (w d - w a)‖ ≤ 2 * I₁ := by
  intro I₁
  have hda : 0 < d - a := sub_pos.mpr had
  have hw_diff : ∀ s ∈ Icc a d, ‖w s - w a‖ ≤ I₁ := by
    intro s hs
    have hftc : w s - w a = ∫ r in a..s, deriv w r :=
      (integral_deriv_eq_sub_of_sing_bound (b := d) hC hσ le_rfl hs.1 hs.2
        hw_cont (hw_c2.mono (Ioo_subset_Ioo_right hdb))
        fun r hr ↦ hw_d1 r ⟨hr.1, hr.2.trans_le hdb⟩).symm
    have hd1_int : IntervalIntegrable (fun r : ℝ ↦ C * (1 + (r - a) ^ (σ - 1))) volume a d := by
      refine (intervalIntegrable_const.add ?_).const_mul C
      simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := d - a)
        (r := σ - 1) (by linarith)).comp_sub_right a
    have hI₁_eq : ∫ r in a..d, C * (1 + (r - a) ^ (σ - 1)) = I₁ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const]
      · rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
          intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (σ - 1)) a, sub_self,
          integral_rpow (Or.inl (by linarith)), show σ - 1 + 1 = σ by ring,
          Real.zero_rpow hσ.ne', sub_zero]
      · simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := d - a)
          (r := σ - 1) (by linarith)).comp_sub_right a
    have hder_int := intervalIntegrable_deriv_of_sing_bound hC hσ le_rfl hs.1 (hs.2.trans hdb)
      hw_c2 hw_d1
    have hder_norm_int : IntegrableOn (fun r ↦ ‖deriv w r‖) (Ioo a s) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mp hder_int.norm
    have hd1_sub_int : IntegrableOn (fun r ↦ C * (1 + (r - a) ^ (σ - 1))) (Ioo a s) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mp
        (hd1_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le had.le]; exact hs)))
    rw [hftc]
    calc ‖∫ r in a..s, deriv w r‖
        ≤ ∫ r in a..s, ‖deriv w r‖ := intervalIntegral.norm_integral_le_integral_norm hs.1
      _ = ∫ r in Ioo a s, ‖deriv w r‖ := by
          rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
      _ ≤ ∫ r in Ioo a s, C * (1 + (r - a) ^ (σ - 1)) :=
          setIntegral_mono_on hder_norm_int hd1_sub_int measurableSet_Ioo fun r hr ↦
            hw_d1 r ⟨hr.1, hr.2.trans_le (hs.2.trans hdb)⟩
      _ = ∫ r in a..s, C * (1 + (r - a) ^ (σ - 1)) := by
          rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
      _ ≤ ∫ r in a..d, C * (1 + (r - a) ^ (σ - 1)) := by
          refine intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 ?_ hd1_int
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact mul_nonneg hC (add_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _))
      _ = I₁ := hI₁_eq
  refine ⟨hw_diff d ⟨had.le, le_rfl⟩, fun s hs ↦ ?_⟩
  have hcoef_le1 : |(s - a) / (d - a)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hs.1) hda.le), div_le_one hda]
    exact sub_le_sub_right hs.2 a
  calc ‖w s - w a - ((s - a) / (d - a)) • (w d - w a)‖
      ≤ ‖w s - w a‖ + ‖((s - a) / (d - a)) • (w d - w a)‖ := norm_sub_le _ _
    _ = ‖w s - w a‖ + |(s - a) / (d - a)| * ‖w d - w a‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ I₁ + 1 * I₁ := by gcongr; exacts [hw_diff s hs, hw_diff d ⟨had.le, le_rfl⟩]
    _ = 2 * I₁ := by ring

/-- Integration-by-parts bound for `(T - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))`
on `[c, d]` when `c < d < T` and the interpolation error is bounded by `B` on `[c, d]`. -/
theorem norm_integral_rpow_smul_sub_secant_ibp_le {a b c d T β B C σ : ℝ} {w : ℝ → E}
    (hβ0 : 0 < β) (_hβ1 : β < 1) (hC : 0 ≤ C) (hσ : 0 < σ) (_hB : 0 ≤ B)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hdT : d < T)
    (hw_cont : ContinuousOn w (Icc c d)) (hw_c2 : ContDiffOn ℝ 2 w (Ioo a b))
    (hw_d1 : ∀ r ∈ Ioo a b, ‖deriv w r‖ ≤ C * (1 + (r - a) ^ (σ - 1)))
    (hψ_bd : ∀ s ∈ Icc c d, ‖w s - w c - ((s - c) / (d - c)) • (w d - w c)‖ ≤ B) :
    ‖∫ s in c..d, (T - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))‖ ≤
      β * B * ∫ s in c..d, (T - s) ^ (-β - 1) := by
  have hdc : 0 < d - c := sub_pos.mpr hcd
  let u : ℝ → ℝ := fun s ↦ (T - s) ^ (-β)
  let u' : ℝ → ℝ := fun s ↦ β * (T - s) ^ (-β - 1)
  let ψ : ℝ → E := fun s ↦ w s - w c - ((s - c) / (d - c)) • (w d - w c)
  let ψ' : ℝ → E := fun s ↦ deriv w s - (d - c)⁻¹ • (w d - w c)
  have hu_cont : ContinuousOn u (uIcc c d) := by
    rw [uIcc_of_le hcd.le]
    exact (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (sub_ne_zero.mpr (ne_of_gt (hs.2.trans_lt hdT)))
  have hu_deriv : ∀ s ∈ Ioo c d, HasDerivAt u (u' s) s := fun s hs ↦ by
    have hTs : 0 < T - s := sub_pos.mpr (hs.2.trans hdT)
    have hpow := (hasDerivAt_const s T |>.sub (hasDerivAt_id' s)).rpow_const (p := -β)
      (Or.inl hTs.ne')
    convert hpow using 1
    simp [u', mul_comm]
  have hu'_cont : ContinuousOn u' (uIcc c d) := by
    rw [uIcc_of_le hcd.le]
    exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (sub_ne_zero.mpr (ne_of_gt (hs.2.trans_lt hdT))))
  have hu'_int : IntervalIntegrable u' volume c d := hu'_cont.intervalIntegrable
  have hψ_cont_icc : ContinuousOn ψ (Icc c d) :=
    (hw_cont.sub continuousOn_const).sub
      (((continuousOn_id.sub continuousOn_const).div_const _).smul continuousOn_const)
  have hψ_cont : ContinuousOn ψ (uIcc c d) := by rwa [uIcc_of_le hcd.le]
  have hψ_deriv : ∀ s ∈ Ioo c d, HasDerivAt ψ (ψ' s) s := fun s hs ↦ by
    have h1 := (hasDerivAt_of_contDiffOn_two hw_c2 ⟨hac.trans_lt hs.1, hs.2.trans_le hdb⟩).1
    have h2 : HasDerivAt (fun x : ℝ ↦ ((x - c) / (d - c)) • (w d - w c))
        ((d - c)⁻¹ • (w d - w c)) s := by
      simpa [one_div] using (((hasDerivAt_id' s).sub_const c).div_const (d - c)).smul_const
        (w d - w c)
    exact (h1.sub_const (w c)).sub h2
  have hψ'_int : IntervalIntegrable ψ' volume c d :=
    (intervalIntegrable_deriv_of_sing_bound hC hσ hac hcd.le hdb hw_c2 hw_d1).sub
      intervalIntegrable_const
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt hu_cont hψ_cont
    (fun s hs ↦ hu_deriv s (by rwa [min_eq_left hcd.le, max_eq_right hcd.le] at hs))
    (fun s hs ↦ hψ_deriv s (by rwa [min_eq_left hcd.le, max_eq_right hcd.le] at hs))
    hu'_int hψ'_int
  have hψc : ψ c = 0 := by simp [ψ]
  have hψd : ψ d = 0 := by simp [ψ, div_self hdc.ne']
  rw [hψc, hψd, smul_zero, smul_zero, sub_self, zero_sub] at hibp
  have hibp_norm : ‖∫ s in c..d, u s • ψ' s‖ = ‖∫ s in c..d, u' s • ψ s‖ := by
    rw [hibp, norm_neg]
  rw [show (∫ s in c..d, (T - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))) =
      ∫ s in c..d, u s • ψ' s from rfl, hibp_norm]
  have hsmul_int : IntervalIntegrable (fun s ↦ u' s • ψ s) volume c d :=
    (hu'_cont.smul hψ_cont).intervalIntegrable
  have hB_int : IntervalIntegrable (fun s ↦ β * B * (T - s) ^ (-β - 1)) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hcd.le]
    exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (sub_ne_zero.mpr (ne_of_gt (hs.2.trans_lt hdT))))
  calc ‖∫ s in c..d, u' s • ψ s‖
      ≤ ∫ s in c..d, ‖u' s • ψ s‖ := intervalIntegral.norm_integral_le_integral_norm hcd.le
    _ ≤ ∫ s in c..d, β * B * (T - s) ^ (-β - 1) := by
        refine intervalIntegral.integral_mono_on hcd.le hsmul_int.norm hB_int fun s hs ↦ ?_
        have hu'_nn : 0 ≤ u' s := mul_nonneg hβ0.le
          (Real.rpow_nonneg (sub_nonneg.mpr (hs.2.trans hdT.le)) _)
        rw [norm_smul, Real.norm_of_nonneg hu'_nn]
        calc u' s * ‖ψ s‖ ≤ u' s * B := mul_le_mul_of_nonneg_left (hψ_bd s hs) hu'_nn
          _ = β * B * (T - s) ^ (-β - 1) := by dsimp [u']; ring
    _ = β * B * ∫ s in c..d, (T - s) ^ (-β - 1) := intervalIntegral.integral_const_mul _ _

/-- Elementary bound `log x ≤ c⁻¹ * x ^ c` for `0 < c` and `1 ≤ x`. -/
theorem real_log_le_rpow_div {c x : ℝ} (hc : 0 < c) (hx : 1 ≤ x) :
    Real.log x ≤ c⁻¹ * x ^ c := by
  have hx0 : 0 < x := by linarith
  have hxc : 0 < x ^ c := Real.rpow_pos_of_pos hx0 c
  have h1 : c * Real.log x = Real.log (x ^ c) := by rw [Real.log_rpow hx0]
  have h2 : Real.log (x ^ c) ≤ x ^ c - 1 := Real.log_le_sub_one_of_pos hxc
  have h3 : Real.log (x ^ c) ≤ x ^ c := by linarith
  rw [← h1] at h3
  exact (le_inv_mul_iff₀ hc).mpr h3

/-- Piecewise integral bound for `∫ x in a..b, x ^ p` when `0 < a ≤ b`. -/
theorem integral_rpow_le_piecewise {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ( -1 < p → ∫ x in a..b, x ^ p ≤ (p + 1)⁻¹ * b ^ (p + 1) ) ∧
      ( p = -1 → ∫ x in a..b, x ^ p = Real.log (b / a) ) ∧
      ( p < -1 → ∫ x in a..b, x ^ p ≤ (-1 - p)⁻¹ * a ^ (p + 1) ) := by
  have h0_notin : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]; exact fun h ↦ absurd h.1 (not_le.mpr ha)
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hp1 : 0 < p + 1 := by linarith
    rw [integral_rpow (Or.inl hp), div_eq_inv_mul]
    have ha_nn : 0 ≤ a ^ (p + 1) := Real.rpow_nonneg ha.le _
    exact mul_le_mul_of_nonneg_left (sub_le_self _ ha_nn) (inv_nonneg.mpr hp1.le)
  · subst hp
    simpa [Real.rpow_neg_one] using integral_inv_of_pos ha (ha.trans_le hab)
  · have hp1 : p + 1 < 0 := by linarith
    have hp_ne : p ≠ -1 := hp.ne
    rw [integral_rpow (Or.inr ⟨hp_ne, h0_notin⟩)]
    have heq : (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) =
        (-1 - p)⁻¹ * (a ^ (p + 1) - b ^ (p + 1)) := by
      have hp1_ne : p + 1 ≠ 0 := hp1.ne
      have hm_ne : -1 - p ≠ 0 := by linarith
      field_simp [hp1_ne, hm_ne]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg (ha.trans_le hab).le _))
      (inv_nonneg.mpr (by linarith))

/-- Explicit value of `∫ s in a..(a + ρ), (a + ρ - s) ^ (-β)` for `0 < ρ` and `β < 1`. -/
theorem integral_sub_rpow_eq_div {a ρ β : ℝ} (_hρ : 0 < ρ) (hβ1 : β < 1) :
    ∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) = ρ ^ (1 - β) / (1 - β) := by
  have h1 : ∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) = ∫ u in (0 : ℝ)..ρ, u ^ (-β) := by
    simpa [sub_self] using (intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-β))
      (a + ρ) (a := a) (b := a + ρ))
  rw [h1, integral_rpow (Or.inl (by linarith)), show -β + 1 = 1 - β by ring,
    Real.zero_rpow (by linarith : 1 - β ≠ 0), sub_zero]

/-- Beta integral scaling identity: for `0 < ρ`, `0 < σ`, and `β < 1`,
`∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) * (s - a) ^ (σ - 1) = ρ ^ (σ - β) * B(σ, 1 - β)`. -/
theorem integral_sub_rpow_mul_rpow_eq {a ρ σ β : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hβ1 : β < 1) :
    ∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) * (s - a) ^ (σ - 1) =
      ρ ^ (σ - β) * ProbabilityTheory.beta σ (1 - β) := by
  have h1 : ∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) * (s - a) ^ (σ - 1) =
      ∫ u in (0 : ℝ)..ρ, (ρ - u) ^ (-β) * u ^ (σ - 1) := by
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ (ρ - u) ^ (-β) * u ^ (σ - 1)) a (a := a) (b := a + ρ)
    simp only [sub_self, add_sub_cancel_left] at hsub
    refine Eq.trans (intervalIntegral.integral_congr fun s _ ↦ ?_) hsub
    simp [show a + ρ - s = ρ - (s - a) by ring]
  have h2 : ∫ u in (0 : ℝ)..ρ, (ρ - u) ^ (-β) * u ^ (σ - 1) =
      ρ * ∫ t in (0 : ℝ)..1, (ρ * (1 - t)) ^ (-β) * (ρ * t) ^ (σ - 1) := by
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ (ρ - u) ^ (-β) * u ^ (σ - 1)) hρ.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hmul
    have hmul' := (eq_inv_mul_iff_mul_eq₀ hρ.ne').mp hmul
    rw [← hmul']
    refine congrArg (ρ * ·) (intervalIntegral.integral_congr fun t _ ↦ ?_)
    simp [show ρ - ρ * t = ρ * (1 - t) by ring]
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow hσ (sub_pos.mpr hβ1)
  have hcongr : ∫ t in (0 : ℝ)..1, (ρ * (1 - t)) ^ (-β) * (ρ * t) ^ (σ - 1) =
      ρ ^ (σ - β - 1) * ∫ t in (0 : ℝ)..1, t ^ (σ - 1) * (1 - t) ^ ((1 - β) - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [Real.mul_rpow hρ.le h1t, Real.mul_rpow hρ.le ht0, show (1 - β) - 1 = -β by ring]
    have hexp : ρ ^ (-β) * ρ ^ (σ - 1) = ρ ^ (σ - β - 1) := by
      rw [← Real.rpow_add hρ]; congr 1; ring
    calc ρ ^ (-β) * (1 - t) ^ (-β) * (ρ ^ (σ - 1) * t ^ (σ - 1))
        = (ρ ^ (-β) * ρ ^ (σ - 1)) * (t ^ (σ - 1) * (1 - t) ^ (-β)) := by ring
      _ = ρ ^ (σ - β - 1) * (t ^ (σ - 1) * (1 - t) ^ (-β)) := by rw [hexp]
  rw [h1, h2, hcongr, hbeta, ← mul_assoc]
  conv_lhs => arg 1; lhs; rw [← Real.rpow_one ρ]
  rw [← Real.rpow_add hρ, show 1 + (σ - β - 1) = σ - β by ring]

/-- Error integral bound on the first step `[a, a + ρ]` of a block when `T = a + ρ`. -/
theorem norm_integral_first_step_eq_end {τ β C σ : ℝ}
    (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hσ : 0 < σ) :
    ∃ K > 0, ∀ {a b ρ : ℝ} {w : ℝ → E}, 0 < ρ → ρ ≤ τ → a + ρ ≤ b →
      ContinuousOn w (Icc a (a + ρ)) → ContDiffOn ℝ 2 w (Ioo a b) →
      (∀ r ∈ Ioo a b, ‖deriv w r‖ ≤ C * (1 + (r - a) ^ (σ - 1))) →
      (∀ r ∈ Ioo a b, ‖iteratedDeriv 2 w r‖ ≤ C * (1 + (r - a) ^ (σ - 2))) →
      ‖∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) •
          (deriv w s - ρ⁻¹ • (w (a + ρ) - w a))‖ ≤
        K * (ρ ^ (σ - β) + ρ ^ (2 - β)) := by
  have hB_pos : 0 < ProbabilityTheory.beta σ (1 - β) :=
    ProbabilityTheory.beta_pos hσ (sub_pos.mpr hβ1)
  rcases le_or_gt σ 1 with hσ1 | hσ1
  · let K := C * ((1 + τ ^ (1 - σ)) * ProbabilityTheory.beta σ (1 - β) +
      (τ ^ (1 - σ) + σ⁻¹) / (1 - β)) + 1
    refine ⟨K, by positivity, fun {a b ρ w} hρ hρτ hab hw_cont hw_c2 hw_d1 _ ↦ ?_⟩
    have h1 := norm_sub_secant_first_le_one (had := lt_add_of_pos_right a hρ) hab hC hσ
      hw_cont hw_c2 hw_d1
    have hdiff_le : ‖w (a + ρ) - w a‖ ≤ C * (τ ^ (1 - σ) + σ⁻¹) * ρ ^ σ := by
      have hsec := h1.1
      simp only [add_sub_cancel_left] at hsec
      have hρ_le_rpow : ρ ≤ τ ^ (1 - σ) * ρ ^ σ := by
        calc ρ = ρ ^ (1 - σ) * ρ ^ σ := by
              rw [← Real.rpow_add hρ, show (1 - σ) + σ = 1 by ring, Real.rpow_one]
          _ ≤ τ ^ (1 - σ) * ρ ^ σ := by gcongr
      calc ‖w (a + ρ) - w a‖ ≤ C * (ρ + ρ ^ σ / σ) := hsec
        _ ≤ C * (τ ^ (1 - σ) * ρ ^ σ + ρ ^ σ / σ) := by gcongr
        _ = C * (τ ^ (1 - σ) + σ⁻¹) * ρ ^ σ := by ring
    have hsec_term : ‖∫ s in a..(a + ρ),
        (a + ρ - s) ^ (-β) • (ρ⁻¹ • (w (a + ρ) - w a))‖ ≤
        C * (τ ^ (1 - σ) + σ⁻¹) / (1 - β) * ρ ^ (σ - β) := by
      rw [intervalIntegral.integral_smul_const, norm_smul, norm_smul, Real.norm_of_nonneg
          (inv_nonneg.mpr hρ.le)]
      have hint_eq : ∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) = ρ ^ (1 - β) / (1 - β) :=
        integral_sub_rpow_eq_div hρ hβ1
      have hint_nn : 0 ≤ ρ ^ (1 - β) / (1 - β) := by positivity
      rw [hint_eq, Real.norm_of_nonneg hint_nn]
      have hpow : ρ ^ (1 - β) * (ρ ^ σ * ρ⁻¹) = ρ ^ (σ - β) := by
        rw [← Real.rpow_neg_one ρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
        congr 1; ring
      calc (ρ ^ (1 - β) / (1 - β)) * (ρ⁻¹ * ‖w (a + ρ) - w a‖)
          ≤ (ρ ^ (1 - β) / (1 - β)) * (ρ⁻¹ * (C * (τ ^ (1 - σ) + σ⁻¹) * ρ ^ σ)) := by gcongr
        _ = C * (τ ^ (1 - σ) + σ⁻¹) / (1 - β) * (ρ ^ (1 - β) * (ρ ^ σ * ρ⁻¹)) := by ring
        _ = C * (τ ^ (1 - σ) + σ⁻¹) / (1 - β) * ρ ^ (σ - β) := by rw [hpow]
    have hder_int := intervalIntegrable_rpow_smul_deriv_of_sing_bound hβ1 hC hσ le_rfl
      (lt_add_of_pos_right a hρ).le hab le_rfl hw_c2 hw_d1
    have hconst_int : IntervalIntegrable
        (fun s : ℝ ↦ (a + ρ - s) ^ (-β) • (ρ⁻¹ • (w (a + ρ) - w a))) volume a (a + ρ) := by
      have hpow_int : IntervalIntegrable (fun s : ℝ ↦ (a + ρ - s) ^ (-β)) volume a (a + ρ) := by
        simpa [sub_sub] using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ρ)
          (r := -β) (by linarith)).comp_sub_left (a + ρ) |>.symm
      exact ⟨hpow_int.1.smul_const _, hpow_int.2.smul_const _⟩
    have hder_term : ‖∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) • deriv w s‖ ≤
        C * (1 + τ ^ (1 - σ)) * ProbabilityTheory.beta σ (1 - β) * ρ ^ (σ - β) := by
      have hbeta_int : IntervalIntegrable
          (fun s : ℝ ↦ C * (1 + τ ^ (1 - σ)) * ((a + ρ - s) ^ (-β) * (s - a) ^ (σ - 1)))
          volume a (a + ρ) := by
        refine IntervalIntegrable.const_mul ?_ _
        have h := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
          (p := a) (q := a + ρ) (α := σ - 1) (β := -β) (by linarith) (by linarith)
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (lt_add_of_pos_right a hρ).le] at h ⊢
        refine h.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
        rw [mem_Ioo] at hs
        dsimp only
        rw [mul_comm, abs_of_pos (sub_pos.mpr hs.1), abs_of_neg (sub_neg.mpr hs.2), neg_sub]
      have hint_beta : ∫ s in a..(a + ρ),
          C * (1 + τ ^ (1 - σ)) * ((a + ρ - s) ^ (-β) * (s - a) ^ (σ - 1)) =
          C * (1 + τ ^ (1 - σ)) * ProbabilityTheory.beta σ (1 - β) * ρ ^ (σ - β) := by
        rw [intervalIntegral.integral_const_mul, integral_sub_rpow_mul_rpow_eq hρ hσ hβ1]
        ring
      have h1_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le
        (lt_add_of_pos_right a hρ).le).mp hder_int.norm
      have h2_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le
        (lt_add_of_pos_right a hρ).le).mp hbeta_int
      calc ‖∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) • deriv w s‖
          ≤ ∫ s in a..(a + ρ), ‖(a + ρ - s) ^ (-β) • deriv w s‖ :=
            intervalIntegral.norm_integral_le_integral_norm (lt_add_of_pos_right a hρ).le
        _ = ∫ s in Ioo a (a + ρ), ‖(a + ρ - s) ^ (-β) • deriv w s‖ := by
            rw [intervalIntegral.integral_of_le (lt_add_of_pos_right a hρ).le,
              integral_Ioc_eq_integral_Ioo]
        _ ≤ ∫ s in Ioo a (a + ρ),
            C * (1 + τ ^ (1 - σ)) * ((a + ρ - s) ^ (-β) * (s - a) ^ (σ - 1)) := by
            refine setIntegral_mono_on h1_int h2_int measurableSet_Ioo fun s hs ↦ ?_
            have hsn : 0 < s - a := sub_pos.mpr hs.1
            have hsr : s - a ≤ ρ := by linarith [hs.2]
            have hst : s - a ≤ τ := hsr.trans hρτ
            have h1_rpow : (1 : ℝ) ≤ τ ^ (1 - σ) * (s - a) ^ (σ - 1) := by
              calc (1 : ℝ) = (s - a) ^ (1 - σ) * (s - a) ^ (σ - 1) := by
                    rw [← Real.rpow_add hsn, show (1 - σ) + (σ - 1) = 0 by ring, Real.rpow_zero]
                _ ≤ τ ^ (1 - σ) * (s - a) ^ (σ - 1) := by gcongr
            have hle_d : ‖deriv w s‖ ≤ C * (1 + τ ^ (1 - σ)) * (s - a) ^ (σ - 1) := by
              calc ‖deriv w s‖ ≤ C * (1 + (s - a) ^ (σ - 1)) :=
                    hw_d1 s ⟨hs.1, hs.2.trans_le hab⟩
                _ ≤ C * (τ ^ (1 - σ) * (s - a) ^ (σ - 1) + (s - a) ^ (σ - 1)) := by
                    gcongr
                _ = C * (1 + τ ^ (1 - σ)) * (s - a) ^ (σ - 1) := by ring
            have hTs : 0 ≤ (a + ρ - s) ^ (-β) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
            rw [norm_smul, Real.norm_of_nonneg hTs]
            calc (a + ρ - s) ^ (-β) * ‖deriv w s‖
                ≤ (a + ρ - s) ^ (-β) * (C * (1 + τ ^ (1 - σ)) * (s - a) ^ (σ - 1)) :=
                  mul_le_mul_of_nonneg_left hle_d hTs
              _ = C * (1 + τ ^ (1 - σ)) * ((a + ρ - s) ^ (-β) * (s - a) ^ (σ - 1)) := by ring
        _ = ∫ s in a..(a + ρ),
            C * (1 + τ ^ (1 - σ)) * ((a + ρ - s) ^ (-β) * (s - a) ^ (σ - 1)) := by
            rw [intervalIntegral.integral_of_le (lt_add_of_pos_right a hρ).le,
              integral_Ioc_eq_integral_Ioo]
        _ = C * (1 + τ ^ (1 - σ)) * ProbabilityTheory.beta σ (1 - β) * ρ ^ (σ - β) := hint_beta
    have hsplit : ∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) • (deriv w s - ρ⁻¹ • (w (a + ρ) - w a)) =
        (∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) • deriv w s) -
          (∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) • (ρ⁻¹ • (w (a + ρ) - w a))) := by
      calc ∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) • (deriv w s - ρ⁻¹ • (w (a + ρ) - w a))
          = ∫ s in a..(a + ρ),
              ((a + ρ - s) ^ (-β) • deriv w s -
                (a + ρ - s) ^ (-β) • (ρ⁻¹ • (w (a + ρ) - w a))) :=
            intervalIntegral.integral_congr fun s _ ↦ smul_sub _ _ _
        _ = (∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) • deriv w s) -
              (∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) • (ρ⁻¹ • (w (a + ρ) - w a))) :=
            intervalIntegral.integral_sub hder_int hconst_int
    rw [hsplit]
    have hKeq : K = C * (1 + τ ^ (1 - σ)) * ProbabilityTheory.beta σ (1 - β) +
        C * (τ ^ (1 - σ) + σ⁻¹) / (1 - β) + 1 := by dsimp [K]; ring
    calc ‖(∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) • deriv w s) -
            (∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) • (ρ⁻¹ • (w (a + ρ) - w a)))‖
        ≤ ‖∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) • deriv w s‖ +
            ‖∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) • (ρ⁻¹ • (w (a + ρ) - w a))‖ :=
          norm_sub_le _ _
      _ ≤ C * (1 + τ ^ (1 - σ)) * ProbabilityTheory.beta σ (1 - β) * ρ ^ (σ - β) +
            C * (τ ^ (1 - σ) + σ⁻¹) / (1 - β) * ρ ^ (σ - β) := add_le_add hder_term hsec_term
      _ ≤ K * ρ ^ (σ - β) := by
          have hnn : 0 ≤ ρ ^ (σ - β) := Real.rpow_nonneg hρ.le _
          rw [hKeq]; nlinarith
      _ ≤ K * (ρ ^ (σ - β) + ρ ^ (2 - β)) := by
          gcongr; exact le_add_of_nonneg_right (Real.rpow_nonneg hρ.le _)
  · let K := C * (1 - β)⁻¹ * (1 + (σ - 1)⁻¹) + 1
    refine ⟨K, by positivity, fun {a b ρ w} hρ _ hab hw_cont hw_c2 hw_d1 hw_d2 ↦ ?_⟩
    have h2 := norm_sub_secant_first_gt_one (had := lt_add_of_pos_right a hρ) hab hC hσ1
      hw_cont hw_c2 hw_d1 hw_d2
    dsimp only at h2
    simp only [add_sub_cancel_left] at h2
    have hder_int := intervalIntegrable_rpow_smul_deriv_of_sing_bound hβ1 hC hσ le_rfl
      (lt_add_of_pos_right a hρ).le hab le_rfl hw_c2 hw_d1
    have hconst_int : IntervalIntegrable
        (fun s : ℝ ↦ (a + ρ - s) ^ (-β) • (ρ⁻¹ • (w (a + ρ) - w a))) volume a (a + ρ) := by
      have hpow_int : IntervalIntegrable (fun s : ℝ ↦ (a + ρ - s) ^ (-β)) volume a (a + ρ) := by
        simpa [sub_sub] using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ρ)
          (r := -β) (by linarith)).comp_sub_left (a + ρ) |>.symm
      exact ⟨hpow_int.1.smul_const _, hpow_int.2.smul_const _⟩
    have hint_diff : IntervalIntegrable
        (fun s : ℝ ↦ (a + ρ - s) ^ (-β) • (deriv w s - ρ⁻¹ • (w (a + ρ) - w a)))
        volume a (a + ρ) := by
      simpa [smul_sub] using hder_int.sub hconst_int
    have hdom_int : IntervalIntegrable
        (fun s : ℝ ↦ C * (ρ + ρ ^ (σ - 1) / (σ - 1)) * (a + ρ - s) ^ (-β)) volume a (a + ρ) := by
      refine IntervalIntegrable.const_mul ?_ _
      simpa [sub_sub] using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ρ)
        (r := -β) (by linarith)).comp_sub_left (a + ρ) |>.symm
    have h1_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le
      (lt_add_of_pos_right a hρ).le).mp hint_diff.norm
    have h2_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le
      (lt_add_of_pos_right a hρ).le).mp hdom_int
    have hpow_exp : ρ ^ (1 - β) * (ρ + ρ ^ (σ - 1) / (σ - 1)) =
        ρ ^ (2 - β) + (σ - 1)⁻¹ * ρ ^ (σ - β) := by
      have hA : ρ ^ (1 - β) * ρ = ρ ^ (2 - β) := by
        conv_lhs => rhs; rw [← Real.rpow_one ρ]
        rw [← Real.rpow_add hρ, show 1 - β + 1 = 2 - β by ring]
      have hB : ρ ^ (1 - β) * (ρ ^ (σ - 1) / (σ - 1)) = (σ - 1)⁻¹ * ρ ^ (σ - β) := by
        rw [div_eq_mul_inv, mul_left_comm, ← mul_assoc, ← Real.rpow_add hρ,
          show σ - 1 + (1 - β) = σ - β by ring, mul_comm]
      rw [mul_add, hA, hB]
    have hKeq : K = C * (1 - β)⁻¹ + C * (1 - β)⁻¹ * (σ - 1)⁻¹ + 1 := by dsimp [K]; ring
    have hK1 : C * (1 - β)⁻¹ ≤ K := by
      have hnn : 0 ≤ C * (1 - β)⁻¹ * (σ - 1)⁻¹ :=
        mul_nonneg (mul_nonneg hC (inv_nonneg.mpr (sub_pos.mpr hβ1).le))
          (inv_nonneg.mpr (sub_nonneg.mpr hσ1.le))
      linarith
    have hK2 : C * (1 - β)⁻¹ * (σ - 1)⁻¹ ≤ K := by
      have hnn : 0 ≤ C * (1 - β)⁻¹ := mul_nonneg hC (inv_nonneg.mpr (sub_pos.mpr hβ1).le)
      linarith
    calc ‖∫ s in a..(a + ρ), (a + ρ - s) ^ (-β) • (deriv w s - ρ⁻¹ • (w (a + ρ) - w a))‖
        ≤ ∫ s in a..(a + ρ), ‖(a + ρ - s) ^ (-β) • (deriv w s - ρ⁻¹ • (w (a + ρ) - w a))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (lt_add_of_pos_right a hρ).le
      _ = ∫ s in Ioo a (a + ρ),
          ‖(a + ρ - s) ^ (-β) • (deriv w s - ρ⁻¹ • (w (a + ρ) - w a))‖ := by
          rw [intervalIntegral.integral_of_le (lt_add_of_pos_right a hρ).le,
            integral_Ioc_eq_integral_Ioo]
      _ ≤ ∫ s in Ioo a (a + ρ), C * (ρ + ρ ^ (σ - 1) / (σ - 1)) * (a + ρ - s) ^ (-β) := by
          refine setIntegral_mono_on h1_int h2_int measurableSet_Ioo fun s hs ↦ ?_
          have hTs : 0 ≤ (a + ρ - s) ^ (-β) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
          rw [norm_smul, Real.norm_of_nonneg hTs, mul_comm (C * _)]
          exact mul_le_mul_of_nonneg_left (h2.1 s hs) hTs
      _ = ∫ s in a..(a + ρ), C * (ρ + ρ ^ (σ - 1) / (σ - 1)) * (a + ρ - s) ^ (-β) := by
          rw [intervalIntegral.integral_of_le (lt_add_of_pos_right a hρ).le,
            integral_Ioc_eq_integral_Ioo]
      _ = C * (1 - β)⁻¹ * (ρ ^ (1 - β) * (ρ + ρ ^ (σ - 1) / (σ - 1))) := by
          rw [intervalIntegral.integral_const_mul, integral_sub_rpow_eq_div hρ hβ1]; ring
      _ = C * (1 - β)⁻¹ * (ρ ^ (2 - β) + (σ - 1)⁻¹ * ρ ^ (σ - β)) := by rw [hpow_exp]
      _ = (C * (1 - β)⁻¹ * (σ - 1)⁻¹) * ρ ^ (σ - β) + (C * (1 - β)⁻¹) * ρ ^ (2 - β) := by ring
      _ ≤ K * (ρ ^ (σ - β) + ρ ^ (2 - β)) := by
          have hnn1 : 0 ≤ ρ ^ (σ - β) := Real.rpow_nonneg hρ.le _
          have hnn2 : 0 ≤ ρ ^ (2 - β) := Real.rpow_nonneg hρ.le _
          rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hK2 hnn1)
            (mul_le_mul_of_nonneg_right hK1 hnn2)

/-- Error integral bound on the first step `[a, a + ρ]` of a block when `a + ρ < T` and
`ρ ≤ (T - a) / 2`. -/
theorem norm_integral_first_step_lt_end {τ β C σ : ℝ}
    (_hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hσ : 0 < σ) :
    ∃ K > 0, ∀ {a b ρ T : ℝ} {w : ℝ → E}, 0 < ρ → ρ ≤ τ → a + ρ ≤ b → a + ρ < T →
      ρ ≤ (T - a) / 2 → ContinuousOn w (Icc a (a + ρ)) → ContDiffOn ℝ 2 w (Ioo a b) →
      (∀ r ∈ Ioo a b, ‖deriv w r‖ ≤ C * (1 + (r - a) ^ (σ - 1))) →
      (∀ r ∈ Ioo a b, ‖iteratedDeriv 2 w r‖ ≤ C * (1 + (r - a) ^ (σ - 2))) →
      ‖∫ s in a..(a + ρ), (T - s) ^ (-β) • (deriv w s - ρ⁻¹ • (w (a + ρ) - w a))‖ ≤
        K * (ρ ^ (σ + 1) + ρ ^ 3) * (T - a) ^ (-β - 1) := by
  rcases le_or_gt σ 1 with hσ1 | hσ1
  · let K := β * (2 ^ (β + 1)) * (2 * C * (τ ^ (1 - σ) + σ⁻¹)) + 1
    refine ⟨K, by positivity, fun {a b ρ T w} hρ hρτ hab hT hhalf hw_cont hw_c2 hw_d1 _ ↦ ?_⟩
    have h1 := norm_sub_secant_first_le_one (had := lt_add_of_pos_right a hρ) hab hC hσ
      hw_cont hw_c2 hw_d1
    dsimp only at h1
    simp only [add_sub_cancel_left] at h1
    have hρ_le : ρ ≤ τ ^ (1 - σ) * ρ ^ σ := by
      calc ρ = ρ ^ (1 - σ) * ρ ^ σ := by
            rw [← Real.rpow_add hρ, show (1 - σ) + σ = 1 by ring, Real.rpow_one]
        _ ≤ τ ^ (1 - σ) * ρ ^ σ := by gcongr
    let B := 2 * C * (τ ^ (1 - σ) + σ⁻¹) * ρ ^ σ
    have hB_nn : 0 ≤ B := by positivity
    have hψ : ∀ s ∈ Icc a (a + ρ),
        ‖w s - w a - ((s - a) / (a + ρ - a)) • (w (a + ρ) - w a)‖ ≤ B := fun s hs ↦ by
      simp only [add_sub_cancel_left]
      calc ‖w s - w a - ((s - a) / ρ) • (w (a + ρ) - w a)‖
          ≤ 2 * (C * (ρ + ρ ^ σ / σ)) := h1.2 s (by simpa using hs)
        _ ≤ 2 * (C * (τ ^ (1 - σ) * ρ ^ σ + ρ ^ σ / σ)) := by gcongr
        _ = B := by dsimp [B]; ring
    have hibp := norm_integral_rpow_smul_sub_secant_ibp_le hβ0 hβ1 hC hσ hB_nn le_rfl
      (lt_add_of_pos_right a hρ) hab hT hw_cont hw_c2 hw_d1 hψ
    simp only [add_sub_cancel_left] at hibp
    have hTa : 0 < T - a := by linarith
    have hint_bd : ∫ s in a..(a + ρ), (T - s) ^ (-β - 1) ≤
        ρ * (2 ^ (β + 1) * (T - a) ^ (-β - 1)) := by
      have hcont : ContinuousOn (fun s : ℝ ↦ (T - s) ^ (-β - 1)) (uIcc a (a + ρ)) := by
        rw [uIcc_of_le (lt_add_of_pos_right a hρ).le]
        exact (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (sub_ne_zero.mpr (ne_of_gt (hs.2.trans_lt hT)))
      calc ∫ s in a..(a + ρ), (T - s) ^ (-β - 1)
          ≤ ∫ _s in a..(a + ρ), (2 ^ (β + 1) * (T - a) ^ (-β - 1)) := by
            refine intervalIntegral.integral_mono_on (lt_add_of_pos_right a hρ).le
              hcont.intervalIntegrable intervalIntegrable_const fun s hs ↦ ?_
            have hTs_ge : (T - a) / 2 ≤ T - s := by linarith [hs.2]
            have hpow_le : (T - s) ^ (-β - 1) ≤ ((T - a) / 2) ^ (-β - 1) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hTs_ge (by linarith)
            have h2eq : ((T - a) / 2) ^ (-β - 1) = 2 ^ (β + 1) * (T - a) ^ (-β - 1) := by
              rw [div_eq_mul_inv, Real.mul_rpow hTa.le (by norm_num),
                Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
                show -(-β - 1) = β + 1 by ring, mul_comm]
            rwa [h2eq] at hpow_le
        _ = ρ * (2 ^ (β + 1) * (T - a) ^ (-β - 1)) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    have hfin : β * B * (ρ * (2 ^ (β + 1) * (T - a) ^ (-β - 1))) ≤
        K * (ρ ^ (σ + 1) + ρ ^ 3) * (T - a) ^ (-β - 1) := by
      have hpow_eq : ρ ^ σ * ρ = ρ ^ (σ + 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one ρ]
        rw [← Real.rpow_add hρ]
      calc β * B * (ρ * (2 ^ (β + 1) * (T - a) ^ (-β - 1)))
          = (β * 2 ^ (β + 1) * (2 * C * (τ ^ (1 - σ) + σ⁻¹))) * (ρ ^ σ * ρ) *
              (T - a) ^ (-β - 1) := by dsimp [B]; ring
        _ = (β * 2 ^ (β + 1) * (2 * C * (τ ^ (1 - σ) + σ⁻¹))) * ρ ^ (σ + 1) *
              (T - a) ^ (-β - 1) := by rw [hpow_eq]
        _ ≤ K * (ρ ^ (σ + 1) + ρ ^ 3) * (T - a) ^ (-β - 1) := by
            gcongr
            · dsimp [K]; linarith
            · exact le_add_of_nonneg_right (by positivity)
    exact hibp.trans ((mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans hfin)
  · let K := β * 2 ^ (β + 1) * C * (1 + (σ - 1)⁻¹) + 1
    refine ⟨K, by positivity, fun {a b ρ T w} hρ _ hab hT hhalf hw_cont hw_c2 hw_d1 hw_d2 ↦ ?_⟩
    have h2 := norm_sub_secant_first_gt_one (had := lt_add_of_pos_right a hρ) hab hC hσ1
      hw_cont hw_c2 hw_d1 hw_d2
    dsimp only at h2
    simp only [add_sub_cancel_left] at h2
    let B := ρ * (C * (ρ + ρ ^ (σ - 1) / (σ - 1)))
    have hB_nn : 0 ≤ B := by positivity
    have hψ : ∀ s ∈ Icc a (a + ρ),
        ‖w s - w a - ((s - a) / (a + ρ - a)) • (w (a + ρ) - w a)‖ ≤ B := fun s hs ↦ by
      simp only [add_sub_cancel_left]; exact h2.2 s hs
    have hibp := norm_integral_rpow_smul_sub_secant_ibp_le hβ0 hβ1 hC hσ hB_nn le_rfl
      (lt_add_of_pos_right a hρ) hab hT hw_cont hw_c2 hw_d1 hψ
    simp only [add_sub_cancel_left] at hibp
    have hTa : 0 < T - a := by linarith
    have hint_bd : ∫ s in a..(a + ρ), (T - s) ^ (-β - 1) ≤
        ρ * (2 ^ (β + 1) * (T - a) ^ (-β - 1)) := by
      have hcont : ContinuousOn (fun s : ℝ ↦ (T - s) ^ (-β - 1)) (uIcc a (a + ρ)) := by
        rw [uIcc_of_le (lt_add_of_pos_right a hρ).le]
        exact (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (sub_ne_zero.mpr (ne_of_gt (hs.2.trans_lt hT)))
      calc ∫ s in a..(a + ρ), (T - s) ^ (-β - 1)
          ≤ ∫ _s in a..(a + ρ), (2 ^ (β + 1) * (T - a) ^ (-β - 1)) := by
            refine intervalIntegral.integral_mono_on (lt_add_of_pos_right a hρ).le
              hcont.intervalIntegrable intervalIntegrable_const fun s hs ↦ ?_
            have hTs_ge : (T - a) / 2 ≤ T - s := by linarith [hs.2]
            have hpow_le : (T - s) ^ (-β - 1) ≤ ((T - a) / 2) ^ (-β - 1) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hTs_ge (by linarith)
            have h2eq : ((T - a) / 2) ^ (-β - 1) = 2 ^ (β + 1) * (T - a) ^ (-β - 1) := by
              rw [div_eq_mul_inv, Real.mul_rpow hTa.le (by norm_num),
                Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
                show -(-β - 1) = β + 1 by ring, mul_comm]
            rwa [h2eq] at hpow_le
        _ = ρ * (2 ^ (β + 1) * (T - a) ^ (-β - 1)) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    have hB_exp : B * ρ = C * (ρ ^ 3 + (σ - 1)⁻¹ * ρ ^ (σ + 1)) := by
      have hσ_eq : ρ * (ρ ^ (σ - 1) * ρ) = ρ ^ (σ + 1) := by
        conv_lhs => lhs; rw [← Real.rpow_one ρ]
        conv_lhs => rhs; rhs; rw [← Real.rpow_one ρ]
        rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, show 1 + (σ - 1 + 1) = σ + 1 by ring]
      dsimp [B]
      calc ρ * (C * (ρ + ρ ^ (σ - 1) / (σ - 1))) * ρ
          = C * (ρ ^ 3 + (σ - 1)⁻¹ * (ρ * (ρ ^ (σ - 1) * ρ))) := by ring
        _ = C * (ρ ^ 3 + (σ - 1)⁻¹ * ρ ^ (σ + 1)) := by rw [hσ_eq]
    have hKeq : K = β * 2 ^ (β + 1) * C + β * 2 ^ (β + 1) * C * (σ - 1)⁻¹ + 1 := by
      dsimp [K]; ring
    have hK1 : β * 2 ^ (β + 1) * C ≤ K := by
      have hnn : 0 ≤ β * 2 ^ (β + 1) * C * (σ - 1)⁻¹ :=
        mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hσ1.le))
      linarith
    have hK2 : β * 2 ^ (β + 1) * C * (σ - 1)⁻¹ ≤ K := by
      have hnn : 0 ≤ β * 2 ^ (β + 1) * C := by positivity
      linarith
    calc ‖∫ s in a..(a + ρ), (T - s) ^ (-β) • (deriv w s - ρ⁻¹ • (w (a + ρ) - w a))‖
        ≤ β * B * (ρ * (2 ^ (β + 1) * (T - a) ^ (-β - 1))) :=
          hibp.trans (mul_le_mul_of_nonneg_left hint_bd (by positivity))
      _ = β * 2 ^ (β + 1) * (B * ρ) * (T - a) ^ (-β - 1) := by ring
      _ = ((β * 2 ^ (β + 1) * C * (σ - 1)⁻¹) * ρ ^ (σ + 1) +
            (β * 2 ^ (β + 1) * C) * ρ ^ 3) * (T - a) ^ (-β - 1) := by
          rw [hB_exp]; ring
      _ ≤ K * (ρ ^ (σ + 1) + ρ ^ 3) * (T - a) ^ (-β - 1) := by
          gcongr
          have hnn1 : 0 ≤ ρ ^ (σ + 1) := by positivity
          have hnn2 : 0 ≤ ρ ^ 3 := by positivity
          rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hK2 hnn1)
            (mul_le_mul_of_nonneg_right hK1 hnn2)

/-- Interior step error bound on `[c, d] ⊆ (a, b]` when `d = T`. -/
theorem norm_integral_interior_eq_end {a b c d M β : ℝ} {w : ℝ → E}
    (hac : a < c) (hcd : c < d) (hdb : d ≤ b) (hβ1 : β < 1) (hM : 0 ≤ M)
    (hw_cont : ContinuousOn w (Icc c d)) (hw_c2 : ContDiffOn ℝ 2 w (Ioo a b))
    (hw_d2 : ∀ r ∈ Ioo c d, ‖iteratedDeriv 2 w r‖ ≤ M)
    (hw_d1 : ∀ r ∈ Ioo a b, ‖deriv w r‖ ≤ M * (1 + (r - a) ^ ((1 : ℝ) - 1))) :
    ‖∫ s in c..d, (d - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))‖ ≤
      (1 - β)⁻¹ * (d - c) ^ (2 - β) * M := by
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hsec := norm_sub_secant_deriv_le hac hcd hdb hM hw_cont hw_c2 hw_d2
  have hM_nn : 0 ≤ M := hM
  have hder_int := intervalIntegrable_rpow_smul_deriv_of_sing_bound hβ1 hM_nn one_pos hac.le
    hcd.le hdb le_rfl hw_c2 hw_d1
  have hconst_int : IntervalIntegrable
      (fun s : ℝ ↦ (d - s) ^ (-β) • ((d - c)⁻¹ • (w d - w c))) volume c d := by
    have hpow_int : IntervalIntegrable (fun s : ℝ ↦ (d - s) ^ (-β)) volume c d := by
      simpa [sub_sub] using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := d - c)
        (r := -β) (by linarith)).comp_sub_left d |>.symm
    exact ⟨hpow_int.1.smul_const _, hpow_int.2.smul_const _⟩
  have hint_diff : IntervalIntegrable
      (fun s : ℝ ↦ (d - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))) volume c d := by
    simpa [smul_sub] using hder_int.sub hconst_int
  have hdom_int : IntervalIntegrable
      (fun s : ℝ ↦ ((d - c) * M) * (d - s) ^ (-β)) volume c d := by
    refine IntervalIntegrable.const_mul ?_ _
    simpa [sub_sub] using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := d - c)
      (r := -β) (by linarith)).comp_sub_left d |>.symm
  have h1_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mp hint_diff.norm
  have h2_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mp hdom_int
  have hint_eq : ∫ s in c..d, (d - s) ^ (-β) = (d - c) ^ (1 - β) / (1 - β) := by
    have h1 := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-β)) d (a := c) (b := d)
    rw [sub_self] at h1
    rw [h1, integral_rpow (Or.inl (by linarith)), show -β + 1 = 1 - β by ring,
      Real.zero_rpow (by linarith : 1 - β ≠ 0), sub_zero]
  have hpow_eq : (d - c) * (d - c) ^ (1 - β) = (d - c) ^ (2 - β) := by
    conv_lhs => lhs; rw [← Real.rpow_one (d - c)]
    rw [← Real.rpow_add hdc, show 1 + (1 - β) = 2 - β by ring]
  calc ‖∫ s in c..d, (d - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))‖
      ≤ ∫ s in c..d, ‖(d - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hcd.le
    _ = ∫ s in Ioo c d, ‖(d - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))‖ := by
        rw [intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo]
    _ ≤ ∫ s in Ioo c d, ((d - c) * M) * (d - s) ^ (-β) := by
        refine setIntegral_mono_on h1_int h2_int measurableSet_Ioo fun s hs ↦ ?_
        have hds : 0 ≤ (d - s) ^ (-β) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
        rw [norm_smul, Real.norm_of_nonneg hds, mul_comm ((d - c) * M)]
        exact mul_le_mul_of_nonneg_left (hsec.1 s hs) hds
    _ = ∫ s in c..d, ((d - c) * M) * (d - s) ^ (-β) := by
        rw [intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo]
    _ = (1 - β)⁻¹ * ((d - c) * (d - c) ^ (1 - β)) * M := by
        rw [intervalIntegral.integral_const_mul, hint_eq]; ring
    _ = (1 - β)⁻¹ * (d - c) ^ (2 - β) * M := by rw [hpow_eq]

/-- Interior step error bound on `[c, d] ⊆ (a, b]` when `d < T`. -/
theorem norm_integral_interior_lt_end_const {a b c d T M β : ℝ} {w : ℝ → E}
    (hac : a < c) (hcd : c < d) (hdb : d ≤ b) (hdT : d < T)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 ≤ M)
    (hw_cont : ContinuousOn w (Icc c d)) (hw_c2 : ContDiffOn ℝ 2 w (Ioo a b))
    (hw_d2 : ∀ r ∈ Ioo c d, ‖iteratedDeriv 2 w r‖ ≤ M)
    (hw_d1 : ∀ r ∈ Ioo a b, ‖deriv w r‖ ≤ M * (1 + (r - a) ^ ((1 : ℝ) - 1))) :
    ‖∫ s in c..d, (T - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))‖ ≤
      β * ((d - c) ^ 2 * M) * ∫ s in c..d, (T - s) ^ (-β - 1) := by
  have hsec := norm_sub_secant_deriv_le hac hcd hdb hM hw_cont hw_c2 hw_d2
  exact norm_integral_rpow_smul_sub_secant_ibp_le hβ0 hβ1 hM one_pos (by positivity)
    hac.le hcd hdb hdT hw_cont hw_c2 hw_d1 hsec.2

/-- Interior step error bound on `[c, d] ⊆ (a, b]` when `d < T`, dominating the integrand
pointwise on `Ioo c d` by an interval-integrable function `F`. -/
theorem norm_integral_interior_lt_end_mono {a b c d T M β : ℝ} {w : ℝ → E} {F : ℝ → ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d ≤ b) (hdT : d < T)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 ≤ M)
    (hw_cont : ContinuousOn w (Icc c d)) (hw_c2 : ContDiffOn ℝ 2 w (Ioo a b))
    (hw_d2 : ∀ r ∈ Ioo c d, ‖iteratedDeriv 2 w r‖ ≤ M)
    (hw_d1 : ∀ r ∈ Ioo a b, ‖deriv w r‖ ≤ M * (1 + (r - a) ^ ((1 : ℝ) - 1)))
    (hF_int : IntervalIntegrable F volume c d)
    (hF_dom : ∀ s ∈ Ioo c d, (d - c) ^ 2 * M * (T - s) ^ (-β - 1) ≤ F s) :
    ‖∫ s in c..d, (T - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))‖ ≤
      β * ∫ s in c..d, F s := by
  have hlt := norm_integral_interior_lt_end_const hac hcd hdb hdT hβ0 hβ1 hM hw_cont hw_c2
    hw_d2 hw_d1
  have hcont : ContinuousOn (fun s : ℝ ↦ (d - c) ^ 2 * M * (T - s) ^ (-β - 1)) (uIcc c d) := by
    rw [uIcc_of_le hcd.le]
    exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (sub_ne_zero.mpr (ne_of_gt (hs.2.trans_lt hdT))))
  have h1_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mp
    (hcont.intervalIntegrable (μ := volume))
  have h2_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mp hF_int
  have hint_le : ((d - c) ^ 2 * M) * ∫ s in c..d, (T - s) ^ (-β - 1) ≤ ∫ s in c..d, F s := by
    calc ((d - c) ^ 2 * M) * ∫ s in c..d, (T - s) ^ (-β - 1)
        = ∫ s in c..d, ((d - c) ^ 2 * M * (T - s) ^ (-β - 1)) :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ = ∫ s in Ioo c d, ((d - c) ^ 2 * M * (T - s) ^ (-β - 1)) := by
          rw [intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo]
      _ ≤ ∫ s in Ioo c d, F s := setIntegral_mono_on h1_int h2_int measurableSet_Ioo hF_dom
      _ = ∫ s in c..d, F s := by
          rw [intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo]
  calc ‖∫ s in c..d, (T - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))‖
      ≤ β * ((d - c) ^ 2 * M * ∫ s in c..d, (T - s) ^ (-β - 1)) := by
        simpa [mul_assoc] using hlt
    _ ≤ β * ∫ s in c..d, F s := mul_le_mul_of_nonneg_left hint_le hβ0.le

/-- Telescoping integral of `(T - s) ^ (-β - 1)` on `[c, d]` when `c ≤ d < T` and `β ≠ 0`. -/
theorem integral_sub_rpow_neg_sub_one_eq {c d T β : ℝ} (hβ : β ≠ 0) (hcd : c ≤ d) (hdT : d < T) :
    ∫ s in c..d, (T - s) ^ (-β - 1) = β⁻¹ * ((T - d) ^ (-β) - (T - c) ^ (-β)) := by
  have h1 := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-β - 1)) T (a := c) (b := d)
  have h0_notin : (0 : ℝ) ∉ uIcc (T - d) (T - c) := by
    rw [uIcc_of_le (by linarith)]
    exact fun h ↦ absurd h.1 (not_le.mpr (sub_pos.mpr hdT))
  rw [h1, integral_rpow (Or.inr ⟨by intro h; apply hβ; linarith, h0_notin⟩),
    show -β - 1 + 1 = -β by ring]
  have hβneg : -β ≠ 0 := neg_ne_zero.mpr hβ
  field_simp [hβ, hβneg]; ring

/-- Power-integral bound used for the first half of a block: for `0 < ρ ≤ b`, `0 < β < 1`,
`1 ≤ γ`, and `0 < σ`,
`ρ ^ (2 / γ) * b ^ (-β - 1) * ∫ u in ρ..b, u ^ (σ - 2 / γ) ≤`
`K * b ^ (σ - β) * (ρ / b) ^ min (σ + 1) ((2 - β) / γ)`. -/
theorem rpow_integral_first_half_bound {γ β σ : ℝ} (hγ : 1 ≤ γ) (hβ0 : 0 < β) (_hβ1 : β < 1)
    (_hσ : 0 < σ) :
    ∃ K > 0, ∀ {ρ b : ℝ}, 0 < ρ → ρ ≤ b →
      ρ ^ (2 / γ) * b ^ (-β - 1) * ∫ u in ρ..b, u ^ (σ - 2 / γ) ≤
        K * b ^ (σ - β) * (ρ / b) ^ min (σ + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  have hβγ : 0 < β / γ := div_pos hβ0 hγ0
  rcases lt_trichotomy (σ - 2 / γ) (-1) with hlt | heq | hgt
  · let K := (-1 - (σ - 2 / γ))⁻¹ + 1
    have hKpos : 0 < K := by
      have : 0 < (-1 - (σ - 2 / γ))⁻¹ := inv_pos.mpr (by linarith)
      dsimp [K]; linarith
    refine ⟨K, hKpos, fun {ρ b} hρ hρb ↦ ?_⟩
    have hb : 0 < b := hρ.trans_le hρb
    have hint := (integral_rpow_le_piecewise hρ hρb).2.2 hlt
    have hpow : ρ ^ (2 / γ) * b ^ (-β - 1) * ρ ^ (σ - 2 / γ + 1) =
        b ^ (σ - β) * (ρ / b) ^ (σ + 1) := by
      have hA : ρ ^ (2 / γ) * ρ ^ (σ - 2 / γ + 1) = ρ ^ (σ + 1) := by
        rw [← Real.rpow_add hρ]; congr 1; ring
      have hB : b ^ (-β - 1) = b ^ (σ - β) * (b ^ (σ + 1))⁻¹ := by
        rw [← Real.rpow_neg hb.le, ← Real.rpow_add hb]; congr 1; ring
      calc ρ ^ (2 / γ) * b ^ (-β - 1) * ρ ^ (σ - 2 / γ + 1)
          = b ^ (-β - 1) * (ρ ^ (2 / γ) * ρ ^ (σ - 2 / γ + 1)) := by ring
        _ = (b ^ (σ - β) * (b ^ (σ + 1))⁻¹) * ρ ^ (σ + 1) := by rw [hA, hB]
        _ = b ^ (σ - β) * (ρ / b) ^ (σ + 1) := by
            rw [Real.div_rpow hρ.le hb.le]; ring
    have hmin_le : min (σ + 1) ((2 - β) / γ) ≤ σ + 1 := min_le_left _ _
    have hratio_pos : 0 < ρ / b := div_pos hρ hb
    have hratio_le1 : ρ / b ≤ 1 := (div_le_one hb).mpr hρb
    have hrpow_le : (ρ / b) ^ (σ + 1) ≤ (ρ / b) ^ min (σ + 1) ((2 - β) / γ) :=
      Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 hmin_le
    calc ρ ^ (2 / γ) * b ^ (-β - 1) * ∫ u in ρ..b, u ^ (σ - 2 / γ)
        ≤ ρ ^ (2 / γ) * b ^ (-β - 1) * ((-1 - (σ - 2 / γ))⁻¹ * ρ ^ (σ - 2 / γ + 1)) := by
          gcongr
      _ = (-1 - (σ - 2 / γ))⁻¹ * (b ^ (σ - β) * (ρ / b) ^ (σ + 1)) := by
          rw [← hpow]; ring
      _ ≤ K * b ^ (σ - β) * (ρ / b) ^ min (σ + 1) ((2 - β) / γ) := by
          rw [mul_assoc K]; gcongr; dsimp [K]; linarith
  · let K := (β / γ)⁻¹ + 1
    refine ⟨K, by positivity, fun {ρ b} hρ hρb ↦ ?_⟩
    have hb : 0 < b := hρ.trans_le hρb
    have hint := (integral_rpow_le_piecewise hρ hρb).2.1 heq
    have hlog := real_log_le_rpow_div hβγ ((one_le_div hρ).mpr hρb)
    have hσ_eq : σ + 1 = 2 / γ := by linarith
    have hσγ : (σ + 1) * γ = 2 := by rw [hσ_eq]; field_simp [hγ0.ne']
    have hpow : ρ ^ (2 / γ) * b ^ (-β - 1) * (b / ρ) ^ (β / γ) =
        b ^ (σ - β) * (ρ / b) ^ ((2 - β) / γ) := by
      rw [Real.div_rpow hb.le hρ.le, Real.div_rpow hρ.le hb.le]
      have h1 : ρ ^ (2 / γ) * (ρ ^ (β / γ))⁻¹ = ρ ^ ((2 - β) / γ) := by
        rw [← Real.rpow_neg hρ.le, ← Real.rpow_add hρ]; congr 1; ring
      have h2 : b ^ (-β - 1) * b ^ (β / γ) = b ^ (σ - β) * (b ^ ((2 - β) / γ))⁻¹ := by
        rw [← Real.rpow_neg hb.le, ← Real.rpow_add hb, ← Real.rpow_add hb]
        congr 1; field_simp [hγ0.ne']; nlinarith
      calc ρ ^ (2 / γ) * b ^ (-β - 1) * (b ^ (β / γ) / ρ ^ (β / γ))
          = (ρ ^ (2 / γ) * (ρ ^ (β / γ))⁻¹) * (b ^ (-β - 1) * b ^ (β / γ)) := by ring
        _ = ρ ^ ((2 - β) / γ) * (b ^ (σ - β) * (b ^ ((2 - β) / γ))⁻¹) := by rw [h1, h2]
        _ = b ^ (σ - β) * (ρ ^ ((2 - β) / γ) / b ^ ((2 - β) / γ)) := by ring
    have hmin_le : min (σ + 1) ((2 - β) / γ) ≤ (2 - β) / γ := min_le_right _ _
    have hratio_pos : 0 < ρ / b := div_pos hρ hb
    have hratio_le1 : ρ / b ≤ 1 := (div_le_one hb).mpr hρb
    have hrpow_le : (ρ / b) ^ ((2 - β) / γ) ≤ (ρ / b) ^ min (σ + 1) ((2 - β) / γ) :=
      Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 hmin_le
    calc ρ ^ (2 / γ) * b ^ (-β - 1) * ∫ u in ρ..b, u ^ (σ - 2 / γ)
        = ρ ^ (2 / γ) * b ^ (-β - 1) * Real.log (b / ρ) := by rw [hint]
      _ ≤ ρ ^ (2 / γ) * b ^ (-β - 1) * ((β / γ)⁻¹ * (b / ρ) ^ (β / γ)) := by gcongr
      _ = (β / γ)⁻¹ * (b ^ (σ - β) * (ρ / b) ^ ((2 - β) / γ)) := by rw [← hpow]; ring
      _ ≤ K * b ^ (σ - β) * (ρ / b) ^ min (σ + 1) ((2 - β) / γ) := by
          rw [mul_assoc K]; gcongr; dsimp [K]; linarith
  · let K := (σ - 2 / γ + 1)⁻¹ + 1
    have hKpos : 0 < K := by
      have : 0 < (σ - 2 / γ + 1)⁻¹ := inv_pos.mpr (by linarith)
      dsimp [K]; linarith
    refine ⟨K, hKpos, fun {ρ b} hρ hρb ↦ ?_⟩
    have hb : 0 < b := hρ.trans_le hρb
    have hint := (integral_rpow_le_piecewise hρ hρb).1 hgt
    have hpow : ρ ^ (2 / γ) * b ^ (-β - 1) * b ^ (σ - 2 / γ + 1) =
        b ^ (σ - β) * (ρ / b) ^ (2 / γ) := by
      have hB : b ^ (-β - 1) * b ^ (σ - 2 / γ + 1) = b ^ (σ - β) * (b ^ (2 / γ))⁻¹ := by
        rw [← Real.rpow_neg hb.le, ← Real.rpow_add hb, ← Real.rpow_add hb]; congr 1; ring
      calc ρ ^ (2 / γ) * b ^ (-β - 1) * b ^ (σ - 2 / γ + 1)
          = ρ ^ (2 / γ) * (b ^ (-β - 1) * b ^ (σ - 2 / γ + 1)) := by ring
        _ = b ^ (σ - β) * (ρ ^ (2 / γ) / b ^ (2 / γ)) := by rw [hB]; ring
        _ = b ^ (σ - β) * (ρ / b) ^ (2 / γ) := by rw [Real.div_rpow hρ.le hb.le]
    have hmin_le : min (σ + 1) ((2 - β) / γ) ≤ 2 / γ :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (by linarith) hγ0.le)
    have hratio_pos : 0 < ρ / b := div_pos hρ hb
    have hratio_le1 : ρ / b ≤ 1 := (div_le_one hb).mpr hρb
    have hrpow_le : (ρ / b) ^ (2 / γ) ≤ (ρ / b) ^ min (σ + 1) ((2 - β) / γ) :=
      Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 hmin_le
    calc ρ ^ (2 / γ) * b ^ (-β - 1) * ∫ u in ρ..b, u ^ (σ - 2 / γ)
        ≤ ρ ^ (2 / γ) * b ^ (-β - 1) * ((σ - 2 / γ + 1)⁻¹ * b ^ (σ - 2 / γ + 1)) := by gcongr
      _ = (σ - 2 / γ + 1)⁻¹ * (b ^ (σ - β) * (ρ / b) ^ (2 / γ)) := by rw [← hpow]; ring
      _ ≤ K * b ^ (σ - β) * (ρ / b) ^ min (σ + 1) ((2 - β) / γ) := by
          rw [mul_assoc K]; gcongr; dsimp [K]; linarith

/-- Power-integral bound for second-half / previous-block sums: for `0 < ρ ≤ τ`, `1 ≤ γ`,
`0 < β < 1`,
`ρ ^ (2 / γ) * ∫ u in ρ..τ, u ^ (1 - β - 2 / γ) ≤ K * (ρ / τ) ^ ((2 - β) / γ)`. -/
theorem rpow_integral_second_half_bound {τ γ β : ℝ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ K > 0, ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ τ →
      ρ ^ (2 / γ) * ∫ u in ρ..τ, u ^ (1 - β - 2 / γ) ≤ K * (ρ / τ) ^ ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  have hβγ : 0 < β / γ := div_pos hβ0 hγ0
  rcases lt_trichotomy (1 - β - 2 / γ) (-1) with hlt | heq | hgt
  · let K := (-1 - (1 - β - 2 / γ))⁻¹ * τ ^ (2 - β) + 1
    have hKpos : 0 < K := by
      have : 0 < (-1 - (1 - β - 2 / γ))⁻¹ * τ ^ (2 - β) :=
        mul_pos (inv_pos.mpr (by linarith)) (Real.rpow_pos_of_pos hτ _)
      dsimp [K]; linarith
    refine ⟨K, hKpos, fun {ρ} hρ hρτ ↦ ?_⟩
    have hint := (integral_rpow_le_piecewise hρ hρτ).2.2 hlt
    have hpow : ρ ^ (2 / γ) * ρ ^ (1 - β - 2 / γ + 1) = ρ ^ (2 - β) := by
      rw [← Real.rpow_add hρ]; congr 1; ring
    have hle_exp : (2 - β) / γ ≤ 2 - β :=
      div_le_self (by linarith) hγ
    have hratio_pos : 0 < ρ / τ := div_pos hρ hτ
    have hratio_le1 : ρ / τ ≤ 1 := (div_le_one hτ).mpr hρτ
    have hpow_eq : ρ ^ (2 - β) = τ ^ (2 - β) * (ρ / τ) ^ (2 - β) := by
      rw [Real.div_rpow hρ.le hτ.le]; field_simp [(Real.rpow_pos_of_pos hτ _).ne']
    have hrpow : (ρ / τ) ^ (2 - β) ≤ (ρ / τ) ^ ((2 - β) / γ) :=
      Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 hle_exp
    calc ρ ^ (2 / γ) * ∫ u in ρ..τ, u ^ (1 - β - 2 / γ)
        ≤ ρ ^ (2 / γ) * ((-1 - (1 - β - 2 / γ))⁻¹ * ρ ^ (1 - β - 2 / γ + 1)) := by gcongr
      _ = (-1 - (1 - β - 2 / γ))⁻¹ * (τ ^ (2 - β) * (ρ / τ) ^ (2 - β)) := by
          rw [mul_left_comm, hpow, ← hpow_eq]
      _ ≤ K * (ρ / τ) ^ ((2 - β) / γ) := by
          rw [← mul_assoc]; gcongr; dsimp [K]; linarith
  · let K := (β / γ)⁻¹ * τ ^ (2 - β) + 1
    refine ⟨K, by positivity, fun {ρ} hρ hρτ ↦ ?_⟩
    have hint := (integral_rpow_le_piecewise hρ hρτ).2.1 heq
    have hlog := real_log_le_rpow_div hβγ ((one_le_div hρ).mpr hρτ)
    have heq2 : 2 / γ = 2 - β := by linarith
    have h2γ : (2 : ℝ) = (2 - β) * γ := by rw [← heq2]; field_simp [hγ0.ne']
    have hpow : ρ ^ (2 / γ) * (τ / ρ) ^ (β / γ) = τ ^ (2 - β) * (ρ / τ) ^ ((2 - β) / γ) := by
      rw [Real.div_rpow hτ.le hρ.le, Real.div_rpow hρ.le hτ.le]
      have h1 : ρ ^ (2 / γ) * (ρ ^ (β / γ))⁻¹ = ρ ^ ((2 - β) / γ) := by
        rw [← Real.rpow_neg hρ.le, ← Real.rpow_add hρ]; congr 1; ring
      have h2 : τ ^ (β / γ) = τ ^ (2 - β) * (τ ^ ((2 - β) / γ))⁻¹ := by
        rw [← Real.rpow_neg hτ.le, ← Real.rpow_add hτ]
        congr 1; field_simp [hγ0.ne']; nlinarith
      calc ρ ^ (2 / γ) * (τ ^ (β / γ) / ρ ^ (β / γ))
          = (ρ ^ (2 / γ) * (ρ ^ (β / γ))⁻¹) * τ ^ (β / γ) := by ring
        _ = ρ ^ ((2 - β) / γ) * (τ ^ (2 - β) * (τ ^ ((2 - β) / γ))⁻¹) := by rw [h1, h2]
        _ = τ ^ (2 - β) * (ρ ^ ((2 - β) / γ) / τ ^ ((2 - β) / γ)) := by ring
    calc ρ ^ (2 / γ) * ∫ u in ρ..τ, u ^ (1 - β - 2 / γ)
        = ρ ^ (2 / γ) * Real.log (τ / ρ) := by rw [hint]
      _ ≤ ρ ^ (2 / γ) * ((β / γ)⁻¹ * (τ / ρ) ^ (β / γ)) := by gcongr
      _ = (β / γ)⁻¹ * (ρ ^ (2 / γ) * (τ / ρ) ^ (β / γ)) := by ring
      _ = ((β / γ)⁻¹ * τ ^ (2 - β)) * (ρ / τ) ^ ((2 - β) / γ) := by rw [hpow]; ring
      _ ≤ K * (ρ / τ) ^ ((2 - β) / γ) := by gcongr; dsimp [K]; linarith
  · let K := (1 - β - 2 / γ + 1)⁻¹ * τ ^ (2 - β) + 1
    have hKpos : 0 < K := by
      have : 0 < (1 - β - 2 / γ + 1)⁻¹ * τ ^ (2 - β) :=
        mul_pos (inv_pos.mpr (by linarith)) (Real.rpow_pos_of_pos hτ _)
      dsimp [K]; linarith
    refine ⟨K, hKpos, fun {ρ} hρ hρτ ↦ ?_⟩
    have hint := (integral_rpow_le_piecewise hρ hρτ).1 hgt
    have hpow : ρ ^ (2 / γ) * τ ^ (1 - β - 2 / γ + 1) = τ ^ (2 - β) * (ρ / τ) ^ (2 / γ) := by
      rw [Real.div_rpow hρ.le hτ.le]
      have h2 : τ ^ (1 - β - 2 / γ + 1) = τ ^ (2 - β) * (τ ^ (2 / γ))⁻¹ := by
        rw [← Real.rpow_neg hτ.le, ← Real.rpow_add hτ]; congr 1; ring
      rw [h2]; ring
    have hle_exp : (2 - β) / γ ≤ 2 / γ := div_le_div_of_nonneg_right (by linarith) hγ0.le
    have hrpow : (ρ / τ) ^ (2 / γ) ≤ (ρ / τ) ^ ((2 - β) / γ) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hτ) ((div_le_one hτ).mpr hρτ) hle_exp
    calc ρ ^ (2 / γ) * ∫ u in ρ..τ, u ^ (1 - β - 2 / γ)
        ≤ ρ ^ (2 / γ) * ((1 - β - 2 / γ + 1)⁻¹ * τ ^ (1 - β - 2 / γ + 1)) := by gcongr
      _ = (1 - β - 2 / γ + 1)⁻¹ * (τ ^ (2 - β) * (ρ / τ) ^ (2 / γ)) := by rw [← hpow]; ring
      _ ≤ K * (ρ / τ) ^ ((2 - β) / γ) := by rw [← mul_assoc]; gcongr; dsimp [K]; linarith

end CalculusHelpers

end Papers.arxiv_2609_33406

