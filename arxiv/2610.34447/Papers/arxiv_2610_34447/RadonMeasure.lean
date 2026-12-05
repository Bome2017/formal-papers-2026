module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marius Müller, "An Alt-Caffarelli problem for elastic graphs", arXiv:2610.34447,
https://arxiv.org/abs/2610.34447. Original paper copyright (c) 2026 Marius Müller, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Regular
public import Papers.arxiv_2610_34447.Convexity
public import Papers.arxiv_2610_34447.Defs
public import Papers.arxiv_2610_34447.EulerLagrange
public import Papers.arxiv_2610_34447.Regularity

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Tight
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Measure-Valued Euler–Lagrange Equation and Higher Regularity (`arXiv:2610.34447`, §§3.1–3.2)

This module formalizes Lemma 3.5 and Remark 3.10 of Marius Müller, *An Alt-Caffarelli problem
for elastic graphs* (`arXiv:2610.34447`), proved entirely under standard Lean axioms:

* Sign of `Dℬ(u)(φ) ≥ 0` on nonpositive variations (`bendingDeriv_nonneg_of_nonpos`).
* Global Lipschitz representatives `deriv2Cont` and `vuCont` of `u''` and `v_u`, and the piecewise
  elastica constants of Remark 3.10:
  `exists_const_elastica_piecewise`.
* **Lemma 3.5:** existence and uniqueness of the
  finite Radon measure `μ` supported on `{u = 0}` with `Dℬ(u)(φ) = -∫_{{u=0}} φ dμ`, plus
  `u ∈ W^{3,∞}(0, 1)` and `v_u ∈ W^{1,∞}(0, 1)` (`exists_radonMeasure_and_regularity`,
  `radonMeasure_unique`, `exists_w3infty_of_isMinimizer`, `exists_vuFun_w1infty_of_isMinimizer`).

## Source correspondence

* `AltCaffarelliElastica.tex`, §§3.1–3.2:
  * Lemma 3.5 (lines 590–649): `exists_w3infty_of_isMinimizer`,
    `exists_vuFun_w1infty_of_isMinimizer`, `exists_radonMeasure_and_regularity`,
    `radonMeasure_unique`.
  * Remark 3.10 (lines 829–854): `exists_const_elastica_piecewise`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2610_34447

private lemma one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

private lemma weight_pos (u : W22Unit) (x : ℝ) : 0 < (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) :=
  Real.rpow_pos_of_pos (one_add_sq_pos _) _

private lemma one_le_weight (u : W22Unit) (x : ℝ) : 1 ≤ (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) :=
  Real.one_le_rpow (by nlinarith [sq_nonneg (derivFun u x)]) (by norm_num)

private lemma continuous_weight (u : W22Unit) :
    Continuous (fun x ↦ (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) :=
  (continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const fun _ ↦
    Or.inl (one_add_sq_pos _).ne'

private lemma hasDerivAt_integral_weight (u : W22Unit) (C x : ℝ) :
    HasDerivAt (fun s ↦ C * ∫ t in (0 : ℝ)..s, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ))
      (C * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) x :=
  (intervalIntegral.integral_hasDerivAt_right ((continuous_weight u).intervalIntegrable 0 x)
    ((continuous_weight u).stronglyMeasurableAtFilter volume (𝓝 x))
    (continuous_weight u).continuousAt).const_mul C

private lemma hasDerivAt_integral_weight_one_sub {u : W22Unit} (hsym : IsSymmetricGraph u)
    (C : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ C * ∫ t in (0 : ℝ)..(1 - s), (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ))
      ((-C) * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) x := by
  refine ((hasDerivAt_integral_weight u C (1 - x)).comp x
    ((hasDerivAt_id x).const_sub 1)).congr_deriv ?_
  rw [hsym.derivFun_one_sub hx, neg_sq]; ring

private lemma hasDerivWithinAt_valFun_Icc (u : W22Unit) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {x : ℝ} (hx : x ∈ Icc a b) : HasDerivWithinAt (valFun u) (derivFun u x) (Icc a b) x := by
  have hftc : ∀ y ∈ Icc a b, valFun u y = valFun u a + ∫ r in a..y, derivFun u r := fun y hy ↦ by
    have hsub := integral_derivFun_eq_sub u
      ⟨ha, (hx.1.trans hx.2).trans hb⟩ ⟨ha.trans hy.1, hy.2.trans hb⟩
    linarith
  have hd := (intervalIntegral.integral_hasDerivAt_right
    ((continuous_derivFun u).intervalIntegrable a x)
    ((continuous_derivFun u).stronglyMeasurableAtFilter volume (𝓝 x))
    (continuous_derivFun u).continuousAt).const_add (valFun u a)
  exact hd.hasDerivWithinAt.congr hftc (hftc x hx)

private lemma intervalIntegrable_of_bounded {f : ℝ → ℝ} {M : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)))
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ M) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact (MemLp.of_bound hf M ((ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun x hx ↦ hb x (Ioo_subset_Icc_self hx)))).integrable le_top

private lemma integral_sub_of_ftc0 {f f' : ℝ → ℝ} (hint : IntervalIntegrable f' volume 0 1)
    (hftc : ∀ x ∈ Icc (0 : ℝ) 1, f x - f 0 = ∫ t in (0 : ℝ)..x, f' t)
    {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    f q - f p = ∫ t in p..q, f' t := by
  have h0p : IntervalIntegrable f' volume 0 p := hint.mono_set (by
    rw [uIcc_of_le hp.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hp.2)
  have hpq : IntervalIntegrable f' volume p q := hint.mono_set (by
    rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hp hq)
  linarith [hftc p hp, hftc q hq, intervalIntegral.integral_add_adjacent_intervals h0p hpq]

private lemma mem_Ioo_of_union3 {a x : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hx : x ∈ Ioo (0 : ℝ) a ∪ Ioo a (1 - a) ∪ Ioo (1 - a) 1) : x ∈ Ioo (0 : ℝ) 1 := by
  rcases hx with (h | h) | h
  · exact ⟨h.1, by linarith [h.2, ha.2]⟩
  · exact ⟨by linarith [h.1, ha.1], by linarith [h.2, ha.1]⟩
  · exact ⟨by linarith [h.1, ha.2], h.2⟩

private lemma derivFun_eq_add_integral_of_ae {u : W22Unit} {f : ℝ → ℝ}
    (hae : (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivFun u x = derivFun u 0 + ∫ t in (0 : ℝ)..x, f t := by
  have h2 : ∫ t in (0 : ℝ)..x, deriv2Lp u t = ∫ t in (0 : ℝ)..x, f t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hae, volume.ae_ne 0, volume.ae_ne 1]
      with r hr _ h1 hr_mem
    rw [uIoc_of_le hx.1] at hr_mem
    exact hr ⟨hr_mem.1, lt_of_le_of_ne (hr_mem.2.trans hx.2) h1⟩
  linarith [integral_deriv2Lp_eq_derivFun_sub u (left_mem_Icc.2 zero_le_one) hx]

/-- A minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`) with empty interior zero set is the
constant function `constW22 h`. -/
theorem eq_constW22_of_zero_set_empty {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h) {u : W22Unit}
    (hmin : IsMinimizer θ h u) (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = ∅) :
    u = constW22 h := by
  by_contra hne
  obtain ⟨x, hx⟩ := zero_set_nonempty_of_ne_constW22 hθ hh hmin hne
  rw [hZ] at hx; exact hx

/-! ### Part 1: Sign of `Dℬ(u)` on nonpositive variations and piecewise representation -/

/-- For a minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`0 < θ`) and any `φ ∈ W^{2,2}(0, 1)` with
`φ(0) = φ(1) = 0` and `φ ≤ 0` on `[0, 1]`, we have `0 ≤ Dℬ(u)(φ)`. -/
theorem bendingDeriv_nonneg_of_nonpos {θ h : ℝ} (hθ : 0 < θ) {u : W22Unit}
    (hmin : IsMinimizer θ h u) {φ : W22Unit}
    (hφ0 : valFun φ 0 = 0) (hφ1 : valFun φ 1 = 0)
    (hφ_le : ∀ x ∈ Icc (0 : ℝ) 1, valFun φ x ≤ 0) :
    0 ≤ bendingDeriv u φ := by
  let ψ : W22Unit := symmetrizeW22 φ
  have hψ0 : valFun ψ 0 = 0 := by rw [valFun_symmetrizeW22, sub_zero, hφ0, hφ1]; norm_num
  have hψ1 : valFun ψ 1 = 0 := by rw [valFun_symmetrizeW22, sub_self, hφ0, hφ1]; norm_num
  have hψ_le : ∀ x ∈ Icc (0 : ℝ) 1, valFun ψ x ≤ 0 := fun x hx ↦ by
    rw [valFun_symmetrizeW22]
    linarith [hφ_le x hx, hφ_le (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  have hB_le : ∀ t : ℝ, 0 ≤ t → bendingEnergy u ≤ bendingEnergy (u + t • ψ) := fun t ht ↦ by
    have hadm : u + t • ψ ∈ admissibleSym h := ⟨fun x hx ↦ by
      rw [valFun_add, valFun_smul, valFun_add, valFun_smul, hmin.1.1 x hx,
        isSymmetricGraph_symmetrizeW22 φ x hx],
      by rw [valFun_add, valFun_smul, hmin.1.2.1, hψ0, mul_zero, add_zero],
      by rw [valFun_add, valFun_smul, hmin.1.2.2, hψ1, mul_zero, add_zero]⟩
    have hpos_le : posMeasure (u + t • ψ) ≤ posMeasure u := by
      rw [posMeasure_def, posMeasure_def]
      refine measureReal_mono (fun x hx ↦ ⟨hx.1, ?_⟩) (ne_top_of_le_ne_top (by simp)
        (measure_mono (fun x (hx : x ∈ Ioo (0 : ℝ) 1 ∧ 0 < valFun u x) ↦ hx.1)))
      have hv : valFun (u + t • ψ) x = valFun u x + t * valFun ψ x := by
        rw [valFun_add, valFun_smul]
      nlinarith [hx.2, hψ_le x (Ioo_subset_Icc_self hx.1)]
    have hE := (isMinimizer_iff.1 hmin).2 _ hadm
    rw [altCaffarelliEnergy_def, altCaffarelliEnergy_def] at hE
    nlinarith [mul_le_mul_of_nonneg_left hpos_le hθ.le]
  have hnn : 0 ≤ bendingDeriv u ψ := ge_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_bendingEnergy_add_smul u ψ)).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) fun _ ht ↦ (mem_Ioi.1 ht).ne')) <| by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := mem_Ioi.1 ht
    rw [slope_def_field, sub_zero, zero_smul, add_zero]
    exact div_nonneg (sub_nonneg.2 (hB_le t ht'.le)) ht'.le
  rwa [hmin.1.1.bendingDeriv_symmetrize φ] at hnn

/-- Classical second-derivative representative `u''(x) = derivWithin (derivFun u) (Icc 0 1) x`. -/
def deriv2Cont (u : W22Unit) (x : ℝ) : ℝ := derivWithin (derivFun u) (Icc (0 : ℝ) 1) x

/-- Definitional formula for `Papers.arxiv_2610_34447.deriv2Cont`. -/
theorem deriv2Cont_def (u : W22Unit) (x : ℝ) :
    deriv2Cont u x = derivWithin (derivFun u) (Icc (0 : ℝ) 1) x := by rfl

/-- Classical curvature variable `v_u(x) = u''(x) / (1 + u'(x)^2)^(5/4)` on `[0, 1]`. -/
def vuCont (u : W22Unit) (x : ℝ) : ℝ :=
  derivWithin (derivFun u) (Icc (0 : ℝ) 1) x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)

/-- Definitional formula for `Papers.arxiv_2610_34447.vuCont`. -/
theorem vuCont_def (u : W22Unit) (x : ℝ) :
    vuCont u x =
      derivWithin (derivFun u) (Icc (0 : ℝ) 1) x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) := by rfl

private lemma vuWithin_integral_formula_of_ne_zero {θ h p q : ℝ}
    {u : W22Unit} (hmin : IsMinimizer θ h u) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    (hne : ∀ x ∈ Ioo p q, valFun u x ≠ 0) :
    ∃ C : ℝ,
      (∀ x ∈ Icc p q, vuWithin u p q x =
        vuWithin u p q p + C * ∫ t in p..x, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) ∧
      (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo p q)]
        fun x ↦ vuWithin u p q x * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) := by
  obtain ⟨hu_smooth, ⟨C, hC⟩, _⟩ := contDiffOn_and_elastica_eq_of_ne_zero hmin hp hpq hq hne
  have hdu_smooth : ContDiffOn ℝ ∞ (derivFun u) (Icc p q) :=
    ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hpq)).1 hu_smooth).2.congr fun x hx ↦
      ((hasDerivWithinAt_valFun_Icc u hp hq hx).derivWithin (uniqueDiffOn_Icc hpq x hx)).symm
  have hvu_smooth : ContDiffOn ℝ ∞ (vuWithin u p q) (Icc p q) :=
    (((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hpq)).1 hdu_smooth).2.div
      ((contDiffOn_const.add (hdu_smooth.pow 2)).rpow_const_of_ne
        fun _ _ ↦ (one_add_sq_pos _).ne')
      fun x _ ↦ (weight_pos u x).ne').congr fun _ _ ↦ by rw [vuWithin_def]; rfl
  have hvu_diff := ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hpq)).1 hvu_smooth).1
  refine ⟨C, fun x hx ↦ ?_, ?_⟩
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hvu_smooth.continuousOn.mono (Icc_subset_Icc_right hx.2))
      (fun t ht ↦ by
        have htI : t ∈ Icc p q := ⟨ht.1.le, ht.2.le.trans hx.2⟩
        have hd := (hvu_diff t htI).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))
        rwa [(div_eq_iff (weight_pos u t).ne').1 (hC t htI)] at hd)
      (((continuous_weight u).const_mul C).intervalIntegrable p x)
    rw [intervalIntegral.integral_const_mul] at hftc; linarith
  · filter_upwards [deriv2Lp_ae_eq_derivWithin_of_ne_zero hmin hp hpq hq hne] with x hx
    rw [hx, vuWithin_def, div_mul_cancel₀ _ (weight_pos u x).ne']

private lemma piecewise_ae_structure {θ h a : ℝ} (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a}) :
    ∃ C₁ A₂ : ℝ,
      ((deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) a)]
        fun x ↦ C₁ * (∫ t in (0 : ℝ)..x, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) *
          (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) ∧
      ((deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a (1 - a))]
        fun x ↦ A₂ * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) ∧
      ((deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (1 - a) 1)]
        fun x ↦ C₁ * (∫ t in (0 : ℝ)..(1 - x), (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) *
          (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) := by
  let w : ℝ → ℝ := fun x ↦ (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)
  have hsym := hmin.1.1; have ha0 := ha.1; have ha12 := ha.2
  have hne1 : ∀ x ∈ Ioo (0 : ℝ) a, valFun u x ≠ 0 := fun x hx h0 ↦ by
    rcases (show x ∈ ({a, 1 - a} : Set ℝ) by rw [← hZ]; exact ⟨⟨hx.1, by linarith [hx.2]⟩, h0⟩)
      with rfl | rfl <;> linarith [hx.2]
  have hne2 : ∀ x ∈ Ioo a (1 - a), valFun u x ≠ 0 := fun x hx h0 ↦ by
    rcases (show x ∈ ({a, 1 - a} : Set ℝ) by
        rw [← hZ]; exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, h0⟩)
      with rfl | rfl <;> linarith [hx.1, hx.2]
  obtain ⟨C₁, hvu1, hae1⟩ :=
    vuWithin_integral_formula_of_ne_zero hmin le_rfl ha0 (by linarith) hne1
  obtain ⟨_, _, _, _, _, hd2_0, _⟩ := exists_delta_smooth_and_deriv2_boundary_eq_zero hh hmin
  have hvu1_0 : vuWithin u 0 a 0 = 0 := by
    rw [vuWithin_def, ← derivWithin_inter (Iio_mem_nhds ha0),
      show Icc (0 : ℝ) a ∩ Iio a = Icc (0 : ℝ) 1 ∩ Iio a by
        ext y; simp only [mem_inter_iff, mem_Icc, mem_Iio]
        exact ⟨fun ⟨⟨h0, _⟩, hy⟩ ↦ ⟨⟨h0, by linarith⟩, hy⟩,
          fun ⟨⟨h0, _⟩, hy⟩ ↦ ⟨⟨h0, hy.le⟩, hy⟩⟩,
      derivWithin_inter (Iio_mem_nhds ha0), hd2_0, zero_div]
  have hae1' : (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) a)]
      fun x ↦ C₁ * (∫ t in (0 : ℝ)..x, w t) * w x := by
    filter_upwards [hae1, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, hvu1 x (Ioo_subset_Icc_self hxI), hvu1_0, zero_add]
  obtain ⟨C₂, hvu2, hae2⟩ :=
    vuWithin_integral_formula_of_ne_zero hmin ha0.le (by linarith) (by linarith) hne2
  let A₂ : ℝ := vuWithin u a (1 - a) a
  have hmp := Measure.measurePreserving_sub_left volume (1 : ℝ)
  have hC2_zero : C₂ = 0 := by
    let f : ℝ → ℝ := fun x ↦ A₂ + C₂ * ∫ t in a..x, w t
    have hf_cont : Continuous f := continuous_const.add (continuous_const.mul
      (intervalIntegral.continuous_primitive
        (fun s t ↦ (continuous_weight u).intervalIntegrable s t) a))
    have hvu2_ae : vuFun u =ᵐ[volume.restrict (Ioo a (1 - a))] vuWithin u a (1 - a) := by
      filter_upwards [hae2] with x hx
      rw [vuFun_def, hx, mul_div_cancel_right₀ _ (weight_pos u x).ne']
    have hdiff_ae : ∀ᵐ x ∂volume.restrict (Ioo a (1 - a)), f (1 - x) - f x = 0 := by
      have h1 := hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Ioo).1 hvu2_ae)
      filter_upwards [hvu2_ae, ae_restrict_of_ae h1,
        ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 hsym.vuFun_comp_one_sub_ae),
        ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hs hxI
      have h1x : 1 - x ∈ Ioo a (1 - a) := ⟨by linarith [hxI.2], by linarith [hxI.1]⟩
      dsimp only [f, A₂, w]
      rw [← hvu2 (1 - x) (Ioo_subset_Icc_self h1x), ← hvu2 x (Ioo_subset_Icc_self hxI),
        ← hx2 h1x, hs ⟨by linarith [hxI.1], by linarith [hxI.2]⟩, hx1, sub_self]
    have hzero : ∀ x ∈ Ioo a (1 - a), f (1 - x) = f x := fun x hx ↦ by
      by_contra hne
      let U : Set ℝ := {y ∈ Ioo a (1 - a) | f (1 - y) - f y ≠ 0}
      have hopen : IsOpen U := isOpen_Ioo.inter
        (((hf_cont.comp (continuous_const.sub continuous_id)).sub hf_cont).isOpen_preimage _
          isOpen_ne)
      have hnull : (volume.restrict (Ioo a (1 - a))) U = 0 :=
        measure_mono_null (fun _ hy ↦ hy.2) (ae_iff.1 hdiff_ae)
      rw [Measure.restrict_apply hopen.measurableSet,
        inter_eq_left.2 (fun _ (hy : _ ∈ U) ↦ hy.1)] at hnull
      exact (hopen.measure_pos volume ⟨x, hx, sub_ne_zero.2 hne⟩).ne' hnull
    have hcont_eq : f (1 - a) - f a = 0 := tendsto_nhds_unique
      (((hf_cont.comp (continuous_const.sub continuous_id)).sub
        hf_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' <| by
        filter_upwards [Ioo_mem_nhdsGT (show a < 1 - a by linarith)] with x hx
        exact (sub_eq_zero.2 (hzero x hx)).symm)
    have hmul : C₂ * ∫ t in a..(1 - a), w t = 0 := by
      dsimp only [f] at hcont_eq; rw [intervalIntegral.integral_same] at hcont_eq; linarith
    have hint_pos : 0 < ∫ t in a..(1 - a), w t := by
      have hge := intervalIntegral.integral_mono_on (show a ≤ 1 - a by linarith)
        (intervalIntegrable_const (μ := volume))
        ((continuous_weight u).intervalIntegrable a (1 - a))
        (fun t _ ↦ one_le_weight u t)
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hge; linarith
    exact (mul_eq_zero.1 hmul).resolve_right hint_pos.ne'
  refine ⟨C₁, A₂, hae1', ?_, ?_⟩
  · filter_upwards [hae2, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    simpa [A₂, hC2_zero, hvu2 x (Ioo_subset_Icc_self hxI)] using hx
  · rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Ioo).1 hae1'),
      (ae_restrict_iff' measurableSet_Ioo).1 hsym.deriv2Lp_comp_one_sub_ae] with x hx hs hxI
    have hw_sym : w (1 - x) = w x := by
      dsimp only [w]; rw [hsym.derivFun_one_sub ⟨by linarith [hxI.1], hxI.2.le⟩, neg_sq]
    rw [← hs ⟨by linarith [hxI.1], hxI.2⟩, hx ⟨by linarith [hxI.2], by linarith [hxI.1]⟩, hw_sym]

private lemma integrableOn_bendingDeriv_factor (u φ : W22Unit) :
    IntegrableOn (fun x ↦ deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) -
      (5 / 2 : ℝ) * deriv2Lp u x * derivFun u x * derivFun φ x /
        (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ)) (Ioo (0 : ℝ) 1) volume := by
  have hA : IntegrableOn (fun x ↦ deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ))
      (Ioo (0 : ℝ) 1) volume :=
    (integrable_deriv2Lp φ).norm.mono'
      (((memLp_deriv2Lp φ).aestronglyMeasurable.mul
        ((continuous_weight u).inv₀ fun x ↦ (weight_pos u x).ne').aestronglyMeasurable).congr
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (weight_pos u x)]
        exact div_le_self (abs_nonneg _) (one_le_weight u x))
  let c : ℝ → ℝ := fun x ↦ (5 / 2 : ℝ) * derivFun u x * derivFun φ x /
    (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ)
  have hc_cont : Continuous c :=
    ((continuous_const.mul (continuous_derivFun u)).mul (continuous_derivFun φ)).div
      ((continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const fun _ ↦
        Or.inl (one_add_sq_pos _).ne') fun _ ↦ (Real.rpow_pos_of_pos (one_add_sq_pos _) _).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont.continuousOn
  refine hA.sub (((integrable_deriv2Lp u).norm.const_mul (max M 0)).mono'
    (((memLp_deriv2Lp u).aestronglyMeasurable.mul hc_cont.aestronglyMeasurable).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply, c]; ring)) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [show (5 / 2 : ℝ) * deriv2Lp u x * derivFun u x * derivFun φ x /
      (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ) = c x * deriv2Lp u x by dsimp only [c]; ring, norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _))
    (norm_nonneg _)

private lemma integral_v_mul_bendingDeriv_factor_eq (u φ : W22Unit) {p q c : ℝ} {v : ℝ → ℝ}
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    (hv : ∀ x ∈ Icc p q, HasDerivAt v (c * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) x) :
    ∫ x in p..q, v x * (deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) -
        (5 / 2 : ℝ) * deriv2Lp u x * derivFun u x * derivFun φ x /
          (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ)) =
      v q * (derivFun φ q / (1 + derivFun u q ^ 2) ^ (5 / 4 : ℝ)) -
      v p * (derivFun φ p / (1 + derivFun u p ^ 2) ^ (5 / 4 : ℝ)) -
      c * (valFun φ q - valFun φ p) := by
  let w : ℝ → ℝ := fun x ↦ (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)
  let g : ℝ → ℝ := fun x ↦ derivFun φ x / w x
  let g' : ℝ → ℝ := fun x ↦ deriv2Lp φ x / w x -
    (5 / 2 : ℝ) * deriv2Lp u x * derivFun u x * derivFun φ x /
      (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ)
  have hg_cont : Continuous g :=
    (continuous_derivFun φ).div (continuous_weight u) fun x ↦ (weight_pos u x).ne'
  have hg'_int := integrableOn_bendingDeriv_factor u φ
  have hweak := hasWeakLineDerivOn_derivFun_div_weight u φ
  have hg_ac := (hweak.absolutelyContinuousOnInterval hg'_int hg_cont.continuousOn
    EventuallyEq.rfl zero_le_one).mono (by
      rw [uIcc_of_le hpq.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hp hq)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((continuous_const (y := c)).mul (continuous_weight u)).continuousOn (s := Icc p q))
  have hv_ac : AbsolutelyContinuousOnInterval v p q :=
    LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal (max M 0)) (by
      rw [uIcc_of_le hpq.le]
      refine (convex_Icc p q).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun x hx ↦ (hv x hx).hasDerivWithinAt) fun x hx ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
      exact (hM x hx).trans (le_max_left _ _))
  have hftc := (hv_ac.mul hg_ac).integral_eq_sub_of_ae_hasDerivAt
    (V := fun t ↦ c * derivFun φ t + v t * g' t) (by
      filter_upwards [hweak.ae_hasDerivAt hg_cont.continuousOn EventuallyEq.rfl zero_le_one]
        with t ht htpq
      have hsub : uIoc p q ⊆ uIoc (0 : ℝ) 1 := by
        rw [uIoc_of_le hpq.le, uIoc_of_le zero_le_one]; exact Ioc_subset_Ioc hp hq
      refine ((hv t (by rw [← uIcc_of_le hpq.le]; exact uIoc_subset_uIcc htpq)).mul
        (ht (hsub htpq))).congr_deriv ?_
      have hne : w t ≠ 0 := (weight_pos u t).ne'
      dsimp only [g, g', w] at hne ⊢
      field_simp [hne])
  have hv_cont : ContinuousOn v (Icc p q) := fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  have hint_vg' : IntervalIntegrable (fun x ↦ v x * g' x) volume p q := by
    have hg'_pq : IntegrableOn g' (Ioc p q) volume := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hg'_int.mono_set (Ioo_subset_Ioo hp hq)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq.le]
    refine (hg'_pq.norm.const_mul (max Mv 0)).mono'
      ((hv_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.mul
        hg'_pq.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hMv x (Ioc_subset_Icc_self hx)).trans (le_max_left _ _))
      (norm_nonneg _)
  rw [intervalIntegral.integral_add
      ((continuous_derivFun φ).const_mul c |>.intervalIntegrable p q) hint_vg',
    intervalIntegral.integral_const_mul,
    integral_derivFun_eq_sub φ ⟨hp, hpq.le.trans hq⟩ ⟨hp.trans hpq.le, hq⟩] at hftc
  change c * (valFun φ q - valFun φ p) + ∫ x in p..q, v x * g' x = v q * g q - v p * g p at hftc
  dsimp only [g, g', w] at hftc; linarith

private lemma bendingDeriv_piecewise_ibp {u φ : W22Unit} {a C₁ A₂ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (hsym : IsSymmetricGraph u)
    (hφ0 : valFun φ 0 = 0) (hφ1 : valFun φ 1 = 0)
    (hae1 : (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) a)]
      fun x ↦ C₁ * (∫ t in (0 : ℝ)..x, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) *
        (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ))
    (hae2 : (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a (1 - a))]
      fun x ↦ A₂ * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ))
    (hae3 : (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (1 - a) 1)]
      fun x ↦ C₁ * (∫ t in (0 : ℝ)..(1 - x), (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) *
        (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) :
    bendingDeriv u φ =
      2 * (C₁ * (∫ t in (0 : ℝ)..a, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) - A₂) *
        (derivFun φ a - derivFun φ (1 - a)) / (1 + derivFun u a ^ 2) ^ (5 / 4 : ℝ) -
      2 * C₁ * (valFun φ a + valFun φ (1 - a)) := by
  let w : ℝ → ℝ := fun x ↦ (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)
  let g' : ℝ → ℝ := fun x ↦ deriv2Lp φ x / w x -
    (5 / 2 : ℝ) * deriv2Lp u x * derivFun u x * derivFun φ x /
      (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ)
  let v₁ : ℝ → ℝ := fun x ↦ C₁ * ∫ t in (0 : ℝ)..x, w t
  let v₃ : ℝ → ℝ := fun x ↦ C₁ * ∫ t in (0 : ℝ)..(1 - x), w t
  have ha0 := ha.1; have ha12 := ha.2
  have hI1 := integral_v_mul_bendingDeriv_factor_eq u φ (p := 0) (q := a) le_rfl ha0 (by linarith)
    (v := v₁) fun x _ ↦ hasDerivAt_integral_weight u C₁ x
  have hI2 := integral_v_mul_bendingDeriv_factor_eq u φ (p := a) (q := 1 - a) ha0.le
    (by linarith) (by linarith) (v := fun _ ↦ A₂) (c := 0) fun x _ ↦ by
      simpa using hasDerivAt_const x A₂
  have hI3 := integral_v_mul_bendingDeriv_factor_eq u φ (p := 1 - a) (q := 1) (by linarith)
    (by linarith) le_rfl (v := v₃) fun x hx ↦
      hasDerivAt_integral_weight_one_sub hsym C₁ ⟨by linarith [hx.1], hx.2⟩
  have hi : IntervalIntegrable (fun x ↦ vuFun u x * g' x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hv1_c : Continuous v₁ := continuous_iff_continuousAt.2 fun x ↦
      (hasDerivAt_integral_weight u C₁ x).continuousAt
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hv1_c.continuousOn (s := Icc 0 1))
    refine ((integrableOn_bendingDeriv_factor u φ).norm.const_mul (max (max M₁ 0) |A₂|)).mono'
      ((memLp_vuFun u).aestronglyMeasurable.mul
        (integrableOn_bendingDeriv_factor u φ).aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hae1,
      (ae_restrict_iff' measurableSet_Ioo).1 hae2, (ae_restrict_iff' measurableSet_Ioo).1 hae3,
      volume.ae_ne a, volume.ae_ne (1 - a)] with x hx1 hx2 hx3 hnea hne1a hxI
    rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases lt_or_gt_of_ne hnea with hlt1 | hgt1
    · rw [vuFun_def, hx1 ⟨hxI.1, hlt1⟩, mul_div_cancel_right₀ _ (weight_pos u x).ne']
      exact (hM₁ x (Ioo_subset_Icc_self hxI)).trans ((le_max_left _ _).trans (le_max_left _ _))
    · rcases lt_or_gt_of_ne hne1a with hlt2 | hgt2
      · rw [vuFun_def, hx2 ⟨hgt1, hlt2⟩, mul_div_cancel_right₀ _ (weight_pos u x).ne',
          Real.norm_eq_abs]; exact le_max_right _ _
      · rw [vuFun_def, hx3 ⟨hgt2, hxI.2⟩, mul_div_cancel_right₀ _ (weight_pos u x).ne']
        exact (hM₁ (1 - x) ⟨by linarith [hxI.2], by linarith [hxI.1]⟩).trans
          ((le_max_left _ _).trans (le_max_left _ _))
  have ha_u : a ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨ha0.le, by linarith⟩
  have h1a_u : 1 - a ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact ⟨by linarith, by linarith⟩
  have hi1 := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc ha_u)
  have hi2 := hi.mono_set (uIcc_subset_uIcc ha_u h1a_u)
  have hi3 := hi.mono_set (uIcc_subset_uIcc h1a_u right_mem_uIcc)
  have heq : ∀ (v : ℝ → ℝ) {p q : ℝ}, p ≤ q →
      ((deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo p q)] fun x ↦ v x * w x) →
      ∫ x in p..q, vuFun u x * g' x = ∫ x in p..q, v x * g' x := fun v {_ _} hpq hae ↦ by
    rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [vuFun_def, hx, mul_div_cancel_right₀ _ (weight_pos u x).ne']
  rw [bendingDeriv_eq_two_mul_integral_vuFun u φ]
  change 2 * ∫ x in Ioo (0 : ℝ) 1, vuFun u x * g' x = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    heq v₁ ha0.le hae1, heq (fun _ ↦ A₂) (by linarith) hae2, heq v₃ (by linarith) hae3,
    hI1, hI2, hI3]
  have hw_sym : w (1 - a) = w a := by
    dsimp only [w]; rw [hsym.derivFun_one_sub ⟨ha0.le, by linarith⟩, neg_sq]
  have hv1_0 : v₁ 0 = 0 := by simp [v₁]
  have hv3_1 : v₃ 1 = 0 := by simp [v₃]
  have hv3_1a : v₃ (1 - a) = v₁ a := by simp [v₃, v₁, sub_sub_cancel]
  rw [hv1_0, hv3_1, hv3_1a, hφ0, hφ1]
  change 2 * (v₁ a * (derivFun φ a / w a) - 0 * (derivFun φ 0 / w 0) - C₁ * (valFun φ a - 0) +
    (A₂ * (derivFun φ (1 - a) / w (1 - a)) - A₂ * (derivFun φ a / w a) -
      0 * (valFun φ (1 - a) - valFun φ a)) +
    (0 * (derivFun φ 1 / w 1) - v₁ a * (derivFun φ (1 - a) / w (1 - a)) -
      -C₁ * (0 - valFun φ (1 - a)))) =
    2 * (v₁ a - A₂) * (derivFun φ a - derivFun φ (1 - a)) / w a -
    2 * C₁ * (valFun φ a + valFun φ (1 - a))
  rw [hw_sym]; ring

/-- Smooth nonnegative bump function localized around `a ∈ (0, 1 / 2)` of radius `ε / 2`, equal to
`1` on `[a - ε / 4, a + ε / 4]` and vanishing near `0`, `1`, and `1 - a`. -/
theorem exists_local_bump_at_a {a ε : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hε : 0 < ε) (hε_le : ε ≤ min (a / 2) ((1 - 2 * a) / 2)) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ x, |x - a| ≤ ε / 4 → χ x = 1) ∧ (χ =ᶠ[𝓝 a] 1) ∧
      (∀ x, ε / 2 < |x - a| → χ =ᶠ[𝓝 x] 0) ∧ (∀ x, ε / 2 ≤ |x - a| → χ x = 0) ∧
      χ =ᶠ[𝓝 0] 0 ∧ χ =ᶠ[𝓝 1] 0 ∧ χ =ᶠ[𝓝 (1 - a)] 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let χ : ℝ → ℝ := fun x ↦ b ((x - a) / ε)
  have hzero_ge : ∀ x, ε / 2 ≤ |x - a| → χ x = 0 := fun x hx ↦ by
    by_contra hne
    have hm : (x - a) / ε ∈ Function.support b := hne
    rw [b.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
      abs_of_pos hε, div_lt_iff₀ hε] at hm
    change |x - a| < (1 / 2 : ℝ) * ε at hm; linarith
  have hzero_far : ∀ x, ε / 2 < |x - a| → χ =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    filter_upwards [(isOpen_lt continuous_const
      (continuous_id.sub continuous_const).abs).mem_nhds hx] with y hy using hzero_ge y hy.le
  have hone_le : ∀ x, |x - a| ≤ ε / 4 → χ x = 1 := fun x hx ↦
    b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hε,
        div_le_iff₀ hε]; change |x - a| ≤ (1 / 4 : ℝ) * ε; linarith)
  refine ⟨χ, b.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε), fun _ ↦ b.nonneg,
    hone_le, ?_, hzero_far, hzero_ge, hzero_far 0 ?_, hzero_far 1 ?_, hzero_far (1 - a) ?_⟩
  · filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
      (by simp [hε] : |a - a| < ε / 4)] with y hy using hone_le y hy.le
  · rw [zero_sub, abs_neg, abs_of_pos ha.1]; linarith [hε_le.trans (min_le_left _ _)]
  · rw [abs_of_pos (by linarith [ha.2])]; linarith [hε_le.trans (min_le_left _ _), ha.1, ha.2]
  · rw [show (1 - a) - a = 1 - 2 * a by ring, abs_of_pos (by linarith [ha.2])]
    linarith [hε_le.trans (min_le_right _ _), ha.2]

private lemma bump_continuity_and_nonneg {θ h a C₁ A₂ : ℝ} (hθ : 0 < θ)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hibp : ∀ φ : W22Unit, valFun φ 0 = 0 → valFun φ 1 = 0 →
      bendingDeriv u φ =
        2 * (C₁ * (∫ t in (0 : ℝ)..a, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) - A₂) *
          (derivFun φ a - derivFun φ (1 - a)) / (1 + derivFun u a ^ 2) ^ (5 / 4 : ℝ) -
        2 * C₁ * (valFun φ a + valFun φ (1 - a))) :
    C₁ * (∫ t in (0 : ℝ)..a, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) = A₂ ∧ 0 ≤ C₁ := by
  let ε₀ : ℝ := min (a / 2) ((1 - 2 * a) / 2)
  have hε₀ : 0 < ε₀ := lt_min (half_pos ha.1) (by linarith [ha.2])
  let D : ℝ := 2 * (C₁ * (∫ t in (0 : ℝ)..a, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) - A₂) /
    (1 + derivFun u a ^ 2) ^ (5 / 4 : ℝ)
  have hsign : ∀ s : ℝ, |s| = 1 → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → 0 ≤ s * D + 2 * C₁ * ε := by
    intro s hs ε hε hε_le
    obtain ⟨χ, hχ_smooth, hχ_nn, _, hχ_a, _, hχ_ge, hχ_0, hχ_1, hχ_1a⟩ :=
      exists_local_bump_at_a ha hε hε_le
    let η : ℝ → ℝ := fun x ↦ -ε * (1 - s * ((x - a) / ε)) * χ x
    have hη_smooth : ContDiff ℝ ∞ η :=
      (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul
        ((contDiff_id.sub contDiff_const).div_const ε)))).mul hχ_smooth
    have hη_near_a : η =ᶠ[𝓝 a] fun x ↦ -ε + s * (x - a) := by
      filter_upwards [hχ_a] with y hy
      dsimp only [η]; rw [hy, Pi.one_apply, mul_one]; field_simp [hε.ne']; ring
    have hη_near_1a : η =ᶠ[𝓝 (1 - a)] 0 := by filter_upwards [hχ_1a] with y hy; simp [η, hy]
    let φ : W22Unit := ofContDiff (hη_smooth.of_le (by simp))
    have hφ0 : valFun φ 0 = 0 := by
      rw [valFun_ofContDiff _ (left_mem_Icc.2 zero_le_one)]; simp [η, hχ_0.eq_of_nhds]
    have hφ1 : valFun φ 1 = 0 := by
      rw [valFun_ofContDiff _ (right_mem_Icc.2 zero_le_one)]; simp [η, hχ_1.eq_of_nhds]
    have hnn := bendingDeriv_nonneg_of_nonpos hθ hmin hφ0 hφ1 fun x hx ↦ by
      rw [valFun_ofContDiff _ hx]; dsimp only [η]
      by_cases hlt : |x - a| < ε / 2
      · have habs : |s * ((x - a) / ε)| ≤ 1 / 2 := by
          rw [abs_mul, hs, one_mul, abs_div, abs_of_pos hε, div_le_iff₀ hε]; linarith
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [(abs_le.1 habs).2]))
          (hχ_nn x)
      · rw [hχ_ge x (not_lt.1 hlt), mul_zero]
    have hd_lin : HasDerivAt (fun x ↦ -ε + s * (x - a)) s a := by
      simpa using (((hasDerivAt_id a).sub_const a).const_mul s).const_add (-ε)
    have hd_zero : deriv (0 : ℝ → ℝ) (1 - a) = 0 := deriv_const (1 - a) (0 : ℝ)
    rw [hibp φ hφ0 hφ1, derivFun_ofContDiff _ ⟨ha.1.le, by linarith [ha.2]⟩,
      derivFun_ofContDiff _ ⟨by linarith [ha.2], by linarith [ha.1]⟩,
      valFun_ofContDiff _ ⟨ha.1.le, by linarith [ha.2]⟩,
      valFun_ofContDiff _ ⟨by linarith [ha.2], by linarith [ha.1]⟩,
      hη_near_a.deriv_eq, hd_lin.deriv, hη_near_1a.deriv_eq, hd_zero,
      show η a = -ε by simpa using hη_near_a.eq_of_nhds,
      show η (1 - a) = 0 from hη_near_1a.eq_of_nhds] at hnn
    dsimp only [D]
    linarith [show 2 * (C₁ * (∫ t in (0 : ℝ)..a, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) - A₂) *
      (s - 0) / (1 + derivFun u a ^ 2) ^ (5 / 4 : ℝ) - 2 * C₁ * (-ε + 0) =
      s * (2 * (C₁ * (∫ t in (0 : ℝ)..a, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) - A₂) /
        (1 + derivFun u a ^ 2) ^ (5 / 4 : ℝ)) + 2 * C₁ * ε by ring]
  have hD_zero : D = 0 := by
    have hD_ge : ∀ s : ℝ, |s| = 1 → 0 ≤ s * D := fun s hs ↦ by
      by_contra hlt; push Not at hlt
      let ε : ℝ := min ε₀ (-(s * D) / (4 * (|C₁| + 1)))
      have hε : 0 < ε := lt_min hε₀ (div_pos (by linarith) (by positivity))
      have h1 := hsign s hs ε hε (min_le_left _ _)
      have h2 : |2 * C₁ * ε| ≤ -(s * D) / 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hε]
        calc 2 * |C₁| * ε ≤ 2 * (|C₁| + 1) * (-(s * D) / (4 * (|C₁| + 1))) := by
              nlinarith [abs_nonneg C₁, min_le_right ε₀ (-(s * D) / (4 * (|C₁| + 1)))]
          _ = -(s * D) / 2 := by field_simp [show (|C₁| + 1 : ℝ) ≠ 0 by positivity]; ring
      linarith [(abs_le.1 h2).2]
    linarith [hD_ge 1 (by norm_num), hD_ge (-1) (by norm_num)]
  refine ⟨?_, ?_⟩
  · dsimp only [D] at hD_zero
    linarith [(div_eq_zero_iff.1 hD_zero).resolve_right (weight_pos u a).ne']
  · have h1 := hsign 1 (by norm_num) ε₀ hε₀ le_rfl
    rw [hD_zero, mul_zero, zero_add] at h1; nlinarith

/-! ### Part 2: Global `C²` / Lipschitz regularity and Remark 3.10 -/

/-- Fundamental theorem of calculus on `[0, 1]` for a continuous function differentiable with
integrable derivative on each of the three open subintervals `(0, a)`, `(a, 1 - a)`, and
`(1 - a, 1)`. -/
theorem piecewise_ftc_three {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) {F F' : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc (0 : ℝ) 1))
    (hF'_int : IntervalIntegrable F' volume 0 1)
    (hd1 : ∀ t ∈ Ioo (0 : ℝ) a, HasDerivAt F (F' t) t)
    (hd2 : ∀ t ∈ Ioo a (1 - a), HasDerivAt F (F' t) t)
    (hd3 : ∀ t ∈ Ioo (1 - a) 1, HasDerivAt F (F' t) t) :
    ∀ x ∈ Icc (0 : ℝ) 1, F x - F 0 = ∫ t in (0 : ℝ)..x, F' t := by
  have ha0 := ha.1; have ha12 := ha.2
  have hsub : ∀ p q, 0 ≤ p → q ≤ 1 → p ≤ q → IntervalIntegrable F' volume p q :=
    fun p q hp hq hpq ↦ hF'_int.mono_set (by
      rw [uIcc_of_le hpq, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hp hq)
  have hseg : ∀ {p q}, 0 ≤ p → q ≤ 1 → p ≤ q → (∀ t ∈ Ioo p q, HasDerivAt F (F' t) t) →
      ∫ t in p..q, F' t = F q - F p := fun hp hq hpq hd ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq (hF_cont.mono (Icc_subset_Icc hp hq))
      hd (hsub _ _ hp hq hpq)
  have h0a := hseg le_rfl (by linarith) ha0.le hd1
  have ha1a := hseg ha0.le (by linarith) (by linarith) hd2
  intro x hx
  by_cases hxa : x ≤ a
  · exact (hseg le_rfl hx.2 hx.1 fun t ht ↦ hd1 t ⟨ht.1, ht.2.trans_le hxa⟩).symm
  · push Not at hxa
    by_cases hx1a : x ≤ 1 - a
    · have hax := hseg ha0.le hx.2 hxa.le fun t ht ↦ hd2 t ⟨ht.1, ht.2.trans_le hx1a⟩
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hsub 0 a le_rfl (by linarith) ha0.le) (hsub a x ha0.le hx.2 hxa.le)]
    · push Not at hx1a
      have h1ax := hseg (by linarith) hx.2 hx1a.le fun t ht ↦ hd3 t ⟨ht.1, ht.2.trans_le hx.2⟩
      linarith [intervalIntegral.integral_add_adjacent_intervals
          (hsub 0 a le_rfl (by linarith) ha0.le)
          (hsub a (1 - a) ha0.le (by linarith) (by linarith)),
        intervalIntegral.integral_add_adjacent_intervals
          (hsub 0 (1 - a) le_rfl (by linarith) (by linarith))
          (hsub (1 - a) x (by linarith) hx.2 hx1a.le)]

private lemma lipschitzOnWith_of_ftc_bounded {f f' : ℝ → ℝ} {M : ℝ}
    (hf'_int : IntervalIntegrable f' volume 0 1)
    (hf'_bnd : ∀ x ∈ Icc (0 : ℝ) 1, ‖f' x‖ ≤ M)
    (hftc : ∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t) :
    LipschitzOnWith (Real.toNNReal (max M 0)) f (Icc (0 : ℝ) 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (le_max_right M 0),
    integral_sub_of_ftc0 hf'_int (fun z hz ↦ by linarith [hftc z hz]) hy hx]
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
    (hf'_bnd t (uIoc_subset_uIcc.trans (uIcc_subset_Icc hy hx) ht)).trans (le_max_left M 0)

private lemma minimizer_two_zeros_package {θ h a : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a}) :
    ∃ C₁ : ℝ, ∃ v v' d2 d3 : ℝ → ℝ, 0 ≤ C₁ ∧
      (∀ x : ℝ, v x =
        if x ≤ a then C₁ * ∫ t in (0 : ℝ)..x, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)
        else if x ≤ 1 - a then C₁ * ∫ t in (0 : ℝ)..a, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)
        else C₁ * ∫ t in (0 : ℝ)..(1 - x), (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (derivFun u) (d2 x) (Icc 0 1) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, deriv2Cont u x = d2 x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, vuCont u x = v x) ∧
      ((deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv2Cont u) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, v x = ∫ t in (0 : ℝ)..x, v' t) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, d2 x = ∫ t in (0 : ℝ)..x, d3 t) ∧
      (∀ x ∈ Ioo (0 : ℝ) a ∪ Ioo a (1 - a) ∪ Ioo (1 - a) 1, HasDerivAt (deriv2Cont u) (d3 x) x) ∧
      (∀ φ : W22Unit, valFun φ 0 = 0 → valFun φ 1 = 0 →
        bendingDeriv u φ = -2 * C₁ * (valFun φ a + valFun φ (1 - a))) ∧
      (AEStronglyMeasurable v' (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖v' x‖ ≤ M) ∧
      (AEStronglyMeasurable d3 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖d3 x‖ ≤ M) := by
  have hsym := hmin.1.1; have ha0 := ha.1; have ha12 := ha.2
  obtain ⟨C₁, A₂, hae1, hae2, hae3⟩ := piecewise_ae_structure hh hmin ha hZ
  have hibp : ∀ φ : W22Unit, valFun φ 0 = 0 → valFun φ 1 = 0 →
      bendingDeriv u φ =
        2 * (C₁ * (∫ t in (0 : ℝ)..a, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) - A₂) *
          (derivFun φ a - derivFun φ (1 - a)) / (1 + derivFun u a ^ 2) ^ (5 / 4 : ℝ) -
        2 * C₁ * (valFun φ a + valFun φ (1 - a)) :=
    fun φ h0 h1 ↦ bendingDeriv_piecewise_ibp (φ := φ) ha hsym h0 h1 hae1 hae2 hae3
  obtain ⟨hA₂, hC1_nn⟩ := bump_continuity_and_nonneg hθ hmin ha hibp
  let w : ℝ → ℝ := fun x ↦ (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)
  let v₁ : ℝ → ℝ := fun x ↦ C₁ * ∫ t in (0 : ℝ)..x, w t
  let v₃ : ℝ → ℝ := fun x ↦ C₁ * ∫ t in (0 : ℝ)..(1 - x), w t
  let v : ℝ → ℝ := fun x ↦ if x ≤ a then v₁ x else if x ≤ 1 - a then v₁ a else v₃ x
  let v' : ℝ → ℝ := fun x ↦ if x < a then C₁ * w x else if x < 1 - a then 0 else -C₁ * w x
  let d2 : ℝ → ℝ := fun x ↦ v x * w x
  let tail : ℝ → ℝ := fun x ↦
    v x * ((5 / 2 : ℝ) * derivFun u x * d2 x * (1 + derivFun u x ^ 2) ^ (1 / 4 : ℝ))
  let d3 : ℝ → ℝ := fun x ↦ v' x * w x + tail x
  have hv1_cont : Continuous v₁ := continuous_iff_continuousAt.2 fun x ↦
    (hasDerivAt_integral_weight u C₁ x).continuousAt
  have hv_cont : Continuous v :=
    continuous_if_le continuous_id continuous_const hv1_cont.continuousOn
      (continuous_if_le continuous_id continuous_const continuousOn_const
        (hv1_cont.comp (continuous_const.sub continuous_id)).continuousOn
        fun x hx ↦ by dsimp only [id] at hx; simp [v₁, hx, sub_sub_cancel]).continuousOn
      fun x hx ↦ by simp [hx, show a ≤ 1 - a by linarith]
  have hd2_cont : Continuous d2 := hv_cont.mul (continuous_weight u)
  have hd2_ae : (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] d2 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hae1,
      (ae_restrict_iff' measurableSet_Ioo).1 hae2, (ae_restrict_iff' measurableSet_Ioo).1 hae3,
      volume.ae_ne a, volume.ae_ne (1 - a)] with x hx1 hx2 hx3 hnea hne1a hxI
    rcases lt_or_gt_of_ne hnea with hlt1 | hgt1
    · simpa [d2, v, v₁, w, hlt1.le] using hx1 ⟨hxI.1, hlt1⟩
    · rcases lt_or_gt_of_ne hne1a with hlt2 | hgt2
      · simpa [d2, v, v₁, w, not_le.2 hgt1, hlt2.le, ← hA₂] using hx2 ⟨hgt1, hlt2⟩
      · simpa [d2, v, v₃, w, not_le.2 hgt1, not_le.2 hgt2] using hx3 ⟨hgt2, hxI.2⟩
  have hhd_du : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (derivFun u) (d2 x) (Icc 0 1) x :=
    fun x hx ↦ ((intervalIntegral.integral_hasDerivAt_right (hd2_cont.intervalIntegrable 0 x)
      (hd2_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hd2_cont.continuousAt).const_add
        (derivFun u 0)).hasDerivWithinAt.congr
      (fun y hy ↦ derivFun_eq_add_integral_of_ae hd2_ae hy)
      (derivFun_eq_add_integral_of_ae hd2_ae hx)
  have hd2_eq : ∀ x ∈ Icc (0 : ℝ) 1, deriv2Cont u x = d2 x := fun x hx ↦ by
    rw [deriv2Cont_def]; exact (hhd_du x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have hvu_eq : ∀ x ∈ Icc (0 : ℝ) 1, vuCont u x = v x := fun x hx ↦ by
    rw [vuCont_def, ← deriv2Cont_def, hd2_eq x hx]
    exact mul_div_cancel_right₀ _ (weight_pos u x).ne'
  have hd2_ae' : (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv2Cont u := by
    filter_upwards [hd2_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, hd2_eq x (Ioo_subset_Icc_self hxI)]
  have hv'_meas : Measurable v' :=
    Measurable.ite measurableSet_Iio (continuous_const.mul (continuous_weight u)).measurable
      (Measurable.ite measurableSet_Iio measurable_const
        (continuous_const.mul (continuous_weight u)).measurable)
  obtain ⟨Mw, hMw⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuous_weight u).continuousOn
  have hv'_bnd : ∀ x ∈ Icc (0 : ℝ) 1, ‖v' x‖ ≤ |C₁| * max Mw 0 := fun x hx ↦ by
    have hwx := (hMw x hx).trans (le_max_left Mw 0)
    dsimp only [v']; split_ifs
    · rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hwx (abs_nonneg C₁)
    · rw [norm_zero]; positivity
    · rw [norm_mul, norm_neg, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hwx (abs_nonneg C₁)
  have hv_d1 : ∀ t ∈ Ioo (0 : ℝ) a, HasDerivAt v (v' t) t := fun t ht ↦ by
    simpa [v', ht.2] using (hasDerivAt_integral_weight u C₁ t).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds ht.2] with s hs; simp [v, v₁, w, (mem_Iio.1 hs).le])
  have hv_d2 : ∀ t ∈ Ioo a (1 - a), HasDerivAt v (v' t) t := fun t ht ↦ by
    simpa [v', not_lt.2 ht.1.le, ht.2] using (hasDerivAt_const t (v₁ a)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; simp [v, not_le.2 hs.1, hs.2.le])
  have hv_d3 : ∀ t ∈ Ioo (1 - a) 1, HasDerivAt v (v' t) t := fun t ht ↦ by
    simpa [v', show ¬ t < a by linarith [ht.1], (show ¬ t < 1 - a by linarith [ht.1])] using
      (hasDerivAt_integral_weight_one_sub hsym C₁
        ⟨by linarith [ht.1], ht.2.le⟩).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds ht.1] with s hs
            simp [v, v₃, w, show ¬ s ≤ a by linarith [mem_Ioi.1 hs],
              (show ¬ s ≤ 1 - a by linarith [mem_Ioi.1 hs])])
  have hv_ftc : ∀ x ∈ Icc (0 : ℝ) 1, v x = ∫ t in (0 : ℝ)..x, v' t := fun x hx ↦ by
    have hv0 : v 0 = 0 := by simp [v, v₁, ha0.le]
    have hftc := piecewise_ftc_three ha hv_cont.continuousOn
      (intervalIntegrable_of_bounded hv'_meas.aestronglyMeasurable hv'_bnd) hv_d1 hv_d2 hv_d3 x hx
    linarith
  have hw_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt w
      ((5 / 2 : ℝ) * derivFun u t * d2 t * (1 + derivFun u t ^ 2) ^ (1 / 4 : ℝ)) t :=
    fun t ht ↦ by
      have hdu := (hhd_du t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have h1 : HasDerivAt (fun s ↦ 1 + derivFun u s ^ 2) (2 * derivFun u t * d2 t) t := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using (hdu.pow 2).const_add 1
      refine (h1.rpow_const (p := (5 / 4 : ℝ)) (Or.inl (one_add_sq_pos _).ne')).congr_deriv ?_
      rw [show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num]; ring
  have hd2_d1 : ∀ t ∈ Ioo (0 : ℝ) a, HasDerivAt d2 (d3 t) t := fun t ht ↦
    (hv_d1 t ht).mul (hw_deriv t ⟨ht.1, by linarith [ht.2]⟩)
  have hd2_d2 : ∀ t ∈ Ioo a (1 - a), HasDerivAt d2 (d3 t) t := fun t ht ↦
    (hv_d2 t ht).mul (hw_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hd2_d3 : ∀ t ∈ Ioo (1 - a) 1, HasDerivAt d2 (d3 t) t := fun t ht ↦
    (hv_d3 t ht).mul (hw_deriv t ⟨by linarith [ht.1], ht.2⟩)
  have htail_cont : Continuous tail :=
    hv_cont.mul (((continuous_const.mul (continuous_derivFun u)).mul hd2_cont).mul
      ((continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const fun _ ↦
        Or.inl (one_add_sq_pos _).ne'))
  have hd3_meas : Measurable d3 :=
    (hv'_meas.mul (continuous_weight u).measurable).add htail_cont.measurable
  obtain ⟨Mt, hMt⟩ := isCompact_Icc.exists_bound_of_continuousOn htail_cont.continuousOn
  have hd3_bnd : ∀ x ∈ Icc (0 : ℝ) 1, ‖d3 x‖ ≤ |C₁| * max Mw 0 * max Mw 0 + max Mt 0 := fun x hx ↦
    (norm_add_le _ _).trans (add_le_add (by
      rw [norm_mul]; exact mul_le_mul (hv'_bnd x hx) ((hMw x hx).trans (le_max_left Mw 0))
        (norm_nonneg _) (by positivity)) ((hMt x hx).trans (le_max_left Mt 0)))
  have hd2_ftc : ∀ x ∈ Icc (0 : ℝ) 1, d2 x = ∫ t in (0 : ℝ)..x, d3 t := fun x hx ↦ by
    have hd2_0 : d2 0 = 0 := by simp [d2, v, v₁, ha0.le]
    have hftc := piecewise_ftc_three ha hd2_cont.continuousOn
      (intervalIntegrable_of_bounded hd3_meas.aestronglyMeasurable hd3_bnd) hd2_d1 hd2_d2 hd2_d3
      x hx
    linarith
  refine ⟨C₁, v, v', d2, d3, hC1_nn, fun _ ↦ rfl, hhd_du, hd2_eq, hvu_eq, hd2_ae', hv_ftc,
    hd2_ftc, fun x hx ↦ ?_, fun φ h0 h1 ↦ ?_, ⟨hv'_meas.aestronglyMeasurable, _, hv'_bnd⟩,
    ⟨hd3_meas.aestronglyMeasurable, _, hd3_bnd⟩⟩
  · have h01 := mem_Ioo_of_union3 ha hx
    have hd : HasDerivAt d2 (d3 x) x := by
      rcases hx with (h | h) | h
      · exact hd2_d1 x h
      · exact hd2_d2 x h
      · exact hd2_d3 x h
    exact hd.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds h01.1 h01.2] with y hy using hd2_eq y (Ioo_subset_Icc_self hy))
  · rw [hibp φ h0 h1, hA₂, sub_self, mul_zero, zero_mul, zero_div, zero_sub]; ring

/-- For a minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`) with two interior zeros `a` and
`1 - a` (`a ∈ (0, 1 / 2)`), `deriv2Cont u` has a bounded measurable derivative `d3` on
`(0, a) ∪ (a, 1 - a) ∪ (1 - a, 1)`. -/
theorem exists_deriv3_of_two_zeros {θ h a : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a}) :
    ∃ d3 : ℝ → ℝ,
      (∀ x ∈ Ioo (0 : ℝ) a ∪ Ioo a (1 - a) ∪ Ioo (1 - a) 1,
        HasDerivAt (deriv2Cont u) (d3 x) x) ∧
      AEStronglyMeasurable d3 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖d3 x‖ ≤ M := by
  obtain ⟨_, _, _, _, d3, _, _, _, _, _, _, _, _, hd2_d3, _, _, hd3⟩ :=
    minimizer_two_zeros_package hθ hh hmin ha hZ
  exact ⟨d3, hd2_d3, hd3⟩

/-- **Remark 3.10 (, ,
`AltCaffarelliElastica.tex`, lines 829–854).**
For a minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`) with `{x ∈ (0, 1) | u(x) = 0} = {a, 1 - a}`
(`a ∈ (0, 1 / 2)`), there exists `C₁ ≥ 0` such that `v_u' / (1 + u'^2)^(5/4)` equals `C₁`, `0`,
and `-C₁` on `(0, a)`, `(a, 1 - a)`, and `(1 - a, 1)` respectively, `v_u` is continuous across `a`
and `1 - a`, and `Dℬ(u)(φ) = -2 C₁ (φ(a) + φ(1 - a))` for all `φ ∈ W^{2,2}(0, 1)` vanishing at
`0` and `1`. -/
theorem exists_const_elastica_piecewise {θ h a : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a}) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      (∀ x ∈ Icc (0 : ℝ) a, vuCont u x =
        C₁ * ∫ t in (0 : ℝ)..x, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) ∧
      (∀ x ∈ Icc a (1 - a), vuCont u x = vuCont u a) ∧
      (∀ x ∈ Icc (1 - a) 1, vuCont u x = vuCont u (1 - x)) ∧
      (∀ x ∈ Ioo (0 : ℝ) a, deriv (vuCont u) x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) = C₁) ∧
      (∀ x ∈ Ioo a (1 - a), deriv (vuCont u) x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) = 0) ∧
      (∀ x ∈ Ioo (1 - a) 1, deriv (vuCont u) x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) = -C₁) ∧
      (∀ φ : W22Unit, valFun φ 0 = 0 → valFun φ 1 = 0 →
        bendingDeriv u φ = -2 * C₁ * (valFun φ a + valFun φ (1 - a))) := by
  obtain ⟨C₁, v, _, _, _, hC1_nn, hv_def, _, _, hvu_eq, _, _, _, _, hDB, _, _⟩ :=
    minimizer_two_zeros_package hθ hh hmin ha hZ
  have h1 : ∀ x ∈ Icc (0 : ℝ) a, vuCont u x =
      C₁ * ∫ t in (0 : ℝ)..x, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ) := fun x hx ↦ by
    rw [hvu_eq x ⟨hx.1, by linarith [hx.2, ha.2]⟩, hv_def x,
      ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]
  have h2 : ∀ x ∈ Icc a (1 - a), vuCont u x = vuCont u a := fun x hx ↦ by
    rw [hvu_eq x ⟨by linarith [hx.1, ha.1], by linarith [hx.2, ha.1]⟩, hv_def x,
      h1 a (right_mem_Icc.2 ha.1.le)]
    split_ifs with hxa hx1a
    · rw [le_antisymm hxa hx.1]
    · rfl
    · exact absurd hx.2 hx1a
  have h3 : ∀ x ∈ Icc (1 - a) 1, vuCont u x = vuCont u (1 - x) := fun x hx ↦ by
    rw [hvu_eq x ⟨by linarith [hx.1, ha.2], hx.2⟩, hv_def x,
      h1 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
    split_ifs with hxa hx1a
    · linarith [ha.2, hx.1]
    · rw [le_antisymm hx1a hx.1, sub_sub_cancel]
    · rfl
  refine ⟨C₁, hC1_nn, h1, h2, h3, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, hDB⟩
  · have hev : vuCont u =ᶠ[𝓝 x]
        fun s ↦ C₁ * ∫ t in (0 : ℝ)..s, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs using h1 s (Ioo_subset_Icc_self hs)
    rw [hev.deriv_eq, (hasDerivAt_integral_weight u C₁ x).deriv]
    exact mul_div_cancel_right₀ C₁ (weight_pos u x).ne'
  · have hev : vuCont u =ᶠ[𝓝 x] fun _ ↦ vuCont u a := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs using h2 s (Ioo_subset_Icc_self hs)
    rw [hev.deriv_eq, deriv_const, zero_div]
  · have hev : vuCont u =ᶠ[𝓝 x]
        fun s ↦ C₁ * ∫ t in (0 : ℝ)..(1 - s), (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
      rw [h3 s (Ioo_subset_Icc_self hs), h1 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    rw [hev.deriv_eq, (hasDerivAt_integral_weight_one_sub hmin.1.1 C₁
      ⟨by linarith [hx.1, ha.2], hx.2.le⟩).deriv]
    exact mul_div_cancel_right₀ (-C₁) (weight_pos u x).ne'

private lemma minimizer_global_regularity_aux {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) :
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (derivFun u) (deriv2Cont u x) (Icc 0 1) x) ∧
    ((deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv2Cont u) ∧
    (∃ v' : ℝ → ℝ, AEStronglyMeasurable v' (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      (∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖v' x‖ ≤ M) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, vuCont u x = vuCont u 0 + ∫ t in (0 : ℝ)..x, v' t) ∧
    (∃ d3 : ℝ → ℝ, AEStronglyMeasurable d3 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      (∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖d3 x‖ ≤ M) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, deriv2Cont u x = deriv2Cont u 0 + ∫ t in (0 : ℝ)..x, d3 t) := by
  rcases zero_set_dichotomy hθ hh hmin with hZ | ⟨a, ha, hZ, _, _⟩
  · have hu := eq_constW22_of_zero_set_empty hθ hh hmin hZ; subst hu
    have hhd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (derivFun (constW22 h)) 0 (Icc 0 1) x :=
      fun x _ ↦ (hasDerivWithinAt_const x (Icc 0 1) (0 : ℝ)).congr
        (fun y _ ↦ derivFun_constW22 h y) (derivFun_constW22 h x)
    have hd2_zero : ∀ x ∈ Icc (0 : ℝ) 1, deriv2Cont (constW22 h) x = 0 := fun x hx ↦ by
      rw [deriv2Cont_def]; exact (hhd x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
    have hvu_zero : ∀ x ∈ Icc (0 : ℝ) 1, vuCont (constW22 h) x = 0 := fun x hx ↦ by
      rw [vuCont_def, ← deriv2Cont_def, hd2_zero x hx, zero_div]
    refine ⟨fun x hx ↦ by rw [hd2_zero x hx]; exact hhd x hx, ?_,
      ⟨0, aestronglyMeasurable_const, ⟨0, fun _ _ ↦ by simp⟩,
        fun x hx ↦ by simp [hvu_zero x hx, hvu_zero 0 (left_mem_Icc.2 zero_le_one)]⟩,
      ⟨0, aestronglyMeasurable_const, ⟨0, fun _ _ ↦ by simp⟩,
        fun x hx ↦ by simp [hd2_zero x hx, hd2_zero 0 (left_mem_Icc.2 zero_le_one)]⟩⟩
    filter_upwards [deriv2Lp_constW22_ae h, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, hd2_zero x (Ioo_subset_Icc_self hxI)]; rfl
  · obtain ⟨_, _, v', _, d3, _, _, hhd, hd2_eq, hvu_eq, hd2_ae, hv_ftc, hd2_ftc, _, _,
      ⟨hv'_meas, Mv, hv'_bnd⟩, ⟨hd3_meas, Md, hd3_bnd⟩⟩ :=
      minimizer_two_zeros_package hθ hh hmin ha hZ
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    refine ⟨fun x hx ↦ by rw [hd2_eq x hx]; exact hhd x hx, hd2_ae,
      ⟨v', hv'_meas, ⟨Mv, hv'_bnd⟩, fun x hx ↦ by
        rw [hvu_eq x hx, hvu_eq 0 h0, hv_ftc x hx, hv_ftc 0 h0,
          intervalIntegral.integral_same, zero_add]⟩,
      ⟨d3, hd3_meas, ⟨Md, hd3_bnd⟩, fun x hx ↦ by
        rw [hd2_eq x hx, hd2_eq 0 h0, hd2_ftc x hx, hd2_ftc 0 h0,
          intervalIntegral.integral_same, zero_add]⟩⟩

/-- For every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`), `derivFun u` is differentiable
within `[0, 1]` everywhere with derivative `deriv2Cont u`. -/
theorem hasDerivWithinAt_derivFun_of_isMinimizer {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) :
    ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (derivFun u) (deriv2Cont u x) (Icc 0 1) x :=
  (minimizer_global_regularity_aux hθ hh hmin).1

/-- For every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`), `deriv2Cont u` is Lipschitz on
`[0, 1]`. -/
theorem lipschitzOnWith_deriv2Cont_of_isMinimizer {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) :
    ∃ K : ℝ≥0, LipschitzOnWith K (deriv2Cont u) (Icc (0 : ℝ) 1) := by
  obtain ⟨_, _, _, ⟨d3, hd3_meas, ⟨_, hd3_bnd⟩, hftc⟩⟩ :=
    minimizer_global_regularity_aux hθ hh hmin
  exact ⟨_, lipschitzOnWith_of_ftc_bounded
    (intervalIntegrable_of_bounded hd3_meas hd3_bnd) hd3_bnd hftc⟩

/-- For every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`), `vuCont u` is Lipschitz on
`[0, 1]`. -/
theorem lipschitzOnWith_vuCont_of_isMinimizer {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) :
    ∃ K : ℝ≥0, LipschitzOnWith K (vuCont u) (Icc (0 : ℝ) 1) := by
  obtain ⟨_, _, ⟨v', hv'_meas, ⟨_, hv'_bnd⟩, hftc⟩, _⟩ :=
    minimizer_global_regularity_aux hθ hh hmin
  exact ⟨_, lipschitzOnWith_of_ftc_bounded
    (intervalIntegrable_of_bounded hv'_meas hv'_bnd) hv'_bnd hftc⟩

/-- For every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`), `deriv2Cont u` is continuous on
`[0, 1]`. -/
theorem continuousOn_deriv2Cont_of_isMinimizer {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) :
    ContinuousOn (deriv2Cont u) (Icc (0 : ℝ) 1) :=
  let ⟨_, hK⟩ := lipschitzOnWith_deriv2Cont_of_isMinimizer hθ hh hmin; hK.continuousOn

/-- For every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`), `vuCont u` is continuous on
`[0, 1]`. -/
theorem continuousOn_vuCont_of_isMinimizer {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) :
    ContinuousOn (vuCont u) (Icc (0 : ℝ) 1) :=
  let ⟨_, hK⟩ := lipschitzOnWith_vuCont_of_isMinimizer hθ hh hmin; hK.continuousOn

/-- For every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`), `deriv2Lp u` agrees a.e. on
`(0, 1)` with `deriv2Cont u`. -/
theorem deriv2Lp_ae_eq_deriv2Cont_of_isMinimizer {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) :
    (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv2Cont u :=
  (minimizer_global_regularity_aux hθ hh hmin).2.1

/-- For every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`), `vuFun u` agrees a.e. on `(0, 1)`
with `vuCont u`. -/
theorem vuFun_ae_eq_vuCont_of_isMinimizer {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) :
    vuFun u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] vuCont u := by
  filter_upwards [deriv2Lp_ae_eq_deriv2Cont_of_isMinimizer hθ hh hmin] with x hx
  rw [vuFun_def, vuCont_def, ← deriv2Cont_def, hx]

/-! ### Part 3: `W^{3,∞}` / `W^{1,∞}` regularity and Lemma 3.5 (Radon measure) -/

private lemma hasWeakLineDerivOn_and_memLp_top_of_ftc {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hf'_int : IntegrableOn f' (Ioo (0 : ℝ) 1) volume)
    (hftc : ∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t) :
    MemLp f ⊤ (volume.restrict omega01) ∧ TauCeti.HasWeakLineDerivOn volume omega01 f f' 1 := by
  have : IsFiniteMeasure (volume.restrict (omega01 : Set ℝ)) := ⟨by simp⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  refine ⟨MemLp.of_bound
    ((hf_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    M₀ ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦
      hM₀ x (Ioo_subset_Icc_self hx))), ?_⟩
  have h0 := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := omega01)
    (v := (1 : ℝ)) (f 0)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hf'_int)
  refine (h0.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add f'))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (hftc t (Ioo_subset_Icc_self ht)).symm

private lemma exists_w1infty_of_ftc {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hf'_meas : AEStronglyMeasurable f' (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf'_bnd : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖f' x‖ ≤ M)
    (hftc : ∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t) :
    ∃ F : TauCeti.Wkp volume omega01 ⊤ 1,
      (TauCeti.Wkp.value 1 F : ℝ → ℝ) =ᵐ[volume.restrict omega01] f := by
  have : IsFiniteMeasure (volume.restrict (omega01 : Set ℝ)) := ⟨by simp⟩
  obtain ⟨M₁, hM₁⟩ := hf'_bnd
  have hf'_memLp : MemLp f' ⊤ (volume.restrict omega01) :=
    MemLp.of_bound hf'_meas M₁ ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun x hx ↦ hM₁ x (Ioo_subset_Icc_self hx)))
  obtain ⟨hf_memLp, hweak⟩ :=
    hasWeakLineDerivOn_and_memLp_top_of_ftc hf_cont (hf'_memLp.integrable le_top) hftc
  exact TauCeti.Wkp.exists_value_one_ae_eq_of_forall_hasWeakLineDerivOn hf_memLp
    (fun v ↦ v • f') (fun v ↦ hf'_memLp.const_smul v)
    (fun v ↦ by simpa [smul_eq_mul] using hweak.smul_direction v)

private lemma exists_wk_succ_infty_of_ftc {k : ℕ} {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (D : TauCeti.Wkp volume omega01 ⊤ k)
    (hD : (TauCeti.Wkp.value k D : ℝ → ℝ) =ᵐ[volume.restrict omega01] f')
    (hf'_int : IntegrableOn f' (Ioo (0 : ℝ) 1) volume)
    (hftc : ∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t) :
    ∃ F : TauCeti.Wkp volume omega01 ⊤ (k + 1),
      (TauCeti.Wkp.value (k + 1) F : ℝ → ℝ) =ᵐ[volume.restrict omega01] f := by
  obtain ⟨hf_memLp, hweak⟩ := hasWeakLineDerivOn_and_memLp_top_of_ftc hf_cont hf'_int hftc
  refine TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn k hf_memLp
    (fun v ↦ v • D) fun v ↦ ?_
  have hv := hweak.smul_direction v; rw [smul_eq_mul, mul_one] at hv
  refine hv.congr_ae_deriv ?_; rw [TauCeti.Wkp.value_smul]
  filter_upwards [Lp.coeFn_smul v (TauCeti.Wkp.value k D), hD] with x hx1 hx2
  rw [hx1]; simp [hx2]

/-- Every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`) belongs to `W^{3,∞}(0, 1)`
(`AltCaffarelliElastica.tex`, Lemma 3.5, ). -/
theorem exists_w3infty_of_isMinimizer {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) :
    ∃ W : TauCeti.Wkp volume omega01 ⊤ 3,
      (TauCeti.Wkp.value 3 W : ℝ → ℝ) =ᵐ[volume.restrict omega01] valFun u := by
  obtain ⟨_, hd2_ae, _, ⟨d3, hd3_meas, hd3_bnd, hd2_ftc⟩⟩ :=
    minimizer_global_regularity_aux hθ hh hmin
  have hd2_cont := continuousOn_deriv2Cont_of_isMinimizer hθ hh hmin
  obtain ⟨D2, hD2⟩ := exists_w1infty_of_ftc hd2_cont hd3_meas hd3_bnd hd2_ftc
  obtain ⟨D1, hD1⟩ := exists_wk_succ_infty_of_ftc (continuous_derivFun u).continuousOn D2 hD2
    (hd2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    fun _ hx ↦ derivFun_eq_add_integral_of_ae hd2_ae hx
  exact exists_wk_succ_infty_of_ftc (continuous_valFun u).continuousOn D1 hD1
    ((continuous_derivFun u).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    fun _ hx ↦ by linarith [integral_derivFun_eq_sub u (left_mem_Icc.2 zero_le_one) hx]

/-- Every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`) satisfies `v_u ∈ W^{1,∞}(0, 1)`
(`AltCaffarelliElastica.tex`, Lemma 3.5, ). -/
theorem exists_vuFun_w1infty_of_isMinimizer {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) :
    ∃ V : TauCeti.Wkp volume omega01 ⊤ 1,
      (TauCeti.Wkp.value 1 V : ℝ → ℝ) =ᵐ[volume.restrict omega01] vuFun u := by
  obtain ⟨_, _, ⟨v', hv'_meas, hv'_bnd, hvu_ftc⟩, _⟩ := minimizer_global_regularity_aux hθ hh hmin
  obtain ⟨V, hV⟩ := exists_w1infty_of_ftc (continuousOn_vuCont_of_isMinimizer hθ hh hmin)
    hv'_meas hv'_bnd hvu_ftc
  exact ⟨V, hV.trans (vuFun_ae_eq_vuCont_of_isMinimizer hθ hh hmin).symm⟩

/-- Finiteness, regularity, support, and integration formula for the symmetric Dirac pair
`c (δ_a + δ_{1 - a})` with `0 ≤ c`. -/
theorem dirac_pair_spec {a c : ℝ} (hc : 0 ≤ c) :
    let μ : Measure ℝ := ENNReal.ofReal c • (Measure.dirac a + Measure.dirac (1 - a))
    IsFiniteMeasure μ ∧ μ.Regular ∧ μ ({a, 1 - a}ᶜ) = 0 ∧
      ∀ f : ℝ → ℝ, ∫ x in ({a, 1 - a} : Set ℝ), f x ∂μ = c * (f a + f (1 - a)) := by
  intro μ
  have hfin : IsFiniteMeasure μ := ⟨by dsimp only [μ]; simp⟩
  have hsupp : μ ({a, 1 - a}ᶜ) = 0 := by simp [μ]
  refine ⟨hfin, Measure.Regular.smul ENNReal.ofReal_ne_top, hsupp, fun f ↦ ?_⟩
  rw [Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hsupp)]
  dsimp only [μ]
  rw [MeasureTheory.integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hc, smul_eq_mul]

/-- **Lemma 3.5 (, , `AltCaffarelliElastica.tex`,
lines 590–649).**
For every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`), there exists a finite Radon measure
`μ` supported on `{x ∈ (0, 1) | u(x) = 0}` such that `Dℬ(u)(φ) = -∫_{{u=0}} φ dμ` for all
`φ ∈ W^{2,2}(0, 1)` vanishing at `0` and `1`; moreover `u ∈ W^{3,∞}(0, 1)` and
`v_u ∈ W^{1,∞}(0, 1)`. -/
theorem exists_radonMeasure_and_regularity {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) :
    ∃ μ : Measure ℝ,
      IsFiniteMeasure μ ∧
      μ.Regular ∧
      μ ({x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}ᶜ) = 0 ∧
      (∀ φ : W22Unit, valFun φ 0 = 0 → valFun φ 1 = 0 →
        bendingDeriv u φ = - ∫ x in {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}, valFun φ x ∂μ) ∧
      (∃ W : TauCeti.Wkp volume omega01 ⊤ 3,
        (TauCeti.Wkp.value 3 W : ℝ → ℝ) =ᵐ[volume.restrict omega01] valFun u) ∧
      (∃ V : TauCeti.Wkp volume omega01 ⊤ 1,
        (TauCeti.Wkp.value 1 V : ℝ → ℝ) =ᵐ[volume.restrict omega01] vuFun u) := by
  have hW := exists_w3infty_of_isMinimizer hθ hh hmin
  have hV := exists_vuFun_w1infty_of_isMinimizer hθ hh hmin
  rcases zero_set_dichotomy hθ hh hmin with hZ | ⟨a, ha, hZ, _, _⟩
  · have hu := eq_constW22_of_zero_set_empty hθ hh hmin hZ
    refine ⟨0, inferInstance, inferInstance, by simp, fun φ _ _ ↦ ?_, hW, hV⟩
    rw [hZ, hu, bendingDeriv_def, setIntegral_empty, neg_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [deriv2Lp_constW22_ae h] with x hx
    change 2 * deriv2Lp (constW22 h) x * deriv2Lp φ x / _ - _ = 0; rw [hx]; simp
  · obtain ⟨C₁, hC1_nn, _, _, _, _, _, _, hDB⟩ := exists_const_elastica_piecewise hθ hh hmin ha hZ
    obtain ⟨hfin, hreg, hsupp, hint⟩ := dirac_pair_spec (a := a) (c := 2 * C₁) (by linarith)
    exact ⟨_, hfin, hreg, hZ ▸ hsupp, fun φ h0 h1 ↦ by rw [hDB φ h0 h1, hZ, hint]; ring, hW, hV⟩

/-- Uniqueness of the finite measure `μ` supported on `{x ∈ (0, 1) | u(x) = 0}` satisfying
`Dℬ(u)(φ) = -∫_{{u=0}} φ dμ` for all `φ ∈ W^{2,2}(0, 1)` vanishing at `0` and `1`. -/
theorem radonMeasure_unique {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h) {u : W22Unit}
    (hmin : IsMinimizer θ h u) {μ₁ μ₂ : Measure ℝ}
    (hfin₁ : IsFiniteMeasure μ₁) (hfin₂ : IsFiniteMeasure μ₂)
    (hsupp₁ : μ₁ ({x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}ᶜ) = 0)
    (hsupp₂ : μ₂ ({x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}ᶜ) = 0)
    (heq₁ : ∀ φ : W22Unit, valFun φ 0 = 0 → valFun φ 1 = 0 →
      bendingDeriv u φ = - ∫ x in {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}, valFun φ x ∂μ₁)
    (heq₂ : ∀ φ : W22Unit, valFun φ 0 = 0 → valFun φ 1 = 0 →
      bendingDeriv u φ = - ∫ x in {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}, valFun φ x ∂μ₂) :
    μ₁ = μ₂ := by
  rcases zero_set_dichotomy hθ hh hmin with hZ | ⟨a, ha, hZ, _, _⟩
  · rw [hZ, compl_empty] at hsupp₁ hsupp₂
    rw [Measure.measure_univ_eq_zero.1 hsupp₁, Measure.measure_univ_eq_zero.1 hsupp₂]
  · have hdecomp : ∀ (ν : Measure ℝ), ν ({a, 1 - a}ᶜ) = 0 →
        ν = ν {a} • Measure.dirac a + ν {1 - a} • Measure.dirac (1 - a) := fun ν hν_supp ↦ by
      ext s hs
      have h1 : ν s = ν (s ∩ {a, 1 - a}) := by
        rw [← measure_inter_add_sdiff s (show MeasurableSet ({a, 1 - a} : Set ℝ) by simp),
          measure_mono_null (Set.sdiff_subset_compl _ _) hν_supp, add_zero]
      have hdisj : Disjoint (s ∩ {a}) (s ∩ {1 - a}) :=
        Set.disjoint_left.2 fun _ hx1 hx2 ↦
          (show a ≠ 1 - a by linarith [ha.2]) (hx1.2.symm.trans hx2.2)
      have hunion : s ∩ ({a, 1 - a} : Set ℝ) = (s ∩ {a}) ∪ (s ∩ {1 - a}) := by
        ext; simp [and_or_left]
      rw [h1, hunion, measure_union hdisj (hs.inter (measurableSet_singleton _))]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hs]
      have hsing : ∀ p : ℝ, ν (s ∩ {p}) = ν {p} * s.indicator 1 p := fun p ↦ by
        by_cases hp : p ∈ s
        · rw [Set.indicator_of_mem hp, Pi.one_apply, mul_one,
            Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hp)]
        · rw [Set.indicator_of_notMem hp, mul_zero,
            Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_singleton_right.2 hp), measure_empty]
      rw [hsing a, hsing (1 - a)]
    rw [hZ] at hsupp₁ hsupp₂ heq₁ heq₂
    have hν_int : ∀ (ν : Measure ℝ), IsFiniteMeasure ν → ν ({a, 1 - a}ᶜ) = 0 →
        ∀ f : ℝ → ℝ, ∫ x in ({a, 1 - a} : Set ℝ), f x ∂ν =
          (ν {a}).toReal * f a + (ν {1 - a}).toReal * f (1 - a) := fun ν _ hν_supp f ↦ by
      conv_lhs =>
        rw [Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hν_supp), hdecomp ν hν_supp]
      rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (measure_ne_top ν _))
        ((integrable_dirac eNorm_lt_top).smul_measure (measure_ne_top ν _)),
        MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
        integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    obtain ⟨η, hη_smooth, _, _, hη_a, _, _, hη_0, hη_1, hη_1a⟩ :=
      exists_local_bump_at_a ha (lt_min (half_pos ha.1) (by linarith [ha.2])) le_rfl
    let φ₁ : W22Unit := ofContDiff (hη_smooth.of_le (by simp))
    have hφ₁0 : valFun φ₁ 0 = 0 := by
      rw [valFun_ofContDiff _ (left_mem_Icc.2 zero_le_one), hη_0.eq_of_nhds]; rfl
    have hφ₁1 : valFun φ₁ 1 = 0 := by
      rw [valFun_ofContDiff _ (right_mem_Icc.2 zero_le_one), hη_1.eq_of_nhds]; rfl
    have hφ₁a : valFun φ₁ a = 1 := by
      rw [valFun_ofContDiff _ ⟨ha.1.le, by linarith [ha.2]⟩, hη_a.eq_of_nhds]; rfl
    have hφ₁1a : valFun φ₁ (1 - a) = 0 := by
      rw [valFun_ofContDiff _ ⟨by linarith [ha.2], by linarith [ha.1]⟩, hη_1a.eq_of_nhds]; rfl
    have hma : (μ₁ {a}).toReal = (μ₂ {a}).toReal := by
      have h1 := heq₁ φ₁ hφ₁0 hφ₁1; have h2 := heq₂ φ₁ hφ₁0 hφ₁1
      rw [hν_int μ₁ hfin₁ hsupp₁, hφ₁a, hφ₁1a] at h1
      rw [hν_int μ₂ hfin₂ hsupp₂, hφ₁a, hφ₁1a] at h2; linarith
    have hm1a : (μ₁ {1 - a}).toReal = (μ₂ {1 - a}).toReal := by
      have h0 : valFun (reflectW22 φ₁) 0 = 0 := by rw [valFun_reflectW22, sub_zero, hφ₁1]
      have h1' : valFun (reflectW22 φ₁) 1 = 0 := by rw [valFun_reflectW22, sub_self, hφ₁0]
      have h1 := heq₁ _ h0 h1'; have h2 := heq₂ _ h0 h1'
      rw [hν_int μ₁ hfin₁ hsupp₁, valFun_reflectW22, valFun_reflectW22,
        sub_sub_cancel, hφ₁a, hφ₁1a] at h1
      rw [hν_int μ₂ hfin₂ hsupp₂, valFun_reflectW22, valFun_reflectW22,
        sub_sub_cancel, hφ₁a, hφ₁1a] at h2
      linarith
    rw [hdecomp μ₁ hsupp₁, hdecomp μ₂ hsupp₂,
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).1 hma,
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).1 hm1a]

end Papers.arxiv_2610_34447
