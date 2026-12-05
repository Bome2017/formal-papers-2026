module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Frechet
public import Papers.arxiv_2610_29564.PointProcessApproximation
public import Papers.arxiv_2610_29564.PointProcessXi

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Degree-Profile Pushforward and Extreme Atoms of the Limiting Point Process

This module constructs the asymptotic degree-profile function $h(x) = \mathbb{E}[\min(x W, 1)]$ and
its vaguely continuous pushforward $\mu \mapsto \mu[h]$ on point measures, and analyzes the extreme
atom order statistics $Z_{(u)}$ together with their vague continuity at simple infinite point
measures and the modified Fréchet law of $Z_{(1)}$ under standard Lean axioms.

## Main declarations

- **Asymptotic degree profile $h$ and continuous vague pushforward $\mu \mapsto \mu[h]$**:
  `Papers.arxiv_2610_29564.degreeProfile`, `Papers.arxiv_2610_29564.degreeProfileInv`,
  `Papers.arxiv_2610_29564.integral_min_mul_paretoMeasure_eq_degreeProfile`,
  `Papers.arxiv_2610_29564.degreeProfileMap`, `Papers.arxiv_2610_29564.pushDegreeProfile`,
  `Papers.arxiv_2610_29564.continuous_pushDegreeProfile`.
- **Extreme atoms $Z_{(u)}$ and modified Fréchet law of $Z_{(1)}$**:
  `Papers.arxiv_2610_29564.kthLargestAtom`, `Papers.arxiv_2610_29564.kthLargestAtomCont`,
  `Papers.arxiv_2610_29564.continuousAt_kthLargestAtomCont_of_simple_infinite`,
  `Papers.arxiv_2610_29564.ae_continuousAt_kthLargestAtomCont`,
  `Papers.arxiv_2610_29564.ae_kthLargestAtom_strictAnti`,
  `Papers.arxiv_2610_29564.hasLaw_kthLargestAtom_one`,
  `Papers.arxiv_2610_29564.measureReal_kthLargestAtom_one_le`,
  `Papers.arxiv_2610_29564.measureReal_degreeProfile_kthLargestAtom_one_le`,
  `Papers.arxiv_2610_29564.measureReal_degreeProfile_kthLargestAtom_one_eq_one`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Section 1.2.3 (Definition 1.7 `\label{h}`, Remark 1.8 `\label{oss:max_degree}`, Theorem 1.9
  `\label{thm:maxdegree}`, lines 783–817): `degreeProfile`, `degreeProfileInv`,
  `integral_min_mul_paretoMeasure_eq_degreeProfile`, `pushDegreeProfile`,
  `continuous_pushDegreeProfile`, `hasLaw_kthLargestAtom_one`,
  `measureReal_degreeProfile_kthLargestAtom_one_le`,
  `measureReal_degreeProfile_kthLargestAtom_one_eq_one`.
- Section 6 (lines 1846, 1928): `kthLargestAtom`, `kthLargestAtomCont`,
  `continuousAt_kthLargestAtomCont_of_simple_infinite`, `ae_continuousAt_kthLargestAtomCont`,
  `ae_kthLargestAtom_strictAnti`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Measure ProbabilityTheory Real Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

namespace Papers.arxiv_2610_29564

/-! ### 4. Asymptotic degree profile `h` and continuous vague pushforward `μ ↦ μ[h]` -/

/-- Asymptotic degree-profile function `h(x) = E[min(x W, 1)]` (`W ∼ Pareto(1, α)`) from
Definition 1.7, defined on `ℝ` and equal to `(x^α - α x) / (1 - α)` on `(0, 1)` and
`1` on `[1, ∞)` when `0 < α < 1`. -/
def degreeProfile (α x : ℝ) : ℝ :=
  if 0 < α ∧ α < 1 then
    if x ≤ 0 then 0
    else if x < 1 then (x ^ α - α * x) / (1 - α)
    else 1
  else 0

theorem degreeProfile_def (α x : ℝ) :
    degreeProfile α x =
      if 0 < α ∧ α < 1 then
        if x ≤ 0 then 0
        else if x < 1 then (x ^ α - α * x) / (1 - α)
        else 1
      else 0 := rfl

theorem degreeProfile_of_mem_Ioo {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    degreeProfile α x = (x ^ α - α * x) / (1 - α) := by
  simp [degreeProfile, hα0, hα1, not_le.mpr hx0, hx1]

theorem degreeProfile_of_ge_one {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 1 ≤ x) :
    degreeProfile α x = 1 := by
  simp [degreeProfile, hα0, hα1, show ¬ x ≤ 0 by linarith, not_lt.mpr hx]

/-- Exact Pareto integral representation `E[min(x W, 1)] = degreeProfile α x` from Definition
1.7. -/
theorem integral_min_mul_paretoMeasure_eq_degreeProfile {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 < x) :
    (∫ w, min (x * w) 1 ∂ProbabilityTheory.paretoMeasure 1 α) = degreeProfile α x := by
  rw [TauCeti.Probability.integral_paretoMeasure_eq zero_le_one hα0.le]
  simp only [smul_eq_mul]
  have hsupp : ∀ w ∉ Set.Ici (1 : ℝ), ProbabilityTheory.paretoPDFReal 1 α w * min (x * w) 1 = 0 :=
    fun w hw ↦ by simp [ProbabilityTheory.paretoPDFReal, show ¬ 1 ≤ w from hw]
  have hIoi_eq : volume.restrict (Set.Ioi (1 : ℝ)) = volume.restrict (Set.Ici (1 : ℝ)) :=
    Measure.restrict_congr_set Ioi_ae_eq_Ici
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, ← hIoi_eq]
  rcases lt_or_ge x 1 with hx1 | hx1
  · rw [degreeProfile_of_mem_Ioo hα0 hα1 hx hx1]
    have hlt_inv : 1 < x⁻¹ := (one_lt_inv₀ hx).mpr hx1
    have hsplit : Set.Ioi (1 : ℝ) = Set.Ioc 1 x⁻¹ ∪ Set.Ioi x⁻¹ :=
      (Ioc_union_Ioi_eq_Ioi hlt_inv.le).symm
    have hi1 : IntegrableOn (fun w : ℝ ↦ (α * x) * w ^ (-α)) (Set.Ioc 1 x⁻¹) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := x⁻¹) (by linarith)).const_mul
        (α * x)).1
    have hi1' : IntegrableOn (fun w : ℝ ↦ ProbabilityTheory.paretoPDFReal 1 α w * min (x * w) 1)
        (Set.Ioc 1 x⁻¹) := hi1.congr_fun (fun w ⟨hw1, hw_le⟩ ↦ by
      have hxw : x * w ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hw_le hx.le; rwa [mul_inv_cancel₀ hx.ne'] at this
      have hw0 : 0 < w := one_pos.trans hw1
      dsimp only
      simp only [ProbabilityTheory.paretoPDFReal, hw1.le, ite_true, one_rpow, mul_one,
        min_eq_left hxw]
      calc (α * x) * w ^ (-α) = (α * x) * (w ^ (-(α + 1)) * w ^ (1 : ℝ)) := by
            rw [← rpow_add hw0]; congr 2; ring
        _ = α * w ^ (-(α + 1)) * (x * w) := by rw [rpow_one]; ring) measurableSet_Ioc
    have hi2 : IntegrableOn (fun w : ℝ ↦ α * w ^ (-(α + 1))) (Set.Ioi x⁻¹) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (inv_pos.mpr hx)).const_mul _
    have hi2' : IntegrableOn (fun w : ℝ ↦ ProbabilityTheory.paretoPDFReal 1 α w * min (x * w) 1)
        (Set.Ioi x⁻¹) := hi2.congr_fun (fun w (hw_gt : x⁻¹ < w) ↦ by
      have hw1 : 1 ≤ w := hlt_inv.le.trans hw_gt.le
      have hxw : 1 ≤ x * w := by
        have := mul_le_mul_of_nonneg_left hw_gt.le hx.le; rwa [mul_inv_cancel₀ hx.ne'] at this
      dsimp only; simp [ProbabilityTheory.paretoPDFReal, hw1, min_eq_right hxw]) measurableSet_Ioi
    rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi1' hi2',
      setIntegral_congr_fun measurableSet_Ioc (fun w ⟨hw1, hw_le⟩ ↦ by
        have hxw : x * w ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hw_le hx.le; rwa [mul_inv_cancel₀ hx.ne'] at this
        have hw0 : 0 < w := one_pos.trans hw1
        change ProbabilityTheory.paretoPDFReal 1 α w * min (x * w) 1 = (α * x) * w ^ (-α)
        simp only [ProbabilityTheory.paretoPDFReal, hw1.le, ite_true, one_rpow, mul_one,
          min_eq_left hxw]
        calc α * w ^ (-(α + 1)) * (x * w) = (α * x) * (w ^ (-(α + 1)) * w ^ (1 : ℝ)) := by
              rw [rpow_one]; ring
          _ = (α * x) * w ^ (-α) := by rw [← rpow_add hw0]; congr 2; ring),
      setIntegral_congr_fun measurableSet_Ioi (fun w (hw_gt : x⁻¹ < w) ↦ by
        have hw1 : 1 ≤ w := hlt_inv.le.trans hw_gt.le
        have hxw : 1 ≤ x * w := by
          have := mul_le_mul_of_nonneg_left hw_gt.le hx.le; rwa [mul_inv_cancel₀ hx.ne'] at this
        change ProbabilityTheory.paretoPDFReal 1 α w * min (x * w) 1 = α * w ^ (-(α + 1))
        simp [ProbabilityTheory.paretoPDFReal, hw1, min_eq_right hxw]),
      ← intervalIntegral.integral_of_le hlt_inv.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), one_rpow, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) (inv_pos.mpr hx)]
    have hx1' : x⁻¹ ^ (-α + 1) = x ^ (α - 1) := by
      rw [inv_rpow hx.le, ← rpow_neg hx.le]; congr 1; ring
    have hx2' : x⁻¹ ^ (-(α + 1) + 1) = x ^ α := by
      rw [inv_rpow hx.le, ← rpow_neg hx.le]; congr 1; ring
    have hxa : x * x ^ (α - 1) = x ^ α := by
      calc x * x ^ (α - 1) = x ^ (1 : ℝ) * x ^ (α - 1) := by rw [rpow_one]
        _ = x ^ (1 + (α - 1)) := by rw [← rpow_add hx]
        _ = x ^ α := by congr 1; ring
    rw [hx1', hx2', show α * x * ((x ^ (α - 1) - 1) / (-α + 1)) =
      (α * (x * x ^ (α - 1)) - α * x) / (1 - α) by ring, hxa]
    have hne1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
    have hne2 : -(α + 1) + 1 ≠ 0 := by linarith
    field_simp [hne1, hne2]; ring
  · rw [degreeProfile_of_ge_one hα0 hα1 hx1]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun w (hw1 : 1 < w) ↦ by
      have hxw : 1 ≤ x * w := by nlinarith
      change ProbabilityTheory.paretoPDFReal 1 α w * min (x * w) 1 = α * w ^ (-(α + 1))
      simp [ProbabilityTheory.paretoPDFReal, hw1.le, min_eq_right hxw]),
      integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, one_rpow]
    have hne : -(α + 1) + 1 ≠ 0 := by linarith
    field_simp [hne]; ring

@[fun_prop]
theorem continuous_degreeProfile {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Continuous (degreeProfile α) := by
  let f_mid : ℝ → ℝ := fun x ↦ ((max 0 x) ^ α - α * x) / (1 - α)
  have hf_mid_cont : Continuous f_mid :=
    ((continuous_const.max continuous_id).rpow_const (fun _ ↦ Or.inr hα0.le) |>.sub
      (continuous_const.mul continuous_id)).div_const _
  let g1 : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else f_mid x
  have hg1_cont : Continuous g1 := by
    refine continuous_if_le continuous_id continuous_const continuousOn_const
      hf_mid_cont.continuousOn fun x hx ↦ ?_
    subst hx; simp [f_mid, zero_rpow hα0.ne']
  let g2 : ℝ → ℝ := fun x ↦ if x ≤ 1 then g1 x else 1
  have hg2_cont : Continuous g2 := by
    refine continuous_if_le continuous_id continuous_const hg1_cont.continuousOn
      continuousOn_const fun x hx ↦ ?_
    subst hx
    simp only [g1, f_mid, show ¬ (1 : ℝ) ≤ 0 by norm_num, ite_false, max_eq_right zero_le_one,
      one_rpow, mul_one]
    field_simp [sub_ne_zero.mpr hα1.ne']
  have heq : degreeProfile α = g2 := by
    ext x; dsimp only [degreeProfile, g2, g1, f_mid]; rw [ite_eq_left ⟨hα0, hα1⟩]
    by_cases hx0 : x ≤ 0
    · simp [hx0, show x ≤ 1 by linarith]
    · by_cases hx1 : x < 1
      · simp [hx0, hx1, hx1.le, max_eq_right (not_le.mp hx0).le]
      · rcases eq_or_lt_of_le (not_lt.mp hx1) with rfl | hgt
        · simp [hx0]; field_simp [sub_ne_zero.mpr hα1.ne']
        · simp [hx0, not_lt.mpr hgt.le, not_le.mpr hgt]
  rwa [heq]

theorem strictMonoOn_degreeProfile_Icc {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMonoOn (degreeProfile α) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuous_degreeProfile hα0 hα1).continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hd : HasDerivAt (degreeProfile α) ((α * x ^ (α - 1) - α) / (1 - α)) x := by
    have hd_raw : HasDerivAt (fun t : ℝ ↦ (t ^ α - α * t) / (1 - α))
        ((α * x ^ (α - 1) - α) / (1 - α)) x := by
      have h1 := ((hasDerivAt_rpow_const (p := α) (Or.inl hx.1.ne')).sub
        ((hasDerivAt_id x).const_mul α)).div_const (1 - α)
      simpa using h1
    refine hd_raw.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact degreeProfile_of_mem_Ioo hα0 hα1 ht.1 ht.2
  rw [hd.deriv]
  refine div_pos ?_ (sub_pos.mpr hα1)
  have hpow_gt1 : 1 < x ^ (α - 1) := by
    have hinv : 1 < x⁻¹ := (one_lt_inv₀ hx.1).mpr hx.2
    have := rpow_lt_rpow (by norm_num) hinv (sub_pos.mpr hα1)
    rw [one_rpow, inv_rpow hx.1.le, ← rpow_neg hx.1.le, show -(1 - α) = α - 1 by ring] at this
    exact this
  nlinarith

theorem monotone_degreeProfile {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Monotone (degreeProfile α) := by
  intro x y hxy
  rcases le_or_gt x 0 with hx0 | hx0
  · have hx_val : degreeProfile α x = 0 := by simp [degreeProfile, hα0, hα1, hx0]
    rw [hx_val]
    rcases le_or_gt y 0 with hy0 | hy0
    · simp [degreeProfile, hα0, hα1, hy0]
    · rcases le_or_gt y 1 with hy1 | hy1
      · have h0 : degreeProfile α 0 = 0 := by simp [degreeProfile, hα0, hα1]
        rw [← h0]
        exact (strictMonoOn_degreeProfile_Icc hα0 hα1).monotoneOn ⟨le_rfl, zero_le_one⟩
          ⟨hy0.le, hy1⟩ hy0.le
      · rw [degreeProfile_of_ge_one hα0 hα1 hy1.le]; exact zero_le_one
  · rcases le_or_gt y 1 with hy1 | hy1
    · exact (strictMonoOn_degreeProfile_Icc hα0 hα1).monotoneOn
        ⟨hx0.le, hxy.trans hy1⟩ ⟨hx0.le.trans hxy, hy1⟩ hxy
    · rw [degreeProfile_of_ge_one hα0 hα1 hy1.le]
      rcases le_or_gt x 1 with hx1 | hx1
      · have h1 : degreeProfile α 1 = 1 := degreeProfile_of_ge_one hα0 hα1 le_rfl
        rw [← h1]
        exact (strictMonoOn_degreeProfile_Icc hα0 hα1).monotoneOn ⟨hx0.le, hx1⟩
          ⟨zero_le_one, le_rfl⟩ hx1
      · rw [degreeProfile_of_ge_one hα0 hα1 hx1.le]

theorem degreeProfile_mem_Ioo {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < degreeProfile α x ∧ degreeProfile α x < 1 := by
  have h0 : degreeProfile α 0 = 0 := by simp [degreeProfile, hα0, hα1]
  have h1 : degreeProfile α 1 = 1 := degreeProfile_of_ge_one hα0 hα1 le_rfl
  exact ⟨h0 ▸ strictMonoOn_degreeProfile_Icc hα0 hα1 ⟨le_rfl, zero_le_one⟩ ⟨hx0.le, hx1.le⟩ hx0,
    h1 ▸ strictMonoOn_degreeProfile_Icc hα0 hα1 ⟨hx0.le, hx1.le⟩ ⟨zero_le_one, le_rfl⟩ hx1⟩

theorem degreeProfile_pos_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    0 < degreeProfile α x := by
  rcases lt_or_ge x 1 with hx1 | hx1
  · exact (degreeProfile_mem_Ioo hα0 hα1 hx hx1).1
  · rw [degreeProfile_of_ge_one hα0 hα1 hx1]; exact one_pos

theorem degreeProfile_le_one (α x : ℝ) : degreeProfile α x ≤ 1 := by
  by_cases hα : 0 < α ∧ α < 1
  · rcases le_or_gt x 0 with hx0 | hx0
    · simp [degreeProfile, hα.1, hα.2, hx0]
    · rcases lt_or_ge x 1 with hx1 | hx1
      · exact (degreeProfile_mem_Ioo hα.1 hα.2 hx0 hx1).2.le
      · rw [degreeProfile_of_ge_one hα.1 hα.2 hx1]
  · simp [degreeProfile, hα]

/-- Canonical order-isomorphism of `degreeProfile α` between `[0, 1]` and `[0, 1]` for
`0 < α < 1`. -/
def degreeProfileOrderIso {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1 := by
  refine StrictMono.orderIsoOfSurjective
    (fun x : Set.Icc (0 : ℝ) 1 ↦ ⟨degreeProfile α x.1, ?_, degreeProfile_le_one α x.1⟩)
    (fun x y hxy ↦ strictMonoOn_degreeProfile_Icc hα0 hα1 x.2 y.2 hxy) ?_
  · have h0 : degreeProfile α 0 = 0 := by simp [degreeProfile, hα0, hα1]
    exact h0.symm.trans_le (monotone_degreeProfile hα0 hα1 x.2.1)
  · rintro ⟨y, hy0, hy1⟩
    have h0 : degreeProfile α 0 = 0 := by simp [degreeProfile, hα0, hα1]
    have h1 : degreeProfile α 1 = 1 := degreeProfile_of_ge_one hα0 hα1 le_rfl
    have hmem : y ∈ Set.Icc (degreeProfile α 0) (degreeProfile α 1) := by
      rw [h0, h1]; exact ⟨hy0, hy1⟩
    obtain ⟨x, hxIcc, hxy⟩ := intermediate_value_Icc zero_le_one
      (continuous_degreeProfile hα0 hα1).continuousOn hmem
    exact ⟨⟨x, hxIcc⟩, Subtype.ext hxy⟩

/-- Inverse `h⁻¹ : ℝ → ℝ` of `degreeProfile α` on `[0, 1]` (used in Remark 1.8
`\label{oss:max_degree}`), clamped to `0` below `0` and `1` above `1`. -/
def degreeProfileInv (α y : ℝ) : ℝ :=
  if h : 0 < α ∧ α < 1 then
    if hy0 : y ≤ 0 then 0
    else if hy1 : y ≤ 1 then
      ((degreeProfileOrderIso h.1 h.2).symm ⟨y, (not_le.mp hy0).le, hy1⟩).1
    else 1
  else 0

theorem degreeProfileInv_def (α y : ℝ) :
    degreeProfileInv α y =
      if h : 0 < α ∧ α < 1 then
        if hy0 : y ≤ 0 then 0
        else if hy1 : y ≤ 1 then
          ((degreeProfileOrderIso h.1 h.2).symm ⟨y, (not_le.mp hy0).le, hy1⟩).1
        else 1
      else 0 := rfl

@[simp]
theorem degreeProfile_degreeProfileInv {α y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    degreeProfile α (degreeProfileInv α y) = y := by
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp [degreeProfileInv, degreeProfile, hα0, hα1]
  · have hh : 0 < α ∧ α < 1 := ⟨hα0, hα1⟩
    simp only [degreeProfileInv, dite_eq_left hh, dite_eq_right (not_le.mpr hy_pos),
      dite_eq_left hy1]
    exact congrArg Subtype.val ((degreeProfileOrderIso hα0 hα1).apply_symm_apply
      ⟨y, hy_pos.le, hy1⟩)

@[simp]
theorem degreeProfileInv_degreeProfile {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    degreeProfileInv α (degreeProfile α x) = x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [degreeProfileInv, degreeProfile, hα0, hα1]
  · have hh : 0 < α ∧ α < 1 := ⟨hα0, hα1⟩
    have hy_pos : 0 < degreeProfile α x := degreeProfile_pos_of_pos hα0 hα1 hx_pos
    have hy_le1 : degreeProfile α x ≤ 1 := degreeProfile_le_one α x
    simp only [degreeProfileInv, dite_eq_left hh, dite_eq_right (not_le.mpr hy_pos),
      dite_eq_left hy_le1]
    exact congrArg Subtype.val ((degreeProfileOrderIso hα0 hα1).symm_apply_apply ⟨x, hx0, hx1⟩)

theorem degreeProfile_le_iff_le_degreeProfileInv {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 ≤ x) (hy0 : 0 < y) (hy1 : y < 1) :
    degreeProfile α x ≤ y ↔ x ≤ degreeProfileInv α y := by
  have hh : 0 < α ∧ α < 1 := ⟨hα0, hα1⟩
  have hinv_mem : 0 ≤ degreeProfileInv α y ∧ degreeProfileInv α y ≤ 1 := by
    simp only [degreeProfileInv, dite_eq_left hh, dite_eq_right (not_le.mpr hy0),
      dite_eq_left hy1.le]
    exact ((degreeProfileOrderIso hα0 hα1).symm ⟨y, hy0.le, hy1.le⟩).2
  constructor
  · intro hle
    have hx_lt1 : x < 1 := by
      by_contra hge1
      rw [degreeProfile_of_ge_one hα0 hα1 (not_lt.mp hge1)] at hle
      linarith
    rw [← degreeProfile_degreeProfileInv hα0 hα1 hy0.le hy1.le] at hle
    exact (strictMonoOn_degreeProfile_Icc hα0 hα1).le_iff_le ⟨hx, hx_lt1.le⟩
      ⟨hinv_mem.1, hinv_mem.2⟩ |>.mp hle
  · intro hle
    calc degreeProfile α x ≤ degreeProfile α (degreeProfileInv α y) :=
          monotone_degreeProfile hα0 hα1 hle
      _ = y := degreeProfile_degreeProfileInv hα0 hα1 hy0.le hy1.le

/-- Continuous proper map `h : PosENNReal → UnitIoc` sending `⊤` to `1` and `z < ⊤` to
`degreeProfile α z.toReal` (for `0 < α < 1`; constant `1` otherwise). -/
def degreeProfileMap (α : ℝ) (z : PosENNReal) : UnitIoc :=
  if h : 0 < α ∧ α < 1 then
    if hz : z = ⟨⊤, ENNReal.zero_lt_top⟩ then ⟨1, one_pos, le_rfl⟩
    else ⟨degreeProfile α z.1.toReal,
      degreeProfile_pos_of_pos h.1 h.2 (ENNReal.toReal_pos z.2.ne' fun ht ↦ hz (Subtype.ext ht)),
      degreeProfile_le_one α z.1.toReal⟩
  else ⟨1, one_pos, le_rfl⟩

theorem degreeProfileMap_def (α : ℝ) (z : PosENNReal) :
    degreeProfileMap α z =
      if h : 0 < α ∧ α < 1 then
        if hz : z = ⟨⊤, ENNReal.zero_lt_top⟩ then ⟨1, one_pos, le_rfl⟩
        else ⟨degreeProfile α z.1.toReal,
          degreeProfile_pos_of_pos h.1 h.2
            (ENNReal.toReal_pos z.2.ne' fun ht ↦ hz (Subtype.ext ht)),
          degreeProfile_le_one α z.1.toReal⟩
      else ⟨1, one_pos, le_rfl⟩ := rfl

private lemma coe_degreeProfileMap_of_pos (α : ℝ) (hα : 0 < α ∧ α < 1) (z : PosENNReal) :
    (degreeProfileMap α z : ℝ) =
      if z = ⟨⊤, ENNReal.zero_lt_top⟩ then 1 else degreeProfile α z.1.toReal := by
  dsimp only [degreeProfileMap]
  rw [dite_eq_left hα]
  split_ifs <;> rfl

@[simp]
theorem coe_degreeProfileMap_posENNRealOfReal {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    (degreeProfileMap α (posENNRealOfReal x hx) : ℝ) = degreeProfile α x := by
  rw [coe_degreeProfileMap_of_pos α ⟨hα0, hα1⟩, ite_eq_right (posENNRealOfReal_ne_top x hx),
    toReal_posENNRealOfReal]

@[fun_prop]
theorem continuous_degreeProfileMap (α : ℝ) : Continuous (degreeProfileMap α) := by
  by_cases hα : 0 < α ∧ α < 1
  · rw [Topology.IsInducing.subtypeVal.continuous_iff]
    rw [continuous_iff_continuousAt]
    intro z₀
    by_cases hz₀ : z₀ = ⟨⊤, ENNReal.zero_lt_top⟩
    · subst hz₀
      have hU : Set.Ioi (posENNRealOfReal 1 one_pos) ∈ 𝓝 ⟨⊤, ENNReal.zero_lt_top⟩ :=
        isOpen_Ioi.mem_nhds (show ENNReal.ofReal 1 < ⊤ from ENNReal.ofReal_lt_top)
      refine (continuousAt_const (y := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hU] with z hz
      change (degreeProfileMap α z : ℝ) = 1
      rw [coe_degreeProfileMap_of_pos α hα z]
      split_ifs with htop
      · rfl
      · have hzt : z.1 ≠ ⊤ := fun ht ↦ htop (Subtype.ext ht)
        have hgt1 : 1 < z.1.toReal :=
          (ENNReal.toReal_ofReal zero_le_one) ▸
            (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hzt).mpr hz
        exact degreeProfile_of_ge_one hα.1 hα.2 hgt1.le
    · have hzt₀ : z₀.1 ≠ ⊤ := fun ht ↦ hz₀ (Subtype.ext ht)
      have hU : {z : PosENNReal | z ≠ ⟨⊤, ENNReal.zero_lt_top⟩} ∈ 𝓝 z₀ := isOpen_ne.mem_nhds hz₀
      have hc : ContinuousAt (fun z : PosENNReal ↦ degreeProfile α z.1.toReal) z₀ :=
        (continuous_degreeProfile hα.1 hα.2).continuousAt.comp
          (ContinuousAt.comp (g := ENNReal.toReal) (f := Subtype.val)
            (ENNReal.continuousAt_toReal hzt₀) continuous_subtype_val.continuousAt)
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [hU] with z hz
      change (degreeProfileMap α z : ℝ) = degreeProfile α z.1.toReal
      exact (coe_degreeProfileMap_of_pos α hα z).trans (ite_eq_right hz)
  · have heq : degreeProfileMap α = fun _ ↦ ⟨1, one_pos, le_rfl⟩ := by
      ext z; simp [degreeProfileMap, hα]
    rw [heq]; exact continuous_const

theorem isProperMap_degreeProfileMap {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsProperMap (degreeProfileMap α) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_degreeProfileMap α, fun K hK ↦ ?_⟩
  obtain ⟨a, ha_sub⟩ := exists_subset_Ici_of_isCompact_unitIoc hK
  let x₀ := degreeProfileInv α a.1
  have hx₀_pos : 0 < x₀ := by
    by_contra hle0
    have h0 : degreeProfile α x₀ = 0 := by simp [degreeProfile, hα0, hα1, not_lt.mp hle0]
    rw [degreeProfile_degreeProfileInv hα0 hα1 a.2.1.le a.2.2] at h0
    exact a.2.1.ne' h0
  refine (isCompact_Ici_posENNRealOfReal hx₀_pos).of_isClosed_subset
    (hK.isClosed.preimage (continuous_degreeProfileMap α)) fun z hz ↦ ?_
  have ha_le : a.1 ≤ (degreeProfileMap α z).1 := ha_sub hz
  by_cases htop : z = ⟨⊤, ENNReal.zero_lt_top⟩
  · subst htop; change (posENNRealOfReal x₀ hx₀_pos).1 ≤ ⊤; exact le_top
  · have hzt : z.1 ≠ ⊤ := fun ht ↦ htop (Subtype.ext ht)
    have ha_le' : a.1 ≤ degreeProfile α z.1.toReal := by
      rwa [coe_degreeProfileMap_of_pos α ⟨hα0, hα1⟩ z, ite_eq_right htop] at ha_le
    have hx₀_le : x₀ ≤ z.1.toReal := by
      by_contra hlt
      have h_le_dp := monotone_degreeProfile hα0 hα1 (not_le.mp hlt).le
      rw [degreeProfile_degreeProfileInv hα0 hα1 a.2.1.le a.2.2] at h_le_dp
      have heq_dp : degreeProfile α z.1.toReal = a.1 := le_antisymm h_le_dp ha_le'
      rcases lt_or_eq_of_le a.2.2 with ha_lt1 | ha_eq1
      · have hz_lt1 : z.1.toReal < 1 := by
          by_contra hge1; rw [degreeProfile_of_ge_one hα0 hα1 (not_lt.mp hge1)] at heq_dp
          exact ha_lt1.ne heq_dp.symm
        have hx₀_eq : z.1.toReal = x₀ := by
          dsimp [x₀]; rw [← heq_dp]
          exact (degreeProfileInv_degreeProfile hα0 hα1 ENNReal.toReal_nonneg hz_lt1.le).symm
        exact (not_le.mp hlt).ne hx₀_eq
      · have hx₀_eq1 : x₀ = 1 :=
          calc x₀ = degreeProfileInv α 1 := by dsimp [x₀]; rw [ha_eq1]
            _ = degreeProfileInv α (degreeProfile α 1) := by
                rw [degreeProfile_of_ge_one hα0 hα1 le_rfl]
            _ = 1 := degreeProfileInv_degreeProfile hα0 hα1 zero_le_one le_rfl
        have hz_lt1 : z.1.toReal < 1 := hx₀_eq1 ▸ not_le.mp hlt
        exact (degreeProfile_mem_Ioo hα0 hα1 (ENNReal.toReal_pos z.2.ne' hzt) hz_lt1).2.ne
          (heq_dp.trans ha_eq1)
    change ENNReal.ofReal x₀ ≤ z.1
    rw [← ENNReal.ofReal_toReal hzt]
    exact ENNReal.ofReal_le_ofReal hx₀_le

lemma isLocallyFiniteMeasure_map_degreeProfileMap {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : LocallyFiniteMeasure PosENNReal) :
    IsLocallyFiniteMeasure ((μ : Measure PosENNReal).map (degreeProfileMap α)) := ⟨fun y ↦ by
  let a : UnitIoc := ⟨y.1 / 2, half_pos y.2.1, (half_lt_self y.2.1).le.trans y.2.2⟩
  have hay : a < y := half_lt_self y.2.1
  refine ⟨Set.Ici a, mem_of_superset (isOpen_Ioi.mem_nhds hay) Ioi_subset_Ici_self, ?_⟩
  rw [Measure.map_apply (continuous_degreeProfileMap α).measurable measurableSet_Ici]
  exact ((isProperMap_degreeProfileMap hα0 hα1).isCompact_preimage
    (isCompact_Ici_unitIoc a)).measure_lt_top⟩

/-- Point-measure pushforward `μ ↦ μ[h]` from `LocallyFiniteMeasure PosENNReal` to
`LocallyFiniteMeasure UnitIoc` (Definition 1.7 `\label{h}`). -/
def pushDegreeProfile (α : ℝ) (μ : LocallyFiniteMeasure PosENNReal) :
    LocallyFiniteMeasure UnitIoc :=
  if h : 0 < α ∧ α < 1 then
    ⟨(μ : Measure PosENNReal).map (degreeProfileMap α),
      isLocallyFiniteMeasure_map_degreeProfileMap h.1 h.2 μ⟩
  else 0

theorem pushDegreeProfile_def (α : ℝ) (μ : LocallyFiniteMeasure PosENNReal) :
    pushDegreeProfile α μ =
      if h : 0 < α ∧ α < 1 then
        ⟨(μ : Measure PosENNReal).map (degreeProfileMap α),
          isLocallyFiniteMeasure_map_degreeProfileMap h.1 h.2 μ⟩
      else 0 := rfl

theorem toMeasure_pushDegreeProfile {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : LocallyFiniteMeasure PosENNReal) :
    (pushDegreeProfile α μ : Measure UnitIoc) =
      (μ : Measure PosENNReal).map (degreeProfileMap α) := by
  have h : pushDegreeProfile α μ =
      ⟨(μ : Measure PosENNReal).map (degreeProfileMap α),
        isLocallyFiniteMeasure_map_degreeProfileMap hα0 hα1 μ⟩ := by
    rw [pushDegreeProfile_def]
    exact dite_eq_left ⟨hα0, hα1⟩
  exact congrArg LocallyFiniteMeasure.toMeasure h

theorem pushDegreeProfile_finsetSum_dirac {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ι : Type*} (S : Finset ι) (z : ι → PosENNReal) :
    pushDegreeProfile α (∑ i ∈ S, LocallyFiniteMeasure.dirac (z i)) =
      ∑ i ∈ S, LocallyFiniteMeasure.dirac (degreeProfileMap α (z i)) := by
  ext s hs
  rw [toMeasure_pushDegreeProfile hα0 hα1, LocallyFiniteMeasure.toMeasure_sum,
    LocallyFiniteMeasure.toMeasure_sum, Measure.map_apply
      (continuous_degreeProfileMap α).measurable hs,
    ← Measure.sum_coe_finset, ← Measure.sum_coe_finset, Measure.sum_apply _
      (hs.preimage (continuous_degreeProfileMap α).measurable), Measure.sum_apply _ hs]
  refine tsum_congr fun i ↦ ?_
  rw [LocallyFiniteMeasure.toMeasure_dirac, LocallyFiniteMeasure.toMeasure_dirac,
    Measure.dirac_apply' _ (hs.preimage (continuous_degreeProfileMap α).measurable),
    Measure.dirac_apply' _ hs]; rfl

/-- **Vague continuity of `μ ↦ μ[h]`** for `0 < α < 1` (used in Theorem 1.9
`\label{thm:maxdegree}`). -/
@[fun_prop]
theorem continuous_pushDegreeProfile {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Continuous (pushDegreeProfile α) := by
  rw [continuous_iff_continuousAt]
  intro μ
  rw [ContinuousAt, LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let g : C_c(PosENNReal, ℝ) :=
    { toFun := f ∘ degreeProfileMap α
      continuous_toFun := f.continuous.comp (continuous_degreeProfileMap α)
      hasCompactSupport' := by
        rw [hasCompactSupport_def, Function.support_comp_eq_preimage]
        refine ((isProperMap_degreeProfileMap hα0 hα1).isCompact_preimage
          f.hasCompactSupport).of_isClosed_subset isClosed_closure ?_
        exact closure_minimal (preimage_mono subset_closure)
          ((isClosed_tsupport f).preimage (continuous_degreeProfileMap α)) }
  have heq (ν : LocallyFiniteMeasure PosENNReal) :
      ∫ y, f y ∂(pushDegreeProfile α ν : Measure UnitIoc) =
        ∫ z, g z ∂(ν : Measure PosENNReal) := by
    rw [toMeasure_pushDegreeProfile hα0 hα1]
    exact integral_map (continuous_degreeProfileMap α).measurable.aemeasurable
      f.continuous.aestronglyMeasurable
  simp_rw [heq]
  exact (LocallyFiniteMeasure.continuous_integral g).continuousAt

/-! ### 5. Extreme atoms `Z_{(k)}` and modified Fréchet law of `Z_{(1)}` -/

/-- The `u`-th largest atom coordinate `Z_{(u)}(μ) ∈ [0, ∞)` (`u ≥ 1`, 1-indexed as in Section 6):
`sup { x > 0 | μ([x, ∞]) ≥ u }` (`0` when `u = 0` or `μ` has total mass `< u` or puts mass `≥ u`
at `⊤`). -/
def kthLargestAtom (u : ℕ) (μ : LocallyFiniteMeasure PosENNReal) : ℝ :=
  if u = 0 ∨ (u : ℝ≥0∞) ≤ (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} then 0
  else sSup {x : ℝ | ∃ hx : 0 < x,
    (u : ℝ≥0∞) ≤ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal x hx))}

theorem kthLargestAtom_def (u : ℕ) (μ : LocallyFiniteMeasure PosENNReal) :
    kthLargestAtom u μ =
      if u = 0 ∨ (u : ℝ≥0∞) ≤ (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} then 0
      else sSup {x : ℝ | ∃ hx : 0 < x,
        (u : ℝ≥0∞) ≤ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal x hx))} := rfl

private lemma iInter_Ici_nat_add_one :
    (⋂ n : ℕ, Set.Ici (posENNRealOfReal ((n : ℝ) + 1) (by positivity))) =
      {⟨⊤, ENNReal.zero_lt_top⟩} := by
  ext z; simp only [mem_iInter, mem_Ici, mem_singleton_iff]
  refine ⟨fun hall ↦ Subtype.ext ?_, fun hz n ↦ ?_⟩
  · by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_gt z.1.toReal
    have hle_real : (n : ℝ) + 1 ≤ z.1.toReal := by
      have h1 := ENNReal.toReal_mono hne (hall n)
      rwa [toReal_posENNRealOfReal] at h1
    linarith
  · change (posENNRealOfReal ((n : ℝ) + 1) (by positivity)).1 ≤ z.1
    rw [hz]; exact le_top

private lemma bddAbove_tail_set {c : ℝ≥0∞} {μ : LocallyFiniteMeasure PosENNReal}
    (htop : (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} < c) :
    BddAbove {x : ℝ | ∃ hx : 0 < x,
      c ≤ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal x hx))} := by
  have hanti : Antitone (fun n : ℕ ↦ Set.Ici (posENNRealOfReal ((n : ℝ) + 1) (by positivity))) :=
    fun m n hmn ↦ Ici_subset_Ici.mpr ((posENNRealOfReal_le_iff (by positivity)
      (by positivity)).mpr (by exact_mod_cast Nat.add_le_add_right hmn 1))
  have htend := tendsto_measure_iInter_atTop (μ := (μ : Measure PosENNReal))
    (fun n ↦ (measurableSet_Ici : MeasurableSet _).nullMeasurableSet) hanti
    ⟨0, (isCompact_Ici_posENNRealOfReal (by positivity)).measure_lt_top.ne⟩
  rw [iInter_Ici_nat_add_one] at htend
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds htop)).exists
  refine ⟨N + 1, ?_⟩
  rintro x ⟨hx, hmass⟩
  by_contra hgt
  exact not_le_of_gt hN (hmass.trans (measure_mono (Ici_subset_Ici.mpr
    ((posENNRealOfReal_le_iff (by positivity) hx).mpr (not_le.mp hgt).le))))

private lemma sSup_tail_eq_ciSup_rat {c : ℝ≥0∞} {μ : LocallyFiniteMeasure PosENNReal}
    (htop : (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} < c) :
    sSup {x : ℝ | ∃ hx : 0 < x,
        c ≤ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal x hx))} =
      ⨆ q : {q : ℚ // 0 < q},
        if c ≤ (μ : Measure PosENNReal)
          (Set.Ici (posENNRealOfReal (q.1 : ℝ) (Rat.cast_pos.mpr q.2)))
        then (q.1 : ℝ) else 0 := by
  let E := {x : ℝ | ∃ hx : 0 < x,
    c ≤ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal x hx))}
  let f : {q : ℚ // 0 < q} → ℝ := fun q ↦
    if c ≤ (μ : Measure PosENNReal)
      (Set.Ici (posENNRealOfReal (q.1 : ℝ) (Rat.cast_pos.mpr q.2)))
    then (q.1 : ℝ) else 0
  have hf_nn (q : {q : ℚ // 0 < q}) : 0 ≤ f q := by
    dsimp only [f]; split_ifs
    · exact (Rat.cast_pos.mpr q.2).le
    · exact le_rfl
  obtain ⟨B, hB⟩ := bddAbove_tail_set htop
  have hbdd_q : BddAbove (Set.range f) := by
    refine ⟨max 0 B, ?_⟩
    rintro _ ⟨q, rfl⟩
    dsimp only [f]; split_ifs with hq
    · exact (hB ⟨Rat.cast_pos.mpr q.2, hq⟩).trans (le_max_right 0 B)
    · exact le_max_left 0 B
  have : Nonempty {q : ℚ // 0 < q} := ⟨⟨1, one_pos⟩⟩
  apply le_antisymm
  · by_cases hE : E.Nonempty
    · refine csSup_le hE ?_
      rintro x ⟨hx, hmass⟩
      refine le_of_forall_lt fun r hr ↦ ?_
      by_cases hr0 : r < 0
      · exact lt_of_lt_of_le hr0 ((hf_nn ⟨1, one_pos⟩).trans (le_ciSup hbdd_q ⟨1, one_pos⟩))
      · obtain ⟨q', hrq', hq'x⟩ := exists_rat_btwn hr
        have hq'_pos : 0 < q' := Rat.cast_pos.mp (lt_of_le_of_lt (not_lt.mp hr0) hrq')
        have hmq' : c ≤ (μ : Measure PosENNReal)
            (Set.Ici (posENNRealOfReal (q' : ℝ) (Rat.cast_pos.mpr hq'_pos))) :=
          hmass.trans (measure_mono (Ici_subset_Ici.mpr
            ((posENNRealOfReal_le_iff (Rat.cast_pos.mpr hq'_pos) hx).mpr hq'x.le)))
        have hfq' : f ⟨q', hq'_pos⟩ = (q' : ℝ) := by dsimp only [f]; exact ite_eq_left hmq'
        exact hrq'.trans_le (hfq' ▸ le_ciSup hbdd_q ⟨q', hq'_pos⟩)
    · have hemp : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
      change sSup E ≤ ⨆ q, f q
      rw [hemp, Real.sSup_empty]
      exact (hf_nn ⟨1, one_pos⟩).trans (le_ciSup hbdd_q ⟨1, one_pos⟩)
  · refine ciSup_le fun q ↦ ?_
    split_ifs with hq
    · exact le_csSup ⟨B, hB⟩ ⟨Rat.cast_pos.mpr q.2, hq⟩
    · exact Real.sSup_nonneg fun y ⟨hy, _⟩ ↦ hy.le

private lemma measurable_tail_sup (c : ℝ≥0∞) :
    Measurable (fun μ : LocallyFiniteMeasure PosENNReal ↦
      if c ≤ (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} then (0 : ℝ)
      else sSup {x : ℝ | ∃ hx : 0 < x,
        c ≤ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal x hx))}) := by
  let topEvt := {μ : LocallyFiniteMeasure PosENNReal |
    c ≤ (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩}}
  have htop_meas : MeasurableSet topEvt :=
    measurableSet_le measurable_const
      ((Measure.measurable_coe (measurableSet_singleton _)).comp
        LocallyFiniteMeasure.measurable_toMeasure)
  have hmeas_sup : Measurable (fun μ : LocallyFiniteMeasure PosENNReal ↦
      ⨆ q : {q : ℚ // 0 < q},
        if c ≤ (μ : Measure PosENNReal)
          (Set.Ici (posENNRealOfReal (q.1 : ℝ) (Rat.cast_pos.mpr q.2)))
        then (q.1 : ℝ) else 0) :=
    Measurable.iSup fun q ↦ Measurable.ite
      (measurableSet_le measurable_const
        ((Measure.measurable_coe measurableSet_Ici).comp
          LocallyFiniteMeasure.measurable_toMeasure))
      measurable_const measurable_const
  have hmeas_ite : Measurable (fun μ : LocallyFiniteMeasure PosENNReal ↦
      if μ ∈ topEvt then (0 : ℝ)
      else ⨆ q : {q : ℚ // 0 < q},
        if c ≤ (μ : Measure PosENNReal)
          (Set.Ici (posENNRealOfReal (q.1 : ℝ) (Rat.cast_pos.mpr q.2)))
        then (q.1 : ℝ) else 0) :=
    Measurable.ite htop_meas measurable_const hmeas_sup
  refine hmeas_ite.mono le_rfl le_rfl |> fun _ ↦ ?_
  have heq : (fun μ : LocallyFiniteMeasure PosENNReal ↦
      if c ≤ (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} then (0 : ℝ)
      else sSup {x : ℝ | ∃ hx : 0 < x,
        c ≤ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal x hx))}) =
      (fun μ : LocallyFiniteMeasure PosENNReal ↦
        if μ ∈ topEvt then (0 : ℝ)
        else ⨆ q : {q : ℚ // 0 < q},
          if c ≤ (μ : Measure PosENNReal)
            (Set.Ici (posENNRealOfReal (q.1 : ℝ) (Rat.cast_pos.mpr q.2)))
          then (q.1 : ℝ) else 0) := by
    ext μ
    by_cases h : μ ∈ topEvt
    · have hc : c ≤ (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} := h
      rw [ite_eq_left h, ite_eq_left hc]
    · have hnc : ¬ c ≤ (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} := h
      rw [ite_eq_right h, ite_eq_right hnc, ← sSup_tail_eq_ciSup_rat (not_le.mp hnc)]
  rwa [heq]

theorem kthLargestAtom_nonneg (u : ℕ) (μ : LocallyFiniteMeasure PosENNReal) :
    0 ≤ kthLargestAtom u μ := by
  rw [kthLargestAtom]; split_ifs
  · exact le_rfl
  · exact Real.sSup_nonneg fun _ ⟨hx, _⟩ ↦ hx.le

/-- Order-statistic tail equivalence for `Z_{(u)}`: when `1 ≤ u` and `μ({⊤}) = 0`, for every
`x > 0`, `Z_{(u)}(μ) < x ↔ μ([x, ∞]) < u`. -/
theorem kthLargestAtom_lt_iff_of_isIntegerValued {u : ℕ} (hu : 1 ≤ u)
    {μ : LocallyFiniteMeasure PosENNReal} (_hμ_int : (μ : Measure PosENNReal).IsIntegerValued)
    (htop : (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} = 0) {x : ℝ} (hx : 0 < x) :
    kthLargestAtom u μ < x ↔
      (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal x hx)) < u := by
  have hu0 : u ≠ 0 := by omega
  have htop_lt : (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} < u := by
    rw [htop]; exact_mod_cast Nat.pos_of_ne_zero hu0
  have hcond : ¬ (u = 0 ∨ (u : ℝ≥0∞) ≤ (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩}) := by
    push Not; exact ⟨hu0, htop_lt⟩
  let E := {y : ℝ | ∃ hy : 0 < y,
    (u : ℝ≥0∞) ≤ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal y hy))}
  have hbdd : BddAbove E := bddAbove_tail_set htop_lt
  rw [kthLargestAtom, ite_eq_right hcond]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hge; exact not_le_of_gt hlt (le_csSup hbdd ⟨hx, not_lt.mp hge⟩)
  · have hpos_m (m : ℕ) : 0 < x - x / (m + 2 : ℝ) := by
      have : x / (m + 2 : ℝ) < x := div_lt_self hx (by linarith)
      linarith
    have hanti : Antitone (fun m : ℕ ↦
        Set.Ici (posENNRealOfReal (x - x / (m + 2 : ℝ)) (hpos_m m))) :=
      fun m n hmn ↦ Ici_subset_Ici.mpr ((posENNRealOfReal_le_iff _ _).mpr (sub_le_sub_left
        (div_le_div_of_nonneg_left hx.le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 2)) x))
    have hinter : (⋂ m : ℕ, Set.Ici (posENNRealOfReal (x - x / (m + 2 : ℝ)) (hpos_m m))) =
        Set.Ici (posENNRealOfReal x hx) := by
      ext z; simp only [mem_iInter, mem_Ici]
      refine ⟨fun hall ↦ ?_, fun hz m ↦ ?_⟩
      · by_cases hzt : z.1 = ⊤
        · change (posENNRealOfReal x hx).1 ≤ z.1; rw [hzt]; exact le_top
        · change ENNReal.ofReal x ≤ z.1; rw [← ENNReal.ofReal_toReal hzt]
          refine ENNReal.ofReal_le_ofReal (le_of_tendsto (x := atTop)
            (f := fun m : ℕ ↦ x - x / (m + 2 : ℝ)) ?_ (Eventually.of_forall fun m ↦ ?_))
          · simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
          · exact (ENNReal.toReal_ofReal (hpos_m m).le) ▸ ENNReal.toReal_mono hzt (hall m)
      · refine le_trans ?_ hz
        refine (posENNRealOfReal_le_iff (hpos_m m) hx).mpr ?_
        have : 0 < x / (m + 2 : ℝ) := by positivity
        linarith
    have htend := tendsto_measure_iInter_atTop (μ := (μ : Measure PosENNReal))
      (fun m ↦ (measurableSet_Ici : MeasurableSet _).nullMeasurableSet) hanti
      ⟨0, (isCompact_Ici_posENNRealOfReal (hpos_m 0)).measure_lt_top.ne⟩
    rw [hinter] at htend
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hlt)).exists
    set x' := x - x / (m + 2 : ℝ)
    have hx'_pos : 0 < x' := hpos_m m
    have hx'_lt : x' < x := by
      change x - x / (m + 2 : ℝ) < x
      have : 0 < x / (m + 2 : ℝ) := by positivity
      linarith
    refine lt_of_le_of_lt ?_ hx'_lt
    by_cases hE : E.Nonempty
    · refine csSup_le hE ?_; rintro y ⟨hy, hym⟩; by_contra hy_gt
      exact not_le_of_gt hm (hym.trans (measure_mono (Ici_subset_Ici.mpr
        ((posENNRealOfReal_le_iff hx'_pos hy).mpr (not_le.mp hy_gt).le))))
    · have hemp : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
      change sSup E ≤ x'; rw [hemp, Real.sSup_empty]; exact hx'_pos.le

theorem measurable_kthLargestAtom (u : ℕ) : Measurable (kthLargestAtom u) := by
  by_cases hu : u = 0
  · subst hu
    have heq : kthLargestAtom 0 = fun _ ↦ 0 := by ext μ; simp [kthLargestAtom]
    rw [heq]; exact measurable_const
  · have heq : kthLargestAtom u = fun μ : LocallyFiniteMeasure PosENNReal ↦
        if (u : ℝ≥0∞) ≤ (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} then (0 : ℝ)
        else sSup {x : ℝ | ∃ hx : 0 < x,
          (u : ℝ≥0∞) ≤ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal x hx))} := by
      ext μ; simp [kthLargestAtom, hu]
    rw [heq]
    exact measurable_tail_sup (u : ℝ≥0∞)

/-- Vaguely continuous extension `kthLargestAtomCont u` of `kthLargestAtom u` from integer-valued
point measures `ℳ_p((0, ∞])` to the ambient space `LocallyFiniteMeasure PosENNReal`:
`sup { x > 0 | u - 1/2 ≤ μ([x, ∞]) }` (when `u ≥ 1` and `μ({⊤}) < u - 1/2`).
On every integer-valued point measure `μ` (`Π_n` and `Π` a.s.), `kthLargestAtomCont u μ` equals
`kthLargestAtom u μ` identically (`kthLargestAtomCont_eq_of_isIntegerValued`), while being genuinely
continuous at every simple infinite point measure in `LocallyFiniteMeasure PosENNReal`. -/
def kthLargestAtomCont (u : ℕ) (μ : LocallyFiniteMeasure PosENNReal) : ℝ :=
  if u = 0 ∨ (u : ℝ≥0∞) - 2⁻¹ ≤ (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} then 0
  else sSup {x : ℝ | ∃ hx : 0 < x,
    (u : ℝ≥0∞) - 2⁻¹ ≤ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal x hx))}

theorem kthLargestAtomCont_def (u : ℕ) (μ : LocallyFiniteMeasure PosENNReal) :
    kthLargestAtomCont u μ =
      if u = 0 ∨ (u : ℝ≥0∞) - 2⁻¹ ≤ (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} then 0
      else sSup {x : ℝ | ∃ hx : 0 < x,
        (u : ℝ≥0∞) - 2⁻¹ ≤ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal x hx))} := rfl

private lemma half_sub_le_natCast_iff {u : ℕ} {m : ℝ≥0∞}
    (hm_int : m = ⊤ ∨ ∃ k : ℕ, m = k) :
    (u : ℝ≥0∞) - 2⁻¹ ≤ m ↔ (u : ℝ≥0∞) ≤ m := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ tsub_le_self.trans hle⟩
  rcases hm_int with rfl | ⟨k, rfl⟩
  · exact le_top
  · by_contra hlt
    have hk_le : k + 1 ≤ u := Nat.succ_le_of_lt (by exact_mod_cast not_le.mp hlt)
    have h1 : (k : ℝ≥0∞) + 2⁻¹ < (u : ℝ≥0∞) := by
      calc (k : ℝ≥0∞) + 2⁻¹ < (k : ℝ≥0∞) + 1 :=
            ENNReal.add_lt_add_left (ENNReal.natCast_ne_top k) (by norm_num)
        _ = ((k + 1 : ℕ) : ℝ≥0∞) := (Nat.cast_add_one k).symm
        _ ≤ (u : ℝ≥0∞) := by exact_mod_cast hk_le
    exact not_le_of_gt h1 (tsub_le_iff_right.mp hle)

/-- On every integer-valued point measure `μ ∈ ℳ_p((0, ∞])` (including `Π_n` identically and `Π`
almost surely), `kthLargestAtomCont u μ = kthLargestAtom u μ`. -/
theorem kthLargestAtomCont_eq_of_isIntegerValued (u : ℕ) {μ : LocallyFiniteMeasure PosENNReal}
    (hμ_int : (μ : Measure PosENNReal).IsIntegerValued) :
    kthLargestAtomCont u μ = kthLargestAtom u μ := by
  by_cases hu : u = 0
  · subst hu; simp [kthLargestAtomCont, kthLargestAtom]
  · have h_int_val (s : Set PosENNReal) (hs : MeasurableSet s) :
        (μ : Measure PosENNReal) s = ⊤ ∨ ∃ k : ℕ, (μ : Measure PosENNReal) s = k := by
      by_cases hfin : (μ : Measure PosENNReal) s < ∞
      · exact Or.inr (hμ_int.exists_eq_natCast hs hfin)
      · exact Or.inl (eq_top_iff.mpr (not_lt.mp hfin))
    let t0 : PosENNReal := ⟨⊤, ENNReal.zero_lt_top⟩
    have htop_iff : (u : ℝ≥0∞) - 2⁻¹ ≤ (μ : Measure PosENNReal) {t0} ↔
        (u : ℝ≥0∞) ≤ (μ : Measure PosENNReal) {t0} :=
      half_sub_le_natCast_iff (h_int_val {t0} (measurableSet_singleton t0))
    have hset_eq : {x : ℝ | ∃ hx : 0 < x,
        (u : ℝ≥0∞) - 2⁻¹ ≤ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal x hx))} =
        {x : ℝ | ∃ hx : 0 < x,
          (u : ℝ≥0∞) ≤ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal x hx))} := by
      ext x; exact exists_congr fun hx ↦ half_sub_le_natCast_iff
        (h_int_val (Set.Ici (posENNRealOfReal x hx)) measurableSet_Ici)
    dsimp only [kthLargestAtomCont, kthLargestAtom]
    by_cases htop : (u : ℝ≥0∞) ≤ (μ : Measure PosENNReal) {t0}
    · have htop' : (u : ℝ≥0∞) - 2⁻¹ ≤ (μ : Measure PosENNReal) {t0} := htop_iff.mpr htop
      rw [ite_eq_left (Or.inr htop'), ite_eq_left (Or.inr htop)]
    · have htop' : ¬ (u : ℝ≥0∞) - 2⁻¹ ≤ (μ : Measure PosENNReal) {t0} :=
        fun h ↦ htop (htop_iff.mp h)
      rw [ite_eq_right (fun h ↦ h.elim hu htop'), ite_eq_right (fun h ↦ h.elim hu htop), hset_eq]

theorem measurable_kthLargestAtomCont (u : ℕ) : Measurable (kthLargestAtomCont u) := by
  by_cases hu : u = 0
  · subst hu
    have heq : kthLargestAtomCont 0 = fun _ ↦ 0 := by ext μ; simp [kthLargestAtomCont]
    rw [heq]; exact measurable_const
  · have heq : kthLargestAtomCont u = fun μ : LocallyFiniteMeasure PosENNReal ↦
        if (u : ℝ≥0∞) - 2⁻¹ ≤ (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} then (0 : ℝ)
        else sSup {x : ℝ | ∃ hx : 0 < x,
          (u : ℝ≥0∞) - 2⁻¹ ≤ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal x hx))} := by
      ext μ; simp [kthLargestAtomCont, hu]
    rw [heq]
    exact measurable_tail_sup ((u : ℝ≥0∞) - 2⁻¹)

private lemma kthLargestAtom_pos_of_univ_eq_top {u : ℕ} (hu : 1 ≤ u)
    {μ : LocallyFiniteMeasure PosENNReal} (hμ_int : (μ : Measure PosENNReal).IsIntegerValued)
    (hμ_top : (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} = 0)
    (hμ_univ : (μ : Measure PosENNReal) Set.univ = ∞) :
    0 < kthLargestAtom u μ := by
  have hmono : Monotone (fun n : ℕ ↦
      Set.Ici (posENNRealOfReal ((n + 1 : ℝ)⁻¹) (by positivity))) :=
    fun m n hmn ↦ Ici_subset_Ici.mpr ((posENNRealOfReal_le_iff (by positivity)
      (by positivity)).mpr (inv_anti₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)))
  have htend := tendsto_measure_iUnion_atTop (μ := (μ : Measure PosENNReal)) hmono
  rw [iUnion_Ici_inv_nat, hμ_univ] at htend
  obtain ⟨n, hn⟩ := (htend.eventually (lt_mem_nhds (ENNReal.natCast_lt_top u))).exists
  have hnot_lt : ¬ kthLargestAtom u μ < ((n + 1 : ℝ)⁻¹ / 2) := by
    rw [kthLargestAtom_lt_iff_of_isIntegerValued hu hμ_int hμ_top (by positivity)]
    exact not_lt.mpr (hn.le.trans (measure_mono (Ici_subset_Ici.mpr
      ((posENNRealOfReal_le_iff (by positivity) (by positivity)).mpr
        (half_le_self (by positivity))))))
  exact lt_of_lt_of_le (by positivity) (not_lt.mp hnot_lt)

/-- **Vague continuity of `kthLargestAtomCont` at simple infinite point measures** (Resnick
Proposition 3.13 / Section 6 line 1928): if `μ` is integer-valued, simple (`μ{z} ≤ 1`), puts no
mass at `⊤`, and has infinite total mass (`μ(univ) = ∞`), then `kthLargestAtomCont u` is
continuous at `μ` in the vague topology on `LocallyFiniteMeasure PosENNReal`. -/
theorem continuousAt_kthLargestAtomCont_of_simple_infinite {u : ℕ} (hu : 1 ≤ u)
    {μ : LocallyFiniteMeasure PosENNReal} (hμ_int : (μ : Measure PosENNReal).IsIntegerValued)
    (_hμ_simp : ∀ z : PosENNReal, (μ : Measure PosENNReal) {z} ≤ 1)
    (hμ_top : (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} = 0)
    (hμ_univ : (μ : Measure PosENNReal) Set.univ = ∞) :
    ContinuousAt (kthLargestAtomCont u) μ := by
  have hzu_pos : 0 < kthLargestAtom u μ :=
    kthLargestAtom_pos_of_univ_eq_top hu hμ_int hμ_top hμ_univ
  rw [ContinuousAt, kthLargestAtomCont_eq_of_isIntegerValued u hμ_int]
  set z₀ := kthLargestAtom u μ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hM_exists : ∃ (M : ℝ) (hM : 0 < M), z₀ + ε < M ∧
      (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal M hM)) = 0 := by
    have hanti : Antitone (fun n : ℕ ↦ Set.Ici (posENNRealOfReal ((n : ℝ) + 1) (by positivity))) :=
      fun m n hmn ↦ Ici_subset_Ici.mpr ((posENNRealOfReal_le_iff (by positivity)
        (by positivity)).mpr (by exact_mod_cast Nat.add_le_add_right hmn 1))
    have htend := tendsto_measure_iInter_atTop (μ := (μ : Measure PosENNReal))
      (fun n ↦ (measurableSet_Ici : MeasurableSet _).nullMeasurableSet) hanti
      ⟨0, (isCompact_Ici_posENNRealOfReal (by positivity)).measure_lt_top.ne⟩
    rw [iInter_Ici_nat_add_one, hμ_top] at htend
    obtain ⟨N₁, hN₁⟩ := (htend.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).exists
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (z₀ + ε)
    let N := max N₁ N₂
    have hlt1 : (μ : Measure PosENNReal)
        (Set.Ici (posENNRealOfReal ((N : ℝ) + 1) (by positivity))) < 1 :=
      (measure_mono (Ici_subset_Ici.mpr
        ((posENNRealOfReal_le_iff (by positivity) (by positivity)).mpr
          (by exact_mod_cast Nat.add_le_add_right (le_max_left N₁ N₂) 1)))).trans_lt hN₁
    have h0 : (μ : Measure PosENNReal)
        (Set.Ici (posENNRealOfReal ((N : ℝ) + 1) (by positivity))) = 0 := by
      by_contra hne0; exact not_le_of_gt hlt1 (hμ_int.one_le_apply hne0)
    exact ⟨(N : ℝ) + 1, by positivity, hN₂.trans_le (by
      have : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₁ N₂
      linarith), h0⟩
  obtain ⟨M, hM_pos, _, hM0⟩ := hM_exists
  have : SigmaFinite (μ : Measure PosENNReal) := inferInstance
  have hfin_atoms : {x : ℝ | ∃ hx : 0 < x,
      (μ : Measure PosENNReal) {posENNRealOfReal x hx} ≠ 0 ∧ z₀ / 2 ≤ x}.Finite := by
    let S₀ := Set.Ici (posENNRealOfReal (z₀ / 2) (half_pos hzu_pos))
    have hS₀_lt : (μ : Measure PosENNReal) S₀ < ∞ :=
      (isCompact_Ici_posENNRealOfReal (half_pos hzu_pos)).measure_lt_top
    rw [hμ_int.eq_sum_smul_dirac, Measure.sum_apply _ measurableSet_Ici] at hS₀_lt
    have hA_fin : {x : (μ : Measure PosENNReal).positiveSingletons | x.1 ∈ S₀}.Finite := by
      refine (ENNReal.finite_const_le_of_tsum_ne_top hS₀_lt.ne one_ne_zero).subset fun x hx ↦ ?_
      have hx_pos := (Measure.mem_positiveSingletons_iff (μ : Measure PosENNReal) x.1).mp x.2
      have hm1 := hμ_int.one_le_apply hx_pos
      change 1 ≤ ((μ : Measure PosENNReal) {x.1} • Measure.dirac x.1) S₀
      rw [smul_apply, Measure.dirac_apply' _ measurableSet_Ici, smul_eq_mul]
      have hmem : x.1 ∈ S₀ := hx
      rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
      exact hm1
    let toR : {x : (μ : Measure PosENNReal).positiveSingletons // x.1 ∈ S₀} → ℝ :=
      fun x ↦ x.1.1.1.toReal
    have _ : Finite {x : (μ : Measure PosENNReal).positiveSingletons // x.1 ∈ S₀} :=
      hA_fin.to_subtype
    refine (Set.finite_range toR).subset ?_
    rintro x ⟨hx, hzne, hge⟩
    have hmemA : posENNRealOfReal x hx ∈ (μ : Measure PosENNReal).positiveSingletons :=
      (Measure.mem_positiveSingletons_iff _ _).mpr hzne
    have hmemS₀ : posENNRealOfReal x hx ∈ S₀ :=
      (posENNRealOfReal_le_iff (half_pos hzu_pos) hx).mpr hge
    exact ⟨⟨⟨posENNRealOfReal x hx, hmemA⟩, hmemS₀⟩, toReal_posENNRealOfReal x hx⟩
  let a_lo := max (z₀ / 2) (z₀ - ε / 2)
  have ha_lo_lt : a_lo < z₀ := max_lt (half_lt_self hzu_pos) (by linarith)
  have ha_lo_ge : z₀ / 2 ≤ a_lo := le_max_left _ _
  obtain ⟨a, ha_mem, ha_not_atom⟩ := ((Ioo_infinite ha_lo_lt).sdiff hfin_atoms).nonempty
  have ha_pos : 0 < a := (half_pos hzu_pos).trans_le (ha_lo_ge.trans ha_mem.1.le)
  have ha_atom0 : (μ : Measure PosENNReal) {posENNRealOfReal a ha_pos} = 0 := by
    by_contra hne0; exact ha_not_atom ⟨ha_pos, hne0, ha_lo_ge.trans ha_mem.1.le⟩
  obtain ⟨b, hb_mem, hb_not_atom⟩ := ((Ioo_infinite (by linarith : z₀ < z₀ + ε / 2)).sdiff
    hfin_atoms).nonempty
  have hb_pos : 0 < b := hzu_pos.trans hb_mem.1
  have hb_atom0 : (μ : Measure PosENNReal) {posENNRealOfReal b hb_pos} = 0 := by
    by_contra hne0; exact hb_not_atom ⟨hb_pos, hne0, (half_le_self hzu_pos.le).trans hb_mem.1.le⟩
  have hM_atom0 : (μ : Measure PosENNReal) {posENNRealOfReal M hM_pos} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl)) hM0
  have hμ_a : (u : ℝ≥0∞) ≤ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal a ha_pos)) := by
    by_contra hlt
    exact not_lt_of_ge ha_mem.2.le
      ((kthLargestAtom_lt_iff_of_isIntegerValued hu hμ_int hμ_top ha_pos).mpr (not_le.mp hlt))
  have hμ_b :
      (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal b hb_pos)) ≤ ((u - 1 : ℕ) : ℝ≥0∞) := by
    have hlt : (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal b hb_pos)) < u :=
      (kthLargestAtom_lt_iff_of_isIntegerValued hu hμ_int hμ_top hb_pos).mp hb_mem.1
    obtain ⟨k, hk⟩ := hμ_int.exists_eq_natCast measurableSet_Ici
      (isCompact_Ici_posENNRealOfReal hb_pos).measure_lt_top
    have hk_lt : k < u := by exact_mod_cast (hk ▸ hlt : (k : ℝ≥0∞) < u)
    rw [hk]
    exact_mod_cast Nat.le_sub_one_of_lt hk_lt
  have htend_at (c : ℝ) (hc : 0 < c)
      (hatom : (μ : Measure PosENNReal) {posENNRealOfReal c hc} = 0) :
      Tendsto (fun ν : LocallyFiniteMeasure PosENNReal ↦
        (ν : Measure PosENNReal) (Set.Ici (posENNRealOfReal c hc))) (𝓝 μ)
        (𝓝 ((μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal c hc)))) :=
    LocallyFiniteMeasure.tendsto_measure_of_null_frontier tendsto_id measurableSet_Ici
      (by rw [isClosed_Ici.closure_eq]; exact isCompact_Ici_posENNRealOfReal hc)
      (measure_mono_null (frontier_Ici_posENNRealOfReal_subset hc) hatom)
  have hu_gt_sub : (u : ℝ≥0∞) - 2⁻¹ < (u : ℝ≥0∞) :=
    ENNReal.sub_lt_self (ENNReal.natCast_ne_top u) (by exact_mod_cast (by omega : u ≠ 0))
      (by norm_num)
  have hsub_gt_u1 : ((u - 1 : ℕ) : ℝ≥0∞) < (u : ℝ≥0∞) - 2⁻¹ := by
    have hu_ge : (1 : ℝ≥0∞) ≤ (u : ℝ≥0∞) := by exact_mod_cast hu
    have hlt_add : ((u - 1 : ℕ) : ℝ≥0∞) + 2⁻¹ < (u : ℝ≥0∞) := by
      calc ((u - 1 : ℕ) : ℝ≥0∞) + 2⁻¹ < ((u - 1 : ℕ) : ℝ≥0∞) + 1 :=
            ENNReal.add_lt_add_left (ENNReal.natCast_ne_top _) (by norm_num)
        _ = (((u - 1) + 1 : ℕ) : ℝ≥0∞) := (Nat.cast_add_one _).symm
        _ = (u : ℝ≥0∞) := by rw [Nat.sub_add_cancel hu]
    exact lt_tsub_iff_right.mpr hlt_add
  have h0_lt_sub : (0 : ℝ≥0∞) < (u : ℝ≥0∞) - 2⁻¹ :=
    lt_of_le_of_lt (by positivity : (0 : ℝ≥0∞) ≤ ((u - 1 : ℕ) : ℝ≥0∞)) hsub_gt_u1
  have hev_a := (htend_at a ha_pos ha_atom0).eventually (lt_mem_nhds (hu_gt_sub.trans_le hμ_a))
  have hev_b := (htend_at b hb_pos hb_atom0).eventually (gt_mem_nhds (hμ_b.trans_lt hsub_gt_u1))
  have hev_M := (htend_at M hM_pos hM_atom0).eventually (gt_mem_nhds (hM0.symm ▸ h0_lt_sub))
  filter_upwards [hev_a, hev_b, hev_M] with ν hν_a hν_b hν_M
  have hν_top : (ν : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} < (u : ℝ≥0∞) - 2⁻¹ :=
    (measure_mono (singleton_subset_iff.mpr
      (show (posENNRealOfReal M hM_pos).1 ≤ ⊤ from le_top))).trans_lt hν_M
  have hcond : ¬ (u = 0 ∨
      (u : ℝ≥0∞) - 2⁻¹ ≤ (ν : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩}) := by
    push Not; exact ⟨by omega, hν_top⟩
  have hge_a : a ≤ kthLargestAtomCont u ν := by
    rw [kthLargestAtomCont, ite_eq_right hcond]
    exact le_csSup (bddAbove_tail_set hν_top) ⟨ha_pos, hν_a.le⟩
  have hle_b : kthLargestAtomCont u ν ≤ b := by
    rw [kthLargestAtomCont, ite_eq_right hcond]
    refine csSup_le ⟨a, ha_pos, hν_a.le⟩ ?_
    rintro x ⟨hx, hmass⟩
    by_contra hgt
    exact not_le_of_gt hν_b (hmass.trans (measure_mono (Ici_subset_Ici.mpr
      ((posENNRealOfReal_le_iff hb_pos hx).mpr (not_le.mp hgt).le))))
  rw [Real.dist_eq, abs_lt]
  have ha_gt : z₀ - ε / 2 < a := (le_max_right (z₀ / 2) (z₀ - ε / 2)).trans_lt ha_mem.1
  have hb_lt : b < z₀ + ε / 2 := hb_mem.2
  exact ⟨by linarith, by linarith⟩

/-- Almost surely under `pppLaw α lam` (`0 < α`, `0 < lam`), for every `u ≥ 1`,
`kthLargestAtomCont u` is continuous at `Π`. -/
theorem ae_continuousAt_kthLargestAtomCont {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {u : ℕ} (hu : 1 ≤ u) :
    ∀ᵐ μ : PPPSpace ∂(pppLaw α lam : Measure PPPSpace),
      ContinuousAt (kthLargestAtomCont u) μ := by
  filter_upwards [ae_isIntegerValued_pppLaw α lam, ae_simple_pppLaw α lam,
    ae_singleton_top_eq_zero_pppLaw α lam, ae_univ_eq_top_pppLaw hα hlam] with
    μ hμ_int hμ_simp hμ_top hμ_univ
  exact continuousAt_kthLargestAtomCont_of_simple_infinite hu hμ_int hμ_simp hμ_top hμ_univ

/-- Strict ordering `Z_{(u+1)}(Π) < Z_{(u)}(Π)` almost surely under `pppLaw α lam`
(`0 < α`, `0 < lam`, `1 ≤ u`), reflecting simplicity and infiniteness of `Π` (Section 6, line
1846). -/
theorem ae_kthLargestAtom_strictAnti {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {u : ℕ} (hu : 1 ≤ u) :
    ∀ᵐ μ : PPPSpace ∂(pppLaw α lam : Measure PPPSpace),
      0 < kthLargestAtom (u + 1) μ ∧ kthLargestAtom (u + 1) μ < kthLargestAtom u μ := by
  filter_upwards [ae_isIntegerValued_pppLaw α lam, ae_simple_pppLaw α lam,
    ae_singleton_top_eq_zero_pppLaw α lam, ae_univ_eq_top_pppLaw hα hlam] with
    μ hμ_int hμ_simp hμ_top hμ_univ
  have hz2_pos : 0 < kthLargestAtom (u + 1) μ :=
    kthLargestAtom_pos_of_univ_eq_top (by omega) hμ_int hμ_top hμ_univ
  refine ⟨hz2_pos, ?_⟩
  set z₂ := kthLargestAtom (u + 1) μ
  have hge_z₂ : ((u + 1 : ℕ) : ℝ≥0∞) ≤
      (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal z₂ hz2_pos)) := by
    by_contra hlt
    exact (lt_irrefl z₂)
      ((kthLargestAtom_lt_iff_of_isIntegerValued (by omega) hμ_int hμ_top hz2_pos).mpr
        (not_le.mp hlt))
  have hIoi_ge : (u : ℝ≥0∞) ≤
      (μ : Measure PosENNReal) (Set.Ioi (posENNRealOfReal z₂ hz2_pos)) := by
    have hsplit : Set.Ici (posENNRealOfReal z₂ hz2_pos) =
        {posENNRealOfReal z₂ hz2_pos} ∪ Set.Ioi (posENNRealOfReal z₂ hz2_pos) := by
      ext z; simp [le_iff_eq_or_lt, eq_comm]
    rw [hsplit, measure_union (disjoint_singleton_left.mpr (lt_irrefl _)) measurableSet_Ioi]
      at hge_z₂
    have hle1 := hμ_simp (posENNRealOfReal z₂ hz2_pos)
    have hadd : (u : ℝ≥0∞) + 1 ≤
        1 + (μ : Measure PosENNReal) (Set.Ioi (posENNRealOfReal z₂ hz2_pos)) := by
      calc (u : ℝ≥0∞) + 1 = ((u + 1 : ℕ) : ℝ≥0∞) := (Nat.cast_add_one u).symm
        _ ≤ _ := hge_z₂
        _ ≤ _ := add_le_add hle1 le_rfl
    rw [add_comm (1 : ℝ≥0∞)] at hadd
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hadd
  have hmono_gt : Monotone (fun m : ℕ ↦
      Set.Ici (posENNRealOfReal (z₂ + (m + 1 : ℝ)⁻¹) (by positivity))) := by
    intro m n hmn
    refine Ici_subset_Ici.mpr ((posENNRealOfReal_le_iff (by positivity) (by positivity)).mpr ?_)
    have h1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact add_le_add_right (inv_anti₀ (by positivity) h1) z₂
  have hiUnion_gt : (⋃ m : ℕ,
      Set.Ici (posENNRealOfReal (z₂ + (m + 1 : ℝ)⁻¹) (by positivity))) =
      Set.Ioi (posENNRealOfReal z₂ hz2_pos) := by
    ext z; simp only [mem_iUnion, mem_Ici, mem_Ioi]
    refine ⟨fun ⟨m, hm⟩ ↦ lt_of_lt_of_le
      ((posENNRealOfReal_lt_iff hz2_pos (by positivity)).mpr (by
        have : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
        linarith)) hm, fun hlt ↦ ?_⟩
    by_cases hzt : z.1 = ⊤
    · refine ⟨0, ?_⟩
      change ENNReal.ofReal (z₂ + ((0 : ℕ) + 1 : ℝ)⁻¹) ≤ z.1
      rw [hzt]; exact le_top
    · have hgt_real : z₂ < z.1.toReal :=
        (ENNReal.toReal_ofReal hz2_pos.le) ▸
          (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hzt).mpr hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt_real)
      refine ⟨m, ?_⟩
      change ENNReal.ofReal (z₂ + (m + 1 : ℝ)⁻¹) ≤ z.1
      rw [← ENNReal.ofReal_toReal hzt]
      exact ENNReal.ofReal_le_ofReal (by simp only [one_div] at hm; linarith)
  have htend_gt := tendsto_measure_iUnion_atTop (μ := (μ : Measure PosENNReal)) hmono_gt
  rw [hiUnion_gt] at htend_gt
  have hu_gt_sub : (u : ℝ≥0∞) - 2⁻¹ < (u : ℝ≥0∞) :=
    ENNReal.sub_lt_self (ENNReal.natCast_ne_top u) (by exact_mod_cast (by omega : u ≠ 0))
      (by norm_num)
  obtain ⟨m, hm⟩ := (htend_gt.eventually (lt_mem_nhds (hu_gt_sub.trans_le hIoi_ge))).exists
  have hm_int : (u : ℝ≥0∞) ≤ (μ : Measure PosENNReal)
      (Set.Ici (posENNRealOfReal (z₂ + (m + 1 : ℝ)⁻¹) (by positivity))) := by
    refine (half_sub_le_natCast_iff ?_).mp hm.le
    exact Or.inr (hμ_int.exists_eq_natCast measurableSet_Ici
      (isCompact_Ici_posENNRealOfReal _).measure_lt_top)
  have hge_u : z₂ + (m + 1 : ℝ)⁻¹ ≤ kthLargestAtom u μ := by
    by_contra hlt
    exact not_lt_of_ge hm_int ((kthLargestAtom_lt_iff_of_isIntegerValued hu hμ_int hμ_top
      (by positivity)).mp (not_le.mp hlt))
  have : 0 < (m + 1 : ℝ)⁻¹ := by positivity
  linarith

/-- **Modified Fréchet law of the maximal atom `Z_{(1)}`** (Theorem 1.9 `\label{thm:maxdegree}`,
eq. (803), and Remark 1.8 `\label{oss:max_degree}`): under `pppLaw α lam` (`0 < α`, `0 < lam`),
`Z_{(1)} = kthLargestAtom 1` has law `ProbabilityTheory.frechetScaleMeasure α (lam ^ (1 / α))`,
with CDF `P(Z_{(1)} ≤ x) = exp (-lam * x ^ (-α))` for all `x > 0`. -/
theorem hasLaw_kthLargestAtom_one {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ProbabilityTheory.HasLaw (kthLargestAtom 1)
      (ProbabilityTheory.frechetScaleMeasure α (lam ^ (1 / α)))
      (pppLaw α lam : Measure PPPSpace) := by
  let P : Measure PPPSpace := (pppLaw α lam : Measure PPPSpace)
  let s : ℝ := lam ^ (1 / α)
  have hs : 0 < s := rpow_pos_of_pos hlam _
  let _ : IsProbabilityMeasure (ProbabilityTheory.frechetScaleMeasure α s) :=
    ProbabilityTheory.isProbabilityMeasure_frechetScaleMeasure hα hs
  have hm : AEMeasurable (kthLargestAtom 1) P := (measurable_kthLargestAtom 1).aemeasurable
  let _ : IsProbabilityMeasure (P.map (kthLargestAtom 1)) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  refine ⟨hm, Measure.eq_of_cdf _ _ ?_⟩
  ext x
  rw [cdf_eq_real, Measure.real, Measure.map_apply (measurable_kthLargestAtom 1) measurableSet_Iic,
    ← Measure.real, ProbabilityTheory.cdf_frechetScaleMeasure_eq hα hs x]
  split_ifs with hx0
  · rw [measureReal_eq_zero_iff]
    exact measure_mono_null (fun μ (hle : kthLargestAtom 1 μ ≤ x) ↦
      show μ ∉ {μ : PPPSpace | 0 < kthLargestAtom 2 μ ∧ kthLargestAtom 2 μ < kthLargestAtom 1 μ}
        from fun ⟨hz2, hlt⟩ ↦ not_lt_of_ge (hle.trans hx0) (hz2.trans hlt))
      (ae_iff.mp (ae_kthLargestAtom_strictAnti hα hlam le_rfl))
  · have hx : 0 < x := not_le.mp hx0
    have hlt_prob (y : ℝ) (hy : 0 < y) :
        P.real {μ : PPPSpace | kthLargestAtom 1 μ < y} = Real.exp (-lam * y ^ (-α)) := by
      have hae_eq : ({μ : PPPSpace | kthLargestAtom 1 μ < y} : Set PPPSpace) =ᵐ[P]
          {μ : PPPSpace | (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal y hy)) = 0} := by
        filter_upwards [ae_isIntegerValued_pppLaw α lam, ae_singleton_top_eq_zero_pppLaw α lam]
          with μ hμ_int hμ_top
        simp only [kthLargestAtom_lt_iff_of_isIntegerValued le_rfl hμ_int hμ_top hy, Nat.cast_one]
        exact ⟨fun hlt ↦ by by_contra hne; exact not_le_of_gt hlt (hμ_int.one_le_apply hne),
          fun h0 ↦ show (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal y hy)) < 1 by
            rw [h0]; exact zero_lt_one⟩
      rw [Measure.real, measure_congr hae_eq]
      have hfin : pppIntensity α lam (Set.Ici (posENNRealOfReal y hy)) < ∞ := by
        rw [pppIntensity_Ici hα hlam hy]; exact ENNReal.ofReal_lt_top
      have hmS : Measurable (fun μ : PPPSpace ↦
          (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal y hy))) :=
        (Measure.measurable_coe measurableSet_Ici).comp LocallyFiniteMeasure.measurable_toMeasure
      have hlaw := (isPoissonRandomMeasure_pppLaw α lam).hasLaw measurableSet_Ici hfin
      have h0_eq : {μ : PPPSpace |
          (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal y hy)) = 0} =
          (fun μ : PPPSpace ↦ (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal y hy))) ⁻¹'
            {(0 : ℝ≥0∞)} := rfl
      rw [h0_eq, ← Measure.map_apply hmS (measurableSet_singleton _), hlaw.map_eq,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
      have hpre0 : ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(0 : ℝ≥0∞)}) = {0} := by ext k; simp
      have hrate_pos : 0 ≤ lam * y ^ (-α) := by positivity
      have hnn : (ENNReal.ofReal (lam * y ^ (-α))).toNNReal = Real.toNNReal (lam * y ^ (-α)) := rfl
      rw [hpre0, pppIntensity_Ici hα hlam hy, hnn, poissonMeasure_singleton,
        Real.coe_toNNReal _ hrate_pos, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
        div_one, ENNReal.toReal_ofReal (Real.exp_pos _).le, neg_mul]
    have hanti :
        Antitone (fun n : ℕ ↦ {μ : PPPSpace | kthLargestAtom 1 μ < x + (n + 1 : ℝ)⁻¹}) := by
      intro m n hmn μ (hμ : kthLargestAtom 1 μ < x + ((n : ℝ) + 1)⁻¹)
      have h1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      change kthLargestAtom 1 μ < x + ((m : ℝ) + 1)⁻¹
      linarith [inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1) h1]
    have hinter : (⋂ n : ℕ, {μ : PPPSpace | kthLargestAtom 1 μ < x + (n + 1 : ℝ)⁻¹}) =
        kthLargestAtom 1 ⁻¹' Set.Iic x := by
      ext μ; simp only [mem_iInter, mem_preimage, mem_Iic]
      refine ⟨fun hall ↦ ?_, fun hle n ↦ ?_⟩
      · have hlim : Tendsto (fun n : ℕ ↦ x + ((n : ℝ) + 1)⁻¹) atTop (𝓝 x) := by
          simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        exact ge_of_tendsto' hlim fun n ↦
          (show kthLargestAtom 1 μ < x + ((n : ℝ) + 1)⁻¹ from hall n).le
      · change kthLargestAtom 1 μ < x + ((n : ℝ) + 1)⁻¹
        have : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
    have htend_meas := tendsto_measure_iInter_atTop (μ := P)
      (fun n ↦ (measurableSet_lt (measurable_kthLargestAtom 1) measurable_const).nullMeasurableSet)
      hanti ⟨0, measure_ne_top P _⟩
    rw [hinter] at htend_meas
    have htend_real : Tendsto (fun n : ℕ ↦ P.real {μ : PPPSpace |
        kthLargestAtom 1 μ < x + (n + 1 : ℝ)⁻¹}) atTop
        (𝓝 (P.real (kthLargestAtom 1 ⁻¹' Set.Iic x))) :=
      (ENNReal.tendsto_toReal (measure_ne_top P _)).comp htend_meas
    simp_rw [fun n : ℕ ↦ hlt_prob (x + (n + 1 : ℝ)⁻¹) (by positivity)] at htend_real
    have htend_exp : Tendsto (fun n : ℕ ↦ Real.exp (-lam * (x + (n + 1 : ℝ)⁻¹) ^ (-α))) atTop
        (𝓝 (Real.exp (-lam * x ^ (-α)))) := by
      have harg : Tendsto (fun n : ℕ ↦ x + (n + 1 : ℝ)⁻¹) atTop (𝓝 x) := by
        simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      exact (Real.continuous_exp.tendsto _).comp
        (((continuousAt_rpow_const x (-α) (Or.inl hx.ne')).tendsto.comp harg).const_mul (-lam))
    rw [tendsto_nhds_unique htend_real htend_exp]
    congr 1
    rw [div_rpow hx.le hs.le, ← rpow_mul hlam.le,
      show 1 / α * -α = -1 by field_simp [hα.ne'], rpow_neg_one, div_inv_eq_mul,
      show -lam * x ^ (-α) = -(x ^ (-α) * lam) by ring]

/-- Explicit Fréchet CDF of `Z_{(1)}` (Theorem 1.9 eq. (803) and Remark 1.8 eq. (811)): for
`0 < α`, `0 < lam`, and `0 < x`, `P(Z_{(1)} ≤ x) = exp (-lam * x ^ (-α))`. -/
theorem measureReal_kthLargestAtom_one_le {α lam x : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hx : 0 < x) :
    (pppLaw α lam : Measure PPPSpace).real {μ : PPPSpace | kthLargestAtom 1 μ ≤ x} =
      Real.exp (-lam * x ^ (-α)) := by
  have hlaw := hasLaw_kthLargestAtom_one hα hlam
  have hs : 0 < lam ^ (1 / α) := rpow_pos_of_pos hlam _
  let _ : IsProbabilityMeasure (ProbabilityTheory.frechetScaleMeasure α (lam ^ (1 / α))) :=
    ProbabilityTheory.isProbabilityMeasure_frechetScaleMeasure hα hs
  change (pppLaw α lam : Measure PPPSpace).real (kthLargestAtom 1 ⁻¹' Set.Iic x) = _
  rw [Measure.real, ← Measure.map_apply (measurable_kthLargestAtom 1) measurableSet_Iic,
    hlaw.map_eq, ← Measure.real, ← cdf_eq_real,
    ProbabilityTheory.cdf_frechetScaleMeasure_of_pos hα hs hx]
  congr 1
  rw [div_rpow hx.le hs.le, ← rpow_mul hlam.le,
    show 1 / α * -α = -1 by field_simp [hα.ne'], rpow_neg_one, div_inv_eq_mul,
    show -(x ^ (-α) * lam) = -lam * x ^ (-α) by ring]

/-- **Remark 1.8, continuous part on `(0, 1)`**: for `0 < α < 1`,
`0 < lam`, and `y ∈ (0, 1)`, `P(h(Z_{(1)}) ≤ y) = exp (-lam * (h⁻¹(y)) ^ (-α))`. -/
theorem measureReal_degreeProfile_kthLargestAtom_one_le {α lam y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hy0 : 0 < y) (hy1 : y < 1) :
    (pppLaw α lam : Measure PPPSpace).real
        {μ : PPPSpace | degreeProfile α (kthLargestAtom 1 μ) ≤ y} =
      Real.exp (-lam * (degreeProfileInv α y) ^ (-α)) := by
  have hinv_pos : 0 < degreeProfileInv α y := by
    by_contra hle0
    have h0 : degreeProfile α (degreeProfileInv α y) = 0 := by
      simp [degreeProfile, hα0, hα1, not_lt.mp hle0]
    rw [degreeProfile_degreeProfileInv hα0 hα1 hy0.le hy1.le] at h0
    exact hy0.ne' h0
  have heq : {μ : PPPSpace | degreeProfile α (kthLargestAtom 1 μ) ≤ y} =
      {μ : PPPSpace | kthLargestAtom 1 μ ≤ degreeProfileInv α y} := by
    ext μ; exact degreeProfile_le_iff_le_degreeProfileInv hα0 hα1 (kthLargestAtom_nonneg 1 μ)
      hy0 hy1
  rw [heq, measureReal_kthLargestAtom_one_le hα0 hlam hinv_pos]

/-- **Remark 1.8, atom at `1`**: for `0 < α < 1` and `0 < lam`,
`P(h(Z_{(1)}) = 1) = 1 - exp (-lam)`. -/
theorem measureReal_degreeProfile_kthLargestAtom_one_eq_one {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    (pppLaw α lam : Measure PPPSpace).real
        {μ : PPPSpace | degreeProfile α (kthLargestAtom 1 μ) = 1} =
      1 - Real.exp (-lam) := by
  let P : Measure PPPSpace := (pppLaw α lam : Measure PPPSpace)
  have hlaw := hasLaw_kthLargestAtom_one hα0 hlam
  have hs : 0 < lam ^ (1 / α) := rpow_pos_of_pos hlam _
  let _ : IsProbabilityMeasure (ProbabilityTheory.frechetScaleMeasure α (lam ^ (1 / α))) :=
    ProbabilityTheory.isProbabilityMeasure_frechetScaleMeasure hα0 hs
  have hno_atom1 : ∀ᵐ μ : PPPSpace ∂P, kthLargestAtom 1 μ ≠ 1 := by
    rw [ae_iff, show {μ : PPPSpace | ¬ kthLargestAtom 1 μ ≠ 1} = kthLargestAtom 1 ⁻¹' {1} by
      ext μ; simp, ← Measure.map_apply (measurable_kthLargestAtom 1) (measurableSet_singleton 1),
      hlaw.map_eq]
    have : NullSingletonClass (ProbabilityTheory.frechetScaleMeasure α (lam ^ (1 / α))) :=
      ProbabilityTheory.nullSingletonClass_frechetScaleMeasure α (lam ^ (1 / α))
    exact measure_singleton 1
  have heq_iff (μ : PPPSpace) :
      degreeProfile α (kthLargestAtom 1 μ) = 1 ↔ 1 ≤ kthLargestAtom 1 μ := by
    refine ⟨fun heq ↦ ?_, fun hge ↦ degreeProfile_of_ge_one hα0 hα1 hge⟩
    by_contra hlt
    have hnn := kthLargestAtom_nonneg 1 μ
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0] at heq; simp [degreeProfile, hα0, hα1] at heq
    · exact (degreeProfile_mem_Ioo hα0 hα1 hpos (not_le.mp hlt)).2.ne heq
  simp_rw [heq_iff]
  have hae_gt : ({μ : PPPSpace | 1 ≤ kthLargestAtom 1 μ} : Set PPPSpace) =ᵐ[P]
      {μ : PPPSpace | kthLargestAtom 1 μ ≤ 1}ᶜ := by
    filter_upwards [hno_atom1] with μ hne
    simp only [mem_compl_iff]
    exact ⟨fun hle ↦ not_le.mpr (lt_of_le_of_ne hle (Ne.symm hne)), fun hnle ↦ (not_le.mp hnle).le⟩
  rw [Measure.real, measure_congr hae_gt, ← Measure.real,
    measureReal_compl (measurableSet_le (measurable_kthLargestAtom 1) measurable_const),
    probReal_univ, measureReal_kthLargestAtom_one_le hα0 hlam one_pos, one_rpow, mul_one]

end Papers.arxiv_2610_29564
