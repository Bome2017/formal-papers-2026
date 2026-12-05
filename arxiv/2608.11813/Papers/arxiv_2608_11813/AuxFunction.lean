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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
public import Papers.arxiv_2608_11813.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Analysis of the Auxiliary Function `f` and Critical Confinement Values

Formalizes Section 3 and Remarks 1–3 of *Confinement transitions in half-space constrained Riesz
gases* (`arXiv:2608.11813v1`): incomplete beta integral identities and limits, first and second
derivatives of `auxFunc`, Lemma 3.1 (asymptotics and unique maximum), `critPoint` and `critValue`,
Lemma 3.2 (hypergeometric Pfaff representation), and Remarks 1–3.

## Main declarations

- Section 1: `incompleteBeta_div_one_add_sq_eq`, `incompleteBeta_pos`,
  `hasDerivAt_incompleteBeta_div_one_add_sq`, `tendsto_incompleteBeta_zero_right`,
  `tendsto_incompleteBeta_completion_atTop`.
- Section 2: `auxFuncDeriv_eq_of_unit`, `hasDerivAt_auxFunc`, `auxFuncSecondDeriv`,
  `hasDerivAt_auxFuncDeriv`, `tendsto_auxFuncDeriv_atTop`.
- Section 3: `critPoint`, `critValue`, `tendsto_critValue_coulomb`, `auxFunc_strictMaxOn_Ici`,
  `auxFunc_eq_ordinaryHypergeometricPfaff`.
- Section 4: `critValue_coulomb`, `critValue_dim_one`, `wStar`, `wC`, `wStar_lt_wC`,
  `strictMono_critValue_coulomb`, `one_le_critValue_coulomb`, `tendsto_critValue_coulomb_atTop`.

## Source correspondence

- `main.tex` (`arXiv:2608.11813v1`): `eq:critical point incomplete
  beta`, `eq:a critical incomplete beta`, `def of critical value Coulomb`,
  `def of critical value d=1`, `eq:true w^*(s)`, `Rem_support bdy`, `lem: property f(x)`,
  `eq:Beta completion`, `eq:Beta to zero`, `eq:incomplete Beta integral`, `eq:f''(x)`,
  `eq:f(x) maximum characterisation`, `a critical value in terms of max f`,
  `Rem_critical special`, and `lem:f(x) hypergeometric` (`eq:f(x) hypergeometric`).
-/

public section

namespace Papers.arxiv_2608_11813

open MeasureTheory Set Filter
open scoped Topology

/-! ### 1. Incomplete Beta Integral Identities and Asymptotics -/

private lemma nat_one_le {d : ℕ} (hd : 1 ≤ d) : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
private lemma rpow_sq_mul {x : ℝ} (hx : 0 < x) (a : ℝ) : (x ^ 2) ^ a = x ^ (2 * a) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
private lemma rpow_add_eq {x a b c : ℝ} (hx : 0 < x) (h : a + b = c) : x ^ a * x ^ b = x ^ c := by
  rw [← Real.rpow_add hx, h]
private lemma rpow_neg_two_eq {x : ℝ} (hx : 0 ≤ x) : (x ^ 2)⁻¹ = x ^ (-2 : ℝ) := by
  rw [Real.rpow_neg hx, Real.rpow_two]
private lemma mul_rpow_neg_add_two {x C s : ℝ} (hx : 0 < x) :
    C * x ^ (-(s + 2)) = x ^ (-s) * (C * (x ^ 2)⁻¹) := by
  rw [rpow_neg_two_eq hx.le, mul_left_comm, rpow_add_eq hx (by ring : -s + (-2 : ℝ) = -(s + 2))]
private lemma rpow_neg_one_mul {x a b : ℝ} (hx : 0 < x) (h : -1 + a = b) :
    x⁻¹ * x ^ a = x ^ b := by rw [← Real.rpow_neg_one x, rpow_add_eq hx h]
private lemma one_add_sq_rpow_add_one (x r : ℝ) :
    (1 + x ^ 2) ^ (r + 1) = (1 + x ^ 2) * (1 + x ^ 2) ^ r := by
  rw [Real.rpow_add_one (by positivity), mul_comm]
private lemma mul_one_add_sq_rpow_eq {x r : ℝ} (hx : 0 < x) :
    (1 + x ^ 2) ^ r = x ^ (2 * r) * (1 + (x ^ 2)⁻¹) ^ r := by
  rw [show 1 + x ^ 2 = x ^ 2 * (1 + (x ^ 2)⁻¹) by field_simp [(sq_pos_of_pos hx).ne']; ring,
    Real.mul_rpow (sq_nonneg x) (by positivity), rpow_sq_mul hx]
private lemma one_add_sq_mul_pos {x u : ℝ} (hu : 0 ≤ u) : 0 < 1 + x ^ 2 * u := by
  nlinarith [sq_nonneg x]
private lemma rpow_one_add_sq_mul_le_one {x u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    (1 + x ^ 2 * u) ^ (-r) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg x]) (by linarith)
private lemma integral_rpow_unit' {α : ℝ} (hα : α < 1) :
    ∫ u in (0 : ℝ)..1, u ^ (-α) = 1 / (1 - α) := by
  rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
  congr 1; ring
private lemma intervalIntegrable_unit_kernel {d : ℕ} {s : ℝ} (hs : s < (d : ℝ) - 1) (x : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (-rieszAlpha d s) *
      (1 + x ^ 2 * u) ^ (-(((d : ℝ) - 1) / 2))) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow'
    (by linarith [rieszAlpha_lt_one hs])).mul_continuousOn
    ((by fun_prop : ContinuousOn (fun u : ℝ ↦ 1 + x ^ 2 * u) (uIcc 0 1)).rpow_const fun u hu ↦
      Or.inl (by rw [uIcc_of_le zero_le_one] at hu; exact (one_add_sq_mul_pos hu.1).ne'))
private lemma image_div_one_sub_Ioo_zero {x : ℝ} (hx : 0 < x) :
    (fun u : ℝ ↦ u / (1 - u)) '' Ioo (0 : ℝ) (x ^ 2 / (1 + x ^ 2)) = Ioo 0 (x ^ 2) := by
  have hden : 0 < 1 + x ^ 2 := by positivity
  ext v; simp only [mem_image, mem_Ioo]; refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    have h1u : 0 < 1 - u := by linarith [(div_lt_one hden).mpr (by linarith : x ^ 2 < 1 + x ^ 2)]
    rw [lt_div_iff₀ hden] at hu1; exact ⟨div_pos hu0 h1u, (div_lt_iff₀ h1u).mpr (by nlinarith)⟩
  · rintro ⟨hv0, hv1⟩; have h1v : 0 < 1 + v := by linarith
    refine ⟨v / (1 + v), ⟨div_pos hv0 h1v, (div_lt_div_iff₀ h1v hden).mpr (by nlinarith)⟩, ?_⟩
    rw [show 1 - v / (1 + v) = 1 / (1 + v) by field_simp [h1v.ne']; ring]; field_simp [h1v.ne']

/-- First integral representation of `incompleteBeta` at `x ^ 2 / (1 + x ^ 2)`. -/
theorem incompleteBeta_div_one_add_sq_eq (d : ℕ) (s : ℝ) {x : ℝ} (hx : 0 < x) :
    incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2) (x ^ 2 / (1 + x ^ 2)) =
      ∫ v in (0 : ℝ)..(x ^ 2), v ^ (-rieszAlpha d s) * (1 + v) ^ (-(((d : ℝ) - 1) / 2)) := by
  have hx2 := sq_pos_of_pos hx; have hden : 0 < 1 + x ^ 2 := by positivity
  have hz1 : x ^ 2 / (1 + x ^ 2) < 1 := (div_lt_one hden).mpr (by linarith)
  rw [incompleteBeta_def, intervalIntegral.integral_of_le (div_nonneg hx2.le hden.le),
    intervalIntegral.integral_of_le hx2.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, ← image_div_one_sub_Ioo_zero hx,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ (TauCeti.hasDerivAt_div_one_sub (hu.2.trans hz1).ne).hasDerivWithinAt)
      (TauCeti.strictMonoOn_div_one_sub.injOn.mono fun u hu ↦ hu.2.trans hz1)]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [show -rieszAlpha d s = ((d : ℝ) - s - 1) / 2 - 1 by rw [rieszAlpha_def]; ring,
    show -(((d : ℝ) - 1) / 2) = -(((d : ℝ) - s - 1) / 2 + s / 2) by ring,
    TauCeti.abs_deriv_smul_one_add_rpow _ _ (hu.2.trans hz1)]

/-- Unit-interval integral for `incompleteBeta` at `x ^ 2 / (1 + x ^ 2)`. -/
theorem incompleteBeta_div_one_add_sq_eq_unit (d : ℕ) (s : ℝ) {x : ℝ} (hx : 0 < x) :
    incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2) (x ^ 2 / (1 + x ^ 2)) =
      x ^ (2 - 2 * rieszAlpha d s) * ∫ u in (0 : ℝ)..1,
        u ^ (-rieszAlpha d s) * (1 + x ^ 2 * u) ^ (-(((d : ℝ) - 1) / 2)) := by
  have hx2 := sq_pos_of_pos hx
  have hcomp := (intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := x ^ 2)
    (fun v : ℝ ↦ v ^ (-rieszAlpha d s) * (1 + v) ^ (-(((d : ℝ) - 1) / 2))) hx2.ne').symm
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [incompleteBeta_div_one_add_sq_eq d s hx,
    ← mul_inv_cancel_left₀ hx2.ne' (∫ v in (0 : ℝ).._, _), hcomp,
    ← rpow_add_eq hx (by ring : 2 + 2 * -rieszAlpha d s = 2 - 2 * rieszAlpha d s),
    Real.rpow_two, ← rpow_sq_mul hx, mul_assoc,
    ← intervalIntegral.integral_const_mul ((x ^ 2) ^ (-rieszAlpha d s))]
  refine congr_arg (x ^ 2 * ·) (intervalIntegral.integral_congr fun u hu ↦ ?_)
  rw [uIcc_of_le zero_le_one] at hu; rw [Real.mul_rpow hx2.le hu.1, mul_assoc]
private lemma incompleteBeta_dim_one {s x : ℝ} (hs : s < 0) (hx : 0 < x) :
    incompleteBeta (-s / 2) (s / 2) (x ^ 2 / (1 + x ^ 2)) = -(2 / s) * x ^ (-s) := by
  have hα : rieszAlpha 1 s = s / 2 + 1 := by rw [rieszAlpha_def]; push_cast; ring
  rw [show -s / 2 = (((1 : ℕ) : ℝ) - s - 1) / 2 by push_cast; ring,
    incompleteBeta_div_one_add_sq_eq 1 s hx]
  simp_rw [Nat.cast_one, sub_self, zero_div, neg_zero, Real.rpow_zero, mul_one]
  rw [integral_rpow (Or.inl (by rw [hα]; linarith)), Real.zero_rpow (by rw [hα]; linarith),
    sub_zero, show -rieszAlpha 1 s + 1 = -s / 2 by rw [hα]; ring, rpow_sq_mul hx,
    show 2 * (-s / 2) = -s by ring]; field_simp [hs.ne]

/-- Positivity of `incompleteBeta p q z` for `p > 0` and `z ∈ (0, 1)`. -/
theorem incompleteBeta_pos {p q z : ℝ} (hp : 0 < p) (hz0 : 0 < z) (hz1 : z < 1) :
    0 < incompleteBeta p q z := by
  rw [incompleteBeta_def, intervalIntegral.integral_of_le hz0.le,
    setIntegral_pos_iff_support_of_nonneg_ae]
  · exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
      (measure_mono fun u (hu : u ∈ Ioo 0 z) ↦ ⟨(mul_pos (Real.rpow_pos_of_pos hu.1 _)
        (Real.rpow_pos_of_pos (by linarith [hu.2]) _)).ne', ⟨hu.1, hu.2.le⟩⟩)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (by linarith [hu.2]) _)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hz0.le).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
        ((by fun_prop : ContinuousOn (fun u : ℝ ↦ 1 - u) (uIcc 0 z)).rpow_const fun u hu ↦
          Or.inl (by rw [uIcc_of_le hz0.le] at hu; linarith [hu.2])))
private lemma integrable_beta2 {d : ℕ} {s b : ℝ} (hs : s < (d : ℝ) - 1) (hb : 0 ≤ b) :
    IntervalIntegrable (fun v : ℝ ↦ v ^ (-rieszAlpha d s) * (1 + v) ^ (-(((d : ℝ) - 1) / 2)))
      volume 0 b := (intervalIntegral.intervalIntegrable_rpow'
    (by linarith [rieszAlpha_lt_one hs])).mul_continuousOn ((by fun_prop : ContinuousOn
      (fun v : ℝ ↦ 1 + v) (uIcc 0 b)).rpow_const fun v hv ↦
      Or.inl (by rw [uIcc_of_le hb] at hv; linarith [hv.1]))

/-- Derivative of `x ↦ incompleteBeta ((d - s - 1) / 2) (s / 2) (x ^ 2 / (1 + x ^ 2))`
on `x > 0`. -/
theorem hasDerivAt_incompleteBeta_div_one_add_sq {d : ℕ} {s x : ℝ}
    (hs_high : s < (d : ℝ) - 1) (hx : 0 < x) : HasDerivAt
    (fun t : ℝ ↦ incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2) (t ^ 2 / (1 + t ^ 2)))
    (2 * x ^ (1 - 2 * rieszAlpha d s) * (1 + x ^ 2) ^ (-(((d : ℝ) - 1) / 2))) x := by
  let g : ℝ → ℝ := fun v ↦ v ^ (-rieszAlpha d s) * (1 + v) ^ (-(((d : ℝ) - 1) / 2))
  have hx2 := sq_pos_of_pos hx; have hg : ∀ v : ℝ, 0 < v → ContinuousAt g v := fun v hv ↦
    (Real.continuousAt_rpow_const _ _ (Or.inl hv.ne')).mul
      ((by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 + t) v).rpow_const (Or.inl (by positivity)))
  refine ((HasDerivAt.comp (h₂ := fun v ↦ ∫ t in (0 : ℝ)..v, g t) (h := fun t : ℝ ↦ t ^ 2) x
    (intervalIntegral.integral_hasDerivAt_right (integrable_beta2 hs_high hx2.le)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hg (x ^ 2) hx2) (hg _ hx2))
    (by simpa using hasDerivAt_pow 2 x)).congr_of_eventuallyEq (eventually_of_mem
      (isOpen_Ioi.mem_nhds hx) fun t ht ↦ incompleteBeta_div_one_add_sq_eq d s ht)).congr_deriv ?_
  have hpow : (x ^ 2) ^ (-rieszAlpha d s) * x = x ^ (1 - 2 * rieszAlpha d s) := by
    rw [rpow_sq_mul hx, ← Real.rpow_add_one hx.ne']; congr 1; ring
  dsimp only [g]; linear_combination 2 * (1 + x ^ 2) ^ (-(((d : ℝ) - 1) / 2)) * hpow

/-- Small-argument limit of `incompleteBeta` as `x → 0+`. -/
theorem tendsto_incompleteBeta_zero_right {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_high : s < (d : ℝ) - 1) : Tendsto (fun x : ℝ ↦ x ^ (2 * rieszAlpha d s - 2) *
      incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2) (x ^ 2 / (1 + x ^ 2)))
      (𝓝[>] 0) (𝓝 (1 / (1 - rieszAlpha d s))) := by
  have hlim : Tendsto (fun x : ℝ ↦ ∫ u in Ioc (0 : ℝ) 1, u ^ (-rieszAlpha d s) *
      (1 + x ^ 2 * u) ^ (-(((d : ℝ) - 1) / 2))) (𝓝[>] 0)
      (𝓝 (∫ u in Ioc (0 : ℝ) 1, u ^ (-rieszAlpha d s))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ u ^ (-rieszAlpha d s))
      (Eventually.of_forall fun _ ↦ ((measurable_id.pow_const _).mul ((measurable_const.add
        (measurable_const.mul measurable_id)).pow_const _)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
          (Real.rpow_nonneg (one_add_sq_mul_pos hu.1.le).le _))]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _)
          (rpow_one_add_sq_mul_le_one hu.1.le (by linarith [nat_one_le hd])))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [rieszAlpha_lt_one hs_high]))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
    simpa using (((by fun_prop : ContinuousAt (fun x : ℝ ↦ 1 + x ^ 2 * u) 0).rpow_const
      (p := -(((d : ℝ) - 1) / 2)) (Or.inl (by norm_num))).const_mul
      (u ^ (-rieszAlpha d s))).tendsto.mono_left nhdsWithin_le_nhds
  rw [← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow_unit' (rieszAlpha_lt_one hs_high)] at hlim
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [incompleteBeta_div_one_add_sq_eq_unit d s hx, ← mul_assoc, rpow_add_eq hx (by ring :
    2 * rieszAlpha d s - 2 + (2 - 2 * rieszAlpha d s) = 0), Real.rpow_zero, one_mul,
    intervalIntegral.integral_of_le zero_le_one]
private lemma one_sub_one_add_rpow_neg_le {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    1 - (1 + t) ^ (-r) ≤ r * t := by
  rw [Real.rpow_def_of_pos (by linarith)]
  nlinarith [Real.add_one_le_exp (Real.log (1 + t) * (-r)),
    Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)]

/-- Large-argument completion limit of `incompleteBeta`. -/
theorem tendsto_incompleteBeta_completion_atTop {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < (d : ℝ) - 1) : Tendsto (fun x : ℝ ↦ (s / 2) *
      incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2) (x ^ 2 / (1 + x ^ 2)) + x ^ (-s))
      atTop (𝓝 (quadConst (d - 1) s * ((d : ℝ) - 1) / (s + 2))) := by
  by_cases hd1 : d = 1
  · subst hd1; simp only [Nat.cast_one, sub_self, mul_zero, zero_div]
    refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hs0 : s < 0 := by push_cast at hs_high; linarith
    rw [show ((1 : ℝ) - s - 1) / 2 = -s / 2 by ring, incompleteBeta_dim_one hs0 hx]
    field_simp [hs0.ne]; ring
  · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    set p := ((d : ℝ) - s - 1) / 2; set q := s / 2
    have ⟨hp, hpq_eq⟩ : 0 < p ∧ p + q = ((d : ℝ) - 1) / 2 :=
      ⟨div_pos (by linarith) two_pos, by dsimp [p, q]; ring⟩
    have ⟨hq1_pos, hpq_pos⟩ : 0 < q + 1 ∧ 0 < p + q :=
      ⟨by dsimp [q]; linarith, hpq_eq ▸ div_pos (by linarith) two_pos⟩
    have hG_id : ∀ x : ℝ, 0 < x → q * incompleteBeta p q (x ^ 2 / (1 + x ^ 2)) + x ^ (-s) =
        (p + q) * (∫ v in (0 : ℝ)..(x ^ 2), v ^ (p - 1) * (1 + v) ^ (-(p + (q + 1)))) +
          (x ^ (-s) - (x ^ 2) ^ p * (1 + x ^ 2) ^ (-(p + q))) := fun x hx ↦ by
      have hx2 := sq_pos_of_pos hx
      have hint (r : ℝ) : IntervalIntegrable (fun v ↦ v ^ (p - 1) * (1 + v) ^ r) volume 0
          (x ^ 2) := (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
        ((by fun_prop : ContinuousOn (fun v : ℝ ↦ 1 + v) (uIcc 0 (x ^ 2))).rpow_const fun v hv ↦
          Or.inl (by rw [uIcc_of_le hx2.le] at hv; linarith [hv.1]))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx2.le
        ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp.le).mul ((by fun_prop : ContinuousOn
          (fun v : ℝ ↦ 1 + v) (Icc 0 (x ^ 2))).rpow_const fun v hv ↦ Or.inl (by linarith [hv.1])))
        (fun v hv ↦ by
          have h1v : 0 < 1 + v := by linarith [hv.1]
          refine ((Real.hasDerivAt_rpow_const (x := v) (p := p) (Or.inl hv.1.ne')).mul
            (((hasDerivAt_id' v).const_add 1).rpow_const (p := -(p + q))
              (Or.inl h1v.ne'))).congr_deriv ?_
          rw [show -(p + q) - 1 = -(p + (q + 1)) by ring, ← rpow_add_eq hv.1 (sub_add_cancel p 1),
            ← rpow_add_eq h1v (by ring : -(p + (q + 1)) + 1 = -(p + q)), Real.rpow_one,
            Real.rpow_one]; ring)
        (((hint (-(p + q))).const_mul (-q)).add ((hint (-(p + (q + 1)))).const_mul (p + q)))
      have hB := incompleteBeta_div_one_add_sq_eq d s hx
      simp_rw [show -rieszAlpha d s = p - 1 by dsimp [p]; rw [rieszAlpha_def]; ring,
        ← hpq_eq] at hB
      simp only [Pi.mul_apply, id_eq, Real.zero_rpow hp.ne', zero_mul, sub_zero, ← hB,
        intervalIntegral.integral_add ((hint _).const_mul (-q)) ((hint _).const_mul (p + q)),
        intervalIntegral.integral_const_mul] at hftc; linarith
    have herr_lim : Tendsto (fun x : ℝ ↦ x ^ (-s) - (x ^ 2) ^ p * (1 + x ^ 2) ^ (-(p + q)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using (tendsto_rpow_neg_atTop
        (by linarith : 0 < s + 2)).const_mul (p + q) :
          Tendsto (fun x : ℝ ↦ (p + q) * x ^ (-(s + 2))) atTop (𝓝 0))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; have hx2 := sq_pos_of_pos hx
      rw [show x ^ (-s) - (x ^ 2) ^ p * (1 + x ^ 2) ^ (-(p + q)) =
          x ^ (-s) * (1 - (1 + (x ^ 2)⁻¹) ^ (-(p + q))) by
        rw [mul_one_add_sq_rpow_eq hx, rpow_sq_mul hx, ← mul_assoc,
          rpow_add_eq hx (by dsimp [p, q]; ring : 2 * p + 2 * -(p + q) = -s)]; ring,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _),
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [inv_pos.mpr hx2]) (by linarith))), mul_rpow_neg_add_two hx]
      exact mul_le_mul_of_nonneg_left (one_sub_one_add_rpow_neg_le hpq_pos.le
        (inv_nonneg.mpr hx2.le)) (Real.rpow_nonneg hx.le _)
    have hconst : (p + q) * ProbabilityTheory.beta p (q + 1) =
        quadConst (d - 1) s * ((d : ℝ) - 1) / (s + 2) := by
      rw [ProbabilityTheory.beta, quadConst_def, Nat.cast_sub hd, Nat.cast_one,
        show p + (q + 1) = (p + q) + 1 by ring, show ((d : ℝ) - 1 - s) / 2 = p by dsimp [p]; ring,
        show s / 2 + 2 = (q + 1) + 1 by dsimp [q]; ring, show ((d : ℝ) - 1) / 2 + 1 =
          (p + q) + 1 by rw [hpq_eq], Real.Gamma_add_one hpq_pos.ne',
        Real.Gamma_add_one hq1_pos.ne', show q + 1 = (s + 2) / 2 by dsimp [q]; ring, hpq_eq]
      field_simp [(Real.Gamma_pos_of_pos hpq_pos).ne', (by linarith : s + 2 ≠ 0),
        (by linarith : (d : ℝ) - 1 ≠ 0)]
    have hlim := (((TauCeti.integral_rpow_mul_one_add_rpow hp hq1_pos ▸
      (intervalIntegral_tendsto_integral_Ioi 0
        (TauCeti.integrableOn_rpow_mul_one_add_rpow hp hq1_pos) tendsto_id).comp
        (tendsto_pow_atTop two_ne_zero)).const_mul (p + q)).add herr_lim).congr'
      (eventually_of_mem (eventually_gt_atTop (0 : ℝ)) fun x hx ↦ (hG_id x hx).symm)
    rwa [add_zero, hconst] at hlim

/-! ### 2. First and Second Derivatives and Large-Argument Behavior -/

private lemma hasDerivAt_one_add_sq_rpow (x r : ℝ) : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ r)
    (r * (1 + x ^ 2) ^ (r - 1) * (2 * x)) x :=
  (((hasDerivAt_pow 2 x).const_add 1).rpow_const (Or.inl (by positivity))).congr_deriv
    (by push_cast; ring)

/-- Unit-interval integral representation of `auxFuncDeriv d s x` for `x > 0`. -/
theorem auxFuncDeriv_eq_of_unit (d : ℕ) (s : ℝ) {x : ℝ} (hx : 0 < x) : auxFuncDeriv d s x =
    x ^ (-2 * rieszAlpha d s) * (1 + x ^ 2) ^ (-(((d : ℝ) - 3) / 2)) +
      (s / 2 * x ^ (2 - 2 * rieszAlpha d s) - rieszAlpha d s * x ^ (-2 * rieszAlpha d s)) *
        (∫ u in (0 : ℝ)..1, u ^ (-rieszAlpha d s) *
          (1 + x ^ 2 * u) ^ (-(((d : ℝ) - 1) / 2))) - quadConst (d - 1) s := by
  rw [auxFuncDeriv_def, incompleteBeta_div_one_add_sq_eq_unit d s hx, ← mul_assoc, sub_mul,
    div_eq_mul_inv (rieszAlpha d s), mul_assoc (rieszAlpha d s), mul_comm (x ^ 2)⁻¹,
    ← div_eq_mul_inv, show x ^ (2 - 2 * rieszAlpha d s) / x ^ 2 = x ^ (-2 * rieszAlpha d s) by
      rw [← Real.rpow_two, ← Real.rpow_sub hx]; congr 1; ring]

/-- First derivative of `auxFunc d s` on `x > 0` for `d ≥ 1` and `s < d - 1`. -/
theorem hasDerivAt_auxFunc {d : ℕ} (_hd : 1 ≤ d) {s x : ℝ} (hs_high : s < (d : ℝ) - 1)
    (hx : 0 < x) : HasDerivAt (auxFunc d s) (auxFuncDeriv d s x) x := by
  set α := rieszAlpha d s
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 - 2 * α)) ((1 - 2 * α) * x ^ (-2 * α)) x :=
    (Real.hasDerivAt_rpow_const (p := 1 - 2 * α) (Or.inl hx.ne')).congr_deriv
      (by rw [show 1 - 2 * α - 1 = -2 * α by ring])
  have h3 : HasDerivAt (fun t : ℝ ↦ s / 2 * t + α / t) (s / 2 - α / x ^ 2) x :=
    (((hasDerivAt_id' x).const_mul (s / 2)).add
      ((hasDerivAt_const x α).div (hasDerivAt_id' x) hx.ne')).congr_deriv (by ring)
  refine (((h1.mul (hasDerivAt_one_add_sq_rpow x (-(((d : ℝ) - 3) / 2)))).add
    (h3.mul (hasDerivAt_incompleteBeta_div_one_add_sq hs_high hx))).sub
    (((hasDerivAt_id' x).const_mul (quadConst (d - 1) s)).congr_deriv (mul_one _)))
    |>.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hx)
      fun t ht ↦ auxFunc_of_ne_zero d s ht.ne') |>.congr_deriv ?_
  rw [auxFuncDeriv_def, show -(((d : ℝ) - 3) / 2) - 1 = -(((d : ℝ) - 1) / 2) by ring,
    show -(((d : ℝ) - 3) / 2) = -(((d : ℝ) - 1) / 2) + 1 by ring, one_add_sq_rpow_add_one,
    div_eq_mul_inv α x]; set E := (1 + x ^ 2) ^ (-(((d : ℝ) - 1) / 2))
  have hpow1 : x ^ (1 - 2 * α) * x = x ^ (-2 * α) * x ^ 2 := by
    rw [← Real.rpow_add_one hx.ne', ← Real.rpow_two, ← Real.rpow_add hx]; congr 1; ring
  have hb := rpow_neg_one_mul hx (by ring : -1 + (1 - 2 * α) = -2 * α)
  linear_combination -((d : ℝ) - 3) * E * hpow1 + E * (s * hpow1 + 2 * α * hb) -
    x ^ 2 * x ^ (-2 * α) * E * (by dsimp [α]; rw [rieszAlpha_def]; ring : 2 * α = s - d + 3)

/-- Explicit expression for the second derivative `f''(x)` on `(0, ∞)`. -/
noncomputable def auxFuncSecondDeriv (d : ℕ) (s x : ℝ) : ℝ :=
  -2 * rieszAlpha d s * x ^ (-1 - 2 * rieszAlpha d s) * (1 + x ^ 2) ^ (-(((d : ℝ) - 1) / 2)) *
    (2 - ∫ u in (0 : ℝ)..1, u ^ (-rieszAlpha d s) *
      ((1 + x ^ 2) / (1 + x ^ 2 * u)) ^ (((d : ℝ) - 1) / 2))

/-- Definitional unfolding of `auxFuncSecondDeriv`. -/
theorem auxFuncSecondDeriv_def (d : ℕ) (s x : ℝ) : auxFuncSecondDeriv d s x =
    -2 * rieszAlpha d s * x ^ (-1 - 2 * rieszAlpha d s) * (1 + x ^ 2) ^ (-(((d : ℝ) - 1) / 2)) *
      (2 - ∫ u in (0 : ℝ)..1, u ^ (-rieszAlpha d s) *
        ((1 + x ^ 2) / (1 + x ^ 2 * u)) ^ (((d : ℝ) - 1) / 2)) := by rfl

/-- Second derivative of `auxFunc` on `x > 0` for `d ≥ 1` and `s < d - 1`. -/
theorem hasDerivAt_auxFuncDeriv {d : ℕ} (_hd : 1 ≤ d) {s x : ℝ} (hs_high : s < (d : ℝ) - 1)
    (hx : 0 < x) : HasDerivAt (auxFuncDeriv d s) (auxFuncSecondDeriv d s x) x := by
  set α := rieszAlpha d s; have hx2 : 0 < 1 + x ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (-2 * α)) ((-2 * α) * x ^ (-1 - 2 * α)) x :=
    (Real.hasDerivAt_rpow_const (p := -2 * α) (Or.inl hx.ne')).congr_deriv (by congr 2; ring)
  have h3 : HasDerivAt (fun t : ℝ ↦ s / 2 - α / t ^ 2) (2 * α / x ^ 3) x :=
    ((hasDerivAt_const x (s / 2)).sub ((hasDerivAt_const x α).div (hasDerivAt_pow 2 x)
      (sq_pos_of_pos hx).ne')).congr_deriv (by field_simp [hx.ne']; ring)
  refine (((((h1.mul (hasDerivAt_one_add_sq_rpow x (-(((d : ℝ) - 3) / 2)))).add
    (h3.mul (hasDerivAt_incompleteBeta_div_one_add_sq hs_high hx))).sub
    (hasDerivAt_const x (quadConst (d - 1) s))).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by rw [auxFuncDeriv_def]; rfl))).congr_deriv ?_
  rw [auxFuncSecondDeriv_def]
  have hI_rel : (1 + x ^ 2) ^ (-(((d : ℝ) - 1) / 2)) * ∫ u in (0 : ℝ)..1, u ^ (-α) *
        ((1 + x ^ 2) / (1 + x ^ 2 * u)) ^ (((d : ℝ) - 1) / 2) =
      ∫ u in (0 : ℝ)..1, u ^ (-α) * (1 + x ^ 2 * u) ^ (-(((d : ℝ) - 1) / 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu; have h1xu := one_add_sq_mul_pos (x := x) hu.1
    rw [Real.div_rpow hx2.le h1xu.le, Real.rpow_neg hx2.le, Real.rpow_neg h1xu.le, div_eq_mul_inv]
    field_simp [(Real.rpow_pos_of_pos hx2 _).ne']
  have hBx : (2 * α / x ^ 3) *
        incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2) (x ^ 2 / (1 + x ^ 2)) =
      2 * α * x ^ (-1 - 2 * α) * (1 + x ^ 2) ^ (-(((d : ℝ) - 1) / 2)) * ∫ u in (0 : ℝ)..1,
        u ^ (-α) * ((1 + x ^ 2) / (1 + x ^ 2 * u)) ^ (((d : ℝ) - 1) / 2) := by
    have hx3 : x ^ (2 - 2 * α) = x ^ (-1 - 2 * α) * x ^ 3 := by
      rw [← Real.rpow_natCast x 3, ← Real.rpow_add hx]; congr 1; norm_num; ring
    rw [incompleteBeta_div_one_add_sq_eq_unit d s hx, ← hI_rel, hx3]; field_simp [hx.ne']
  rw [show -(((d : ℝ) - 3) / 2) - 1 = -(((d : ℝ) - 1) / 2) by ring,
    show -(((d : ℝ) - 3) / 2) = -(((d : ℝ) - 1) / 2) + 1 by ring, one_add_sq_rpow_add_one]
  set E := (1 + x ^ 2) ^ (-(((d : ℝ) - 1) / 2))
  have ha : x ^ (1 - 2 * α) = x ^ (-1 - 2 * α) * x ^ 2 := by
    rw [← Real.rpow_two, rpow_add_eq hx (by ring : -1 - 2 * α + 2 = 1 - 2 * α)]
  have hpow1 : x ^ (-2 * α) * x = x ^ (-1 - 2 * α) * x ^ 2 := by
    rw [← ha, ← Real.rpow_add_one hx.ne']; congr 1; ring
  linear_combination hBx - ((d : ℝ) - 3) * E * hpow1 +
    E * (s * ha - 2 * α * div_eq_of_eq_mul (pow_ne_zero 2 hx.ne') ha) -
    x ^ 2 * x ^ (-1 - 2 * α) * E * (by dsimp [α]; rw [rieszAlpha_def]; ring : 2 * α = s - d + 3)
private lemma quadConst_sub_one_pos {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s < (d : ℝ) - 1) : 0 < quadConst (d - 1) s :=
  quadConst_pos (by linarith [nat_one_le hd])
    (by rw [Nat.cast_sub hd, Nat.cast_one]; exact hs_high)
private lemma tendsto_inv_sq_mul_incompleteBeta_atTop {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < (d : ℝ) - 1) : Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹ *
      incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2) (x ^ 2 / (1 + x ^ 2))) atTop (𝓝 0) := by
  have hd1 := nat_one_le hd; set α := rieszAlpha d s; set q := max (-(1 / 2 : ℝ)) (-s / 2 - 1)
  have hq_low : -1 < q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq_exp : 0 < 2 - 2 * (q + 1) := by
    linarith [max_lt (by norm_num : -(1 / 2 : ℝ) < 0) (by linarith : -s / 2 - 1 < 0)]
  let g : ℝ → ℝ := fun v ↦ v ^ (-α) * (1 + v) ^ (-(((d : ℝ) - 1) / 2))
  let C₀ := ∫ v in (0 : ℝ)..1, g v
  refine squeeze_zero' ?_ ?_ (by simpa [mul_zero, add_zero] using ((tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop two_ne_zero)).const_mul C₀).add ((tendsto_rpow_neg_atTop
      hq_exp).const_mul (q + 1)⁻¹) :
    Tendsto (fun x ↦ C₀ * (x ^ 2)⁻¹ + (q + 1)⁻¹ * x ^ (-(2 - 2 * (q + 1)))) atTop (𝓝 0))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [incompleteBeta_div_one_add_sq_eq d s hx]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg x)) (intervalIntegral.integral_nonneg
      (sq_nonneg x) fun v hv ↦ mul_nonneg (Real.rpow_nonneg hv.1 _)
      (Real.rpow_nonneg (by linarith [hv.1]) _))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1; have hx : 0 < x := by linarith
    have h1x := (integrable_beta2 hs_high (sq_nonneg x)).mono_set
      (uIcc_subset_uIcc (by rw [uIcc_of_le (sq_nonneg x)]; exact ⟨zero_le_one, hx2⟩)
        right_mem_uIcc)
    have hmono_int : ∫ v in (1 : ℝ)..(x ^ 2), g v ≤ (q + 1)⁻¹ * x ^ (2 * (q + 1)) := by
      refine (intervalIntegral.integral_mono_on hx2 h1x
        (intervalIntegral.intervalIntegrable_rpow' hq_low) fun v hv ↦ ?_).trans ?_
      · have hv0 : 0 < v := by linarith [hv.1]
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hv0 (by linarith)
          (by linarith)) (Real.rpow_nonneg hv0.le _)).trans ?_
        rw [← Real.rpow_add hv0, show -α + -(((d : ℝ) - 1) / 2) = -s / 2 - 1 by
          dsimp [α]; rw [rieszAlpha_def]; ring]
        exact Real.rpow_le_rpow_of_exponent_le hv.1 (le_max_right _ _)
      · rw [integral_rpow (Or.inl hq_low), Real.one_rpow, rpow_sq_mul hx, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith))
    have hle := mul_le_mul_of_nonneg_left hmono_int (inv_nonneg.mpr (sq_nonneg x))
    conv_rhs at hle => rw [rpow_neg_two_eq hx.le, mul_left_comm,
      rpow_add_eq hx (by ring : (-2 : ℝ) + 2 * (q + 1) = -(2 - 2 * (q + 1)))]
    rw [incompleteBeta_div_one_add_sq_eq d s hx,
      ← intervalIntegral.integral_add_adjacent_intervals
        (integrable_beta2 hs_high zero_le_one) h1x, mul_add, mul_comm (x ^ 2)⁻¹ C₀]
    exact add_le_add le_rfl hle
private lemma tendsto_rpow_neg_alpha_mul_one_add_sq_sub_rpow_neg_s_atTop {d : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs_low : (d : ℝ) - 3 < s) : Tendsto (fun x : ℝ ↦ x ^ (-2 * rieszAlpha d s) *
      (1 + x ^ 2) ^ (-(((d : ℝ) - 3) / 2)) - x ^ (-s)) atTop (𝓝 0) := by
  have hd1 := nat_one_le hd; let C : ℝ := max 1 (((d : ℝ) - 3) / 2)
  have hC (y : ℝ) (hy : 0 ≤ y) : |(1 + y) ^ (-(((d : ℝ) - 3) / 2)) - 1| ≤ C * y := by
    rcases le_or_gt d 2 with hd2 | hd3
    · have : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by linarith) (by linarith)))]
      nlinarith [(Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + y)
        (by linarith : -(((d : ℝ) - 3) / 2) ≤ 1)).trans_eq (Real.rpow_one _),
        le_max_left 1 (((d : ℝ) - 3) / 2)]
    · have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
        (by linarith))), neg_sub]; exact (one_sub_one_add_rpow_neg_le (by linarith) hy).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hy)
  refine squeeze_zero_norm' ?_ (by simpa using (tendsto_rpow_neg_atTop
    (by linarith : 0 < s + 2)).const_mul C : Tendsto (fun x ↦ C * x ^ (-(s + 2))) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; have hx2 := sq_pos_of_pos hx
  rw [show x ^ (-2 * rieszAlpha d s) * (1 + x ^ 2) ^ (-(((d : ℝ) - 3) / 2)) - x ^ (-s) =
      x ^ (-s) * ((1 + (x ^ 2)⁻¹) ^ (-(((d : ℝ) - 3) / 2)) - 1) by
    rw [mul_one_add_sq_rpow_eq hx, ← mul_assoc, rpow_add_eq hx
      (by rw [rieszAlpha_def]; ring : -2 * rieszAlpha d s + 2 * -(((d : ℝ) - 3) / 2) = -s)]; ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _), mul_rpow_neg_add_two hx]
  exact mul_le_mul_of_nonneg_left (hC _ (inv_nonneg.mpr hx2.le)) (Real.rpow_nonneg hx.le _)

/-- Large-argument limit of `auxFuncDeriv d s` for `d ≥ 1` and `s ∈ (d - 3, d - 1)`. -/
theorem tendsto_auxFuncDeriv_atTop {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s < (d : ℝ) - 1) : Tendsto (auxFuncDeriv d s) atTop
      (𝓝 (quadConst (d - 1) s * ((d : ℝ) - 3 - s) / (s + 2))) := by
  have hd1 := nat_one_le hd
  have hcomb := (((tendsto_incompleteBeta_completion_atTop hd hs_low hs_high).add
    (tendsto_rpow_neg_alpha_mul_one_add_sq_sub_rpow_neg_s_atTop hd hs_low)).sub
      (mul_zero (rieszAlpha d s) ▸ (tendsto_inv_sq_mul_incompleteBeta_atTop hd hs_low
        hs_high).const_mul (rieszAlpha d s))).sub_const (quadConst (d - 1) s)
  rw [show quadConst (d - 1) s * ((d : ℝ) - 1) / (s + 2) + 0 - 0 - quadConst (d - 1) s =
      quadConst (d - 1) s * ((d : ℝ) - 3 - s) / (s + 2) by
      field_simp [(by linarith : s + 2 ≠ 0)]; ring] at hcomb
  exact hcomb.congr fun x ↦ by rw [auxFuncDeriv_def, div_eq_mul_inv]; ring
private lemma auxFuncDeriv_limit_neg {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s < (d : ℝ) - 1) : quadConst (d - 1) s * ((d : ℝ) - 3 - s) / (s + 2) < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (quadConst_sub_one_pos hd hs_low hs_high)
    (by linarith [nat_one_le hd])) (by linarith [nat_one_le hd])
/-! ### 3. Properties of the Auxiliary Function, Critical Point, and Hypergeometric Form -/

private lemma tendsto_rpow_zero_right {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) := by simpa [Real.zero_rpow hp.ne'] using
  (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds

/-- Asymptotic slope `f(x) / x` as `x → ∞`. -/
theorem tendsto_auxFunc_div_self_atTop {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s < (d : ℝ) - 1) : Tendsto (fun x : ℝ ↦ auxFunc d s x / x) atTop
      (𝓝 (quadConst (d - 1) s * ((d : ℝ) - 3 - s) / (s + 2))) := by
  refine (((tendsto_auxFuncDeriv_atTop hd hs_low hs_high).add
    ((tendsto_inv_sq_mul_incompleteBeta_atTop hd hs_low hs_high).const_mul
      (2 * rieszAlpha d s))).congr' ?_).trans (by rw [mul_zero, add_zero])
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hsub := auxFunc_sub_mul_auxFuncDeriv d s hx; field_simp [hx.ne'] at hsub ⊢; linarith

/-- `auxFunc d s x → -∞` as `x → ∞` for `d ≥ 1` and `s ∈ (d - 3, d - 1)`. -/
theorem tendsto_auxFunc_atTop {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s < (d : ℝ) - 1) : Tendsto (auxFunc d s) atTop atBot := by
  rw [← tendsto_neg_atTop_iff]
  refine (((tendsto_auxFunc_div_self_atTop hd hs_low hs_high).neg).pos_mul_atTop
    (neg_pos.mpr (auxFuncDeriv_limit_neg hd hs_low hs_high)) tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; simp only [id_eq]; field_simp [hx.ne']

/-- Right-limit normalization `f(x) / x^{1 - 2α} → 1 / (1 - α)` as `x → 0+`. -/
theorem tendsto_auxFunc_div_rpow_zero_right {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < (d : ℝ) - 1) :
    Tendsto (fun x : ℝ ↦ auxFunc d s x / x ^ (1 - 2 * rieszAlpha d s)) (𝓝[>] 0)
      (𝓝 (1 / (1 - rieszAlpha d s))) := by
  set α := rieszAlpha d s
  have hα_pos := rieszAlpha_pos hs_low; have hα_lt := rieszAlpha_lt_one hs_high
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(((d : ℝ) - 3) / 2))) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hid.pow 2)).rpow_const
      (Or.inl (by norm_num))
  have h2a : Tendsto (fun x : ℝ ↦ s / 2 * x ^ 2 + α) (𝓝[>] 0) (𝓝 α) := by
    simpa using (tendsto_const_nhds.mul (hid.pow 2)).add tendsto_const_nhds
  have hcomb := (h1.add (h2a.mul (tendsto_incompleteBeta_zero_right hd hs_high))).sub
    ((tendsto_rpow_zero_right (by linarith : 0 < 2 * α)).const_mul (quadConst (d - 1) s))
  rw [mul_zero, show 1 + α * (1 / (1 - α)) - 0 = 1 / (1 - α) by
    field_simp [(by linarith : 1 - α ≠ 0)]; ring] at hcomb
  refine hcomb.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [auxFunc_of_ne_zero d s hx.ne', eq_div_iff (Real.rpow_pos_of_pos hx _).ne', sub_mul, add_mul,
    mul_assoc _ _ (x ^ (1 - 2 * α)), mul_comm (x ^ (2 * α - 2)), mul_assoc _ (x ^ (2 * α - 2)),
    rpow_add_eq hx (by ring : 2 * α - 2 + (1 - 2 * α) = -1), Real.rpow_neg_one,
    mul_assoc (quadConst (d - 1) s), rpow_add_eq hx (by ring : 2 * α + (1 - 2 * α) = 1),
    Real.rpow_one, mul_comm ((1 + x ^ 2) ^ _)]; congr 1; congr 1; field_simp [hx.ne']; ring

/-- Right limit `f(x) → 0` as `x → 0+` when `s ∈ (d - 3, d - 2)`. -/
theorem tendsto_auxFunc_zero_right_lt {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s < (d : ℝ) - 2) : Tendsto (auxFunc d s) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < 1 - 2 * rieszAlpha d s := by rw [rieszAlpha_def]; linarith
  simpa only [mul_zero] using ((tendsto_auxFunc_div_rpow_zero_right hd hs_low (by linarith)).mul
    (tendsto_rpow_zero_right hp)).congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne')

/-- Right limit `f(x) → 2` as `x → 0+` in the Coulomb case `s = d - 2`. -/
theorem tendsto_auxFunc_zero_right_coulomb {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (auxFunc d ((d : ℝ) - 2)) (𝓝[>] 0) (𝓝 2) := by
  have h1 := tendsto_auxFunc_div_rpow_zero_right hd (s := (d : ℝ) - 2) (by linarith) (by linarith)
  rw [rieszAlpha_coulomb] at h1; norm_num at h1; exact h1

/-- Right limit `f(x) → +∞` as `x → 0+` when `s ∈ (d - 2, d - 1)`. -/
theorem tendsto_auxFunc_zero_right_gt {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 2 < s)
    (hs_high : s < (d : ℝ) - 1) : Tendsto (auxFunc d s) (𝓝[>] 0) atTop := by
  have h2 : Tendsto (fun x : ℝ ↦ x ^ (1 - 2 * rieszAlpha d s)) (𝓝[>] 0) atTop := by
    refine ((tendsto_rpow_atTop (by rw [rieszAlpha_def]; linarith :
      0 < 2 * rieszAlpha d s - 1)).comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [Function.comp_apply, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]; congr 1; ring
  refine ((tendsto_auxFunc_div_rpow_zero_right hd (by linarith) hs_high).pos_mul_atTop
    (div_pos zero_lt_one (by linarith [rieszAlpha_lt_one hs_high])) h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne'

/-- Unboundedness above on `(0, ∞)` when `s ∈ (d - 2, d - 1)`. -/
theorem not_bddAbove_auxFunc_Ioi {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 2 < s)
    (hs_high : s < (d : ℝ) - 1) : ¬ BddAbove (auxFunc d s '' Ioi 0) := by
  rintro ⟨M, hM⟩; obtain ⟨x, hxM, hx0⟩ := (((tendsto_auxFunc_zero_right_gt hd hs_low
    hs_high).eventually_gt_atTop M).and self_mem_nhdsWithin).exists
  exact not_le_of_gt hxM (hM (mem_image_of_mem _ hx0))

/-- Continuity of `auxFunc d s` on `[0, ∞)` for `d ≥ 1` and `s ∈ (d - 3, d - 2]`. -/
theorem continuousOn_auxFunc_Ici {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s ≤ (d : ℝ) - 2) : ContinuousOn (auxFunc d s) (Ici 0) := by
  intro x hx; rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hxpos
  · rw [ContinuousWithinAt, show Ici (0 : ℝ) = insert 0 (Ioi 0) by
      ext y; simp [mem_Ici, le_iff_lt_or_eq, eq_comm], nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds _ _, ?_⟩
    rcases eq_or_lt_of_le hs_high with rfl | hslt
    · rw [auxFunc_zero_coulomb]; exact tendsto_auxFunc_zero_right_coulomb hd
    · rw [auxFunc_zero_of_ne d hslt.ne]; exact tendsto_auxFunc_zero_right_lt hd hs_low hslt
  · exact (hasDerivAt_auxFunc hd (by linarith) hxpos).continuousAt.continuousWithinAt

private noncomputable def hAux (d : ℕ) (s x : ℝ) : ℝ := ∫ u in (0 : ℝ)..1,
  u ^ (-rieszAlpha d s) * ((1 + x ^ 2) / (1 + x ^ 2 * u)) ^ (((d : ℝ) - 1) / 2)
private lemma intervalIntegrable_hAux (d : ℕ) {s : ℝ} (hs_high : s < (d : ℝ) - 1) (x : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (-rieszAlpha d s) *
      ((1 + x ^ 2) / (1 + x ^ 2 * u)) ^ (((d : ℝ) - 1) / 2)) volume 0 1 := by
  have hpos : ∀ u ∈ uIcc (0 : ℝ) 1, 0 < 1 + x ^ 2 * u := fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu; exact one_add_sq_mul_pos hu.1
  exact (intervalIntegral.intervalIntegrable_rpow'
    (by linarith [rieszAlpha_lt_one hs_high])).mul_continuousOn ((continuousOn_const.div
      (by fun_prop) fun u hu ↦ (hpos u hu).ne').rpow_const fun u hu ↦
      Or.inl (div_pos (by positivity) (hpos u hu)).ne')
private lemma hAux_ratio_le {x₁ x₂ u : ℝ} (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : (1 + x₁ ^ 2) / (1 + x₁ ^ 2 * u) ≤ (1 + x₂ ^ 2) / (1 + x₂ ^ 2 * u) := by
  rw [div_le_div_iff₀ (one_add_sq_mul_pos hu0) (one_add_sq_mul_pos hu0)]
  linarith [mul_nonneg (sub_nonneg.mpr (sq_le_sq' (by linarith) hx)) (sub_nonneg.mpr hu1)]
private lemma hAux_mono {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_high : s < (d : ℝ) - 1)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) : hAux d s x₁ ≤ hAux d s x₂ :=
  intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_hAux d hs_high x₁)
    (intervalIntegrable_hAux d hs_high x₂) fun u hu ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg (by positivity) (one_add_sq_mul_pos hu.1).le)
        (hAux_ratio_le hx₁ hx hu.1 hu.2) (by linarith [nat_one_le hd])) (Real.rpow_nonneg hu.1 _)
private lemma auxFuncSecondDeriv_nonneg_of_hAux {d : ℕ} {s x : ℝ} (hα : 0 ≤ rieszAlpha d s)
    (hx : 0 < x) (h2 : 2 ≤ hAux d s x) : 0 ≤ auxFuncSecondDeriv d s x := by
  have hpos := mul_pos (Real.rpow_pos_of_pos hx (-1 - 2 * rieszAlpha d s))
    (Real.rpow_pos_of_pos (by positivity : 0 < 1 + x ^ 2) (-(((d : ℝ) - 1) / 2)))
  rw [auxFuncSecondDeriv_def]
  exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by dsimp [hAux] at h2; linarith)
private lemma auxFuncDeriv_cont_diff {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : s < (d : ℝ) - 1)
    {t : Set ℝ} (ht : ∀ z ∈ t, 0 < z) :
    ContinuousOn (auxFuncDeriv d s) t ∧ DifferentiableOn ℝ (auxFuncDeriv d s) t :=
  ⟨fun z hz ↦ (hasDerivAt_auxFuncDeriv hd hs (ht z hz)).continuousAt.continuousWithinAt,
   fun z hz ↦ (hasDerivAt_auxFuncDeriv hd hs (ht z hz)).differentiableAt.differentiableWithinAt⟩

/-- Nonnegativity of `f''(x)` on `(0, ∞)` in the Coulomb case `s = d - 2`. -/
theorem auxFuncSecondDeriv_nonneg_coulomb {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) :
    0 ≤ auxFuncSecondDeriv d ((d : ℝ) - 2) x := by
  have h0 : hAux d ((d : ℝ) - 2) 0 = 2 := by
    simp_rw [hAux, zero_pow two_ne_zero, zero_mul, add_zero, div_one, Real.one_rpow, mul_one,
      rieszAlpha_coulomb]; rw [integral_rpow_unit' (by norm_num)]; norm_num
  have hle := hAux_mono hd (s := (d : ℝ) - 2) (by linarith [nat_one_le hd]) le_rfl hx.le
  rw [h0] at hle; exact auxFuncSecondDeriv_nonneg_of_hAux (by rw [rieszAlpha_coulomb]; positivity)
    hx hle

/-- Strict negativity of `f'(x)` on `(0, ∞)` in the Coulomb case `s = d - 2`. -/
theorem auxFuncDeriv_neg_coulomb {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) :
    auxFuncDeriv d ((d : ℝ) - 2) x < 0 := by
  have hcd := auxFuncDeriv_cont_diff hd (s := (d : ℝ) - 2) (by linarith) (t := Ioi 0) fun _ h ↦ h
  have hmono : MonotoneOn (auxFuncDeriv d ((d : ℝ) - 2)) (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcd.1 (hcd.2.mono interior_subset) fun y hy ↦ by
      have hy0 : 0 < y := by simpa [interior_Ioi] using hy
      rw [(hasDerivAt_auxFuncDeriv hd (by linarith) hy0).deriv]
      exact auxFuncSecondDeriv_nonneg_coulomb hd hy0
  obtain ⟨y, hylt, hyx⟩ := (((tendsto_auxFuncDeriv_atTop hd (s := (d : ℝ) - 2) (by linarith)
    (by linarith)).eventually (Iio_mem_nhds (auxFuncDeriv_limit_neg hd (by linarith)
    (by linarith)))).and (eventually_ge_atTop x)).exists
  exact (hmono hx (lt_of_lt_of_le hx hyx) hyx).trans_lt hylt

/-- Strict antitone property of `auxFunc d (d - 2)` on `[0, ∞)`. -/
theorem strictAntiOn_auxFunc_coulomb {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (auxFunc d ((d : ℝ) - 2)) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (continuousOn_auxFunc_Ici hd (by linarith) le_rfl) fun x hx ↦ ?_
  have hx0 : 0 < x := by simpa [interior_Ici] using hx
  rw [(hasDerivAt_auxFunc hd (by linarith) hx0).deriv]; exact auxFuncDeriv_neg_coulomb hd hx0

private lemma no_two_crit_aux {d : ℕ} (hd : 1 ≤ d) {s x₁ x₂ : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < (d : ℝ) - 2) (hx₁ : 0 < x₁) (hx : x₁ < x₂)
    (hd₁ : auxFuncDeriv d s x₁ = 0) (hd₂ : auxFuncDeriv d s x₂ = 0) : False := by
  have hα_pos := rieszAlpha_pos hs_low; have hs' : s < (d : ℝ) - 1 := by linarith
  obtain ⟨c, hc_mem, hc_zero⟩ := exists_hasDerivAt_eq_zero hx
    (auxFuncDeriv_cont_diff hd hs' (t := Icc x₁ x₂) fun z hz ↦ lt_of_lt_of_le hx₁ hz.1).1
    (by rw [hd₁, hd₂]) fun z hz ↦ hasDerivAt_auxFuncDeriv hd hs' (lt_trans hx₁ hz.1)
  have hc_pos : 0 < c := lt_trans hx₁ hc_mem.1
  have h2eq : hAux d s c = 2 := by
    rw [auxFuncSecondDeriv_def] at hc_zero; rcases mul_eq_zero.mp hc_zero with h0 | h0
    · exact absurd h0 (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith)
        (Real.rpow_pos_of_pos hc_pos _)) (Real.rpow_pos_of_pos (by positivity) _)).ne
    · dsimp only [hAux]; linarith
  have hcd := auxFuncDeriv_cont_diff hd hs' (t := Ici x₂) fun z hz ↦
    lt_of_lt_of_le (lt_trans hx₁ hx) hz
  have hmono : MonotoneOn (auxFuncDeriv d s) (Ici x₂) :=
    monotoneOn_of_deriv_nonneg (convex_Ici x₂) hcd.1 (hcd.2.mono interior_subset) fun z hz ↦ by
      have hz0 : 0 < z := lt_trans (lt_trans hx₁ hx) (by simpa [interior_Ici] using hz)
      rw [(hasDerivAt_auxFuncDeriv hd hs' hz0).deriv]
      exact auxFuncSecondDeriv_nonneg_of_hAux hα_pos.le hz0 (h2eq ▸ hAux_mono hd hs'
        hc_pos.le (lt_trans hc_mem.2 (by simpa [interior_Ici] using hz)).le)
  obtain ⟨z, hzlt, hzy⟩ := (((tendsto_auxFuncDeriv_atTop hd hs_low hs').eventually
    (Iio_mem_nhds (auxFuncDeriv_limit_neg hd hs_low hs'))).and (eventually_ge_atTop x₂)).exists
  exact not_le_of_gt hzlt (hd₂ ▸ hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hzy) hzy)
private lemma exists_auxFunc_pos_nhdsGT {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s < (d : ℝ) - 2) {b : ℝ} (hb : 0 < b) : ∃ x₀ ∈ Ioo 0 b, 0 < auxFunc d s x₀ := by
  have hpos : 0 < 1 / (1 - rieszAlpha d s) :=
    div_pos zero_lt_one (by linarith [rieszAlpha_lt_one (by linarith : s < (d : ℝ) - 1)])
  obtain ⟨x₀, hdiv, hx0⟩ := (((tendsto_auxFunc_div_rpow_zero_right hd hs_low
    (by linarith)).eventually (Ioi_mem_nhds hpos)).and (Ioo_mem_nhdsGT hb)).exists
  have hmul := mul_pos hdiv (Real.rpow_pos_of_pos hx0.1 (1 - 2 * rieszAlpha d s))
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx0.1 _).ne'] at hmul; exact ⟨x₀, hx0, hmul⟩

/-- Existence and uniqueness of a positive critical point of `auxFunc d s` for `d ≥ 1` and
`s ∈ (d - 3, d - 2)`. -/
theorem existsUnique_auxFuncDeriv_eq_zero {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < (d : ℝ) - 2) :
    ∃! x : ℝ, 0 < x ∧ auxFuncDeriv d s x = 0 := by
  obtain ⟨x₀, hx0, hx0_pos⟩ := exists_auxFunc_pos_nhdsGT hd hs_low hs_high zero_lt_one
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((tendsto_auxFunc_atTop hd hs_low (by linarith)).eventually (Iic_mem_atBot 0))
  set M := max (x₀ + 1) M₀; obtain ⟨x_max, hx_mem, hx_isMax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), le_rfl, by linarith [le_max_left (x₀ + 1) M₀, hx0.1.le]⟩
    ((continuousOn_auxFunc_Ici hd hs_low hs_high.le).mono (Icc_subset_Ici_self : Icc 0 M ⊆ Ici 0))
  have hfx_pos : 0 < auxFunc d s x_max :=
    lt_of_lt_of_le hx0_pos (hx_isMax ⟨hx0.1.le, by linarith [le_max_left (x₀ + 1) M₀]⟩)
  have hxmax_pos : 0 < x_max := lt_of_le_of_ne hx_mem.1 fun h ↦ by
    rw [← h, auxFunc_zero_of_ne d hs_high.ne] at hfx_pos; exact lt_irrefl 0 hfx_pos
  have hderiv_zero : auxFuncDeriv d s x_max = 0 :=
    (hx_isMax.isLocalMax (Icc_mem_nhds hxmax_pos (lt_of_le_of_ne hx_mem.2 fun h ↦
      not_le_of_gt hfx_pos (h ▸ hM₀ M (le_max_right _ _))))).hasDerivAt_eq_zero
      (hasDerivAt_auxFunc hd (by linarith) hxmax_pos)
  exact ⟨x_max, ⟨hxmax_pos, hderiv_zero⟩, fun y ⟨hy_pos, hy_deriv⟩ ↦ by_contra fun hne ↦
    (lt_or_gt_of_ne hne).elim (fun h ↦ no_two_crit_aux hd hs_low hs_high hy_pos h hy_deriv
      hderiv_zero) (fun h ↦ no_two_crit_aux hd hs_low hs_high hxmax_pos h hderiv_zero hy_deriv)⟩

/-- The unique nonnegative critical point `x_crit(d, s)` solving `f'(x) = 0` for
`s ∈ (d - 3, d - 2)`, set to `0` at `s = d - 2`. -/
noncomputable def critPoint (d : ℕ) (s : ℝ) : ℝ := by
  classical
  exact if h : 1 ≤ d ∧ (d : ℝ) - 3 < s ∧ s < (d : ℝ) - 2 then
    Classical.choose (existsUnique_auxFuncDeriv_eq_zero h.1 h.2.1 h.2.2).exists else 0
private lemma critPoint_spec {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s < (d : ℝ) - 2) : 0 < critPoint d s ∧ auxFuncDeriv d s (critPoint d s) = 0 := by
  rw [critPoint]; split_ifs with h
  · exact Classical.choose_spec (existsUnique_auxFuncDeriv_eq_zero h.1 h.2.1 h.2.2).exists
  · exact absurd ⟨hd, hs_low, hs_high⟩ h

/-- At the Coulomb exponent `s = d - 2`, `critPoint d (d - 2) = 0`. -/
@[simp] theorem critPoint_coulomb (d : ℕ) : critPoint d ((d : ℝ) - 2) = 0 := by
  rw [critPoint]; split_ifs with h <;> [exact absurd h.2.2 (lt_irrefl _); rfl]

/-- Positivity of `critPoint d s` for `d ≥ 1` and `s ∈ (d - 3, d - 2)`. -/
theorem critPoint_pos {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s < (d : ℝ) - 2) : 0 < critPoint d s := (critPoint_spec hd hs_low hs_high).1

/-- Nonnegativity of `critPoint d s`. -/
theorem critPoint_nonneg (d : ℕ) (s : ℝ) : 0 ≤ critPoint d s := by
  by_cases h : 1 ≤ d ∧ (d : ℝ) - 3 < s ∧ s < (d : ℝ) - 2
  · exact (critPoint_pos h.1 h.2.1 h.2.2).le
  · rw [critPoint]; split_ifs with h' <;> [exact absurd h' h; exact le_rfl]

/-- Critical-point equation `f'(critPoint d s) = 0` for `d ≥ 1` and `s ∈ (d - 3, d - 2)`. -/
theorem auxFuncDeriv_critPoint {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s < (d : ℝ) - 2) : auxFuncDeriv d s (critPoint d s) = 0 :=
  (critPoint_spec hd hs_low hs_high).2

/-- Uniqueness of the positive solution to `f'(x) = 0`. -/
theorem critPoint_unique {d : ℕ} (hd : 1 ≤ d) {s x : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s < (d : ℝ) - 2) (hx : 0 < x) (hderiv : auxFuncDeriv d s x = 0) :
    x = critPoint d s :=
  (existsUnique_auxFuncDeriv_eq_zero hd hs_low hs_high).unique ⟨hx, hderiv⟩
    ⟨critPoint_pos hd hs_low hs_high, auxFuncDeriv_critPoint hd hs_low hs_high⟩

/-- Positivity of `f'(x)` on `(0, critPoint d s)` for `s ∈ (d - 3, d - 2)`. -/
theorem auxFuncDeriv_pos_of_lt_critPoint {d : ℕ} (hd : 1 ≤ d) {s x : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s < (d : ℝ) - 2) (hx0 : 0 < x) (hxc : x < critPoint d s) :
    0 < auxFuncDeriv d s x := by
  obtain ⟨x₀, hx0_mem, hfx₀⟩ := exists_auxFunc_pos_nhdsGT hd hs_low hs_high hx0
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope (auxFunc d s) (auxFuncDeriv d s)
    hx0_mem.1 ((continuousOn_auxFunc_Ici hd hs_low hs_high.le).mono Icc_subset_Ici_self)
    fun z hz ↦ hasDerivAt_auxFunc hd (by linarith) hz.1
  have hξ_pos : 0 < auxFuncDeriv d s ξ := by
    rw [hξ_slope, auxFunc_zero_of_ne d hs_high.ne, sub_zero, sub_zero]
    exact div_pos hfx₀ hx0_mem.1
  by_contra hx_nonpos; push Not at hx_nonpos
  obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc' (hξ_mem.2.trans hx0_mem.2).le
    (fun w hw ↦ (hasDerivAt_auxFuncDeriv hd (by linarith)
      (lt_of_lt_of_le hξ_mem.1 hw.1)).continuousAt.continuousWithinAt) ⟨hx_nonpos, hξ_pos.le⟩
  exact absurd (critPoint_unique hd hs_low hs_high (lt_of_lt_of_le hξ_mem.1 hr_mem.1) hr_zero)
    (lt_of_le_of_lt hr_mem.2 hxc).ne

/-- Negativity of `f'(x)` on `(critPoint d s, ∞)` for `s ∈ (d - 3, d - 2)`. -/
theorem auxFuncDeriv_neg_of_critPoint_lt {d : ℕ} (hd : 1 ≤ d) {s x : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s < (d : ℝ) - 2) (hcx : critPoint d s < x) : auxFuncDeriv d s x < 0 := by
  have hx_pos := lt_trans (critPoint_pos hd hs_low hs_high) hcx
  obtain ⟨y, hy_neg, hy_gt⟩ := (((tendsto_auxFuncDeriv_atTop hd hs_low (by linarith)).eventually
    (Iio_mem_nhds (auxFuncDeriv_limit_neg hd hs_low (by linarith)))).and
    (eventually_gt_atTop x)).exists
  by_contra hx_nonneg; push Not at hx_nonneg
  obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc' hy_gt.le
    (fun w hw ↦ (hasDerivAt_auxFuncDeriv hd (by linarith)
      (lt_of_lt_of_le hx_pos hw.1)).continuousAt.continuousWithinAt) ⟨hy_neg.le, hx_nonneg⟩
  exact absurd (critPoint_unique hd hs_low hs_high (lt_of_lt_of_le hx_pos hr_mem.1) hr_zero)
    (lt_of_lt_of_le hcx hr_mem.1).ne'

/-- Unique strict global maximum characterization of `auxFunc d s` on `[0, ∞)` for `d ≥ 1` and
`s ∈ (d - 3, d - 2]`. -/
theorem auxFunc_strictMaxOn_Ici {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s ≤ (d : ℝ) - 2) {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ critPoint d s) :
    auxFunc d s x < auxFunc d s (critPoint d s) := by
  rcases eq_or_lt_of_le hs_high with rfl | hslt
  · rw [critPoint_coulomb] at hne ⊢
    exact strictAntiOn_auxFunc_coulomb hd (mem_Ici.mpr le_rfl) hx (lt_of_le_of_ne hx hne.symm)
  · set xc := critPoint d s; have hcont := continuousOn_auxFunc_Ici hd hs_low hs_high
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine (strictMonoOn_of_deriv_pos (convex_Icc 0 xc) (hcont.mono Icc_subset_Ici_self)
        fun z hz ↦ by
          rw [interior_Icc] at hz; rw [(hasDerivAt_auxFunc hd (by linarith) hz.1).deriv]
          exact auxFuncDeriv_pos_of_lt_critPoint hd hs_low hslt hz.1 hz.2)
        ⟨hx, hlt.le⟩ ⟨(critPoint_pos hd hs_low hslt).le, le_rfl⟩ hlt
    · refine (strictAntiOn_of_deriv_neg (convex_Ici xc)
        (hcont.mono (Ici_subset_Ici.mpr (critPoint_pos hd hs_low hslt).le)) fun z hz ↦ by
          have hcz : xc < z := by simpa [interior_Ici] using hz
          rw [(hasDerivAt_auxFunc hd (by linarith) (lt_trans (critPoint_pos hd hs_low hslt)
            hcz)).deriv]; exact auxFuncDeriv_neg_of_critPoint_lt hd hs_low hslt hcz)
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

/-- Global upper bound `f(x) ≤ f(critPoint d s)` on `[0, ∞)` for `d ≥ 1` and
`s ∈ (d - 3, d - 2]`. -/
theorem auxFunc_le_auxFunc_critPoint {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s ≤ (d : ℝ) - 2) {x : ℝ} (hx : 0 ≤ x) :
    auxFunc d s x ≤ auxFunc d s (critPoint d s) := if hne : x = critPoint d s then hne ▸ le_rfl
  else (auxFunc_strictMaxOn_Ici hd hs_low hs_high hx hne).le

/-- Evaluation of `f(critPoint d s)` via the incomplete beta function. -/
theorem auxFunc_critPoint_eq {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s < (d : ℝ) - 2) : auxFunc d s (critPoint d s) =
      (2 * rieszAlpha d s / critPoint d s) * incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2)
        (critPoint d s ^ 2 / (1 + critPoint d s ^ 2)) := by
  have hsub := auxFunc_sub_mul_auxFuncDeriv d s (critPoint_pos hd hs_low hs_high)
  rwa [auxFuncDeriv_critPoint hd hs_low hs_high, mul_zero, sub_zero] at hsub

/-- Critical wall position `a_cri(d, s)` from the maximum of `auxFunc`. -/
noncomputable def critValue (d : ℕ) (s : ℝ) : ℝ :=
  ((s / 2 + 1) / (2 * rieszAlpha d s * wallRadius d s ^ (s + 1))) *
    (1 / quadConst d s) * auxFunc d s (critPoint d s)

/-- Definitional unfolding of `critValue`. -/
theorem critValue_def (d : ℕ) (s : ℝ) : critValue d s =
    ((s / 2 + 1) / (2 * rieszAlpha d s * wallRadius d s ^ (s + 1))) *
      (1 / quadConst d s) * auxFunc d s (critPoint d s) := by rfl

/-- Incomplete-beta formula for `critValue d s` for `d ≥ 1` and `s ∈ (d - 3, d - 2)`. -/
theorem critValue_eq_incompleteBeta {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s < (d : ℝ) - 2) : critValue d s =
      (1 / wallRadius d s ^ (s + 1)) * (Real.Gamma ((d : ℝ) / 2 + 1) /
        (Real.Gamma (((d : ℝ) - s) / 2) * Real.Gamma (s / 2 + 1))) * (1 / critPoint d s) *
      incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2)
        (critPoint d s ^ 2 / (1 + critPoint d s ^ 2)) := by
  have hs1 : 0 < s / 2 + 1 := by linarith [nat_one_le hd]
  rw [critValue_def, auxFunc_critPoint_eq hd hs_low hs_high, quadConst_def,
    show s / 2 + 2 = (s / 2 + 1) + 1 by ring, Real.Gamma_add_one hs1.ne']
  field_simp [(rieszAlpha_pos hs_low).ne', (critPoint_pos hd hs_low hs_high).ne', hs1.ne',
    (Real.rpow_pos_of_pos (wallRadius_pos hd hs_low (by linarith)) (s + 1)).ne',
    (Real.Gamma_pos_of_pos hs1).ne', (by linarith : s + 2 ≠ 0),
    (Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ) - s) / 2)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2 + 1)).ne']

/-- Positivity of `critValue d s` for `d ≥ 1` and `s ∈ (d - 3, d - 2]`. -/
theorem critValue_pos {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_low : (d : ℝ) - 3 < s)
    (hs_high : s ≤ (d : ℝ) - 2) : 0 < critValue d s := by
  have hd1 := nat_one_le hd
  have hmax : 0 < auxFunc d s (critPoint d s) := by
    rcases eq_or_lt_of_le hs_high with rfl | hslt
    · rw [critPoint_coulomb, auxFunc_zero_coulomb]; norm_num
    · simpa [auxFunc_zero_of_ne d hslt.ne] using
        auxFunc_strictMaxOn_Ici hd hs_low hs_high le_rfl (critPoint_pos hd hs_low hslt).ne
  rw [critValue_def]
  exact mul_pos (mul_pos (div_pos (by linarith) (mul_pos (mul_pos two_pos (rieszAlpha_pos hs_low))
    (Real.rpow_pos_of_pos (wallRadius_pos hd hs_low (by linarith)) _)))
    (one_div_pos.mpr (quadConst_pos (by linarith) (by linarith : s < d)))) hmax
private lemma tendsto_incompleteBeta_param_coulomb {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun s : ℝ ↦ incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2) (x ^ 2 / (1 + x ^ 2)))
      (𝓝[<] ((d : ℝ) - 2)) (𝓝 (incompleteBeta (((d : ℝ) - ((d : ℝ) - 2) - 1) / 2)
        (((d : ℝ) - 2) / 2) (x ^ 2 / (1 + x ^ 2)))) := by
  have hd1 := nat_one_le hd
  simp_rw [incompleteBeta_div_one_add_sq_eq d _ hx, intervalIntegral.integral_of_le (sq_nonneg x)]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ 1 + u ^ (-(1 / 2 : ℝ)))
    (Eventually.of_forall fun _ ↦ ((measurable_id.pow_const _).mul
      ((measurable_const.add measurable_id).pow_const _)).aestronglyMeasurable) ?_
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (sq_nonneg x)).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num)))) ?_
  · filter_upwards [Ioo_mem_nhdsLT (by linarith : (d : ℝ) - 3 < (d : ℝ) - 2)] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hα0 := rieszAlpha_pos hs.1; have hαh := rieszAlpha_lt_half hs.2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
      (Real.rpow_nonneg (by linarith [hu.1]) _))]
    refine (mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hu.1]) (by linarith))).trans ?_
    rcases le_total u 1 with hu1 | hu1
    · linarith [Real.rpow_le_rpow_of_exponent_ge hu.1 hu1 (by linarith : -0.5 ≤ -rieszAlpha d s)]
    · linarith [Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith : -rieszAlpha d s ≤ 0),
        Real.rpow_nonneg hu.1.le (-(1 / 2 : ℝ))]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact ((ContinuousAt.rpow continuousAt_const (by simpa [rieszAlpha_def] using (by fun_prop :
      ContinuousAt (fun s : ℝ ↦ -((s - (d : ℝ) + 3) / 2)) ((d : ℝ) - 2)))
      (Or.inl hu.1.ne')).mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
private lemma tendsto_quadConst_nhdsLT {m : ℕ} {s₀ : ℝ} (hs1 : -2 < s₀) (hs2 : s₀ < m) :
    Tendsto (quadConst m) (𝓝[<] s₀) (𝓝 (quadConst m s₀)) := by
  have hd (a : ℝ) (_ : 0 < a) : ContinuousAt Real.Gamma a :=
    (Real.differentiableAt_Gamma fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]).continuousAt
  rw [quadConst_def]
  exact ((((hd _ (by linarith)).comp (by fun_prop)).mul ((hd _ (by linarith)).comp
    (by fun_prop))).div_const _ |>.tendsto.mono_left nhdsWithin_le_nhds).congr fun s ↦
    (quadConst_def m s).symm

/-- Continuity of `critValue d` as `s ↑ d - 2`. -/
theorem tendsto_critValue_coulomb {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (critValue d) (𝓝[<] ((d : ℝ) - 2)) (𝓝 (critValue d ((d : ℝ) - 2))) := by
  have hd1 := nat_one_le hd; set s₀ := (d : ℝ) - 2
  have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[<] s₀) (𝓝 s₀) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hC1 := tendsto_quadConst_nhdsLT (m := d - 1) (s₀ := s₀) (by linarith)
    (by rw [Nat.cast_sub hd, Nat.cast_one]; linarith)
  have hCd := tendsto_quadConst_nhdsLT (m := d) (s₀ := s₀) (by linarith) (by linarith)
  have hR0 := wallRadius_pos hd (s := s₀) (by linarith) (by linarith)
  have hRw : Tendsto (wallRadius d) (𝓝[<] s₀) (𝓝 (wallRadius d s₀)) := by
    simpa only [Pi.div_apply, ← wallRadius_def] using (hC1.div hCd
      (quadConst_coulomb d ▸ one_ne_zero)).rpow ((tendsto_const_nhds (x := (1 : ℝ))).div
        (hid.add_const 2) (by dsimp [s₀]; linarith)) (Or.inl (div_pos (quadConst_sub_one_pos hd
          (by linarith) (by linarith)) (by rw [quadConst_coulomb]; exact one_pos)).ne')
  have hα : Tendsto (rieszAlpha d) (𝓝[<] s₀) (𝓝 (rieszAlpha d s₀)) := by
    simpa only [← rieszAlpha_def] using ((hid.sub_const (d : ℝ)).add_const 3).div_const 2
  have hpre := (((hid.div_const 2).add_const 1).div ((hα.const_mul 2).mul (hRw.rpow
    (hid.add_const 1) (Or.inl hR0.ne'))) (by
      rw [rieszAlpha_coulomb]
      exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos hR0 _).ne')).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).div hCd (quadConst_coulomb d ▸ one_ne_zero))
  have hmax : Tendsto (fun s : ℝ ↦ auxFunc d s (critPoint d s)) (𝓝[<] s₀)
      (𝓝 (auxFunc d s₀ (critPoint d s₀))) := by
    rw [critPoint_coulomb, auxFunc_zero_coulomb, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_val, hδ0, _⟩ := (((tendsto_auxFunc_zero_right_coulomb hd).eventually
      (Ioi_mem_nhds (by linarith : 2 - ε < 2))).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    have haux_δ : Tendsto (fun s ↦ auxFunc d s δ) (𝓝[<] s₀) (𝓝 (auxFunc d s₀ δ)) := by
      simpa only [auxFunc_of_ne_zero d _ hδ0.ne'] using (((tendsto_const_nhds.rpow
        (tendsto_const_nhds.sub (hα.const_mul 2)) (Or.inl hδ0.ne')).mul tendsto_const_nhds).add
        ((((hid.div_const 2).mul_const δ).add (hα.div_const δ)).mul
          (tendsto_incompleteBeta_param_coulomb hd hδ0))).sub (hC1.mul_const δ)
    have hderiv_1 : Tendsto (fun s ↦ auxFuncDeriv d s 1) (𝓝[<] s₀)
        (𝓝 (auxFuncDeriv d s₀ 1)) := by
      simpa only [auxFuncDeriv_def, Real.one_rpow, one_mul] using (tendsto_const_nhds.add
        (((hid.div_const 2).sub (hα.div_const ((1 : ℝ) ^ 2))).mul
          (tendsto_incompleteBeta_param_coulomb hd zero_lt_one))).sub hC1
    have hα_ratio := (hα.const_mul 2).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hα)
      (by rw [rieszAlpha_coulomb]; norm_num)
    rw [rieszAlpha_coulomb] at hα_ratio; norm_num at hα_ratio
    filter_upwards [Ioo_mem_nhdsLT (by linarith : (d : ℝ) - 3 < s₀), haux_δ.eventually
      (Ioi_mem_nhds hδ_val), hderiv_1.eventually (Iio_mem_nhds (auxFuncDeriv_neg_coulomb hd
      zero_lt_one)), hα_ratio.eventually (Iio_mem_nhds (by linarith : 2 < 2 + ε))] with
      s hs hs_lo hs_d1 hs_hi
    have hxc_lt : critPoint d s < 1 := by
      by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with h1 | hgt
      · have h0 := auxFuncDeriv_critPoint hd hs.1 hs.2; rw [← h1] at h0; linarith
      · exact not_lt_of_gt hs_d1 (auxFuncDeriv_pos_of_lt_critPoint hd hs.1 hs.2 zero_lt_one hgt)
    have hupper : auxFunc d s (critPoint d s) < 2 + ε := by
      set xc := critPoint d s; have hxc_pos := critPoint_pos hd hs.1 hs.2
      have hα0 := rieszAlpha_pos hs.1; have hαh := rieszAlpha_lt_half hs.2
      have hint_le : ∫ u in (0 : ℝ)..1, u ^ (-rieszAlpha d s) * (1 + xc ^ 2 * u) ^
          (-(((d : ℝ) - 1) / 2)) ≤ 1 / (1 - rieszAlpha d s) :=
        (intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_unit_kernel
          (by dsimp [s₀] at hs; linarith [hs.2]) xc) (intervalIntegral.intervalIntegrable_rpow'
          (by linarith)) fun u hu ↦ mul_le_of_le_one_right (Real.rpow_nonneg hu.1 _)
          (rpow_one_add_sq_mul_le_one hu.1 (by linarith))).trans_eq (integral_rpow_unit'
            (by linarith))
      rw [auxFunc_critPoint_eq hd hs.1 hs.2, incompleteBeta_div_one_add_sq_eq_unit d s hxc_pos,
        div_eq_mul_inv, mul_assoc (2 * rieszAlpha d s), ← mul_assoc xc⁻¹, rpow_neg_one_mul
          hxc_pos (by ring : -1 + (2 - 2 * rieszAlpha d s) = 1 - 2 * rieszAlpha d s), ← mul_assoc]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_one hxc_pos.le hxc_lt.le
        (by linarith)) (by positivity)) hint_le (intervalIntegral.integral_nonneg zero_le_one
        fun u hu ↦ mul_nonneg (Real.rpow_nonneg hu.1 _)
          (Real.rpow_nonneg (one_add_sq_mul_pos hu.1).le _)) (by positivity)).trans_lt
        (by simpa [div_eq_mul_inv] using hs_hi)
    have hlo := lt_of_lt_of_le hs_lo (auxFunc_le_auxFunc_critPoint hd hs.1 hs.2.le hδ0.le)
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  rw [critValue_def]; exact (hpre.mul hmax).congr fun s ↦ (critValue_def d s).symm
private lemma ordinaryHypergeometric_zero_mid {𝕂 : Type*} [Field 𝕂] [TopologicalSpace 𝕂]
    [IsTopologicalRing 𝕂] (a c x : 𝕂) : ordinaryHypergeometric a 0 c x = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]; exact (tsum_eq_single 0 fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp [ascPochhammer_succ_left]).trans
    (by simp)

/-- Hypergeometric Pfaff representation of the incomplete beta term in `auxFunc` for `x > 0`. -/
theorem incompleteBeta_div_one_add_sq_eq_ordinaryHypergeometricPfaff {d : ℕ} (_hd : 1 ≤ d)
    {s x : ℝ} (hs_high : s < (d : ℝ) - 1) (hx : 0 < x) :
    incompleteBeta (((d : ℝ) - s - 1) / 2) (s / 2) (x ^ 2 / (1 + x ^ 2)) =
      (x ^ (2 - 2 * rieszAlpha d s) / (1 - rieszAlpha d s)) *
        Real.ordinaryHypergeometricPfaff (((d : ℝ) - 1) / 2) (1 - rieszAlpha d s)
          (2 - rieszAlpha d s) (-(x ^ 2)) := by
  set α := rieszAlpha d s; set z := x ^ 2 / (1 + x ^ 2); have h1x : 0 < 1 + x ^ 2 := by positivity
  have hα1 : 0 < 1 - α := by dsimp [α]; linarith [rieszAlpha_lt_one hs_high]
  have hz_abs : |z| < 1 := by rw [abs_of_nonneg (by positivity), div_lt_one h1x]; linarith
  have hsub : ∫ t in (0 : ℝ)..1, t ^ ((1 : ℝ) - 1) * (1 - t) ^ (1 - α - 1) *
        (1 - z * t) ^ (-(((d : ℝ) - 1) / 2)) =
      ∫ u in (0 : ℝ)..1, u ^ (-α) * (1 - z * (1 - u)) ^ (-(((d : ℝ) - 1) / 2)) := by
    have hc := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦
      u ^ (-α) * (1 - z * (1 - u)) ^ (-(((d : ℝ) - 1) / 2))) 1 (a := 0) (b := 1)
    rw [sub_self, sub_zero] at hc; rw [← hc]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [sub_self, Real.rpow_zero, one_mul, show 1 - α - 1 = -α by ring, sub_sub_cancel]
  rw [Real.ordinaryHypergeometricPfaff_def, show (1 : ℝ) - -(x ^ 2) = 1 + x ^ 2 by ring,
    show (2 - α) - (1 - α) = 1 by ring, show -(x ^ 2) / (-(x ^ 2) - 1) = z by
      dsimp [z]; rw [show -(x ^ 2) - 1 = -(1 + x ^ 2) by ring, neg_div_neg_eq],
    ordinaryHypergeometric_symm, Real.ordinaryHypergeometric_eq_euler_integral
      (b := ((d : ℝ) - 1) / 2) zero_lt_one (by linarith) hz_abs, show 2 - α - 1 = 1 - α by ring,
    show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one hα1.ne', Real.Gamma_one, one_mul,
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hα1).ne', hsub,
    incompleteBeta_div_one_add_sq_eq_unit d s hx, mul_left_comm ((1 + x ^ 2) ^ _) (1 - α),
    ← mul_assoc (x ^ (2 - 2 * α) / (1 - α)) (1 - α), div_mul_cancel₀ _ hα1.ne',
    ← intervalIntegral.integral_const_mul (r := (1 + x ^ 2) ^ (-(((d : ℝ) - 1) / 2)))]
  refine congr_arg (x ^ (2 - 2 * α) * ·) (intervalIntegral.integral_congr fun u hu ↦ ?_)
  rw [uIcc_of_le zero_le_one] at hu; have h1xu := one_add_sq_mul_pos (x := x) hu.1
  rw [show 1 - z * (1 - u) = (1 + x ^ 2 * u) / (1 + x ^ 2) by
    dsimp [z]; field_simp [h1x.ne']; ring, Real.div_rpow h1xu.le h1x.le]
  dsimp [α]; field_simp [(Real.rpow_pos_of_pos h1x _).ne']
private lemma pochhammer_ne_zero {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) :
    ∀ n : ℕ, (ascPochhammer ℂ n).eval c ≠ 0
  | 0 => by simp
  | n + 1 => by rw [ascPochhammer_succ_eval]; exact mul_ne_zero (pochhammer_ne_zero hc n) (hc n)
private lemma ordinaryHypergeometricPfaff_contiguous_aux {a α s : ℂ}
    (hc : ∀ n : ℕ, 2 - α + n ≠ 0) (hs_rel : s / 2 = α + a - 1) {z : ℂ} (hz : z.re < 1 / 2) :
    (1 - α) * (1 - z) * Complex.ordinaryHypergeometricPfaff a (2 - α) (2 - α) z +
      (α - (s / 2) * z) * Complex.ordinaryHypergeometricPfaff a (1 - α) (2 - α) z =
      Complex.ordinaryHypergeometricPfaff a (-α) (2 - α) z := by
  refine (((analyticOnNhd_const.mul (analyticOnNhd_const.sub analyticOnNhd_id)).mul
      (Complex.analyticOnNhd_ordinaryHypergeometricPfaff a (2 - α) (2 - α))).add
      ((analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).mul
        (Complex.analyticOnNhd_ordinaryHypergeometricPfaff a (1 - α) (2 - α))))
    |>.eqOn_of_preconnected_of_eventuallyEq
      (Complex.analyticOnNhd_ordinaryHypergeometricPfaff a (-α) (2 - α))
      (convex_halfSpace_re_lt (1 / 2)).isPreconnected
      (by change (0 : ℂ).re < 1 / 2; norm_num) ?_ hz
  filter_upwards [Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw; have hw1 : ‖w‖ < 1 := lt_trans hw (by norm_num)
  let c b := ordinaryHypergeometricCoefficient a b (2 - α)
  have hs (b : ℂ) := hasSum_ordinaryHypergeometric a b (2 - α) hw1
  have hshift (b : ℂ) : HasSum (fun n ↦ match n with | 0 => 0 | k + 1 => c b k * w ^ (k + 1))
      (w * ordinaryHypergeometric a b (2 - α) w) := (hasSum_nat_add_iff' 1).mp
    (by simpa using ((hs b).mul_left w).congr_fun fun n ↦ by rw [pow_succ]; ring)
  have hcoeff (n : ℕ) : (1 - α) * (c (2 - α) n * w ^ n) -
      (1 - α) * (match n with | 0 => 0 | k + 1 => c (2 - α) k * w ^ (k + 1)) +
      (α * (c (1 - α) n * w ^ n) - (s / 2) *
        (match n with | 0 => 0 | k + 1 => c (1 - α) k * w ^ (k + 1))) = c (-α) n * w ^ n := by
    cases n with
    | zero => simp [c, ordinaryHypergeometricCoefficient]
    | succ k =>
      have hrel : (1 - α) * (ascPochhammer ℂ k).eval (2 - α) =
          (ascPochhammer ℂ k).eval (1 - α) * (1 - α + k) := by
        rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left]
        simp [show (1 - α : ℂ) + 1 = 2 - α by ring]
      have hneg : (ascPochhammer ℂ (k + 1)).eval (-α) =
          (-α) * (ascPochhammer ℂ k).eval (1 - α) := by
        rw [ascPochhammer_succ_left]; simp [show -α + 1 = 1 - α by ring]
      simp only [c, ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, ascPochhammer_succ_eval, hneg]
      field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, (by exact_mod_cast k.succ_ne_zero :
        ((k : ℂ) + 1) ≠ 0), pochhammer_ne_zero hc k, hc k]
      linear_combination 2 * (ascPochhammer ℂ k).eval a * w ^ (k + 1) * (2 - α + k) *
        ((a + k - (k + 1)) * hrel - (ascPochhammer ℂ k).eval (1 - α) * (k + 1) * hs_rel)
  simp only [Pi.add_apply, Pi.sub_apply, Complex.ordinaryHypergeometricPfaff_eq_of_norm_lt_one
    a _ (c := 2 - α) hc hw1 ((Complex.re_le_norm w).trans_lt hw)]
  have hsum := (((hs (2 - α)).mul_left (1 - α)).sub ((hshift (2 - α)).mul_left (1 - α))).add
    (((hs (1 - α)).mul_left α).sub ((hshift (1 - α)).mul_left (s / 2)))
  linear_combination (hsum.congr_fun fun n ↦ (hcoeff n).symm).unique (hs (-α))

/-- Gauss hypergeometric Pfaff representation of `auxFunc d s x` for `x > 0`. -/
theorem auxFunc_eq_ordinaryHypergeometricPfaff {d : ℕ} (_hd : 1 ≤ d) {s x : ℝ}
    (_hs_low : (d : ℝ) - 3 < s) (hs_high : s < (d : ℝ) - 1) (hx : 0 < x) : auxFunc d s x =
      (x ^ (1 - 2 * rieszAlpha d s) / (1 - rieszAlpha d s)) *
        Real.ordinaryHypergeometricPfaff (((d : ℝ) - 1) / 2) (-rieszAlpha d s)
          (2 - rieszAlpha d s) (-(x ^ 2)) - quadConst (d - 1) s * x := by
  set α := rieszAlpha d s; set P := Real.ordinaryHypergeometricPfaff (((d : ℝ) - 1) / 2)
  have hα1 : 0 < 1 - α := by dsimp [α]; linarith [rieszAlpha_lt_one hs_high]
  have hx_lt : -(x ^ 2) < 1 / 2 := by nlinarith [sq_nonneg x]
  have hC_step : (1 + x ^ 2) ^ (-(((d : ℝ) - 3) / 2)) =
      (1 - -(x ^ 2)) * P (2 - α) (2 - α) (-(x ^ 2)) := by
    dsimp only [P]; rw [Real.ordinaryHypergeometricPfaff_def, sub_self,
      ordinaryHypergeometric_zero_mid, mul_one, show (1 : ℝ) - -(x ^ 2) = 1 + x ^ 2 by ring,
      show -(((d : ℝ) - 3) / 2) = -(((d : ℝ) - 1) / 2) + 1 by ring, one_add_sq_rpow_add_one]
  have hC_id := ordinaryHypergeometricPfaff_contiguous_aux (a := ((((d : ℝ) - 1) / 2 : ℝ) : ℂ))
    (α := (α : ℂ)) (s := (s : ℂ)) (fun n ↦ by exact_mod_cast
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : 2 - α + n ≠ 0))
    (by exact_mod_cast (by dsimp [α]; rw [rieszAlpha_def]; ring :
      s / 2 = α + ((d : ℝ) - 1) / 2 - 1)) (z := ((-(x ^ 2) : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; exact hx_lt)
  rw [show (2 : ℂ) - (α : ℂ) = ((2 - α : ℝ) : ℂ) by push_cast; rfl,
    show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; rfl,
    show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; rfl] at hC_id
  simp_rw [Real.ordinaryHypergeometricPfaff_ofReal _ _ _ hx_lt] at hC_id
  have hR_id : (1 - α) * (1 - -(x ^ 2)) * P (2 - α) (2 - α) (-(x ^ 2)) +
      (α - s / 2 * -(x ^ 2)) * P (1 - α) (2 - α) (-(x ^ 2)) = P (-α) (2 - α) (-(x ^ 2)) :=
    Complex.ofReal_injective (by push_cast at hC_id ⊢; exact hC_id)
  have hpow1 : x * x ^ (2 - 2 * α) = x ^ (1 - 2 * α) * x ^ 2 := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne', ← Real.rpow_two, ← Real.rpow_add hx]; congr 1; ring
  have hpow2 : x⁻¹ * x ^ (2 - 2 * α) = x ^ (1 - 2 * α) := rpow_neg_one_mul hx (by ring)
  have hB := incompleteBeta_div_one_add_sq_eq_ordinaryHypergeometricPfaff _hd hs_high hx
  change _ = (x ^ (2 - 2 * α) / (1 - α)) * P (1 - α) (2 - α) (-(x ^ 2)) at hB
  rw [auxFunc_of_ne_zero d s hx.ne', hC_step, hB, div_eq_mul_inv α x]
  conv_lhs => rw [show x ^ (1 - 2 * α) = x ^ (1 - 2 * α) / (1 - α) * (1 - α) by
    field_simp [hα1.ne']]
  linear_combination (x ^ (1 - 2 * α) / (1 - α)) * hR_id +
    (P (1 - α) (2 - α) (-(x ^ 2)) / (1 - α)) * (s / 2 * hpow1 + α * hpow2)

/-! ### 4. Special Cases, Metastable Thresholds, and Dimension Monotonicity -/

private noncomputable def wallisRatio (d : ℕ) : ℝ :=
  Real.Gamma (((d : ℝ) + 1) / 2) / (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2 + 1))
private lemma wallisRatio_pos (d : ℕ) : 0 < wallisRatio d := by rw [wallisRatio]; positivity
private lemma wallisRatio_zero : wallisRatio 0 = 1 := by
  rw [wallisRatio, Nat.cast_zero, zero_add, zero_div, zero_add, Real.Gamma_one_half_eq,
    Real.Gamma_one, mul_one, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']
private lemma wallisRatio_two : wallisRatio 2 = 1 / 2 := by
  rw [wallisRatio, Nat.cast_two, show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    show (2 : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, mul_one,
    mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne']
private lemma wallisRatio_mul_succ (d : ℕ) :
    wallisRatio d * wallisRatio (d + 1) = 2 / (Real.pi * ((d : ℝ) + 1)) := by
  rw [wallisRatio, wallisRatio, Nat.cast_add, Nat.cast_one, show ((d : ℝ) + 1 + 1) / 2 =
      (d : ℝ) / 2 + 1 by ring, Real.Gamma_add_one (s := ((d : ℝ) + 1) / 2) (by positivity)]
  field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < ((d : ℝ) + 1) / 2)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2 + 1)).ne', Real.pi_pos.ne',
    (by positivity : (0 : ℝ) < (d : ℝ) + 1).ne']; simp only [Real.sq_sqrt Real.pi_pos.le]
private lemma intervalIntegrable_wallis (d : ℕ) : IntervalIntegrable
    (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (((d : ℝ) - 1) / 2)) volume 0 1 := by
  rw [show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by ring,
    show ((d : ℝ) - 1) / 2 = ((d : ℝ) + 1) / 2 - 1 by ring]
  exact TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by norm_num) (by positivity)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
private lemma wallisRatio_eq_integral (d : ℕ) : Real.pi * wallisRatio d =
    ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (((d : ℝ) - 1) / 2) := by
  have h := TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num : (0 : ℝ) < 1 / 2)
    (by positivity : 0 < ((d : ℝ) + 1) / 2)
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, show ((d : ℝ) + 1) / 2 - 1 =
      ((d : ℝ) - 1) / 2 by ring, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show (1 / 2 : ℝ) + ((d : ℝ) + 1) / 2 = (d : ℝ) / 2 + 1 by ring] at h
  rw [h, wallisRatio]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2 + 1)).ne']
  rw [Real.sq_sqrt Real.pi_pos.le]
private lemma wallisRatio_succ_le (d : ℕ) : wallisRatio (d + 1) ≤ wallisRatio d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h01 := wallisRatio_mul_succ 0
    simp only [wallisRatio_zero, one_mul, Nat.cast_zero, zero_add, mul_one] at h01
    rw [wallisRatio_zero, h01, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  · refine le_of_mul_le_mul_left ?_ Real.pi_pos
    rw [wallisRatio_eq_integral, wallisRatio_eq_integral]
    refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_wallis (d + 1))
      (intervalIntegrable_wallis d) fun t ht ↦ mul_le_mul_of_nonneg_left ?_
        (Real.rpow_nonneg ht.1 _)
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      rw [sub_self, Real.zero_rpow (by push_cast; linarith)]; positivity
    · exact Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith [ht.1])
        (by push_cast; linarith)
private lemma wallisRatio_le_one : ∀ d : ℕ, wallisRatio d ≤ 1
  | 0 => wallisRatio_zero.le | k + 1 => (wallisRatio_succ_le k).trans (wallisRatio_le_one k)
private lemma wallisRatio_sq_le_mul {d : ℕ} (hd : 2 ≤ d) :
    wallisRatio d ^ 2 ≤ wallisRatio (d - 1) * wallisRatio (d + 1) := by
  have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; set c := wallisRatio d / wallisRatio (d + 1)
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (((d : ℝ) - 2) / 2) -
      2 * c * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (((d : ℝ) - 1) / 2)) +
      c ^ 2 * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ ((d : ℝ) / 2)) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [← show (1 - t) ^ (((d : ℝ) - 2) / 2) * (1 - t) ^ (1 / 2 : ℝ) =
        (1 - t) ^ (((d : ℝ) - 1) / 2) by rw [← Real.rpow_add' h1t (by linarith)]; congr 1; ring,
      ← show (1 - t) ^ (((d : ℝ) - 2) / 2) * ((1 - t) ^ (1 / 2 : ℝ)) ^ 2 = (1 - t) ^ ((d : ℝ) / 2)
        by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h1t, mul_comm,
          ← Real.rpow_one_add' h1t (by linarith)]; congr 1; ring]
    nlinarith [mul_nonneg (Real.rpow_nonneg ht.1 (-(1 / 2 : ℝ)))
      (Real.rpow_nonneg h1t (((d : ℝ) - 2) / 2)), sq_nonneg (1 - c * (1 - t) ^ (1 / 2 : ℝ))]
  have hm : ((d - 1 : ℕ) : ℝ) - 1 = (d : ℝ) - 2 := by zify [show 1 ≤ d by omega]; ring
  have hp : ((d + 1 : ℕ) : ℝ) - 1 = (d : ℝ) := by push_cast; ring
  have h0 := hm ▸ intervalIntegrable_wallis (d - 1); have h1 := intervalIntegrable_wallis d
  have h2 := hp ▸ intervalIntegrable_wallis (d + 1)
  have hw0 := wallisRatio_eq_integral (d - 1); rw [hm] at hw0
  have hw2 := wallisRatio_eq_integral (d + 1); rw [hp] at hw2
  rw [intervalIntegral.integral_add (h0.sub (h1.const_mul (2 * c))) (h2.const_mul (c ^ 2)),
    intervalIntegral.integral_sub h0 (h1.const_mul (2 * c)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← hw0, ← wallisRatio_eq_integral d, ← hw2] at hnonneg
  have hq : 0 ≤ wallisRatio (d - 1) - 2 * c * wallisRatio d + c ^ 2 * wallisRatio (d + 1) := by
    nlinarith [Real.pi_pos]
  dsimp [c] at hq; field_simp [(wallisRatio_pos (d + 1)).ne'] at hq
  have hq2 := mul_nonneg hq (wallisRatio_pos (d + 1)).le
  rw [div_mul_cancel₀ _ (wallisRatio_pos (d + 1)).ne'] at hq2; linarith

/-- Explicit critical value `a_cri(d, d - 2)` in the Coulomb case. -/
theorem critValue_coulomb {d : ℕ} (hd : 1 ≤ d) : critValue d ((d : ℝ) - 2) = d *
    (Real.Gamma (((d : ℝ) + 1) / 2) / (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2 + 1))) ^
      (((d : ℝ) - 1) / d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hwr : wallRadius d ((d : ℝ) - 2) ^ ((d : ℝ) - 2 + 1) =
      (wallisRatio d)⁻¹ ^ (((d : ℝ) - 1) / d) := by
    rw [wallRadius_eq_gamma_ratio hd (by linarith : -2 < (d : ℝ) - 2),
      show ((d : ℝ) - ((d : ℝ) - 2) - 1) / 2 = 1 / 2 by ring, Real.Gamma_one_half_eq,
      show ((d : ℝ) - ((d : ℝ) - 2)) / 2 = 1 by ring, Real.Gamma_one, one_mul,
      show ((d : ℝ) - 2) + 2 = d by ring, ← inv_div, ← wallisRatio,
      ← Real.rpow_mul (inv_nonneg.mpr (wallisRatio_pos d).le)]; congr 1; ring
  rw [critValue_def, critPoint_coulomb, auxFunc_zero_coulomb, quadConst_coulomb,
    rieszAlpha_coulomb, hwr, Real.inv_rpow (wallisRatio_pos d).le,
    show ((d : ℝ) - 2) / 2 + 1 = (d : ℝ) / 2 by ring, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    one_mul]; field_simp [(Real.rpow_pos_of_pos (wallisRatio_pos d) (((d : ℝ) - 1) / d)).ne']
  rw [wallisRatio]; congr 4; ring
private lemma critValue_dim_one_aux {s : ℝ} (hs_low : -2 < s) (hs_high : s < -1) :
    critValue 1 s = (s + 2) / (2 * |s + 1|) *
      (2 * |s + 1| / (|s| * quadConst 1 s)) ^ (1 / (s + 2)) := by
  have ⟨hs0, hs2, hs1, hs_a, hs_b⟩ : s < 0 ∧ 0 < s + 2 ∧ s + 1 < 0 ∧ ((1 : ℕ) : ℝ) - 3 < s ∧
      s < ((1 : ℕ) : ℝ) - 2 :=
    ⟨by linarith, by linarith, by linarith, by norm_num; linarith, by norm_num; linarith⟩
  set xc := critPoint 1 s; have hxc : 0 < xc := critPoint_pos le_rfl hs_a hs_b
  have hderiv := auxFuncDeriv_critPoint le_rfl hs_a hs_b
  have hα : rieszAlpha 1 s = (s + 2) / 2 := by rw [rieszAlpha_def]; push_cast; ring
  rw [auxFuncDeriv_def, Nat.sub_self, hα, Nat.cast_one, show -(((1 : ℝ) - 3) / 2) = 1 by
      norm_num, Real.rpow_one, show ((1 : ℝ) - s - 1) / 2 = -s / 2 by ring,
    incompleteBeta_dim_one hs0 hxc, show -2 * ((s + 2) / 2) = -(s + 2) by ring,
    ← rpow_add_eq hxc (by ring : -(s + 2) + 2 = -s), Real.rpow_two] at hderiv
  have hxc_pow : xc ^ (-(s + 2)) = s / (2 * (s + 1)) * quadConst 0 s := by
    rw [show xc ^ (-(s + 2)) * (1 + xc ^ 2) + (s / 2 - (s + 2) / 2 / xc ^ 2) * (-(2 / s) *
        (xc ^ (-(s + 2)) * xc ^ 2)) = 2 * (s + 1) / s * xc ^ (-(s + 2)) by
      field_simp [hs0.ne, hxc.ne']; ring] at hderiv
    field_simp [hs0.ne, hs1.ne] at hderiv ⊢; linarith
  have ⟨hC0, hC1⟩ : 0 < quadConst 0 s ∧ 0 < quadConst 1 s :=
    ⟨quadConst_pos hs_low (by norm_num; linarith), quadConst_pos hs_low (by norm_num; linarith)⟩
  have hR := wallRadius_pos le_rfl hs_a (by linarith)
  set B := 2 * |s + 1| / (|s| * quadConst 1 s); have hB : 0 < B :=
    div_pos (mul_pos two_pos (abs_pos.mpr hs1.ne)) (mul_pos (abs_pos.mpr hs0.ne) hC1)
  have hrat : xc ^ (-(s + 1)) / wallRadius 1 s ^ (s + 1) = B ^ (-(s + 1) / (s + 2)) := by
    have hR2 : wallRadius 1 s ^ (s + 2) = quadConst 0 s / quadConst 1 s := by
      simpa using wallRadius_rpow_add_two le_rfl hs_a (by linarith)
    rw [show wallRadius 1 s ^ (s + 1) = (quadConst 0 s / quadConst 1 s) ^ ((s + 1) / (s + 2)) by
        rw [← hR2, ← Real.rpow_mul hR.le]; congr 1; field_simp [hs2.ne'],
      show xc ^ (-(s + 1)) = (s / (2 * (s + 1)) * quadConst 0 s) ^ ((s + 1) / (s + 2)) by
        rw [← hxc_pow, ← Real.rpow_mul hxc.le]; congr 1; field_simp [hs2.ne'],
      ← Real.div_rpow (mul_nonneg (div_pos_of_neg_of_neg hs0 (by linarith)).le hC0.le)
        (div_pos hC0 hC1).le,
      show s / (2 * (s + 1)) * quadConst 0 s / (quadConst 0 s / quadConst 1 s) = B⁻¹ by
        dsimp [B]; rw [abs_of_neg hs1, abs_of_neg hs0]; field_simp [hC0.ne', hC1.ne', hs1.ne],
      Real.inv_rpow hB.le, ← Real.rpow_neg hB.le]; congr 1; ring
  rw [critValue_def, auxFunc_critPoint_eq le_rfl hs_a hs_b, Nat.cast_one,
    show (1 - s - 1) / 2 = -s / 2 by ring, incompleteBeta_dim_one hs0 hxc, hα]
  rw [show ((s / 2 + 1) / (2 * ((s + 2) / 2) * wallRadius 1 s ^ (s + 1))) * (1 / quadConst 1 s) *
      ((2 * ((s + 2) / 2) / xc) * (-(2 / s) * xc ^ (-s))) =
      (s + 2) / (2 * |s + 1|) * (B * (xc ^ (-(s + 1)) / wallRadius 1 s ^ (s + 1))) by
    rw [← rpow_neg_one_mul hxc (by ring : -1 + -s = -(s + 1))]
    dsimp [B]; rw [abs_of_neg hs1, abs_of_neg hs0]
    field_simp [hs2.ne', hxc.ne', hR.ne', hC1.ne', hs0.ne, hs1.ne]]
  rw [hrat, show B * B ^ (-(s + 1) / (s + 2)) = B ^ (1 : ℝ) * B ^ (-(s + 1) / (s + 2)) by
    rw [Real.rpow_one], rpow_add_eq hB (by field_simp [hs2.ne']; ring :
    (1 : ℝ) + -(s + 1) / (s + 2) = 1 / (s + 2))]

/-- Explicit formula for `a_cri(1, s)` when `d = 1` and `s ∈ (-2, -1)`. -/
theorem critValue_dim_one {s : ℝ} (hs_low : -2 < s) (hs_high : s < -1) : critValue 1 s =
    (s + 2) / (2 * |s + 1|) * ((s + 1) / s * Real.sqrt Real.pi /
      (Real.Gamma ((1 - s) / 2) * Real.Gamma (s / 2 + 2))) ^ (1 / (s + 2)) := by
  rw [critValue_dim_one_aux hs_low hs_high, quadConst_def, Nat.cast_one,
    Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq,
    abs_of_neg (by linarith : s + 1 < 0), abs_of_neg (by linarith : s < 0)]
  congr 2; field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < (1 - s) / 2)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < s / 2 + 2)).ne', (by linarith : s < 0).ne']

/-- Exact critical threshold `w^*(s)` in the one-dimensional metastable normalization. -/
noncomputable def wStar (s : ℝ) : ℝ := (s + 2) * (2 * |s + 1|) ^ (-(s + 1) / (s + 2))
/-- Definitional unfolding of `wStar`. -/
theorem wStar_def (s : ℝ) : wStar s = (s + 2) * (2 * |s + 1|) ^ (-(s + 1) / (s + 2)) := by rfl
/-- Saddle-point threshold `w_c(s) = (s + 2) |s (s + 1)|^{1/(s+2)} / |s + 1|`. -/
noncomputable def wC (s : ℝ) : ℝ := (s + 2) * |s * (s + 1)| ^ (1 / (s + 2)) / |s + 1|
/-- Definitional unfolding of `wC`. -/
theorem wC_def (s : ℝ) : wC s = (s + 2) * |s * (s + 1)| ^ (1 / (s + 2)) / |s + 1| := by rfl

/-- Exact evaluation `w^*(-3 / 2) = 1 / 2`. -/
theorem wStar_neg_three_halves : wStar (-3 / 2) = 1 / 2 := by
  rw [wStar_def, show (-3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num

/-- Rescaling identity relating `critValue 1 s` to `wStar s` for `s ∈ (-2, -1)`. -/
theorem wStar_eq_rescaled_critValue {s : ℝ} (hs_low : -2 < s) (hs_high : s < -1) :
    (|s| * quadConst 1 s) ^ (1 / (s + 2)) * critValue 1 s = wStar s := by
  rw [critValue_dim_one_aux hs_low hs_high, wStar_def]
  set B := |s| * quadConst 1 s; set A := 2 * |s + 1|
  have hB : 0 < B := mul_pos (abs_pos.mpr (by linarith)) (quadConst_pos hs_low (by linarith))
  have hA : 0 < A := mul_pos two_pos (abs_pos.mpr (by linarith))
  rw [Real.div_rpow hA.le hB.le, show B ^ (1 / (s + 2)) * ((s + 2) / A * (A ^ (1 / (s + 2)) /
      B ^ (1 / (s + 2)))) = (s + 2) * (A ^ (-1 : ℝ) * A ^ (1 / (s + 2))) by
      rw [Real.rpow_neg_one]; field_simp [(Real.rpow_pos_of_pos hB _).ne', hA.ne'],
    rpow_add_eq hA (by field_simp [(by linarith : s + 2 ≠ 0)]; ring :
      (-1 : ℝ) + 1 / (s + 2) = -(s + 1) / (s + 2))]

/-- Strict inequality `w^*(s) < w_c(s)` for `s ∈ (-2, -1)`. -/
theorem wStar_lt_wC {s : ℝ} (hs_low : -2 < s) (hs_high : s < -1) : wStar s < wC s := by
  set u := -(s + 1); have ⟨hu0, h1u⟩ : 0 < u ∧ 0 < 1 - u := ⟨by linarith, by linarith⟩
  have hexp : (2 : ℝ) ^ u < 1 + u := by
    have hcv := strictConvexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (Real.log 2))
      (Real.log_pos one_lt_two).ne h1u hu0 (by ring : (1 - u) + u = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
      Real.exp_log two_pos] at hcv
    rw [Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2) u]; linarith
  have hpow : (2 : ℝ) ^ (u / (1 - u)) < (1 + u) ^ (1 / (1 - u)) := by
    rwa [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) h1u, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ h1u.ne', div_mul_cancel₀ _ h1u.ne',
      Real.rpow_one]
  rw [wStar_def, wC_def, show s + 2 = 1 - u by dsimp [u]; ring, abs_mul,
    abs_of_neg (by linarith : s + 1 < 0), show |s| = 1 + u by
      rw [abs_of_neg (by linarith)]; dsimp [u]; ring,
    show -(s + 1) / (1 - u) = u / (1 - u) from rfl, Real.mul_rpow two_pos.le hu0.le,
    Real.mul_rpow (by positivity) hu0.le, mul_div_assoc, mul_div_assoc,
    show u ^ (1 / (1 - u)) / u = u ^ (u / (1 - u)) by rw [div_eq_mul_inv, mul_comm,
      rpow_neg_one_mul hu0 (by field_simp [h1u.ne']; ring : -1 + 1 / (1 - u) = u / (1 - u))]]
  gcongr
private lemma add_two_le_two_pow : ∀ d : ℕ, d + 2 ≤ 2 ^ (d + 1)
  | 0 => by norm_num | k + 1 => by have := add_two_le_two_pow k; rw [pow_succ]; omega
private lemma critValue_coulomb_lt_succ {d : ℕ} (hd : 1 ≤ d) :
    critValue d ((d : ℝ) - 2) < critValue (d + 1) (((d + 1 : ℕ) : ℝ) - 2) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [critValue_coulomb le_rfl, show (1 + 1 : ℕ) = 2 from rfl, critValue_coulomb (by omega),
      ← wallisRatio, ← wallisRatio, wallisRatio_two]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num)]; norm_num)
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hd2_ge1 : 1 ≤ d ^ 2 := by nlinarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hb_pos := critValue_pos (by omega : 1 ≤ d + 1) (s := ((d + 1 : ℕ) : ℝ) - 2)
      (by push_cast; linarith) le_rfl
    set W := wallisRatio d; set W' := wallisRatio (d + 1); set m := d ^ 2 - 1
    have hW_rat : (d : ℝ) * W ^ 2 ≤ ((d : ℝ) + 1) * W' ^ 2 := by
      have hm1 := wallisRatio_mul_succ (d - 1)
      rw [Nat.sub_add_cancel hd, Nat.cast_sub hd, Nat.cast_one, sub_add_cancel] at hm1
      have hprod : (d : ℝ) * wallisRatio (d - 1) * W = ((d : ℝ) + 1) * W' * W := by
        rw [mul_assoc, hm1, mul_right_comm ((d : ℝ) + 1), mul_assoc ((d : ℝ) + 1),
          wallisRatio_mul_succ d]; field_simp [hd_pos.ne', hd1_pos.ne', Real.pi_pos.ne']
      have hsq := mul_le_mul_of_nonneg_left (wallisRatio_sq_le_mul hd2) hd_pos.le
      rwa [← mul_assoc, mul_right_cancel₀ (wallisRatio_pos d).ne' hprod, mul_assoc ((d : ℝ) + 1),
        ← sq] at hsq
    have hhead : (d : ℝ) ^ ((d + 1) ^ 2) < ((d : ℝ) + 1) ^ ((d + 1) ^ 2) * W' ^ 2 := by
      have hb : (2 : ℝ) ≤ (((d : ℝ) + 1) / d) ^ d := by
        have h := one_add_mul_le_pow (a := 1 / (d : ℝ))
          (by linarith [div_nonneg zero_le_one hd_pos.le]) d
        rwa [show (1 : ℝ) + (d : ℝ) * (1 / d) = 2 by field_simp [hd_pos.ne']; ring,
          show (1 : ℝ) + 1 / (d : ℝ) = ((d : ℝ) + 1) / d by field_simp [hd_pos.ne']] at h
      have hpow_ge : (2 : ℝ) ^ (d + 2) ≤ (((d : ℝ) + 1) / d) ^ ((d + 1) ^ 2) := by
        conv_rhs => rw [show (d + 1) ^ 2 = d * (d + 2) + 1 by ring, pow_succ, pow_mul]
        exact (mul_one _).symm.trans_le (mul_le_mul (pow_le_pow_left₀ (by norm_num) hb _)
          (by rw [le_div_iff₀ hd_pos]; linarith) zero_le_one (by positivity))
      have hW_lo : 2 / (Real.pi * ((d : ℝ) + 2)) ≤ W' ^ 2 := by
        have hm := wallisRatio_mul_succ (d + 1); push_cast at hm
        rw [show (d : ℝ) + 1 + 1 = (d : ℝ) + 2 by ring] at hm
        nlinarith [wallisRatio_succ_le (d + 1), wallisRatio_pos (d + 1)]
      have h1 : (1 : ℝ) < (((d : ℝ) + 1) / d) ^ ((d + 1) ^ 2) * W' ^ 2 := calc
        1 ≤ (2 : ℝ) ^ (d + 1) / ((d : ℝ) + 2) := by
          rw [one_le_div (by positivity)]; exact_mod_cast add_two_le_two_pow d
        _ = 2 ^ (d + 2) * (2 / (4 * ((d : ℝ) + 2))) := by
          rw [pow_succ]; field_simp [(by positivity : (0 : ℝ) < (d : ℝ) + 2).ne']; ring
        _ < 2 ^ (d + 2) * (2 / (Real.pi * ((d : ℝ) + 2))) := by gcongr; exact Real.pi_lt_four
        _ ≤ _ := by gcongr
      rwa [div_pow, div_mul_eq_mul_div, one_lt_div (pow_pos hd_pos _)] at h1
    have hdeg : (d + 1) ^ 2 + m = 2 * d * (d + 1) := by dsimp [m]; zify [hd2_ge1]; ring
    have hrpow (x y : ℝ) (hx : 0 < x) (k : ℕ) (h : y * (2 * d * (d + 1)) = k) :
        (x ^ y) ^ (2 * d * (d + 1)) = x ^ k := by
      rw [← Real.rpow_natCast _ (2 * d * (d + 1)), ← Real.rpow_mul hx.le, ← Real.rpow_natCast]
      congr 1; push_cast; exact h
    have ha_pow : critValue d ((d : ℝ) - 2) ^ (2 * d * (d + 1)) =
        (d : ℝ) ^ ((d + 1) ^ 2) * ((d : ℝ) * W ^ 2) ^ m := by
      rw [critValue_coulomb hd, ← wallisRatio, mul_pow, hrpow W _ (wallisRatio_pos d) (2 * m)
          (by dsimp [m]; zify [hd2_ge1]; field_simp [hd_pos.ne']; ring),
        mul_pow, ← pow_mul W 2 m, ← mul_assoc ((d : ℝ) ^ ((d + 1) ^ 2)), ← pow_add, hdeg]
    have hb_pow : critValue (d + 1) (((d + 1 : ℕ) : ℝ) - 2) ^ (2 * d * (d + 1)) =
        (((d : ℝ) + 1) ^ ((d + 1) ^ 2) * W' ^ 2) * (((d : ℝ) + 1) * W' ^ 2) ^ m := by
      rw [critValue_coulomb (by omega), ← wallisRatio, Nat.cast_add, Nat.cast_one,
        show (d : ℝ) + 1 - 1 = d by ring, mul_pow, hrpow W' _ (wallisRatio_pos (d + 1))
          (2 * d ^ 2) (by push_cast; field_simp [hd1_pos.ne']), mul_pow, ← pow_mul W' 2 m,
        mul_assoc (((d : ℝ) + 1) ^ ((d + 1) ^ 2)), mul_left_comm (W' ^ 2), ← mul_assoc, ← pow_add,
        hdeg, ← pow_add, show 2 + 2 * m = 2 * d ^ 2 by dsimp [m]; zify [hd2_ge1]; ring]
    refine lt_of_pow_lt_pow_left₀ (2 * d * (d + 1)) hb_pos.le ?_; rw [ha_pow, hb_pow]
    exact (mul_lt_mul_of_pos_right hhead (pow_pos (mul_pos hd_pos (pow_pos (wallisRatio_pos d) 2))
      _)).trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hW_rat _)
      (by positivity))

/-- Strict monotonicity of `d ↦ a_cri(d, d - 2)` on `d ≥ 1`. -/
theorem strictMono_critValue_coulomb : ∀ d₁ d₂ : ℕ, 1 ≤ d₁ → d₁ < d₂ →
    critValue d₁ ((d₁ : ℝ) - 2) < critValue d₂ ((d₂ : ℝ) - 2) := fun d₁ d₂ hd₁ hlt ↦
  Nat.le_induction (critValue_coulomb_lt_succ hd₁)
    (fun _ _ ih ↦ ih.trans (critValue_coulomb_lt_succ (by omega))) d₂ hlt

/-- Lower bound `a_cri(d, d - 2) ≥ 1` for `d ≥ 1`, with equality iff `d = 1`. -/
theorem one_le_critValue_coulomb {d : ℕ} (hd : 1 ≤ d) :
    1 ≤ critValue d ((d : ℝ) - 2) ∧ (critValue d ((d : ℝ) - 2) = 1 ↔ d = 1) := by
  have h1 : critValue 1 (((1 : ℕ) : ℝ) - 2) = 1 := by rw [critValue_coulomb le_rfl]; norm_num
  rcases eq_or_lt_of_le hd with rfl | hd2
  · exact ⟨h1.ge, ⟨fun _ ↦ rfl, fun _ ↦ h1⟩⟩
  · have hlt := strictMono_critValue_coulomb 1 d le_rfl hd2; rw [h1] at hlt
    exact ⟨hlt.le, ⟨fun h ↦ absurd h hlt.ne', fun h ↦ absurd h hd2.ne'⟩⟩

/-- Divergence `a_cri(d, d - 2) → ∞` as `d → ∞`. -/
theorem tendsto_critValue_coulomb_atTop :
    Tendsto (fun d : ℕ ↦ critValue d ((d : ℝ) - 2)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const Real.pi_pos))
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hW_pos := wallisRatio_pos d
  have hW_pow : wallisRatio d ≤ wallisRatio d ^ (((d : ℝ) - 1) / d) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hW_pos (wallisRatio_le_one d)
      ((div_le_one hd_pos).mpr (by linarith))
  have h1 : 1 / (Real.pi * (d : ℝ)) ≤ wallisRatio d ^ 2 :=
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by nlinarith [Real.pi_pos, nat_one_le hd])).trans
      ((wallisRatio_mul_succ d).symm.trans_le (by nlinarith [wallisRatio_succ_le d, hW_pos.le]))
  rw [critValue_coulomb hd]; exact (Real.sqrt_le_iff.mpr ⟨by positivity, by
    dsimp only; rw [show (d : ℝ) / Real.pi = (d : ℝ) ^ 2 * (1 / (Real.pi * (d : ℝ))) by
      field_simp [Real.pi_pos.ne', hd_pos.ne'], mul_pow]; gcongr⟩).trans
    (mul_le_mul_of_nonneg_left hW_pow hd_pos.le)

end Papers.arxiv_2608_11813
