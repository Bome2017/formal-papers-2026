module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Majdoub, "An extension of a
   critical Hardy--Rellich inequality: explicit constants and the sharp weight range",
   arXiv:2606.15668, https://arxiv.org/abs/2606.15668. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2606_15668.PointwiseBounds

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2606_15668.WeightedHardy
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Critical Weighted Hardy–Rellich Inequalities, Explicit Constants, and Scaling

This module establishes under standard Lean axioms the main weighted critical-exponent
Hardy–Rellich inequalities on punctured Euclidean space `ℝ^N \ {0}`, together with their explicit
constants, radial and one-dimensional sharpness, dilation scaling laws, and non-radial test-function
witnesses:

* the explicit convexity-decoupled constant `hardyRellichConst N a` and the global radial second
  derivative `radialSecondDerivAt`;
* the weighted radial estimate for `|⟪∇ u(x), x⟫ - u(x)|^N ‖x‖^{a - 2N}` (`N ≥ 1`, `a ≠ N`) in terms
  of both `|radialSecondDerivAt u x|^N ‖x‖^a` and `hessianHSNorm u x ^ N ‖x‖^a`;
* the weighted angular estimate for `‖sphericalGrad u x‖^N ‖x‖^{a - 2N}` (`N ≥ 1`, `a ≠ 0`) via
  `ε`-regularization of the tangential gradient norm along rays and monotone convergence;
* the main weighted Hardy–Rellich Hessian inequality (`N ≥ 2`, `a ≠ 0`, `a ≠ N`) with explicit
  constant `hardyRellichConst N a`, the sharp one-dimensional inequality (`N = 1`, `a ≠ 1`) with
  optimal constant `1 / |1 - a|`, and the `a < 1` specializations;
* origin-centered test-function dilations `dilateTestFunction` and the exact `c^{N - a}` scaling
  identities for the weighted `∇(u / ‖x‖)`, Hessian, and Laplacian integrals;
* the sharp weighted radial Hardy–Rellich inequality (`N ≥ 1`, `a ≠ N`, including `a = 0`) with
  optimal Rayleigh-quotient supremum `(N / |N - a|)^N`;
* a smooth compactly supported non-radial witness on `ℝ^N \ {0}` (`N ≥ 2`) with strictly positive
  weighted integrals for every exponent `a ∈ ℝ`.

## Main declarations

* `Papers.arxiv_2606_15668.hardyRellichConst`, `hardyRellichConst_pos`,
  `radialSecondDerivAt`, `radialSecondDerivAt_smul_unit`,
  `abs_radialSecondDerivAt_le_hessianHSNorm`, `integrable_abs_radialSecondDerivAt_pow_mul_rpow`
* `Papers.arxiv_2606_15668.radial_part_weighted_bound_radialSecondDerivAt`,
  `radial_part_weighted_bound`, `angular_part_weighted_bound`
* `Papers.arxiv_2606_15668.weighted_hardy_rellich_hessian`,
  `weighted_hardy_rellich_dim_one`, `exists_gt_mul_weighted_hardy_rellich_dim_one`,
  `sSup_weighted_hardy_rellich_dim_one_ratio_eq`,
  `exists_weighted_hardy_rellich_lt_one`, `exists_weighted_hardy_rellich_dim_one_lt_one`
* `Papers.arxiv_2606_15668.dilateTestFunction`,
  `integral_norm_gradient_div_norm_dilateTestFunction`,
  `integral_hessianHSNorm_dilateTestFunction`,
  `integral_abs_laplacian_dilateTestFunction`
* `Papers.arxiv_2606_15668.weighted_hardy_rellich_of_isRadial_radialSecondDerivAt`,
  `weighted_hardy_rellich_of_isRadial`, `exists_isRadial_gt_mul_radialSecondDerivAt`,
  `sSup_radial_hardy_rellich_ratio_eq`
* `Papers.arxiv_2606_15668.exists_nonradial_testFunction_pos_integrals`

## Source correspondence

* `Final12062026.tex`:
  * Section 1, Theorem 1.2:
    `exists_weighted_hardy_rellich_lt_one`, `exists_weighted_hardy_rellich_dim_one_lt_one`.
  * Section 1, Theorem 1.4:
    `hardyRellichConst`, `weighted_hardy_rellich_hessian`, `weighted_hardy_rellich_dim_one`,
    `exists_gt_mul_weighted_hardy_rellich_dim_one`, `sSup_weighted_hardy_rellich_dim_one_ratio_eq`.
  * Section 1, Remark 1.8:
    `dilateTestFunction`, `integral_norm_gradient_div_norm_dilateTestFunction`,
    `integral_hessianHSNorm_dilateTestFunction`, `integral_abs_laplacian_dilateTestFunction`.
  * Section 3.3, Eq. `(3.5)`:
    `radial_part_weighted_bound_radialSecondDerivAt`, `radial_part_weighted_bound`.
  * Section 3.4, Eq. `(3.6)`:
    `angular_part_weighted_bound`.
  * Section 3.5, Remark 3.3 and Section 5.1 (lines 614–621):
    `weighted_hardy_rellich_of_isRadial_radialSecondDerivAt`, `weighted_hardy_rellich_of_isRadial`,
    `exists_isRadial_gt_mul_radialSecondDerivAt`, `sSup_radial_hardy_rellich_ratio_eq`.

## Formalization Notes

* In `arXiv:2606.15668v1` (Theorem 1.2 citing Castro, Theorem 1.4, and Section 3.5 lines 480–482),
  the unweighted case `a = 0` for `N ≥ 2` is deferred to the unweighted critical inequality on
  `C_c^∞(ℝ^N \ {0})`. For `N ≥ 2` and `a = 0`, the inequality on all of `C_c^∞(ℝ^N \ {0})` does not
  hold with any finite constant (whereas it holds on the radial subspace for every `N ≥ 1` and on
  all of `C_c^∞(ℝ \ {0})` when `N = 1`); accordingly, `weighted_hardy_rellich_hessian` and
  `exists_weighted_hardy_rellich_lt_one` explicitly include `a ≠ 0` when `2 ≤ N`, while
  `weighted_hardy_rellich_dim_one` and `weighted_hardy_rellich_of_isRadial` hold for all `a ≠ N`
  including `a = 0`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2606_15668

/-! ### 1. Explicit constant and pointwise radial second derivative -/

/-- The explicit constant
$$C_{N, a} = 2^{N / 2 - 1} \left[\left(\frac{N}{|a|}\right)^N
  + \left(\frac{N}{|N - a|}\right)^N\right]$$
in the weighted critical Hardy–Rellich Hessian inequality for `N ≥ 2` and `a ∉ {0, N}`. -/
noncomputable def hardyRellichConst (N : ℕ) (a : ℝ) : ℝ :=
  (2 : ℝ) ^ ((N : ℝ) / 2 - 1) * (((N : ℝ) / |a|) ^ N + ((N : ℝ) / |(N : ℝ) - a|) ^ N)

/-- Unfolding identity for `hardyRellichConst`. -/
theorem hardyRellichConst_def (N : ℕ) (a : ℝ) :
    hardyRellichConst N a =
      (2 : ℝ) ^ ((N : ℝ) / 2 - 1) * (((N : ℝ) / |a|) ^ N + ((N : ℝ) / |(N : ℝ) - a|) ^ N) := by
  rfl

/-- Strict positivity of `hardyRellichConst N a` whenever `1 ≤ N`, `a ≠ 0`, and `a ≠ N`. -/
theorem hardyRellichConst_pos {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha0 : a ≠ 0) (haN : a ≠ (N : ℝ)) :
    0 < hardyRellichConst N a := by
  rw [hardyRellichConst_def]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have ha0_pos : 0 < |a| := abs_pos.mpr ha0
  have haN_pos : 0 < |(N : ℝ) - a| := abs_pos.mpr (sub_ne_zero.mpr haN.symm)
  positivity

/-- The global radial second derivative `∂_{rr} u(x) = ⟪D(∇ u)(x)(x / ‖x‖), x / ‖x‖⟫_ℝ` on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def radialSecondDerivAt {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⟪fderiv ℝ (gradient u) x (‖x‖⁻¹ • x), ‖x‖⁻¹ • x⟫_ℝ

/-- Unfolding identity for `radialSecondDerivAt`. -/
theorem radialSecondDerivAt_def {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    radialSecondDerivAt u x = ⟪fderiv ℝ (gradient u) x (‖x‖⁻¹ • x), ‖x‖⁻¹ • x⟫_ℝ := by
  rfl

/-- Along a ray `r • ω` (`r > 0`, `ω ∈ S^{N - 1}`), `radialSecondDerivAt u (r • ω)` agrees with
`radialSecondDeriv u ω r` whenever `u` is `C²` at `r • ω`. -/
theorem radialSecondDerivAt_smul_unit {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {r : ℝ} (hr : 0 < r)
    (hu : ContDiffAt ℝ 2 u (r • (ω : EuclideanSpace ℝ (Fin N)))) :
    radialSecondDerivAt u (r • (ω : EuclideanSpace ℝ (Fin N))) = radialSecondDeriv u ω r := by
  have hunit : ‖r • ω.1‖⁻¹ • (r • ω.1) = ω.1 := by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le,
      inv_smul_smul₀ hr.ne']
  rw [radialSecondDerivAt_def, hunit, radialSecondDeriv_eq_inner_fderiv_gradient hu]

private theorem opNorm_le_hilbertSchmidtNorm {N : ℕ}
    (T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    ‖T‖ ≤ T.hilbertSchmidtNorm := by
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toHilbertBasis
  refine T.norm_le_hilbertSchmidtNorm b ?_
  rw [T.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius b]
  exact ENNReal.ofReal_ne_top

/-- Unconditional pointwise bound `|radialSecondDerivAt u x| ≤ hessianHSNorm u x`. -/
theorem abs_radialSecondDerivAt_le_hessianHSNorm {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    |radialSecondDerivAt u x| ≤ hessianHSNorm u x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [radialSecondDerivAt_def]; simp [hessianHSNorm_nonneg]
  · rw [radialSecondDerivAt_def, hessianHSNorm_def]
    let v : EuclideanSpace ℝ (Fin N) := ‖x‖⁻¹ • x
    have hv : ‖v‖ = 1 := norm_smul_inv_norm hx
    let T := fderiv ℝ (gradient u) x
    calc
      |⟪T v, v⟫_ℝ| ≤ ‖T v‖ * ‖v‖ := abs_real_inner_le_norm (T v) v
      _ ≤ (‖T‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg v)
      _ = ‖T‖ := by rw [hv, mul_one, mul_one]
      _ ≤ T.hilbertSchmidtNorm := opNorm_le_hilbertSchmidtNorm T

private theorem contDiff_two_of_testFunction {N : ℕ} (u : 𝓓(puncturedEuclidean N, ℝ)) :
    ContDiff ℝ 2 (u : EuclideanSpace ℝ (Fin N) → ℝ) :=
  u.contDiff.of_le (by simp)

private theorem differentiable_of_testFunction {N : ℕ} (u : 𝓓(puncturedEuclidean N, ℝ)) :
    Differentiable ℝ (u : EuclideanSpace ℝ (Fin N) → ℝ) :=
  (contDiff_two_of_testFunction u).differentiable (by norm_num)

private theorem contDiff_gradient_of_testFunction {N : ℕ} (u : 𝓓(puncturedEuclidean N, ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) :=
  (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.contDiff.comp
    (u.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

private theorem continuous_hessianHSNorm_of_testFunction {N : ℕ} (u : 𝓓(puncturedEuclidean N, ℝ)) :
    Continuous (hessianHSNorm (u : EuclideanSpace ℝ (Fin N) → ℝ)) := by
  have hfderiv_cont : Continuous (fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ))) :=
    ((contDiff_gradient_of_testFunction u).of_le (by simp) :
      ContDiff ℝ 1 _).continuous_fderiv one_ne_zero
  have h_eq : hessianHSNorm (u : EuclideanSpace ℝ (Fin N) → ℝ) = fun x ↦
      √(∑ i : Fin N, ∑ j : Fin N,
        ⟪EuclideanSpace.single j (1 : ℝ),
          fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) x
            (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2) :=
    funext fun x ↦ by rw [← sq_hessianHSNorm_eq_sum, Real.sqrt_sq (hessianHSNorm_nonneg u x)]
  rw [h_eq]; fun_prop

private theorem fderiv_gradient_of_notMem_tsupport {N : ℕ} (u : 𝓓(puncturedEuclidean N, ℝ))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ)) :
    fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) x = 0 := by
  have hx_grad : x ∉ tsupport (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
    exact TauCeti.gradient_of_notMem_tsupport hy
  exact fderiv_of_notMem_tsupport ℝ hx_grad

private theorem continuous_radialSecondDerivAt_of_testFunction {N : ℕ}
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    Continuous (radialSecondDerivAt (u : EuclideanSpace ℝ (Fin N) → ℝ)) := by
  have hfderiv_cont : Continuous (fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ))) :=
    ((contDiff_gradient_of_testFunction u).of_le (by simp) :
      ContDiff ℝ 1 _).continuous_fderiv one_ne_zero
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have h0_notMem :
        (0 : EuclideanSpace ℝ (Fin N)) ∉ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ) :=
      fun h0 ↦ (mem_puncturedEuclidean_iff.mp (u.tsupport_subset h0)) rfl
    refine continuousAt_const (y := (0 : ℝ)).congr ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h0_notMem] with y hy
    rw [radialSecondDerivAt_def, fderiv_gradient_of_notMem_tsupport u hy]; simp
  · have hv_cont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖⁻¹ • y) x :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
    exact (hfderiv_cont.continuousAt.clm_apply hv_cont).inner hv_cont

/-- Global weighted integrability of `x ↦ |radialSecondDerivAt u x|^N * ‖x‖^a` for `1 ≤ N`,
`a ∈ ℝ`, and `u ∈ 𝓓(puncturedEuclidean N, ℝ)`. -/
theorem integrable_abs_radialSecondDerivAt_pow_mul_rpow {N : ℕ} (hN : 1 ≤ N) (a : ℝ)
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      |radialSecondDerivAt u x| ^ N * ‖x‖ ^ a) volume := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦
      |radialSecondDerivAt u x| ^ N * ‖x‖ ^ a) :=
    (((continuous_radialSecondDerivAt_of_testFunction u).abs.pow N).measurable).mul
      (continuous_norm.measurable.pow_const a)
  refine (integrable_hessianHSNorm_pow_mul_rpow hN a u).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg
    (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg x) _))]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_radialSecondDerivAt_le_hessianHSNorm u x) N)
    (Real.rpow_nonneg (norm_nonneg x) a)

/-! ### 2. Polar lintegral bridge and ray test-function constructors -/

private theorem nontrivial_euclideanSpace {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  exact ⟨⟨e₀, 0, fun h ↦ by simp [h] at he₀⟩⟩

private theorem exists_unit_ray {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ∃ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      0 < ‖x‖ ∧ ‖x‖ • (ω : EuclideanSpace ℝ (Fin N)) = x ∧
      ‖x‖⁻¹ • x = (ω : EuclideanSpace ℝ (Fin N)) ∧
      ∀ v : EuclideanSpace ℝ (Fin N),
        ‖x‖ * ⟪v, (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ = ⟪v, x⟫_ℝ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)
  let ω₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := ⟨‖x‖⁻¹ • x, hmem⟩
  have hval : (ω₀ : EuclideanSpace ℝ (Fin N)) = ‖x‖⁻¹ • x := rfl
  refine ⟨ω₀, hr, ?_, hval.symm, fun v ↦ ?_⟩
  · rw [hval]; exact smul_inv_smul₀ hr.ne' x
  · rw [hval, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

private theorem integral_le_const_mul_integral_of_ray_lintegral_le {N : ℕ} (hN : 1 ≤ N)
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume)
    (hray : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (N - 1) * f (r • ω.1)) ≤
        ENNReal.ofReal C *
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (N - 1) * g (r • ω.1))) :
    Integrable f volume ∧
      ∫ x : EuclideanSpace ℝ (Fin N), f x ≤ C * ∫ x : EuclideanSpace ℝ (Fin N), g x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1 = N - 1 := by
    rw [finrank_euclideanSpace_fin]
  have hpolar (h : EuclideanSpace ℝ (Fin N) → ℝ) (hh_meas : Measurable h) :
      ∫⁻ x, ENNReal.ofReal (h x) =
        ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (N - 1) * h (r • ω.1)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hh_meas.ennreal_ofReal, hdim]
    refine lintegral_congr fun ω ↦ setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  have hlin : ∫⁻ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (g x) := by
    rw [hpolar f hf_meas, hpolar g hg_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hray
  have hg_lin : ENNReal.ofReal (∫ x, g x) = ∫⁻ x, ENNReal.ofReal (g x) :=
    ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)
  rw [← hg_lin, ← ENNReal.ofReal_mul hC] at hlin
  have hf_int : Integrable f volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    change ∫⁻ x, ‖f x‖ₑ < ⊤
    have henorm : (fun x ↦ ‖f x‖ₑ) = fun x ↦ ENNReal.ofReal (f x) :=
      funext fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn x)]
    rw [henorm]; exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (integral_nonneg hg_nn))).mp hlin

private theorem lintegral_weighted_hardy_Ioi {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : β ≠ -1)
    (φ : 𝓓(posHalfLine, ℝ)) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ β * |φ r| ^ N) ≤
      ENNReal.ofReal (((N : ℝ) / |β + 1|) ^ N) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (β + (N : ℝ)) * |deriv φ r| ^ N) := by
  have hI_int := integrableOn_rpow_mul_abs_pow hN β φ
  have hJ_int := integrableOn_rpow_mul_abs_deriv_pow hN (β + (N : ℝ)) φ
  have hI_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun r ↦ r ^ β * |φ r| ^ N :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦
      mul_nonneg (Real.rpow_nonneg hr.le _) (pow_nonneg (abs_nonneg _) _)
  have hJ_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun r ↦ r ^ (β + (N : ℝ)) * |deriv φ r| ^ N :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦
      mul_nonneg (Real.rpow_nonneg hr.le _) (pow_nonneg (abs_nonneg _) _)
  have h := ENNReal.ofReal_le_ofReal (weighted_hardy_Ioi hN hβ φ)
  have hβ1_pos : 0 < |β + 1| := abs_pos.mpr fun h0 ↦ hβ (by linarith)
  rwa [ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hI_int hI_nn,
    ofReal_integral_eq_lintegral_ofReal hJ_int hJ_nn] at h

private theorem exists_annulus_tsupport_subset {N : ℕ} (u : 𝓓(puncturedEuclidean N, ℝ)) :
    ∃ δ R : ℝ, 0 < δ ∧ δ ≤ R ∧
      ∀ x : EuclideanSpace ℝ (Fin N), ‖x‖ ∉ Set.Icc δ R →
        x ∉ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ) := by
  have h0_notMem :
      (0 : EuclideanSpace ℝ (Fin N)) ∉ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ) :=
    fun h0 ↦ (mem_puncturedEuclidean_iff.mp (u.tsupport_subset h0)) rfl
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.mem_nhds_iff.mp ((isClosed_tsupport _).isOpen_compl.mem_nhds h0_notMem)
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall
    (c := (0 : EuclideanSpace ℝ (Fin N))) |>.mp u.hasCompactSupport.isBounded
  refine ⟨δ, max R₀ δ, hδ_pos, le_max_right R₀ δ, fun x hx hmem ↦ hx ⟨?_, ?_⟩⟩
  · by_contra hlt; push Not at hlt; exact hδ_ball (mem_ball_zero_iff.mpr hlt) hmem
  · exact (mem_closedBall_zero_iff.mp (hR₀ hmem)).trans (le_max_left R₀ δ)

private noncomputable def mkPosHalfLineTestFunction (H : ℝ → ℝ)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H (Set.Ioi 0)) {δ R : ℝ} (hδ : 0 < δ)
    (hvan : ∀ r, 0 < r → r ∉ Set.Icc δ R → H r = 0) :
    𝓓(posHalfLine, ℝ) :=
  let g : ℝ → ℝ := fun r ↦ if 0 < r then H r else 0
  have hsupp : Function.support g ⊆ Set.Icc δ R := by
    intro r hr
    simp only [Function.mem_support, g] at hr
    split_ifs at hr with hr_pos
    · by_contra hnot; exact hr (hvan r hr_pos hnot)
    · exact absurd rfl hr
  { toFun := g
    contDiff' := contDiff_iff_contDiffAt.mpr fun r₀ ↦ by
      by_cases hr₀ : 0 < r₀
      · refine (hH.contDiffAt (isOpen_Ioi.mem_nhds hr₀)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hr₀] with r (hr : 0 < r)
        simp [g, hr]
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds (lt_of_le_of_lt (not_lt.mp hr₀) hδ)] with r (hr : r < δ)
        change (if 0 < r then H r else 0) = 0
        split_ifs with hr_pos
        · exact hvan r hr_pos fun hmem ↦ hr.not_ge hmem.1
        · rfl
    hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
    tsupport_subset' := (closure_minimal hsupp isClosed_Icc).trans fun _ hr ↦ by
      rw [SetLike.mem_coe, mem_posHalfLine_iff]; exact lt_of_lt_of_le hδ hr.1 }

private theorem mkPosHalfLineTestFunction_apply_of_pos (H : ℝ → ℝ)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H (Set.Ioi 0)) {δ R : ℝ} (hδ : 0 < δ)
    (hvan : ∀ r, 0 < r → r ∉ Set.Icc δ R → H r = 0) {r : ℝ} (hr : 0 < r) :
    mkPosHalfLineTestFunction H hH hδ hvan r = H r := by
  change (if 0 < r then H r else 0) = H r; split_ifs; rfl

private theorem deriv_mkPosHalfLineTestFunction_of_pos (H : ℝ → ℝ)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H (Set.Ioi 0)) {δ R : ℝ} (hδ : 0 < δ)
    (hvan : ∀ r, 0 < r → r ∉ Set.Icc δ R → H r = 0) {r : ℝ} (hr : 0 < r) :
    deriv (mkPosHalfLineTestFunction H hH hδ hvan) r = deriv H r := by
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact mkPosHalfLineTestFunction_apply_of_pos H hH hδ hvan hs

/-! ### 3. Weighted radial estimate -/

private theorem radial_part_integrable_and_bound {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : a ≠ (N : ℝ))
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      (|⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) x, x⟫_ℝ - u x| ^ N / ‖x‖ ^ (2 * N)) *
        ‖x‖ ^ a) volume ∧
    ∫ x : EuclideanSpace ℝ (Fin N),
        (|⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) x, x⟫_ℝ - u x| ^ N / ‖x‖ ^ (2 * N)) *
          ‖x‖ ^ a ≤
      ((N : ℝ) / |(N : ℝ) - a|) ^ N *
        ∫ x : EuclideanSpace ℝ (Fin N), |radialSecondDerivAt u x| ^ N * ‖x‖ ^ a := by
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    (|⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) x, x⟫_ℝ - u x| ^ N / ‖x‖ ^ (2 * N)) * ‖x‖ ^ a
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ |radialSecondDerivAt u x| ^ N * ‖x‖ ^ a
  have hgrad_cont : Continuous (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) :=
    (contDiff_two_of_testFunction u).continuous_gradient (by norm_num)
  have hf_meas : Measurable f :=
    ((((hgrad_cont.inner continuous_id).sub u.continuous).abs.pow N).measurable.div
      ((continuous_norm.pow (2 * N)).measurable)).mul (continuous_norm.measurable.pow_const a)
  have hg_meas : Measurable g :=
    (((continuous_radialSecondDerivAt_of_testFunction u).abs.pow N).measurable).mul
      (continuous_norm.measurable.pow_const a)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦
    mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (norm_nonneg x) _))
      (Real.rpow_nonneg (norm_nonneg x) a)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg x) a)
  obtain ⟨δ, R, hδ_pos, -, hann⟩ := exists_annulus_tsupport_subset u
  refine integral_le_const_mul_integral_of_ray_lintegral_le hN (by positivity)
    hf_meas hf_nn hg_meas hg_nn (integrable_abs_radialSecondDerivAt_pow_mul_rpow hN a u) fun ω ↦ ?_
  let H : ℝ → ℝ := fun r ↦ r * radialDeriv u ω r - u (r • ω.1)
  have hrd_eq : radialDeriv (u : EuclideanSpace ℝ (Fin N) → ℝ) ω =
      fun r ↦ ⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) (r • ω.1), ω.1⟫_ℝ :=
    funext fun r ↦ radialDeriv_eq_inner_gradient (differentiable_of_testFunction u _)
  have hH_smooth : ContDiffOn ℝ (⊤ : ℕ∞) H (Set.Ioi 0) := by
    have hray : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ r • ω.1) :=
      contDiff_id.smul (contDiff_const (c := ω.1))
    have hglob : ContDiff ℝ (⊤ : ℕ∞) H := by
      dsimp [H]; rw [hrd_eq]
      exact (contDiff_id.mul (((contDiff_gradient_of_testFunction u).comp hray).inner ℝ
        (contDiff_const (c := ω.1)))).sub (u.contDiff.comp hray)
    exact hglob.contDiffOn
  have hH_van : ∀ r, 0 < r → r ∉ Set.Icc δ R → H r = 0 := by
    intro r hr hnot
    have hx_not : r • ω.1 ∉ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ) :=
      hann (r • ω.1) (by
        rwa [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le])
    dsimp [H]; rw [hrd_eq]; dsimp only
    rw [image_eq_zero_of_notMem_tsupport hx_not, TauCeti.gradient_of_notMem_tsupport hx_not]; simp
  let g_ω : 𝓓(posHalfLine, ℝ) := mkPosHalfLineTestFunction H hH_smooth hδ_pos hH_van
  have hβ : a - (N : ℝ) - 1 ≠ -1 := fun h ↦ ha (by linarith)
  have h_ofReal := lintegral_weighted_hardy_Ioi hN hβ g_ω
  have habs_eq : |a - (N : ℝ) - 1 + 1| = |(N : ℝ) - a| := by
    rw [show a - (N : ℝ) - 1 + 1 = a - (N : ℝ) by ring, abs_sub_comm]
  rw [habs_eq] at h_ofReal
  have hLHS_congr : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (N - 1) * f (r • ω.1)) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (a - (N : ℝ) - 1) * |g_ω r| ^ N) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ congrArg ENNReal.ofReal ?_
    have hnorm : ‖r • ω.1‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
    have hg_r : g_ω r = ⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) (r • ω.1), r • ω.1⟫_ℝ -
        u (r • ω.1) := by
      rw [mkPosHalfLineTestFunction_apply_of_pos H hH_smooth hδ_pos hH_van hr]
      dsimp [H]; rw [hrd_eq, real_inner_smul_right]
    have hrpow : r ^ (N - 1) * (1 / r ^ (2 * N) * r ^ a) = r ^ (a - (N : ℝ) - 1) := by
      rw [one_div, ← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one,
        ← Real.rpow_natCast r (2 * N), ← Real.rpow_neg hr.le, ← mul_assoc,
        ← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1; push_cast; ring
    dsimp [f]; rw [hnorm, ← hg_r, ← hrpow]; ring
  have hRHS_congr : ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (a - (N : ℝ) - 1 + (N : ℝ)) * |deriv g_ω r| ^ N) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (N - 1) * g (r • ω.1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ congrArg ENNReal.ofReal ?_
    have hnorm : ‖r • ω.1‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
    have hu2 : ContDiffAt ℝ 2 (u : EuclideanSpace ℝ (Fin N) → ℝ) (r • ω.1) :=
      (contDiff_two_of_testFunction u).contDiffAt
    have hdg : deriv g_ω r = r * radialSecondDerivAt u (r • ω.1) := by
      rw [deriv_mkPosHalfLineTestFunction_of_pos H hH_smooth hδ_pos hH_van hr]
      dsimp [H]; rw [deriv_mul_radialDeriv_sub_eq hu2, radialSecondDerivAt_smul_unit hr hu2]
    have hrpow : r ^ (a - (N : ℝ) - 1 + (N : ℝ)) * r ^ N = r ^ (N - 1) * r ^ a := by
      rw [← Real.rpow_natCast r N, ← Real.rpow_add hr, ← Real.rpow_natCast r (N - 1),
        Nat.cast_sub hN, Nat.cast_one, ← Real.rpow_add hr]
      congr 1; ring
    dsimp [g]; rw [hnorm, hdg, abs_mul, abs_of_pos hr, mul_pow, ← mul_assoc, hrpow]; ring
  rwa [hLHS_congr, ← hRHS_congr]

/-- **Weighted radial Hardy–Rellich estimate in terms of `radialSecondDerivAt`.**
For `1 ≤ N`, `a ≠ N`, and `u ∈ 𝓓(puncturedEuclidean N, ℝ)`,
$$\int_{\mathbb{R}^N} \frac{|\langle \nabla u(x), x \rangle - u(x)|^N}{\|x\|^{2N}} \|x\|^a\,dx
  \le \left(\frac{N}{|N - a|}\right)^N \int_{\mathbb{R}^N} |\partial_{rr} u(x)|^N \|x\|^a\,dx.$$ -/
theorem radial_part_weighted_bound_radialSecondDerivAt {N : ℕ} (hN : 1 ≤ N) {a : ℝ}
    (ha : a ≠ (N : ℝ)) (u : 𝓓(puncturedEuclidean N, ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        (|⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) x, x⟫_ℝ - u x| ^ N / ‖x‖ ^ (2 * N)) *
          ‖x‖ ^ a ≤
      ((N : ℝ) / |(N : ℝ) - a|) ^ N *
        ∫ x : EuclideanSpace ℝ (Fin N), |radialSecondDerivAt u x| ^ N * ‖x‖ ^ a :=
  (radial_part_integrable_and_bound hN ha u).2

/-- **Weighted radial Hardy–Rellich estimate in terms of the Hilbert–Schmidt Hessian norm.**
For `1 ≤ N`, `a ≠ N`, and `u ∈ 𝓓(puncturedEuclidean N, ℝ)`,
$$\int_{\mathbb{R}^N} \frac{|\langle \nabla u(x), x \rangle - u(x)|^N}{\|x\|^{2N}} \|x\|^a\,dx
  \le \left(\frac{N}{|N - a|}\right)^N \int_{\mathbb{R}^N} |D^2 u(x)|^N \|x\|^a\,dx.$$ -/
theorem radial_part_weighted_bound {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : a ≠ (N : ℝ))
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        (|⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) x, x⟫_ℝ - u x| ^ N / ‖x‖ ^ (2 * N)) *
          ‖x‖ ^ a ≤
      ((N : ℝ) / |(N : ℝ) - a|) ^ N *
        ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N * ‖x‖ ^ a := by
  refine (radial_part_weighted_bound_radialSecondDerivAt hN ha u).trans ?_
  refine mul_le_mul_of_nonneg_left
    (integral_mono (integrable_abs_radialSecondDerivAt_pow_mul_rpow hN a u)
      (integrable_hessianHSNorm_pow_mul_rpow hN a u) fun x ↦ ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_radialSecondDerivAt_le_hessianHSNorm u x) N)
    (Real.rpow_nonneg (norm_nonneg x) a)

/-! ### 4. Weighted angular estimate -/

private theorem continuous_sphericalGrad_of_testFunction {N : ℕ}
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    Continuous (sphericalGrad (u : EuclideanSpace ℝ (Fin N) → ℝ)) := by
  have hgrad_cont : Continuous (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) :=
    (contDiff_two_of_testFunction u).continuous_gradient (by norm_num)
  have hu_diff := differentiable_of_testFunction u
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have h0_notMem :
        (0 : EuclideanSpace ℝ (Fin N)) ∉ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ) :=
      fun h0 ↦ (mem_puncturedEuclidean_iff.mp (u.tsupport_subset h0)) rfl
    refine continuousAt_const (y := (0 : EuclideanSpace ℝ (Fin N))).congr ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h0_notMem] with y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [sphericalGrad_def]
    · obtain ⟨ω, hy_pos, hy_eq, _, _⟩ := exists_unit_ray hy0
      have hdecomp := gradient_eq_radialDeriv_add_sphericalGrad hy_pos (hu_diff (‖y‖ • ω.1))
      rw [radialDeriv_eq_inner_gradient (hu_diff _), hy_eq,
        TauCeti.gradient_of_notMem_tsupport hy] at hdecomp
      simp only [inner_zero_left, zero_smul, zero_add] at hdecomp
      exact ((smul_eq_zero.mp hdecomp.symm).resolve_left (one_div_ne_zero hy_pos.ne')).symm
  · have hev : sphericalGrad (u : EuclideanSpace ℝ (Fin N) → ℝ) =ᶠ[𝓝 x]
        fun y ↦ ‖y‖ • gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) y -
          (‖y‖⁻¹ * ⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) y, y⟫_ℝ) • y := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      obtain ⟨ω, hy_pos, hy_eq, hunit, hinner⟩ := exists_unit_ray (mem_compl_singleton_iff.mp hy)
      have hdecomp := gradient_eq_radialDeriv_add_sphericalGrad hy_pos (hu_diff (‖y‖ • ω.1))
      rw [radialDeriv_eq_inner_gradient (hu_diff _), hy_eq] at hdecomp
      have h1 := congrArg (‖y‖ • ·) hdecomp
      simp only [smul_add, smul_smul, mul_one_div_cancel hy_pos.ne', one_smul] at h1
      have hrad_term : (‖y‖ * ⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) y, ω.1⟫_ℝ) • ω.1 =
          (‖y‖⁻¹ * ⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) y, y⟫_ℝ) • y := by
        rw [hinner, ← hunit, smul_smul, mul_comm]
      rw [hrad_term] at h1
      exact eq_sub_of_add_eq' h1.symm
    refine ContinuousAt.congr ?_ hev.symm
    have hinv : ContinuousAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖⁻¹) x :=
      continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)
    exact (continuous_norm.continuousAt.smul hgrad_cont.continuousAt).sub
      ((hinv.mul (hgrad_cont.continuousAt.inner continuousAt_id)).smul continuousAt_id)

private theorem sqrt_add_sq_sub_eq_div {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    √(A + ε ^ 2) - ε = A / (√(A + ε ^ 2) + ε) := by
  have hden_pos : 0 < √(A + ε ^ 2) + ε := by positivity
  rw [eq_div_iff hden_pos.ne']
  calc
    (√(A + ε ^ 2) - ε) * (√(A + ε ^ 2) + ε) = √(A + ε ^ 2) ^ 2 - ε ^ 2 := by ring
    _ = (A + ε ^ 2) - ε ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    _ = A := by ring

private theorem angular_part_integrable_and_bound {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : a ≠ 0)
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      (‖sphericalGrad u x‖ ^ N / ‖x‖ ^ (2 * N)) * ‖x‖ ^ a) volume ∧
    ∫ x : EuclideanSpace ℝ (Fin N),
        (‖sphericalGrad u x‖ ^ N / ‖x‖ ^ (2 * N)) * ‖x‖ ^ a ≤
      ((N : ℝ) / |a|) ^ N *
        ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N * ‖x‖ ^ a := by
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    (‖sphericalGrad u x‖ ^ N / ‖x‖ ^ (2 * N)) * ‖x‖ ^ a
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ hessianHSNorm u x ^ N * ‖x‖ ^ a
  have hf_meas : Measurable f :=
    ((((continuous_sphericalGrad_of_testFunction u).norm.pow N).measurable).div
      ((continuous_norm.pow (2 * N)).measurable)).mul (continuous_norm.measurable.pow_const a)
  have hg_meas : Measurable g :=
    (((continuous_hessianHSNorm_of_testFunction u).pow N).measurable).mul
      (continuous_norm.measurable.pow_const a)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦
    mul_nonneg (div_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg x) _))
      (Real.rpow_nonneg (norm_nonneg x) a)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg (pow_nonneg (hessianHSNorm_nonneg u x) _) (Real.rpow_nonneg (norm_nonneg x) a)
  obtain ⟨δ, R, hδ_pos, -, hann⟩ := exists_annulus_tsupport_subset u
  refine integral_le_const_mul_integral_of_ray_lintegral_le hN (by positivity)
    hf_meas hf_nn hg_meas hg_nn (integrable_hessianHSNorm_pow_mul_rpow hN a u) fun ω ↦ ?_
  let P : ℝ → EuclideanSpace ℝ (Fin N) := fun r ↦ (1 / r) • sphericalGrad u (r • ω.1)
  let Q : ℝ → EuclideanSpace ℝ (Fin N) := fun r ↦
    gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) (r • ω.1) -
      ⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) (r • ω.1), ω.1⟫_ℝ • ω.1
  have hQ_smooth : ContDiff ℝ (⊤ : ℕ∞) Q := by
    dsimp [Q]
    have hray_grad : ContDiff ℝ (⊤ : ℕ∞)
        (fun r : ℝ ↦ gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) (r • ω.1)) :=
      (contDiff_gradient_of_testFunction u).comp (contDiff_id.smul (contDiff_const (c := ω.1)))
    exact hray_grad.sub ((hray_grad.inner ℝ (contDiff_const (c := ω.1))).smul
      (contDiff_const (c := ω.1)))
  have hPQ_on : ∀ r, 0 < r → P r = Q r := by
    intro r hr
    have hdecomp := gradient_eq_radialDeriv_add_sphericalGrad hr
      (differentiable_of_testFunction u (r • ω.1))
    rw [radialDeriv_eq_inner_gradient (differentiable_of_testFunction u _)] at hdecomp
    exact eq_sub_of_add_eq' hdecomp.symm
  have hP_smooth : ContDiffOn ℝ (⊤ : ℕ∞) P (Set.Ioi 0) :=
    hQ_smooth.contDiffOn.congr fun r hr ↦ hPQ_on r hr
  have hP_van : ∀ r, 0 < r → r ∉ Set.Icc δ R → P r = 0 := by
    intro r hr hnot
    have hx_not : r • ω.1 ∉ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ) :=
      hann (r • ω.1) (by
        rwa [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le])
    rw [hPQ_on r hr]; dsimp [Q]; simp [TauCeti.gradient_of_notMem_tsupport hx_not]
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  let H : ℕ → ℝ → ℝ := fun n r ↦ √(⟪P r, P r⟫_ℝ + ε n ^ 2) - ε n
  have hH_smooth : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (H n) (Set.Ioi 0) := by
    intro n
    have hin : ContDiffOn ℝ (⊤ : ℕ∞) (fun r ↦ ⟪P r, P r⟫_ℝ + ε n ^ 2) (Set.Ioi 0) :=
      (hP_smooth.inner ℝ hP_smooth).add contDiffOn_const
    have hsqrt_on : ContDiffOn ℝ (⊤ : ℕ∞) (fun r ↦ √(⟪P r, P r⟫_ℝ + ε n ^ 2)) (Set.Ioi 0) := by
      intro r hr
      have hpos : 0 < ⟪P r, P r⟫_ℝ + ε n ^ 2 := by
        rw [real_inner_self_eq_norm_sq]
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hε_pos n) 2)
      exact ((Real.contDiffAt_sqrt hpos.ne').comp r
        (hin.contDiffAt (isOpen_Ioi.mem_nhds hr))).contDiffWithinAt
    exact hsqrt_on.sub contDiffOn_const
  have hH_van : ∀ n r, 0 < r → r ∉ Set.Icc δ R → H n r = 0 := by
    intro n r hr hnot
    dsimp [H]; rw [hP_van r hr hnot, inner_zero_left, zero_add, Real.sqrt_sq (hε_pos n).le,
      sub_self]
  let φ : ℕ → 𝓓(posHalfLine, ℝ) := fun n ↦
    mkPosHalfLineTestFunction (H n) (hH_smooth n) hδ_pos (hH_van n)
  have hφ_nonneg : ∀ n r, 0 < r → 0 ≤ φ n r := by
    intro n r hr
    rw [mkPosHalfLineTestFunction_apply_of_pos _ _ _ _ hr]
    dsimp [H]; rw [real_inner_self_eq_norm_sq, sqrt_add_sq_sub_eq_div (sq_nonneg _) (hε_pos n)]
    positivity
  have hderiv_φ_le : ∀ n r, 0 < r → |deriv (φ n) r| ≤ hessianHSNorm u (r • ω.1) := by
    intro n r hr
    rw [deriv_mkPosHalfLineTestFunction_of_pos _ _ _ _ hr]
    have hdP : HasDerivAt P (deriv P r) r :=
      (((hP_smooth.of_le (by simp) : ContDiffOn ℝ 1 P (Set.Ioi 0)).contDiffAt
        (isOpen_Ioi.mem_nhds hr)).differentiableAt one_ne_zero).hasDerivAt
    have hdin : HasDerivAt (fun s ↦ ⟪P s, P s⟫_ℝ + ε n ^ 2) (2 * ⟪P r, deriv P r⟫_ℝ) r := by
      convert (hdP.inner ℝ hdP).add (hasDerivAt_const r (ε n ^ 2)) using 1
      rw [real_inner_comm (deriv P r) (P r)]; ring
    have hpos_in : 0 < ⟪P r, P r⟫_ℝ + ε n ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hε_pos n) 2)
    have hdH : HasDerivAt (H n)
        ((2 * ⟪P r, deriv P r⟫_ℝ) / (2 * √(⟪P r, P r⟫_ℝ + ε n ^ 2)) - 0) r :=
      (hdin.sqrt hpos_in.ne').sub (hasDerivAt_const r (ε n))
    rw [hdH.deriv, sub_zero, mul_div_mul_left _ _ two_ne_zero, real_inner_self_eq_norm_sq,
      abs_div, abs_of_pos (Real.sqrt_pos.mpr (by rw [← real_inner_self_eq_norm_sq]; exact hpos_in))]
    have hle_sqrt : ‖P r‖ ≤ √(‖P r‖ ^ 2 + ε n ^ 2) :=
      (Real.sqrt_sq (norm_nonneg (P r))).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    have hdiv_le : |⟪P r, deriv P r⟫_ℝ| / √(‖P r‖ ^ 2 + ε n ^ 2) ≤ ‖deriv P r‖ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      calc
        |⟪P r, deriv P r⟫_ℝ| ≤ ‖P r‖ * ‖deriv P r‖ := abs_real_inner_le_norm _ _
        _ ≤ √(‖P r‖ ^ 2 + ε n ^ 2) * ‖deriv P r‖ :=
            mul_le_mul_of_nonneg_right hle_sqrt (norm_nonneg _)
        _ = ‖deriv P r‖ * √(‖P r‖ ^ 2 + ε n ^ 2) := mul_comm _ _
    exact hdiv_le.trans (norm_deriv_inv_smul_sphericalGrad_le_hessianHSNorm_of_testFunction u ω hr)
  let seq : ℕ → ℝ → ℝ≥0∞ := fun n r ↦
    if 0 < r then ENNReal.ofReal (r ^ (a - 1) * |φ n r| ^ N) else 0
  have hseq_meas : ∀ n, Measurable (seq n) := fun n ↦
    Measurable.ite measurableSet_Ioi
      (((measurable_id.pow_const (a - 1)).mul
        (((φ n).continuous.abs.pow N).measurable)).ennreal_ofReal) measurable_const
  have hseq_mono : Monotone seq := by
    intro m n hmn r; dsimp [seq]; split_ifs with hr
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _))
      rw [abs_of_nonneg (hφ_nonneg m r hr), abs_of_nonneg (hφ_nonneg n r hr)]
      refine pow_le_pow_left₀ (hφ_nonneg m r hr) ?_ N
      rw [mkPosHalfLineTestFunction_apply_of_pos _ _ _ _ hr,
        mkPosHalfLineTestFunction_apply_of_pos _ _ _ _ hr]
      dsimp [H]
      rw [real_inner_self_eq_norm_sq, sqrt_add_sq_sub_eq_div (sq_nonneg _) (hε_pos m),
        sqrt_add_sq_sub_eq_div (sq_nonneg _) (hε_pos n)]
      have hε_le : ε n ≤ ε m :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      have hden_le : √(‖P r‖ ^ 2 + ε n ^ 2) + ε n ≤ √(‖P r‖ ^ 2 + ε m ^ 2) + ε m :=
        add_le_add (Real.sqrt_le_sqrt (add_le_add_right
          (pow_le_pow_left₀ (hε_pos n).le hε_le 2) _)) hε_le
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
    · exact le_rfl
  have h_step : ∀ n : ℕ, ∫⁻ r in Set.Ioi (0 : ℝ), seq n r ≤
      ENNReal.ofReal (((N : ℝ) / |a|) ^ N) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (N - 1) * g (r • ω.1)) := by
    intro n
    have h_ofReal := lintegral_weighted_hardy_Ioi hN (β := a - 1) (fun h ↦ ha (by linarith)) (φ n)
    rw [sub_add_cancel] at h_ofReal
    have hLHS_eq : ∫⁻ r in Set.Ioi (0 : ℝ), seq n r =
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (a - 1) * |φ n r| ^ N) :=
      setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by simp [seq, hr]
    rw [hLHS_eq]
    refine h_ofReal.trans (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_) _)
    have hr_pos : 0 < r := hr
    have hnorm : ‖r • ω.1‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr_pos.le]
    have hrpow : r ^ (a - 1 + (N : ℝ)) = r ^ (N - 1) * r ^ a := by
      rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one, ← Real.rpow_add hr_pos]
      congr 1; ring
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [g]; rw [hnorm, hrpow, mul_right_comm (r ^ (N - 1)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hderiv_φ_le n r hr_pos) N)
        (pow_nonneg hr_pos.le _)) (Real.rpow_nonneg hr_pos.le _)
  have hiSup_eq : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (N - 1) * f (r • ω.1)) =
      ⨆ n : ℕ, ∫⁻ r in Set.Ioi (0 : ℝ), seq n r := by
    rw [← lintegral_iSup hseq_meas hseq_mono]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hε_lim : Tendsto ε atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim_real : Tendsto (fun n ↦ r ^ (a - 1) * |φ n r| ^ N) atTop
        (𝓝 (r ^ (a - 1) * ‖P r‖ ^ N)) := by
      have hcongr : (fun n ↦ r ^ (a - 1) * |φ n r| ^ N) =
          fun n ↦ r ^ (a - 1) * |√(‖P r‖ ^ 2 + ε n ^ 2) - ε n| ^ N :=
        funext fun n ↦ by
          rw [mkPosHalfLineTestFunction_apply_of_pos _ _ _ _ hr]
          dsimp [H]; rw [real_inner_self_eq_norm_sq]
      rw [hcongr]
      let K : ℝ → ℝ := fun t ↦ r ^ (a - 1) * |√(‖P r‖ ^ 2 + t ^ 2) - t| ^ N
      have hK_cont : Continuous K := by dsimp [K]; fun_prop
      have hK0 : K 0 = r ^ (a - 1) * ‖P r‖ ^ N := by
        dsimp [K]; simp [Real.sqrt_sq (norm_nonneg (P r))]
      rw [← hK0]; exact (hK_cont.tendsto 0).comp hε_lim
    have hlim_enn : Tendsto (fun n ↦ seq n r) atTop
        (𝓝 (ENNReal.ofReal (r ^ (a - 1) * ‖P r‖ ^ N))) := by
      have hseq_r : (fun n ↦ seq n r) = fun n ↦ ENNReal.ofReal (r ^ (a - 1) * |φ n r| ^ N) :=
        funext fun n ↦ by simp [seq, hr]
      rw [hseq_r]; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_real
    rw [tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hseq_mono hmn r) hlim_enn]
    congr 1
    have hnorm : ‖r • ω.1‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
    have hP_norm : ‖P r‖ ^ N = ‖sphericalGrad u (r • ω.1)‖ ^ N / r ^ N := by
      dsimp [P]; rw [norm_smul, one_div, Real.norm_eq_abs, abs_inv, abs_of_pos hr, mul_pow,
        inv_pow, div_eq_inv_mul]
    have hrpow : r ^ (N - 1) * (1 / r ^ (2 * N) * r ^ a) = r ^ (a - 1) * (1 / r ^ N) := by
      rw [one_div, one_div, ← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one,
        ← Real.rpow_natCast r (2 * N), ← Real.rpow_neg hr.le,
        ← Real.rpow_natCast r N, ← Real.rpow_neg hr.le,
        ← mul_assoc, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1; push_cast; ring
    dsimp [f]; rw [hnorm, hP_norm]
    calc
      r ^ (N - 1) * (‖sphericalGrad u (r • ω.1)‖ ^ N / r ^ (2 * N) * r ^ a)
          = (r ^ (N - 1) * (1 / r ^ (2 * N) * r ^ a)) * ‖sphericalGrad u (r • ω.1)‖ ^ N := by ring
      _ = (r ^ (a - 1) * (1 / r ^ N)) * ‖sphericalGrad u (r • ω.1)‖ ^ N := by rw [hrpow]
      _ = r ^ (a - 1) * (‖sphericalGrad u (r • ω.1)‖ ^ N / r ^ N) := by ring
  rw [hiSup_eq]; exact iSup_le h_step

/-- **Weighted angular Hardy–Rellich estimate.**
For `1 ≤ N`, `a ≠ 0`, and `u ∈ 𝓓(puncturedEuclidean N, ℝ)`,
$$\int_{\mathbb{R}^N} \frac{\|\nabla_{\mathbb{S}^{N-1}} u(x)\|^N}{\|x\|^{2N}} \|x\|^a\,dx
  \le \left(\frac{N}{|a|}\right)^N \int_{\mathbb{R}^N} |D^2 u(x)|^N \|x\|^a\,dx.$$ -/
theorem angular_part_weighted_bound {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : a ≠ 0)
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        (‖sphericalGrad u x‖ ^ N / ‖x‖ ^ (2 * N)) * ‖x‖ ^ a ≤
      ((N : ℝ) / |a|) ^ N *
        ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N * ‖x‖ ^ a :=
  (angular_part_integrable_and_bound hN ha u).2

/-! ### 5. Radial Emden–Fowler integral identities and sharp radial constant -/

private theorem toSphere_real_univ_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hball_pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)
  exact mul_pos hN_pos (ENNReal.toReal_pos hball_pos.ne' measure_ball_lt_top.ne)

private theorem norm_gradient_div_norm_eq_radial_of_sphericalGrad_zero {N : ℕ}
    (u : 𝓓(puncturedEuclidean N, ℝ))
    (hsg : ∀ x, sphericalGrad (u : EuclideanSpace ℝ (Fin N) → ℝ) x = 0)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖gradient (fun y ↦ u y / ‖y‖) x‖ =
      |⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) x, x⟫_ℝ - u x| / ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h0_notMem :
        (0 : EuclideanSpace ℝ (Fin N)) ∉ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ) :=
      fun h0 ↦ (mem_puncturedEuclidean_iff.mp (u.tsupport_subset h0)) rfl
    have hw_notMem :
        (0 : EuclideanSpace ℝ (Fin N)) ∉
          tsupport (fun y : EuclideanSpace ℝ (Fin N) ↦ u y / ‖y‖) :=
      fun hmem ↦ (mem_puncturedEuclidean_iff.mp (tsupport_div_norm_subset u hmem)) rfl
    rw [TauCeti.gradient_of_notMem_tsupport hw_notMem,
      TauCeti.gradient_of_notMem_tsupport h0_notMem,
      image_eq_zero_of_notMem_tsupport h0_notMem]; simp
  · obtain ⟨ω, hx_pos, hx_eq, _, hinner⟩ := exists_unit_ray hx
    have hsq := norm_gradient_div_norm_sq_eq hx_pos
      (differentiable_of_testFunction u (‖x‖ • ω.1))
    rw [radialDeriv_eq_inner_gradient (differentiable_of_testFunction u _), hx_eq, hsg x,
      norm_zero, hinner] at hsq
    have hsq' : ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ 2 =
        (|⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) x, x⟫_ℝ - u x| / ‖x‖ ^ 2) ^ 2 := by
      rw [hsq, div_pow, sq_abs]; ring
    have hsqrt := congrArg Real.sqrt hsq'
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (div_nonneg (abs_nonneg _) (sq_nonneg ‖x‖))] at hsqrt

/-- **Weighted radial Hardy–Rellich inequality in terms of `radialSecondDerivAt`.**
For `1 ≤ N`, `a ≠ N` (including `a = 0`), and any radial `u ∈ 𝓓(puncturedEuclidean N, ℝ)`,
$$\int_{\mathbb{R}^N} \left\|\nabla\left(\frac{u(x)}{\|x\|}\right)\right\|^N \|x\|^a\,dx
  \le \left(\frac{N}{|N - a|}\right)^N \int_{\mathbb{R}^N} |\partial_{rr} u(x)|^N \|x\|^a\,dx.$$ -/
theorem weighted_hardy_rellich_of_isRadial_radialSecondDerivAt {N : ℕ} (hN : 1 ≤ N) {a : ℝ}
    (ha : a ≠ (N : ℝ)) (u : 𝓓(puncturedEuclidean N, ℝ))
    (hu : IsRadial (u : EuclideanSpace ℝ (Fin N) → ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a ≤
      ((N : ℝ) / |(N : ℝ) - a|) ^ N *
        ∫ x : EuclideanSpace ℝ (Fin N), |radialSecondDerivAt u x| ^ N * ‖x‖ ^ a := by
  obtain ⟨v, rfl⟩ := (isRadial_testFunction_iff_exists_radialFromLog hN u).mp hu
  let ψ : ℝ → ℝ := fun r ↦ if r = 0 then 0 else v (Real.log r)
  have hu_eq : (radialFromLog N v : EuclideanSpace ℝ (Fin N) → ℝ) = fun y ↦ ψ ‖y‖ := by
    ext y; rcases eq_or_ne y 0 with rfl | hy
    · simp [ψ]
    · rw [radialFromLog_apply_of_ne_zero v hy]; simp [ψ, norm_ne_zero_iff.mpr hy]
  have hsg : ∀ x, sphericalGrad (radialFromLog N v : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 :=
    fun x ↦ by rw [hu_eq, sphericalGrad_comp_norm]
  have hcongr : (fun x : EuclideanSpace ℝ (Fin N) ↦
        ‖gradient (fun y ↦ radialFromLog N v y / ‖y‖) x‖ ^ N * ‖x‖ ^ a) =
      fun x ↦
        (|⟪gradient (radialFromLog N v : EuclideanSpace ℝ (Fin N) → ℝ) x, x⟫_ℝ -
            radialFromLog N v x| ^ N / ‖x‖ ^ (2 * N)) * ‖x‖ ^ a :=
    funext fun x ↦ by
      rw [norm_gradient_div_norm_eq_radial_of_sphericalGrad_zero (radialFromLog N v) hsg x,
        div_pow, ← pow_mul]
  rw [hcongr]
  exact radial_part_weighted_bound_radialSecondDerivAt hN ha (radialFromLog N v)

/-- **Weighted radial Hardy–Rellich inequality in terms of the Hilbert–Schmidt Hessian norm.**
For `1 ≤ N`, `a ≠ N` (including `a = 0`), and any radial `u ∈ 𝓓(puncturedEuclidean N, ℝ)`,
$$\int_{\mathbb{R}^N} \left\|\nabla\left(\frac{u(x)}{\|x\|}\right)\right\|^N \|x\|^a\,dx
  \le \left(\frac{N}{|N - a|}\right)^N \int_{\mathbb{R}^N} |D^2 u(x)|^N \|x\|^a\,dx.$$ -/
theorem weighted_hardy_rellich_of_isRadial {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : a ≠ (N : ℝ))
    (u : 𝓓(puncturedEuclidean N, ℝ)) (hu : IsRadial (u : EuclideanSpace ℝ (Fin N) → ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a ≤
      ((N : ℝ) / |(N : ℝ) - a|) ^ N *
        ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N * ‖x‖ ^ a := by
  refine (weighted_hardy_rellich_of_isRadial_radialSecondDerivAt hN ha u hu).trans ?_
  refine mul_le_mul_of_nonneg_left
    (integral_mono (integrable_abs_radialSecondDerivAt_pow_mul_rpow hN a u)
      (integrable_hessianHSNorm_pow_mul_rpow hN a u) fun x ↦ ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_radialSecondDerivAt_le_hessianHSNorm u x) N)
    (Real.rpow_nonneg (norm_nonneg x) a)

private theorem integral_polar_emdenFowler_eq {N : ℕ} (hN : 1 ≤ N) (a : ℝ)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF_int : Integrable F volume) (Φ : ℝ → ℝ)
    (hray : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ {r : ℝ}, 0 < r →
      F (r • ω.1) = (|Φ (Real.log r)| / r ^ 2) ^ N * r ^ a) :
    ∫ x : EuclideanSpace ℝ (Fin N), F x =
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ *
        ∫ t : ℝ, |Φ t| ^ N * Real.exp ((a - (N : ℝ)) * t) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hF_int, finrank_euclideanSpace_fin]
  have hray_eq : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) • F (r • ω.1)) =
        ∫ t : ℝ, |Φ t| ^ N * Real.exp ((a - (N : ℝ)) * t) := by
    intro ω
    have hcongr : ∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) • F (r • ω.1) =
        ∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) * ((|Φ (Real.log r)| / r ^ 2) ^ N * r ^ a) :=
      setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by rw [smul_eq_mul, hray ω hr]
    rw [hcongr, ← MeasureTheory.integral_comp_exp]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [smul_eq_mul, Real.log_exp, div_pow, ← Real.exp_nat_mul, ← Real.exp_mul]
    have hexp_alg : Real.exp t * (Real.exp (↑(N - 1) * t) *
        (1 / Real.exp (↑N * (↑2 * t)) * Real.exp (t * a))) = Real.exp ((a - (N : ℝ)) * t) := by
      rw [one_div, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; rw [Nat.cast_sub hN, Nat.cast_one]; ring
    calc
      Real.exp t * (Real.exp (↑(N - 1) * t) *
          (|Φ t| ^ N / Real.exp (↑N * (↑2 * t)) * Real.exp (t * a)))
          = |Φ t| ^ N * (Real.exp t * (Real.exp (↑(N - 1) * t) *
              (1 / Real.exp (↑N * (↑2 * t)) * Real.exp (t * a)))) := by ring
      _ = |Φ t| ^ N * Real.exp ((a - (N : ℝ)) * t) := by rw [hexp_alg]
  rw [integral_congr_ae (ae_of_all _ hray_eq), integral_const, smul_eq_mul]

private theorem integral_radialFromLog_gradient_div_norm_eq {N : ℕ} (hN : 1 ≤ N) (a : ℝ)
    (v : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        ‖gradient (fun y ↦ radialFromLog N v y / ‖y‖) x‖ ^ N * ‖x‖ ^ a =
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ *
        ∫ t : ℝ, |deriv v t - v t| ^ N * Real.exp ((a - (N : ℝ)) * t) := by
  let u := radialFromLog N v
  let ψ : ℝ → ℝ := fun r ↦ if r = 0 then 0 else v (Real.log r)
  have hu_eq : (u : EuclideanSpace ℝ (Fin N) → ℝ) = fun y ↦ ψ ‖y‖ := by
    ext y; rcases eq_or_ne y 0 with rfl | hy
    · simp [u, ψ]
    · rw [radialFromLog_apply_of_ne_zero v hy]; simp [ψ, norm_ne_zero_iff.mpr hy]
  have hv_diff : Differentiable ℝ v :=
    (v.contDiff.of_le (by simp) : ContDiff ℝ 1 v).differentiable one_ne_zero
  have hψ_deriv : ∀ {r : ℝ}, 0 < r → HasDerivAt ψ (deriv v (Real.log r) * r⁻¹) r := fun hr ↦
    (((hv_diff _).hasDerivAt.comp _ (Real.hasDerivAt_log hr.ne')).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s); simp [ψ, hs.ne'])
  refine integral_polar_emdenFowler_eq hN a
    (integrable_norm_gradient_div_norm_pow_mul_rpow hN a u) (fun t ↦ deriv v t - v t)
    fun ω r hr ↦ ?_
  have hnorm : ‖r • ω.1‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
  have hψ_r : r * deriv ψ r - ψ r = deriv v (Real.log r) - v (Real.log r) := by
    rw [(hψ_deriv hr).deriv]; simp only [ψ, hr.ne', ↓reduceIte]; field_simp [hr.ne']
  rw [hu_eq, norm_gradient_comp_norm_div_norm ω hr (hψ_deriv hr).differentiableAt, hψ_r, hnorm]

private theorem integral_radialFromLog_radialSecondDerivAt_eq {N : ℕ} (hN : 1 ≤ N) (a : ℝ)
    (v : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        |radialSecondDerivAt (radialFromLog N v) x| ^ N * ‖x‖ ^ a =
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ *
        ∫ t : ℝ, |iteratedDeriv 2 v t - deriv v t| ^ N * Real.exp ((a - (N : ℝ)) * t) := by
  let u := radialFromLog N v
  let ψ : ℝ → ℝ := fun r ↦ if r = 0 then 0 else v (Real.log r)
  have hu_eq : (u : EuclideanSpace ℝ (Fin N) → ℝ) = fun y ↦ ψ ‖y‖ := by
    ext y; rcases eq_or_ne y 0 with rfl | hy
    · simp [u, ψ]
    · rw [radialFromLog_apply_of_ne_zero v hy]; simp [ψ, norm_ne_zero_iff.mpr hy]
  have hv_diff : Differentiable ℝ v :=
    (v.contDiff.of_le (by simp) : ContDiff ℝ 1 v).differentiable one_ne_zero
  have hdv_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv v) := (contDiff_infty_iff_deriv.mp v.contDiff).2
  have hdv_diff : Differentiable ℝ (deriv v) :=
    (hdv_smooth.of_le (by simp) : ContDiff ℝ 1 (deriv v)).differentiable one_ne_zero
  have hψ_deriv_ev : ∀ {r : ℝ}, 0 < r → deriv ψ =ᶠ[𝓝 r] fun s ↦ deriv v (Real.log s) * s⁻¹ := by
    intro r hr
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    have hev : ψ =ᶠ[𝓝 s] fun τ ↦ v (Real.log τ) := by
      filter_upwards [Ioi_mem_nhds hs] with τ (hτ : 0 < τ); simp [ψ, hτ.ne']
    exact (((hv_diff (Real.log s)).hasDerivAt.comp s
      (Real.hasDerivAt_log hs.ne')).congr_of_eventuallyEq hev).deriv
  refine integral_polar_emdenFowler_eq hN a
    (integrable_abs_radialSecondDerivAt_pow_mul_rpow hN a u)
    (fun t ↦ iteratedDeriv 2 v t - deriv v t) fun ω r hr ↦ ?_
  have hnorm : ‖r • ω.1‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
  have hu2 : ContDiffAt ℝ 2 (u : EuclideanSpace ℝ (Fin N) → ℝ) (r • ω.1) :=
    (contDiff_two_of_testFunction u).contDiffAt
  have hψ_iter2 : iteratedDeriv 2 ψ r =
      (iteratedDeriv 2 v (Real.log r) - deriv v (Real.log r)) / r ^ 2 := by
    have hi2_ψ : iteratedDeriv 2 ψ r = deriv (deriv ψ) r := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hi2_v : iteratedDeriv 2 v (Real.log r) = deriv (deriv v) (Real.log r) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hi2_ψ, hi2_v, (hψ_deriv_ev hr).deriv_eq]
    have hd1 : HasDerivAt (fun s : ℝ ↦ deriv v (Real.log s))
        (deriv (deriv v) (Real.log r) * r⁻¹) r :=
      (hdv_diff (Real.log r)).hasDerivAt.comp r (Real.hasDerivAt_log hr.ne')
    have hmul := hd1.mul (hasDerivAt_inv hr.ne')
    have hfun : (fun s : ℝ ↦ deriv v (Real.log s) * s⁻¹) =
        (fun s ↦ deriv v (Real.log s)) * Inv.inv := rfl
    rw [hfun, hmul.deriv]; field_simp [hr.ne']; ring
  rw [radialSecondDerivAt_smul_unit hr hu2, hu_eq, radialSecondDeriv_comp_norm ψ ω hr, hψ_iter2,
    abs_div, abs_of_pos (pow_pos hr 2), hnorm]

/-- **Sharpness of `(N / |N - a|) ^ N` on radial test functions.**
For every `1 ≤ N`, `a ≠ N`, and `C < (N / |N - a|) ^ N`, there exists a radial test function
`u ∈ 𝓓(puncturedEuclidean N, ℝ)` with strictly positive weighted `radialSecondDerivAt` integral
such that
$$C \int_{\mathbb{R}^N} |\partial_{rr} u(x)|^N \|x\|^a\,dx
  < \int_{\mathbb{R}^N} \left\|\nabla\left(\frac{u(x)}{\|x\|}\right)\right\|^N \|x\|^a\,dx.$$ -/
theorem exists_isRadial_gt_mul_radialSecondDerivAt {N : ℕ} (hN : 1 ≤ N) {a : ℝ}
    (ha : a ≠ (N : ℝ)) {C : ℝ} (hC : C < ((N : ℝ) / |(N : ℝ) - a|) ^ N) :
    ∃ u : 𝓓(puncturedEuclidean N, ℝ),
      IsRadial (u : EuclideanSpace ℝ (Fin N) → ℝ) ∧
      0 < ∫ x : EuclideanSpace ℝ (Fin N), |radialSecondDerivAt u x| ^ N * ‖x‖ ^ a ∧
      C * ∫ x : EuclideanSpace ℝ (Fin N), |radialSecondDerivAt u x| ^ N * ‖x‖ ^ a <
        ∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a := by
  have hμ : a - (N : ℝ) ≠ 0 := sub_ne_zero.mpr ha
  have hC' : C < ((N : ℝ) / |a - (N : ℝ)|) ^ N := by rwa [abs_sub_comm]
  obtain ⟨v, hv_pos, hv_lt⟩ := exists_gt_mul_emdenFowler_deriv_sub_self hN hμ hC'
  have hω_pos := toSphere_real_univ_pos hN
  refine ⟨radialFromLog N v, isRadial_radialFromLog N v, ?_, ?_⟩
  · rw [integral_radialFromLog_radialSecondDerivAt_eq hN a v]; exact mul_pos hω_pos hv_pos
  · rw [integral_radialFromLog_radialSecondDerivAt_eq hN a v,
      integral_radialFromLog_gradient_div_norm_eq hN a v]
    linarith [mul_lt_mul_of_pos_left hv_lt hω_pos]

private theorem sSup_eq_of_upper_of_approx {S : Set ℝ} {K : ℝ} (hK : 0 < K)
    (h_upper : ∀ q ∈ S, q ≤ K) (h_approx : ∀ C < K, ∃ q ∈ S, C < q) : sSup S = K := by
  obtain ⟨q₀, hq₀, _⟩ := h_approx 0 hK
  refine le_antisymm (csSup_le ⟨q₀, hq₀⟩ h_upper) (le_of_not_gt fun h_lt ↦ ?_)
  obtain ⟨q, hq, hgt⟩ := h_approx (sSup S) h_lt
  exact hgt.not_ge (le_csSup ⟨K, h_upper⟩ hq)

/-- **Rayleigh-quotient characterization of the sharp radial Hardy–Rellich constant.**
For every `1 ≤ N` and `a ≠ N`, the supremum of the weighted Hardy–Rellich quotients over radial
`u ∈ 𝓓(puncturedEuclidean N, ℝ)` with positive weighted `radialSecondDerivAt` integral equals
`(N / |N - a|) ^ N`. -/
theorem sSup_radial_hardy_rellich_ratio_eq {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : a ≠ (N : ℝ)) :
    sSup { (∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a) /
      (∫ x : EuclideanSpace ℝ (Fin N), |radialSecondDerivAt u x| ^ N * ‖x‖ ^ a) |
      (u : 𝓓(puncturedEuclidean N, ℝ))
      (_ : IsRadial (u : EuclideanSpace ℝ (Fin N) → ℝ))
      (_ : 0 < ∫ x : EuclideanSpace ℝ (Fin N), |radialSecondDerivAt u x| ^ N * ‖x‖ ^ a) } =
      ((N : ℝ) / |(N : ℝ) - a|) ^ N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have ha_pos : 0 < |(N : ℝ) - a| := abs_pos.mpr (sub_ne_zero.mpr ha.symm)
  refine sSup_eq_of_upper_of_approx (by positivity) ?_ fun C hC ↦ ?_
  · rintro _ ⟨u, hu_rad, hJ, rfl⟩
    exact (div_le_iff₀ hJ).mpr
      (weighted_hardy_rellich_of_isRadial_radialSecondDerivAt hN ha u hu_rad)
  · obtain ⟨u, hu_rad, hJ, hgt⟩ := exists_isRadial_gt_mul_radialSecondDerivAt hN ha hC
    exact ⟨_, ⟨u, hu_rad, hJ, rfl⟩, (lt_div_iff₀ hJ).mpr hgt⟩

/-! ### 6. Main weighted Hardy–Rellich Hessian inequalities and dimension one sharpness -/

/-- **Main weighted critical Hardy–Rellich Hessian inequality (`N ≥ 2`).**
For `2 ≤ N`, `a ≠ 0`, `a ≠ N`, and every `u ∈ 𝓓(puncturedEuclidean N, ℝ)`,
$$\int_{\mathbb{R}^N} \left\|\nabla\left(\frac{u(x)}{\|x\|}\right)\right\|^N \|x\|^a\,dx
  \le C_{N, a} \int_{\mathbb{R}^N} |D^2 u(x)|^N \|x\|^a\,dx,$$
where `C_{N, a} = hardyRellichConst N a`. -/
theorem weighted_hardy_rellich_hessian {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha0 : a ≠ 0)
    (haN : a ≠ (N : ℝ)) (u : 𝓓(puncturedEuclidean N, ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a ≤
      hardyRellichConst N a *
        ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N * ‖x‖ ^ a := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hang_int, hang_le⟩ := angular_part_integrable_and_bound hN1 ha0 u
  obtain ⟨hrad_int, _⟩ := radial_part_integrable_and_bound hN1 haN u
  have hrad_le := radial_part_weighted_bound hN1 haN u
  have hLHS_int := integrable_norm_gradient_div_norm_pow_mul_rpow hN1 a u
  let c₂ : ℝ := (2 : ℝ) ^ ((N : ℝ) / 2 - 1)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin N),
      ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a ≤
        c₂ * ((‖sphericalGrad u x‖ ^ N / ‖x‖ ^ (2 * N)) * ‖x‖ ^ a +
          (|⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) x, x⟫_ℝ - u x| ^ N / ‖x‖ ^ (2 * N)) *
            ‖x‖ ^ a) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have hw_notMem :
          (0 : EuclideanSpace ℝ (Fin N)) ∉
            tsupport (fun y : EuclideanSpace ℝ (Fin N) ↦ u y / ‖y‖) :=
        fun hmem ↦ (mem_puncturedEuclidean_iff.mp (tsupport_div_norm_subset u hmem)) rfl
      rw [TauCeti.gradient_of_notMem_tsupport hw_notMem, norm_zero, zero_pow (by omega), zero_mul]
      positivity
    · obtain ⟨ω, hx_pos, hx_eq, _, hinner⟩ := exists_unit_ray hx
      have hpow := norm_gradient_div_norm_pow_le hN hx_pos
        (differentiable_of_testFunction u (‖x‖ • ω.1))
      rw [radialDeriv_eq_inner_gradient (differentiable_of_testFunction u _), hx_eq, hinner]
        at hpow
      refine (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (norm_nonneg x) a)).trans_eq ?_
      dsimp [c₂]; ring
  calc
    ∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a
        ≤ ∫ x : EuclideanSpace ℝ (Fin N),
            c₂ * ((‖sphericalGrad u x‖ ^ N / ‖x‖ ^ (2 * N)) * ‖x‖ ^ a +
              (|⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) x, x⟫_ℝ - u x| ^ N / ‖x‖ ^ (2 * N)) *
                ‖x‖ ^ a) := integral_mono hLHS_int ((hang_int.add hrad_int).const_mul c₂) hpt
    _ = c₂ * ((∫ x, (‖sphericalGrad u x‖ ^ N / ‖x‖ ^ (2 * N)) * ‖x‖ ^ a) +
          ∫ x, (|⟪gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) x, x⟫_ℝ - u x| ^ N / ‖x‖ ^ (2 * N)) *
            ‖x‖ ^ a) := by rw [integral_const_mul, integral_add hang_int hrad_int]
    _ ≤ c₂ * (((N : ℝ) / |a|) ^ N * (∫ x, hessianHSNorm u x ^ N * ‖x‖ ^ a) +
          ((N : ℝ) / |(N : ℝ) - a|) ^ N * (∫ x, hessianHSNorm u x ^ N * ‖x‖ ^ a)) :=
          mul_le_mul_of_nonneg_left (add_le_add hang_le hrad_le) (by dsimp [c₂]; positivity)
    _ = hardyRellichConst N a * ∫ x, hessianHSNorm u x ^ N * ‖x‖ ^ a := by
          rw [hardyRellichConst_def]; dsimp [c₂]; ring

/-- **One-dimensional weighted critical Hardy–Rellich inequality (`N = 1`).**
For every `a ≠ 1` and `u ∈ 𝓓(puncturedEuclidean 1, ℝ)`,
$$\int_{\mathbb{R}} \left\|\nabla\left(\frac{u(x)}{\|x\|}\right)\right\| \|x\|^a\,dx
  \le \frac{1}{|1 - a|} \int_{\mathbb{R}} |D^2 u(x)| \|x\|^a\,dx.$$ -/
theorem weighted_hardy_rellich_dim_one {a : ℝ} (ha : a ≠ 1)
    (u : 𝓓(puncturedEuclidean 1, ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin 1), ‖gradient (fun y ↦ u y / ‖y‖) x‖ * ‖x‖ ^ a ≤
      (1 / |1 - a|) *
        ∫ x : EuclideanSpace ℝ (Fin 1), hessianHSNorm u x * ‖x‖ ^ a := by
  have ha1 : a ≠ ((1 : ℕ) : ℝ) := by exact_mod_cast ha
  have hrad := radial_part_weighted_bound (le_refl 1) ha1 u
  simp only [Nat.cast_one, pow_one, mul_one] at hrad
  have hcongr : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ‖gradient (fun y ↦ u y / ‖y‖) x‖ * ‖x‖ ^ a) =
      fun x ↦
        (|⟪gradient (u : EuclideanSpace ℝ (Fin 1) → ℝ) x, x⟫_ℝ - u x| / ‖x‖ ^ 2) * ‖x‖ ^ a :=
    funext fun x ↦ by
      rw [norm_gradient_div_norm_eq_radial_of_sphericalGrad_zero u (sphericalGrad_fin_one _) x]
  rwa [hcongr]

private theorem abs_radialSecondDerivAt_fin_one_eq_hessianHSNorm
    (u : 𝓓(puncturedEuclidean 1, ℝ)) (x : EuclideanSpace ℝ (Fin 1)) :
    |radialSecondDerivAt u x| = hessianHSNorm u x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h0_notMem :
        (0 : EuclideanSpace ℝ (Fin 1)) ∉ tsupport (u : EuclideanSpace ℝ (Fin 1) → ℝ) :=
      fun h0 ↦ (mem_puncturedEuclidean_iff.mp (u.tsupport_subset h0)) rfl
    rw [radialSecondDerivAt_def, hessianHSNorm_def, fderiv_gradient_of_notMem_tsupport u h0_notMem]
    simp
  · obtain ⟨ω, _, _, hunit, _⟩ := exists_unit_ray hx
    have hsq_eq : radialSecondDerivAt u x ^ 2 = hessianHSNorm u x ^ 2 := by
      let T := fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin 1) → ℝ)) x
      let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
      have hv_eq : ‖x‖⁻¹ • x = (ω.1 0) • e₀ := by
        rw [hunit]; ext i; rw [Subsingleton.elim i 0]; simp [e₀]
      have hω_sq : (ω.1 0) ^ 2 = 1 := by
        have h1 : ⟪ω.1, ω.1⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ω, one_pow]
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one] at h1
        simpa [sq] using h1
      rw [radialSecondDerivAt_def, sq_hessianHSNorm_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one]
      change ⟪T (‖x‖⁻¹ • x), ‖x‖⁻¹ • x⟫_ℝ ^ 2 = ⟪e₀, T e₀⟫_ℝ ^ 2
      rw [hv_eq, map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_comm]
      calc
        (ω.1 0 * (ω.1 0 * ⟪e₀, T e₀⟫_ℝ)) ^ 2 = ((ω.1 0) ^ 2) ^ 2 * ⟪e₀, T e₀⟫_ℝ ^ 2 := by ring
        _ = ⟪e₀, T e₀⟫_ℝ ^ 2 := by rw [hω_sq, one_pow, one_mul]
    have hsqrt := congrArg Real.sqrt hsq_eq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (hessianHSNorm_nonneg u x)] at hsqrt

/-- **Sharpness of `1 / |1 - a|` in dimension one (`N = 1`).**
For every `a ≠ 1` and `C < 1 / |1 - a|`, there exists `u ∈ 𝓓(puncturedEuclidean 1, ℝ)` with
strictly positive weighted Hessian integral such that
$$C \int_{\mathbb{R}} |D^2 u(x)| \|x\|^a\,dx
  < \int_{\mathbb{R}} \left\|\nabla\left(\frac{u(x)}{\|x\|}\right)\right\| \|x\|^a\,dx.$$ -/
theorem exists_gt_mul_weighted_hardy_rellich_dim_one {a : ℝ} (ha : a ≠ 1) {C : ℝ}
    (hC : C < 1 / |1 - a|) :
    ∃ u : 𝓓(puncturedEuclidean 1, ℝ),
      0 < ∫ x : EuclideanSpace ℝ (Fin 1), hessianHSNorm u x * ‖x‖ ^ a ∧
      C * ∫ x : EuclideanSpace ℝ (Fin 1), hessianHSNorm u x * ‖x‖ ^ a <
        ∫ x : EuclideanSpace ℝ (Fin 1), ‖gradient (fun y ↦ u y / ‖y‖) x‖ * ‖x‖ ^ a := by
  have ha1 : a ≠ ((1 : ℕ) : ℝ) := by exact_mod_cast ha
  have hC1 : C < (((1 : ℕ) : ℝ) / |((1 : ℕ) : ℝ) - a|) ^ (1 : ℕ) := by simpa using hC
  obtain ⟨u, -, hu_pos, hu_lt⟩ := exists_isRadial_gt_mul_radialSecondDerivAt (le_refl 1) ha1 hC1
  simp only [pow_one] at hu_pos hu_lt
  have hhs_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ |radialSecondDerivAt u x| * ‖x‖ ^ a) =
      fun x ↦ hessianHSNorm u x * ‖x‖ ^ a :=
    funext fun x ↦ by rw [abs_radialSecondDerivAt_fin_one_eq_hessianHSNorm u x]
  rw [hhs_eq] at hu_pos hu_lt
  exact ⟨u, hu_pos, hu_lt⟩

/-- **Rayleigh-quotient characterization of the sharp constant `1 / |1 - a|` in dimension one.** -/
theorem sSup_weighted_hardy_rellich_dim_one_ratio_eq {a : ℝ} (ha : a ≠ 1) :
    sSup { (∫ x : EuclideanSpace ℝ (Fin 1), ‖gradient (fun y ↦ u y / ‖y‖) x‖ * ‖x‖ ^ a) /
      (∫ x : EuclideanSpace ℝ (Fin 1), hessianHSNorm u x * ‖x‖ ^ a) |
      (u : 𝓓(puncturedEuclidean 1, ℝ))
      (_ : 0 < ∫ x : EuclideanSpace ℝ (Fin 1), hessianHSNorm u x * ‖x‖ ^ a) } =
      1 / |1 - a| := by
  have ha_pos : 0 < |1 - a| := abs_pos.mpr (sub_ne_zero.mpr ha.symm)
  refine sSup_eq_of_upper_of_approx (by positivity) ?_ fun C hC ↦ ?_
  · rintro _ ⟨u, hJ, rfl⟩
    exact (div_le_iff₀ hJ).mpr (weighted_hardy_rellich_dim_one ha u)
  · obtain ⟨u, hJ, hgt⟩ := exists_gt_mul_weighted_hardy_rellich_dim_one ha hC
    exact ⟨_, ⟨u, hJ, rfl⟩, (lt_div_iff₀ hJ).mpr hgt⟩

/-- **Existence of a finite positive Hardy–Rellich constant for `a < 1`, `a ≠ 0` (`N ≥ 2`).** -/
theorem exists_weighted_hardy_rellich_lt_one {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : a < 1)
    (ha0 : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      ∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a ≤
        C * ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N * ‖x‖ ^ a := by
  have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have haN : a ≠ (N : ℝ) := by linarith
  exact ⟨hardyRellichConst N a, hardyRellichConst_pos (by omega) ha0 haN,
    weighted_hardy_rellich_hessian hN ha0 haN⟩

/-- **Existence of a finite positive Hardy–Rellich constant for all `a < 1` in dimension one.** -/
theorem exists_weighted_hardy_rellich_dim_one_lt_one {a : ℝ} (ha : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean 1, ℝ),
      ∫ x : EuclideanSpace ℝ (Fin 1), ‖gradient (fun y ↦ u y / ‖y‖) x‖ * ‖x‖ ^ a ≤
        C * ∫ x : EuclideanSpace ℝ (Fin 1), hessianHSNorm u x * ‖x‖ ^ a := by
  have ha1 : a ≠ 1 := ha.ne
  exact ⟨1 / |1 - a|, div_pos zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr ha1.symm)),
    weighted_hardy_rellich_dim_one ha1⟩

/-! ### 7. Origin-centered dilation scaling -/

/-- Origin-centered dilation `x ↦ u (c • x)` (`c > 0`) on `𝓓(puncturedEuclidean N, ℝ)`. -/
noncomputable def dilateTestFunction {N : ℕ} {c : ℝ} (hc : 0 < c)
    (u : 𝓓(puncturedEuclidean N, ℝ)) : 𝓓(puncturedEuclidean N, ℝ) where
  toFun x := u (c • x)
  contDiff' := u.contDiff.comp ((contDiff_const (c := c)).smul contDiff_id)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (u.hasCompactSupport.image ((continuous_const (y := c⁻¹)).smul continuous_id)) fun x hx ↦ ?_
    exact ⟨c • x, subset_tsupport _ hx, inv_smul_smul₀ hc.ne' x⟩
  tsupport_subset' := by
    have hclosed : IsClosed ((fun x : EuclideanSpace ℝ (Fin N) ↦ c • x) ⁻¹' tsupport u) :=
      (isClosed_tsupport _).preimage ((continuous_const (y := c)).smul continuous_id)
    have hsub : tsupport (fun x : EuclideanSpace ℝ (Fin N) ↦ u (c • x)) ⊆
        (fun x ↦ c • x) ⁻¹' tsupport u :=
      closure_minimal (fun _ hx ↦ subset_tsupport _ hx) hclosed
    intro x hx
    rw [SetLike.mem_coe, mem_puncturedEuclidean_iff]
    intro hx0
    have hmem : c • x ∈ puncturedEuclidean N := u.tsupport_subset (hsub hx)
    rw [hx0, smul_zero, mem_puncturedEuclidean_iff] at hmem
    exact hmem rfl

/-- Unfolding identity for `dilateTestFunction` as a function on `EuclideanSpace ℝ (Fin N)`. -/
theorem dilateTestFunction_def {N : ℕ} {c : ℝ} (hc : 0 < c) (u : 𝓓(puncturedEuclidean N, ℝ)) :
    (dilateTestFunction hc u : EuclideanSpace ℝ (Fin N) → ℝ) = fun x ↦ u (c • x) := by
  rfl

/-- Pointwise evaluation of `dilateTestFunction`. -/
@[simp, grind =]
theorem dilateTestFunction_apply {N : ℕ} {c : ℝ} (hc : 0 < c) (u : 𝓓(puncturedEuclidean N, ℝ))
    (x : EuclideanSpace ℝ (Fin N)) :
    dilateTestFunction hc u x = u (c • x) := by
  rfl

private theorem gradient_comp_smul {N : ℕ} (c : ℝ) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : Differentiable ℝ F) (x : EuclideanSpace ℝ (Fin N)) :
    gradient (fun y ↦ F (c • y)) x = c • gradient F (c • x) := by
  have hgd : HasGradientAt (fun y ↦ F (c • y)) (c • gradient F (c • x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfd := (hF (c • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
    refine hfd.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul, ← toDual_gradient, toDual_apply_apply]
  exact hgd.gradient

private theorem integral_comp_smul_sq_pow_mul_rpow {N : ℕ} (a : ℝ) {c : ℝ} (hc : 0 < c)
    {G H : EuclideanSpace ℝ (Fin N) → ℝ} (hGH : ∀ x, G x = c ^ 2 * H (c • x)) :
    ∫ x : EuclideanSpace ℝ (Fin N), G x ^ N * ‖x‖ ^ a =
      c ^ ((N : ℝ) - a) * ∫ x : EuclideanSpace ℝ (Fin N), H x ^ N * ‖x‖ ^ a := by
  let K : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ H y ^ N * ‖y‖ ^ a
  have hcongr : (fun x : EuclideanSpace ℝ (Fin N) ↦ G x ^ N * ‖x‖ ^ a) =
      fun x ↦ ((c ^ 2) ^ N * (c⁻¹) ^ a) * K (c • x) := by
    ext x
    have hx_norm : ‖x‖ = c⁻¹ * ‖c • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc.le, inv_mul_cancel_left₀ hc.ne']
    calc
      G x ^ N * ‖x‖ ^ a = (c ^ 2 * H (c • x)) ^ N * (c⁻¹ * ‖c • x‖) ^ a := by rw [hGH x, hx_norm]
      _ = (c ^ 2) ^ N * H (c • x) ^ N * ((c⁻¹) ^ a * ‖c • x‖ ^ a) := by
            rw [mul_pow, Real.mul_rpow (inv_nonneg.mpr hc.le) (norm_nonneg _)]
      _ = ((c ^ 2) ^ N * (c⁻¹) ^ a) * K (c • x) := by dsimp [K]; ring
  rw [hcongr, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume K c (hR := hc.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← pow_mul, ← Real.rpow_natCast c (2 * N), Real.inv_rpow hc.le, ← Real.rpow_neg hc.le,
    ← Real.rpow_natCast c N, ← Real.rpow_neg hc.le, ← Real.rpow_add hc, ← Real.rpow_add hc]
  congr 1; push_cast; ring

/-- **Dilation scaling of the weighted `∇(u / ‖x‖)` integral.**
For `N ∈ ℕ`, `a ∈ ℝ`, `c > 0`, and `u ∈ 𝓓(puncturedEuclidean N, ℝ)`,
$$\int_{\mathbb{R}^N} \left\|\nabla\left(\frac{u(cx)}{\|x\|}\right)\right\|^N \|x\|^a\,dx
  = c^{N - a} \int_{\mathbb{R}^N} \left\|\nabla\left(\frac{u(x)}{\|x\|}\right)\right\|^N
    \|x\|^a\,dx.$$ -/
theorem integral_norm_gradient_div_norm_dilateTestFunction {N : ℕ} (a : ℝ) {c : ℝ} (hc : 0 < c)
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        ‖gradient (fun y ↦ dilateTestFunction hc u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a =
      c ^ ((N : ℝ) - a) *
        ∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a := by
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u y / ‖y‖
  have hw_diff : Differentiable ℝ w :=
    ((contDiff_div_norm_of_testFunction u).of_le (by simp) :
      ContDiff ℝ 1 w).differentiable one_ne_zero
  refine integral_comp_smul_sq_pow_mul_rpow a hc fun x ↦ ?_
  have hfun : (fun y : EuclideanSpace ℝ (Fin N) ↦ dilateTestFunction hc u y / ‖y‖) =
      c • fun y ↦ w (c • y) := by
    ext y
    simp only [dilateTestFunction_apply, Pi.smul_apply, smul_eq_mul, w, norm_smul,
      Real.norm_of_nonneg hc.le]
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · field_simp [hc.ne', norm_ne_zero_iff.mpr hy]
  rw [hfun, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
    gradient_comp_smul c hw_diff x, smul_smul, ← sq, norm_smul,
    Real.norm_of_nonneg (sq_nonneg c)]

/-- **Dilation scaling of the weighted Hilbert–Schmidt Hessian integral.**
For `N ∈ ℕ`, `a ∈ ℝ`, `c > 0`, and `u ∈ 𝓓(puncturedEuclidean N, ℝ)`,
$$\int_{\mathbb{R}^N} |D^2(u(c\,\cdot))(x)|^N \|x\|^a\,dx
  = c^{N - a} \int_{\mathbb{R}^N} |D^2 u(x)|^N \|x\|^a\,dx.$$ -/
theorem integral_hessianHSNorm_dilateTestFunction {N : ℕ} (a : ℝ) {c : ℝ} (hc : 0 < c)
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        hessianHSNorm (dilateTestFunction hc u) x ^ N * ‖x‖ ^ a =
      c ^ ((N : ℝ) - a) *
        ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N * ‖x‖ ^ a := by
  have hu_diff := differentiable_of_testFunction u
  have hgrad_diff : Differentiable ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) :=
    ((contDiff_gradient_of_testFunction u).of_le (by simp) :
      ContDiff ℝ 1 _).differentiable one_ne_zero
  refine integral_comp_smul_sq_pow_mul_rpow a hc fun x ↦ ?_
  have hgrad_eq : gradient (dilateTestFunction hc u : EuclideanSpace ℝ (Fin N) → ℝ) =
      fun y ↦ c • gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) (c • y) := by
    rw [dilateTestFunction_def]; exact funext fun y ↦ gradient_comp_smul c hu_diff y
  have hfderiv : fderiv ℝ (gradient (dilateTestFunction hc u : EuclideanSpace ℝ (Fin N) → ℝ)) x =
      (c ^ 2) • fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) (c • x) := by
    have hfd := ((hgrad_diff (c • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul c)).const_smul c
    rw [hgrad_eq]; refine hfd.fderiv.trans ?_; ext w; simp [smul_smul, sq]
  have hsq : hessianHSNorm (dilateTestFunction hc u) x ^ 2 =
      (c ^ 2 * hessianHSNorm u (c • x)) ^ 2 := by
    rw [sq_hessianHSNorm_eq_sum, mul_pow, sq_hessianHSNorm_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hfderiv, smul_apply, real_inner_smul_right]; ring
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (hessianHSNorm_nonneg _ _),
    Real.sqrt_sq (mul_nonneg (sq_nonneg c) (hessianHSNorm_nonneg _ _))] at hsqrt

/-- **Dilation scaling of the weighted Laplacian integral.**
For `N ∈ ℕ`, `a ∈ ℝ`, `c > 0`, and `u ∈ 𝓓(puncturedEuclidean N, ℝ)`,
$$\int_{\mathbb{R}^N} |\Delta(u(c\,\cdot))(x)|^N \|x\|^a\,dx
  = c^{N - a} \int_{\mathbb{R}^N} |\Delta u(x)|^N \|x\|^a\,dx.$$ -/
theorem integral_abs_laplacian_dilateTestFunction {N : ℕ} (a : ℝ) {c : ℝ} (hc : 0 < c)
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        |Δ (dilateTestFunction hc u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a =
      c ^ ((N : ℝ) - a) *
        ∫ x : EuclideanSpace ℝ (Fin N),
          |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a := by
  refine integral_comp_smul_sq_pow_mul_rpow a hc fun x ↦ ?_
  have hlap := congrFun (TauCeti.laplacian_comp_smul_right c (u : EuclideanSpace ℝ (Fin N) → ℝ)) x
  rw [dilateTestFunction_def, hlap, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg c)]

/-! ### 8. Non-radial intended-domain witness -/

private theorem integral_pos_of_continuousAt_pos {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_int : Integrable f volume) (hf_nn : ∀ x, 0 ≤ f x)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hf_cont : ContinuousAt f x₀) (hf_pos : 0 < f x₀) :
    0 < ∫ x : EuclideanSpace ℝ (Fin N), f x := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf_cont.eventually (Ioi_mem_nhds (half_lt_self hf_pos)))
  have hball_pos : 0 < volume (ball x₀ r) :=
    isOpen_ball.measure_pos volume (nonempty_ball.mpr hr_pos)
  have hreal_pos : 0 < volume.real (ball x₀ r) :=
    ENNReal.toReal_pos hball_pos.ne' measure_ball_lt_top.ne
  have hlow : volume.real (ball x₀ r) * (f x₀ / 2) ≤ ∫ x in ball x₀ r, f x := by
    have hconst : ∫ _ in ball x₀ r, (f x₀ / 2) = volume.real (ball x₀ r) * (f x₀ / 2) := by
      rw [setIntegral_const, smul_eq_mul]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hf_int.integrableOn
      measurableSet_ball fun x hx ↦ (hr_ball x hx).le
  exact (mul_pos hreal_pos (half_pos hf_pos)).trans_le
    (hlow.trans (setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)))

/-- **Intended-domain non-vacuity witness (`N ≥ 2`).**
For every dimension `2 ≤ N`, there exists a smooth compactly supported non-radial test function
`u ∈ 𝓓(puncturedEuclidean N, ℝ)` such that for every weight exponent `a ∈ ℝ`, both
`∫ ‖∇(u(y) / ‖y‖)(x)‖^N ‖x‖^a dx` and `∫ hessianHSNorm u x ^ N ‖x‖^a dx` are strictly positive. -/
theorem exists_nonradial_testFunction_pos_integrals {N : ℕ} (hN : 2 ≤ N) :
    ∃ u : 𝓓(puncturedEuclidean N, ℝ),
      ¬ IsRadial (u : EuclideanSpace ℝ (Fin N) → ℝ) ∧
      ∀ a : ℝ,
        0 < ∫ x : EuclideanSpace ℝ (Fin N), ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a ∧
        0 < ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N * ‖x‖ ^ a := by
  have hN1 : 1 ≤ N := by omega
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let c₀ : EuclideanSpace ℝ (Fin N) := (2 : ℝ) • e₀
  let η : ContDiffBump c₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have htsupp_sub : tsupport (η : EuclideanSpace ℝ (Fin N) → ℝ) ⊆ puncturedEuclidean N := by
    rw [η.tsupport_eq]; intro x hx; rw [SetLike.mem_coe, mem_puncturedEuclidean_iff]; rintro rfl
    rw [mem_closedBall, dist_zero_left, norm_smul, he₀_norm, mul_one] at hx
    change |(2 : ℝ)| ≤ 1 at hx; norm_num at hx
  let u : 𝓓(puncturedEuclidean N, ℝ) := ⟨η, η.contDiff, η.hasCompactSupport, htsupp_sub⟩
  have hu_c₀ : u c₀ = 1 := η.one_of_mem_closedBall (mem_closedBall_self η.rIn_pos.le)
  have hu_neg_c₀ : u (-c₀) = 0 := by
    refine Function.notMem_support.mp ?_
    rw [show (u : EuclideanSpace ℝ (Fin N) → ℝ) = η from rfl, η.support_eq, mem_ball, dist_eq_norm]
    have heq : -c₀ - c₀ = (-4 : ℝ) • e₀ := by dsimp [c₀]; module
    rw [heq, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]; norm_num
  have hnot_rad : ¬ IsRadial (u : EuclideanSpace ℝ (Fin N) → ℝ) := by
    rw [isRadial_iff]; intro hrad
    have heq := hrad c₀ (-c₀) (norm_neg c₀).symm
    rw [hu_c₀, hu_neg_c₀] at heq; exact one_ne_zero heq
  let ω₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := ⟨e₀, by simp [he₀_norm]⟩
  have hc₀_ne : c₀ ≠ 0 := by
    intro h
    have hnorm : ‖c₀‖ = 2 := by
      dsimp [c₀]; rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]; norm_num
    rw [h, norm_zero] at hnorm; norm_num at hnorm
  have hgrad_c₀_pos : 0 < ‖gradient (fun y ↦ u y / ‖y‖) c₀‖ := by
    have hev1 : (u : EuclideanSpace ℝ (Fin N) → ℝ) =ᶠ[𝓝 c₀] fun _ ↦ (1 : ℝ) :=
      η.eventuallyEq_one_of_mem_ball (mem_ball_self η.rIn_pos)
    have hrd0 : radialDeriv u ω₀ 2 = 0 := by
      rw [radialDeriv_def]
      have hray_c : ContinuousAt (fun s : ℝ ↦ s • ω₀.1) 2 :=
        (continuous_id.smul (continuous_const (y := ω₀.1))).continuousAt
      have hray1 : (fun s : ℝ ↦ u (s • ω₀.1)) =ᶠ[𝓝 2] fun _ ↦ (1 : ℝ) := hray_c.eventually hev1
      rw [hray1.deriv_eq, deriv_const]
    have hsq := norm_gradient_div_norm_sq_eq (by norm_num : (0 : ℝ) < 2)
      (differentiable_of_testFunction u ((2 : ℝ) • ω₀.1))
    change ‖gradient (fun y ↦ u y / ‖y‖) c₀‖ ^ 2 =
      1 / 2 ^ 4 * ‖sphericalGrad u c₀‖ ^ 2 +
        1 / 2 ^ 4 * (2 * radialDeriv u ω₀ 2 - u c₀) ^ 2 at hsq
    rw [hrd0, hu_c₀] at hsq
    have hpos_sq : 0 < ‖gradient (fun y ↦ u y / ‖y‖) c₀‖ ^ 2 := by
      rw [hsq]; nlinarith [sq_nonneg ‖sphericalGrad u c₀‖]
    nlinarith [norm_nonneg (gradient (fun y ↦ u y / ‖y‖) c₀)]
  have hexists_hs : ∃ x₂ : EuclideanSpace ℝ (Fin N), x₂ ≠ 0 ∧ 0 < hessianHSNorm u x₂ := by
    by_contra hno; push Not at hno
    have hhs_zero : ∀ t : ℝ, 0 < t → hessianHSNorm u (t • ω₀.1) = 0 := fun t ht ↦ by
      have hne : t • ω₀.1 ≠ 0 := fun h0 ↦ by
        have hn : ‖t • ω₀.1‖ = t := by
          rw [norm_smul, norm_eq_of_mem_sphere ω₀, mul_one, Real.norm_of_nonneg ht.le]
        rw [h0, norm_zero] at hn; linarith
      exact le_antisymm (hno _ hne) (hessianHSNorm_nonneg u _)
    have hd2_zero : ∀ t : ℝ, 0 < t → deriv (radialDeriv u ω₀) t = 0 := fun t ht ↦ by
      have hle := abs_radialSecondDeriv_le_hessianHSNorm_of_testFunction u ω₀ ht
      rw [hhs_zero t ht, radialSecondDeriv_def] at hle; exact abs_nonpos_iff.mp hle
    have hray_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ u (s • ω₀.1)) :=
      u.contDiff.comp (contDiff_id.smul (contDiff_const (c := ω₀.1)))
    have hrd_eq_d : radialDeriv (u : EuclideanSpace ℝ (Fin N) → ℝ) ω₀ =
        deriv (fun s : ℝ ↦ u (s • ω₀.1)) := funext (radialDeriv_def u ω₀)
    have hrd_smooth : ContDiff ℝ (⊤ : ℕ∞) (radialDeriv u ω₀) := by
      rw [hrd_eq_d]; exact (contDiff_infty_iff_deriv.mp hray_smooth).2
    have hd2_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv (radialDeriv u ω₀)) :=
      (contDiff_infty_iff_deriv.mp hrd_smooth).2
    have h4_notMem : (4 : ℝ) • ω₀.1 ∉ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ) := by
      change (4 : ℝ) • e₀ ∉ tsupport (η : EuclideanSpace ℝ (Fin N) → ℝ)
      rw [η.tsupport_eq, mem_closedBall, dist_eq_norm]
      have heq : (4 : ℝ) • e₀ - c₀ = (2 : ℝ) • e₀ := by dsimp [c₀]; module
      rw [heq, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]; norm_num
    have hu4 : u ((4 : ℝ) • ω₀.1) = 0 := image_eq_zero_of_notMem_tsupport h4_notMem
    have hrd4 : radialDeriv u ω₀ 4 = 0 := by
      rw [radialDeriv_def]
      have hray_c : ContinuousAt (fun s : ℝ ↦ s • ω₀.1) 4 :=
        (continuous_id.smul (continuous_const (y := ω₀.1))).continuousAt
      have hev0 : (fun s : ℝ ↦ u (s • ω₀.1)) =ᶠ[𝓝 4] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hray_c.eventually
          ((isClosed_tsupport _).isOpen_compl.mem_nhds h4_notMem)] with s hs
        exact image_eq_zero_of_notMem_tsupport hs
      rw [hev0.deriv_eq, deriv_const]
    have hrd_zero_on : ∀ s ∈ Set.uIcc (2 : ℝ) 4, radialDeriv u ω₀ s = 0 := by
      intro s hs; rw [Set.uIcc_of_le (by norm_num)] at hs
      have hftc := intervalIntegral.integral_deriv_eq_sub
        (fun τ _ ↦ ((hrd_smooth.of_le (by simp) :
          ContDiff ℝ 1 (radialDeriv u ω₀)).differentiable one_ne_zero) τ)
        (hd2_smooth.continuous.intervalIntegrable s 4)
      have hint0 : ∫ τ in s..4, deriv (radialDeriv u ω₀) τ = 0 := by
        rw [intervalIntegral.integral_of_le hs.2]
        refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ))
          fun τ hτ ↦ ?_).trans (integral_zero ℝ ℝ)
        exact hd2_zero τ (by linarith [hs.1, hτ.1])
      rw [hint0, hrd4] at hftc; linarith
    have hderiv_ray_int : IntervalIntegrable (deriv (fun s : ℝ ↦ u (s • ω₀.1))) volume 2 4 := by
      rw [← hrd_eq_d]; exact hrd_smooth.continuous.intervalIntegrable 2 4
    have hftc_u := intervalIntegral.integral_deriv_eq_sub
      (fun s _ ↦ ((hray_smooth.of_le (by simp) :
        ContDiff ℝ 1 (fun r ↦ u (r • ω₀.1))).differentiable one_ne_zero) s) hderiv_ray_int
    have hint_u0 : ∫ s in (2 : ℝ)..4, deriv (fun r ↦ u (r • ω₀.1)) s = 0 := by
      rw [← hrd_eq_d]
      exact (intervalIntegral.integral_congr fun s hs ↦ hrd_zero_on s hs).trans
        intervalIntegral.integral_zero
    rw [hint_u0, hu4] at hftc_u
    change 0 = 0 - u c₀ at hftc_u
    rw [hu_c₀] at hftc_u; norm_num at hftc_u
  obtain ⟨x₂, hx₂_ne, hx₂_pos⟩ := hexists_hs
  have hw_cont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖gradient (fun y ↦ u y / ‖y‖) x‖) :=
    continuous_norm.comp (((contDiff_div_norm_of_testFunction u).of_le (by simp) :
      ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ u y / ‖y‖)).continuous_gradient one_ne_zero)
  have hhs_cont := continuous_hessianHSNorm_of_testFunction u
  refine ⟨u, hnot_rad, fun a ↦ ⟨?_, ?_⟩⟩
  · exact integral_pos_of_continuousAt_pos
      (integrable_norm_gradient_div_norm_pow_mul_rpow hN1 a u)
      (fun x ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg x) a))
      ((hw_cont.pow N).continuousAt.mul
        (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hc₀_ne))))
      (mul_pos (pow_pos hgrad_c₀_pos N) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hc₀_ne) a))
  · exact integral_pos_of_continuousAt_pos
      (integrable_hessianHSNorm_pow_mul_rpow hN1 a u)
      (fun x ↦ mul_nonneg (pow_nonneg (hessianHSNorm_nonneg u x) _)
        (Real.rpow_nonneg (norm_nonneg x) a))
      ((hhs_cont.pow N).continuousAt.mul
        (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx₂_ne))))
      (mul_pos (pow_pos hx₂_pos N) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx₂_ne) a))

end Papers.arxiv_2606_15668

end
