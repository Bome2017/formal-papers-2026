module

/- Source paper attribution (adapted work):
   Adapted from: Christian Klein, Svetlana Roudenko, and Nikola Stoilov,
   "The 3D critical Zakharov--Kuznetsov equation: blow-up and soliton dynamics",
   arXiv:2608.15086 (v1), https://arxiv.org/abs/2608.15086v1.
   Copyright (c) 2026 Christian Klein, Svetlana Roudenko, and Nikola Stoilov;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: adapted into an AI-generated Lean 4
   formalization; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Modulation ODE, Rescaled Zakharov--Kuznetsov Dynamics, and Blow-Up Rate Laws

General-dimension rescaling calculus, scaling generator identities, near-soliton decomposition, and
modulation ODE integration for the $L^2$-critical Zakharov--Kuznetsov equation from Section 2 (and
Section 4 for the sign form of the 3D nonlinearity) of Klein, Roudenko, and Stoilov
(arXiv:2608.15086v1).

## Main declarations

* `Papers.arxiv_2608_15086.critExp`, `Papers.arxiv_2608_15086.critNonlinearity`,
  `Papers.arxiv_2608_15086.scalingGen`,
  `Papers.arxiv_2608_15086.IsCritHomogeneous`, `Papers.arxiv_2608_15086.scalingGen_radial`,
  `Papers.arxiv_2608_15086.integral_scalingGen`,
  `Papers.arxiv_2608_15086.integral_scalingGen_mul_eq_neg`,
  `Papers.arxiv_2608_15086.integral_scalingGen_mul_self`,
  `Papers.arxiv_2608_15086.localizedProfile`,
  `Papers.arxiv_2608_15086.nearSolitonDecomp`, `Papers.arxiv_2608_15086.zkSpatialOp`,
  `Papers.arxiv_2608_15086.rescaledZKField`,
  `Papers.arxiv_2608_15086.rescaledZKField_pde_identity`,
  `Papers.arxiv_2608_15086.rescaledZKField_pde_identity_unitSpeed`,
  `Papers.arxiv_2608_15086.blowUpRateExp`,
  `Papers.arxiv_2608_15086.modParamB`, `Papers.arxiv_2608_15086.modParamLam`,
  `Papers.arxiv_2608_15086.physModLam`,
  `Papers.arxiv_2608_15086.integrableOn_modParamLam_pow_three_Ici_iff`,
  `Papers.arxiv_2608_15086.integral_modParamLam_pow_three_Ici`,
  `Papers.arxiv_2608_15086.physModRescaledTime`,
  `Papers.arxiv_2608_15086.physModLam_eq_rpow`,
  `Papers.arxiv_2608_15086.sSup_range_norm_physModLam`,
  `Papers.arxiv_2608_15086.sqrt_integral_norm_gradient_physModLam_sq`,
  `Papers.arxiv_2608_15086.sSup_range_norm_physModLam_three`

## Source correspondence (`ZK3crit-August2026.tex`, v1)

* Sections 1 & 4 (`\label{ZK}`, $|u|^{7/3}\mathrm{sign}(u)$): `critNonlinearity3D`,
  `critNonlinearity3D_eq_rpow_of_nonneg`, `critNonlinearity3D_eq_abs_rpow_mul_sign`.
* Sections 2.2 & 2.3:
  `localizedProfile`, `nearSolitonDecomp_two`, `nearSolitonDecomp_three`, `blowUpRateExp`,
  `blowUpRateExp_mem_twoDim_window_iff`, `sSup_range_norm_physModLam_three`.
* Section 2.5: `critExp`, `critNonlinearity`,
  `IsCritHomogeneous`, `scalingGen`, `scalingGen_radial`, `integral_scalingGen_mul_eq_neg`,
  `rescaledZKField`, `rescaledZKField_pde_identity`, `rescaledZKField_pde_identity_unitSpeed`,
  `modParamB`, `modParamLam`, `physModRescaledTime`, `physModLam`, `physModLam_eq_rpow`,
  `sqrt_integral_norm_gradient_physModLam_sq`, `sSup_range_norm_physModLam`.

## Formalization Notes: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_15086

open Filter MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Laplacian LineDeriv SchwartzMap Topology

/-! ### 1. Critical Exponent and Homogeneous Nonlinearities -/

/-- The $L^2$-critical nonlinearity exponent $p = 1 + 4 / d$ in dimension $d$. -/
def critExp (d : ℕ) : ℝ := 1 + 4 / (d : ℝ)
/-- Unfolding equation for `critExp`. -/
theorem critExp_def (d : ℕ) : critExp d = 1 + 4 / (d : ℝ) := by rfl
/-- In dimension $2$, the $L^2$-critical Zakharov--Kuznetsov exponent equals $3$. -/
@[simp] theorem critExp_two : critExp 2 = 3 := by norm_num [critExp]
/-- In dimension $3$, the $L^2$-critical Zakharov--Kuznetsov exponent equals $7 / 3$. -/
@[simp] theorem critExp_three : critExp 3 = 7 / 3 := by norm_num [critExp]
/-- In dimension $4$, the $L^2$-critical Zakharov--Kuznetsov exponent equals $2$. -/
@[simp] theorem critExp_four : critExp 4 = 2 := by norm_num [critExp]
/-- The uniform odd $L^2$-critical nonlinearity $f_d(u) = |u|^{4 / d} u$. -/
def critNonlinearity (d : ℕ) (u : ℝ) : ℝ := |u| ^ (4 / (d : ℝ)) * u
/-- The 2D cubic $L^2$-critical nonlinearity $f_2(u) = u^3$. -/
def critNonlinearity2D (u : ℝ) : ℝ := u ^ 3
/-- The 3D fractional $L^2$-critical nonlinearity $f_3(u) = |u|^{4 / 3} u$. -/
def critNonlinearity3D (u : ℝ) : ℝ := |u| ^ (4 / 3 : ℝ) * u
/-- The 4D quadratic $L^2$-critical nonlinearity $f_4(u) = u^2$. -/
def critNonlinearity4D (u : ℝ) : ℝ := u ^ 2
/-- Unfolding equation for `critNonlinearity`. -/
theorem critNonlinearity_def (d : ℕ) (u : ℝ) : critNonlinearity d u = |u| ^ (4 / (d : ℝ)) * u := by
  rfl
/-- Unfolding equation for `critNonlinearity2D`. -/
theorem critNonlinearity2D_def (u : ℝ) : critNonlinearity2D u = u ^ 3 := by rfl
/-- Unfolding equation for `critNonlinearity3D`. -/
theorem critNonlinearity3D_def (u : ℝ) : critNonlinearity3D u = |u| ^ (4 / 3 : ℝ) * u := by rfl
/-- Unfolding equation for `critNonlinearity4D`. -/
theorem critNonlinearity4D_def (u : ℝ) : critNonlinearity4D u = u ^ 2 := by rfl
/-- Evaluation of `critNonlinearity` at $0$. -/
@[simp] theorem critNonlinearity_zero (d : ℕ) : critNonlinearity d 0 = 0 := by
  simp [critNonlinearity]
/-- Evaluation of `critNonlinearity2D` at $0$. -/
@[simp] theorem critNonlinearity2D_zero : critNonlinearity2D 0 = 0 := by simp [critNonlinearity2D]
/-- Evaluation of `critNonlinearity3D` at $0$. -/
@[simp] theorem critNonlinearity3D_zero : critNonlinearity3D 0 = 0 := by simp [critNonlinearity3D]
/-- Evaluation of `critNonlinearity4D` at $0$. -/
@[simp] theorem critNonlinearity4D_zero : critNonlinearity4D 0 = 0 := by simp [critNonlinearity4D]
/-- Oddness of `critNonlinearity d`. -/
@[simp] theorem critNonlinearity_neg (d : ℕ) (u : ℝ) :
    critNonlinearity d (-u) = -critNonlinearity d u := by simp [critNonlinearity]
/-- In dimension $2$, `critNonlinearity 2` agrees identically with the cubic nonlinearity $u^3$. -/
theorem critNonlinearity_two_eq (u : ℝ) : critNonlinearity 2 u = critNonlinearity2D u := by
  rw [critNonlinearity, critNonlinearity2D,
    show (4 : ℝ) / ((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]; ring
/-- In dimension $3$, `critNonlinearity 3` agrees identically with `critNonlinearity3D`. -/
theorem critNonlinearity_three_eq (u : ℝ) : critNonlinearity 3 u = critNonlinearity3D u := by
  rw [critNonlinearity, critNonlinearity3D]; norm_num
/-- For nonnegative $u$, the 3D critical nonlinearity $|u|^{4 / 3} u$ equals $u^{7 / 3}$. -/
theorem critNonlinearity3D_eq_rpow_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    critNonlinearity3D u = u ^ (7 / 3 : ℝ) := by
  rw [critNonlinearity3D]
  rcases eq_or_lt_of_le hu with rfl | hpos
  · rw [mul_zero, Real.zero_rpow (by norm_num)]
  · rw [abs_of_pos hpos, ← Real.rpow_add_one hpos.ne']; norm_num
/-- Branch-free identity $|u|^{4 / 3} u = |u|^{7 / 3} \mathrm{sign}(u)$ on $\mathbb{R}$. -/
theorem critNonlinearity3D_eq_abs_rpow_mul_sign (u : ℝ) :
    critNonlinearity3D u = |u| ^ (7 / 3 : ℝ) * Real.sign u := by
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have habs : 0 < |u| := abs_pos.mpr hneg.ne
    rw [critNonlinearity3D, Real.sign_of_neg hneg]
    calc |u| ^ (4 / 3 : ℝ) * u = -(|u| ^ (4 / 3 : ℝ) * |u|) := by
          nth_rw 2 [← neg_neg u]; rw [← abs_of_neg hneg]; ring
      _ = -(|u| ^ ((4 / 3 : ℝ) + 1)) := by rw [← Real.rpow_add_one habs.ne']
      _ = |u| ^ (7 / 3 : ℝ) * (-1) := by rw [show (4 / 3 : ℝ) + 1 = 7 / 3 by norm_num]; ring
  · simp [Real.zero_rpow (by norm_num : (7 / 3 : ℝ) ≠ 0)]
  · rw [Real.sign_of_pos hpos, mul_one, abs_of_pos hpos,
      critNonlinearity3D_eq_rpow_of_nonneg hpos.le]
/-- On nonnegative inputs $u \ge 0$, the uniform 4D nonlinearity $|u| u$ coincides with $u^2$. -/
theorem critNonlinearity_four_eq_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    critNonlinearity 4 u = critNonlinearity4D u := by
  rw [critNonlinearity, critNonlinearity4D, show (4 : ℝ) / ((4 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one, abs_of_nonneg hu, sq]
/-- On $\mathbb{R}$, the uniform 4D choice $|u| u$ differs from the quadratic nonlinearity $u^2$. -/
theorem exists_critNonlinearity_four_ne : ∃ u : ℝ, critNonlinearity 4 u ≠ critNonlinearity4D u :=
  ⟨-1, by norm_num [critNonlinearity, critNonlinearity4D]⟩

/-- Critical rescaling homogeneity $f(\mu^{-d / 2} w) = \mu^{-d / 2 - 2} f(w)$ for $\mu > 0$. -/
def IsCritHomogeneous (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃μ : ℝ⦄, 0 < μ → ∀ w : ℝ, f (μ ^ (-(d : ℝ) / 2) * w) = μ ^ (-(d : ℝ) / 2 - 2) * f w
/-- Unfolding equation for `IsCritHomogeneous`. -/
theorem isCritHomogeneous_def (d : ℕ) (f : ℝ → ℝ) :
    IsCritHomogeneous d f = (∀ ⦃μ : ℝ⦄, 0 < μ → ∀ w : ℝ,
      f (μ ^ (-(d : ℝ) / 2) * w) = μ ^ (-(d : ℝ) / 2 - 2) * f w) := by rfl
/-- Characterization of `IsCritHomogeneous`. -/
@[simp, grind =] theorem isCritHomogeneous_iff {d : ℕ} {f : ℝ → ℝ} :
    IsCritHomogeneous d f ↔ ∀ ⦃μ : ℝ⦄, 0 < μ → ∀ w : ℝ,
      f (μ ^ (-(d : ℝ) / 2) * w) = μ ^ (-(d : ℝ) / 2 - 2) * f w := by rfl
/-- For every dimension $d \ge 1$, `critNonlinearity d` satisfies `IsCritHomogeneous d`. -/
theorem isCritHomogeneous_critNonlinearity {d : ℕ} (hd : 1 ≤ d) :
    IsCritHomogeneous d (critNonlinearity d) := by
  intro μ hμ w
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hd)
  have hμpow : 0 < μ ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hμ _
  rw [critNonlinearity, critNonlinearity, abs_mul, abs_of_pos hμpow,
    Real.mul_rpow hμpow.le (abs_nonneg w), ← Real.rpow_mul hμ.le,
    show -(d : ℝ) / 2 * (4 / (d : ℝ)) = -2 by field_simp [hd0]; ring]
  calc μ ^ (-2 : ℝ) * |w| ^ (4 / (d : ℝ)) * (μ ^ (-(d : ℝ) / 2) * w) =
        (μ ^ (-(d : ℝ) / 2) * μ ^ (-2 : ℝ)) * (|w| ^ (4 / (d : ℝ)) * w) := by ring
    _ = μ ^ (-(d : ℝ) / 2 - 2) * (|w| ^ (4 / (d : ℝ)) * w) := by
        rw [← Real.rpow_add hμ, sub_eq_add_neg]
/-- The 2D cubic nonlinearity $u^3$ is $L^2$-critically homogeneous in dimension $2$. -/
theorem isCritHomogeneous_critNonlinearity2D : IsCritHomogeneous 2 critNonlinearity2D := by
  simpa only [funext critNonlinearity_two_eq] using
    isCritHomogeneous_critNonlinearity (d := 2) (by decide)
/-- The 3D nonlinearity $|u|^{4 / 3} u$ is $L^2$-critically homogeneous in dimension $3$. -/
theorem isCritHomogeneous_critNonlinearity3D : IsCritHomogeneous 3 critNonlinearity3D := by
  simpa only [funext critNonlinearity_three_eq] using
    isCritHomogeneous_critNonlinearity (d := 3) (by decide)
/-- The 4D quadratic nonlinearity $u^2$ is $L^2$-critically homogeneous in dimension $4$. -/
theorem isCritHomogeneous_critNonlinearity4D : IsCritHomogeneous 4 critNonlinearity4D := by
  intro μ hμ w
  rw [critNonlinearity4D, critNonlinearity4D, mul_pow, ← Real.rpow_natCast (μ ^ _) 2,
    ← Real.rpow_mul hμ.le]; norm_num

/-! ### 2. Scaling Generator $\Lambda_d$ and $L^2$ Skew-Adjointness -/

/-- Scaling generator $\Lambda_d v(y) = (d / 2) v(y) + \langle y, \nabla v(y) \rangle$. -/
def scalingGen (d : ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((d : ℝ) / 2) * v y + ⟪y, ∇ v y⟫_ℝ
/-- Unfolding equation for `scalingGen`. -/
theorem scalingGen_def (d : ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalingGen d v = fun y ↦ ((d : ℝ) / 2) * v y + ⟪y, ∇ v y⟫_ℝ := by rfl
/-- Pointwise evaluation of `scalingGen`. -/
@[simp, grind =] theorem scalingGen_apply (d : ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : scalingGen d v y = ((d : ℝ) / 2) * v y + ⟪y, ∇ v y⟫_ℝ := by rfl
private lemma hasFDerivAt_radial_zero {d : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ0 : deriv φ 0 = 0) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ φ ‖x‖)
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (0 : EuclideanSpace ℝ (Fin d)) := by
  have hd0 : HasDerivAt φ 0 0 := by simpa [hφ0] using (hφ.differentiable one_ne_zero 0).hasDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun r : ℝ ↦ φ r - φ 0) =o[𝓝 0] (fun r : ℝ ↦ r) := by
    simpa using hasDerivAt_iff_isLittleO_nhds_zero.mp hd0
  have h2 : (fun h : EuclideanSpace ℝ (Fin d) ↦ φ ‖h‖ - φ 0) =o[𝓝 0]
      (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖) :=
    h1.comp_tendsto (continuous_norm.tendsto' (0 : EuclideanSpace ℝ (Fin d)) 0 norm_zero)
  simpa using h2.trans_isBigO (Asymptotics.isBigO_norm_left.mpr (Asymptotics.isBigO_refl _ _))
private lemma hasFDerivAt_norm_of_ne_zero {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have h1 := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_pos_iff.mpr hy).ne')
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ √(‖x‖ ^ 2)) = fun x ↦ ‖x‖ from
    funext fun x ↦ Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg y)] at h1
  refine h1.congr_fderiv ?_; ext v
  simp only [_root_.smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hne : ‖y‖ ≠ 0 := (norm_pos_iff.mpr hy).ne'; field_simp [hne]
/-- Radial formula $\Lambda_d(\varphi(\|\cdot\|))(y) = (d / 2)\varphi(\|y\|) + \|y\|\varphi'(\|y\|)$
($\varphi \in C^1$, $\varphi'(0) = 0$). -/
theorem scalingGen_radial {d : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ0 : deriv φ 0 = 0) (y : EuclideanSpace ℝ (Fin d)) :
    scalingGen d (fun x ↦ φ ‖x‖) y = ((d : ℝ) / 2) * φ ‖y‖ + ‖y‖ * deriv φ ‖y‖ := by
  rw [scalingGen_apply, inner_gradient_right, RCLike.conj_to_real]
  by_cases hy : y = 0
  · subst hy; rw [(hasFDerivAt_radial_zero hφ hφ0).fderiv]; simp
  · have hdf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ φ ‖x‖)
        (deriv φ ‖y‖ • (‖y‖⁻¹ • innerSL ℝ y)) y :=
      (hφ.differentiable one_ne_zero ‖y‖).hasDerivAt.comp_hasFDerivAt y
        (hasFDerivAt_norm_of_ne_zero hy)
    rw [hdf.fderiv]
    simp only [_root_.smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
    have hne : ‖y‖ ≠ 0 := (norm_pos_iff.mpr hy).ne'; congr 1; field_simp [hne]
private def scalingGenSchwartz (d : ℕ) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  ((d : ℝ) / 2) • u + ∑ i : Fin d, SchwartzMap.smulLeftCLM ℝ (innerSL ℝ (b i)) (∂_{b i} u)
private lemma scalingGenSchwartz_apply (d : ℕ) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (y : EuclideanSpace ℝ (Fin d)) : scalingGenSchwartz d u y = scalingGen d u y := by
  simp only [scalingGenSchwartz, add_apply, smul_apply, sum_apply, smul_eq_mul, scalingGen_apply]
  set b := EuclideanSpace.basisFun (Fin d) ℝ; congr 1; symm
  rw [← b.sum_inner_mul_inner y (∇ (u : EuclideanSpace ℝ (Fin d) → ℝ) y)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply (innerSL ℝ (b i)).hasTemperateGrowth]
  simp only [innerSL_apply_apply, smul_eq_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    real_inner_comm (b i) y, inner_gradient_right, RCLike.conj_to_real]
private lemma integral_lineDerivOp_eq_zero {d : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (v : EuclideanSpace ℝ (Fin d)) : (∫ y : EuclideanSpace ℝ (Fin d), ∂_{v} φ y) = 0 := by
  simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv] using
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (g := (φ : EuclideanSpace ℝ (Fin d) → ℝ))
      (v := v) (by simp)
      (by simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv] using (∂_{v} φ).integrable (μ := volume))
      (by simpa using φ.integrable (μ := volume))
      (fun _ _ ↦ differentiableAt_const 1) (fun _ _ ↦ φ.differentiableAt)
/-- For every Schwartz function $u \in \mathcal{S}(\mathbb{R}^d)$, $\Lambda_d u$ is integrable. -/
theorem integrable_scalingGen (d : ℕ) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Integrable (scalingGen d u) volume := by
  rw [show scalingGen d u = ⇑(scalingGenSchwartz d u) from
    funext fun y ↦ (scalingGenSchwartz_apply d u y).symm]
  exact (scalingGenSchwartz d u).integrable
/-- For Schwartz functions $u, v \in \mathcal{S}(\mathbb{R}^d)$, $(\Lambda_d u) v$ is integrable. -/
theorem integrable_scalingGen_mul (d : ℕ) (u v : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Integrable (fun y ↦ scalingGen d u y * v y) volume := by
  rw [show (fun y ↦ scalingGen d u y * v y) =
      fun y ↦ (ContinuousLinearMap.mul ℝ ℝ) (scalingGenSchwartz d u y) (v y) from
    funext fun y ↦ by rw [ContinuousLinearMap.mul_apply', scalingGenSchwartz_apply]]
  exact (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) (scalingGenSchwartz d u) v).integrable
/-- Integral identity $\int \Lambda_d u(y)\,dy = -(d / 2)\int u(y)\,dy$ on Schwartz space. -/
theorem integral_scalingGen (d : ℕ) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    (∫ y : EuclideanSpace ℝ (Fin d), scalingGen d u y) =
      -((d : ℝ) / 2) * ∫ y : EuclideanSpace ℝ (Fin d), u y := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [show scalingGen d u = fun y ↦ scalingGenSchwartz d u y from
    funext fun y ↦ (scalingGenSchwartz_apply d u y).symm]
  simp only [scalingGenSchwartz, add_apply, smul_apply, sum_apply, smul_eq_mul]
  have hint2 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun y ↦ SchwartzMap.smulLeftCLM ℝ (innerSL ℝ (b i)) (∂_{b i} u) y) volume :=
    fun i _ ↦ (SchwartzMap.smulLeftCLM ℝ (innerSL ℝ (b i)) (∂_{b i} u)).integrable
  rw [integral_add (u.integrable.const_mul _) (integrable_finsetSum _ hint2), integral_const_mul,
    integral_finsetSum _ hint2]
  have hcoord : ∀ i : Fin d,
      (∫ y, SchwartzMap.smulLeftCLM ℝ (innerSL ℝ (b i)) (∂_{b i} u) y) = -∫ y, u y := fun i ↦ by
    let φi := SchwartzMap.smulLeftCLM ℝ (innerSL ℝ (b i)) u
    have hleib := SchwartzMap.lineDerivOp_smulLeftCLM_clm (innerSL ℝ (b i)) u (b i)
    rw [show innerSL ℝ (b i) (b i) = 1 by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow],
      one_smul] at hleib
    have h0 := integral_lineDerivOp_eq_zero φi (b i)
    have hsplit : (∫ y : EuclideanSpace ℝ (Fin d), ∂_{b i} φi y) =
        (∫ y, SchwartzMap.smulLeftCLM ℝ (innerSL ℝ (b i)) (∂_{b i} u) y) + ∫ y, u y := by
      simp_rw [φi, hleib, add_apply]; exact integral_add (hint2 i (Finset.mem_univ i)) u.integrable
    linarith
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
/-- Skew-adjointness $\int (\Lambda_d u) v = -\int u (\Lambda_d v)$ on Schwartz space. -/
theorem integral_scalingGen_mul_eq_neg (d : ℕ) (u v : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    (∫ y : EuclideanSpace ℝ (Fin d), scalingGen d u y * v y) =
      -∫ y : EuclideanSpace ℝ (Fin d), u y * scalingGen d v y := by
  let uv := SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) u v
  have huv_fun : (uv : EuclideanSpace ℝ (Fin d) → ℝ) = fun z ↦ u z * v z := rfl
  have hprod : ∀ y : EuclideanSpace ℝ (Fin d), scalingGen d u y * v y + u y * scalingGen d v y =
      scalingGen d uv y + ((d : ℝ) / 2) * uv y := fun y ↦ by
    rw [scalingGen_apply, scalingGen_apply, scalingGen_apply, huv_fun, inner_gradient_right,
      inner_gradient_right, inner_gradient_right, RCLike.conj_to_real, RCLike.conj_to_real,
      RCLike.conj_to_real, fderiv_fun_mul u.differentiableAt v.differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hsum : (∫ y, (scalingGen d u y * v y + u y * scalingGen d v y)) =
      (∫ y, scalingGen d u y * v y) + ∫ y, u y * scalingGen d v y :=
    integral_add (integrable_scalingGen_mul d u v)
      ((integrable_scalingGen_mul d v u).congr (Eventually.of_forall fun _ ↦ mul_comm _ _))
  have hrhs : (∫ y, (scalingGen d uv y + ((d : ℝ) / 2) * uv y)) = 0 := by
    rw [integral_add (integrable_scalingGen d uv) (uv.integrable.const_mul _),
      integral_scalingGen d uv, integral_const_mul]; ring
  simp_rw [hprod] at hsum; linarith
/-- Orthogonality $\int_{\mathbb{R}^d} (\Lambda_d u)(y)\,u(y)\,dy = 0$ on Schwartz space. -/
theorem integral_scalingGen_mul_self (d : ℕ) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    (∫ y : EuclideanSpace ℝ (Fin d), scalingGen d u y * u y) = 0 := by
  have hcomm : (∫ y, u y * scalingGen d u y) = ∫ y, scalingGen d u y * u y :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  linarith [integral_scalingGen_mul_eq_neg d u u]

/-! ### 3. Near-Soliton Ansatz and Rescaled Zakharov--Kuznetsov Chain Rule -/

/-- The localized first-order blow-up profile $Q_{b, d}(y) = Q(y) + b\,P(y)\,\phi(y)$. -/
def localizedProfile {d : ℕ} (Q P phi : EuclideanSpace ℝ (Fin d) → ℝ) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ := Q y + b * P y * phi y
/-- Unfolding equation for `localizedProfile`. -/
theorem localizedProfile_def {d : ℕ} (Q P phi : EuclideanSpace ℝ (Fin d) → ℝ) (b : ℝ) :
    localizedProfile Q P phi b = fun y ↦ Q y + b * P y * phi y := by rfl
/-- Pointwise evaluation of `localizedProfile`. -/
@[simp, grind =] theorem localizedProfile_apply {d : ℕ} (Q P phi : EuclideanSpace ℝ (Fin d) → ℝ)
    (b : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    localizedProfile Q P phi b y = Q y + b * P y * phi y := by rfl
/-- At $b = 0$, `localizedProfile` reduces to the ground-state profile $Q$. -/
theorem localizedProfile_zero {d : ℕ} (Q P phi : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : localizedProfile Q P phi 0 y = Q y := by
  simp [localizedProfile_apply]

/-- Near-soliton decomposition $u(x) = \lambda^{-d / 2}(Q_b(y) + \varepsilon(y))$ with
$y = (x - x_0) / \lambda$. -/
def nearSolitonDecomp (d : ℕ) (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (Qb eps : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam ^ (-(d : ℝ) / 2) * (Qb (lam⁻¹ • (x - x₀)) + eps (lam⁻¹ • (x - x₀)))
/-- Unfolding equation for `nearSolitonDecomp`. -/
theorem nearSolitonDecomp_def (d : ℕ) (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (Qb eps : EuclideanSpace ℝ (Fin d) → ℝ) : nearSolitonDecomp d lam x₀ Qb eps =
      fun x ↦ lam ^ (-(d : ℝ) / 2) * (Qb (lam⁻¹ • (x - x₀)) + eps (lam⁻¹ • (x - x₀))) := by rfl
/-- Pointwise evaluation of `nearSolitonDecomp`. -/
@[simp, grind =] theorem nearSolitonDecomp_apply (d : ℕ) (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (Qb eps : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nearSolitonDecomp d lam x₀ Qb eps x =
      lam ^ (-(d : ℝ) / 2) * (Qb (lam⁻¹ • (x - x₀)) + eps (lam⁻¹ • (x - x₀))) := by rfl
/-- Two-dimensional specialization of `nearSolitonDecomp`. -/
theorem nearSolitonDecomp_two (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (Qb eps : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    nearSolitonDecomp 2 lam x₀ Qb eps x =
      (Qb (lam⁻¹ • (x - x₀)) + eps (lam⁻¹ • (x - x₀))) / lam := by
  rw [nearSolitonDecomp_apply, show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num,
    Real.rpow_neg_one, inv_mul_eq_div]
/-- Three-dimensional specialization of `nearSolitonDecomp` for $\lambda \ge 0$. -/
theorem nearSolitonDecomp_three {lam : ℝ} (hlam : 0 ≤ lam) (x₀ : EuclideanSpace ℝ (Fin 3))
    (Qb eps : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    nearSolitonDecomp 3 lam x₀ Qb eps x =
      (Qb (lam⁻¹ • (x - x₀)) + eps (lam⁻¹ • (x - x₀))) / lam ^ (3 / 2 : ℝ) := by
  rw [nearSolitonDecomp_apply, show -((3 : ℕ) : ℝ) / 2 = -(3 / 2 : ℝ) by norm_num,
    Real.rpow_neg hlam, inv_mul_eq_div]

/-- The spatial Zakharov--Kuznetsov operator $\partial_{x_1} (\Delta u + f(u))(x)$ ($d \ge 1$). -/
def zkSpatialOp (d : ℕ) (hd : 1 ≤ d) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fun z ↦ Δ u z + f (u z)) x (EuclideanSpace.single ⟨0, hd⟩ 1)
/-- Unfolding equation for `zkSpatialOp`. -/
theorem zkSpatialOp_def (d : ℕ) (hd : 1 ≤ d) (f : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    zkSpatialOp d hd f u =
      fun x ↦ fderiv ℝ (fun z ↦ Δ u z + f (u z)) x (EuclideanSpace.single ⟨0, hd⟩ 1) := by rfl
/-- Pointwise evaluation of `zkSpatialOp`. -/
@[simp, grind =] theorem zkSpatialOp_apply (d : ℕ) (hd : 1 ≤ d) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    zkSpatialOp d hd f u x =
      fderiv ℝ (fun z ↦ Δ u z + f (u z)) x (EuclideanSpace.single ⟨0, hd⟩ 1) := by rfl
/-- Dynamic $L^2$-critical rescaling $u(t, x) = \lambda^{-d / 2} v(s(t), (x - x(t)) / \lambda)$. -/
def rescaledZKField (d : ℕ) (lam : ℝ → ℝ) (xPos : ℝ → EuclideanSpace ℝ (Fin d))
    (sOfT : ℝ → ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (lam t) ^ (-(d : ℝ) / 2) * v (sOfT t) ((lam t)⁻¹ • (x - xPos t))
/-- Unfolding equation for `rescaledZKField`. -/
theorem rescaledZKField_def (d : ℕ) (lam : ℝ → ℝ) (xPos : ℝ → EuclideanSpace ℝ (Fin d))
    (sOfT : ℝ → ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : rescaledZKField d lam xPos sOfT v =
      fun t x ↦ (lam t) ^ (-(d : ℝ) / 2) * v (sOfT t) ((lam t)⁻¹ • (x - xPos t)) := by rfl
/-- Pointwise evaluation of `rescaledZKField`. -/
@[simp, grind =] theorem rescaledZKField_apply (d : ℕ) (lam : ℝ → ℝ)
    (xPos : ℝ → EuclideanSpace ℝ (Fin d)) (sOfT : ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rescaledZKField d lam xPos sOfT v t x =
      (lam t) ^ (-(d : ℝ) / 2) * v (sOfT t) ((lam t)⁻¹ • (x - xPos t)) := by rfl
private lemma zkSpatialOp_rescaled {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf_hom : IsCritHomogeneous d f) (hf_reg : ContDiff ℝ 1 f)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV3 : ContDiff ℝ 3 V) {μ : ℝ} (hμ : 0 < μ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    zkSpatialOp d hd f (fun z ↦ μ ^ (-(d : ℝ) / 2) * V (μ⁻¹ • (z - x₀))) x =
      μ ^ (-(d : ℝ) / 2 - 2) * μ⁻¹ * zkSpatialOp d hd f V (μ⁻¹ • (x - x₀)) := by
  set y := μ⁻¹ • (x - x₀)
  have hW3 : ContDiff ℝ 3 (fun z ↦ V (μ⁻¹ • (z - x₀))) :=
    hV3.comp ((contDiff_id.sub contDiff_const).const_smul μ⁻¹)
  have hG_diff : DifferentiableAt ℝ (fun z ↦ Δ V z + f (V z)) y :=
    ((hV3.laplacian (by norm_num : (1 : WithTop ℕ∞) + 2 ≤ 3)).add
      (hf_reg.comp (hV3.of_le (by norm_num)))).differentiable one_ne_zero y
  have hsum_u : (fun z ↦ Δ (fun w ↦ μ ^ (-(d : ℝ) / 2) * V (μ⁻¹ • (w - x₀))) z +
        f (μ ^ (-(d : ℝ) / 2) * V (μ⁻¹ • (z - x₀)))) =
      fun z ↦ μ ^ (-(d : ℝ) / 2 - 2) * (Δ V (μ⁻¹ • (z - x₀)) + f (V (μ⁻¹ • (z - x₀)))) := by
    ext z
    have hut : (fun w ↦ μ ^ (-(d : ℝ) / 2) * V (μ⁻¹ • (w - x₀))) =
        μ ^ (-(d : ℝ) / 2) • (fun w ↦ (fun q ↦ V (μ⁻¹ • q)) (w + (-x₀))) := by
      ext w; simp [sub_eq_add_neg]
    have hlap : Δ (fun w ↦ μ ^ (-(d : ℝ) / 2) * V (μ⁻¹ • (w - x₀))) z =
        μ ^ (-(d : ℝ) / 2 - 2) * Δ V (μ⁻¹ • (z - x₀)) := by
      rw [hut, InnerProductSpace.laplacian_smul (μ ^ (-(d : ℝ) / 2))
          (by simpa [sub_eq_add_neg] using
            (hW3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt (x := z)),
        congrFun (TauCeti.laplacian_comp_add_right (fun q ↦ V (μ⁻¹ • q)) (-x₀)) z,
        congrFun (TauCeti.laplacian_comp_smul_right μ⁻¹ V) (z + -x₀)]
      simp only [smul_eq_mul, ← sub_eq_add_neg, ← mul_assoc]; congr 1
      rw [inv_pow, ← Real.rpow_natCast μ 2, ← Real.rpow_neg hμ.le, ← Real.rpow_add hμ]; congr 1
    rw [hlap, hf_hom hμ (V (μ⁻¹ • (z - x₀))), mul_add]
  rw [zkSpatialOp_apply, hsum_u]
  have hcomp : HasFDerivAt
      (fun z ↦ μ ^ (-(d : ℝ) / 2 - 2) * (Δ V (μ⁻¹ • (z - x₀)) + f (V (μ⁻¹ • (z - x₀)))))
      (μ ^ (-(d : ℝ) / 2 - 2) • (fderiv ℝ (fun z ↦ Δ V z + f (V z)) y).comp
        (μ⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    (hG_diff.hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const x₀).const_smul μ⁻¹)).const_mul _
  rw [hcomp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, zkSpatialOp_apply, map_smul]; ring
/-- **General-dimension rescaled Zakharov--Kuznetsov PDE identity** ($ds / dt = \lambda^{-3}$). -/
theorem rescaledZKField_pde_identity (d : ℕ) (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf_hom : IsCritHomogeneous d f) (hf_reg : ContDiff ℝ 1 f)
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 3 v)
    {lamOfS : ℝ → ℝ} {xOfS : ℝ → EuclideanSpace ℝ (Fin d)} {sOfT : ℝ → ℝ} {t : ℝ}
    (hlam : DifferentiableAt ℝ lamOfS (sOfT t)) (hx : DifferentiableAt ℝ xOfS (sOfT t))
    (hlam_pos : 0 < lamOfS (sOfT t)) (hs : HasDerivAt sOfT (1 / (lamOfS (sOfT t)) ^ 3) t)
    (x : EuclideanSpace ℝ (Fin d)) :
    let u := rescaledZKField d (lamOfS ∘ sOfT) (xOfS ∘ sOfT) sOfT (fun σ z ↦ v (σ, z))
    let s := sOfT t; let y := (lamOfS s)⁻¹ • (x - xOfS s)
    (lamOfS s) ^ ((d : ℝ) / 2 + 3) * (deriv (fun τ ↦ u τ x) t + zkSpatialOp d hd f (u t) x) =
      deriv (fun σ ↦ v (σ, y)) s - (deriv lamOfS s / lamOfS s) * scalingGen d (fun z ↦ v (s, z)) y -
        ⟪(lamOfS s)⁻¹ • deriv xOfS s, ∇ (fun z ↦ v (s, z)) y⟫_ℝ +
        zkSpatialOp d hd f (fun z ↦ v (s, z)) y := by
  intro u s y
  set μ := lamOfS s; set μ' := deriv lamOfS s; set x₀ := xOfS s; set x₀' := deriv xOfS s
  set V : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ v (s, z); have hμ0 : μ ≠ 0 := hlam_pos.ne'
  have hzk : zkSpatialOp d hd f (u t) x = μ ^ (-(d : ℝ) / 2 - 2) * μ⁻¹ * zkSpatialOp d hd f V y :=
    zkSpatialOp_rescaled hd hf_hom hf_reg (hv.comp (contDiff_const.prodMk contDiff_id)) hlam_pos
      x₀ x
  let g : ℝ → ℝ := fun σ ↦ (lamOfS σ) ^ (-(d : ℝ) / 2) * v (σ, (lamOfS σ)⁻¹ • (x - xOfS σ))
  have hu_comp : (fun τ ↦ u τ x) = g ∘ sOfT := by ext τ; simp [u, g, rescaledZKField_apply]
  have hpow_d : HasDerivAt (fun σ ↦ (lamOfS σ) ^ (-(d : ℝ) / 2))
      ((-(d : ℝ) / 2) * μ ^ (-(d : ℝ) / 2 - 1) * μ') s := by
    simpa [μ, μ', mul_comm, mul_left_comm, mul_assoc] using
      (hlam.hasDerivAt.rpow_const (p := -(d : ℝ) / 2) (Or.inl hμ0))
  have hY_d : HasDerivAt (fun σ ↦ (lamOfS σ)⁻¹ • (x - xOfS σ)) (-(μ' / μ) • y - μ⁻¹ • x₀') s := by
    refine ((hlam.hasDerivAt.inv hμ0).smul (hx.hasDerivAt.const_sub x)).congr_deriv ?_
    rw [show x - x₀ = μ • y by simp [y, μ, x₀, smul_smul, mul_inv_cancel₀ hμ0], smul_smul,
      show (-μ' / μ ^ 2) * μ = -(μ' / μ) by field_simp [hμ0], smul_neg, sub_eq_add_neg]
    exact add_comm _ _
  have hv_diff : DifferentiableAt ℝ v (s, y) := (hv.differentiable (by norm_num)) (s, y)
  have hv_s : HasDerivAt (fun σ ↦ v (σ, y)) (fderiv ℝ v (s, y) (1, 0)) s :=
    hv_diff.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y) :
      HasDerivAt (fun σ : ℝ ↦ (σ, y)) (1, (0 : EuclideanSpace ℝ (Fin d))) s)
  have hv_y : ∀ w : EuclideanSpace ℝ (Fin d), fderiv ℝ v (s, y) (0, w) = ⟪w, ∇ V y⟫_ℝ := fun w ↦ by
    have hinr : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (s, z))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) y :=
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)).congr_fderiv (by ext u <;> simp)
    have hVf : HasFDerivAt V
        ((fderiv ℝ v (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) y :=
      hv_diff.hasFDerivAt.comp y hinr
    rw [inner_gradient_right, RCLike.conj_to_real, hVf.fderiv]; rfl
  have hvY_d : HasDerivAt (fun σ ↦ v (σ, (lamOfS σ)⁻¹ • (x - xOfS σ)))
      (deriv (fun σ ↦ v (σ, y)) s - (μ' / μ) * ⟪y, ∇ V y⟫_ℝ - ⟪μ⁻¹ • x₀', ∇ V y⟫_ℝ) s := by
    have hp : HasDerivAt (fun σ : ℝ ↦ (σ, (lamOfS σ)⁻¹ • (x - xOfS σ)))
        (1, -(μ' / μ) • y - μ⁻¹ • x₀') s := (hasDerivAt_id s).prodMk hY_d
    refine (hv_diff.hasFDerivAt.comp_hasDerivAt s hp).congr_deriv ?_
    rw [show ((1 : ℝ), -(μ' / μ) • y - μ⁻¹ • x₀') = (1, 0) + (0, -(μ' / μ) • y - μ⁻¹ • x₀') by
      ext <;> simp, map_add, hv_s.deriv, hv_y, inner_sub_left, real_inner_smul_left]; ring
  have hg_d : HasDerivAt g (μ ^ (-(d : ℝ) / 2) *
      (deriv (fun σ ↦ v (σ, y)) s - (μ' / μ) * scalingGen d V y - ⟪μ⁻¹ • x₀', ∇ V y⟫_ℝ)) s := by
    refine (hpow_d.mul hvY_d).congr_deriv ?_
    have hpow1 : μ ^ (-(d : ℝ) / 2 - 1) = μ ^ (-(d : ℝ) / 2) * μ⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hlam_pos, Real.rpow_neg_one]
    simp only [V, y, μ] at *; rw [hpow1, scalingGen_apply]; ring
  have hut_d : HasDerivAt (fun τ ↦ u τ x) (μ ^ (-(d : ℝ) / 2) *
      (deriv (fun σ ↦ v (σ, y)) s - (μ' / μ) * scalingGen d V y - ⟪μ⁻¹ • x₀', ∇ V y⟫_ℝ) *
      (1 / μ ^ 3)) t := hu_comp ▸ hg_d.comp t hs
  rw [hut_d.deriv, hzk]
  have hcancel1 : μ ^ ((d : ℝ) / 2 + 3) * (μ ^ (-(d : ℝ) / 2) * (1 / μ ^ 3)) = 1 := by
    rw [Real.rpow_add hlam_pos, Real.rpow_ofNat]
    have hpos_d : μ ^ ((d : ℝ) / 2) * μ ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hlam_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    calc (μ ^ ((d : ℝ) / 2) * μ ^ 3) * (μ ^ (-(d : ℝ) / 2) * (1 / μ ^ 3)) =
          (μ ^ ((d : ℝ) / 2) * μ ^ (-(d : ℝ) / 2)) * (μ ^ 3 * (1 / μ ^ 3)) := by ring
      _ = 1 := by rw [hpos_d, one_mul, one_div, mul_inv_cancel₀ (pow_ne_zero 3 hμ0)]
  have hcancel2 : μ ^ ((d : ℝ) / 2 + 3) * (μ ^ (-(d : ℝ) / 2 - 2) * μ⁻¹) = 1 := by
    rw [show μ ^ (-(d : ℝ) / 2 - 2) * μ⁻¹ = μ ^ (-(d : ℝ) / 2) * (1 / μ ^ 3) by
      rw [sub_eq_add_neg, Real.rpow_add hlam_pos, Real.rpow_neg hlam_pos.le, Real.rpow_ofNat]
      field_simp [hμ0], hcancel1]
  calc μ ^ ((d : ℝ) / 2 + 3) * (μ ^ (-(d : ℝ) / 2) *
          (deriv (fun σ ↦ v (σ, y)) s - μ' / μ * scalingGen d V y - ⟪μ⁻¹ • x₀', ∇ V y⟫_ℝ) *
          (1 / μ ^ 3) + μ ^ (-(d : ℝ) / 2 - 2) * μ⁻¹ * zkSpatialOp d hd f V y) =
        (μ ^ ((d : ℝ) / 2 + 3) * (μ ^ (-(d : ℝ) / 2) * (1 / μ ^ 3))) *
          (deriv (fun σ ↦ v (σ, y)) s - μ' / μ * scalingGen d V y - ⟪μ⁻¹ • x₀', ∇ V y⟫_ℝ) +
        (μ ^ ((d : ℝ) / 2 + 3) * (μ ^ (-(d : ℝ) / 2 - 2) * μ⁻¹)) * zkSpatialOp d hd f V y := by ring
    _ = deriv (fun σ ↦ v (σ, y)) s - μ' / μ * scalingGen d V y - ⟪μ⁻¹ • x₀', ∇ V y⟫_ℝ +
          zkSpatialOp d hd f V y := by rw [hcancel1, hcancel2, one_mul, one_mul]
/-- **Leading-order unit-speed rescaled Zakharov--Kuznetsov PDE identity** ($x_s = \lambda e_1$). -/
theorem rescaledZKField_pde_identity_unitSpeed (d : ℕ) (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf_hom : IsCritHomogeneous d f) (hf_reg : ContDiff ℝ 1 f)
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 3 v)
    {lamOfS : ℝ → ℝ} {xOfS : ℝ → EuclideanSpace ℝ (Fin d)} {sOfT : ℝ → ℝ} {t : ℝ}
    (hlam : DifferentiableAt ℝ lamOfS (sOfT t)) (hx : DifferentiableAt ℝ xOfS (sOfT t))
    (hlam_pos : 0 < lamOfS (sOfT t)) (hs : HasDerivAt sOfT (1 / (lamOfS (sOfT t)) ^ 3) t)
    (hspeed : deriv xOfS (sOfT t) = lamOfS (sOfT t) • EuclideanSpace.single ⟨0, hd⟩ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    let u := rescaledZKField d (lamOfS ∘ sOfT) (xOfS ∘ sOfT) sOfT (fun σ z ↦ v (σ, z))
    let s := sOfT t; let y := (lamOfS s)⁻¹ • (x - xOfS s)
    (lamOfS s) ^ ((d : ℝ) / 2 + 3) * (deriv (fun τ ↦ u τ x) t + zkSpatialOp d hd f (u t) x) =
      deriv (fun σ ↦ v (σ, y)) s - (deriv lamOfS s / lamOfS s) * scalingGen d (fun z ↦ v (s, z)) y +
        fderiv ℝ (fun z ↦ Δ (fun w ↦ v (s, w)) z + f (v (s, z)) - v (s, z)) y
          (EuclideanSpace.single ⟨0, hd⟩ 1) := by
  intro u s y
  have hid := rescaledZKField_pde_identity d hd hf_hom hf_reg hv hlam hx hlam_pos hs x
  dsimp only at hid; rw [hid]
  set V : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ v (s, z)
  set e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hsmul : (lamOfS s)⁻¹ • deriv xOfS s = e₁ := by
    rw [hspeed, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
  have hV3 : ContDiff ℝ 3 V := hv.comp (contDiff_const.prodMk contDiff_id)
  have hG_diff : DifferentiableAt ℝ (fun z ↦ Δ V z + f (V z)) y :=
    ((hV3.laplacian (by norm_num : (1 : WithTop ℕ∞) + 2 ≤ 3)).add
      (hf_reg.comp (hV3.of_le (by norm_num)))).differentiable one_ne_zero y
  have hV_diff : DifferentiableAt ℝ V y :=
    (hV3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero y
  have hdiff_sub : fderiv ℝ (fun z ↦ Δ V z + f (V z)) y e₁ - fderiv ℝ V y e₁ =
      fderiv ℝ (fun z ↦ Δ V z + f (V z) - V z) y e₁ := by
    rw [fderiv_fun_sub hG_diff hV_diff, sub_apply]
  change deriv (fun σ ↦ v (σ, y)) s - (deriv lamOfS s / lamOfS s) * scalingGen d V y -
      ⟪(lamOfS s)⁻¹ • deriv xOfS s, ∇ V y⟫_ℝ + zkSpatialOp d hd f V y = _
  rw [hsmul, inner_gradient_right, RCLike.conj_to_real, zkSpatialOp_apply]
  change deriv (fun σ ↦ v (σ, y)) s - (deriv lamOfS s / lamOfS s) * scalingGen d V y -
      fderiv ℝ V y e₁ + fderiv ℝ (fun z ↦ Δ V z + f (V z)) y e₁ =
    deriv (fun σ ↦ v (σ, y)) s - (deriv lamOfS s / lamOfS s) * scalingGen d V y +
      fderiv ℝ (fun z ↦ Δ V z + f (V z) - V z) y e₁
  linarith [hdiff_sub]

/-! ### 4. Blow-Up Rate Exponent and Modulation ODE Integration -/

/-- The predicted blow-up rate exponent $\beta(\theta) = 1 / (3 - \theta)$. -/
def blowUpRateExp (θ : ℝ) : ℝ := 1 / (3 - θ)
/-- Unfolding equation for `blowUpRateExp`. -/
theorem blowUpRateExp_def (θ : ℝ) : blowUpRateExp θ = 1 / (3 - θ) := by rfl
/-- At the 1D critical gKdV value $\theta = 2$, the blow-up rate exponent equals $1$. -/
@[simp] theorem blowUpRateExp_two : blowUpRateExp 2 = 1 := by norm_num [blowUpRateExp]
/-- Whenever $\theta \in (0, 2)$, the blow-up rate exponent lies in $(1 / 3, 1)$. -/
theorem blowUpRateExp_mem_Ioo_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 2) :
    blowUpRateExp θ ∈ Set.Ioo (1 / 3 : ℝ) 1 := by
  rw [blowUpRateExp_def, Set.mem_Ioo] at *
  refine ⟨one_div_lt_one_div_of_lt (by linarith) (by linarith), ?_⟩
  simpa using one_div_lt_one_div_of_lt zero_lt_one (by linarith : 1 < 3 - θ)
/-- Equivalence between $\theta \in (8 / 5, 9 / 5)$ and $\beta \in (5 / 7, 5 / 6)$ in 2D. -/
theorem blowUpRateExp_mem_twoDim_window_iff {θ : ℝ} :
    θ ∈ Set.Ioo (8 / 5 : ℝ) (9 / 5 : ℝ) ↔
      blowUpRateExp θ ∈ Set.Ioo (5 / 7 : ℝ) (5 / 6 : ℝ) := by
  rw [blowUpRateExp_def, Set.mem_Ioo, Set.mem_Ioo]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hpos : 0 < 3 - θ := by linarith
    exact ⟨(div_lt_div_iff₀ (by norm_num) hpos).mpr (by linarith),
      (div_lt_div_iff₀ hpos (by norm_num)).mpr (by linarith)⟩
  · have hpos : 0 < 3 - θ := by
      by_contra hle; push Not at hle; linarith [div_nonpos_of_nonneg_of_nonpos zero_le_one hle]
    rw [div_lt_div_iff₀ (by norm_num) hpos] at h1; rw [div_lt_div_iff₀ hpos (by norm_num)] at h2
    exact ⟨by linarith, by linarith⟩

/-- Exact solution $b(s) = b_0 / (1 + \theta b_0 s)$ of $b_s + \theta b^2 = 0$. -/
def modParamB (θ b₀ s : ℝ) : ℝ := b₀ / (1 + θ * b₀ * s)
/-- Unfolding equation for `modParamB`. -/
theorem modParamB_def (θ b₀ s : ℝ) : modParamB θ b₀ s = b₀ / (1 + θ * b₀ * s) := by rfl
/-- Pointwise evaluation of `modParamB`. -/
@[simp, grind =] theorem modParamB_apply (θ b₀ s : ℝ) :
    modParamB θ b₀ s = b₀ / (1 + θ * b₀ * s) := by rfl
/-- Initial value of `modParamB` at $s = 0$. -/
theorem modParamB_zero (θ b₀ : ℝ) : modParamB θ b₀ 0 = b₀ := by simp [modParamB_apply]
/-- Exact trajectory $\lambda(s) = \lambda_0 (1 + \theta b_0 s)^{-1 / \theta}$. -/
def modParamLam (θ b₀ lam₀ s : ℝ) : ℝ := lam₀ * (1 + θ * b₀ * s) ^ (-(1 / θ))
/-- Unfolding equation for `modParamLam`. -/
theorem modParamLam_def (θ b₀ lam₀ s : ℝ) :
    modParamLam θ b₀ lam₀ s = lam₀ * (1 + θ * b₀ * s) ^ (-(1 / θ)) := by rfl
/-- Pointwise evaluation of `modParamLam`. -/
@[simp, grind =] theorem modParamLam_apply (θ b₀ lam₀ s : ℝ) :
    modParamLam θ b₀ lam₀ s = lam₀ * (1 + θ * b₀ * s) ^ (-(1 / θ)) := by rfl
/-- Initial value of `modParamLam` at $s = 0$. -/
theorem modParamLam_zero (θ b₀ lam₀ : ℝ) : modParamLam θ b₀ lam₀ 0 = lam₀ := by
  simp [modParamLam_apply]
/-- Exact derivative $b'(s) = -\theta b(s)^2$ wherever $1 + \theta b_0 s \neq 0$. -/
theorem hasDerivAt_modParamB {θ b₀ s : ℝ} (hden : 1 + θ * b₀ * s ≠ 0) :
    HasDerivAt (modParamB θ b₀) (-θ * (modParamB θ b₀ s) ^ 2) s := by
  have hlin : HasDerivAt (fun σ : ℝ ↦ 1 + θ * b₀ * σ) (θ * b₀) s := by
    simpa using ((hasDerivAt_id s).const_mul (θ * b₀)).const_add 1
  have hd : HasDerivAt (fun σ : ℝ ↦ b₀ * (1 + θ * b₀ * σ)⁻¹) (-θ * (modParamB θ b₀ s) ^ 2) s :=
    ((hlin.inv hden).const_mul b₀).congr_deriv (by rw [modParamB_apply]; field_simp [hden])
  have hfun : modParamB θ b₀ = fun σ ↦ b₀ * (1 + θ * b₀ * σ)⁻¹ :=
    funext fun σ ↦ by rw [modParamB_apply, div_eq_mul_inv]
  exact hfun ▸ hd
/-- Pointwise modulation ODE $b_s + \theta b^2 = 0$ for `modParamB`. -/
theorem deriv_modParamB_add_mul_sq {θ b₀ s : ℝ} (hden : 1 + θ * b₀ * s ≠ 0) :
    deriv (modParamB θ b₀) s + θ * (modParamB θ b₀ s) ^ 2 = 0 := by
  rw [(hasDerivAt_modParamB hden).deriv]; ring
/-- Exact derivative $\lambda'(s) = -b(s)\,\lambda(s)$ ($\theta \neq 0$, $1 + \theta b_0 s > 0$). -/
theorem hasDerivAt_modParamLam {θ b₀ lam₀ s : ℝ} (hθ : θ ≠ 0) (hpos : 0 < 1 + θ * b₀ * s) :
    HasDerivAt (modParamLam θ b₀ lam₀) (-modParamB θ b₀ s * modParamLam θ b₀ lam₀ s) s := by
  have hlin : HasDerivAt (fun σ : ℝ ↦ 1 + θ * b₀ * σ) (θ * b₀) s := by
    simpa using ((hasDerivAt_id s).const_mul (θ * b₀)).const_add 1
  have hsplit : (1 + θ * b₀ * s) ^ (-(1 / θ) - 1) =
      (1 + θ * b₀ * s) ^ (-(1 / θ)) * (1 + θ * b₀ * s)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one]
  have hd : HasDerivAt (fun σ : ℝ ↦ lam₀ * (1 + θ * b₀ * σ) ^ (-(1 / θ)))
      (-modParamB θ b₀ s * modParamLam θ b₀ lam₀ s) s :=
    ((hlin.rpow_const (p := -(1 / θ)) (Or.inl hpos.ne')).const_mul lam₀).congr_deriv (by
      rw [hsplit, modParamB_apply, modParamLam_apply]; field_simp [hθ, hpos.ne'])
  exact (funext (modParamLam_apply θ b₀ lam₀)) ▸ hd
/-- Pointwise logarithmic scale ODE $\lambda_s / \lambda = -b$ for `modParamLam`. -/
theorem deriv_modParamLam_div_self {θ b₀ lam₀ s : ℝ} (hθ : θ ≠ 0) (hlam₀ : lam₀ ≠ 0)
    (hpos : 0 < 1 + θ * b₀ * s) :
    deriv (modParamLam θ b₀ lam₀) s / modParamLam θ b₀ lam₀ s = -modParamB θ b₀ s := by
  rw [(hasDerivAt_modParamLam hθ hpos).deriv]
  exact mul_div_cancel_right₀ (-modParamB θ b₀ s)
    (by rw [modParamLam_apply]; exact mul_ne_zero hlam₀ (Real.rpow_pos_of_pos hpos _).ne')
/-- Asymptotic decay $b(s) \to 0$ as $s \to \infty$ for $\theta > 0$ and $b_0 > 0$. -/
theorem tendsto_modParamB_atTop {θ b₀ : ℝ} (hθ : 0 < θ) (hb₀ : 0 < b₀) :
    Tendsto (modParamB θ b₀) atTop (𝓝 0) := by
  rw [show modParamB θ b₀ = fun s ↦ b₀ * (1 + θ * b₀ * s)⁻¹ from
    funext fun s ↦ by rw [modParamB_apply, div_eq_mul_inv], ← mul_zero b₀]
  exact Tendsto.const_mul b₀ (tendsto_inv_atTop_zero.comp
    (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop (mul_pos hθ hb₀))))
/-- Exact $s \to \infty$ asymptotic law $\theta s\,b(s) \to 1$ for $\theta > 0$ and $b_0 > 0$. -/
theorem tendsto_mul_modParamB_atTop {θ b₀ : ℝ} (hθ : 0 < θ) (hb₀ : 0 < b₀) :
    Tendsto (fun s ↦ (θ * s) * modParamB θ b₀ s) atTop (𝓝 1) := by
  have hkb : 0 < θ * b₀ := mul_pos hθ hb₀
  have hcongr : (fun s : ℝ ↦ (θ * s) * modParamB θ b₀ s) =ᶠ[atTop]
      fun s : ℝ ↦ (θ * b₀) / (s⁻¹ + θ * b₀) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [modParamB_apply]; field_simp [hs.ne', hkb.ne']
  rw [tendsto_congr' hcongr, ← div_self hkb.ne']
  exact tendsto_const_nhds.div
    (by simpa using tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := θ * b₀))) hkb.ne'
/-- Asymptotic decay $\lambda(s) \to 0$ as $s \to \infty$ for $\theta > 0$ and $b_0 > 0$. -/
theorem tendsto_modParamLam_atTop {θ b₀ : ℝ} (hθ : 0 < θ) (hb₀ : 0 < b₀) (lam₀ : ℝ) :
    Tendsto (modParamLam θ b₀ lam₀) atTop (𝓝 0) := by
  rw [funext (modParamLam_apply θ b₀ lam₀), ← mul_zero lam₀]
  exact Tendsto.const_mul lam₀ ((tendsto_rpow_neg_atTop (one_div_pos.mpr hθ)).comp
    (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop (mul_pos hθ hb₀))))
/-- Power asymptotic $\lambda(s) / s^{-1 / \theta} \to \lambda_0 (\theta b_0)^{-1 / \theta}$. -/
theorem tendsto_modParamLam_div_rpow_atTop {θ b₀ : ℝ} (hθ : 0 < θ) (hb₀ : 0 < b₀) (lam₀ : ℝ) :
    Tendsto (fun s ↦ modParamLam θ b₀ lam₀ s / s ^ (-(1 / θ))) atTop
      (𝓝 (lam₀ * (θ * b₀) ^ (-(1 / θ)))) := by
  have hkb : 0 < θ * b₀ := mul_pos hθ hb₀
  have hcongr : (fun s : ℝ ↦ modParamLam θ b₀ lam₀ s / s ^ (-(1 / θ))) =ᶠ[atTop]
      fun s : ℝ ↦ lam₀ * (s⁻¹ + θ * b₀) ^ (-(1 / θ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hs_pos : 0 < s ^ (-(1 / θ)) := Real.rpow_pos_of_pos hs _
    rw [modParamLam_apply, show 1 + θ * b₀ * s = s * (s⁻¹ + θ * b₀) by field_simp [hs.ne'],
      Real.mul_rpow hs.le (by positivity)]; field_simp [hs_pos.ne']
  rw [tendsto_congr' hcongr]
  exact Tendsto.const_mul lam₀
    ((Real.continuousAt_rpow_const (θ * b₀) (-(1 / θ)) (Or.inl hkb.ne')).tendsto.comp
      (by simpa using tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := θ * b₀))))
/-- **Sharp blow-up integrability**: $\lambda(s)^3 \in L^1([0, \infty)) \iff \theta < 3$. -/
theorem integrableOn_modParamLam_pow_three_Ici_iff {θ b₀ lam₀ : ℝ}
    (hθ : 0 < θ) (hb₀ : 0 < b₀) (hlam₀ : 0 < lam₀) :
    IntegrableOn (fun s ↦ (modParamLam θ b₀ lam₀ s) ^ 3) (Set.Ici 0) volume ↔ θ < 3 := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hk : 0 < θ * b₀ := mul_pos hθ hb₀; have hlam3 : lam₀ ^ 3 ≠ 0 := pow_ne_zero 3 hlam₀.ne'
  have heq : EqOn (fun s ↦ (modParamLam θ b₀ lam₀ s) ^ 3)
      (fun s ↦ lam₀ ^ 3 * (1 + (θ * b₀) * s) ^ (-(3 / θ))) (Ioi 0) := fun s hs ↦ by
    dsimp only; have hpos : 0 < 1 + (θ * b₀) * s := by nlinarith [mem_Ioi.mp hs]
    rw [modParamLam_apply, mul_pow, ← Real.rpow_natCast ((1 + θ * b₀ * s) ^ _) 3,
      ← Real.rpow_mul hpos.le]; congr 2; ring
  rw [integrableOn_congr_fun heq measurableSet_Ioi,
    (⟨fun h ↦ IntegrableOn.congr_fun (h.const_mul (lam₀ ^ 3)⁻¹) (fun s _ ↦ by field_simp [hlam3])
      measurableSet_Ioi, fun h ↦ h.const_mul (lam₀ ^ 3)⟩ :
      IntegrableOn (fun s ↦ lam₀ ^ 3 * (1 + (θ * b₀) * s) ^ (-(3 / θ))) (Ioi 0) volume ↔
        IntegrableOn (fun s ↦ (1 + (θ * b₀) * s) ^ (-(3 / θ))) (Ioi 0) volume)]
  have hmul := integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ (1 + u) ^ (-(3 / θ))) 0 hk
  simp only [mul_zero] at hmul; rw [hmul]
  have hshift : IntegrableOn (fun u : ℝ ↦ (1 + u) ^ (-(3 / θ))) (Ioi 0) volume ↔
      IntegrableOn (fun v : ℝ ↦ v ^ (-(3 / θ))) (Ioi 1) volume := by
    rw [← show (fun u : ℝ ↦ 1 + u) ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) by ext u; simp [mem_Ioi]]
    exact (measurePreserving_add_left volume (1 : ℝ)).integrableOn_comp_preimage
      (f := fun v : ℝ ↦ v ^ (-(3 / θ))) (s := Ioi (1 : ℝ))
      (Homeomorph.addLeft (1 : ℝ)).measurableEmbedding
  rw [hshift, integrableOn_Ioi_rpow_iff zero_lt_one]
  exact ⟨fun hlt ↦ (one_lt_div hθ).mp (by linarith),
    fun hlt ↦ by linarith [(one_lt_div hθ).mpr hlt]⟩
/-- Closed-form integral $\int_0^\infty \lambda(s)^3\,ds = \lambda_0^3 / ((3 - \theta) b_0)$. -/
theorem integral_modParamLam_pow_three_Ici {θ b₀ lam₀ : ℝ}
    (hθ : 0 < θ) (hθ3 : θ < 3) (hb₀ : 0 < b₀) (hlam₀ : 0 < lam₀) :
    (∫ s in Set.Ici 0, (modParamLam θ b₀ lam₀ s) ^ 3) = lam₀ ^ 3 / ((3 - θ) * b₀) := by
  have hint : IntegrableOn (fun s ↦ (modParamLam θ b₀ lam₀ s) ^ 3) (Ioi 0) volume :=
    Iff.mp integrableOn_Ici_iff_integrableOn_Ioi
      ((integrableOn_modParamLam_pow_three_Ici_iff hθ hb₀ hlam₀).mpr hθ3)
  rw [integral_Ici_eq_integral_Ioi]
  let F : ℝ → ℝ := fun s ↦ -(lam₀ ^ 3 / ((3 - θ) * b₀)) * (1 + θ * b₀ * s) ^ (1 - 3 / θ)
  have hden : (3 - θ) * b₀ ≠ 0 := mul_ne_zero (sub_pos.mpr hθ3).ne' hb₀.ne'
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F ((modParamLam θ b₀ lam₀ s) ^ 3) s := fun s hs ↦ by
    have hs0 : 0 ≤ s := mem_Ici.mp hs; have hpos : 0 < 1 + θ * b₀ * s := by positivity
    have hlin : HasDerivAt (fun σ : ℝ ↦ 1 + θ * b₀ * σ) (θ * b₀) s := by
      simpa using ((hasDerivAt_id s).const_mul (θ * b₀)).const_add 1
    refine ((hlin.rpow_const (p := 1 - 3 / θ) (Or.inl hpos.ne')).const_mul
      (-(lam₀ ^ 3 / ((3 - θ) * b₀)))).congr_deriv ?_
    have hpow3 : (modParamLam θ b₀ lam₀ s) ^ 3 = lam₀ ^ 3 * (1 + θ * b₀ * s) ^ (-(3 / θ)) := by
      rw [modParamLam_apply, mul_pow, ← Real.rpow_natCast ((1 + θ * b₀ * s) ^ _) 3,
        ← Real.rpow_mul hpos.le]; congr 2; ring
    rw [show 1 - 3 / θ - 1 = -(3 / θ) by ring, hpow3]; field_simp [hθ.ne', hden]; ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have hexp_pos : 0 < -(1 - 3 / θ) := by linarith [(one_lt_div hθ).mpr hθ3]
    have hr0 : Tendsto (fun s : ℝ ↦ (1 + θ * b₀ * s) ^ (1 - 3 / θ)) atTop (𝓝 0) := by
      rw [show (1 - 3 / θ) = -(-(1 - 3 / θ)) by ring]
      exact (tendsto_rpow_neg_atTop hexp_pos).comp
        (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop (mul_pos hθ hb₀)))
    simpa [F] using hr0.const_mul (-(lam₀ ^ 3 / ((3 - θ) * b₀)))
  simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht
/-- Physical-time to rescaled-time map $s(t)$ on $t < T$. -/
def physModRescaledTime (θ b₀ lam₀ T t : ℝ) : ℝ :=
  ((((3 - θ) * b₀ / lam₀ ^ 3) * (T - t)) ^ (-θ / (3 - θ)) - 1) / (θ * b₀)
/-- Unfolding equation for `physModRescaledTime`. -/
theorem physModRescaledTime_def (θ b₀ lam₀ T t : ℝ) : physModRescaledTime θ b₀ lam₀ T t =
    ((((3 - θ) * b₀ / lam₀ ^ 3) * (T - t)) ^ (-θ / (3 - θ)) - 1) / (θ * b₀) := by rfl
/-- Pointwise evaluation of `physModRescaledTime`. -/
@[simp, grind =] theorem physModRescaledTime_apply (θ b₀ lam₀ T t : ℝ) :
    physModRescaledTime θ b₀ lam₀ T t =
      ((((3 - θ) * b₀ / lam₀ ^ 3) * (T - t)) ^ (-θ / (3 - θ)) - 1) / (θ * b₀) := by rfl
/-- Physical-time modulation scale $\lambda(t) = \lambda_{\mathrm{mod}}(s(t))$. -/
def physModLam (θ b₀ lam₀ T t : ℝ) : ℝ :=
  modParamLam θ b₀ lam₀ (physModRescaledTime θ b₀ lam₀ T t)
/-- Unfolding equation for `physModLam`. -/
theorem physModLam_def (θ b₀ lam₀ T t : ℝ) :
    physModLam θ b₀ lam₀ T t = modParamLam θ b₀ lam₀ (physModRescaledTime θ b₀ lam₀ T t) := by rfl
/-- Pointwise evaluation of `physModLam`. -/
@[simp, grind =] theorem physModLam_apply (θ b₀ lam₀ T t : ℝ) :
    physModLam θ b₀ lam₀ T t = modParamLam θ b₀ lam₀ (physModRescaledTime θ b₀ lam₀ T t) := by rfl
/-- **Exact physical-time blow-up power law** $\lambda(t) = \lambda_0 (((3 - \theta)b_0 /
\lambda_0^3)(T - t))^{\beta(\theta)}$ on $t < T$. -/
theorem physModLam_eq_rpow {θ b₀ lam₀ T t : ℝ}
    (hθ : 0 < θ) (hθ3 : θ < 3) (hb₀ : 0 < b₀) (hlam₀ : 0 < lam₀) (ht : t < T) :
    physModLam θ b₀ lam₀ T t =
      lam₀ * (((3 - θ) * b₀ / lam₀ ^ 3) * (T - t)) ^ (blowUpRateExp θ) := by
  rw [physModLam_apply, modParamLam_apply, physModRescaledTime_apply, blowUpRateExp_def]
  have hθb : θ * b₀ ≠ 0 := mul_ne_zero hθ.ne' hb₀.ne'
  have h3θ : 0 < 3 - θ := sub_pos.mpr hθ3; have hTt : 0 < T - t := sub_pos.mpr ht
  have hA : 0 < ((3 - θ) * b₀ / lam₀ ^ 3) * (T - t) := by positivity
  rw [show 1 + θ * b₀ * (((((3 - θ) * b₀ / lam₀ ^ 3) * (T - t)) ^ (-θ / (3 - θ)) - 1) / (θ * b₀)) =
    (((3 - θ) * b₀ / lam₀ ^ 3) * (T - t)) ^ (-θ / (3 - θ)) by field_simp [hθb]; ring,
    ← Real.rpow_mul hA.le]
  congr 2; field_simp [hθ.ne', h3θ.ne']
private lemma physModLam_pos {θ b₀ lam₀ T t : ℝ}
    (hθ : 0 < θ) (hθ3 : θ < 3) (hb₀ : 0 < b₀) (hlam₀ : 0 < lam₀) (ht : t < T) :
    0 < physModLam θ b₀ lam₀ T t := by
  rw [physModLam_eq_rpow hθ hθ3 hb₀ hlam₀ ht]
  have h3θ : 0 < 3 - θ := sub_pos.mpr hθ3; have hTt : 0 < T - t := sub_pos.mpr ht
  exact mul_pos hlam₀ (Real.rpow_pos_of_pos (by positivity) _)
/-- Exact physical-time rescaling law $ds / dt = 1 / \lambda(t)^3$ on $t < T$. -/
theorem hasDerivAt_physModRescaledTime {θ b₀ lam₀ T t : ℝ}
    (hθ : 0 < θ) (hθ3 : θ < 3) (hb₀ : 0 < b₀) (hlam₀ : 0 < lam₀) (ht : t < T) :
    HasDerivAt (physModRescaledTime θ b₀ lam₀ T) (1 / (physModLam θ b₀ lam₀ T t) ^ 3) t := by
  have h3θ : 0 < 3 - θ := sub_pos.mpr hθ3; have hTt : 0 < T - t := sub_pos.mpr ht
  set K := (3 - θ) * b₀ / lam₀ ^ 3; have hK : 0 < K := by positivity
  have hKTt : 0 < K * (T - t) := mul_pos hK hTt
  have hlin : HasDerivAt (fun τ : ℝ ↦ K * (T - τ)) (-K) t := by
    simpa using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul K
  have hpow3 : (lam₀ * (K * (T - t)) ^ (1 / (3 - θ))) ^ 3 =
      lam₀ ^ 3 * (K * (T - t)) ^ (3 / (3 - θ)) := by
    rw [mul_pow, ← Real.rpow_natCast ((K * (T - t)) ^ _) 3, ← Real.rpow_mul hKTt.le]; congr 2; ring
  have hpow_ne : (K * (T - t)) ^ (3 / (3 - θ)) ≠ 0 := (Real.rpow_pos_of_pos hKTt _).ne'
  have hrpow : HasDerivAt (fun τ : ℝ ↦ ((K * (T - τ)) ^ (-θ / (3 - θ)) - 1) / (θ * b₀))
      (1 / (physModLam θ b₀ lam₀ T t) ^ 3) t :=
    (((hlin.rpow_const (p := -θ / (3 - θ)) (Or.inl hKTt.ne')).sub_const 1).div_const
      (θ * b₀)).congr_deriv (by
        rw [physModLam_eq_rpow hθ hθ3 hb₀ hlam₀ ht, blowUpRateExp_def,
          show -θ / (3 - θ) - 1 = -(3 / (3 - θ)) by field_simp [h3θ.ne']; ring,
          Real.rpow_neg hKTt.le, hpow3]
        simp only [K]; field_simp [hθ.ne', h3θ.ne', hb₀.ne', hlam₀.ne', hpow_ne])
  exact (funext fun τ ↦ physModRescaledTime_apply θ b₀ lam₀ T τ) ▸ hrpow
/-- As $t \to T^-$, `physModRescaledTime θ b₀ lam₀ T t` diverges to $+\infty$. -/
theorem tendsto_physModRescaledTime_nhdsLT {θ b₀ lam₀ T : ℝ}
    (hθ : 0 < θ) (hθ3 : θ < 3) (hb₀ : 0 < b₀) (hlam₀ : 0 < lam₀) :
    Tendsto (physModRescaledTime θ b₀ lam₀ T) (𝓝[<] T) atTop := by
  have h3θ : 0 < 3 - θ := sub_pos.mpr hθ3
  set K := (3 - θ) * b₀ / lam₀ ^ 3; have hK : 0 < K := by positivity
  have hsub : Tendsto (fun t : ℝ ↦ K * (T - t)) (𝓝[<] T) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(show K * (T - T) = 0 by ring) ▸ ((((continuous_const (y := T)).sub continuous_id).const_mul
        K).tendsto T).mono_left nhdsWithin_le_nhds,
     by filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hK (sub_pos.mpr (mem_Iio.mp ht))⟩
  have hrpow : Tendsto (fun u : ℝ ↦ u ^ (-θ / (3 - θ))) (𝓝[>] 0) atTop := by
    refine Tendsto.congr' ?_ ((tendsto_rpow_atTop (div_pos hθ h3θ)).comp tendsto_inv_nhdsGT_zero)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
    rw [Function.comp_apply, Real.inv_rpow hu0, ← Real.rpow_neg hu0, neg_div]
  rw [show physModRescaledTime θ b₀ lam₀ T =
    fun t ↦ (θ * b₀)⁻¹ * ((K * (T - t)) ^ (-θ / (3 - θ)) + (-1)) from
    funext fun t ↦ by rw [physModRescaledTime_apply, div_eq_inv_mul, sub_eq_add_neg]]
  exact ((hrpow.comp hsub).atTop_add tendsto_const_nhds).const_mul_atTop
    (inv_pos.mpr (mul_pos hθ hb₀))
/-- As $t \to T^-$, `physModLam θ b₀ lam₀ T t` converges to $0$. -/
theorem tendsto_physModLam_nhdsLT {θ b₀ lam₀ T : ℝ}
    (hθ : 0 < θ) (hθ3 : θ < 3) (hb₀ : 0 < b₀) (hlam₀ : 0 < lam₀) :
    Tendsto (physModLam θ b₀ lam₀ T) (𝓝[<] T) (𝓝 0) :=
  (tendsto_modParamLam_atTop hθ hb₀ lam₀).comp (tendsto_physModRescaledTime_nhdsLT hθ hθ3 hb₀ hlam₀)

/-! ### 5. Exact Norm Scaling of Rescaled Schwartz Profiles -/

/-- Squared $L^2$ integrability of the gradient of a rescaled Schwartz profile on $\mathbb{R}^d$. -/
theorem integrable_norm_gradient_rescaledSchwartz_sq {d : ℕ} (Φ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖∇ (fun z ↦ lam ^ (-(d : ℝ) / 2) * Φ (lam⁻¹ • (z - x₀))) x‖ ^ 2) volume := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 lam⁻¹ (inv_ne_zero hlam.ne'))
  let Ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) := (lam ^ (-(d : ℝ) / 2)) •
    SchwartzMap.compSubConstCLM ℝ x₀ (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e Φ)
  have hΨ_eq : (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun z ↦ lam ^ (-(d : ℝ) / 2) * Φ (lam⁻¹ • (z - x₀)) := rfl
  rw [show (fun x ↦ ‖∇ (fun z ↦ lam ^ (-(d : ℝ) / 2) * Φ (lam⁻¹ • (z - x₀))) x‖ ^ 2) =
    fun x ↦ ‖SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin d)) ℝ Ψ x‖ ^ 2 from funext fun x ↦ by
      rw [← hΨ_eq, TauCeti.norm_gradient_eq_norm_fderiv, SchwartzMap.fderivCLM_apply]]
  simpa using (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin d)) ℝ Ψ)
    |>.integrable_norm_pow_mul_norm_sq (μ := volume) 0
/-- Exact $L^2$ gradient norm scaling $\|\nabla u\|_{L^2} = \lambda^{-1} \|\nabla \Phi\|_{L^2}$. -/
theorem sqrt_integral_norm_gradient_rescaledSchwartz_sq {d : ℕ}
    (Φ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    √(∫ x : EuclideanSpace ℝ (Fin d),
        ‖∇ (fun z ↦ lam ^ (-(d : ℝ) / 2) * Φ (lam⁻¹ • (z - x₀))) x‖ ^ 2) =
      lam⁻¹ * √(∫ y : EuclideanSpace ℝ (Fin d), ‖∇ (Φ : EuclideanSpace ℝ (Fin d) → ℝ) y‖ ^ 2) := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖∇ (fun z ↦ lam ^ (-(d : ℝ) / 2) * Φ (lam⁻¹ • (z - x₀))) x‖ ^ 2 =
        (lam ^ (-(d : ℝ) / 2) * lam⁻¹) ^ 2 *
          ‖∇ (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (lam⁻¹ • (x - x₀))‖ ^ 2 := fun x ↦ by
    have hf : HasFDerivAt (fun z ↦ lam ^ (-(d : ℝ) / 2) * Φ (lam⁻¹ • (z - x₀)))
        ((lam ^ (-(d : ℝ) / 2) * lam⁻¹) •
          fderiv ℝ (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (lam⁻¹ • (x - x₀))) x :=
      (((Φ.hasFDerivAt (lam⁻¹ • (x - x₀))).comp x
        (((hasFDerivAt_id x).sub_const x₀).const_smul lam⁻¹)).const_mul
        (lam ^ (-(d : ℝ) / 2))).congr_fderiv (by ext v; simp [smul_eq_mul, mul_assoc])
    rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv, hf.fderiv,
      norm_smul, mul_pow,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hlam.le _) (inv_nonneg.mpr hlam.le))]
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub_right_eq_self
      (fun z ↦ ‖∇ (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (lam⁻¹ • z)‖ ^ 2) x₀,
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun y ↦ ‖∇ (Φ : EuclideanSpace ℝ (Fin d) → ℝ) y‖ ^ 2) hlam.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  have hrpow : (lam ^ (-(d : ℝ) / 2)) ^ 2 * lam ^ d = 1 := by
    rw [← Real.rpow_natCast (lam ^ _) 2, ← Real.rpow_mul hlam.le, ← Real.rpow_natCast lam d,
      ← Real.rpow_add hlam, show -(d : ℝ) / 2 * ((2 : ℕ) : ℝ) + (d : ℝ) = 0 by push_cast; ring,
      Real.rpow_zero]
  rw [show (lam ^ (-(d : ℝ) / 2) * lam⁻¹) ^ 2 * lam ^ d = (lam⁻¹) ^ 2 by
    calc (lam ^ (-(d : ℝ) / 2) * lam⁻¹) ^ 2 * lam ^ d =
        ((lam ^ (-(d : ℝ) / 2)) ^ 2 * lam ^ d) * (lam⁻¹) ^ 2 := by ring
      _ = (lam⁻¹) ^ 2 := by rw [hrpow, one_mul],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hlam.le)]
/-- **Physical-time $(T - t)^{-\beta(\theta)}$ blow-up law for the $L^2$ gradient norm**. -/
theorem sqrt_integral_norm_gradient_physModLam_sq {d : ℕ} (Φ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {θ b₀ lam₀ T t : ℝ} (hθ : 0 < θ) (hθ3 : θ < 3) (hb₀ : 0 < b₀) (hlam₀ : 0 < lam₀) (ht : t < T)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let lam := physModLam θ b₀ lam₀ T t
    √(∫ x : EuclideanSpace ℝ (Fin d),
        ‖∇ (fun z ↦ lam ^ (-(d : ℝ) / 2) * Φ (lam⁻¹ • (z - x₀))) x‖ ^ 2) =
      (lam₀⁻¹ * ((3 - θ) * b₀ / lam₀ ^ 3) ^ (-blowUpRateExp θ) *
          √(∫ y : EuclideanSpace ℝ (Fin d), ‖∇ (Φ : EuclideanSpace ℝ (Fin d) → ℝ) y‖ ^ 2)) *
        (T - t) ^ (-blowUpRateExp θ) := by
  intro lam
  rw [sqrt_integral_norm_gradient_rescaledSchwartz_sq Φ (physModLam_pos hθ hθ3 hb₀ hlam₀ ht) x₀]
  have h3θ : 0 < 3 - θ := sub_pos.mpr hθ3; have hTt : 0 < T - t := sub_pos.mpr ht
  set K := (3 - θ) * b₀ / lam₀ ^ 3; have hK : 0 < K := by positivity
  rw [show lam⁻¹ = lam₀⁻¹ * K ^ (-blowUpRateExp θ) * (T - t) ^ (-blowUpRateExp θ) by
    dsimp [lam]; rw [physModLam_eq_rpow hθ hθ3 hb₀ hlam₀ ht, mul_inv,
      Real.mul_rpow hK.le hTt.le, mul_inv, ← Real.rpow_neg hK.le, ← Real.rpow_neg hTt.le]
    ring]; ring
private lemma bddAbove_range_norm_rescaledSchwartz {d : ℕ} (Φ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖lam ^ (-(d : ℝ) / 2) * Φ (lam⁻¹ • (x - x₀))‖) := by
  refine ⟨‖lam ^ (-(d : ℝ) / 2)‖ * SchwartzMap.seminorm ℝ 0 0 Φ, ?_⟩
  rintro _ ⟨x, rfl⟩; dsimp only; rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (Φ.norm_le_seminorm ℝ _) (norm_nonneg _)
/-- Supremum norm scaling of a critically rescaled Schwartz profile on $\mathbb{R}^d$. -/
theorem sSup_range_norm_rescaledSchwartz {d : ℕ} (Φ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin d)) :
    sSup (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖lam ^ (-(d : ℝ) / 2) * Φ (lam⁻¹ • (x - x₀))‖) =
      lam ^ (-(d : ℝ) / 2) * sSup (Set.range fun y : EuclideanSpace ℝ (Fin d) ↦ ‖Φ y‖) := by
  set r := lam ^ (-(d : ℝ) / 2); have hr : 0 < r := Real.rpow_pos_of_pos hlam _
  have hA := bddAbove_range_norm_rescaledSchwartz Φ lam x₀
  have hB : BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin d) ↦ ‖Φ y‖) :=
    ⟨SchwartzMap.seminorm ℝ 0 0 Φ, by rintro _ ⟨y, rfl⟩; exact Φ.norm_le_seminorm ℝ y⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨x, rfl⟩; dsimp only; rw [norm_mul, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left (le_csSup hB ⟨lam⁻¹ • (x - x₀), rfl⟩) hr.le
  · rw [← le_div_iff₀' hr]; refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩; dsimp only; rw [le_div_iff₀' hr]
    have hy : lam⁻¹ • (lam • y + x₀ - x₀) = y := by simp [smul_smul, inv_mul_cancel₀ hlam.ne']
    rw [show r * ‖Φ y‖ = ‖r * Φ (lam⁻¹ • (lam • y + x₀ - x₀))‖ by
      rw [hy, norm_mul, Real.norm_of_nonneg hr.le]]
    exact le_csSup hA ⟨lam • y + x₀, rfl⟩
/-- **Physical-time $(T - t)^{-(d / 2)\,\beta(\theta)}$ blow-up law for the supremum norm**. -/
theorem sSup_range_norm_physModLam {d : ℕ} (Φ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {θ b₀ lam₀ T t : ℝ} (hθ : 0 < θ) (hθ3 : θ < 3) (hb₀ : 0 < b₀) (hlam₀ : 0 < lam₀) (ht : t < T)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let lam := physModLam θ b₀ lam₀ T t
    sSup (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖lam ^ (-(d : ℝ) / 2) * Φ (lam⁻¹ • (x - x₀))‖) =
      (lam₀ ^ (-(d : ℝ) / 2) * ((3 - θ) * b₀ / lam₀ ^ 3) ^ (-((d : ℝ) / 2) * blowUpRateExp θ) *
          sSup (Set.range fun y : EuclideanSpace ℝ (Fin d) ↦ ‖Φ y‖)) *
        (T - t) ^ (-((d : ℝ) / 2) * blowUpRateExp θ) := by
  intro lam
  rw [sSup_range_norm_rescaledSchwartz Φ (physModLam_pos hθ hθ3 hb₀ hlam₀ ht) x₀]
  have h3θ : 0 < 3 - θ := sub_pos.mpr hθ3; have hTt : 0 < T - t := sub_pos.mpr ht
  set K := (3 - θ) * b₀ / lam₀ ^ 3; have hK : 0 < K := by positivity
  rw [show lam ^ (-(d : ℝ) / 2) = lam₀ ^ (-(d : ℝ) / 2) *
      K ^ (-((d : ℝ) / 2) * blowUpRateExp θ) * (T - t) ^ (-((d : ℝ) / 2) * blowUpRateExp θ) by
    dsimp [lam]; rw [physModLam_eq_rpow hθ hθ3 hb₀ hlam₀ ht,
      Real.mul_rpow hlam₀.le (Real.rpow_nonneg (mul_nonneg hK.le hTt.le) _),
      ← Real.rpow_mul (mul_nonneg hK.le hTt.le), Real.mul_rpow hK.le hTt.le,
      show blowUpRateExp θ * (-(d : ℝ) / 2) = -((d : ℝ) / 2) * blowUpRateExp θ by ring,
      mul_assoc]]; ring
/-- **Three-dimensional $(T - t)^{-(3 / 2)\,\beta(\theta)}$ blow-up law for the supremum norm**. -/
theorem sSup_range_norm_physModLam_three (Φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    {θ b₀ lam₀ T t : ℝ} (hθ : 0 < θ) (hθ3 : θ < 3) (hb₀ : 0 < b₀) (hlam₀ : 0 < lam₀) (ht : t < T)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    let lam := physModLam θ b₀ lam₀ T t
    sSup (Set.range fun x : EuclideanSpace ℝ (Fin 3) ↦
        ‖lam ^ (-(3 / 2 : ℝ)) * Φ (lam⁻¹ • (x - x₀))‖) =
      (lam₀ ^ (-(3 / 2 : ℝ)) * ((3 - θ) * b₀ / lam₀ ^ 3) ^ (-(3 / 2 : ℝ) * blowUpRateExp θ) *
          sSup (Set.range fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖Φ y‖)) *
        (T - t) ^ (-(3 / 2 : ℝ) * blowUpRateExp θ) := by
  have h := sSup_range_norm_physModLam (d := 3) Φ hθ hθ3 hb₀ hlam₀ ht x₀; dsimp only at h ⊢
  rw [show -((3 : ℕ) : ℝ) / 2 = -(3 / 2 : ℝ) by norm_num,
    show -(((3 : ℕ) : ℝ) / 2) = -(3 / 2 : ℝ) by norm_num] at h; exact h
end Papers.arxiv_2608_15086
