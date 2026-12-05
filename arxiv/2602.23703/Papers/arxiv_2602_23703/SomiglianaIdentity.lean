module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyu Wu, Jun Liu, Wei Wang, "A Boundary
   Integral-based Neural Operator for Mesh Deformation", arXiv:2602.23703,
   https://arxiv.org/abs/2602.23703. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhengyu Wu, Jun Liu, and Wei Wang,
"A Boundary Integral-based Neural Operator for Mesh Deformation", arXiv:2602.23703 (v1),
https://arxiv.org/abs/2602.23703. Original paper copyright (c) 2026 Zhengyu Wu, Jun Liu,
and Wei Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2602_23703/README.md.
-/

public import Papers.arxiv_2602_23703.KelvinFundamental
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.Curve.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Green.FiniteSum
import TauCeti.Analysis.Green.Jordan
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.Topology.JordanCurve.Path

/-!
# Somigliana's Boundary Integral Identity and Punctured Betti Reciprocity

Intrinsic outward unit normal along simple closed AC Jordan curves, exact small-circle Kelvin
traction integral $\int_0^{2\pi} \varepsilon T^*(\mathbf{x}, \mathbf{x} + \varepsilon
\mathbf{e}(\theta); \mathbf{e}(\theta))\,d\theta = -I_2$, punctured and unpunctured Jordan-domain
Betti reciprocity, and unconditional proof of Somigliana's boundary integral identity (Section 3,
Eq. (4)) on bounded Jordan interiors and Euclidean balls (`arXiv:2602.23703v1`).

## Main declarations

* `Papers.arxiv_2602_23703.planarUnitCircle`,
  `Papers.arxiv_2602_23703.toLp_mulVec_apply`,
  `Papers.arxiv_2602_23703.jordanOutwardUnitNormal`,
  `Papers.arxiv_2602_23703.jordanOutwardUnitNormal_circleMap`,
  `Papers.arxiv_2602_23703.integral_circle_kelvinTractionKernel`.
* `Papers.arxiv_2602_23703.planar_green_ac_flux_punctured_jordan`,
  `Papers.arxiv_2602_23703.planar_betti_boundary_reciprocity_jordan`.
* `Papers.arxiv_2602_23703.somigliana_identity_jordan`,
  `Papers.arxiv_2602_23703.somigliana_identity_ball`.

## Source correspondence

* Section 3 (Eq. (4), lines 133–156) of `arXiv:2602.23703v1`:
  `somigliana_identity_jordan`, `somigliana_identity_ball`,
  `integral_circle_kelvinTractionKernel`, `planar_betti_boundary_reciprocity_jordan`.

## Formalization Notes

* Section 3, Eqs. (4) and (6) (`templateArxiv.tex:138,143,152,163`): Eq. (6) indexes
  $T^*_{il}(\mathbf{x}, \mathbf{y})$ with field-response direction $i$ first and source-force
  direction $l$ second (line 143), whereas Somigliana's identity contracts the field displacement
  $u_i(\mathbf{y})$ to yield $u_l(\mathbf{x})$ (line 163), i.e.
  $(T^*(\mathbf{x}, \mathbf{y})^T u(\mathbf{y}))_l = \sum_i T^*_{il}(\mathbf{x}, \mathbf{y})
  u_i(\mathbf{y})$. See `SomiglianaGreen.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_23703

open Bornology Filter Matrix MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Outward Normal, Circle Traction Integral, and Betti Reciprocity -/

/-- Unit circle vector $\mathbf{e}(\theta) = (\cos\theta, \sin\theta) \in \mathbb{R}^2$. -/
def planarUnitCircle (θ : ℝ) : ℝ² := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
/-- Unfolds `planarUnitCircle`. -/
theorem planarUnitCircle_def (θ : ℝ) :
    planarUnitCircle θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl
@[simp, grind =] theorem planarUnitCircle_zero_apply (θ : ℝ) :
    planarUnitCircle θ 0 = Real.cos θ := by rfl
@[simp, grind =] theorem planarUnitCircle_one_apply (θ : ℝ) :
    planarUnitCircle θ 1 = Real.sin θ := by rfl
@[simp] theorem norm_planarUnitCircle (θ : ℝ) : ‖planarUnitCircle θ‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [planarUnitCircle_zero_apply, planarUnitCircle_one_apply, Real.norm_eq_abs, sq_abs]
  linarith [Real.cos_sq_add_sin_sq θ]

/-- Continuity of `planarUnitCircle`. -/
theorem continuous_planarUnitCircle : Continuous planarUnitCircle := by
  have h : planarUnitCircle = fun θ ↦
      Real.cos θ • planarRealBasis 0 + Real.sin θ • planarRealBasis 1 := by
    ext θ i; fin_cases i <;> simp
  rw [h]; fun_prop

/-- Euclidean image of `circleMap (planarComplexEquiv x) ε θ`. -/
theorem planarComplexEquiv_symm_circleMap (x : ℝ²) (ε θ : ℝ) :
    planarComplexEquiv.symm (circleMap (planarComplexEquiv x) ε θ) =
      x + ε • planarUnitCircle θ := by
  ext i; fin_cases i <;>
    simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Imaginary and real parts of `deriv (circleMap c ε) θ`. -/
theorem deriv_circleMap_im_re (c : ℂ) (ε θ : ℝ) :
    (deriv (circleMap c ε) θ).im = ε * Real.cos θ ∧
      (deriv (circleMap c ε) θ).re = -(ε * Real.sin θ) := by
  rw [deriv_circleMap]
  simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Intrinsic outward unit normal along a closed AC curve `γ : ℝ → ℂ` on `[a, b]`, oriented via
`TauCeti.Contour.jordanSign γ a b` (and equal to `0` where `deriv γ t = 0`). -/
def jordanOutwardUnitNormal (γ : ℝ → ℂ) (a b t : ℝ) : ℝ² :=
  (‖deriv γ t‖⁻¹ * (TauCeti.Contour.jordanSign γ a b : ℝ)) •
    WithLp.toLp 2 ![(deriv γ t).im, -(deriv γ t).re]
/-- Unfolds `jordanOutwardUnitNormal`. -/
theorem jordanOutwardUnitNormal_def (γ : ℝ → ℂ) (a b t : ℝ) :
    jordanOutwardUnitNormal γ a b t =
      (‖deriv γ t‖⁻¹ * (TauCeti.Contour.jordanSign γ a b : ℝ)) •
        WithLp.toLp 2 ![(deriv γ t).im, -(deriv γ t).re] := by rfl
@[simp, grind =] theorem jordanOutwardUnitNormal_zero_apply (γ : ℝ → ℂ) (a b t : ℝ) :
    jordanOutwardUnitNormal γ a b t 0 =
      ‖deriv γ t‖⁻¹ * (TauCeti.Contour.jordanSign γ a b : ℝ) * (deriv γ t).im := by
  simp [jordanOutwardUnitNormal, mul_assoc]
@[simp, grind =] theorem jordanOutwardUnitNormal_one_apply (γ : ℝ → ℂ) (a b t : ℝ) :
    jordanOutwardUnitNormal γ a b t 1 =
      -(‖deriv γ t‖⁻¹ * (TauCeti.Contour.jordanSign γ a b : ℝ) * (deriv γ t).re) := by
  simp [jordanOutwardUnitNormal, mul_assoc]

/-- Unnormalized outward normal vector weighted by curve speed along `γ`. -/
def jordanFluxNormal (γ : ℝ → ℂ) (a b t : ℝ) : ℝ² :=
  (TauCeti.Contour.jordanSign γ a b : ℝ) • WithLp.toLp 2 ![(deriv γ t).im, -(deriv γ t).re]
/-- Unfolds `jordanFluxNormal`. -/
theorem jordanFluxNormal_def (γ : ℝ → ℂ) (a b t : ℝ) :
    jordanFluxNormal γ a b t =
      (TauCeti.Contour.jordanSign γ a b : ℝ) •
        WithLp.toLp 2 ![(deriv γ t).im, -(deriv γ t).re] := by rfl

/-- Speed of `planarComplexEquiv.symm ∘ γ` equals `‖deriv γ t‖` at every `t : ℝ`. -/
theorem norm_deriv_planarComplexEquiv_symm_comp (γ : ℝ → ℂ) (t : ℝ) :
    ‖deriv (fun s ↦ planarComplexEquiv.symm (γ s)) t‖ = ‖deriv γ t‖ := by
  have hd_eq : deriv (fun s ↦ planarComplexEquiv.symm (γ s)) t =
      planarComplexEquiv.symm (deriv γ t) := by
    by_cases hd : DifferentiableAt ℝ γ t
    · exact (planarComplexEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        hd.hasDerivAt).deriv
    · have hnd : ¬DifferentiableAt ℝ (fun s ↦ planarComplexEquiv.symm (γ s)) t := fun h ↦
        hd (by
          simpa [Function.comp_def] using
            planarComplexEquiv.toContinuousLinearMap.differentiableAt.comp t h)
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, map_zero]
  rw [hd_eq, planarComplexEquiv.symm.norm_map]

/-- Multiplying `jordanOutwardUnitNormal` by `‖deriv (planarComplexEquiv.symm ∘ γ) t‖` recovers
`jordanFluxNormal` unconditionally at every `t : ℝ`. -/
theorem norm_deriv_smul_jordanOutwardUnitNormal (γ : ℝ → ℂ) (a b t : ℝ) :
    ‖deriv (fun s ↦ planarComplexEquiv.symm (γ s)) t‖ • jordanOutwardUnitNormal γ a b t =
      jordanFluxNormal γ a b t := by
  rw [norm_deriv_planarComplexEquiv_symm_comp, jordanOutwardUnitNormal_def, jordanFluxNormal_def,
    smul_smul]
  by_cases h0 : deriv γ t = 0
  · ext i; fin_cases i <;> simp [h0]
  · have hn : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

private lemma jordanSign_circleMap_pos (c : ℂ) {R : ℝ} (hR : 0 < R) :
    TauCeti.Contour.jordanSign (circleMap c R) 0 (2 * Real.pi) = 1 := by
  let γ := circleMap c R
  have hac := TauCeti.absolutelyContinuousOnInterval_circleMap c R 0 (2 * Real.pi)
  have hcl : γ 0 = γ (2 * Real.pi) := by simpa [γ] using (periodic_circleMap c R 0).symm
  have hinj : InjOn γ (Ico 0 (2 * Real.pi)) := injOn_circleMap_of_abs_sub_le' hR.ne' (by simp)
  have hc_mem : c ∈ TauCeti.filledHull (γ '' uIcc 0 (2 * Real.pi)) \
      (γ '' uIcc 0 (2 * Real.pi)) := by
    rw [Complex.image_circleMap_uIcc, abs_of_pos hR, TauCeti.filledHull_sphere c hR.le]
    exact ⟨mem_closedBall_self hR.le, by simp [hR.ne]⟩
  have hw := hac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff Real.two_pi_pos hcl hinj hc_mem
  rw [TauCeti.Contour.windingNumber_circleMap_center_eq_one hR.ne'] at hw
  exact Int.cast_injective (α := ℂ) (by simpa using hw.symm)

/-- On `circleMap (planarComplexEquiv x₀) R` (`R > 0`), `jordanOutwardUnitNormal` is `e(θ)`. -/
theorem jordanOutwardUnitNormal_circleMap (x₀ : ℝ²) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    jordanOutwardUnitNormal (circleMap (planarComplexEquiv x₀) R) 0 (2 * Real.pi) θ =
      planarUnitCircle θ := by
  let c := planarComplexEquiv x₀
  have hsign := jordanSign_circleMap_pos c hR
  obtain ⟨him, hre⟩ := deriv_circleMap_im_re c R θ
  have hnorm : ‖deriv (circleMap c R) θ‖ = R := by
    rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hR]
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [jordanOutwardUnitNormal_zero_apply, planarUnitCircle_zero_apply, hsign, him, hnorm]
    push_cast; field_simp [hR.ne']
  · rw [jordanOutwardUnitNormal_one_apply, planarUnitCircle_one_apply, hsign, hre, hnorm]
    push_cast; field_simp [hR.ne']

/-- Linearity of `realBoundaryTraction` in the normal vector `n`. -/
theorem realBoundaryTraction_smul_normal (G ν s : ℝ) (n : ℝ²) (u : ℝ² → ℝ²) (y : ℝ²) :
    realBoundaryTraction G ν (s • n) u y = s • realBoundaryTraction G ν n u y := by
  ext i; simp [realBoundaryTraction_apply]; ring

/-- Linearity of `kelvinTractionKernel` in the normal vector `n`. -/
theorem kelvinTractionKernel_smul_normal (ν s : ℝ) (x y n : ℝ²) :
    kelvinTractionKernel ν x y (s • n) = s • kelvinTractionKernel ν x y n := by
  ext i l; simp [kelvinTractionKernel_apply]; ring

private lemma kelvinTractionKernel_circle_eq (ν : ℝ) (x : ℝ²) {ε : ℝ} (hε : 0 < ε) (θ : ℝ)
    (i l : Fin 2) :
    ε * kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) i l =
      -(1 / (4 * Real.pi * (1 - ν))) *
        ((1 - 2 * ν) * (if i = l then 1 else 0) +
          2 * planarUnitCircle θ i * planarUnitCircle θ l) := by
  have hsub : x + ε • planarUnitCircle θ - x = ε • planarUnitCircle θ := add_sub_cancel_left _ _
  have hnorm : ‖x + ε • planarUnitCircle θ - x‖ = ε := by
    rw [hsub, norm_smul, norm_planarUnitCircle, mul_one, Real.norm_of_nonneg hε.le]
  have hcoord (k : Fin 2) :
      (x + ε • planarUnitCircle θ) k - x k = ε * planarUnitCircle θ k := by
    simp [PiLp.add_apply, PiLp.smul_apply]
  have hdir (k : Fin 2) :
      ((x + ε • planarUnitCircle θ) k - x k) / ‖x + ε • planarUnitCircle θ - x‖ =
        planarUnitCircle θ k := by
    rw [hcoord k, hnorm, mul_div_cancel_left₀ _ hε.ne']
  have hdrdn : planarUnitCircle θ 0 * planarUnitCircle θ 0 +
      planarUnitCircle θ 1 * planarUnitCircle θ 1 = 1 := by
    simpa [sq] using Real.cos_sq_add_sin_sq θ
  rw [kelvinTractionKernel_apply, hdir 0, hdir 1, hdir i, hdir l, hnorm, hdrdn]
  field_simp [hε.ne']; ring

private lemma integral_cos_sq_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2) = Real.pi := by
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ t / 2 + Real.sin (2 * t) / 4) (Real.cos θ ^ 2) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4) (Real.cos (2 * θ) / 2) θ := by
      have hc : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
      convert hc.sin.div_const 4 using 1; ring
    convert h1.add h2 using 1
    rw [Real.cos_two_mul]; ring
  have hint : IntervalIntegrable (fun t ↦ Real.cos t ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hsin : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [Real.sin_two_mul, Real.sin_two_pi]; ring
  simp [hsin]

private lemma integral_sin_sq_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2) = Real.pi := by
  have hfun : (fun θ : ℝ ↦ Real.sin θ ^ 2) = fun θ ↦ 1 - Real.cos θ ^ 2 := by
    ext θ; linarith [Real.cos_sq_add_sin_sq θ]
  have hint : IntervalIntegrable (fun t ↦ Real.cos t ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, integral_cos_sq_two_pi]
  simp; ring

private lemma integral_cos_mul_sin_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ) = 0 := by
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ Real.sin t ^ 2 / 2) (Real.cos θ * Real.sin θ) θ := fun θ _ ↦ by
    convert ((Real.hasDerivAt_sin θ).pow 2).div_const 2 using 1; ring
  have hint : IntervalIntegrable (fun t ↦ Real.cos t * Real.sin t) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp

/-- **Exact Small-Circle Kelvin Traction Integral**: for any `1 - ν ≠ 0`, source point `x : ℝ²`,
and radius `ε > 0`, integrating `ε * T^*(x, x + ε e(θ); e(θ))` over `[0, 2π]` yields `-I₂`. -/
theorem integral_circle_kelvinTractionKernel {ν : ℝ} (h3 : 1 - ν ≠ 0) (x : ℝ²)
    {ε : ℝ} (hε : 0 < ε) :
    Matrix.of (fun i l ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ε * kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) i l) =
      -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  ext i l
  simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [funext fun θ ↦ kelvinTractionKernel_circle_eq ν x hε θ 0 0,
      intervalIntegral.integral_const_mul]
    simp only [↓reduceIte, mul_one, planarUnitCircle_zero_apply]
    have hf : (fun θ : ℝ ↦ 1 - 2 * ν + 2 * Real.cos θ * Real.cos θ) =
        fun θ ↦ (1 - 2 * ν) + 2 * Real.cos θ ^ 2 := by ext θ; ring
    have hint : IntervalIntegrable (fun θ ↦ 2 * Real.cos θ ^ 2) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
    rw [hf, intervalIntegral.integral_add intervalIntegrable_const hint,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_cos_sq_two_pi]
    simp only [sub_zero, smul_eq_mul]; field_simp [h3, hpi]; ring
  · rw [funext fun θ ↦ kelvinTractionKernel_circle_eq ν x hε θ 0 1,
      intervalIntegral.integral_const_mul]
    simp only [zero_ne_one, ↓reduceIte, mul_zero, zero_add,
      planarUnitCircle_zero_apply, planarUnitCircle_one_apply]
    have hf : (fun θ : ℝ ↦ 2 * Real.cos θ * Real.sin θ) =
        fun θ ↦ 2 * (Real.cos θ * Real.sin θ) := by ext θ; ring
    rw [hf, intervalIntegral.integral_const_mul, integral_cos_mul_sin_two_pi]; norm_num
  · rw [funext fun θ ↦ kelvinTractionKernel_circle_eq ν x hε θ 1 0,
      intervalIntegral.integral_const_mul]
    simp only [one_ne_zero, ↓reduceIte, mul_zero, zero_add,
      planarUnitCircle_zero_apply, planarUnitCircle_one_apply]
    have hf : (fun θ : ℝ ↦ 2 * Real.sin θ * Real.cos θ) =
        fun θ ↦ 2 * (Real.cos θ * Real.sin θ) := by ext θ; ring
    rw [hf, intervalIntegral.integral_const_mul, integral_cos_mul_sin_two_pi]; norm_num
  · rw [funext fun θ ↦ kelvinTractionKernel_circle_eq ν x hε θ 1 1,
      intervalIntegral.integral_const_mul]
    simp only [↓reduceIte, mul_one, planarUnitCircle_one_apply]
    have hf : (fun θ : ℝ ↦ 1 - 2 * ν + 2 * Real.sin θ * Real.sin θ) =
        fun θ ↦ (1 - 2 * ν) + 2 * Real.sin θ ^ 2 := by ext θ; ring
    have hint : IntervalIntegrable (fun θ ↦ 2 * Real.sin θ ^ 2) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
    rw [hf, intervalIntegral.integral_add intervalIntegrable_const hint,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_sin_sq_two_pi]
    simp only [sub_zero, smul_eq_mul]; field_simp [h3, hpi]; ring

/-- $C^1$ regularity of $\sigma(u) v$ on an open set `U` for $C^2$ fields `u, v`. -/
theorem contDiffOn_stressVecMul {E ν : ℝ} (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    {U : Set ℝ²} (hU : IsOpen U) {u v : ℝ² → ℝ²}
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    ContDiffOn ℝ 1
      (fun y ↦ realStressVecMul (realCauchyStress (shearModulus E ν) ν u y) (v y)) U := by
  let F : ℝ² → ℝ² := fun y ↦ realStressVecMul (realCauchyStress (shearModulus E ν) ν u y) (v y)
  have hv_c1 (j : Fin 2) : ContDiffOn ℝ 1 (fun y ↦ v y j) U :=
    (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).contDiff.comp_contDiffOn (hv.of_le (by norm_num))
  have hp_c1 (k j : Fin 2) : ContDiffOn ℝ 1 (planarRealPartial k (fun y ↦ u y j)) U := by
    rw [show planarRealPartial k (fun y ↦ u y j) =
        fun y ↦ fderiv ℝ (fun z ↦ u z j) y (planarRealBasis k) from
      funext fun y ↦ planarRealPartial_def k _ y]
    exact (ContinuousLinearMap.apply ℝ ℝ (planarRealBasis k)).contDiff.comp_contDiffOn
      (((EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).contDiff.comp_contDiffOn hu).fderiv_of_isOpen hU
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))
  have hs_c1 (m : Fin 3) : ContDiffOn ℝ 1 (fun y ↦ planeStrainVoigtStress E ν u y m) U := by
    have hm : (fun y ↦ planeStrainVoigtStress E ν u y m) = fun y ↦
        planeStrainConstitutiveMatrix E ν m 0 * planarRealPartial 0 (fun z ↦ u z 0) y +
        planeStrainConstitutiveMatrix E ν m 1 * planarRealPartial 1 (fun z ↦ u z 1) y +
        planeStrainConstitutiveMatrix E ν m 2 *
          (planarRealPartial 1 (fun z ↦ u z 0) y + planarRealPartial 0 (fun z ↦ u z 1) y) := by
      ext y; simp [planeStrainVoigtStress_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        add_assoc]
    rw [hm]; exact ((contDiffOn_const.mul (hp_c1 0 0)).add (contDiffOn_const.mul (hp_c1 1 1))).add
      (contDiffOn_const.mul ((hp_c1 1 0).add (hp_c1 0 1)))
  have hF0 : ContDiffOn ℝ 1 (fun y ↦ F y 0) U := by
    rw [show (fun y ↦ F y 0) = _ from stressVecMul_zero_eq h1 h2 u v]
    exact ((hs_c1 0).mul (hv_c1 0)).add ((hs_c1 2).mul (hv_c1 1))
  have hF1 : ContDiffOn ℝ 1 (fun y ↦ F y 1) U := by
    rw [show (fun y ↦ F y 1) = _ from stressVecMul_one_eq h1 h2 u v]
    exact ((hs_c1 2).mul (hv_c1 0)).add ((hs_c1 1).mul (hv_c1 1))
  change ContDiffOn ℝ 1 F U
  rw [show F = fun y ↦ F y 0 • planarRealBasis 0 + F y 1 • planarRealBasis 1 from
    funext fun y ↦ eq_planarRealBasis_sum (F y)]
  exact (hF0.smul contDiffOn_const).add (hF1.smul contDiffOn_const)

/-- $C^1$ regularity of Cauchy stress components of a $C^2$ displacement field on open `U`. -/
theorem contDiffOn_realCauchyStress_entry (E : ℝ) {ν : ℝ} (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    {U : Set ℝ²} (hU : IsOpen U) {u : ℝ² → ℝ²} (hu : ContDiffOn ℝ 2 u U) (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun y ↦ realCauchyStress (shearModulus E ν) ν u y i j) U := by
  have h := contDiffOn_stressVecMul (E := E) h1 h2 hU hu
    (contDiff_const (c := planarRealBasis j)).contDiffOn
  have heq : (fun y ↦ realCauchyStress (shearModulus E ν) ν u y i j) =
      fun y ↦ realStressVecMul (realCauchyStress (shearModulus E ν) ν u y)
        (planarRealBasis j) i := by
    ext y; fin_cases j <;> simp [realStressVecMul_apply, planarRealBasis_apply]
  rw [heq]
  exact (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.comp_contDiffOn h

/-- **Punctured Jordan-Domain Flux Identity**: for a simple closed AC curve `γ`, an interior point
`x ∈ planarJordanInterior γ a b`, radius `ε > 0` with `closedBall x ε ⊆ planarJordanInterior γ a b`,
and a $C^1$ divergence-free vector field `F` on `U \ {x}` (`U ⊇ closure D`), the outer flux of `F`
equals its flux across the small circle `circleMap (planarComplexEquiv x) ε`. -/
theorem planar_green_ac_flux_punctured_jordan {γ : ℝ → ℂ} {a b ε : ℝ} {U : Set ℝ²}
    {F : ℝ² → ℝ²} {x : ℝ²} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) (hU : IsOpen U)
    (hsub : closure (planarJordanInterior γ a b) ⊆ U) (hx : x ∈ planarJordanInterior γ a b)
    (hε : 0 < ε) (hball : closedBall x ε ⊆ planarJordanInterior γ a b)
    (hF : ContDiffOn ℝ 1 F (U \ {x}))
    (hdiv : ∀ y ∈ planarJordanInterior γ a b, y ≠ x → planarRealVecDiv F y = 0) :
    (TauCeti.Contour.jordanSign γ a b : ℝ) *
        (∫ t in a..b,
          F (planarComplexEquiv.symm (γ t)) 0 * (deriv γ t).im -
            F (planarComplexEquiv.symm (γ t)) 1 * (deriv γ t).re) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ε * (F (x + ε • planarUnitCircle θ) 0 * Real.cos θ +
          F (x + ε • planarUnitCircle θ) 1 * Real.sin θ) := by
  let z₀ : ℂ := planarComplexEquiv x
  have hxz₀ : z₀ ∈ TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b) := by
    simpa [z₀, planarJordanInterior_def] using hx
  let c_ε : ℝ → ℂ := circleMap z₀ ε
  let σ : ℤ := TauCeti.Contour.jordanSign γ a b
  have hσ_sq_c : (σ : ℂ) * (σ : ℂ) = 1 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hs | hs <;> simp [σ, hs]
  have hσ_sq_r : (σ : ℝ) * (σ : ℝ) = 1 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hs | hs <;> simp [σ, hs]
  let U' : Set ℝ² := U \ {x}
  have hU' : IsOpen U' := hU.sdiff isClosed_singleton
  let Uℂ' : Set ℂ := planarComplexEquiv.symm ⁻¹' U'
  have hUℂ' : IsOpen Uℂ' := hU'.preimage planarComplexEquiv.symm.continuous
  obtain ⟨_, hcl⟩ := frontier_and_closure_planarJordanInterior hab hγ hclosed hinj
  have hreg : TauCeti.filledHull (γ '' uIcc a b) ⊆ planarComplexEquiv.symm ⁻¹' U :=
    fun z hz ↦ hsub (by rw [hcl]; simpa using hz)
  have hc_ac := TauCeti.absolutelyContinuousOnInterval_circleMap z₀ ε 0 (2 * Real.pi)
  have hc_cl : c_ε 0 = c_ε (2 * Real.pi) := by simpa [c_ε] using (periodic_circleMap z₀ ε 0).symm
  let γ_fam : Bool → ℝ → ℂ := fun b_idx ↦ cond b_idx c_ε γ
  let a_fam : Bool → ℝ := fun b_idx ↦ cond b_idx 0 a
  let b_fam : Bool → ℝ := fun b_idx ↦ cond b_idx (2 * Real.pi) b
  let w_fam : Bool → ℤ := fun b_idx ↦ cond b_idx (-1) σ
  have htrace : ∀ i ∈ (Finset.univ : Finset Bool),
      γ_fam i '' uIcc (a_fam i) (b_fam i) ⊆ Uℂ' := by
    intro i _ z hz
    cases i
    · change z ∈ γ '' uIcc a b at hz
      have hzU : planarComplexEquiv.symm z ∈ U := hreg (TauCeti.subset_filledHull hz)
      have hzx : planarComplexEquiv.symm z ≠ x := fun heq ↦ by
        have hz_eq : z = z₀ := by simpa [z₀] using congr_arg planarComplexEquiv heq
        exact hxz₀.2 (hz_eq ▸ hz)
      exact ⟨hzU, hzx⟩
    · change z ∈ circleMap z₀ ε '' uIcc 0 (2 * Real.pi) at hz
      rw [Complex.image_circleMap_uIcc, abs_of_pos hε] at hz
      have hdist : dist (planarComplexEquiv.symm z) x = ε := by
        rw [dist_eq_norm, ← planarComplexEquiv.norm_map, map_sub,
          planarComplexEquiv.apply_symm_apply]
        simpa [dist_eq_norm, z₀] using mem_sphere.mp hz
      have hinD : planarComplexEquiv.symm z ∈ planarJordanInterior γ a b :=
        hball (mem_closedBall.mpr hdist.le)
      have hzx : planarComplexEquiv.symm z ≠ x := fun heq ↦ by
        rw [heq, dist_self] at hdist; linarith
      exact ⟨hsub (subset_closure hinD), hzx⟩
  have hindex : ∀ z ∉ Uℂ',
      ∑ i ∈ (Finset.univ : Finset Bool),
        (w_fam i : ℂ) * TauCeti.Contour.windingNumber (γ_fam i) (a_fam i) (b_fam i) z = 0 := by
    intro z hz
    rw [Fintype.sum_bool]
    dsimp only [w_fam, γ_fam, a_fam, b_fam, cond]
    by_cases hzz₀ : z = z₀
    · rw [hzz₀, TauCeti.Contour.windingNumber_circleMap_center_eq_one hε.ne',
        hγ.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hab hclosed hinj hxz₀]
      change ((-1 : ℤ) : ℂ) * 1 + (σ : ℂ) * (σ : ℂ) = 0
      rw [hσ_sq_c]; norm_num
    · have hzU : planarComplexEquiv.symm z ∉ U := fun hmem ↦ hz ⟨hmem, fun heq ↦ hzz₀ (by
        simpa [z₀] using congr_arg planarComplexEquiv heq)⟩
      have hnot_hull : z ∉ TauCeti.filledHull (γ '' uIcc a b) := fun hh ↦ hzU (hreg hh)
      have hw0 := hγ.windingNumber_eq_zero_of_notMem_filledHull hclosed hnot_hull
      have hdist_gt : ε < dist z z₀ := by
        by_contra hle; push Not at hle
        have hin_cb : planarComplexEquiv.symm z ∈ closedBall x ε := by
          rw [mem_closedBall, dist_eq_norm, ← planarComplexEquiv.norm_map, map_sub,
            planarComplexEquiv.apply_symm_apply]
          simpa [dist_eq_norm, z₀] using hle
        exact hzU (hsub (subset_closure (hball hin_cb)))
      have hwc0 := TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist hε.le hdist_gt
      rw [hwc0, hw0]; simp
  let P : ℂ → ℝ := fun z ↦ -F (planarComplexEquiv.symm z) 1
  let Q : ℂ → ℝ := fun z ↦ F (planarComplexEquiv.symm z) 0
  have hP : ContDiffOn ℝ 1 P Uℂ' :=
    (((EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ).contDiff.comp_contDiffOn hF).comp
      planarComplexEquiv.symm.contDiff.contDiffOn (fun _ hz ↦ hz)).neg
  have hQ : ContDiffOn ℝ 1 Q Uℂ' :=
    ((EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ).contDiff.comp_contDiffOn hF).comp
      planarComplexEquiv.symm.contDiff.contDiffOn (fun _ hz ↦ hz)
  obtain ⟨_, _, heq⟩ := TauCeti.Green.green_ac_winding_sum (s := (Finset.univ : Finset Bool))
    (γ := γ_fam) (a := a_fam) (b := b_fam) (w := w_fam)
    (fun i _ ↦ by cases i <;> [exact hab; exact Real.two_pi_pos])
    (fun i _ ↦ by cases i <;> [exact hγ; exact hc_ac])
    (fun i _ ↦ by cases i <;> [exact hclosed; exact hc_cl])
    hUℂ' htrace hP hQ hindex
  have hcurl_eq (z : ℂ) : TauCeti.Green.curl P Q z =
      planarRealVecDiv F (planarComplexEquiv.symm z) := by
    have hcomp (i : Fin 2) : fderiv ℝ (fun w : ℂ ↦ F (planarComplexEquiv.symm w) i) z =
        (fderiv ℝ (fun y ↦ F y i) (planarComplexEquiv.symm z)).comp
          planarComplexEquiv.symm.toContinuousLinearMap :=
      ContinuousLinearEquiv.comp_right_fderiv
        (f := fun y ↦ F y i) planarComplexEquiv.symm.toContinuousLinearEquiv
    rw [TauCeti.Green.curl]
    change fderiv ℝ Q z 1 - fderiv ℝ (-(fun w ↦ F (planarComplexEquiv.symm w) 1)) z Complex.I = _
    rw [fderiv_neg, neg_apply, sub_neg_eq_add,
      show Q = fun w ↦ F (planarComplexEquiv.symm w) 0 from rfl, hcomp 0, hcomp 1,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (fun y ↦ F y 0) (planarComplexEquiv.symm z) (planarComplexEquiv.symm 1) +
      fderiv ℝ (fun y ↦ F y 1) (planarComplexEquiv.symm z) (planarComplexEquiv.symm Complex.I) = _
    have h1_eq : planarComplexEquiv.symm (1 : ℂ) = planarRealBasis 0 := by
      ext i; fin_cases i <;> simp
    have hI_eq : planarComplexEquiv.symm Complex.I = planarRealBasis 1 := by
      ext i; fin_cases i <;> simp
    rw [h1_eq, hI_eq, planarRealVecDiv_def, planarRealPartial_def, planarRealPartial_def]
  have hww_c : TauCeti.Green.windingWeight c_ε 0 (2 * Real.pi) =
      (ball z₀ ε).indicator (fun _ ↦ (1 : ℝ)) := by
    have htr_c : c_ε '' uIcc 0 (2 * Real.pi) = sphere z₀ ε := by
      rw [Complex.image_circleMap_uIcc, abs_of_pos hε]
    have hsdiff_c : TauCeti.filledHull (c_ε '' uIcc 0 (2 * Real.pi)) \
        (c_ε '' uIcc 0 (2 * Real.pi)) = ball z₀ ε := by
      rw [htr_c, TauCeti.filledHull_sphere z₀ hε.le]
      ext w
      simp only [Set.mem_sdiff, mem_closedBall, mem_sphere, mem_ball]
      exact lt_iff_le_and_ne.symm
    have h1_ind := hc_ac.windingWeight_eq_indicator_of_index hc_cl 1 fun w hw ↦ by
      rw [hsdiff_c] at hw
      simpa using TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt (mem_ball.mp hw)
    change TauCeti.Green.windingWeight (circleMap z₀ ε) 0 (2 * Real.pi) = _
    rw [h1_ind, hsdiff_c, Int.cast_one]
  have harea_zero : ∀ z ∈ Uℂ',
      (∑ i ∈ (Finset.univ : Finset Bool),
        (w_fam i : ℝ) * TauCeti.Green.windingWeight (γ_fam i) (a_fam i) (b_fam i) z) *
        TauCeti.Green.curl P Q z = 0 := by
    intro z hz
    rw [Fintype.sum_bool, hcurl_eq]
    dsimp only [w_fam, γ_fam, a_fam, b_fam, cond]
    rw [hγ.windingWeight_eq_indicator_jordanSign hab hclosed hinj, hww_c]
    let y := planarComplexEquiv.symm z
    by_cases hy_ball : z ∈ ball z₀ ε
    · have hyD : y ∈ planarJordanInterior γ a b := hball (by
        rw [mem_closedBall, dist_eq_norm, ← planarComplexEquiv.norm_map, map_sub,
          planarComplexEquiv.apply_symm_apply]
        simpa [dist_eq_norm, z₀] using (mem_ball.mp hy_ball).le)
      have hzD : z ∈ TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b) := by
        simpa [y, planarJordanInterior_def] using hyD
      simp [hzD, hy_ball, σ, hσ_sq_r]
    · by_cases hzD : z ∈ TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
      · have hyD : y ∈ planarJordanInterior γ a b := by
          simpa [y, planarJordanInterior_def] using hzD
        rw [hdiv y hyD hz.2, mul_zero]
      · simp [hzD, hy_ball]
  rw [setIntegral_eq_zero_of_forall_eq_zero harea_zero, Fintype.sum_bool] at heq
  dsimp only [w_fam, γ_fam, a_fam, b_fam, cond] at heq
  have hcirc_γ : TauCeti.Green.circulationFun P Q γ = fun t ↦
      F (planarComplexEquiv.symm (γ t)) 0 * (deriv γ t).im -
        F (planarComplexEquiv.symm (γ t)) 1 * (deriv γ t).re := by
    ext t; simp [TauCeti.Green.circulationFun, P, Q]; ring
  have hcirc_c : TauCeti.Green.circulationFun P Q c_ε = fun θ ↦
      ε * (F (x + ε • planarUnitCircle θ) 0 * Real.cos θ +
        F (x + ε • planarUnitCircle θ) 1 * Real.sin θ) := by
    ext θ
    obtain ⟨him, hre⟩ := deriv_circleMap_im_re z₀ ε θ
    rw [TauCeti.Green.circulationFun]
    dsimp only [P, Q, c_ε, z₀]
    rw [planarComplexEquiv_symm_circleMap, him, hre]
    ring
  rw [hcirc_γ, hcirc_c] at heq
  push_cast at heq
  linarith

/-- **Jordan-Domain Betti Boundary Reciprocity Theorem**: for any simple closed AC curve `γ`
(`a < b`, `γ a = γ b`, `InjOn γ (Ico a b)`), parameters $1 + \nu \ne 0$, $1 - 2\nu \ne 0$, and two
$C^2$ homogeneous elastic solutions `u, v` on an open `U ⊇ closure (planarJordanInterior γ a b)`
satisfying $L^T c(E, \nu) L u = 0$ and $L^T c(E, \nu) L v = 0$ on `planarJordanInterior γ a b`,
the boundary flux of `realBettiCurrent (shearModulus E ν) ν u v` around `γ` vanishes identically. -/
theorem planar_betti_boundary_reciprocity_jordan {γ : ℝ → ℂ} {a b E ν : ℝ} {U : Set ℝ²}
    {u v : ℝ² → ℝ²} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) (hU : IsOpen U)
    (hsub : closure (planarJordanInterior γ a b) ⊆ U) (hu : ContDiffOn ℝ 2 u U)
    (hv : ContDiffOn ℝ 2 v U)
    (hu_sol : ∀ x ∈ planarJordanInterior γ a b, planeStrainElasticOp E ν u x = 0)
    (hv_sol : ∀ x ∈ planarJordanInterior γ a b, planeStrainElasticOp E ν v x = 0) :
    (∫ t in a..b,
        realBettiCurrent (shearModulus E ν) ν u v (planarComplexEquiv.symm (γ t)) 0 *
            (deriv γ t).im -
          realBettiCurrent (shearModulus E ν) ν u v (planarComplexEquiv.symm (γ t)) 1 *
            (deriv γ t).re) = 0 := by
  have hcur_eq : realBettiCurrent (shearModulus E ν) ν u v =
      (fun y ↦ realStressVecMul (realCauchyStress (shearModulus E ν) ν u y) (v y)) -
        (fun y ↦ realStressVecMul (realCauchyStress (shearModulus E ν) ν v y) (u y)) :=
    funext fun y ↦ realBettiCurrent_def (shearModulus E ν) ν u v y
  have hcur_c1 : ContDiffOn ℝ 1 (realBettiCurrent (shearModulus E ν) ν u v) U := by
    rw [hcur_eq]
    exact (contDiffOn_stressVecMul h1 h2 hU hu hv).sub (contDiffOn_stressVecMul h1 h2 hU hv hu)
  obtain ⟨_, _, hflux⟩ := planar_green_ac_flux_jordan hab hγ hclosed hinj hU hsub hcur_c1
  have hdiv_zero : ∀ x ∈ planarJordanInterior γ a b,
      planarRealVecDiv (realBettiCurrent (shearModulus E ν) ν u v) x = 0 := fun x hx ↦ by
    have hxU : x ∈ U := hsub (subset_closure hx)
    exact planarRealVecDiv_realBettiCurrent_eq_zero_of_elasticOp_eq_zero
      (hu.contDiffAt (hU.mem_nhds hxU)) (hv.contDiffAt (hU.mem_nhds hxU))
      h1 h2 (hu_sol x hx) (hv_sol x hx)
  rw [hflux, setIntegral_eq_zero_of_forall_eq_zero hdiv_zero, mul_zero]

/-! ### Section 2: Unconditional Proof of Somigliana's Identity (Eq. 4) -/

/-- Dot-product decomposition of `realBettiCurrent` along any normal `n : ℝ²`. -/
theorem bettiCurrent_dot_eq (G ν : ℝ) (u v : ℝ² → ℝ²) (y n : ℝ²) :
    realBettiCurrent G ν u v y 0 * n 0 + realBettiCurrent G ν u v y 1 * n 1 =
      (v y 0 * realBoundaryTraction G ν n u y 0 + v y 1 * realBoundaryTraction G ν n u y 1) -
        (u y 0 * realBoundaryTraction G ν n v y 0 + u y 1 * realBoundaryTraction G ν n v y 1) := by
  have hsu := (isSymm_realCauchyStress G ν u y).apply 0 1
  have hsv := (isSymm_realCauchyStress G ν v y).apply 0 1
  simp only [realBettiCurrent_def, PiLp.sub_apply, realStressVecMul_apply,
    realBoundaryTraction_apply] at hsu hsv ⊢
  change realCauchyStress G ν u y 1 0 = _ at hsu
  change realCauchyStress G ν v y 1 0 = _ at hsv
  rw [hsu, hsv]; ring

/-- Composition of `IntervalIntegrable` with a `ContinuousLinearMap`. -/
theorem intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun t ↦ L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

/-- `IntervalIntegrable` criterion for `ℝ²`-valued functions via their two Euclidean coordinates. -/
theorem intervalIntegrable_planarVec_of_coords {f : ℝ → ℝ²} {a b : ℝ}
    (hf0 : IntervalIntegrable (fun t ↦ f t 0) volume a b)
    (hf1 : IntervalIntegrable (fun t ↦ f t 1) volume a b) :
    IntervalIntegrable f volume a b := by
  have hsum : f = fun t ↦ f t 0 • planarRealBasis 0 + f t 1 • planarRealBasis 1 :=
    funext fun t ↦ eq_planarRealBasis_sum (f t)
  rw [hsum]
  exact (intervalIntegrable_clm_comp ((1 : ℝ →L[ℝ] ℝ).smulRight (planarRealBasis 0)) hf0).add
    (intervalIntegrable_clm_comp ((1 : ℝ →L[ℝ] ℝ).smulRight (planarRealBasis 1)) hf1)

/-- Coordinate of an `IntervalIntegrable` `ℝ²`-valued function is `IntervalIntegrable`. -/
theorem intervalIntegrable_planarCoord {f : ℝ → ℝ²} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (l : Fin 2) :
    IntervalIntegrable (fun t ↦ f t l) volume a b :=
  intervalIntegrable_clm_comp (EuclideanSpace.proj l) hf

/-- Coordinate projection commutes with `intervalIntegral` on `ℝ²`. -/
theorem continuousLinearMap_proj_integral_comm {f : ℝ → ℝ²} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (l : Fin 2) :
    (∫ t in a..b, f t) l = ∫ t in a..b, f t l :=
  ((EuclideanSpace.proj l : ℝ² →L[ℝ] ℝ).intervalIntegral_comp_comm hf).symm

/-- `IntervalIntegrable` of continuous coefficients times AC curve derivative components. -/
theorem intervalIntegrable_cont_mul_ac_deriv {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) {g₀ g₁ : ℝ → ℝ}
    (hg₀ : ContinuousOn g₀ (uIcc a b)) (hg₁ : ContinuousOn g₁ (uIcc a b)) :
    IntervalIntegrable (fun t ↦ g₀ t * (deriv γ t).im + g₁ t * (deriv γ t).re) volume a b := by
  have hd : IntervalIntegrable (deriv γ) volume a b :=
    hγ.intervalIntegrable_deriv_of_finiteDimensional
  have him := intervalIntegrable_clm_comp Complex.imCLM hd
  have hre := intervalIntegrable_clm_comp Complex.reCLM hd
  exact (him.continuousOn_mul hg₀).add (hre.continuousOn_mul hg₁)

/-- Coordinate evaluation of `WithLp.toLp 2 (M.mulVec (WithLp.ofLp v))`. -/
theorem toLp_mulVec_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ²) (l : Fin 2) :
    (WithLp.toLp 2 (M.mulVec (WithLp.ofLp v)) : ℝ²) l = M l 0 * v 0 + M l 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Interval integrability of both Somigliana boundary integrals along an AC curve `γ` avoiding
`x`. -/
theorem intervalIntegrable_somigliana_terms {γ : ℝ → ℂ} {a b E ν : ℝ} {U : Set ℝ²}
    {u : ℝ² → ℝ²} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) (hU : IsOpen U)
    (hγU : ∀ t ∈ uIcc a b, planarComplexEquiv.symm (γ t) ∈ U)
    (hu : ContDiffOn ℝ 2 u U) {x : ℝ²}
    (hγx : ∀ t ∈ uIcc a b, planarComplexEquiv.symm (γ t) ≠ x) :
    let γ_ℝ : ℝ → ℝ² := fun t ↦ planarComplexEquiv.symm (γ t)
    let n_γ : ℝ → ℝ² := jordanOutwardUnitNormal γ a b
    let G := shearModulus E ν
    IntervalIntegrable
      (fun t ↦ ‖deriv γ_ℝ t‖ • WithLp.toLp 2
        ((kelvinDisplacementKernel G ν x (γ_ℝ t)).mulVec
          (WithLp.ofLp (realBoundaryTraction G ν (n_γ t) u (γ_ℝ t))))) volume a b ∧
    IntervalIntegrable
      (fun t ↦ ‖deriv γ_ℝ t‖ • WithLp.toLp 2
        ((kelvinTractionKernel ν x (γ_ℝ t) (n_γ t)).transpose.mulVec
          (WithLp.ofLp (u (γ_ℝ t))))) volume a b := by
  intro γ_ℝ n_γ G
  let σ : ℝ := TauCeti.Contour.jordanSign γ a b
  have hγ_cont : ContinuousOn γ_ℝ (uIcc a b) :=
    planarComplexEquiv.symm.continuous.comp_continuousOn hγ.continuousOn
  have hmaps_Ux : MapsTo γ_ℝ (uIcc a b) (U \ {x}) := fun t ht ↦ ⟨hγU t ht, hγx t ht⟩
  have hU_cont (i l : Fin 2) :
      ContinuousOn (fun t ↦ kelvinDisplacementKernel G ν x (γ_ℝ t) i l) (uIcc a b) := by
    have hc : ContinuousOn (fun y ↦ kelvinDisplacementKernel G ν x y i l) (U \ {x}) :=
      fun y hy ↦ (contDiffAt_kelvinDisplacementKernel_right (n := 1) G ν (Ne.symm hy.2)
        i l).continuousAt.continuousWithinAt
    exact hc.comp hγ_cont hmaps_Ux
  have hsig_cont (i j : Fin 2) :
      ContinuousOn (fun t ↦ realCauchyStress G ν u (γ_ℝ t) i j) (uIcc a b) :=
    (contDiffOn_realCauchyStress_entry E h1 h2 hU hu i j).continuousOn.comp hγ_cont hγU
  have hu_cont (i : Fin 2) : ContinuousOn (fun t ↦ u (γ_ℝ t) i) (uIcc a b) :=
    ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).continuous.comp_continuousOn hu.continuousOn).comp
      hγ_cont hγU
  have hT_cont (n_const : ℝ²) (i l : Fin 2) :
      ContinuousOn (fun t ↦ kelvinTractionKernel ν x (γ_ℝ t) n_const i l) (uIcc a b) := by
    have hc : ContinuousOn (fun y ↦ kelvinTractionKernel ν x y n_const i l) (U \ {x}) :=
      fun y hy ↦ (contDiffAt_kelvinTractionKernel_right (m := 1) ν (Ne.symm hy.2) n_const
        i l).continuousAt.continuousWithinAt
    exact hc.comp hγ_cont hmaps_Ux
  have hcoord1 (l : Fin 2) : IntervalIntegrable
      (fun t ↦ (‖deriv γ_ℝ t‖ • WithLp.toLp 2
        ((kelvinDisplacementKernel G ν x (γ_ℝ t)).mulVec
          (WithLp.ofLp (realBoundaryTraction G ν (n_γ t) u (γ_ℝ t))))) l) volume a b := by
    have heq : (fun t ↦ (‖deriv γ_ℝ t‖ • WithLp.toLp 2
        ((kelvinDisplacementKernel G ν x (γ_ℝ t)).mulVec
          (WithLp.ofLp (realBoundaryTraction G ν (n_γ t) u (γ_ℝ t))))) l) =
        fun t ↦ (σ * (kelvinDisplacementKernel G ν x (γ_ℝ t) l 0 *
              realCauchyStress G ν u (γ_ℝ t) 0 0 +
            kelvinDisplacementKernel G ν x (γ_ℝ t) l 1 *
              realCauchyStress G ν u (γ_ℝ t) 1 0)) * (deriv γ t).im +
          (-(σ * (kelvinDisplacementKernel G ν x (γ_ℝ t) l 0 *
              realCauchyStress G ν u (γ_ℝ t) 0 1 +
            kelvinDisplacementKernel G ν x (γ_ℝ t) l 1 *
              realCauchyStress G ν u (γ_ℝ t) 1 1))) * (deriv γ t).re := by
      ext t
      have hn := norm_deriv_smul_jordanOutwardUnitNormal γ a b t
      have htr := realBoundaryTraction_smul_normal G ν ‖deriv γ_ℝ t‖ (n_γ t) u (γ_ℝ t)
      rw [PiLp.smul_apply, toLp_mulVec_apply, smul_eq_mul]
      have hlhs : ‖deriv γ_ℝ t‖ * (kelvinDisplacementKernel G ν x (γ_ℝ t) l 0 *
            realBoundaryTraction G ν (n_γ t) u (γ_ℝ t) 0 +
          kelvinDisplacementKernel G ν x (γ_ℝ t) l 1 *
            realBoundaryTraction G ν (n_γ t) u (γ_ℝ t) 1) =
          kelvinDisplacementKernel G ν x (γ_ℝ t) l 0 *
            realBoundaryTraction G ν (jordanFluxNormal γ a b t) u (γ_ℝ t) 0 +
          kelvinDisplacementKernel G ν x (γ_ℝ t) l 1 *
            realBoundaryTraction G ν (jordanFluxNormal γ a b t) u (γ_ℝ t) 1 := by
        rw [← hn, htr]; simp [PiLp.smul_apply]; ring
      rw [hlhs]; simp [jordanFluxNormal_def, realBoundaryTraction_apply, σ]; ring
    rw [heq]
    exact intervalIntegrable_cont_mul_ac_deriv hγ
      (continuousOn_const.mul (((hU_cont l 0).mul (hsig_cont 0 0)).add
        ((hU_cont l 1).mul (hsig_cont 1 0))))
      ((continuousOn_const.mul (((hU_cont l 0).mul (hsig_cont 0 1)).add
        ((hU_cont l 1).mul (hsig_cont 1 1)))).neg)
  have hcoord2 (l : Fin 2) : IntervalIntegrable
      (fun t ↦ (‖deriv γ_ℝ t‖ • WithLp.toLp 2
        ((kelvinTractionKernel ν x (γ_ℝ t) (n_γ t)).transpose.mulVec
          (WithLp.ofLp (u (γ_ℝ t))))) l) volume a b := by
    have heq : (fun t ↦ (‖deriv γ_ℝ t‖ • WithLp.toLp 2
        ((kelvinTractionKernel ν x (γ_ℝ t) (n_γ t)).transpose.mulVec
          (WithLp.ofLp (u (γ_ℝ t))))) l) =
        fun t ↦ (σ * (kelvinTractionKernel ν x (γ_ℝ t) (planarRealBasis 0) 0 l * u (γ_ℝ t) 0 +
            kelvinTractionKernel ν x (γ_ℝ t) (planarRealBasis 0) 1 l * u (γ_ℝ t) 1)) *
              (deriv γ t).im +
          (-(σ * (kelvinTractionKernel ν x (γ_ℝ t) (planarRealBasis 1) 0 l * u (γ_ℝ t) 0 +
            kelvinTractionKernel ν x (γ_ℝ t) (planarRealBasis 1) 1 l * u (γ_ℝ t) 1))) *
              (deriv γ t).re := by
      ext t
      have hn := norm_deriv_smul_jordanOutwardUnitNormal γ a b t
      have htk := kelvinTractionKernel_smul_normal ν ‖deriv γ_ℝ t‖ x (γ_ℝ t) (n_γ t)
      rw [PiLp.smul_apply, toLp_mulVec_apply, smul_eq_mul, Matrix.transpose_apply,
        Matrix.transpose_apply]
      have hlhs : ‖deriv γ_ℝ t‖ * (kelvinTractionKernel ν x (γ_ℝ t) (n_γ t) 0 l * u (γ_ℝ t) 0 +
          kelvinTractionKernel ν x (γ_ℝ t) (n_γ t) 1 l * u (γ_ℝ t) 1) =
          kelvinTractionKernel ν x (γ_ℝ t) (jordanFluxNormal γ a b t) 0 l * u (γ_ℝ t) 0 +
          kelvinTractionKernel ν x (γ_ℝ t) (jordanFluxNormal γ a b t) 1 l * u (γ_ℝ t) 1 := by
        rw [← hn, htk]; simp; ring
      rw [hlhs]
      fin_cases l <;>
        (simp [jordanFluxNormal_def, kelvinTractionKernel_apply, planarRealBasis_apply, σ]; ring)
    rw [heq]
    exact intervalIntegrable_cont_mul_ac_deriv hγ
      (continuousOn_const.mul (((hT_cont (planarRealBasis 0) 0 l).mul (hu_cont 0)).add
        ((hT_cont (planarRealBasis 0) 1 l).mul (hu_cont 1))))
      ((continuousOn_const.mul (((hT_cont (planarRealBasis 1) 0 l).mul (hu_cont 0)).add
        ((hT_cont (planarRealBasis 1) 1 l).mul (hu_cont 1)))).neg)
  exact ⟨intervalIntegrable_planarVec_of_coords (hcoord1 0) (hcoord1 1),
    intervalIntegrable_planarVec_of_coords (hcoord2 0) (hcoord2 1)⟩

private lemma continuous_circle_kelvinTractionKernel (ν : ℝ) (x : ℝ²) {ε : ℝ} (hε : 0 < ε)
    (i l : Fin 2) :
    Continuous fun θ ↦
      ε * kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) i l := by
  rw [funext fun θ ↦ kelvinTractionKernel_circle_eq ν x hε θ i l]
  have hc (k : Fin 2) : Continuous fun θ ↦ planarUnitCircle θ k :=
    (EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).continuous.comp continuous_planarUnitCircle
  exact continuous_const.mul (continuous_const.add
    ((continuous_const.mul (hc i)).mul (hc l)))

private lemma tendsto_small_circle_kelvin_displacement {E ν r₀ : ℝ} {U : Set ℝ²}
    {u : ℝ² → ℝ²} (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x : ℝ²} (hr₀_pos : 0 < r₀) (hcb_U : closedBall x r₀ ⊆ U) (l : Fin 2) :
    let G := shearModulus E ν
    let v_l := kelvinDisplacementField G ν x (planarRealBasis l)
    Tendsto
      (fun ε ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ε * (v_l (x + ε • planarUnitCircle θ) 0 *
            realBoundaryTraction G ν (planarUnitCircle θ) u (x + ε • planarUnitCircle θ) 0 +
          v_l (x + ε • planarUnitCircle θ) 1 *
            realBoundaryTraction G ν (planarUnitCircle θ) u (x + ε • planarUnitCircle θ) 1))
      (𝓝[>] 0) (𝓝 0) := by
  intro G v_l
  let I₁ : ℝ → ℝ := fun ε ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ε * (v_l (x + ε • planarUnitCircle θ) 0 *
        realBoundaryTraction G ν (planarUnitCircle θ) u (x + ε • planarUnitCircle θ) 0 +
      v_l (x + ε • planarUnitCircle θ) 1 *
        realBoundaryTraction G ν (planarUnitCircle θ) u (x + ε • planarUnitCircle θ) 1)
  have hsig_bdd (i j : Fin 2) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ closedBall x r₀, ‖realCauchyStress G ν u y i j‖ ≤ M := by
    have hc : ContinuousOn (fun y ↦ ‖realCauchyStress G ν u y i j‖) (closedBall x r₀) :=
      ((contDiffOn_realCauchyStress_entry E h1 h2 hU hu i j).continuousOn.mono hcb_U).norm
    obtain ⟨y_max, _, hmax⟩ :=
      (isCompact_closedBall x r₀).exists_isMaxOn ⟨x, mem_closedBall_self hr₀_pos.le⟩ hc
    exact ⟨‖realCauchyStress G ν u y_max i j‖, norm_nonneg _, fun y hy ↦ hmax hy⟩
  obtain ⟨M₀₀, hM₀₀0, hM₀₀⟩ := hsig_bdd 0 0
  obtain ⟨M₀₁, hM₀₁0, hM₀₁⟩ := hsig_bdd 0 1
  obtain ⟨M₁₀, hM₁₀0, hM₁₀⟩ := hsig_bdd 1 0
  obtain ⟨M₁₁, hM₁₁0, hM₁₁⟩ := hsig_bdd 1 1
  let M_t := M₀₀ + M₀₁ + M₁₀ + M₁₁
  have hM_t_nn : 0 ≤ M_t := by dsimp [M_t]; positivity
  let C₀ := 1 / (8 * Real.pi * G * (1 - ν))
  let B₁ : ℝ → ℝ := fun ε ↦ 2 * Real.pi *
    (2 * M_t * (|C₀| * (|3 - 4 * ν| * |ε * Real.log ε| + |ε|)))
  have hI₁_bound : ∀ ε ∈ Ioo 0 r₀, |I₁ ε| ≤ B₁ ε := fun ε hε ↦ by
    have hpt : ∀ θ ∈ uIoc (0 : ℝ) (2 * Real.pi),
        ‖ε * (v_l (x + ε • planarUnitCircle θ) 0 *
            realBoundaryTraction G ν (planarUnitCircle θ) u (x + ε • planarUnitCircle θ) 0 +
          v_l (x + ε • planarUnitCircle θ) 1 *
            realBoundaryTraction G ν (planarUnitCircle θ) u (x + ε • planarUnitCircle θ) 1)‖ ≤
          2 * M_t * (|C₀| * (|3 - 4 * ν| * |ε * Real.log ε| + |ε|)) := fun θ _ ↦ by
      let y := x + ε • planarUnitCircle θ
      have hy_cb : y ∈ closedBall x r₀ := by
        rw [mem_closedBall, dist_eq_norm, show y - x = ε • planarUnitCircle θ by simp [y],
          norm_smul, norm_planarUnitCircle, mul_one, Real.norm_of_nonneg hε.1.le]
        exact hε.2.le
      have hnorm_yx : ‖y - x‖ = ε := by
        rw [show y - x = ε • planarUnitCircle θ by simp [y], norm_smul,
          norm_planarUnitCircle, mul_one, Real.norm_of_nonneg hε.1.le]
      have htr_le (i : Fin 2) :
          |realBoundaryTraction G ν (planarUnitCircle θ) u y i| ≤ M_t := by
        have hcos : |planarUnitCircle θ 0| ≤ 1 := Real.abs_cos_le_one θ
        have hsin : |planarUnitCircle θ 1| ≤ 1 := Real.abs_sin_le_one θ
        fin_cases i
        · calc |realBoundaryTraction G ν (planarUnitCircle θ) u y 0|
            _ ≤ |realCauchyStress G ν u y 0 0| * |planarUnitCircle θ 0| +
                  |realCauchyStress G ν u y 0 1| * |planarUnitCircle θ 1| := by
                rw [realBoundaryTraction_apply]
                exact (abs_add_le _ _).trans_eq (by simp only [abs_mul])
            _ ≤ M₀₀ * 1 + M₀₁ * 1 := add_le_add
                (mul_le_mul (hM₀₀ y hy_cb) hcos (abs_nonneg _) hM₀₀0)
                (mul_le_mul (hM₀₁ y hy_cb) hsin (abs_nonneg _) hM₀₁0)
            _ ≤ M_t := by dsimp [M_t]; linarith [hM₁₀0, hM₁₁0]
        · calc |realBoundaryTraction G ν (planarUnitCircle θ) u y 1|
            _ ≤ |realCauchyStress G ν u y 1 0| * |planarUnitCircle θ 0| +
                  |realCauchyStress G ν u y 1 1| * |planarUnitCircle θ 1| := by
                rw [realBoundaryTraction_apply]
                exact (abs_add_le _ _).trans_eq (by simp only [abs_mul])
            _ ≤ M₁₀ * 1 + M₁₁ * 1 := add_le_add
                (mul_le_mul (hM₁₀ y hy_cb) hcos (abs_nonneg _) hM₁₀0)
                (mul_le_mul (hM₁₁ y hy_cb) hsin (abs_nonneg _) hM₁₁0)
            _ ≤ M_t := by dsimp [M_t]; linarith [hM₀₀0, hM₀₁0]
      have hv_le (i : Fin 2) :
          |ε * v_l y i| ≤ |C₀| * (|3 - 4 * ν| * |ε * Real.log ε| + |ε|) := by
        have hvi : ε * v_l y i = C₀ * (-(3 - 4 * ν) * (ε * Real.log ε) *
            (if i = l then 1 else 0) +
            ε * planarUnitCircle θ i * planarUnitCircle θ l) := by
          have hcol : v_l y i = kelvinDisplacementKernel G ν x y i l := by
            fin_cases l <;> simp [v_l, kelvinDisplacementField_apply, planarRealBasis_apply]
          have hdir (k : Fin 2) : (y k - x k) / ‖y - x‖ = planarUnitCircle θ k := by
            rw [hnorm_yx, show y k - x k = ε * planarUnitCircle θ k by simp [y],
              mul_div_cancel_left₀ _ hε.1.ne']
          rw [hcol, kelvinDisplacementKernel_apply, hdir i, hdir l, hnorm_yx,
            Real.log_div one_ne_zero hε.1.ne', Real.log_one, zero_sub]
          dsimp [C₀]; ring
        have he_le (k : Fin 2) : |planarUnitCircle θ k| ≤ 1 := by
          fin_cases k
          · exact Real.abs_cos_le_one θ
          · exact Real.abs_sin_le_one θ
        have hite : |(if i = l then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        rw [hvi, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C₀)
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_neg]
          calc |3 - 4 * ν| * |ε * Real.log ε| * |if i = l then (1 : ℝ) else 0|
            _ ≤ |3 - 4 * ν| * |ε * Real.log ε| * 1 :=
                mul_le_mul_of_nonneg_left hite (by positivity)
            _ = |3 - 4 * ν| * |ε * Real.log ε| := mul_one _
        · rw [abs_mul, abs_mul]
          calc |ε| * |planarUnitCircle θ i| * |planarUnitCircle θ l|
            _ ≤ |ε| * 1 * 1 := mul_le_mul
                (mul_le_mul_of_nonneg_left (he_le i) (abs_nonneg ε)) (he_le l)
                (abs_nonneg _) (by positivity)
            _ = |ε| := by ring
      have hc0_nn : 0 ≤ |C₀| * (|3 - 4 * ν| * |ε * Real.log ε| + |ε|) := by positivity
      rw [Real.norm_eq_abs, show ε * (v_l y 0 * _ + v_l y 1 * _) =
        (ε * v_l y 0) * realBoundaryTraction G ν (planarUnitCircle θ) u y 0 +
          (ε * v_l y 1) * realBoundaryTraction G ν (planarUnitCircle θ) u y 1 by ring]
      calc |(ε * v_l y 0) * realBoundaryTraction G ν (planarUnitCircle θ) u y 0 +
            (ε * v_l y 1) * realBoundaryTraction G ν (planarUnitCircle θ) u y 1|
        _ ≤ |ε * v_l y 0| * |realBoundaryTraction G ν (planarUnitCircle θ) u y 0| +
              |ε * v_l y 1| * |realBoundaryTraction G ν (planarUnitCircle θ) u y 1| :=
            (abs_add_le _ _).trans_eq (by simp only [abs_mul])
        _ ≤ (|C₀| * (|3 - 4 * ν| * |ε * Real.log ε| + |ε|)) * M_t +
              (|C₀| * (|3 - 4 * ν| * |ε * Real.log ε| + |ε|)) * M_t :=
            add_le_add (mul_le_mul (hv_le 0) (htr_le 0) (abs_nonneg _) hc0_nn)
              (mul_le_mul (hv_le 1) (htr_le 1) (abs_nonneg _) hc0_nn)
        _ = 2 * M_t * (|C₀| * (|3 - 4 * ν| * |ε * Real.log ε| + |ε|)) := by ring
    have hib := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hib
    exact hib.trans_eq (by dsimp [B₁]; ring)
  have hB₁_zero : Tendsto B₁ (𝓝[>] 0) (𝓝 0) := by
    have hml : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using
        (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      (continuous_id.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hlim := ((tendsto_const_nhds (x := |3 - 4 * ν|)).mul hml.abs).add hid.abs
    have hlim2 := tendsto_const_nhds (x := 2 * Real.pi) |>.mul
      (tendsto_const_nhds (x := 2 * M_t) |>.mul (tendsto_const_nhds (x := |C₀|) |>.mul hlim))
    simpa [B₁] using hlim2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hB₁_zero.neg) hB₁_zero
    (by filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with ε hε; exact neg_le_of_abs_le (hI₁_bound ε hε))
    (by filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with ε hε
        exact (le_abs_self _).trans (hI₁_bound ε hε))

private lemma tendsto_small_circle_kelvin_traction {ν r₀ : ℝ} {U : Set ℝ²} {u : ℝ² → ℝ²}
    (h3 : 1 - ν ≠ 0) (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) {x : ℝ²} (hr₀_pos : 0 < r₀)
    (hcb_U : closedBall x r₀ ⊆ U) (l : Fin 2) :
    Tendsto
      (fun ε ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ε * (u (x + ε • planarUnitCircle θ) 0 *
            kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 0 l +
          u (x + ε • planarUnitCircle θ) 1 *
            kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 1 l))
      (𝓝[>] 0) (𝓝 (-u x l)) := by
  let I₂ : ℝ → ℝ := fun ε ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ε * (u (x + ε • planarUnitCircle θ) 0 *
        kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 0 l +
      u (x + ε • planarUnitCircle θ) 1 *
        kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 1 l)
  have hxU : x ∈ U := hcb_U (mem_closedBall_self hr₀_pos.le)
  have hu_diff : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)
  obtain ⟨L, hL_pos, hLip⟩ := hu_diff.isBigO_sub.exists_pos
  rw [Asymptotics.isBigOWith_iff, Metric.eventually_nhds_iff_ball] at hLip
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hLip
  let r₂ := min r₀ (r₁ / 2)
  have hr₂_pos : 0 < r₂ := lt_min hr₀_pos (half_pos hr₁_pos)
  let M_K := |1 / (4 * Real.pi * (1 - ν))| * (|1 - 2 * ν| + 2)
  have hMK_nn : 0 ≤ M_K := by dsimp [M_K]; positivity
  rw [Metric.tendsto_nhds]
  intro η hη
  have hden_pos : 0 < 2 * Real.pi * (2 * M_K * L) + 1 := by positivity
  let r₃ := min r₂ (η / (2 * (2 * Real.pi * (2 * M_K * L) + 1)))
  have hr₃_pos : 0 < r₃ := lt_min hr₂_pos (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hr₃_pos] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_r₁ : ε < r₁ :=
    lt_of_lt_of_le (lt_of_lt_of_le hε.2 (min_le_left _ _))
      ((min_le_right _ _).trans (half_lt_self hr₁_pos).le)
  have hc_int (i : Fin 2) :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ε * kelvinTractionKernel ν x
          (x + ε • planarUnitCircle θ) (planarUnitCircle θ) i l) =
        -(if i = l then (1 : ℝ) else 0) := by
    have hm := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i l)
      (integral_circle_kelvinTractionKernel h3 x hε_pos)
    simpa [Matrix.one_apply] using hm
  have hct (i : Fin 2) := continuous_circle_kelvinTractionKernel ν x hε_pos i l
  have hconst_part :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        u x 0 * (ε * kelvinTractionKernel ν x
            (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 0 l) +
          u x 1 * (ε * kelvinTractionKernel ν x
            (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 1 l)) = -u x l := by
    have hi (i : Fin 2) : IntervalIntegrable
        (fun θ ↦ ε * kelvinTractionKernel ν x
          (x + ε • planarUnitCircle θ) (planarUnitCircle θ) i l) volume 0 (2 * Real.pi) :=
      (hct i).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_add ((hi 0).const_mul _) ((hi 1).const_mul _),
      intervalIntegral.integral_const_mul (u x 0), intervalIntegral.integral_const_mul (u x 1),
      hc_int 0, hc_int 1]
    fin_cases l <;> simp
  have hu_int : IntervalIntegrable
      (fun θ ↦ ε * (u (x + ε • planarUnitCircle θ) 0 *
          kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 0 l +
        u (x + ε • planarUnitCircle θ) 1 *
          kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 1 l))
      volume 0 (2 * Real.pi) := by
    have heq_f : (fun θ ↦ ε * (u (x + ε • planarUnitCircle θ) 0 *
          kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 0 l +
        u (x + ε • planarUnitCircle θ) 1 *
          kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 1 l)) =
        fun θ ↦ u (x + ε • planarUnitCircle θ) 0 *
          (ε * kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 0 l) +
        u (x + ε • planarUnitCircle θ) 1 *
          (ε * kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 1 l) :=
      by ext θ; ring
    rw [heq_f]
    have hc_y : Continuous fun θ ↦ x + ε • planarUnitCircle θ :=
      continuous_const.add (continuous_planarUnitCircle.const_smul ε)
    have hmaps_u : MapsTo (fun θ ↦ x + ε • planarUnitCircle θ)
        (uIcc 0 (2 * Real.pi)) U := fun θ _ ↦ hcb_U (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_planarUnitCircle,
        mul_one, Real.norm_of_nonneg hε_pos.le]
      exact (hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le)
    have hcu (i : Fin 2) : ContinuousOn (fun θ ↦ u (x + ε • planarUnitCircle θ) i)
        (uIcc 0 (2 * Real.pi)) :=
      ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).continuous.comp_continuousOn hu.continuousOn).comp
        hc_y.continuousOn hmaps_u
    exact ((hcu 0).mul (hct 0).continuousOn).intervalIntegrable.add
      ((hcu 1).mul (hct 1).continuousOn).intervalIntegrable
  have hci : IntervalIntegrable
      (fun θ ↦ u x 0 * (ε * kelvinTractionKernel ν x
          (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 0 l) +
        u x 1 * (ε * kelvinTractionKernel ν x
          (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 1 l))
      volume 0 (2 * Real.pi) :=
    (((continuous_const.mul (hct 0)).add (continuous_const.mul (hct 1)))).intervalIntegrable
      0 (2 * Real.pi)
  rw [Real.dist_eq, ← hconst_part]
  have hdiff_int : I₂ ε -
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        u x 0 * (ε * kelvinTractionKernel ν x
            (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 0 l) +
          u x 1 * (ε * kelvinTractionKernel ν x
            (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 1 l)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (u (x + ε • planarUnitCircle θ) 0 - u x 0) *
          (ε * kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 0 l) +
        (u (x + ε • planarUnitCircle θ) 1 - u x 1) *
          (ε * kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 1 l) := by
    rw [← intervalIntegral.integral_sub hu_int hci]
    exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp; ring
  rw [hdiff_int]
  have hpt : ∀ θ ∈ uIoc (0 : ℝ) (2 * Real.pi),
      ‖(u (x + ε • planarUnitCircle θ) 0 - u x 0) *
          (ε * kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 0 l) +
        (u (x + ε • planarUnitCircle θ) 1 - u x 1) *
          (ε * kelvinTractionKernel ν x
            (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 1 l)‖ ≤
        2 * M_K * (L * ε) := fun θ _ ↦ by
    let y := x + ε • planarUnitCircle θ
    have hy_ball : y ∈ ball x r₁ := by
      rw [mem_ball, dist_eq_norm, show y - x = ε • planarUnitCircle θ by simp [y],
        norm_smul, norm_planarUnitCircle, mul_one, Real.norm_of_nonneg hε_pos.le]
      exact hε_r₁
    have hu_lip : ‖u y - u x‖ ≤ L * ε := by
      simpa [y, norm_smul, norm_planarUnitCircle, Real.norm_of_nonneg hε_pos.le] using
        hr₁ y hy_ball
    have hcoord_le (i : Fin 2) : |u y i - u x i| ≤ L * ε :=
      (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le (u y - u x) i)).trans hu_lip
    have htk_le (i : Fin 2) :
        |ε * kelvinTractionKernel ν x y (planarUnitCircle θ) i l| ≤ M_K := by
      rw [kelvinTractionKernel_circle_eq ν x hε_pos θ i l, abs_mul, abs_neg]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        have hite : |(if i = l then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        exact (mul_le_mul_of_nonneg_left hite (abs_nonneg _)).trans (by simp)
      · rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have he (k : Fin 2) : |planarUnitCircle θ k| ≤ 1 := by
          fin_cases k
          · exact Real.abs_cos_le_one θ
          · exact Real.abs_sin_le_one θ
        calc 2 * |planarUnitCircle θ i| * |planarUnitCircle θ l|
          _ ≤ 2 * 1 * 1 := mul_le_mul
              (mul_le_mul_of_nonneg_left (he i) zero_le_two) (he l)
              (abs_nonneg _) (by norm_num)
          _ = 2 := by ring
    have hLe_nn : 0 ≤ L * ε := by positivity
    rw [Real.norm_eq_abs]
    calc |(u y 0 - u x 0) * (ε * kelvinTractionKernel ν x y (planarUnitCircle θ) 0 l) +
          (u y 1 - u x 1) * (ε * kelvinTractionKernel ν x y (planarUnitCircle θ) 1 l)|
      _ ≤ |u y 0 - u x 0| * |ε * kelvinTractionKernel ν x y (planarUnitCircle θ) 0 l| +
            |u y 1 - u x 1| * |ε * kelvinTractionKernel ν x y (planarUnitCircle θ) 1 l| :=
          (abs_add_le _ _).trans_eq (by simp only [abs_mul])
      _ ≤ (L * ε) * M_K + (L * ε) * M_K := add_le_add
          (mul_le_mul (hcoord_le 0) (htk_le 0) (abs_nonneg _) hLe_nn)
          (mul_le_mul (hcoord_le 1) (htk_le 1) (abs_nonneg _) hLe_nn)
      _ = 2 * M_K * (L * ε) := by ring
  have hib := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hib
  have hle1 : |∫ θ in (0 : ℝ)..(2 * Real.pi),
        (u (x + ε • planarUnitCircle θ) 0 - u x 0) *
          (ε * kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 0 l) +
        (u (x + ε • planarUnitCircle θ) 1 - u x 1) *
          (ε * kelvinTractionKernel ν x
            (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 1 l)| ≤
      (2 * Real.pi * (2 * M_K * L)) * ε :=
    hib.trans_eq (by ring)
  have hε_lt_eta : ε < η / (2 * (2 * Real.pi * (2 * M_K * L) + 1)) :=
    lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hprod_lt : 2 * (2 * Real.pi * (2 * M_K * L) + 1) * ε < η :=
    (lt_div_iff₀' (mul_pos two_pos hden_pos)).mp hε_lt_eta
  linarith

/-- **Somigliana's Boundary Integral Identity on Bounded Jordan Domains** (Section 3, Eq. (4) of
`arXiv:2602.23703v1`): for any simple closed AC curve `γ` (`a < b`, `γ a = γ b`,
`InjOn γ (Ico a b)`), non-degenerate moduli ($E \ne 0$, $1 + \nu \ne 0$, $1 - 2\nu \ne 0$,
$1 - \nu \ne 0$), any $C^2$ displacement field `u` on an open
`U ⊇ closure (planarJordanInterior γ a b)` solving `planeStrainElasticOp E ν u = 0` on
`planarJordanInterior γ a b`, and any interior point `x ∈ planarJordanInterior γ a b`,
$u(\mathbf{x}) = \int_a^b U^*(\mathbf{x}, \gamma_{\mathbb{R}}(t)) t(\gamma_{\mathbb{R}}(t))
\|\gamma_{\mathbb{R}}'(t)\|\,dt - \int_a^b T^*(\mathbf{x}, \gamma_{\mathbb{R}}(t);
\mathbf{n}_\gamma(t))^T u(\gamma_{\mathbb{R}}(t)) \|\gamma_{\mathbb{R}}'(t)\|\,dt$. -/
theorem somigliana_identity_jordan {γ : ℝ → ℂ} {a b E ν : ℝ} {U : Set ℝ²} {u : ℝ² → ℝ²}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hE : E ≠ 0) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    (h3 : 1 - ν ≠ 0) (hU : IsOpen U) (hsub : closure (planarJordanInterior γ a b) ⊆ U)
    (hu : ContDiffOn ℝ 2 u U)
    (hu_sol : ∀ y ∈ planarJordanInterior γ a b, planeStrainElasticOp E ν u y = 0)
    {x : ℝ²} (hx : x ∈ planarJordanInterior γ a b) :
    let γ_ℝ : ℝ → ℝ² := fun t ↦ planarComplexEquiv.symm (γ t)
    let n_γ : ℝ → ℝ² := jordanOutwardUnitNormal γ a b
    let G := shearModulus E ν
    u x =
      (∫ t in a..b,
        ‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((kelvinDisplacementKernel G ν x (γ_ℝ t)).mulVec
            (WithLp.ofLp (realBoundaryTraction G ν (n_γ t) u (γ_ℝ t))))) -
      (∫ t in a..b,
        ‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((kelvinTractionKernel ν x (γ_ℝ t) (n_γ t)).transpose.mulVec
            (WithLp.ofLp (u (γ_ℝ t))))) := by
  intro γ_ℝ n_γ G
  set D := planarJordanInterior γ a b
  obtain ⟨hD_open, _⟩ := isOpen_and_isBounded_planarJordanInterior hγ
  obtain ⟨hfr, _⟩ := frontier_and_closure_planarJordanInterior hab hγ hclosed hinj
  have hγ_fr : ∀ t ∈ uIcc a b, γ_ℝ t ∈ frontier D := fun t ht ↦ by
    rw [hfr]; exact ⟨t, ht, (planarComplexEquiv.apply_symm_apply (γ t)).symm⟩
  have hγU : ∀ t ∈ uIcc a b, γ_ℝ t ∈ U := fun t ht ↦ hsub (frontier_subset_closure (hγ_fr t ht))
  have hγx : ∀ t ∈ uIcc a b, γ_ℝ t ≠ x := fun t ht heq ↦ by
    have hx_fr := heq ▸ hγ_fr t ht
    rw [frontier, hD_open.interior_eq] at hx_fr
    exact hx_fr.2 hx
  obtain ⟨hint₁, hint₂⟩ := intervalIntegrable_somigliana_terms hγ h1 h2 hU hγU hu hγx
  ext l
  rw [PiLp.sub_apply, continuousLinearMap_proj_integral_comm hint₁ l,
    continuousLinearMap_proj_integral_comm hint₂ l, ← intervalIntegral.integral_sub
      (intervalIntegrable_planarCoord hint₁ l)
      (intervalIntegrable_planarCoord hint₂ l)]
  let v_l : ℝ² → ℝ² := kelvinDisplacementField G ν x (planarRealBasis l)
  let F : ℝ² → ℝ² := realBettiCurrent G ν u v_l
  have hv_c2 : ContDiffOn ℝ 2 v_l (U \ {x}) := fun y hy ↦
    (contDiffAt_kelvinDisplacementField_right (n := 2) G ν (Ne.symm hy.2)
      (planarRealBasis l)).contDiffWithinAt
  have hF_c1 : ContDiffOn ℝ 1 F (U \ {x}) := by
    have hcur : F =
        (fun y ↦ realStressVecMul (realCauchyStress G ν u y) (v_l y)) -
          (fun y ↦ realStressVecMul (realCauchyStress G ν v_l y) (u y)) :=
      funext fun y ↦ realBettiCurrent_def G ν u v_l y
    rw [hcur]
    exact (contDiffOn_stressVecMul h1 h2 (hU.sdiff isClosed_singleton)
      (hu.mono sdiff_subset) hv_c2).sub
      (contDiffOn_stressVecMul h1 h2 (hU.sdiff isClosed_singleton) hv_c2 (hu.mono sdiff_subset))
  have hF_div : ∀ y ∈ D, y ≠ x → planarRealVecDiv F y = 0 := fun y hyD hyx ↦ by
    have hyU : y ∈ U := hsub (subset_closure hyD)
    exact planarRealVecDiv_realBettiCurrent_eq_zero_of_elasticOp_eq_zero
      (hu.contDiffAt (hU.mem_nhds hyU))
      (contDiffAt_kelvinDisplacementField_right (n := 2) G ν hyx.symm (planarRealBasis l))
      h1 h2 (hu_sol y hyD)
      (planeStrainElasticOp_kelvinDisplacementField_eq_zero hE h1 h2 h3 hyx.symm _)
  have houter_congr : EqOn
      (fun t ↦ (‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((kelvinDisplacementKernel G ν x (γ_ℝ t)).mulVec
            (WithLp.ofLp (realBoundaryTraction G ν (n_γ t) u (γ_ℝ t))))) l -
        (‖deriv γ_ℝ t‖ • WithLp.toLp 2
          ((kelvinTractionKernel ν x (γ_ℝ t) (n_γ t)).transpose.mulVec
            (WithLp.ofLp (u (γ_ℝ t))))) l)
      (fun t ↦ (TauCeti.Contour.jordanSign γ a b : ℝ) *
        (F (γ_ℝ t) 0 * (deriv γ t).im - F (γ_ℝ t) 1 * (deriv γ t).re))
      (uIcc a b) := fun t ht ↦ by
    have hyx : x ≠ γ_ℝ t := (hγx t ht).symm
    have hn := norm_deriv_smul_jordanOutwardUnitNormal γ a b t
    have htr_u := realBoundaryTraction_smul_normal G ν ‖deriv γ_ℝ t‖ (n_γ t) u (γ_ℝ t)
    have htk := kelvinTractionKernel_smul_normal ν ‖deriv γ_ℝ t‖ x (γ_ℝ t) (n_γ t)
    have htr_v := realBoundaryTraction_kelvinDisplacementField_eq hE h1 h2 h3 hyx
      (planarRealBasis l) (jordanFluxNormal γ a b t)
    have hsymU := fun i ↦ (isSymm_kelvinDisplacementKernel G ν x (γ_ℝ t)).apply l i
    have hv_apply (i : Fin 2) : v_l (γ_ℝ t) i = kelvinDisplacementKernel G ν x (γ_ℝ t) i l := by
      fin_cases l <;> simp [v_l, kelvinDisplacementField_apply, planarRealBasis_apply]
    have htv_apply (i : Fin 2) : realBoundaryTraction G ν (jordanFluxNormal γ a b t) v_l (γ_ℝ t) i =
        kelvinTractionKernel ν x (γ_ℝ t) (jordanFluxNormal γ a b t) i l := by
      rw [htr_v, toLp_mulVec_apply]
      fin_cases l <;> simp [planarRealBasis_apply]
    have hdot := bettiCurrent_dot_eq G ν u v_l (γ_ℝ t) (jordanFluxNormal γ a b t)
    dsimp only [F] at hdot ⊢
    rw [PiLp.smul_apply, PiLp.smul_apply, toLp_mulVec_apply, toLp_mulVec_apply,
      Matrix.transpose_apply, Matrix.transpose_apply, smul_eq_mul, smul_eq_mul]
    have h1_eq : ‖deriv γ_ℝ t‖ * (kelvinDisplacementKernel G ν x (γ_ℝ t) l 0 *
          realBoundaryTraction G ν (n_γ t) u (γ_ℝ t) 0 +
        kelvinDisplacementKernel G ν x (γ_ℝ t) l 1 *
          realBoundaryTraction G ν (n_γ t) u (γ_ℝ t) 1) =
        v_l (γ_ℝ t) 0 * realBoundaryTraction G ν (jordanFluxNormal γ a b t) u (γ_ℝ t) 0 +
        v_l (γ_ℝ t) 1 * realBoundaryTraction G ν (jordanFluxNormal γ a b t) u (γ_ℝ t) 1 := by
      have hs0 : kelvinDisplacementKernel G ν x (γ_ℝ t) l 0 =
          kelvinDisplacementKernel G ν x (γ_ℝ t) 0 l := (hsymU 0).symm
      have hs1 : kelvinDisplacementKernel G ν x (γ_ℝ t) l 1 =
          kelvinDisplacementKernel G ν x (γ_ℝ t) 1 l := (hsymU 1).symm
      rw [hs0, hs1, ← hv_apply 0, ← hv_apply 1, ← hn, htr_u]
      simp [PiLp.smul_apply]; ring
    have h2_eq : ‖deriv γ_ℝ t‖ * (kelvinTractionKernel ν x (γ_ℝ t) (n_γ t) 0 l * u (γ_ℝ t) 0 +
        kelvinTractionKernel ν x (γ_ℝ t) (n_γ t) 1 l * u (γ_ℝ t) 1) =
        u (γ_ℝ t) 0 * realBoundaryTraction G ν (jordanFluxNormal γ a b t) v_l (γ_ℝ t) 0 +
        u (γ_ℝ t) 1 * realBoundaryTraction G ν (jordanFluxNormal γ a b t) v_l (γ_ℝ t) 1 := by
      rw [htv_apply 0, htv_apply 1, ← hn, htk]; simp; ring
    rw [h1_eq, h2_eq, ← hdot]
    simp [jordanFluxNormal_def]; ring
  rw [intervalIntegral.integral_congr houter_congr, intervalIntegral.integral_const_mul]
  set I_outer := (TauCeti.Contour.jordanSign γ a b : ℝ) *
    ∫ t in a..b, F (γ_ℝ t) 0 * (deriv γ t).im - F (γ_ℝ t) 1 * (deriv γ t).re
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hD_open x hx
  let r₀ := δ / 2
  have hr₀_pos : 0 < r₀ := half_pos hδ_pos
  have hcb_D : closedBall x r₀ ⊆ D :=
    (closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
  have hcb_U : closedBall x r₀ ⊆ U := hcb_D.trans (subset_closure.trans hsub)
  let I_circ : ℝ → ℝ := fun ε ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ε * (F (x + ε • planarUnitCircle θ) 0 * Real.cos θ +
      F (x + ε • planarUnitCircle θ) 1 * Real.sin θ)
  have hI_eq : ∀ ε ∈ Ioo 0 r₀, I_circ ε = I_outer := fun ε hε ↦
    (planar_green_ac_flux_punctured_jordan hab hγ hclosed hinj hU hsub hx hε.1
      ((closedBall_subset_closedBall hε.2.le).trans hcb_D) hF_c1 hF_div).symm
  let I₁ : ℝ → ℝ := fun ε ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ε * (v_l (x + ε • planarUnitCircle θ) 0 *
        realBoundaryTraction G ν (planarUnitCircle θ) u (x + ε • planarUnitCircle θ) 0 +
      v_l (x + ε • planarUnitCircle θ) 1 *
        realBoundaryTraction G ν (planarUnitCircle θ) u (x + ε • planarUnitCircle θ) 1)
  let I₂ : ℝ → ℝ := fun ε ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ε * (u (x + ε • planarUnitCircle θ) 0 *
        kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 0 l +
      u (x + ε • planarUnitCircle θ) 1 *
        kelvinTractionKernel ν x (x + ε • planarUnitCircle θ) (planarUnitCircle θ) 1 l)
  have hI₁_tendsto : Tendsto I₁ (𝓝[>] 0) (𝓝 0) :=
    tendsto_small_circle_kelvin_displacement h1 h2 hU hu hr₀_pos hcb_U l
  have hI₂_tendsto : Tendsto I₂ (𝓝[>] 0) (𝓝 (-u x l)) :=
    tendsto_small_circle_kelvin_traction h3 hU hu hr₀_pos hcb_U l
  have hI_circ_eq : I_circ =ᶠ[𝓝[>] 0] fun ε ↦ I₁ ε - I₂ ε := by
    filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with ε hε
    let y : ℝ → ℝ² := fun θ ↦ x + ε • planarUnitCircle θ
    have hy_U : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), y θ ∈ U := fun θ _ ↦ hcb_U (by
      rw [mem_closedBall, dist_eq_norm, show y θ - x = ε • planarUnitCircle θ by simp [y],
        norm_smul, norm_planarUnitCircle, mul_one, Real.norm_of_nonneg hε.1.le]
      exact hε.2.le)
    have hy_ne : ∀ θ, x ≠ y θ := fun θ h ↦ by
      have h0 : ‖y θ - x‖ = 0 := by rw [← h, sub_self, norm_zero]
      rw [show y θ - x = ε • planarUnitCircle θ by simp [y], norm_smul, norm_planarUnitCircle,
        mul_one, Real.norm_of_nonneg hε.1.le] at h0
      linarith [hε.1]
    have hcongr_c : (fun θ ↦ ε * (F (y θ) 0 * Real.cos θ + F (y θ) 1 * Real.sin θ)) =
        fun θ ↦ ε * (v_l (y θ) 0 * realBoundaryTraction G ν (planarUnitCircle θ) u (y θ) 0 +
            v_l (y θ) 1 * realBoundaryTraction G ν (planarUnitCircle θ) u (y θ) 1) -
          ε * (u (y θ) 0 * kelvinTractionKernel ν x (y θ) (planarUnitCircle θ) 0 l +
            u (y θ) 1 * kelvinTractionKernel ν x (y θ) (planarUnitCircle θ) 1 l) := by
      ext θ
      have hdot := bettiCurrent_dot_eq G ν u v_l (y θ) (planarUnitCircle θ)
      have htv := realBoundaryTraction_kelvinDisplacementField_eq hE h1 h2 h3 (hy_ne θ)
        (planarRealBasis l) (planarUnitCircle θ)
      have htv_i (i : Fin 2) :
          realBoundaryTraction G ν (planarUnitCircle θ) v_l (y θ) i =
            kelvinTractionKernel ν x (y θ) (planarUnitCircle θ) i l := by
        dsimp [v_l]; rw [htv, toLp_mulVec_apply]
        fin_cases l <;> simp [planarRealBasis_apply]
      dsimp only [F]
      rw [show F (y θ) 0 * Real.cos θ + F (y θ) 1 * Real.sin θ =
          realBettiCurrent G ν u v_l (y θ) 0 * planarUnitCircle θ 0 +
            realBettiCurrent G ν u v_l (y θ) 1 * planarUnitCircle θ 1 from rfl,
        hdot, htv_i 0, htv_i 1]
      ring
    have hc_y : Continuous y :=
      continuous_const.add (continuous_planarUnitCircle.const_smul ε)
    have hi₁ : IntervalIntegrable
        (fun θ ↦ ε * (v_l (y θ) 0 * realBoundaryTraction G ν (planarUnitCircle θ) u (y θ) 0 +
          v_l (y θ) 1 * realBoundaryTraction G ν (planarUnitCircle θ) u (y θ) 1))
        volume 0 (2 * Real.pi) := by
      have hc_v (i : Fin 2) : Continuous fun θ ↦ v_l (y θ) i :=
        continuous_iff_continuousAt.mpr fun θ ↦
          (contDiffAt_planarCoord (contDiffAt_kelvinDisplacementField_right (n := 1) G ν
            (hy_ne θ) (planarRealBasis l)) i).continuousAt.comp hc_y.continuousAt
      have hc_tr (i : Fin 2) : ContinuousOn
          (fun θ ↦ realBoundaryTraction G ν (planarUnitCircle θ) u (y θ) i)
          (uIcc 0 (2 * Real.pi)) := by
        have htr_eq : (fun θ ↦ realBoundaryTraction G ν (planarUnitCircle θ) u (y θ) i) =
            fun θ ↦ realCauchyStress G ν u (y θ) i 0 * Real.cos θ +
              realCauchyStress G ν u (y θ) i 1 * Real.sin θ := by
          ext θ; simp [realBoundaryTraction_apply]
        rw [htr_eq]
        exact (((contDiffOn_realCauchyStress_entry E h1 h2 hU hu i 0).continuousOn.comp
          hc_y.continuousOn hy_U).mul Real.continuous_cos.continuousOn).add
          (((contDiffOn_realCauchyStress_entry E h1 h2 hU hu i 1).continuousOn.comp
            hc_y.continuousOn hy_U).mul Real.continuous_sin.continuousOn)
      exact (continuousOn_const.mul (((hc_v 0).continuousOn.mul (hc_tr 0)).add
        ((hc_v 1).continuousOn.mul (hc_tr 1)))).intervalIntegrable
    have hi₂ : IntervalIntegrable
        (fun θ ↦ ε * (u (y θ) 0 * kelvinTractionKernel ν x (y θ) (planarUnitCircle θ) 0 l +
          u (y θ) 1 * kelvinTractionKernel ν x (y θ) (planarUnitCircle θ) 1 l))
        volume 0 (2 * Real.pi) := by
      have hcu (i : Fin 2) : ContinuousOn (fun θ ↦ u (y θ) i) (uIcc 0 (2 * Real.pi)) :=
        ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).continuous.comp_continuousOn hu.continuousOn).comp
          hc_y.continuousOn hy_U
      have hct (i : Fin 2) := continuous_circle_kelvinTractionKernel ν x hε.1 i l
      have heq_i₂ : (fun θ ↦ ε * (u (y θ) 0 *
            kelvinTractionKernel ν x (y θ) (planarUnitCircle θ) 0 l +
          u (y θ) 1 * kelvinTractionKernel ν x (y θ) (planarUnitCircle θ) 1 l)) =
          fun θ ↦ u (y θ) 0 * (ε * kelvinTractionKernel ν x (y θ) (planarUnitCircle θ) 0 l) +
            u (y θ) 1 * (ε * kelvinTractionKernel ν x (y θ) (planarUnitCircle θ) 1 l) := by
        ext θ; ring
      rw [heq_i₂]
      exact ((hcu 0).mul (hct 0).continuousOn).intervalIntegrable.add
        ((hcu 1).mul (hct 1).continuousOn).intervalIntegrable
    change (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ε * (F (y θ) 0 * Real.cos θ + F (y θ) 1 * Real.sin θ)) = I₁ ε - I₂ ε
    rw [hcongr_c, intervalIntegral.integral_sub hi₁ hi₂]
  have hI_circ_lim : Tendsto I_circ (𝓝[>] 0) (𝓝 (u x l)) := by
    have hsub_lim := hI₁_tendsto.sub hI₂_tendsto
    rw [zero_sub, neg_neg] at hsub_lim
    exact hsub_lim.congr' hI_circ_eq.symm
  have hI_circ_const : Tendsto I_circ (𝓝[>] 0) (𝓝 I_outer) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with ε hε; exact (hI_eq ε hε).symm)
  exact tendsto_nhds_unique hI_circ_lim hI_circ_const

/-- **Somigliana's Identity on Euclidean Disks `Metric.ball x₀ R`** (Section 3, Eq. (4)):
specialization of `somigliana_identity_jordan` to `circleMap (planarComplexEquiv x₀) R` (`R > 0`),
where `‖γ'(θ)‖ = R` and outward normal is `planarUnitCircle θ`. -/
theorem somigliana_identity_ball {x₀ : ℝ²} {R E ν : ℝ} (hR : 0 < R) (hE : E ≠ 0)
    (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) (h3 : 1 - ν ≠ 0) {U : Set ℝ²} (hU : IsOpen U)
    (hsub : closedBall x₀ R ⊆ U) {u : ℝ² → ℝ²} (hu : ContDiffOn ℝ 2 u U)
    (hu_sol : ∀ y ∈ ball x₀ R, planeStrainElasticOp E ν u y = 0)
    {x : ℝ²} (hx : x ∈ ball x₀ R) :
    let G := shearModulus E ν
    u x =
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        R • WithLp.toLp 2
          ((kelvinDisplacementKernel G ν x (x₀ + R • planarUnitCircle θ)).mulVec
            (WithLp.ofLp (realBoundaryTraction G ν (planarUnitCircle θ) u
              (x₀ + R • planarUnitCircle θ))))) -
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        R • WithLp.toLp 2
          ((kelvinTractionKernel ν x (x₀ + R • planarUnitCircle θ)
              (planarUnitCircle θ)).transpose.mulVec
            (WithLp.ofLp (u (x₀ + R • planarUnitCircle θ))))) := by
  let γ := circleMap (planarComplexEquiv x₀) R
  have hD := planarJordanInterior_circleMap x₀ hR
  have hcl : closure (planarJordanInterior γ 0 (2 * Real.pi)) = closedBall x₀ R := by
    rw [hD, closure_ball x₀ hR.ne']
  have hclosed : γ 0 = γ (2 * Real.pi) := by
    simpa [γ] using (periodic_circleMap (planarComplexEquiv x₀) R 0).symm
  have hsom := somigliana_identity_jordan Real.two_pi_pos
    (TauCeti.absolutelyContinuousOnInterval_circleMap _ R 0 (2 * Real.pi))
    hclosed (injOn_circleMap_of_abs_sub_le' hR.ne' (by simp))
    hE h1 h2 h3 hU (hcl.symm ▸ hsub) hu (hD.symm ▸ hu_sol) (hD.symm ▸ hx)
  have hnorm_d (θ : ℝ) : ‖deriv (fun s ↦ planarComplexEquiv.symm (γ s)) θ‖ = R := by
    rw [norm_deriv_planarComplexEquiv_symm_comp, deriv_circleMap, norm_mul, Complex.norm_I,
      mul_one, norm_circleMap_zero, abs_of_pos hR]
  rw [hsom]
  congr 1
  · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only
    rw [hnorm_d θ, planarComplexEquiv_symm_circleMap, jordanOutwardUnitNormal_circleMap x₀ hR]
  · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only
    rw [hnorm_d θ, planarComplexEquiv_symm_circleMap, jordanOutwardUnitNormal_circleMap x₀ hR]

end Papers.arxiv_2602_23703
