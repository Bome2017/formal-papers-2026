module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bosquez, Erick Pastén, Mauricio
   Cataldo, Norman Cruz, "On the geometrical and dynamical distinction between Unimodular and
   General Relativistic wormholes", arXiv:2607.19657 (v2), https://arxiv.org/abs/2607.19657.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_19657.WormholeParameters
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Equatorial Spatial Slice Geometry and Euclidean Embedding vs Proper Distance

This module formalizes Appendix A.1 of `arXiv:2607.19657v2`:

1. **Two-dimensional constant-time equatorial spatial slice** (`t = const, θ = π/2`):
   equipped with the Riemannian metric `ds² = dr² / f(r) + r² dφ²` on `r > r₀`, orthonormal frame
   `e_r = √f(r) ∂_r`, `e_φ = (1/r) ∂_φ`, Levi-Civita connection, Ricci tensor, and scalar curvature
   `ℛ(r, ξ) = (r / r₀) ^ ξ * ξ / r² < 0`.
2. **Euclidean embedding vs proper radial distance (with source repairs)**:
   - Exact Euclidean embedding slope `embeddingHeightDeriv` (`1 + (dz/dr)² = 1 / f(r)`), exact
     `ξ = -1` (Flamm paraboloid) and `ξ = -2` profiles, and refutation of Eq. `(A.2)`.
   - Proper radial distance `properDist` via Gauss's `₂F₁(1/2, 1/ξ; 1 + 1/ξ; (r/r₀)^ξ)` with
     repaired throat constant `r₀ * √π * Γ(1 + 1/ξ) / Γ(1/2 + 1/ξ)` (fixing Eq. `(A.4)`),
     derivative `1 / √f(r)`, Gauss `z = 1` summation, and `r → r₀⁺` limit `0`.
   - Elementary `ξ = -1` proper distance `properDistNegOne`, derivative, `r → r₀⁺` limit `0`,
     and refutations of `l(r) = ± z(r)` in Eq. `(A.19)`.
-/

public section

open Bundle CovariantDerivative Filter Manifold TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Nat Topology

noncomputable section

namespace Papers.arxiv_2607_19657

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Radial Metric Factor Properties and Equatorial Slice Chart -/

theorem radialMetricFactor_pos {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0) (hr : r₀ < r) :
    0 < radialMetricFactor r₀ ξ r := by
  rw [radialMetricFactor_def, sub_pos]
  simpa using Real.rpow_lt_rpow_of_neg zero_lt_one ((one_lt_div hr₀).mpr hr) hxi

theorem radialMetricFactor_lt_one {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    radialMetricFactor r₀ ξ r < 1 := by
  rw [radialMetricFactor_def, sub_lt_self_iff]
  exact Real.rpow_pos_of_pos (div_pos hr hr₀) ξ

theorem radialMetricFactor_nonneg {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ ≤ 0) (hr : r₀ ≤ r) :
    0 ≤ radialMetricFactor r₀ ξ r := by
  rw [radialMetricFactor_def, sub_nonneg]
  exact Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hr₀).mpr hr) hxi

@[simp] theorem radialMetricFactor_throat {r₀ ξ : ℝ} (hr₀ : 0 < r₀) :
    radialMetricFactor r₀ ξ r₀ = 0 := by
  rw [radialMetricFactor_def, div_self hr₀.ne', Real.one_rpow, sub_self]

theorem radialMetricFactor_neg_one (r₀ r : ℝ) :
    radialMetricFactor r₀ (-1) r = 1 - r₀ / r := by
  rw [radialMetricFactor_def, Real.rpow_neg_one, inv_div]

theorem radialMetricFactor_neg_two (r₀ r : ℝ) :
    radialMetricFactor r₀ (-2) r = 1 - (r₀ / r) ^ 2 := by
  rw [radialMetricFactor_def, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
    zpow_neg, show (r / r₀) ^ (2 : ℤ) = (r / r₀) ^ (2 : ℕ) by norm_cast, ← inv_pow, inv_div]

/-- Open coordinate chart `{(r, φ) ∈ ℝ² | r₀ < r}` for the constant-time equatorial slice. -/
def equatorialSliceChart (r₀ : ℝ) : Opens E₂ :=
  ⟨{x | r₀ < x 0},
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ).continuous⟩

theorem equatorialSliceChart_def (r₀ : ℝ) :
    equatorialSliceChart r₀ = ⟨{x | r₀ < x 0},
      isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ).continuous⟩ := by
  rfl

@[simp] theorem mem_equatorialSliceChart (r₀ : ℝ) (x : E₂) :
    x ∈ equatorialSliceChart r₀ ↔ r₀ < x 0 :=
  Iff.rfl

theorem nonempty_equatorialSliceChart (r₀ : ℝ) :
    (equatorialSliceChart r₀ : Set E₂).Nonempty :=
  ⟨(r₀ + 1) • EuclideanSpace.single 0 1, by
    change r₀ < ((r₀ + 1) • EuclideanSpace.single 0 (1 : ℝ)) 0; simp⟩

/-! ### 2. Riemannian Metric, Orthonormal Frame, and Curvature on the Equatorial Slice -/

private lemma contDiffAt_radialMetricFactor {r₀ ξ : ℝ} (hr₀ : 0 < r₀) {x : E₂}
    (hx : r₀ < x 0) (n : ℕ∞ω) :
    ContDiffAt ℝ n (fun y : E₂ ↦ radialMetricFactor r₀ ξ (y 0)) x := by
  have hp₀ : ContDiffAt ℝ n (fun y : E₂ ↦ y 0) x :=
    (EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ).contDiff.contDiffAt
  have hrpow : ContDiffAt ℝ n (fun y : E₂ ↦ (y 0 / r₀) ^ ξ) x :=
    (hp₀.div_const r₀).rpow_const_of_ne (div_pos (hr₀.trans hx) hr₀).ne'
  rw [show (fun y : E₂ ↦ radialMetricFactor r₀ ξ (y 0)) = fun y ↦ 1 - (y 0 / r₀) ^ ξ from
    funext fun y ↦ radialMetricFactor_def r₀ ξ (y 0)]
  exact contDiffAt_const.sub hrpow

private def sliceBilin (r₀ ξ : ℝ) (x : E₂) : E₂ →L[ℝ] E₂ →L[ℝ] ℝ :=
  (1 / radialMetricFactor r₀ ξ (x 0)) •
      ((EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ).smulRight (EuclideanSpace.proj 0)) +
    (x 0 ^ 2) •
      ((EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℝ] ℝ).smulRight (EuclideanSpace.proj 1))

private lemma sliceBilin_apply (r₀ ξ : ℝ) (x u v : E₂) :
    sliceBilin r₀ ξ x u v =
      (1 / radialMetricFactor r₀ ξ (x 0)) * u 0 * v 0 + x 0 ^ 2 * u 1 * v 1 := by
  simp only [sliceBilin, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]; ring

private lemma contDiffAt_smul_proj_smulRight (i : Fin 2) {c : E₂ → ℝ} {x : E₂}
    (hc : ContDiffAt ℝ ∞ c x) :
    ContDiffAt ℝ ∞ (fun y : E₂ ↦ c y •
      ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i))) x := by
  let p : E₂ →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hp : ContDiffAt ℝ ∞ (fun y : E₂ ↦ c y • p) x := by
    have hlin : IsBoundedLinearMap ℝ (fun t : ℝ ↦ t • p) :=
      { map_add := fun a b ↦ add_smul a b p
        map_smul := fun a b ↦ mul_smul a b p
        bound := ⟨‖p‖ + 1, by positivity, fun t ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)⟩ }
    exact hlin.contDiff.contDiffAt.comp x hc
  have hsr : ContDiffAt ℝ ∞ (fun y : E₂ ↦ (c y • p).smulRight p) x :=
    hp.smulRight (contDiffAt_const (𝕜 := ℝ) (c := p))
  refine hsr.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  ext u v
  simp [p, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_assoc]

private lemma contDiffAt_sliceBilin {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    {x : E₂} (hx : r₀ < x 0) :
    ContDiffAt ℝ ∞ (sliceBilin r₀ ξ) x := by
  have hp₀ : ContDiffAt ℝ ∞ (fun y : E₂ ↦ y 0) x :=
    (EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ).contDiff.contDiffAt
  have hinv : ContDiffAt ℝ ∞ (fun y : E₂ ↦ 1 / radialMetricFactor r₀ ξ (y 0)) x :=
    contDiffAt_const.div (contDiffAt_radialMetricFactor hr₀ hx ∞)
      (radialMetricFactor_pos hr₀ hxi hx).ne'
  exact (contDiffAt_smul_proj_smulRight 0 hinv).add
    (contDiffAt_smul_proj_smulRight 1 (hp₀.pow 2))

/-- Riemannian metric `ds² = dr² / f(r) + r² dφ²` on the equatorial slice `r > r₀`. -/
def sliceMetric {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E₂) ∞ E₂
      (fun x : equatorialSliceChart r₀ ↦ TangentSpace 𝓘(ℝ, E₂) x) where
  inner x :=
    let e := tangentSpaceCastModel 𝓘(ℝ, E₂) x
    e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (sliceBilin r₀ ξ x.1)
  symm x v w := by
    simp only [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.refl_apply, sliceBilin_apply]; ring
  pos x v hv := by
    simp only [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.refl_apply, sliceBilin_apply]
    have hf := radialMetricFactor_pos hr₀ hxi x.2
    have hr := hr₀.trans x.2
    let e := tangentSpaceCastModel 𝓘(ℝ, E₂) x
    have hcoord : e v 0 ≠ 0 ∨ e v 1 ≠ 0 := by
      by_contra h; push Not at h
      exact (e.map_ne_zero_iff.mpr hv) (by ext i; fin_cases i <;> simp [h.1, h.2])
    have h0_nn : 0 ≤ 1 / radialMetricFactor r₀ ξ (x.1 0) * e v 0 * e v 0 := by
      rw [mul_assoc]; exact mul_nonneg (one_div_pos.mpr hf).le (mul_self_nonneg _)
    have h1_nn : 0 ≤ x.1 0 ^ 2 * e v 1 * e v 1 := by
      rw [mul_assoc]; exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    rcases hcoord with h0 | h1
    · rw [mul_assoc]; exact add_pos_of_pos_of_nonneg (mul_pos (one_div_pos.mpr hf)
        (mul_self_pos.mpr h0)) h1_nn
    · rw [mul_assoc (x.1 0 ^ 2)]; exact add_pos_of_nonneg_of_pos h0_nn
        (mul_pos (sq_pos_of_pos hr) (mul_self_pos.mpr h1))
  isVonNBounded x := by
    have hf := radialMetricFactor_pos hr₀ hxi x.2
    set C : ℝ := min (1 / radialMetricFactor r₀ ξ (x.1 0)) (x.1 0 ^ 2)
    have hC : 0 < C := lt_min (one_div_pos.mpr hf) (sq_pos_of_pos (hr₀.trans x.2))
    let e := tangentSpaceCastModel 𝓘(ℝ, E₂) x
    refine ((NormedSpace.isVonNBounded_ball ℝ E₂ √(1 / C)).image
      e.symm.toContinuousLinearMap).subset ?_
    intro v hv
    refine ⟨e v, ?_, e.symm_apply_apply v⟩
    have hv' : (1 / radialMetricFactor r₀ ξ (x.1 0)) * (e v 0) ^ 2 +
        x.1 0 ^ 2 * (e v 1) ^ 2 < 1 := by
      simpa [ContinuousLinearEquiv.arrowCongr_apply, sliceBilin_apply, e, sq, mul_assoc] using hv
    have hsq : ‖e v‖ ^ 2 = (e v 0) ^ 2 + (e v 1) ^ 2 := by
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) (e v)
    have hbd : C * ‖e v‖ ^ 2 ≤ (1 / radialMetricFactor r₀ ξ (x.1 0)) * (e v 0) ^ 2 +
        x.1 0 ^ 2 * (e v 1) ^ 2 := by
      rw [hsq, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    rw [Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _), lt_div_iff₀' hC]
    linarith
  contMDiff := by
    intro x; rw [contMDiffAt_section_iff]
    refine (contMDiffAt_openChartScalar (contDiffAt_sliceBilin hr₀ hxi x.2)).congr_of_eventuallyEq
      ?_
    filter_upwards [
      (trivializationAt E₂ (TangentSpace 𝓘(ℝ, E₂) : equatorialSliceChart r₀ → Type _)
        x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E₂ _ x),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, E₂)) x] with y hyU hsymm
    have hsymm' (z : E₂) : (trivializationAt E₂
        (TangentSpace 𝓘(ℝ, E₂) : equatorialSliceChart r₀ → Type _) x).symm y z =
        (tangentSpaceCastModel 𝓘(ℝ, E₂) y).symm z := by
      have hz := hsymm z
      rwa [TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TangentBundle.symmL_model_space,
        Trivialization.symmL_apply _ hyU] at hz
    ext v w
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ hyU hyU (Set.mem_univ y)]
    simp [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization, hsymm',
      ContinuousLinearEquiv.arrowCongr_apply]

@[simp] theorem sliceMetric_inner {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) (u v : TangentSpace 𝓘(ℝ, E₂) x) :
    (sliceMetric hr₀ hxi).inner x u v =
      (1 / radialMetricFactor r₀ ξ (x.1 0)) * tangentSpaceCastModel 𝓘(ℝ, E₂) x u 0 *
          tangentSpaceCastModel 𝓘(ℝ, E₂) x v 0 +
        (x.1 0) ^ 2 * tangentSpaceCastModel 𝓘(ℝ, E₂) x u 1 *
          tangentSpaceCastModel 𝓘(ℝ, E₂) x v 1 := by
  simp only [sliceMetric, ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.refl_apply, sliceBilin_apply]

/-- Unit radial frame vector field `e_r = √f(r) ∂_r` on `equatorialSliceChart r₀`. -/
def sliceFrameR (r₀ ξ : ℝ) :
    Π x : equatorialSliceChart r₀, TangentSpace 𝓘(ℝ, E₂) x :=
  openChartVecField (equatorialSliceChart r₀)
    fun x ↦ Real.sqrt (radialMetricFactor r₀ ξ (x 0)) • EuclideanSpace.single 0 1

/-- Unit angular frame vector field `e_φ = (1 / r) ∂_φ` on `equatorialSliceChart r₀`. -/
def sliceFramePhi (r₀ : ℝ) :
    Π x : equatorialSliceChart r₀, TangentSpace 𝓘(ℝ, E₂) x :=
  openChartVecField (equatorialSliceChart r₀)
    fun x ↦ (x 0)⁻¹ • EuclideanSpace.single 1 1

theorem sliceFrameR_def (r₀ ξ : ℝ) :
    sliceFrameR r₀ ξ = openChartVecField (equatorialSliceChart r₀)
      (fun x ↦ Real.sqrt (radialMetricFactor r₀ ξ (x 0)) • EuclideanSpace.single 0 1) := by
  rfl

theorem sliceFramePhi_def (r₀ : ℝ) :
    sliceFramePhi r₀ = openChartVecField (equatorialSliceChart r₀)
      (fun x ↦ (x 0)⁻¹ • EuclideanSpace.single 1 1) := by
  rfl

@[simp] theorem sliceFrameR_apply (r₀ ξ : ℝ) (x : equatorialSliceChart r₀) :
    sliceFrameR r₀ ξ x = (tangentSpaceCastModel 𝓘(ℝ, E₂) x).symm
      (Real.sqrt (radialMetricFactor r₀ ξ (x.1 0)) • EuclideanSpace.single 0 1) := by
  rw [sliceFrameR_def, openChartVecField_apply]; rfl

@[simp] theorem sliceFramePhi_apply (r₀ : ℝ) (x : equatorialSliceChart r₀) :
    sliceFramePhi r₀ x = (tangentSpaceCastModel 𝓘(ℝ, E₂) x).symm
      ((x.1 0)⁻¹ • EuclideanSpace.single 1 1) := by
  rw [sliceFramePhi_def, openChartVecField_apply]; rfl

theorem contMDiff_sliceFrameR {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0) :
    CMDiff ∞ (T% (sliceFrameR r₀ ξ)) := by
  refine contMDiff_openChartVecField fun x hx ↦ ?_
  have hs := (Real.contDiffAt_sqrt (radialMetricFactor_pos hr₀ hxi hx).ne').comp x
    (contDiffAt_radialMetricFactor hr₀ hx ∞)
  exact hs.smul (contDiffAt_const (𝕜 := ℝ) (c := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))

theorem contMDiff_sliceFramePhi {r₀ : ℝ} (hr₀ : 0 < r₀) :
    CMDiff ∞ (T% (sliceFramePhi r₀)) := by
  refine contMDiff_openChartVecField fun x hx ↦ ?_
  have hp₀ : ContDiffAt ℝ ∞ (fun y : E₂ ↦ y 0) x :=
    (EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ).contDiff.contDiffAt
  exact (hp₀.inv (hr₀.trans hx).ne').smul
    (contDiffAt_const (𝕜 := ℝ) (c := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))

theorem sliceMetric_inner_frameR_frameR {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    (sliceMetric hr₀ hxi).inner x (sliceFrameR r₀ ξ x) (sliceFrameR r₀ ξ x) = 1 := by
  have hf := radialMetricFactor_pos hr₀ hxi x.2
  simp only [sliceMetric_inner, sliceFrameR_apply, ContinuousLinearEquiv.apply_symm_apply,
    PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, ↓reduceIte, mul_one, Fin.reduceEq, mul_zero,
    add_zero]
  rw [mul_assoc, Real.mul_self_sqrt hf.le, one_div_mul_cancel hf.ne']

theorem sliceMetric_inner_frameR_framePhi {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    (sliceMetric hr₀ hxi).inner x (sliceFrameR r₀ ξ x) (sliceFramePhi r₀ x) = 0 := by
  simp

theorem sliceMetric_inner_framePhi_frameR {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    (sliceMetric hr₀ hxi).inner x (sliceFramePhi r₀ x) (sliceFrameR r₀ ξ x) = 0 := by
  simp

theorem sliceMetric_inner_framePhi_framePhi {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    (sliceMetric hr₀ hxi).inner x (sliceFramePhi r₀ x) (sliceFramePhi r₀ x) = 1 := by
  have hr := hr₀.trans x.2
  simp only [sliceMetric_inner, sliceFramePhi_apply, ContinuousLinearEquiv.apply_symm_apply,
    PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte, mul_zero,
    mul_one, zero_add]
  field_simp [hr.ne']

/-- Orthonormal basis `(e_r, e_φ)` of `T_x M` with `sliceMetric` installed as `RiemannianBundle`. -/
def sliceOrthonormalBasis {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    let _ : RiemannianBundle (fun y : equatorialSliceChart r₀ ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
      ⟨(sliceMetric hr₀ hxi).toRiemannianMetric⟩
    OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, E₂) x) :=
  let _ : RiemannianBundle (fun y : equatorialSliceChart r₀ ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
    ⟨(sliceMetric hr₀ hxi).toRiemannianMetric⟩
  OrthonormalBasis.mk
    (v := ![sliceFrameR r₀ ξ x, sliceFramePhi r₀ x])
    (orthonormal_iff_ite.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;> change (sliceMetric hr₀ hxi).inner x _ _ = _
      · exact sliceMetric_inner_frameR_frameR hr₀ hxi x
      · exact sliceMetric_inner_frameR_framePhi hr₀ hxi x
      · exact sliceMetric_inner_framePhi_frameR hr₀ hxi x
      · exact sliceMetric_inner_framePhi_framePhi hr₀ hxi x)
    (by
      rw [top_le_iff, Submodule.eq_top_iff']; intro v
      have hf := radialMetricFactor_pos hr₀ hxi x.2
      have hr := hr₀.trans x.2
      let e := tangentSpaceCastModel 𝓘(ℝ, E₂) x
      have hrep : v = (e v 0 / Real.sqrt (radialMetricFactor r₀ ξ (x.1 0))) • sliceFrameR r₀ ξ x +
          (e v 1 * x.1 0) • sliceFramePhi r₀ x := by
        apply e.injective
        ext i; fin_cases i <;> simp [e, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hf).ne', hr.ne']
      rw [hrep]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

@[simp] theorem sliceOrthonormalBasis_zero {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    sliceOrthonormalBasis hr₀ hxi x 0 = sliceFrameR r₀ ξ x := by
  simp [sliceOrthonormalBasis]

@[simp] theorem sliceOrthonormalBasis_one {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    sliceOrthonormalBasis hr₀ hxi x 1 = sliceFramePhi r₀ x := by
  simp [sliceOrthonormalBasis]

private lemma eq_sliceFrame_expansion {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) (v : TangentSpace 𝓘(ℝ, E₂) x) :
    v = (sliceMetric hr₀ hxi).inner x v (sliceFrameR r₀ ξ x) • sliceFrameR r₀ ξ x +
      (sliceMetric hr₀ hxi).inner x v (sliceFramePhi r₀ x) • sliceFramePhi r₀ x := by
  let _ : RiemannianBundle (fun y : equatorialSliceChart r₀ ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
    ⟨(sliceMetric hr₀ hxi).toRiemannianMetric⟩
  have hsum := ((sliceOrthonormalBasis hr₀ hxi x).sum_repr' v).symm
  rw [Fin.sum_univ_two, sliceOrthonormalBasis_zero, sliceOrthonormalBasis_one] at hsum
  refine hsum.trans ?_
  simp only [Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle]
  rw [(sliceMetric hr₀ hxi).symm x (sliceFrameR r₀ ξ x) v,
    (sliceMetric hr₀ hxi).symm x (sliceFramePhi r₀ x) v]

theorem mlieBracket_sliceFrameR_sliceFramePhi {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    mlieBracket 𝓘(ℝ, E₂) (sliceFrameR r₀ ξ) (sliceFramePhi r₀) x =
      -(Real.sqrt (radialMetricFactor r₀ ξ (x.1 0)) / x.1 0) • sliceFramePhi r₀ x := by
  let V_r : E₂ → E₂ := fun y ↦
    Real.sqrt (radialMetricFactor r₀ ξ (y 0)) • EuclideanSpace.single 0 1
  let V_φ : E₂ → E₂ := fun y ↦ (y 0)⁻¹ • EuclideanSpace.single 1 1
  have hr := hr₀.trans x.2; have hf := radialMetricFactor_pos hr₀ hxi x.2
  have hp₀ : ContDiffAt ℝ 1 (fun y : E₂ ↦ y 0) x.1 :=
    (EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ).contDiff.contDiffAt
  have hV_r : ContDiffAt ℝ 1 V_r x.1 :=
    ((Real.contDiffAt_sqrt hf.ne').comp x.1 (contDiffAt_radialMetricFactor hr₀ x.2 1)).smul
      (contDiffAt_const (𝕜 := ℝ) (c := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
  have hV_φ : ContDiffAt ℝ 1 V_φ x.1 :=
    (hp₀.inv hr.ne').smul
      (contDiffAt_const (𝕜 := ℝ) (c := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hp₀_der : HasFDerivAt (fun z : E₂ ↦ z 0)
      (EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ) x.1 :=
    (EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ).hasFDerivAt
  have hVφ_der : HasFDerivAt V_φ
      (((-(x.1 0 ^ 2)⁻¹) • (EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single 1 1)) x.1 :=
    ((hasDerivAt_inv hr.ne').comp_hasFDerivAt x.1 hp₀_der).smul_const _
  have hVr_der : HasFDerivAt V_r
      ((((-ξ * (x.1 0 / r₀) ^ ξ / x.1 0) /
          (2 * Real.sqrt (radialMetricFactor r₀ ξ (x.1 0)))) •
        (EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single 0 1)) x.1 :=
    ((HasDerivAt.sqrt (hasDerivAt_radialMetricFactor hr₀ hr) hf.ne').comp_hasFDerivAt x.1
      hp₀_der).smul_const _
  apply (tangentSpaceCastModel 𝓘(ℝ, E₂) x).injective
  rw [map_smul, sliceFramePhi_apply, ContinuousLinearEquiv.apply_symm_apply]
  change (mlieBracket 𝓘(ℝ, E₂) (openChartVecField (equatorialSliceChart r₀) V_r)
    (openChartVecField (equatorialSliceChart r₀) V_φ) x : E₂) = _
  rw [mlieBracket_openChartVecField hV_r hV_φ, hVφ_der.fderiv, hVr_der.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, V_r, V_φ, PiLp.smul_apply, PiLp.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, mul_zero, zero_smul, sub_zero]
  rw [mul_one, smul_smul]
  change ((-(x.1 0 ^ 2)⁻¹ * Real.sqrt (radialMetricFactor r₀ ξ (x.1 0))) •
      (EuclideanSpace.single 1 1 : E₂) : E₂) =
    ((-(Real.sqrt (radialMetricFactor r₀ ξ (x.1 0)) / x.1 0) * (x.1 0)⁻¹) •
      (EuclideanSpace.single 1 1 : E₂) : E₂)
  congr 1; field_simp [hr.ne']

theorem mlieBracket_sliceFramePhi_sliceFrameR {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    mlieBracket 𝓘(ℝ, E₂) (sliceFramePhi r₀) (sliceFrameR r₀ ξ) x =
      (Real.sqrt (radialMetricFactor r₀ ξ (x.1 0)) / x.1 0) • sliceFramePhi r₀ x := by
  rw [mlieBracket_swap_apply, mlieBracket_sliceFrameR_sliceFramePhi hr₀ hxi x, neg_smul, neg_neg]

private lemma inner_leviCivita_sliceFrame_eq {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (X Y Z : Π x : equatorialSliceChart r₀, TangentSpace 𝓘(ℝ, E₂) x) {cYZ cZX cXY : ℝ}
    (hYZ : ∀ y, (sliceMetric hr₀ hxi).inner y (Y y) (Z y) = cYZ)
    (hZX : ∀ y, (sliceMetric hr₀ hxi).inner y (Z y) (X y) = cZX)
    (hXY : ∀ y, (sliceMetric hr₀ hxi).inner y (X y) (Y y) = cXY)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (x : equatorialSliceChart r₀) :
    let _ : RiemannianBundle (fun y : equatorialSliceChart r₀ ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
      ⟨(sliceMetric hr₀ hxi).toRiemannianMetric⟩
    (sliceMetric hr₀ hxi).inner x
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂) (equatorialSliceChart r₀) Y x (X x))
        (Z x) =
      ((sliceMetric hr₀ hxi).inner x (mlieBracket 𝓘(ℝ, E₂) X Y x) (Z x) -
        (sliceMetric hr₀ hxi).inner x (mlieBracket 𝓘(ℝ, E₂) X Z x) (Y x) -
        (sliceMetric hr₀ hxi).inner x (mlieBracket 𝓘(ℝ, E₂) Y Z x) (X x)) / 2 := by
  intro _
  have h2 := two_inner_leviCivitaConnection_eq_koszul (I := 𝓘(ℝ, E₂))
    (M := equatorialSliceChart r₀) (x := x)
    (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
    (hZ.mdifferentiable (by simp) x)
  rw [TauCeti.Manifold.koszul_apply,
    show (fun y ↦ inner ℝ (Y y) (Z y)) = fun _ ↦ cYZ from funext hYZ,
    show (fun y ↦ inner ℝ (Z y) (X y)) = fun _ ↦ cZX from funext hZX,
    show (fun y ↦ inner ℝ (X y) (Y y)) = fun _ ↦ cXY from funext hXY] at h2
  simp only [mvfderiv_const, zero_apply, add_zero, sub_zero, zero_add,
    Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle] at h2
  linarith

theorem leviCivitaConnection_sliceFrameR_sliceFrameR {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    let _ : RiemannianBundle (fun y : equatorialSliceChart r₀ ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
      ⟨(sliceMetric hr₀ hxi).toRiemannianMetric⟩
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂) (equatorialSliceChart r₀)
        (sliceFrameR r₀ ξ) x (sliceFrameR r₀ ξ x) = 0 := by
  intro _
  have hR := contMDiff_sliceFrameR hr₀ hxi; have hP := contMDiff_sliceFramePhi hr₀
  rw [eq_sliceFrame_expansion hr₀ hxi x (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂)
    (equatorialSliceChart r₀) (sliceFrameR r₀ ξ) x (sliceFrameR r₀ ξ x))]
  rw [inner_leviCivita_sliceFrame_eq hr₀ hxi (sliceFrameR r₀ ξ) (sliceFrameR r₀ ξ)
      (sliceFrameR r₀ ξ) (sliceMetric_inner_frameR_frameR hr₀ hxi)
      (sliceMetric_inner_frameR_frameR hr₀ hxi) (sliceMetric_inner_frameR_frameR hr₀ hxi)
      hR hR hR x,
    inner_leviCivita_sliceFrame_eq hr₀ hxi (sliceFrameR r₀ ξ) (sliceFrameR r₀ ξ)
      (sliceFramePhi r₀) (sliceMetric_inner_frameR_framePhi hr₀ hxi)
      (sliceMetric_inner_framePhi_frameR hr₀ hxi) (sliceMetric_inner_frameR_frameR hr₀ hxi)
      hR hR hP x]
  simp [mlieBracket_sliceFrameR_sliceFramePhi hr₀ hxi]

theorem leviCivitaConnection_sliceFrameR_sliceFramePhi {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    let _ : RiemannianBundle (fun y : equatorialSliceChart r₀ ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
      ⟨(sliceMetric hr₀ hxi).toRiemannianMetric⟩
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂) (equatorialSliceChart r₀)
        (sliceFramePhi r₀) x (sliceFrameR r₀ ξ x) = 0 := by
  intro _
  have hR := contMDiff_sliceFrameR hr₀ hxi; have hP := contMDiff_sliceFramePhi hr₀
  rw [eq_sliceFrame_expansion hr₀ hxi x (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂)
    (equatorialSliceChart r₀) (sliceFramePhi r₀) x (sliceFrameR r₀ ξ x))]
  rw [inner_leviCivita_sliceFrame_eq hr₀ hxi (sliceFrameR r₀ ξ) (sliceFramePhi r₀)
      (sliceFrameR r₀ ξ) (sliceMetric_inner_framePhi_frameR hr₀ hxi)
      (sliceMetric_inner_frameR_frameR hr₀ hxi) (sliceMetric_inner_frameR_framePhi hr₀ hxi)
      hR hP hR x,
    inner_leviCivita_sliceFrame_eq hr₀ hxi (sliceFrameR r₀ ξ) (sliceFramePhi r₀)
      (sliceFramePhi r₀) (sliceMetric_inner_framePhi_framePhi hr₀ hxi)
      (sliceMetric_inner_framePhi_frameR hr₀ hxi) (sliceMetric_inner_frameR_framePhi hr₀ hxi)
      hR hP hP x]
  simp [mlieBracket_sliceFrameR_sliceFramePhi hr₀ hxi,
    mlieBracket_sliceFramePhi_sliceFrameR hr₀ hxi]

theorem leviCivitaConnection_sliceFramePhi_sliceFrameR {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    let _ : RiemannianBundle (fun y : equatorialSliceChart r₀ ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
      ⟨(sliceMetric hr₀ hxi).toRiemannianMetric⟩
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂) (equatorialSliceChart r₀)
        (sliceFrameR r₀ ξ) x (sliceFramePhi r₀ x) =
      (Real.sqrt (radialMetricFactor r₀ ξ (x.1 0)) / x.1 0) • sliceFramePhi r₀ x := by
  intro _
  have hr := (hr₀.trans x.2).ne'
  have hR := contMDiff_sliceFrameR hr₀ hxi; have hP := contMDiff_sliceFramePhi hr₀
  rw [eq_sliceFrame_expansion hr₀ hxi x (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂)
    (equatorialSliceChart r₀) (sliceFrameR r₀ ξ) x (sliceFramePhi r₀ x))]
  rw [inner_leviCivita_sliceFrame_eq hr₀ hxi (sliceFramePhi r₀) (sliceFrameR r₀ ξ)
      (sliceFrameR r₀ ξ) (sliceMetric_inner_frameR_frameR hr₀ hxi)
      (sliceMetric_inner_frameR_framePhi hr₀ hxi) (sliceMetric_inner_framePhi_frameR hr₀ hxi)
      hP hR hR x,
    inner_leviCivita_sliceFrame_eq hr₀ hxi (sliceFramePhi r₀) (sliceFrameR r₀ ξ)
      (sliceFramePhi r₀) (sliceMetric_inner_frameR_framePhi hr₀ hxi)
      (sliceMetric_inner_framePhi_framePhi hr₀ hxi) (sliceMetric_inner_framePhi_frameR hr₀ hxi)
      hP hR hP x]
  simp only [mlieBracket_self, mlieBracket_sliceFramePhi_sliceFrameR hr₀ hxi,
    mlieBracket_sliceFrameR_sliceFramePhi hr₀ hxi, Fin.isValue, sliceFramePhi_apply, map_smul,
    sliceFrameR_apply, smul_apply, sliceMetric_inner, one_div,
    ContinuousLinearEquiv.apply_symm_apply, ne_eq, zero_ne_one, not_false_eq_true,
    PiLp.single_eq_of_ne, mul_zero, PiLp.single_eq_same, mul_one, one_ne_zero, add_zero,
    smul_eq_mul, sub_self, Pi.zero_apply, map_zero, zero_apply, zero_div, zero_smul, zero_add,
    sub_zero, neg_smul, map_neg, neg_apply, mul_neg, sub_neg_eq_add, add_self_div_two]
  congr 1; field_simp [hr]

theorem leviCivitaConnection_sliceFramePhi_sliceFramePhi {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    let _ : RiemannianBundle (fun y : equatorialSliceChart r₀ ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
      ⟨(sliceMetric hr₀ hxi).toRiemannianMetric⟩
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂) (equatorialSliceChart r₀)
        (sliceFramePhi r₀) x (sliceFramePhi r₀ x) =
      -(Real.sqrt (radialMetricFactor r₀ ξ (x.1 0)) / x.1 0) • sliceFrameR r₀ ξ x := by
  intro _
  have hr := (hr₀.trans x.2).ne'
  have hR := contMDiff_sliceFrameR hr₀ hxi; have hP := contMDiff_sliceFramePhi hr₀
  rw [eq_sliceFrame_expansion hr₀ hxi x (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂)
    (equatorialSliceChart r₀) (sliceFramePhi r₀) x (sliceFramePhi r₀ x))]
  rw [inner_leviCivita_sliceFrame_eq hr₀ hxi (sliceFramePhi r₀) (sliceFramePhi r₀)
      (sliceFrameR r₀ ξ) (sliceMetric_inner_framePhi_frameR hr₀ hxi)
      (sliceMetric_inner_frameR_framePhi hr₀ hxi) (sliceMetric_inner_framePhi_framePhi hr₀ hxi)
      hP hP hR x,
    inner_leviCivita_sliceFrame_eq hr₀ hxi (sliceFramePhi r₀) (sliceFramePhi r₀)
      (sliceFramePhi r₀) (sliceMetric_inner_framePhi_framePhi hr₀ hxi)
      (sliceMetric_inner_framePhi_framePhi hr₀ hxi) (sliceMetric_inner_framePhi_framePhi hr₀ hxi)
      hP hP hP x]
  simp only [mlieBracket_self, mlieBracket_sliceFramePhi_sliceFrameR hr₀ hxi, Pi.zero_apply,
    map_zero, sliceFrameR_apply, Fin.isValue, map_smul, zero_apply, smul_eq_mul, mul_zero,
    sliceFramePhi_apply, smul_apply, sliceMetric_inner, one_div,
    ContinuousLinearEquiv.apply_symm_apply, ne_eq, zero_ne_one, not_false_eq_true,
    PiLp.single_eq_of_ne, PiLp.single_eq_same, mul_one, zero_add, zero_sub, sub_self, zero_div,
    zero_smul, add_zero, neg_smul]
  rw [← neg_smul]; congr 1; field_simp [hr]; ring

private lemma nondegenerateLeviCivita_apply_eq {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    {Y : Π x : equatorialSliceChart r₀, TangentSpace 𝓘(ℝ, E₂) x} {x : equatorialSliceChart r₀}
    (hY : CMDiff ∞ (T% Y)) (v : TangentSpace 𝓘(ℝ, E₂) x) :
    let _ : RiemannianBundle (fun y : equatorialSliceChart r₀ ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
      ⟨(sliceMetric hr₀ hxi).toRiemannianMetric⟩
    (sliceMetric hr₀ hxi).toNondegenerateMetric.leviCivitaConnection Y x v =
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂) (equatorialSliceChart r₀) Y x v := by
  intro _
  exact (sliceMetric hr₀ hxi).toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
    (fun y u w ↦ ((sliceMetric hr₀ hxi).toNondegenerateMetric_apply y u w).trans
      ((sliceMetric hr₀ hxi).inner_riemannianBundle y u w).symm)
    ((hY x).mdifferentiableAt (by simp)) v

theorem nondegenerateLeviCivita_sliceFrameR_sliceFrameR {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    (sliceMetric hr₀ hxi).toNondegenerateMetric.leviCivitaConnection
      (sliceFrameR r₀ ξ) x (sliceFrameR r₀ ξ x) = 0 := by
  rw [nondegenerateLeviCivita_apply_eq hr₀ hxi (contMDiff_sliceFrameR hr₀ hxi)]
  exact leviCivitaConnection_sliceFrameR_sliceFrameR hr₀ hxi x

theorem nondegenerateLeviCivita_sliceFrameR_sliceFramePhi {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    (sliceMetric hr₀ hxi).toNondegenerateMetric.leviCivitaConnection
      (sliceFramePhi r₀) x (sliceFrameR r₀ ξ x) = 0 := by
  rw [nondegenerateLeviCivita_apply_eq hr₀ hxi (contMDiff_sliceFramePhi hr₀)]
  exact leviCivitaConnection_sliceFrameR_sliceFramePhi hr₀ hxi x

theorem nondegenerateLeviCivita_sliceFramePhi_sliceFrameR {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    (sliceMetric hr₀ hxi).toNondegenerateMetric.leviCivitaConnection
      (sliceFrameR r₀ ξ) x (sliceFramePhi r₀ x) =
      (Real.sqrt (radialMetricFactor r₀ ξ (x.1 0)) / x.1 0) • sliceFramePhi r₀ x := by
  rw [nondegenerateLeviCivita_apply_eq hr₀ hxi (contMDiff_sliceFrameR hr₀ hxi)]
  exact leviCivitaConnection_sliceFramePhi_sliceFrameR hr₀ hxi x

theorem nondegenerateLeviCivita_sliceFramePhi_sliceFramePhi {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    (sliceMetric hr₀ hxi).toNondegenerateMetric.leviCivitaConnection
      (sliceFramePhi r₀) x (sliceFramePhi r₀ x) =
      -(Real.sqrt (radialMetricFactor r₀ ξ (x.1 0)) / x.1 0) • sliceFrameR r₀ ξ x := by
  rw [nondegenerateLeviCivita_apply_eq hr₀ hxi (contMDiff_sliceFramePhi hr₀)]
  exact leviCivitaConnection_sliceFramePhi_sliceFramePhi hr₀ hxi x

theorem curvatureTensor_sliceFrameR_sliceFramePhi_sliceFrameR {r₀ ξ : ℝ} (hr₀ : 0 < r₀)
    (hxi : ξ < 0) (x : equatorialSliceChart r₀) :
    let _ : RiemannianBundle (fun y : equatorialSliceChart r₀ ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
      ⟨(sliceMetric hr₀ hxi).toRiemannianMetric⟩
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂) (equatorialSliceChart r₀)).curvatureTensor x
        (sliceFrameR r₀ ξ x) (sliceFramePhi r₀ x) (sliceFrameR r₀ ξ x) =
      (-ξ * (x.1 0 / r₀) ^ ξ / (2 * (x.1 0) ^ 2)) • sliceFramePhi r₀ x := by
  intro _
  set cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂) (equatorialSliceChart r₀)
  have hR := contMDiff_sliceFrameR hr₀ hxi; have hP := contMDiff_sliceFramePhi hr₀
  rw [cov.curvatureTensor_apply x hR hP hR, cov.curvatureOperator_apply]
  let α : equatorialSliceChart r₀ → ℝ := fun y ↦
    Real.sqrt (radialMetricFactor r₀ ξ (y.1 0)) / y.1 0
  have h1_eq : (fun y ↦ cov (sliceFrameR r₀ ξ) y (sliceFramePhi r₀ y)) = α • sliceFramePhi r₀ :=
    funext fun y ↦ leviCivitaConnection_sliceFramePhi_sliceFrameR hr₀ hxi y
  have h2_eq : (fun y ↦ cov (sliceFrameR r₀ ξ) y (sliceFrameR r₀ ξ y)) = 0 :=
    funext fun y ↦ leviCivitaConnection_sliceFrameR_sliceFrameR hr₀ hxi y
  have hr := hr₀.trans x.2; have hf := radialMetricFactor_pos hr₀ hxi x.2
  have hp₀ : ContDiffAt ℝ 1 (fun z : E₂ ↦ z 0) x.1 :=
    (EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ).contDiff.contDiffAt
  have hg₁ : ContDiffAt ℝ 1 (fun z : E₂ ↦ Real.sqrt (radialMetricFactor r₀ ξ (z 0)) / z 0) x.1 :=
    ((Real.contDiffAt_sqrt hf.ne').comp x.1 (contDiffAt_radialMetricFactor hr₀ x.2 1)).div
      hp₀ hr.ne'
  have ht1 : cov (α • sliceFramePhi r₀) x (sliceFrameR r₀ ξ x) =
      mvfderiv 𝓘(ℝ, E₂) α x (sliceFrameR r₀ ξ x) • sliceFramePhi r₀ x := by
    have hleib := DFunLike.congr_fun
      (cov.isCovariantDerivativeOnUniv.leibniz ((hP x).mdifferentiableAt (by simp))
        ((contMDiffAt_openChartScalar hg₁).mdifferentiableAt (by simp)) (Set.mem_univ x))
      (sliceFrameR r₀ ξ x)
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hleib
    rw [hleib, leviCivitaConnection_sliceFrameR_sliceFramePhi hr₀ hxi x, smul_zero, zero_add]
  have ht3 : cov (sliceFrameR r₀ ξ) x
      (mlieBracket 𝓘(ℝ, E₂) (sliceFrameR r₀ ξ) (sliceFramePhi r₀) x) =
      -(radialMetricFactor r₀ ξ (x.1 0) / x.1 0 ^ 2) • sliceFramePhi r₀ x := by
    rw [mlieBracket_sliceFrameR_sliceFramePhi hr₀ hxi x, map_smul,
      leviCivitaConnection_sliceFramePhi_sliceFrameR hr₀ hxi x, smul_smul]
    congr 1; rw [neg_mul, div_mul_div_comm, Real.mul_self_sqrt hf.le, ← sq]
  have hder : mvfderiv 𝓘(ℝ, E₂) α x (sliceFrameR r₀ ξ x) =
      (-ξ * (x.1 0 / r₀) ^ ξ / (2 * (x.1 0) ^ 2)) -
        radialMetricFactor r₀ ξ (x.1 0) / x.1 0 ^ 2 := by
    have hf_der := HasDerivAt.sqrt (hasDerivAt_radialMetricFactor hr₀ hr) hf.ne'
    have hcomp := (hf_der.div (hasDerivAt_id (x.1 0)) hr.ne').comp_hasFDerivAt x.1
      (EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ).hasFDerivAt
    have hf_eq : fderiv ℝ (fun z : E₂ ↦ Real.sqrt (radialMetricFactor r₀ ξ (z 0)) / z 0) x.1 =
        fderiv ℝ (((fun y ↦ Real.sqrt (radialMetricFactor r₀ ξ y)) / id) ∘
          ⇑(EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℝ] ℝ)) x.1 := rfl
    have hmf := mvfderiv_openChartScalar (U := equatorialSliceChart r₀)
      (f := fun z : E₂ ↦ Real.sqrt (radialMetricFactor r₀ ξ (z 0)) / z 0)
      (hg₁.differentiableAt one_ne_zero) (sliceFrameR r₀ ξ x)
    change mvfderiv 𝓘(ℝ, E₂) α x (sliceFrameR r₀ ξ x) =
      fderiv ℝ (fun z : E₂ ↦ Real.sqrt (radialMetricFactor r₀ ξ (z 0)) / z 0) x.1
        (tangentSpaceCastModel 𝓘(ℝ, E₂) x (sliceFrameR r₀ ξ x)) at hmf
    have hval :
        fderiv ℝ (fun z : E₂ ↦ Real.sqrt (radialMetricFactor r₀ ξ (z 0)) / z 0) x.1
          (tangentSpaceCastModel 𝓘(ℝ, E₂) x (sliceFrameR r₀ ξ x)) =
          (-ξ * (x.1 0 / r₀) ^ ξ / (2 * (x.1 0) ^ 2)) -
            radialMetricFactor r₀ ξ (x.1 0) / x.1 0 ^ 2 := by
      rw [hf_eq, hcomp.fderiv]
      simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
        id_eq, sliceFrameR_apply, ContinuousLinearEquiv.apply_symm_apply, PiLp.smul_apply,
        PiLp.single_apply, ↓reduceIte, mul_one]
      field_simp [hr.ne', (Real.sqrt_pos.mpr hf).ne']; rw [Real.sq_sqrt hf.le]
    exact hmf.trans hval
  rw [h1_eq, h2_eq, ht1, show cov 0 x (sliceFramePhi r₀ x) = 0 by simp, ht3, hder, sub_zero,
    ← sub_smul]
  congr 1; ring

theorem ricciTensor_sliceFrameR_sliceFrameR {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    let _ : RiemannianBundle (fun y : equatorialSliceChart r₀ ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
      ⟨(sliceMetric hr₀ hxi).toRiemannianMetric⟩
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂) (equatorialSliceChart r₀)).ricciTensor x
        (sliceFrameR r₀ ξ x) (sliceFrameR r₀ ξ x) =
      ξ * (x.1 0 / r₀) ^ ξ / (2 * (x.1 0) ^ 2) := by
  intro _
  set cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂) (equatorialSliceChart r₀)
  rw [cov.ricciTensor_eq_sum_inner x (sliceOrthonormalBasis hr₀ hxi x), Fin.sum_univ_two,
    sliceOrthonormalBasis_zero, sliceOrthonormalBasis_one, cov.curvatureTensor_self,
    LinearMap.zero_apply, inner_zero_right, zero_add, cov.curvatureTensor_antisymm,
    LinearMap.neg_apply, inner_neg_right, curvatureTensor_sliceFrameR_sliceFramePhi_sliceFrameR,
    inner_smul_right]
  change -(_ * (sliceMetric hr₀ hxi).inner x (sliceFramePhi r₀ x) (sliceFramePhi r₀ x)) = _
  rw [sliceMetric_inner_framePhi_framePhi hr₀ hxi x, mul_one]; ring

theorem ricciTensor_sliceFramePhi_sliceFramePhi {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    let _ : RiemannianBundle (fun y : equatorialSliceChart r₀ ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
      ⟨(sliceMetric hr₀ hxi).toRiemannianMetric⟩
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂) (equatorialSliceChart r₀)).ricciTensor x
        (sliceFramePhi r₀ x) (sliceFramePhi r₀ x) =
      ξ * (x.1 0 / r₀) ^ ξ / (2 * (x.1 0) ^ 2) := by
  intro _
  set cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂) (equatorialSliceChart r₀)
  have hskew := (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E₂)
    (M := equatorialSliceChart r₀)).inner_curvatureTensor_eq_neg x
    (sliceFrameR r₀ ξ x) (sliceFramePhi r₀ x) (sliceFramePhi r₀ x) (sliceFrameR r₀ ξ x)
  rw [cov.ricciTensor_eq_sum_inner x (sliceOrthonormalBasis hr₀ hxi x), Fin.sum_univ_two,
    sliceOrthonormalBasis_zero, sliceOrthonormalBasis_one, cov.curvatureTensor_self,
    LinearMap.zero_apply, inner_zero_right, add_zero, real_inner_comm, hskew,
    curvatureTensor_sliceFrameR_sliceFramePhi_sliceFrameR, inner_smul_right]
  change -(_ * (sliceMetric hr₀ hxi).inner x (sliceFramePhi r₀ x) (sliceFramePhi r₀ x)) = _
  rw [sliceMetric_inner_framePhi_framePhi hr₀ hxi x, mul_one]; ring

theorem ricciTensor_sliceFrameR_sliceFramePhi {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    let _ : RiemannianBundle (fun y : equatorialSliceChart r₀ ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
      ⟨(sliceMetric hr₀ hxi).toRiemannianMetric⟩
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂) (equatorialSliceChart r₀)).ricciTensor x
        (sliceFrameR r₀ ξ x) (sliceFramePhi r₀ x) = 0 := by
  intro _
  set cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E₂) (equatorialSliceChart r₀)
  have hskew := (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E₂)
    (M := equatorialSliceChart r₀)).inner_curvatureTensor_eq_neg x
    (sliceFrameR r₀ ξ x) (sliceFramePhi r₀ x) (sliceFramePhi r₀ x) (sliceFramePhi r₀ x)
  have hzero : inner ℝ (sliceFramePhi r₀ x) (cov.curvatureTensor x (sliceFrameR r₀ ξ x)
      (sliceFramePhi r₀ x) (sliceFramePhi r₀ x)) = 0 := by
    dsimp only [cov] at hskew ⊢
    rw [real_inner_comm] at hskew
    linarith
  rw [cov.ricciTensor_eq_sum_inner x (sliceOrthonormalBasis hr₀ hxi x), Fin.sum_univ_two,
    sliceOrthonormalBasis_zero, sliceOrthonormalBasis_one, cov.curvatureTensor_self,
    LinearMap.zero_apply, inner_zero_right, zero_add, cov.curvatureTensor_antisymm,
    LinearMap.neg_apply, inner_neg_right, hzero, neg_zero]

/-- Scalar curvature formula `(r / r₀)^ξ * ξ / r²` of the 2D equatorial spatial slice. -/
def sliceScalarCurvature (r₀ ξ r : ℝ) : ℝ :=
  (r / r₀) ^ ξ * ξ / r ^ 2

theorem sliceScalarCurvature_def (r₀ ξ r : ℝ) :
    sliceScalarCurvature r₀ ξ r = (r / r₀) ^ ξ * ξ / r ^ 2 := by
  rfl

theorem sliceMetric_scalarCurvature {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    (sliceMetric hr₀ hxi).scalarCurvature x = sliceScalarCurvature r₀ ξ (x.1 0) := by
  let _ : RiemannianBundle (fun y : equatorialSliceChart r₀ ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
    ⟨(sliceMetric hr₀ hxi).toRiemannianMetric⟩
  rw [Bundle.ContMDiffRiemannianMetric.scalarCurvature_def,
    CovariantDerivative.scalarCurvature_eq_sum _ x (sliceOrthonormalBasis hr₀ hxi x),
    Fin.sum_univ_two, sliceOrthonormalBasis_zero, sliceOrthonormalBasis_one,
    ricciTensor_sliceFrameR_sliceFrameR hr₀ hxi x,
    ricciTensor_sliceFramePhi_sliceFramePhi hr₀ hxi x, sliceScalarCurvature_def]
  ring

theorem sliceMetric_scalarCurvature_neg {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (x : equatorialSliceChart r₀) :
    (sliceMetric hr₀ hxi).scalarCurvature x < 0 := by
  rw [sliceMetric_scalarCurvature hr₀ hxi x, sliceScalarCurvature_def]
  have hr := hr₀.trans x.2
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (div_pos hr hr₀) ξ) hxi) (sq_pos_of_pos hr)

theorem sliceScalarCurvature_neg {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0) (hr : 0 < r) :
    sliceScalarCurvature r₀ ξ r < 0 := by
  rw [sliceScalarCurvature_def]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (div_pos hr hr₀) ξ) hxi) (sq_pos_of_pos hr)

theorem tendsto_sliceScalarCurvature_throat {r₀ ξ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (sliceScalarCurvature r₀ ξ) (𝓝[>] r₀) (𝓝 (ξ / r₀ ^ 2)) := by
  have hcont : ContinuousAt (sliceScalarCurvature r₀ ξ) r₀ := by
    rw [show sliceScalarCurvature r₀ ξ = fun r ↦ (r / r₀) ^ ξ * ξ / r ^ 2 from
      funext (sliceScalarCurvature_def r₀ ξ)]
    exact (((continuousAt_id.div_const r₀).rpow_const
      (Or.inl (div_pos hr₀ hr₀).ne')).mul continuousAt_const).div
      (continuousAt_id.pow 2) (sq_pos_of_pos hr₀).ne'
  simpa [sliceScalarCurvature_def, div_self hr₀.ne'] using
    hcont.tendsto.mono_left nhdsWithin_le_nhds

theorem sliceScalarCurvature_throat_lt {r₀ ξ₁ ξ₂ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ₁ < ξ₂) :
    sliceScalarCurvature r₀ ξ₁ r₀ < sliceScalarCurvature r₀ ξ₂ r₀ := by
  simp only [sliceScalarCurvature_def, div_self hr₀.ne', Real.one_rpow, one_mul]
  exact div_lt_div_of_pos_right hxi (sq_pos_of_pos hr₀)

theorem sliceScalarCurvature_near_throat_lt {r₀ ξ₁ ξ₂ r : ℝ} (hr₀ : 0 < r₀)
    (h12 : ξ₁ < ξ₂) (hr1 : r₀ ≤ r) (hr2 : r < r₀ * Real.exp (-1 / ξ₁)) (hxi1 : ξ₁ < 0) :
    sliceScalarCurvature r₀ ξ₁ r < sliceScalarCurvature r₀ ξ₂ r := by
  have hr_pos : 0 < r := hr₀.trans_le hr1
  have hlog_nn : 0 ≤ Real.log (r / r₀) := Real.log_nonneg ((one_le_div hr₀).mpr hr1)
  have hlog_lt : Real.log (r / r₀) < -1 / ξ₁ := by
    rw [← Real.log_exp (-1 / ξ₁)]
    exact Real.log_lt_log (div_pos hr_pos hr₀) ((div_lt_iff₀' hr₀).mpr hr2)
  let g : ℝ → ℝ := fun t ↦ (r / r₀) ^ t * t
  have hg_mono : StrictMonoOn g (Set.Icc ξ₁ ξ₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ξ₁ ξ₂) ?_ fun t ht ↦ ?_
    · exact ((continuous_const.rpow continuous_id fun _ ↦ Or.inl (div_pos hr_pos hr₀).ne').mul
        continuous_id).continuousOn
    · rw [interior_Icc] at ht
      have hderiv : HasDerivAt g ((r / r₀) ^ t * (1 + t * Real.log (r / r₀))) t :=
        (((hasDerivAt_id t).const_rpow (div_pos hr_pos hr₀)).mul (hasDerivAt_id t)).congr_deriv
          (by dsimp; ring)
      rw [hderiv.deriv]
      have h1 : ξ₁ * (-1 / ξ₁) < ξ₁ * Real.log (r / r₀) := mul_lt_mul_of_neg_left hlog_lt hxi1
      have h2 : ξ₁ * (-1 / ξ₁) = -1 := by
        rw [mul_div_assoc', mul_neg, mul_one, neg_div, div_self hxi1.ne]
      have h3 : ξ₁ * Real.log (r / r₀) ≤ t * Real.log (r / r₀) :=
        mul_le_mul_of_nonneg_right ht.1.le hlog_nn
      exact mul_pos (Real.rpow_pos_of_pos (div_pos hr_pos hr₀) t) (by linarith)
  have hlt := hg_mono (Set.left_mem_Icc.mpr h12.le) (Set.right_mem_Icc.mpr h12.le) h12
  simpa only [sliceScalarCurvature_def, g] using div_lt_div_of_pos_right hlt (sq_pos_of_pos hr_pos)

/-! ### 3. Euclidean Embedding Height `z(r)` and Exact `ξ = -1, -2` Profiles -/

/-- Exact Euclidean embedding slope `dz/dr = (r / r₀)^(ξ/2) / √f(r)`. -/
def embeddingHeightDeriv (r₀ ξ r : ℝ) : ℝ :=
  (r / r₀) ^ (ξ / 2) / Real.sqrt (radialMetricFactor r₀ ξ r)

theorem embeddingHeightDeriv_def (r₀ ξ r : ℝ) :
    embeddingHeightDeriv r₀ ξ r =
      (r / r₀) ^ (ξ / 2) / Real.sqrt (radialMetricFactor r₀ ξ r) := by
  rfl

theorem embeddingHeightDeriv_pos {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0) (hr : r₀ < r) :
    0 < embeddingHeightDeriv r₀ ξ r :=
  div_pos (Real.rpow_pos_of_pos (div_pos (hr₀.trans hr) hr₀) (ξ / 2))
    (Real.sqrt_pos.mpr (radialMetricFactor_pos hr₀ hxi hr))

theorem one_add_embeddingHeightDeriv_sq {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hr : r₀ < r) :
    1 + (embeddingHeightDeriv r₀ ξ r) ^ 2 = 1 / radialMetricFactor r₀ ξ r := by
  have hf := radialMetricFactor_pos hr₀ hxi hr
  have hsq : ((r / r₀) ^ (ξ / 2)) ^ 2 = (r / r₀) ^ ξ := by
    rw [sq, ← Real.rpow_add (div_pos (hr₀.trans hr) hr₀), add_halves]
  rw [embeddingHeightDeriv_def, div_pow, Real.sq_sqrt hf.le, hsq,
    show (r / r₀) ^ ξ = 1 - radialMetricFactor r₀ ξ r from by rw [radialMetricFactor_def]; ring]
  field_simp [hf.ne']; ring

/-- True Euclidean embedding height `z(r) = ∫ s in r₀..r, (s / r₀)^(ξ/2) / √f(s)`. -/
def embeddingHeight (r₀ ξ r : ℝ) : ℝ :=
  ∫ s in r₀..r, embeddingHeightDeriv r₀ ξ s

theorem embeddingHeight_def (r₀ ξ r : ℝ) :
    embeddingHeight r₀ ξ r = ∫ s in r₀..r, embeddingHeightDeriv r₀ ξ s := by
  rfl

@[simp] theorem embeddingHeight_throat (r₀ ξ : ℝ) : embeddingHeight r₀ ξ r₀ = 0 := by
  simp [embeddingHeight_def]

private lemma radialMetricFactor_lower_linear {r₀ ξ b : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hb : r₀ < b) :
    ∃ c > 0, ∀ s ∈ Set.Ioc r₀ b, c * (s - r₀) ≤ radialMetricFactor r₀ ξ s := by
  let c : ℝ := (-ξ / r₀) * (b / r₀) ^ (ξ - 1)
  have hc : 0 < c := mul_pos (div_pos (neg_pos.mpr hxi) hr₀)
    (Real.rpow_pos_of_pos (div_pos (hr₀.trans hb) hr₀) (ξ - 1))
  refine ⟨c, hc, fun s hs ↦ ?_⟩
  have hcont : ContinuousOn (radialMetricFactor r₀ ξ) (Set.Icc r₀ s) := by
    rw [show radialMetricFactor r₀ ξ = fun y ↦ 1 - (y / r₀) ^ ξ from
      funext (radialMetricFactor_def r₀ ξ)]
    exact continuousOn_const.sub ((continuousOn_id.div_const r₀).rpow_const fun y hy ↦
      Or.inl (div_pos (hr₀.trans_le hy.1) hr₀).ne')
  obtain ⟨u, hu, hu_eq⟩ := exists_hasDerivAt_eq_slope (radialMetricFactor r₀ ξ)
    (fun y ↦ -ξ * (y / r₀) ^ ξ / y) hs.1 hcont
    (fun y hy ↦ hasDerivAt_radialMetricFactor hr₀ (hr₀.trans hy.1))
  have hu_pos := hr₀.trans hu.1
  have hslope : c ≤ -ξ * (u / r₀) ^ ξ / u := by
    have hpow := Real.rpow_sub_one (div_pos hu_pos hr₀).ne' ξ
    rw [show -ξ * (u / r₀) ^ ξ / u = (-ξ / r₀) * (u / r₀) ^ (ξ - 1) from by
      rw [hpow]; field_simp [hr₀.ne', hu_pos.ne']]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (div_pos hu_pos hr₀)
      (div_le_div_of_nonneg_right (hu.2.le.trans hs.2) hr₀.le) (by linarith))
      (div_pos (neg_pos.mpr hxi) hr₀).le
  have hsub := sub_pos.mpr hs.1
  rw [radialMetricFactor_throat hr₀, sub_zero] at hu_eq
  rw [(div_eq_iff hsub.ne').mp hu_eq.symm]
  exact mul_le_mul_of_nonneg_right hslope hsub.le

private lemma continuousOn_inv_sqrt_radialMetricFactor {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    {s : Set ℝ} (hs : ∀ y ∈ s, r₀ < y) :
    ContinuousOn (fun y ↦ 1 / Real.sqrt (radialMetricFactor r₀ ξ y)) s := by
  refine continuousOn_const.div (ContinuousOn.sqrt ?_) fun y hy ↦
    (Real.sqrt_pos.mpr (radialMetricFactor_pos hr₀ hxi (hs y hy))).ne'
  rw [show radialMetricFactor r₀ ξ = fun y ↦ 1 - (y / r₀) ^ ξ from
    funext (radialMetricFactor_def r₀ ξ)]
  exact continuousOn_const.sub ((continuousOn_id.div_const r₀).rpow_const fun y hy ↦
    Or.inl (div_pos (hr₀.trans (hs y hy)) hr₀).ne')

private lemma continuousOn_embeddingHeightDeriv {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    {s : Set ℝ} (hs : ∀ y ∈ s, r₀ < y) :
    ContinuousOn (embeddingHeightDeriv r₀ ξ) s := by
  rw [show embeddingHeightDeriv r₀ ξ =
      fun y ↦ (y / r₀) ^ (ξ / 2) * (1 / Real.sqrt (radialMetricFactor r₀ ξ y)) from
    funext fun y ↦ by rw [embeddingHeightDeriv_def, mul_one_div]]
  exact ((continuousOn_id.div_const r₀).rpow_const fun y hy ↦
    Or.inl (div_pos (hr₀.trans (hs y hy)) hr₀).ne').mul
    (continuousOn_inv_sqrt_radialMetricFactor hr₀ hxi hs)

theorem intervalIntegrable_inv_sqrt_radialMetricFactor {r₀ ξ b : ℝ} (hr₀ : 0 < r₀)
    (hxi : ξ < 0) (hb : r₀ ≤ b) :
    IntervalIntegrable (fun s ↦ 1 / Real.sqrt (radialMetricFactor r₀ ξ s))
      MeasureTheory.volume r₀ b := by
  rcases eq_or_lt_of_le hb with rfl | hb_lt
  · exact IntervalIntegrable.refl
  obtain ⟨c, hc, hlow⟩ := radialMetricFactor_lower_linear hr₀ hxi hb_lt
  have hint := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - r₀)
    (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_sub_right r₀
  have hmaj : IntervalIntegrable (fun s ↦ c ^ (-(1 / 2 : ℝ)) * (s - r₀) ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume r₀ b := by simpa using hint.const_mul (c ^ (-(1 / 2 : ℝ)))
  refine hmaj.mono_fun (((continuousOn_inv_sqrt_radialMetricFactor hr₀ hxi
      fun _ (hs : _ ∈ Set.Ioc r₀ b) ↦ hs.1).aestronglyMeasurable measurableSet_Ioc).mono_set
      (by rw [Set.uIoc_of_le hb])) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' : s ∈ Set.Ioc r₀ b := by rwa [Set.uIoc_of_le hb] at hs
  have hpos : 0 < c * (s - r₀) := mul_pos hc (sub_pos.mpr hs'.1)
  rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _)
      (Real.rpow_nonneg (sub_pos.mpr hs'.1).le _))]
  calc 1 / Real.sqrt (radialMetricFactor r₀ ξ s)
      ≤ 1 / Real.sqrt (c * (s - r₀)) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt (hlow s hs'))
    _ = (c * (s - r₀)) ^ (-(1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow, Real.rpow_neg hpos.le, one_div]
    _ = c ^ (-(1 / 2 : ℝ)) * (s - r₀) ^ (-(1 / 2 : ℝ)) := Real.mul_rpow hc.le (sub_pos.mpr hs'.1).le

theorem intervalIntegrable_embeddingHeightDeriv {r₀ ξ b : ℝ} (hr₀ : 0 < r₀)
    (hxi : ξ < 0) (hb : r₀ ≤ b) :
    IntervalIntegrable (embeddingHeightDeriv r₀ ξ) MeasureTheory.volume r₀ b := by
  refine (intervalIntegrable_inv_sqrt_radialMetricFactor hr₀ hxi hb).mono_fun
    (((continuousOn_embeddingHeightDeriv hr₀ hxi fun _ (hs : _ ∈ Set.Ioc r₀ b) ↦
      hs.1).aestronglyMeasurable measurableSet_Ioc).mono_set (by rw [Set.uIoc_of_le hb])) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' : s ∈ Set.Ioc r₀ b := by rwa [Set.uIoc_of_le hb] at hs
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hr₀).mpr hs'.1.le)
    (by linarith : ξ / 2 ≤ 0)
  rw [Real.norm_eq_abs, abs_of_nonneg (embeddingHeightDeriv_pos hr₀ hxi hs'.1).le,
    Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)), embeddingHeightDeriv_def]
  exact div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg _)

theorem hasDerivAt_embeddingHeight {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0) (hr : r₀ < r) :
    HasDerivAt (embeddingHeight r₀ ξ) (embeddingHeightDeriv r₀ ξ r) r :=
  have hcont := continuousOn_embeddingHeightDeriv hr₀ hxi (s := Set.Ioi r₀) fun _ hy ↦ hy
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_embeddingHeightDeriv hr₀ hxi hr.le)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hcont.continuousAt (Ioi_mem_nhds hr))

theorem tendsto_embeddingHeight_throat {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0) :
    Tendsto (embeddingHeight r₀ ξ) (𝓝[>] r₀) (𝓝 0) := by
  have hint := intervalIntegrable_embeddingHeightDeriv hr₀ hxi (by linarith : r₀ ≤ r₀ + 1)
  have hcont : ContinuousOn (embeddingHeight r₀ ξ) (Set.Icc r₀ (r₀ + 1)) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hint
      (Set.left_mem_uIcc (a := r₀) (b := r₀ + 1))
    rwa [Set.uIcc_of_le (by linarith : r₀ ≤ r₀ + 1)] at h
  have hc := hcont r₀ (Set.left_mem_Icc.mpr (by linarith : r₀ ≤ r₀ + 1))
  rw [ContinuousWithinAt, embeddingHeight_throat] at hc
  refine hc.mono_left (le_inf inf_le_left (le_principal_iff.mpr ?_))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : r₀ < r₀ + 1))] with s hs1 hs2
  exact ⟨hs1.le, hs2.le⟩

/-- Exact Flamm paraboloid embedding height for `ξ = -1`: `z(r) = 2 √(r₀ (r - r₀))`. -/
def embeddingHeightNegOne (r₀ r : ℝ) : ℝ :=
  2 * Real.sqrt (r₀ * (r - r₀))

theorem embeddingHeightNegOne_def (r₀ r : ℝ) :
    embeddingHeightNegOne r₀ r = 2 * Real.sqrt (r₀ * (r - r₀)) := by
  rfl

@[simp] theorem embeddingHeightNegOne_throat (r₀ : ℝ) :
    embeddingHeightNegOne r₀ r₀ = 0 := by
  simp [embeddingHeightNegOne_def]

theorem hasDerivAt_embeddingHeightNegOne {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r) :
    HasDerivAt (embeddingHeightNegOne r₀) (embeddingHeightDeriv r₀ (-1) r) r := by
  have hrad : 0 < r₀ * (r - r₀) := mul_pos hr₀ (sub_pos.mpr hr)
  have hr_pos := hr₀.trans hr
  have hlin : HasDerivAt (fun s : ℝ ↦ r₀ * (s - r₀)) r₀ r := by
    simpa using ((hasDerivAt_id r).sub_const r₀).const_mul r₀
  have hder : HasDerivAt (embeddingHeightNegOne r₀)
      (2 * (r₀ / (2 * Real.sqrt (r₀ * (r - r₀))))) r := by
    rw [show embeddingHeightNegOne r₀ = fun s ↦ 2 * Real.sqrt (r₀ * (s - r₀)) from
      funext (embeddingHeightNegOne_def r₀)]
    exact (HasDerivAt.sqrt hlin hrad.ne').const_mul 2
  refine hder.congr_deriv ?_
  have hlhs_pos : 0 < 2 * (r₀ / (2 * Real.sqrt (r₀ * (r - r₀)))) := by positivity
  refine (sq_eq_sq₀ hlhs_pos.le (embeddingHeightDeriv_pos hr₀ (by norm_num) hr).le).mp ?_
  rw [embeddingHeightDeriv_def, div_pow,
    Real.sq_sqrt (radialMetricFactor_pos (ξ := -1) hr₀ (by norm_num) hr).le,
    sq ((r / r₀) ^ (-1 / 2 : ℝ)), ← Real.rpow_add (div_pos hr_pos hr₀),
    show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num, Real.rpow_neg_one, inv_div,
    radialMetricFactor_neg_one,
    show 2 * (r₀ / (2 * Real.sqrt (r₀ * (r - r₀)))) = r₀ / Real.sqrt (r₀ * (r - r₀)) by ring,
    div_pow, Real.sq_sqrt hrad.le]
  field_simp [hr₀.ne', hr_pos.ne', (sub_pos.mpr hr).ne']

theorem embeddingHeight_neg_one_eq {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r) :
    embeddingHeight r₀ (-1) r = embeddingHeightNegOne r₀ r := by
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · simp
  have hcont : ContinuousAt (embeddingHeightNegOne r₀) r₀ := by
    rw [show embeddingHeightNegOne r₀ = fun s ↦ 2 * Real.sqrt (r₀ * (s - r₀)) from
      funext (embeddingHeightNegOne_def r₀)]
    exact continuousAt_const.mul
      (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).sqrt
  have ha : Tendsto (embeddingHeightNegOne r₀) (𝓝[>] r₀) (𝓝 0) := by
    simpa [embeddingHeightNegOne_throat] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr_lt
    (fun s hs ↦ hasDerivAt_embeddingHeightNegOne hr₀ hs.1)
    (intervalIntegrable_embeddingHeightDeriv hr₀ (by norm_num) hr) ha
    (hasDerivAt_embeddingHeightNegOne hr₀ hr_lt).continuousAt.continuousWithinAt
  rw [embeddingHeight_def, hint, sub_zero]

/-- Exact catenoid-like embedding height for `ξ = -2`: `z(r) = r₀ arcosh(r / r₀)`. -/
def embeddingHeightNegTwo (r₀ r : ℝ) : ℝ :=
  r₀ * Real.arcosh (r / r₀)

theorem embeddingHeightNegTwo_def (r₀ r : ℝ) :
    embeddingHeightNegTwo r₀ r = r₀ * Real.arcosh (r / r₀) := by
  rfl

@[simp] theorem embeddingHeightNegTwo_throat {r₀ : ℝ} (hr₀ : 0 < r₀) :
    embeddingHeightNegTwo r₀ r₀ = 0 := by
  rw [embeddingHeightNegTwo_def, div_self hr₀.ne', Real.arcosh_zero, mul_zero]

theorem embeddingHeightNegTwo_eq_log {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r) :
    embeddingHeightNegTwo r₀ r = r₀ * Real.log ((r + Real.sqrt (r ^ 2 - r₀ ^ 2)) / r₀) := by
  rw [embeddingHeightNegTwo_def, Real.arcosh]
  congr 2
  have hsq : 0 ≤ r ^ 2 - r₀ ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hr)
  rw [show (r / r₀) ^ 2 - 1 = (r ^ 2 - r₀ ^ 2) / r₀ ^ 2 by field_simp [hr₀.ne'],
    Real.sqrt_div hsq (r₀ ^ 2), Real.sqrt_sq hr₀.le, add_div]

theorem hasDerivAt_embeddingHeightNegTwo {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r) :
    HasDerivAt (embeddingHeightNegTwo r₀) (embeddingHeightDeriv r₀ (-2) r) r := by
  have h1 : 1 < r / r₀ := (one_lt_div hr₀).mpr hr
  have harc := (Real.hasDerivAt_arcosh h1).comp r ((hasDerivAt_id r).div_const r₀)
  have hder : HasDerivAt (embeddingHeightNegTwo r₀)
      (r₀ * ((Real.sqrt ((r / r₀) ^ 2 - 1))⁻¹ * (1 / r₀))) r := by
    rw [show embeddingHeightNegTwo r₀ = fun s ↦ r₀ * Real.arcosh (s / r₀) from
      funext (embeddingHeightNegTwo_def r₀)]
    exact harc.const_mul r₀
  refine hder.congr_deriv ?_
  have hrad : 0 < (r / r₀) ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ h1 (by norm_num))
  have hlhs_pos : 0 < r₀ * ((Real.sqrt ((r / r₀) ^ 2 - 1))⁻¹ * (1 / r₀)) := by positivity
  refine (sq_eq_sq₀ hlhs_pos.le (embeddingHeightDeriv_pos hr₀ (by norm_num) hr).le).mp ?_
  have hr_pos := hr₀.trans hr
  rw [show embeddingHeightDeriv r₀ (-2) r ^ 2 =
      ((r / r₀) ^ (-2 / 2 : ℝ)) ^ 2 / Real.sqrt (radialMetricFactor r₀ (-2) r) ^ 2 by
      rw [embeddingHeightDeriv_def, div_pow],
    Real.sq_sqrt (radialMetricFactor_pos (ξ := -2) hr₀ (by norm_num) hr).le,
    sq ((r / r₀) ^ (-2 / 2 : ℝ)), ← Real.rpow_add (div_pos hr_pos hr₀),
    show (-2 / 2 : ℝ) + -2 / 2 = -2 by norm_num, Real.rpow_neg (div_pos hr_pos hr₀).le,
    Real.rpow_two, radialMetricFactor_neg_two,
    show r₀ * ((Real.sqrt ((r / r₀) ^ 2 - 1))⁻¹ * (1 / r₀)) = (Real.sqrt ((r / r₀) ^ 2 - 1))⁻¹
      by field_simp [hr₀.ne'], inv_pow, Real.sq_sqrt hrad.le]
  field_simp [hr₀.ne', hr_pos.ne']

theorem embeddingHeight_neg_two_eq {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r) :
    embeddingHeight r₀ (-2) r = embeddingHeightNegTwo r₀ r := by
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · rw [embeddingHeight_throat, embeddingHeightNegTwo_throat hr₀]
  have hdiv : ContinuousWithinAt (fun s : ℝ ↦ s / r₀) (Set.Ici r₀) r₀ :=
    (continuousAt_id.div_const r₀).continuousWithinAt
  have harc : ContinuousWithinAt Real.arcosh (Set.Ici 1) (r₀ / r₀) := by
    rw [div_self hr₀.ne']; exact Real.continuousOn_arcosh 1 le_rfl
  have hcont : ContinuousWithinAt (embeddingHeightNegTwo r₀) (Set.Ici r₀) r₀ := by
    rw [show embeddingHeightNegTwo r₀ = fun s ↦ r₀ * Real.arcosh (s / r₀) from
      funext (embeddingHeightNegTwo_def r₀)]
    exact continuousWithinAt_const.mul
      (harc.comp (f := fun s : ℝ ↦ s / r₀) hdiv fun s (hs : r₀ ≤ s) ↦ (one_le_div hr₀).mpr hs)
  have ha : Tendsto (embeddingHeightNegTwo r₀) (𝓝[>] r₀) (𝓝 0) := by
    rw [ContinuousWithinAt, embeddingHeightNegTwo_throat hr₀] at hcont
    exact hcont.mono_left (nhdsWithin_mono r₀ Set.Ioi_subset_Ici_self)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr_lt
    (fun s hs ↦ hasDerivAt_embeddingHeightNegTwo hr₀ hs.1)
    (intervalIntegrable_embeddingHeightDeriv hr₀ (by norm_num) hr) ha
    (hasDerivAt_embeddingHeightNegTwo hr₀ hr_lt).continuousAt.continuousWithinAt
  rw [embeddingHeight_def, hint, sub_zero]

/-! ### 4. Proper Radial Distance `l(r)` and Elementary `ξ = -1` Profile -/

/-- Repaired throat integration constant `r₀ √π Γ(1 + 1/ξ) / Γ(1/2 + 1/ξ)`. -/
def properDistThroatConst (r₀ ξ : ℝ) : ℝ :=
  r₀ * Real.sqrt Real.pi * Real.Gamma (1 + 1 / ξ) / Real.Gamma (1 / 2 + 1 / ξ)

theorem properDistThroatConst_def (r₀ ξ : ℝ) :
    properDistThroatConst r₀ ξ =
      r₀ * Real.sqrt Real.pi * Real.Gamma (1 + 1 / ξ) / Real.Gamma (1 / 2 + 1 / ξ) := by
  rfl

/-- Repaired proper radial distance `l(r) = r ₂F₁(1/2, 1/ξ; 1 + 1/ξ; (r/r₀)^ξ) - C(r₀, ξ)`. -/
def properDist (r₀ ξ r : ℝ) : ℝ :=
  r * ordinaryHypergeometric (1 / 2) (1 / ξ) (1 + 1 / ξ) ((r / r₀) ^ ξ) -
    properDistThroatConst r₀ ξ

theorem properDist_def (r₀ ξ r : ℝ) :
    properDist r₀ ξ r =
      r * ordinaryHypergeometric (1 / 2) (1 / ξ) (1 + 1 / ξ) ((r / r₀) ^ ξ) -
        properDistThroatConst r₀ ξ := by
  rfl

private lemma ascPochhammer_eval_ne_zero_of_all {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (k : ℕ) :
    (ascPochhammer ℝ k).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
  exact hc j (by linear_combination hj)

private lemma mul_succ_coeff_eq {a b c : ℝ} (hc : c ≠ 0) (m : ℕ) :
    a * b / c * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) m =
      ((m : ℝ) + 1) * ordinaryHypergeometricCoefficient a b c (m + 1) := by
  have h1 : (Polynomial.X + 1 : Polynomial ℝ) =
      (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℝ) := by simp
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_left, Polynomial.eval_mul,
    Polynomial.eval_X, h1, ascPochhammer_eval_comp, Polynomial.eval₂_add, Polynomial.eval₂_X,
    Polynomial.eval₂_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_inv, mul_inv]; field_simp [hc, hm1]

theorem hasDerivAt_properDist {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hc : ∀ n : ℕ, 1 + 1 / ξ + n ≠ 0) (hr : r₀ < r) :
    HasDerivAt (properDist r₀ ξ) (1 / Real.sqrt (radialMetricFactor r₀ ξ r)) r := by
  have hr_pos := hr₀.trans hr
  set z : ℝ := (r / r₀) ^ ξ
  have hz_pos : 0 < z := Real.rpow_pos_of_pos (div_pos hr_pos hr₀) ξ
  have hz_lt : z < 1 := by
    simpa [z] using Real.rpow_lt_rpow_of_neg zero_lt_one ((one_lt_div hr₀).mpr hr) hxi
  have hz_norm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hz_pos]
  have hz_der : HasDerivAt (fun s : ℝ ↦ (s / r₀) ^ ξ) (ξ * z / r) r := by
    refine (((hasDerivAt_id r).div_const r₀).rpow_const (p := ξ)
      (Or.inl (div_pos hr_pos hr₀).ne')).congr_deriv ?_
    dsimp only [id_eq]; rw [Real.rpow_sub_one (div_pos hr_pos hr₀).ne']
    change 1 / r₀ * ξ * (z / (r / r₀)) = ξ * z / r; field_simp [hr₀.ne', hr_pos.ne']
  have hsub : HasDerivAt (properDist r₀ ξ)
      (1 * ordinaryHypergeometric (1 / 2) (1 / ξ) (1 + 1 / ξ) z +
        r * ((1 / 2 * (1 / ξ) / (1 + 1 / ξ) *
          ordinaryHypergeometric (1 / 2 + 1) (1 / ξ + 1) (1 + 1 / ξ + 1) z) * (ξ * z / r))) r := by
    rw [show properDist r₀ ξ = fun s ↦ s * ordinaryHypergeometric (1 / 2) (1 / ξ) (1 + 1 / ξ)
      ((s / r₀) ^ ξ) - properDistThroatConst r₀ ξ from funext (properDist_def r₀ ξ)]
    exact ((hasDerivAt_id r).mul ((hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / ξ) hc
      hz_norm).comp r hz_der)).sub_const _
  refine hsub.congr_deriv ?_
  have hF0 := hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (1 / ξ) (1 + 1 / ξ) hz_norm
  have hF1 := hasSum_ordinaryHypergeometric (1 / 2 + 1 : ℝ) (1 / ξ + 1) (1 + 1 / ξ + 1) hz_norm
  have hF1_shift : HasSum (fun n : ℕ ↦ if n = 0 then 0 else
      ξ * (1 / 2 * (1 / ξ) / (1 + 1 / ξ)) *
        ordinaryHypergeometricCoefficient (1 / 2 + 1) (1 / ξ + 1) (1 + 1 / ξ + 1) (n - 1) * z ^ n)
      (ξ * (1 / 2 * (1 / ξ) / (1 + 1 / ξ)) * (z *
        ordinaryHypergeometric (1 / 2 + 1) (1 / ξ + 1) (1 + 1 / ξ + 1) z)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    exact ((hF1.mul_left z).mul_left _).congr_fun fun m ↦ by rw [pow_succ]; ring
  have hc0 : (1 + 1 / ξ : ℝ) ≠ 0 := by simpa using hc 0
  have hsum_add : HasSum
      (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 1 1 n * z ^ n)
      (ordinaryHypergeometric (1 / 2) (1 / ξ) (1 + 1 / ξ) z +
        ξ * (1 / 2 * (1 / ξ) / (1 + 1 / ξ)) * (z *
          ordinaryHypergeometric (1 / 2 + 1) (1 / ξ + 1) (1 + 1 / ξ + 1) z)) :=
    (hF0.add hF1_shift).congr_fun fun n ↦ by
      cases n with
      | zero => simp [ordinaryHypergeometricCoefficient]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [← add_mul, mul_assoc ξ, mul_succ_coeff_eq hc0 m]
        have hpoc := ascPochhammer_eval_succ (S := ℝ) (m + 1) (1 / ξ)
        rw [show (1 / ξ : ℝ) + 1 = 1 + 1 / ξ by ring] at hpoc
        have hden_ne := ascPochhammer_eval_ne_zero_of_all hc (m + 1)
        have hfac_ne : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
        have hm1_ne : (1 / ξ + ((m + 1 : ℕ) : ℝ)) ≠ 0 := by
          have h := hc m; push_cast at h ⊢; intro h0; exact h (by linear_combination h0)
        have hden_eq : (1 / ξ + ((m + 1 : ℕ) : ℝ)) = (1 + ((m : ℝ) + 1) * ξ) / ξ := by
          push_cast; field_simp [hxi.ne]
        have hlin_ne : (1 + ((m : ℝ) + 1) * ξ) ≠ 0 := fun h0 ↦
          hm1_ne (by rw [hden_eq, h0, zero_div])
        have hrel : (ascPochhammer ℝ (m + 1)).eval (1 / ξ) =
            (1 / ξ) * (ascPochhammer ℝ (m + 1)).eval (1 + 1 / ξ) / (1 / ξ + ((m + 1 : ℕ) : ℝ)) :=
          (eq_div_iff hm1_ne).mpr (by linear_combination -hpoc)
        have hcoeff :
            (1 + ((m : ℝ) + 1) * ξ) * ((1 / ξ) / (1 / ξ + ((m + 1 : ℕ) : ℝ))) = 1 := by
          rw [hden_eq]; field_simp [hxi.ne, hlin_ne]
        have hmul : (1 + ((m : ℝ) + 1) * ξ) * ((ascPochhammer ℝ (m + 1)).eval (1 / ξ) *
            ((ascPochhammer ℝ (m + 1)).eval (1 + 1 / ξ))⁻¹) = 1 := by
          rw [hrel]
          calc (1 + ((m : ℝ) + 1) * ξ) * ((1 / ξ * (ascPochhammer ℝ (m + 1)).eval (1 + 1 / ξ) /
                (1 / ξ + ((m + 1 : ℕ) : ℝ))) * ((ascPochhammer ℝ (m + 1)).eval (1 + 1 / ξ))⁻¹)
              = ((1 + ((m : ℝ) + 1) * ξ) * ((1 / ξ) / (1 / ξ + ((m + 1 : ℕ) : ℝ)))) *
                  ((ascPochhammer ℝ (m + 1)).eval (1 + 1 / ξ) *
                    ((ascPochhammer ℝ (m + 1)).eval (1 + 1 / ξ))⁻¹) := by ring
            _ = 1 * 1 := by rw [hcoeff, mul_inv_cancel₀ hden_ne]
            _ = 1 := one_mul 1
        rw [show ordinaryHypergeometricCoefficient (1 / 2) (1 / ξ) (1 + 1 / ξ) (m + 1) +
            ξ * (((m : ℝ) + 1) *
              ordinaryHypergeometricCoefficient (1 / 2) (1 / ξ) (1 + 1 / ξ) (m + 1)) =
            (1 + ((m : ℝ) + 1) * ξ) *
              ordinaryHypergeometricCoefficient (1 / 2) (1 / ξ) (1 + 1 / ξ) (m + 1) by ring]
        simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
        rw [show (1 + ((m : ℝ) + 1) * ξ) * (((m + 1)! : ℝ)⁻¹ * (ascPochhammer ℝ (m + 1)).eval
              (1 / 2) * (ascPochhammer ℝ (m + 1)).eval (1 / ξ) *
              ((ascPochhammer ℝ (m + 1)).eval (1 + 1 / ξ))⁻¹) =
            ((m + 1)! : ℝ)⁻¹ * (ascPochhammer ℝ (m + 1)).eval (1 / 2) *
              ((1 + ((m : ℝ) + 1) * ξ) * ((ascPochhammer ℝ (m + 1)).eval (1 / ξ) *
                ((ascPochhammer ℝ (m + 1)).eval (1 + 1 / ξ))⁻¹)) by ring, hmul]
        field_simp [hfac_ne]
  have hF01 : ordinaryHypergeometric (1 - 1 / 2 : ℝ) (1 - 1) 1 z = 1 := by
    rw [sub_self, ordinaryHypergeometric_eq_tsum]
    dsimp only
    rw [tsum_eq_single 0 fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp [ascPochhammer_succ_left]]
    simp
  have hval : ordinaryHypergeometric (1 / 2 : ℝ) 1 1 z =
      1 / Real.sqrt (radialMetricFactor r₀ ξ r) := by
    rw [Real.ordinaryHypergeometric_euler_transform (1 / 2 : ℝ) 1 (c := 1) (fun n ↦ by positivity)
        (by rwa [← Real.norm_eq_abs]), hF01, mul_one,
      show (1 - 1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      show 1 - z = radialMetricFactor r₀ ξ r from (radialMetricFactor_def r₀ ξ r).symm,
      Real.rpow_neg (radialMetricFactor_pos hr₀ hxi hr).le, ← Real.sqrt_eq_rpow, one_div]
  have hleft := hsum_add.unique (hasSum_ordinaryHypergeometric (1 / 2 : ℝ) 1 1 hz_norm)
  have hr_cancel : r * ((1 / 2 * (1 / ξ) / (1 + 1 / ξ) *
      ordinaryHypergeometric (1 / 2 + 1) (1 / ξ + 1) (1 + 1 / ξ + 1) z) * (ξ * z / r)) =
      ξ * (1 / 2 * (1 / ξ) / (1 + 1 / ξ)) *
        (z * ordinaryHypergeometric (1 / 2 + 1) (1 / ξ + 1) (1 + 1 / ξ + 1) z) := by
    field_simp [hr_pos.ne']
  linarith

private lemma tsum_properDist_throat_val {ξ : ℝ} (hc : ∀ n : ℕ, 1 + 1 / ξ + n ≠ 0) :
    (∑' n : ℕ, ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / ξ) (1 + 1 / ξ) n) =
      Real.sqrt Real.pi * Real.Gamma (1 + 1 / ξ) / Real.Gamma (1 / 2 + 1 / ξ) := by
  rw [Real.tsum_ordinaryHypergeometricCoefficient (a := 1 / 2) (b := 1 / ξ) (c := 1 + 1 / ξ)
    hc (by linarith), show (1 + 1 / ξ - 1 / 2 - 1 / ξ : ℝ) = 1 / 2 by ring, Real.Gamma_one_half_eq,
    show (1 + 1 / ξ - 1 / 2 : ℝ) = 1 / 2 + 1 / ξ by ring,
    show (1 + 1 / ξ - 1 / ξ : ℝ) = 1 by ring, Real.Gamma_one, mul_one]
  ring

theorem properDist_throat {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (_hxi : ξ < 0)
    (hc : ∀ n : ℕ, 1 + 1 / ξ + n ≠ 0) :
    properDist r₀ ξ r₀ = 0 := by
  rw [properDist_def, div_self hr₀.ne', Real.one_rpow, ordinaryHypergeometric_eq_tsum]
  dsimp only
  simp only [one_pow, smul_eq_mul, mul_one]
  rw [show (fun n : ℕ ↦ (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2) *
      (ascPochhammer ℝ n).eval (1 / ξ) * ((ascPochhammer ℝ n).eval (1 + 1 / ξ))⁻¹) =
      ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / ξ) (1 + 1 / ξ) from rfl,
    tsum_properDist_throat_val hc, properDistThroatConst_def]
  ring

theorem tendsto_properDist_throat {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hc : ∀ n : ℕ, 1 + 1 / ξ + n ≠ 0) :
    Tendsto (properDist r₀ ξ) (𝓝[>] r₀) (𝓝 0) := by
  have hz_lim : Tendsto (fun r : ℝ ↦ (r / r₀) ^ ξ) (𝓝[>] r₀) (𝓝 1) := by
    have hc_at : ContinuousAt (fun r : ℝ ↦ (r / r₀) ^ ξ) r₀ :=
      (continuousAt_id.div_const r₀).rpow_const (Or.inl (div_pos hr₀ hr₀).ne')
    simpa [div_self hr₀.ne'] using hc_at.tendsto.mono_left nhdsWithin_le_nhds
  have hsum_bound := Real.summable_ordinaryHypergeometricCoefficient (a := 1 / 2) (b := 1 / ξ)
    (c := 1 + 1 / ξ) hc (by linarith)
  have hF_lim : Tendsto (fun r : ℝ ↦ ordinaryHypergeometric (1 / 2) (1 / ξ) (1 + 1 / ξ)
      ((r / r₀) ^ ξ)) (𝓝[>] r₀)
      (𝓝 (∑' n : ℕ, ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / ξ) (1 + 1 / ξ) n)) := by
    simp_rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, smul_eq_mul]
    refine tendsto_tsum_of_dominated_convergence hsum_bound
      (fun n ↦ by simpa using (hz_lim.pow n).const_mul _) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r₀ < r) n
    have h0 := (Real.rpow_pos_of_pos (div_pos (hr₀.trans hr) hr₀) ξ).le
    have h1 := (Real.rpow_lt_rpow_of_neg zero_lt_one ((one_lt_div hr₀).mpr hr) hxi).le.trans_eq
      (Real.one_rpow ξ)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0 h1)
  rw [tsum_properDist_throat_val hc] at hF_lim
  have hsub := ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hF_lim).sub_const
    (properDistThroatConst r₀ ξ)
  rw [properDistThroatConst_def, show r₀ * (Real.sqrt Real.pi * Real.Gamma (1 + 1 / ξ) /
      Real.Gamma (1 / 2 + 1 / ξ)) - r₀ * Real.sqrt Real.pi * Real.Gamma (1 + 1 / ξ) /
      Real.Gamma (1 / 2 + 1 / ξ) = 0 by ring] at hsub
  exact hsub.congr fun r ↦ (properDist_def r₀ ξ r).symm

theorem properDist_eq_integral {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hc : ∀ n : ℕ, 1 + 1 / ξ + n ≠ 0) (hr : r₀ ≤ r) :
    properDist r₀ ξ r = ∫ s in r₀..r, 1 / Real.sqrt (radialMetricFactor r₀ ξ s) := by
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · simp [properDist_throat hr₀ hxi hc]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr_lt
    (fun s hs ↦ hasDerivAt_properDist hr₀ hxi hc hs.1)
    (intervalIntegrable_inv_sqrt_radialMetricFactor hr₀ hxi hr)
    (tendsto_properDist_throat hr₀ hxi hc)
    (hasDerivAt_properDist hr₀ hxi hc hr_lt).continuousAt.continuousWithinAt
  linarith

/-- Elementary proper radial distance for `ξ = -1`:
`l(r) = r √(1 - r₀ / r) + r₀ artanh √(1 - r₀ / r)`. -/
def properDistNegOne (r₀ r : ℝ) : ℝ :=
  r * Real.sqrt (1 - r₀ / r) + r₀ * Real.artanh (Real.sqrt (1 - r₀ / r))

theorem properDistNegOne_def (r₀ r : ℝ) :
    properDistNegOne r₀ r =
      r * Real.sqrt (1 - r₀ / r) + r₀ * Real.artanh (Real.sqrt (1 - r₀ / r)) := by
  rfl

@[simp] theorem properDistNegOne_throat {r₀ : ℝ} (hr₀ : 0 < r₀) :
    properDistNegOne r₀ r₀ = 0 := by
  rw [properDistNegOne_def, div_self hr₀.ne', sub_self, Real.sqrt_zero, mul_zero,
    Real.artanh_zero, mul_zero, add_zero]

private lemma hasDerivAt_artanh {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt Real.artanh (1 / (1 - u ^ 2)) u := by
  have h1pu : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have hq := ((hasDerivAt_id u).const_add 1).div ((hasDerivAt_id u).const_sub 1) h1mu.ne'
  have hlog := (hq.log (div_pos h1pu h1mu).ne').const_mul (1 / 2 : ℝ)
  refine (hlog.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hu1 hu2] with x hx
    exact Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩
  · have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith
    dsimp only [Pi.div_apply, id_eq]
    field_simp [h1pu.ne', h1mu.ne', hsq]; ring

theorem hasDerivAt_properDistNegOne {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r) :
    HasDerivAt (properDistNegOne r₀) (1 / Real.sqrt (radialMetricFactor r₀ (-1) r)) r := by
  have hr_pos := hr₀.trans hr
  have hf_pos : 0 < 1 - r₀ / r := by
    rw [← radialMetricFactor_neg_one]; exact radialMetricFactor_pos hr₀ (by norm_num) hr
  have hu_pos := Real.sqrt_pos.mpr hf_pos
  have hu_lt : Real.sqrt (1 - r₀ / r) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, sub_lt_self_iff]; exact div_pos hr₀ hr_pos
  have hf_der : HasDerivAt (fun s : ℝ ↦ 1 - r₀ / s) (r₀ / r ^ 2) r := by
    have hinv := (((hasDerivAt_id r).inv hr_pos.ne').const_mul r₀).const_sub 1
    refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [div_eq_mul_inv])).congr_deriv ?_
    dsimp only [id_eq]; field_simp [hr_pos.ne']
  have hu_der := HasDerivAt.sqrt hf_der hf_pos.ne'
  have hart_der := (hasDerivAt_artanh (by linarith) hu_lt).comp r hu_der
  have hsum := ((hasDerivAt_id r).mul hu_der).add (hart_der.const_mul r₀)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp [properDistNegOne_def])).congr_deriv ?_
  have hsq : Real.sqrt (1 - r₀ / r) ^ 2 = 1 - r₀ / r := Real.sq_sqrt hf_pos.le
  rw [radialMetricFactor_neg_one, hsq, show 1 - (1 - r₀ / r) = r₀ / r by ring]
  dsimp only [id_eq]
  field_simp [hr₀.ne', hr_pos.ne', hu_pos.ne']
  rw [Real.sq_sqrt (div_nonneg (sub_pos.mpr hr).le hr_pos.le)]
  field_simp [hr_pos.ne']; ring

theorem tendsto_properDistNegOne_throat {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (properDistNegOne r₀) (𝓝[>] r₀) (𝓝 0) := by
  have hu : ContinuousAt (fun s : ℝ ↦ Real.sqrt (1 - r₀ / s)) r₀ :=
    (continuousAt_const.sub (continuousAt_const.div continuousAt_id hr₀.ne')).sqrt
  have hart : ContinuousAt Real.artanh 0 :=
    (hasDerivAt_artanh (by norm_num) (by norm_num)).continuousAt
  have hcont : ContinuousAt (properDistNegOne r₀) r₀ := by
    rw [show properDistNegOne r₀ =
        fun s ↦ s * Real.sqrt (1 - r₀ / s) + r₀ * Real.artanh (Real.sqrt (1 - r₀ / s)) from
      funext (properDistNegOne_def r₀)]
    exact (continuousAt_id.mul hu).add
      (continuousAt_const.mul (hart.comp_of_eq hu (by simp [div_self hr₀.ne'])))
  simpa [properDistNegOne_throat hr₀] using hcont.tendsto.mono_left nhdsWithin_le_nhds

theorem properDistNegOne_eq_integral {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r) :
    properDistNegOne r₀ r = ∫ s in r₀..r, 1 / Real.sqrt (radialMetricFactor r₀ (-1) s) := by
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · rw [properDistNegOne_throat hr₀, intervalIntegral.integral_same]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr_lt
    (fun s hs ↦ hasDerivAt_properDistNegOne hr₀ hs.1)
    (intervalIntegrable_inv_sqrt_radialMetricFactor hr₀ (by norm_num) hr)
    (tendsto_properDistNegOne_throat hr₀)
    (hasDerivAt_properDistNegOne hr₀ hr_lt).continuousAt.continuousWithinAt
  linarith

/-! ### 5. Source Discrepancy Disproofs and Repairs -/

theorem erratum1_claimed_slope_ne {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0) (hr : r₀ < r) :
    1 + (1 / Real.sqrt (radialMetricFactor r₀ ξ r)) ^ 2 ≠ 1 / radialMetricFactor r₀ ξ r := by
  have hf := radialMetricFactor_pos hr₀ hxi hr
  rw [div_pow, one_pow, Real.sq_sqrt hf.le]; linarith

theorem erratum1_counterexample :
    1 + (1 / Real.sqrt (radialMetricFactor 1 (-1) 2)) ^ 2 ≠ 1 / radialMetricFactor 1 (-1) 2 :=
  erratum1_claimed_slope_ne zero_lt_one (by norm_num) (by norm_num)

/-- Unscaled proper-distance expression from `main.tex` Eq. `(A.4)` missing the factor `r₀` in the
throat constant. -/
def claimedUnscaledProperDist (r₀ ξ r : ℝ) : ℝ :=
  r * ordinaryHypergeometric (1 / 2) (1 / ξ) (1 + 1 / ξ) ((r / r₀) ^ ξ) -
    Real.sqrt Real.pi * Real.Gamma (1 + 1 / ξ) / Real.Gamma (1 / 2 + 1 / ξ)

theorem claimedUnscaledProperDist_def (r₀ ξ r : ℝ) :
    claimedUnscaledProperDist r₀ ξ r =
      r * ordinaryHypergeometric (1 / 2) (1 / ξ) (1 + 1 / ξ) ((r / r₀) ^ ξ) -
        Real.sqrt Real.pi * Real.Gamma (1 + 1 / ξ) / Real.Gamma (1 / 2 + 1 / ξ) := by
  rfl

theorem tendsto_claimedUnscaledProperDist {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hc : ∀ n : ℕ, 1 + 1 / ξ + n ≠ 0) :
    Tendsto (claimedUnscaledProperDist r₀ ξ) (𝓝[>] r₀)
      (𝓝 ((r₀ - 1) * Real.sqrt Real.pi * Real.Gamma (1 + 1 / ξ) / Real.Gamma (1 / 2 + 1 / ξ))) := by
  have h := (tendsto_properDist_throat hr₀ hxi hc).add_const
    ((r₀ - 1) * Real.sqrt Real.pi * Real.Gamma (1 + 1 / ξ) / Real.Gamma (1 / 2 + 1 / ξ))
  rw [zero_add] at h
  refine h.congr fun r ↦ ?_
  rw [claimedUnscaledProperDist_def, properDist_def, properDistThroatConst_def]; ring

theorem erratum2_unscaled_limit_ne_zero {r₀ ξ : ℝ} (_hr₀ : 0 < r₀) (hr₀_ne : r₀ ≠ 1) (_hxi : ξ < 0)
    (hc : ∀ n : ℕ, 1 + 1 / ξ + n ≠ 0) (hden : ∀ n : ℕ, 1 / 2 + 1 / ξ + n ≠ 0) :
    (r₀ - 1) * Real.sqrt Real.pi * Real.Gamma (1 + 1 / ξ) / Real.Gamma (1 / 2 + 1 / ξ) ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hr₀_ne)
    (Real.sqrt_pos.mpr Real.pi_pos).ne') (Real.Gamma_ne_zero fun k hk ↦ hc k (by linarith)))
    (Real.Gamma_ne_zero fun k hk ↦ hden k (by linarith))

theorem erratum2_unscaled_not_tendsto_zero {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hr₀_ne : r₀ ≠ 1)
    (hxi : ξ < 0) (hc : ∀ n : ℕ, 1 + 1 / ξ + n ≠ 0)
    (hden : ∀ n : ℕ, 1 / 2 + 1 / ξ + n ≠ 0) :
    ¬ Tendsto (claimedUnscaledProperDist r₀ ξ) (𝓝[>] r₀) (𝓝 0) := fun h0 ↦
  erratum2_unscaled_limit_ne_zero hr₀ hr₀_ne hxi hc hden
    (tendsto_nhds_unique (tendsto_claimedUnscaledProperDist hr₀ hxi hc) h0)

theorem erratum2_unscaled_counterexample :
    ¬ Tendsto (claimedUnscaledProperDist 2 (-3)) (𝓝[>] 2) (𝓝 0) :=
  erratum2_unscaled_not_tendsto_zero (by norm_num) (by norm_num) (by norm_num)
    (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem erratum2_resonant_denom_zero (k : ℕ) :
    (1 + 1 / (-(1 / ((k : ℝ) + 1)))) + (k : ℝ) = 0 := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk]; ring

theorem erratum3_embeddingDeriv_lt_properDeriv {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hr : r₀ < r) :
    embeddingHeightDeriv r₀ ξ r < 1 / Real.sqrt (radialMetricFactor r₀ ξ r) := by
  have hpow : (r / r₀) ^ (ξ / 2) < 1 := by
    simpa using Real.rpow_lt_rpow_of_neg zero_lt_one ((one_lt_div hr₀).mpr hr) (by linarith)
  rw [embeddingHeightDeriv_def]
  exact div_lt_div_of_pos_right hpow (Real.sqrt_pos.mpr (radialMetricFactor_pos hr₀ hxi hr))

theorem erratum3_properDeriv_ne_embeddingDeriv {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hr : r₀ < r) :
    1 / Real.sqrt (radialMetricFactor r₀ ξ r) ≠ embeddingHeightDeriv r₀ ξ r :=
  (erratum3_embeddingDeriv_lt_properDeriv hr₀ hxi hr).ne'

theorem erratum3_embeddingHeight_lt_integral {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hr : r₀ < r) :
    embeddingHeight r₀ ξ r < ∫ s in r₀..r, 1 / Real.sqrt (radialMetricFactor r₀ ξ s) := by
  let m : ℝ := (r₀ + r) / 2
  have hm1 : r₀ < m := by dsimp [m]; linarith
  have hm2 : m < r := by dsimp [m]; linarith
  have hint_z1 := intervalIntegrable_embeddingHeightDeriv hr₀ hxi hm1.le
  have hint_l1 := intervalIntegrable_inv_sqrt_radialMetricFactor hr₀ hxi hm1.le
  have hsub : Set.uIcc m r ⊆ Set.uIcc r₀ r :=
    Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hm1.le, hm2.le⟩)) Set.right_mem_uIcc
  have hint_z2 := (intervalIntegrable_embeddingHeightDeriv hr₀ hxi hr.le).mono_set hsub
  have hint_l2 := (intervalIntegrable_inv_sqrt_radialMetricFactor hr₀ hxi hr.le).mono_set hsub
  have hle1 : ∫ s in r₀..m, embeddingHeightDeriv r₀ ξ s ≤
      ∫ s in r₀..m, 1 / Real.sqrt (radialMetricFactor r₀ ξ s) := by
    refine intervalIntegral.integral_mono_on hm1.le hint_z1 hint_l1 fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
    · simp [embeddingHeightDeriv_def, radialMetricFactor_throat hr₀]
    · exact (erratum3_embeddingDeriv_lt_properDeriv hr₀ hxi hs_gt).le
  have hlt2 : ∫ s in m..r, embeddingHeightDeriv r₀ ξ s <
      ∫ s in m..r, 1 / Real.sqrt (radialMetricFactor r₀ ξ s) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hm2
      (continuousOn_embeddingHeightDeriv hr₀ hxi fun _ hy ↦ hm1.trans_le hy.1)
      (continuousOn_inv_sqrt_radialMetricFactor hr₀ hxi fun _ hy ↦ hm1.trans_le hy.1)
      (fun s hs ↦ (erratum3_embeddingDeriv_lt_properDeriv hr₀ hxi (hm1.trans hs.1)).le)
      ⟨r, Set.right_mem_Icc.mpr hm2.le, erratum3_embeddingDeriv_lt_properDeriv hr₀ hxi hr⟩
  rw [embeddingHeight_def,
    ← intervalIntegral.integral_add_adjacent_intervals hint_z1 hint_z2,
    ← intervalIntegral.integral_add_adjacent_intervals hint_l1 hint_l2]
  exact add_lt_add_of_le_of_lt hle1 hlt2

theorem erratum3_embeddingHeight_lt_properDist {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hc : ∀ n : ℕ, 1 + 1 / ξ + n ≠ 0) (hr : r₀ < r) :
    embeddingHeight r₀ ξ r < properDist r₀ ξ r := by
  rw [properDist_eq_integral hr₀ hxi hc hr.le]
  exact erratum3_embeddingHeight_lt_integral hr₀ hxi hr

theorem erratum3_properDist_ne_pm_embeddingHeight {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hc : ∀ n : ℕ, 1 + 1 / ξ + n ≠ 0) (hr : r₀ < r) :
    properDist r₀ ξ r ≠ embeddingHeight r₀ ξ r ∧
      properDist r₀ ξ r ≠ -embeddingHeight r₀ ξ r := by
  have hlt := erratum3_embeddingHeight_lt_properDist hr₀ hxi hc hr
  have hnn : 0 ≤ embeddingHeight r₀ ξ r := by
    rw [embeddingHeight_def]
    refine intervalIntegral.integral_nonneg hr.le fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
    · simp [embeddingHeightDeriv_def, radialMetricFactor_throat hr₀]
    · exact (embeddingHeightDeriv_pos hr₀ hxi hs_gt).le
  exact ⟨hlt.ne', by linarith⟩

theorem erratum3_embeddingHeightNegOne_lt_properDistNegOne {r₀ r : ℝ} (hr₀ : 0 < r₀)
    (hr : r₀ < r) :
    embeddingHeightNegOne r₀ r < properDistNegOne r₀ r := by
  rw [← embeddingHeight_neg_one_eq hr₀ hr.le, properDistNegOne_eq_integral hr₀ hr.le]
  exact erratum3_embeddingHeight_lt_integral hr₀ (by norm_num) hr

theorem erratum2_neg_one_properDistNegOne_ne_embeddingHeight :
    properDistNegOne 1 2 ≠ embeddingHeight 1 (-1) 2 := by
  rw [embeddingHeight_neg_one_eq zero_lt_one (by norm_num)]
  exact (erratum3_embeddingHeightNegOne_lt_properDistNegOne zero_lt_one (by norm_num)).ne'

end Papers.arxiv_2607_19657
