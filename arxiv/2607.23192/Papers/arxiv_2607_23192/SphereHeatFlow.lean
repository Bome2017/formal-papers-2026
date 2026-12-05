module

public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Sphere Heat Flow and Analytical Eigenfield Evolution

Formalizes Section 5.1 (`main.tex` lines 1399–1545) of Alvaro Almeida Gomez and Jorge Duque Franco,
*Data-Driven Diffusion Processes on Differential Forms via the Projected Ambient Connection
Laplacian* (`arXiv:2607.23192`):

1. **Sphere parametrization** `\label{eq:param}`: `sphereParamVec` and `sphereParam` mapping
   `[0, 1] × [0, 1]` surjectively onto the unit sphere `S² ⊂ ℝ³`.
2. **Initial tangent vector field** `\label{eq:v1}`: `v1Init`, its tangency, gradient
   representation, smoothness, and nonvanishing.
3. **Exact ambient and projected connection Laplacians**: componentwise spherical
   Laplace–Beltrami computation `laplaceBeltrami_v1Init_coord` and the eigenfield identity
   `projectedAmbientLaplacian_v1Init` (`\tilde{Δ}_∇ v_1^0 = -2 v_1^0`).
4. **Analytical heat flow solution** `\label{eq:heat_solution}`: `v1HeatSol`, tangency,
   exponential decay `tendsto_v1HeatSol_atTop`, and differential equation `hasDerivAt_v1HeatSol`
   (`∂_t v = \tilde{Δ}_∇ v`, noting the sign discrepancy with `∂_t v = -\tilde{Δ}_∇ v` in
   `hasDerivAt_v1HeatSol_ne_neg`).

## Main declarations

* `Papers.«arxiv-2607.23192».SphereHeatFlow.sphereParamVec`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.norm_sphereParamVec`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.sphereParamVec_mem_sphere`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.sphereParam`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.surjOn_sphereParam`.
* `Papers.«arxiv-2607.23192».SphereHeatFlow.onesVec3`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.v1Init`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.inner_v1Init_self_sphere`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.v1Init_mem_tangent`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.v1Init_eq_mvfderiv_mgradient`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.contMDiff_v1Init`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.v1Init_ne_zero`.
* `Papers.«arxiv-2607.23192».SphereHeatFlow.sphereTangentProj`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.sphereTangentProj_eq_starProjection`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.laplaceBeltrami_v1Init_coord`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.projectedAmbientLaplacian_v1Init`.
* `Papers.«arxiv-2607.23192».SphereHeatFlow.v1HeatSol`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.v1HeatSol_zero`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.v1HeatSol_mem_tangent`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.hasDerivAt_v1HeatSol`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.hasDerivAt_v1HeatSol_ne_neg`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.tendsto_v1HeatSol_atTop`.

## Source correspondence

* `eq:param` (`main.tex` lines 1419–1430): `sphereParamVec`, `sphereParam`, `surjOn_sphereParam`.
* `eq:v1` (`main.tex` lines 1448–1458): `onesVec3`, `v1Init`, `v1Init_mem_tangent`,
  `v1Init_eq_mvfderiv_mgradient`, `contMDiff_v1Init`.
* Componentwise & projected Laplacian (`main.tex` lines 1480–1500):
  `laplaceBeltrami_v1Init_coord`, `projectedAmbientLaplacian_v1Init`.
* `eq:heat_solution` (`main.tex` lines 1502–1516): `v1HeatSol`, `v1HeatSol_zero`,
  `hasDerivAt_v1HeatSol`, `hasDerivAt_v1HeatSol_ne_neg`, `tendsto_v1HeatSol_atTop`.

## Formalization notes

* Heat equation sign convention (`eq:heat_forms` line 1307 and line 1503 vs `eq:heat_solution`
  line 1510): with `\tilde{Δ}_∇ v_1^0 = -2 v_1^0`, `v(t) = e^{-2t} v_1^0` solves
  `∂_t v = +\tilde{Δ}_∇ v` (`hasDerivAt_v1HeatSol`) rather than `∂_t v = -\tilde{Δ}_∇ v`
  (`hasDerivAt_v1HeatSol_ne_neg`).
-/

@[expose] public section

noncomputable section

open Bundle Filter Manifold Metric Module Real Set Topology
open scoped ContDiff InnerProductSpace Laplacian Matrix.Norms.L2Operator

namespace Papers.arxiv_2607_23192.SphereHeatFlow

/-! ### Section 1: Sphere parametrization `\Phi : [0, 1] × [0, 1] → S²` -/

/-- The standard polar–azimuthal parametrization `\Phi(u, v)` of the unit sphere `S² ⊂ ℝ³`. -/
def sphereParamVec (u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Real.sin (Real.pi * u) * Real.cos (2 * Real.pi * v),
      Real.sin (Real.pi * u) * Real.sin (2 * Real.pi * v),
      Real.cos (Real.pi * u)]

/-- Coordinate evaluation of `sphereParamVec`. -/
theorem sphereParamVec_def (u v : ℝ) :
    sphereParamVec u v =
      WithLp.toLp 2
        ![Real.sin (Real.pi * u) * Real.cos (2 * Real.pi * v),
          Real.sin (Real.pi * u) * Real.sin (2 * Real.pi * v),
          Real.cos (Real.pi * u)] := rfl

@[simp, grind =]
theorem sphereParamVec_zero (u v : ℝ) :
    sphereParamVec u v 0 = Real.sin (Real.pi * u) * Real.cos (2 * Real.pi * v) := rfl

@[simp, grind =]
theorem sphereParamVec_one (u v : ℝ) :
    sphereParamVec u v 1 = Real.sin (Real.pi * u) * Real.sin (2 * Real.pi * v) := rfl

@[simp, grind =]
theorem sphereParamVec_two (u v : ℝ) :
    sphereParamVec u v 2 = Real.cos (Real.pi * u) := rfl

/-- Every value of `sphereParamVec` has unit Euclidean norm. -/
theorem norm_sphereParamVec (u v : ℝ) : ‖sphereParamVec u v‖ = 1 := by
  have hsq : ‖sphereParamVec u v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, sphereParamVec_zero, sphereParamVec_one,
      sphereParamVec_two]
    calc
      (Real.sin (Real.pi * u) * Real.cos (2 * Real.pi * v)) ^ 2 +
          (Real.sin (Real.pi * u) * Real.sin (2 * Real.pi * v)) ^ 2 +
          Real.cos (Real.pi * u) ^ 2
        = Real.sin (Real.pi * u) ^ 2 *
            (Real.cos (2 * Real.pi * v) ^ 2 + Real.sin (2 * Real.pi * v) ^ 2) +
          Real.cos (Real.pi * u) ^ 2 := by ring
      _ = Real.sin (Real.pi * u) ^ 2 * 1 + Real.cos (Real.pi * u) ^ 2 := by
            rw [Real.cos_sq_add_sin_sq]
      _ = 1 := by rw [mul_one, Real.sin_sq_add_cos_sq]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (sphereParamVec u v)])

/-- Every value of `sphereParamVec` lies on the unit sphere `Metric.sphere 0 1`. -/
theorem sphereParamVec_mem_sphere (u v : ℝ) :
    sphereParamVec u v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact norm_sphereParamVec u v

/-- The sphere-valued parametrization `\Phi : ℝ × ℝ → S²`. -/
def sphereParam (u v : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨sphereParamVec u v, sphereParamVec_mem_sphere u v⟩

/-- Coordinate coercion of `sphereParam`. -/
@[simp, grind =]
theorem coe_sphereParam (u v : ℝ) :
    (sphereParam u v : EuclideanSpace ℝ (Fin 3)) = sphereParamVec u v := rfl

/-- The parametrization `\Phi` maps `[0, 1] × [0, 1]` surjectively onto `S²`. -/
theorem surjOn_sphereParam :
    Set.SurjOn (fun p : ℝ × ℝ ↦ sphereParam p.1 p.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) Set.univ := by
  intro x _
  have hxnorm : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hxsq :
      (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
        (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hxnorm
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  set z : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 2
  have hz_abs : |z| ≤ 1 := by
    have hzsq : z ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0),
        sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 1)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hz_Icc : z ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hz_abs
  set u : ℝ := Real.arccos z / Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu_mem : u ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg (Real.arccos_nonneg z) hpi.le, ?_⟩
    exact (div_le_one hpi).mpr (Real.arccos_le_pi z)
  have hpiu : Real.pi * u = Real.arccos z := by
    dsimp [u]
    field_simp [hpi.ne']
  have hcos_u : Real.cos (Real.pi * u) = z := by
    rw [hpiu]
    exact Real.cos_arccos hz_Icc.1 hz_Icc.2
  have hsin_u : Real.sin (Real.pi * u) = Real.sqrt (1 - z ^ 2) := by
    rw [hpiu]
    exact Real.sin_arccos z
  set w : ℂ :=
    ⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩
  have hw_norm : ‖w‖ = Real.sqrt (1 - z ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    linarith [hxsq]
  let v : ℝ := if 0 ≤ w.arg then w.arg / (2 * Real.pi) else (w.arg + 2 * Real.pi) / (2 * Real.pi)
  have hv_mem : v ∈ Set.Icc 0 1 := by
    have harg_le : w.arg ≤ Real.pi := Complex.arg_le_pi w
    have harg_gt : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
    dsimp [v]
    split_ifs with harg
    · refine ⟨div_nonneg harg (by positivity), (div_le_one (by positivity)).mpr ?_⟩
      linarith
    · push Not at harg
      refine ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr ?_⟩
      linarith
  have h2piv_cos : Real.cos (2 * Real.pi * v) = Real.cos w.arg := by
    dsimp [v]
    split_ifs with harg
    · congr 1
      field_simp [hpi.ne']
    · have h2pi : 2 * Real.pi * ((w.arg + 2 * Real.pi) / (2 * Real.pi)) = w.arg + 2 * Real.pi := by
        field_simp [hpi.ne']
      rw [h2pi, Real.cos_add_two_pi]
  have h2piv_sin : Real.sin (2 * Real.pi * v) = Real.sin w.arg := by
    dsimp [v]
    split_ifs with harg
    · congr 1
      field_simp [hpi.ne']
    · have h2pi : 2 * Real.pi * ((w.arg + 2 * Real.pi) / (2 * Real.pi)) = w.arg + 2 * Real.pi := by
        field_simp [hpi.ne']
      rw [h2pi, Real.sin_add_two_pi]
  refine ⟨(u, v), ⟨hu_mem, hv_mem⟩, Subtype.ext ?_⟩
  ext i
  fin_cases i
  · change Real.sin (Real.pi * u) * Real.cos (2 * Real.pi * v) =
      (x : EuclideanSpace ℝ (Fin 3)) 0
    rw [hsin_u, h2piv_cos, ← hw_norm, Complex.norm_mul_cos_arg]
  · change Real.sin (Real.pi * u) * Real.sin (2 * Real.pi * v) =
      (x : EuclideanSpace ℝ (Fin 3)) 1
    rw [hsin_u, h2piv_sin, ← hw_norm, Complex.norm_mul_sin_arg]
  · change Real.cos (Real.pi * u) = (x : EuclideanSpace ℝ (Fin 3)) 2
    exact hcos_u

/-! ### Section 2: Initial tangent vector field `v₁⁰` -/

/-- The constant ambient vector `(1, 1, 1) ∈ ℝ³`. -/
def onesVec3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]

/-- Coordinate evaluation of `onesVec3`. -/
@[simp, grind =]
theorem onesVec3_apply (i : Fin 3) : onesVec3 i = 1 := by
  fin_cases i <;> rfl

/-- The squared Euclidean norm of `onesVec3` is `3`. -/
theorem norm_sq_onesVec3 : ‖onesVec3‖ ^ 2 = 3 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [onesVec3_apply, Real.norm_eq_abs, abs_one, one_pow]
  norm_num

/-- Orthogonal projection of an ambient vector `w ∈ ℝ³` onto the tangent space `T_p S²`. -/
def sphereTangentProj (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  w - ⟪w, (p : EuclideanSpace ℝ (Fin 3))⟫_ℝ • (p : EuclideanSpace ℝ (Fin 3))

/-- Definitional formula for `sphereTangentProj`. -/
theorem sphereTangentProj_def (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (w : EuclideanSpace ℝ (Fin 3)) :
    sphereTangentProj p w =
      w - ⟪w, (p : EuclideanSpace ℝ (Fin 3))⟫_ℝ • (p : EuclideanSpace ℝ (Fin 3)) := rfl

/-- Coordinate formula for `sphereTangentProj`. -/
@[simp, grind =]
theorem sphereTangentProj_apply (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    sphereTangentProj p w i =
      w i - ⟪w, (p : EuclideanSpace ℝ (Fin 3))⟫_ℝ * (p : EuclideanSpace ℝ (Fin 3)) i := rfl

/-- `sphereTangentProj p` agrees with the orthogonal projection onto `(ℝ ∙ p)ᗮ`. -/
theorem sphereTangentProj_eq_starProjection
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (w : EuclideanSpace ℝ (Fin 3)) :
    sphereTangentProj p w =
      (Submodule.span ℝ {(p : EuclideanSpace ℝ (Fin 3))})ᗮ.starProjection w := by
  have hp : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ hp w,
    real_inner_comm]
  rfl

/-- `sphereTangentProj p w` is orthogonal to `p`. -/
theorem inner_sphereTangentProj_self (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (w : EuclideanSpace ℝ (Fin 3)) :
    ⟪sphereTangentProj p w, (p : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
  have hp : ⟪(p : EuclideanSpace ℝ (Fin 3)), (p : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p.2, one_pow]
  rw [sphereTangentProj_def, inner_sub_left, real_inner_smul_left, hp]
  ring

/-- `sphereTangentProj p` commutes with real scalar multiplication. -/
theorem sphereTangentProj_smul (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (c : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    sphereTangentProj p (c • w) = c • sphereTangentProj p w := by
  simp only [sphereTangentProj_def, real_inner_smul_left, smul_sub, smul_smul]

/-- The initial tangent vector field `v₁⁰(p) = (1, 1, 1) - ⟨(1, 1, 1), p⟩ p` on `S²`. -/
def v1Init (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 3) :=
  onesVec3 - ⟪onesVec3, (p : EuclideanSpace ℝ (Fin 3))⟫_ℝ • (p : EuclideanSpace ℝ (Fin 3))

/-- Definitional formula for `v1Init`. -/
theorem v1Init_def (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    v1Init p =
      onesVec3 - ⟪onesVec3, (p : EuclideanSpace ℝ (Fin 3))⟫_ℝ • (p : EuclideanSpace ℝ (Fin 3)) :=
  rfl

/-- Coordinate formula for `v1Init`. -/
@[simp, grind =]
theorem v1Init_apply (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 3) :
    v1Init p i =
      onesVec3 i - ⟪onesVec3, (p : EuclideanSpace ℝ (Fin 3))⟫_ℝ *
        (p : EuclideanSpace ℝ (Fin 3)) i := rfl

/-- `v1Init p` is orthogonal to the radius vector `p`. -/
theorem inner_v1Init_self_sphere (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪v1Init p, (p : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 :=
  inner_sphereTangentProj_self p onesVec3

/-- `v1Init p` lies in the tangent hyperplane `(ℝ ∙ p)ᗮ`. -/
theorem v1Init_mem_tangent (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    v1Init p ∈ (Submodule.span ℝ {(p : EuclideanSpace ℝ (Fin 3))})ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  exact inner_v1Init_self_sphere p

/-- `v1Init p` is the ambient pushforward of the intrinsic spherical gradient of the height
function `q ↦ ⟪(1, 1, 1), q⟫`. -/
theorem v1Init_eq_mvfderiv_mgradient (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    v1Init p =
      mvfderiv (𝓡 2) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3)) p
        (TauCeti.Manifold.mgradient (𝓡 2)
          (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            ⟪onesVec3, (q : EuclideanSpace ℝ (Fin 3))⟫_ℝ) p) := by
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  exact (TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere onesVec3 p).symm

/-- `v1Init` is `C^∞` on `S²` as an `ℝ³`-valued map. -/
theorem contMDiff_v1Init :
    ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ v1Init := by
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hcoe : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_coe_sphere
  have hinner : ContMDiff (𝓡 2) 𝓘(ℝ) ∞
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ⟪onesVec3, (q : EuclideanSpace ℝ (Fin 3))⟫_ℝ) :=
    ((innerSL ℝ onesVec3).contDiff.contMDiff.of_le le_top).comp hcoe
  have hsmul : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ⟪onesVec3, (q : EuclideanSpace ℝ (Fin 3))⟫_ℝ • (q : EuclideanSpace ℝ (Fin 3))) :=
    hinner.smul hcoe
  have hneg : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        -(⟪onesVec3, (q : EuclideanSpace ℝ (Fin 3))⟫_ℝ • (q : EuclideanSpace ℝ (Fin 3)))) :=
    contDiff_neg.contMDiff.comp hsmul
  have hv1 : v1Init = fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ onesVec3 +
      -(⟪onesVec3, (q : EuclideanSpace ℝ (Fin 3))⟫_ℝ • (q : EuclideanSpace ℝ (Fin 3))) := by
    funext q
    simp [v1Init_def, sub_eq_add_neg]
  rw [hv1]
  exact (contMDiff_const (c := onesVec3)).add hneg

/-- `v1Init` does not vanish identically on `S²` (witnessed at `(1, 0, 0)`). -/
theorem v1Init_ne_zero : ∃ p, v1Init p ≠ 0 := by
  let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨p₀, fun h ↦ ?_⟩
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) h
  have hp1 : (p₀ : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
    simp [p₀]
  simp [v1Init_apply, hp1] at h1

/-! ### Section 3: Exact ambient and projected connection Laplacians on `S²` -/

/-- Exact componentwise spherical Laplace–Beltrami formula for `v1Init`:
`Δ_{S²}(v₁⁰)_i(p) = (-2 (1, 1, 1) + 6 ⟨(1, 1, 1), p⟩ p)_i`. -/
theorem laplaceBeltrami_v1Init_coord
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 3) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 2) (fun q ↦ v1Init q i) p =
      ((-2 : ℝ) • onesVec3 +
        (6 * ⟪onesVec3, (p : EuclideanSpace ℝ (Fin 3))⟫_ℝ) •
          (p : EuclideanSpace ℝ (Fin 3))) i := by
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  let F : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ onesVec3 i - ⟪onesVec3, x⟫_ℝ * x i
  have hF_eq : (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ v1Init q i) =
      F ∘ ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) := by
    funext q
    simp [F, v1Init_apply]
  have hcoord_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff
  have hinner_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪onesVec3, x⟫_ℝ) :=
    (innerSL ℝ onesVec3).contDiff
  have hF_cd : ContDiff ℝ 2 F :=
    (contDiff_const.sub (hinner_cd.mul hcoord_cd)).of_le (by simp)
  have hcoord_diff (x : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt
  have hinner_diff (x : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪onesVec3, y⟫_ℝ) (innerSL ℝ onesVec3) x :=
    (innerSL ℝ onesVec3).hasFDerivAt
  have hF_fderiv (x : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ F x =
        -((⟪onesVec3, x⟫_ℝ • EuclideanSpace.proj i) + (x i • innerSL ℝ onesVec3)) := by
    have hmul := (hinner_diff x).mul (hcoord_diff x)
    have hsub := (hasFDerivAt_const (onesVec3 i) x).sub hmul
    have hF_sub : F = (fun _ : EuclideanSpace ℝ (Fin 3) ↦ onesVec3 i) -
        ((fun y ↦ ⟪onesVec3, y⟫_ℝ) * (fun y ↦ y i)) := rfl
    rw [hF_sub, hsub.fderiv, zero_sub]
  have hF_fderiv_apply (x u : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ F x u = -(⟪onesVec3, x⟫_ℝ * u i + x i * ⟪onesVec3, u⟫_ℝ) := by
    rw [hF_fderiv x]
    simp [smul_eq_mul]
  have hF_fderiv2_apply (x u v : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fun y ↦ fderiv ℝ F y u) x v = -(⟪onesVec3, u⟫_ℝ * v i + u i * ⟪onesVec3, v⟫_ℝ) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ F y u) =
        -((fun y ↦ ⟪onesVec3, y⟫_ℝ * u i) + (fun y ↦ y i * ⟪onesVec3, u⟫_ℝ)) :=
      funext fun y ↦ hF_fderiv_apply y u
    rw [heq]
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪onesVec3, y⟫_ℝ * u i)
        (u i • innerSL ℝ onesVec3) x := by
      simpa [mul_comm] using (hinner_diff x).mul_const (u i)
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i * ⟪onesVec3, u⟫_ℝ)
        (⟪onesVec3, u⟫_ℝ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) x := by
      simpa [mul_comm] using (hcoord_diff x).mul_const ⟪onesVec3, u⟫_ℝ
    rw [(h1.add h2).neg.fderiv]
    simp [smul_eq_mul, add_comm]
  have hF_fderiv_diff (x : EuclideanSpace ℝ (Fin 3)) :
      DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF_cd.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hΔF : Δ F (p : EuclideanSpace ℝ (Fin 3)) = -2 * onesVec3 i := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
      (hF_fderiv_diff (p : EuclideanSpace ℝ (Fin 3)))]
    simp only [EuclideanSpace.basisFun_apply]
    simp_rw [hF_fderiv2_apply]
    rw [Finset.sum_neg_distrib]
    have hterm (j : Fin 3) :
        ⟪onesVec3, EuclideanSpace.single j (1 : ℝ)⟫_ℝ *
          (EuclideanSpace.single j (1 : ℝ)) i +
        (EuclideanSpace.single j (1 : ℝ)) i *
          ⟪onesVec3, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        if j = i then 2 * onesVec3 i else 0 := by
      rw [EuclideanSpace.inner_single_right, RCLike.conj_to_real]
      by_cases hj : j = i
      · subst hj
        norm_num [two_mul]
      · simp [hj]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have h2_eq (u : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fderiv ℝ F) (p : EuclideanSpace ℝ (Fin 3)) u u =
        fderiv ℝ (fun y ↦ fderiv ℝ F y u) (p : EuclideanSpace ℝ (Fin 3)) u := by
    have hd := ((hF_fderiv_diff (p : EuclideanSpace ℝ (Fin 3))).hasFDerivAt.clm_apply
      (hasFDerivAt_const u (p : EuclideanSpace ℝ (Fin 3)))).fderiv
    have h2 := congrArg (fun L ↦ L u) hd
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] at h2
    exact h2.symm
  rw [hF_eq, TauCeti.laplaceBeltrami_comp_coe_sphere hF_cd.contDiffAt, hΔF, h2_eq, hF_fderiv2_apply,
    hF_fderiv_apply]
  simp only [Nat.cast_ofNat, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The projected ambient connection Laplacian sends `v1Init` to `-2 • v1Init`. -/
theorem projectedAmbientLaplacian_v1Init
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereTangentProj p
        (WithLp.toLp 2
          (fun i ↦ TauCeti.Manifold.laplaceBeltrami (𝓡 2) (fun q ↦ v1Init q i) p)) =
      (-2 : ℝ) • v1Init p := by
  have hp : ⟪(p : EuclideanSpace ℝ (Fin 3)), (p : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p.2, one_pow]
  have hvec :
      WithLp.toLp 2
          (fun i ↦ TauCeti.Manifold.laplaceBeltrami (𝓡 2) (fun q ↦ v1Init q i) p) =
        (-2 : ℝ) • onesVec3 +
          (6 * ⟪onesVec3, (p : EuclideanSpace ℝ (Fin 3))⟫_ℝ) •
            (p : EuclideanSpace ℝ (Fin 3)) := by
    ext i
    exact laplaceBeltrami_v1Init_coord p i
  rw [hvec]
  ext i
  simp only [sphereTangentProj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    inner_add_left, real_inner_smul_left, hp, v1Init_apply]
  ring

/-! ### Section 4: Analytical heat flow solution `v(t) = e^{-2t} v₁⁰` -/

/-- Exact analytical heat flow solution `v(t, p) = e^{-2t} v₁⁰(p)` on `S²`. -/
def v1HeatSol (t : ℝ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 3) :=
  Real.exp (-2 * t) • v1Init p

/-- Definitional formula for `v1HeatSol`. -/
theorem v1HeatSol_def (t : ℝ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    v1HeatSol t p = Real.exp (-2 * t) • v1Init p := rfl

/-- Initial condition `v(0, p) = v₁⁰(p)`. -/
@[simp, grind =]
theorem v1HeatSol_zero (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    v1HeatSol 0 p = v1Init p := by
  simp [v1HeatSol_def]

/-- `v1HeatSol t p` lies in the tangent hyperplane `(ℝ ∙ p)ᗮ` for all `t`. -/
theorem v1HeatSol_mem_tangent (t : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    v1HeatSol t p ∈ (Submodule.span ℝ {(p : EuclideanSpace ℝ (Fin 3))})ᗮ :=
  Submodule.smul_mem _ _ (v1Init_mem_tangent p)

/-- The analytical solution `v(t) = e^{-2t} v₁⁰` satisfies `∂_t v = \tilde{Δ}_∇ v`
(equivalently `∂_t v = -(-\tilde{Δ}_∇) v` for the negative-semidefinite convention
`\tilde{Δ}_∇ v₁⁰ = -2 v₁⁰`). -/
theorem hasDerivAt_v1HeatSol (t : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    HasDerivAt (fun s ↦ v1HeatSol s p)
      (sphereTangentProj p
        (WithLp.toLp 2
          (fun i ↦ TauCeti.Manifold.laplaceBeltrami (𝓡 2) (fun q ↦ v1HeatSol t q i) p)))
      t := by
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hcomp_eq (i : Fin 3) :
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ v1HeatSol t q i) =
        Real.exp (-2 * t) • fun q ↦ v1Init q i := by
    funext q
    simp [v1HeatSol_def, Pi.smul_apply, smul_eq_mul]
  have hcont_coord (i : Fin 3) :
      ContMDiff (𝓡 2) 𝓘(ℝ) 2
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ v1Init q i) := by
    have hproj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
        (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.contMDiff.of_le le_top
    exact (hproj.comp contMDiff_v1Init).of_le (by simp)
  have hlap :
      sphereTangentProj p
          (WithLp.toLp 2
            (fun i ↦ TauCeti.Manifold.laplaceBeltrami (𝓡 2) (fun q ↦ v1HeatSol t q i) p)) =
        (-2 * Real.exp (-2 * t)) • v1Init p := by
    have hvec :
        WithLp.toLp 2
            (fun i ↦ TauCeti.Manifold.laplaceBeltrami (𝓡 2) (fun q ↦ v1HeatSol t q i) p) =
          Real.exp (-2 * t) •
            WithLp.toLp 2
              (fun i ↦ TauCeti.Manifold.laplaceBeltrami (𝓡 2) (fun q ↦ v1Init q i) p) := by
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [hcomp_eq i,
        TauCeti.Manifold.laplaceBeltrami_smul (𝓡 2) (Real.exp (-2 * t)) (hcont_coord i) p]
    rw [hvec, sphereTangentProj_smul, projectedAmbientLaplacian_v1Init, smul_smul, mul_comm]
  rw [hlap]
  have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    have h := (Real.hasDerivAt_exp (-2 * t)).comp t hlin
    simpa only [Function.comp_def, mul_comm] using h
  simpa only [v1HeatSol_def] using hexp.smul_const (v1Init p)

/-- Witness of the sign discrepancy in the source paper: at `p₀ = (1, 0, 0)`,
`-2 v₁⁰(p₀) ≠ -(-2 v₁⁰(p₀))`, so `∂_t v = \tilde{Δ}_∇ v` holds whereas `∂_t v = -\tilde{Δ}_∇ v`
would give exponential growth `e^{2t} v₁⁰` when `\tilde{Δ}_∇ v₁⁰ = -2 v₁⁰`. -/
theorem hasDerivAt_v1HeatSol_ne_neg :
    let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    (-2 : ℝ) • v1Init p₀ ≠ -((-2 : ℝ) • v1Init p₀) := by
  intro p₀ h
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) h
  have hp1 : (p₀ : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by simp [p₀]
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, v1Init_apply, onesVec3_apply, hp1,
    mul_zero, sub_zero, mul_one] at h1
  norm_num at h1

/-- As `t → ∞`, the analytical heat flow solution `v(t, p)` converges to `0`. -/
theorem tendsto_v1HeatSol_atTop
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Filter.Tendsto (fun t ↦ v1HeatSol t p) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun t : ℝ ↦ -2 * t) Filter.atTop Filter.atBot :=
    (Filter.tendsto_const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)).mpr Filter.tendsto_id
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa only [v1HeatSol_def, zero_smul] using hexp.smul_const (v1Init p)

end Papers.arxiv_2607_23192.SphereHeatFlow
end
