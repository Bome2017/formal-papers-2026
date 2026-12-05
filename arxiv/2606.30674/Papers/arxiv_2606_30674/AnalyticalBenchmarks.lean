module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaowei Liu, Long Jin, Andrew McBride,
   Weicheng Huang, Tiantang Yu, Peiliang Bian, Paul Steinmann, "Unveiling the Multiphysics
   Complexity: An Isogeometric Framework for Inducing Bifurcation and Tracing Post-Buckling
   Paths in Electroelastic Thin Shells", arXiv:2606.30674 (arXiv:2606.30674v1),
   https://arxiv.org/abs/2606.30674v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30674.Prestretch
public import Papers.arxiv_2606_30674.StressAndTangentModuli

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Topology.Algebra.Order.Field

/-!
# Analytical Shell and Plate Benchmarks, Stability Thresholds, and Benchmark Geometries

Formalizes the analytical benchmarks, parametric shell/plate mid-surface immersions, and
electromechanical stability theorems from Section 5 of
`arXiv:2606.30674` (`arXiv:2606.30674v1`) under standard Lean axioms:

1. **Electroelastic spherical shell (Section 5.1)**: smooth regular spherical mid-surface
   `sphereMidSurface` (metric, Jacobian, outward unit normal, second fundamental form),
   variational and Young–Laplace active-stress derivations of the analytical inflation pressure
   `sphereAnalyticalPressure` (Eq. 1330), electro-softening monotonicity, zero-strain negative
   Maxwell pressure at `λ = 1`, exact neo-Hookean snap-through limit point at `λ = 7^(1/6)`,
   Mooney–Rivlin critical voltage threshold `h̄ √(2 c₂ / ε)` separating asymptotic hardening from
   voltage erosion, and concrete sphere parameter ordering.
2. **Prestretched circular plate (Section 5.2)**: smooth flat regular plate mid-surface
   `circularPlateMidSurface` (`b = 0`), equibiaxial specialization of
   `prestretchActiveInPlaneStress` and Cauchy stress `prestretchEquibiaxialCauchyStress`,
   prestretch stiffening, electro-softening, and competitive suppression of relative voltage stress
   drop with exact paper plate parameters.
3. **Toroidal shell geometry and benchmark witnesses (Section 5.3)**: globally regular toroidal
   mid-surface `toroidalMidSurface` for `0 < R_s < R_b` and a joint non-degenerate benchmark witness
   covering the sphere, circular plate, slender torus (`R_s / R_b = 0.2`), and thick torus
   (`R_s / R_b = 0.4`).

## Main declarations

- `Papers.arxiv_2606_30674.sphereMidSurface`,
  `Papers.arxiv_2606_30674.sphereMidSurface_regular`,
  `Papers.arxiv_2606_30674.sphereCauchyGreen`,
  `Papers.arxiv_2606_30674.sphereEnergyDensity`,
  `Papers.arxiv_2606_30674.sphereAnalyticalPressure`,
  `Papers.arxiv_2606_30674.hasDerivAt_sphereTotalEnergy`,
  `Papers.arxiv_2606_30674.sphereYoungLaplace_eq_analyticalPressure`,
  `Papers.arxiv_2606_30674.sphereAnalyticalPressure_strictAnti_voltage`,
  `Papers.arxiv_2606_30674.sphereNeoHookeanLimitStretch`,
  `Papers.arxiv_2606_30674.sphereAnalyticalPressure_neoHookean_strict_global_max`,
  `Papers.arxiv_2606_30674.sphereCriticalVoltage`,
  `Papers.arxiv_2606_30674.sphereAnalyticalPressure_tendsto_atTop_of_lt_criticalVoltage`,
  `Papers.arxiv_2606_30674.sphereAnalyticalPressure_tendsto_atBot_of_criticalVoltage_lt`,
  `Papers.arxiv_2606_30674.sphere_benchmark_params_voltage_ordering`.
- `Papers.arxiv_2606_30674.circularPlateMidSurface`,
  `Papers.arxiv_2606_30674.circularPlateMidSurface_regular`,
  `Papers.arxiv_2606_30674.prestretchEquibiaxialStress`,
  `Papers.arxiv_2606_30674.prestretchActiveInPlaneStress_equibiaxial`,
  `Papers.arxiv_2606_30674.prestretchEquibiaxialCauchyStress`,
  `Papers.arxiv_2606_30674.prestretchEquibiaxialCauchyStress_strictMono_prestretch`,
  `Papers.arxiv_2606_30674.prestretchEquibiaxialCauchyStress_strictAnti_voltage`,
  `Papers.arxiv_2606_30674.prestretchRelativeVoltageDrop`,
  `Papers.arxiv_2606_30674.prestretchRelativeVoltageDrop_strictAnti_prestretch`,
  `Papers.arxiv_2606_30674.plate_benchmark_competitive_suppression`.
- `Papers.arxiv_2606_30674.toroidalMidSurface`,
  `Papers.arxiv_2606_30674.toroidalMidSurface_regular`,
  `Papers.arxiv_2606_30674.section5_benchmark_geometries_valid`.

## Source correspondence

Corresponds to `dielectric_shells.tex`, Section 5
(`\label{sec:numerical_examples}`, lines 1299–1528), including Section 5.1 (Eq. 1330), Section
5.2, and Section 5.3.

## Formalization Notes

None in the analytical formulations of Section 5.
-/

public section

namespace Papers.arxiv_2606_30674

open Filter Matrix
open TauCeti.PDE (crossVec3 crossVec3_apply_zero crossVec3_apply_one crossVec3_apply_two)
open scoped Topology Matrix

noncomputable section

private lemma inner_fin3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma contDiff_coord2 (α : Fin 2) :
    ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ α) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) α).contDiff

private lemma euclidean3_fderiv_coord
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ v : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f θ) (i : Fin 3) :
    (fderiv ℝ f θ v) i = fderiv ℝ (fun y ↦ f y i) θ v := by
  have h := ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp θ
    hf.hasFDerivAt).fderiv
  exact (congr_arg (fun L ↦ L v) h).symm

private lemma hasFDerivAt_coord2 (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y α)
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) α) θ := by
  exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) α).hasFDerivAt (x := θ)

private lemma hasFDerivAt_sin_coord2 (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y α))
      (Real.cos (θ α) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) α) θ := by
  exact (Real.hasDerivAt_sin (θ α)).comp_hasFDerivAt θ (hasFDerivAt_coord2 α θ)

private lemma hasFDerivAt_cos_coord2 (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y α))
      (-Real.sin (θ α) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) α) θ := by
  exact (Real.hasDerivAt_cos (θ α)).comp_hasFDerivAt θ (hasFDerivAt_coord2 α θ)

/-! ### Section 5.1: Spherical electroelastic shell geometry, Eq. (1330), and stability -/

/-- Spherical reference mid-surface immersion of radius `R` parameterized by colatitude `θ 0`
and azimuth `θ 1`. -/
def sphereMidSurface (R : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![R * Real.sin (θ 0) * Real.cos (θ 1),
      R * Real.sin (θ 0) * Real.sin (θ 1),
      R * Real.cos (θ 0)]
/-- Unapplied definitional formula for `sphereMidSurface`. -/
theorem sphereMidSurface_def (R : ℝ) :
    sphereMidSurface R = fun θ ↦ WithLp.toLp 2
      ![R * Real.sin (θ 0) * Real.cos (θ 1),
        R * Real.sin (θ 0) * Real.sin (θ 1),
        R * Real.cos (θ 0)] := by rfl
/-- Entrywise evaluation of `sphereMidSurface`. -/
@[simp, grind =] theorem sphereMidSurface_apply (R : ℝ) (θ : EuclideanSpace ℝ (Fin 2))
    (i : Fin 3) :
    sphereMidSurface R θ i =
      ![R * Real.sin (θ 0) * Real.cos (θ 1),
        R * Real.sin (θ 0) * Real.sin (θ 1),
        R * Real.cos (θ 0)] i := by rfl

/-- Global `C²` smoothness of `sphereMidSurface R`. -/
theorem contDiff_sphereMidSurface (R : ℝ) : ContDiff ℝ 2 (sphereMidSurface R) := by
  rw [contDiff_euclidean]; intro i
  have h0 := contDiff_coord2 0; have h1 := contDiff_coord2 1
  fin_cases i
  · simpa [sphereMidSurface_def] using
      (contDiff_const.mul (Real.contDiff_sin.comp h0)).mul (Real.contDiff_cos.comp h1)
  · simpa [sphereMidSurface_def] using
      (contDiff_const.mul (Real.contDiff_sin.comp h0)).mul (Real.contDiff_sin.comp h1)
  · simpa [sphereMidSurface_def] using contDiff_const.mul (Real.contDiff_cos.comp h0)

private lemma sphereMidSurface_tangent_zero (R : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceTangent (sphereMidSurface R) 0 θ = WithLp.toLp 2
      ![R * Real.cos (θ 0) * Real.cos (θ 1),
        R * Real.cos (θ 0) * Real.sin (θ 1),
        -R * Real.sin (θ 0)] := by
  have hs0 := hasFDerivAt_sin_coord2 0 θ
  have hc0 := hasFDerivAt_cos_coord2 0 θ
  have hs1 := hasFDerivAt_sin_coord2 1 θ
  have hc1 := hasFDerivAt_cos_coord2 1 θ
  have hdf := ((contDiff_sphereMidSurface R).contDiffAt (x := θ)).differentiableAt (by norm_num)
  ext i; rw [midSurfaceTangent_def, surfPartial_def, euclidean3_fderiv_coord hdf i]
  fin_cases i
  · have h := ((hs0.const_mul R).fun_mul hc1).fderiv
    change fderiv ℝ (fun y ↦ R * Real.sin (y 0) * Real.cos (y 1)) θ
      (EuclideanSpace.single 0 1) = R * Real.cos (θ 0) * Real.cos (θ 1)
    rw [congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h]
    simp; ring
  · have h := ((hs0.const_mul R).fun_mul hs1).fderiv
    change fderiv ℝ (fun y ↦ R * Real.sin (y 0) * Real.sin (y 1)) θ
      (EuclideanSpace.single 0 1) = R * Real.cos (θ 0) * Real.sin (θ 1)
    rw [congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h]
    simp; ring
  · have h := (hc0.const_mul R).fderiv
    simpa [sphereMidSurface_def] using congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h

private lemma sphereMidSurface_tangent_one (R : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceTangent (sphereMidSurface R) 1 θ = WithLp.toLp 2
      ![-R * Real.sin (θ 0) * Real.sin (θ 1),
        R * Real.sin (θ 0) * Real.cos (θ 1),
        0] := by
  have hs0 := hasFDerivAt_sin_coord2 0 θ
  have hc0 := hasFDerivAt_cos_coord2 0 θ
  have hs1 := hasFDerivAt_sin_coord2 1 θ
  have hc1 := hasFDerivAt_cos_coord2 1 θ
  have hdf := ((contDiff_sphereMidSurface R).contDiffAt (x := θ)).differentiableAt (by norm_num)
  ext i; rw [midSurfaceTangent_def, surfPartial_def, euclidean3_fderiv_coord hdf i]
  fin_cases i
  · have h := ((hs0.const_mul R).fun_mul hc1).fderiv
    simpa [sphereMidSurface_def] using congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h
  · have h := ((hs0.const_mul R).fun_mul hs1).fderiv
    simpa [sphereMidSurface_def] using congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h
  · have h := (hc0.const_mul R).fderiv
    simpa [sphereMidSurface_def] using congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h

/-- Regularity, covariant metric, positive area Jacobian, differentiable unit normal, and
principal curvatures of `sphereMidSurface R` away from the poles (`Real.sin (θ 0) ≠ 0`). -/
theorem sphereMidSurface_regular {R : ℝ} (hR : 0 < R)
    {θ : EuclideanSpace ℝ (Fin 2)} (hsin : Real.sin (θ 0) ≠ 0) :
    ContDiffAt ℝ 2 (sphereMidSurface R) θ ∧
      midSurfaceMetric2D (sphereMidSurface R) θ =
        Matrix.diagonal ![R ^ 2, R ^ 2 * Real.sin (θ 0) ^ 2] ∧
      midSurfaceJacobian (sphereMidSurface R) θ = R ^ 2 * |Real.sin (θ 0)| ∧
      0 < midSurfaceJacobian (sphereMidSurface R) θ ∧
      DifferentiableAt ℝ (midSurfaceNormal (sphereMidSurface R)) θ ∧
      secondFundamentalForm (sphereMidSurface R) θ =
        -(Real.sin (θ 0) / |Real.sin (θ 0)|) •
          Matrix.diagonal ![R, R * Real.sin (θ 0) ^ 2] := by
  have hc2 := contDiff_sphereMidSurface R
  have ha0 := sphereMidSurface_tangent_zero R
  have ha1 := sphereMidSurface_tangent_one R
  have hmet : midSurfaceMetric2D (sphereMidSurface R) θ =
      Matrix.diagonal ![R ^ 2, R ^ 2 * Real.sin (θ 0) ^ 2] := by
    ext α β
    simp only [midSurfaceMetric2D_apply, Matrix.diagonal_apply]
    fin_cases α <;> fin_cases β
    · simp only [inner_fin3_eq, ha0 θ, ↓reduceIte, Fin.zero_eta, Fin.isValue]; simp
      linear_combination (R ^ 2 * Real.cos (θ 0) ^ 2) * Real.cos_sq_add_sin_sq (θ 1) +
        R ^ 2 * Real.cos_sq_add_sin_sq (θ 0)
    · simp [inner_fin3_eq, ha0 θ, ha1 θ]; ring
    · simp [inner_fin3_eq, ha0 θ, ha1 θ]; ring
    · simp only [inner_fin3_eq, ha1 θ, ↓reduceIte, Fin.mk_one, Fin.isValue]; simp
      linear_combination (R ^ 2 * Real.sin (θ 0) ^ 2) * Real.sin_sq_add_cos_sq (θ 1)
  have hcross : crossVec3 (midSurfaceTangent (sphereMidSurface R) 0 θ)
      (midSurfaceTangent (sphereMidSurface R) 1 θ) =
      (R ^ 2 * Real.sin (θ 0)) • WithLp.toLp 2
        ![Real.sin (θ 0) * Real.cos (θ 1),
          Real.sin (θ 0) * Real.sin (θ 1),
          Real.cos (θ 0)] := by
    ext i; fin_cases i <;> simp only [ha0 θ, ha1 θ, crossVec3_apply_zero, crossVec3_apply_one,
      crossVec3_apply_two, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue]
    · ring
    · ring
    · linear_combination (R ^ 2 * Real.sin (θ 0) * Real.cos (θ 0)) *
        Real.cos_sq_add_sin_sq (θ 1)
  have hJ_sq : midSurfaceJacobian (sphereMidSurface R) θ ^ 2 =
      (R ^ 2 * |Real.sin (θ 0)|) ^ 2 := by
    rw [← det_midSurfaceMetric2D, hmet, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [mul_pow, sq_abs]; ring
  have hJ_eq : midSurfaceJacobian (sphereMidSurface R) θ = R ^ 2 * |Real.sin (θ 0)| := by
    nlinarith [midSurfaceJacobian_nonneg (sphereMidSurface R) θ,
      mul_pos (sq_pos_of_pos hR) (abs_pos.mpr hsin)]
  have hJ_pos : 0 < midSurfaceJacobian (sphereMidSurface R) θ := by
    rw [hJ_eq]; exact mul_pos (sq_pos_of_pos hR) (abs_pos.mpr hsin)
  have ha0_diff := diffAt_midSurfaceTangent_of_contDiffAt_two (hc2.contDiffAt (x := θ)) 0
  have ha1_diff := diffAt_midSurfaceTangent_of_contDiffAt_two (hc2.contDiffAt (x := θ)) 1
  have hn_diff := (differentiableAt_midSurfaceNormal ha0_diff ha1_diff (ne_of_gt hJ_pos)).1
  have hs0 := hasFDerivAt_sin_coord2 0 θ
  have hc0 := hasFDerivAt_cos_coord2 0 θ
  have hs1 := hasFDerivAt_sin_coord2 1 θ
  have hc1 := hasFDerivAt_cos_coord2 1 θ
  have ha00 : surfPartial (midSurfaceTangent (sphereMidSurface R) 0) 0 θ =
      WithLp.toLp 2
        ![-R * Real.sin (θ 0) * Real.cos (θ 1),
          -R * Real.sin (θ 0) * Real.sin (θ 1),
          -R * Real.cos (θ 0)] := by
    ext i; rw [surfPartial_def, euclidean3_fderiv_coord ha0_diff i]
    have hfun : (fun y ↦ midSurfaceTangent (sphereMidSurface R) 0 y i) = fun y ↦
        (![R * Real.cos (y 0) * Real.cos (y 1), R * Real.cos (y 0) * Real.sin (y 1),
          -R * Real.sin (y 0)] : Fin 3 → ℝ) i := funext fun y ↦ by simp [ha0 y]
    rw [hfun]; fin_cases i
    · have h := ((hc0.const_mul R).fun_mul hc1).fderiv
      change fderiv ℝ (fun y ↦ R * Real.cos (y 0) * Real.cos (y 1)) θ
        (EuclideanSpace.single 0 1) = -R * Real.sin (θ 0) * Real.cos (θ 1)
      rw [congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h]
      simp; ring
    · have h := ((hc0.const_mul R).fun_mul hs1).fderiv
      change fderiv ℝ (fun y ↦ R * Real.cos (y 0) * Real.sin (y 1)) θ
        (EuclideanSpace.single 0 1) = -R * Real.sin (θ 0) * Real.sin (θ 1)
      rw [congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h]
      simp; ring
    · have h := (hs0.const_mul (-R)).fderiv
      simpa using congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h
  have ha01 : surfPartial (midSurfaceTangent (sphereMidSurface R) 0) 1 θ =
      WithLp.toLp 2
        ![-R * Real.cos (θ 0) * Real.sin (θ 1),
          R * Real.cos (θ 0) * Real.cos (θ 1),
          0] := by
    ext i; rw [surfPartial_def, euclidean3_fderiv_coord ha0_diff i]
    have hfun : (fun y ↦ midSurfaceTangent (sphereMidSurface R) 0 y i) = fun y ↦
        (![R * Real.cos (y 0) * Real.cos (y 1), R * Real.cos (y 0) * Real.sin (y 1),
          -R * Real.sin (y 0)] : Fin 3 → ℝ) i := funext fun y ↦ by simp [ha0 y]
    rw [hfun]; fin_cases i
    · have h := ((hc0.const_mul R).fun_mul hc1).fderiv
      simpa using congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h
    · have h := ((hc0.const_mul R).fun_mul hs1).fderiv
      simpa using congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h
    · have h := (hs0.const_mul (-R)).fderiv
      simpa using congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h
  have ha11 : surfPartial (midSurfaceTangent (sphereMidSurface R) 1) 1 θ =
      WithLp.toLp 2
        ![-R * Real.sin (θ 0) * Real.cos (θ 1),
          -R * Real.sin (θ 0) * Real.sin (θ 1),
          0] := by
    ext i; rw [surfPartial_def, euclidean3_fderiv_coord ha1_diff i]
    have hfun : (fun y ↦ midSurfaceTangent (sphereMidSurface R) 1 y i) = fun y ↦
        (![-R * Real.sin (y 0) * Real.sin (y 1), R * Real.sin (y 0) * Real.cos (y 1),
          0] : Fin 3 → ℝ) i := funext fun y ↦ by simp [ha1 y]
    rw [hfun]; fin_cases i
    · have h := ((hs0.const_mul (-R)).fun_mul hs1).fderiv
      simpa using congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h
    · have h := ((hs0.const_mul R).fun_mul hc1).fderiv
      simpa using congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h
    · simp
  have hn_eq : midSurfaceNormal (sphereMidSurface R) θ =
      (Real.sin (θ 0) / |Real.sin (θ 0)|) • WithLp.toLp 2
        ![Real.sin (θ 0) * Real.cos (θ 1),
          Real.sin (θ 0) * Real.sin (θ 1),
          Real.cos (θ 0)] := by
    rw [midSurfaceNormal_def, hcross, hJ_eq, smul_smul]; congr 1
    have hR0 : R ≠ 0 := ne_of_gt hR
    have habs : |Real.sin (θ 0)| ≠ 0 := abs_ne_zero.mpr hsin
    field_simp [hR0, habs]
  have hb : secondFundamentalForm (sphereMidSurface R) θ =
      -(Real.sin (θ 0) / |Real.sin (θ 0)|) •
        Matrix.diagonal ![R, R * Real.sin (θ 0) ^ 2] := by
    ext α β
    simp only [secondFundamentalForm_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    fin_cases α <;> fin_cases β
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero]
      rw [ha00, hn_eq, inner_smul_right, inner_fin3_eq]
      have hid : -R * Real.sin (θ 0) * Real.cos (θ 1) * (Real.sin (θ 0) * Real.cos (θ 1)) +
          -R * Real.sin (θ 0) * Real.sin (θ 1) * (Real.sin (θ 0) * Real.sin (θ 1)) +
          -R * Real.cos (θ 0) * Real.cos (θ 0) = -R := by
        linear_combination (-R * Real.sin (θ 0) ^ 2) * Real.cos_sq_add_sin_sq (θ 1) +
          (-R) * Real.sin_sq_add_cos_sq (θ 0)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hid]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero]
      rw [ha01, hn_eq, inner_smul_right, inner_fin3_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero]
      rw [surfPartial_midSurfaceTangent_comm (hc2.contDiffAt (x := θ)) 1 0, ha01, hn_eq,
        inner_smul_right, inner_fin3_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [ha11, hn_eq, inner_smul_right, inner_fin3_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hid : -R * Real.sin (θ 0) * Real.cos (θ 1) * (Real.sin (θ 0) * Real.cos (θ 1)) +
          -R * Real.sin (θ 0) * Real.sin (θ 1) * (Real.sin (θ 0) * Real.sin (θ 1)) +
          0 * Real.cos (θ 0) = -(R * Real.sin (θ 0) ^ 2) := by
        linear_combination (-(R * Real.sin (θ 0) ^ 2)) * Real.cos_sq_add_sin_sq (θ 1)
      rw [hid]; ring
  exact ⟨hc2.contDiffAt, hmet, hJ_eq, hJ_pos, hn_diff, hb⟩

/-- Explicit outward-normal specialization of the spherical second fundamental form when
`0 < Real.sin (θ 0)`: `b = diag(-R, -R sin²(θ 0))`. -/
theorem sphereMidSurface_secondFundamentalForm_of_sin_pos {R : ℝ} (hR : 0 < R)
    {θ : EuclideanSpace ℝ (Fin 2)} (hsin : 0 < Real.sin (θ 0)) :
    secondFundamentalForm (sphereMidSurface R) θ =
      Matrix.diagonal ![-R, -R * Real.sin (θ 0) ^ 2] := by
  have hb := (sphereMidSurface_regular hR (ne_of_gt hsin)).2.2.2.2.2
  rw [hb, abs_of_pos hsin, div_self (ne_of_gt hsin)]
  ext α β
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  fin_cases α <;> fin_cases β <;> simp

private lemma zpow_neg_two' (x : ℝ) : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]

private lemma zpow_neg_four' (x : ℝ) : x ^ (-4 : ℤ) = (x ^ 4)⁻¹ := by
  rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]

private lemma zpow_neg_five' (x : ℝ) : x ^ (-5 : ℤ) = (x ^ 5)⁻¹ := by
  rw [show (-5 : ℤ) = -((5 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]

private lemma zpow_neg_six' (x : ℝ) : x ^ (-6 : ℤ) = (x ^ 6)⁻¹ := by
  rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]

private lemma zpow_neg_seven' (x : ℝ) : x ^ (-7 : ℤ) = (x ^ 7)⁻¹ := by
  rw [show (-7 : ℤ) = -((7 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]

private lemma zpow_neg_eight' (x : ℝ) : x ^ (-8 : ℤ) = (x ^ 8)⁻¹ := by
  rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]

private lemma zpow_neg_two_sq' {x : ℝ} (hx : x ≠ 0) : (x ^ (-2 : ℤ)) ^ 2 = x ^ (-4 : ℤ) := by
  rw [zpow_neg_two', zpow_neg_four']; field_simp [hx]

private lemma tendsto_add_nhds_zero_atTop {f g : ℝ → ℝ} (hf : Tendsto f atTop atTop)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto (fun x ↦ f x + g x) atTop atTop := by
  rw [tendsto_atTop] at hf ⊢
  intro b
  have h1 : ∀ᶠ x in atTop, b + 1 ≤ f x := hf (b + 1)
  have h2 : ∀ᶠ x in atTop, g x ∈ Set.Ioo (-1 : ℝ) 1 := hg (isOpen_Ioo.mem_nhds (by norm_num))
  filter_upwards [h1, h2] with x hx1 hx2
  linarith [hx2.1]

private lemma tendsto_add_nhds_zero_atBot {f g : ℝ → ℝ} (hf : Tendsto f atTop atBot)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto (fun x ↦ f x + g x) atTop atBot := by
  rw [tendsto_atBot] at hf ⊢
  intro b
  have h1 : ∀ᶠ x in atTop, f x ≤ b - 1 := hf (b - 1)
  have h2 : ∀ᶠ x in atTop, g x ∈ Set.Ioo (-1 : ℝ) 1 := hg (isOpen_Ioo.mem_nhds (by norm_num))
  filter_upwards [h1, h2] with x hx1 hx2
  linarith [hx2.2]

/-- Incompressible equibiaxial spherical right Cauchy–Green tensor
`C = diag(λ², λ², λ⁻⁴)`. -/
def sphereCauchyGreen (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  shellBlockCauchyGreen (lam ^ 2 • 1) (lam ^ (-2 : ℤ))
/-- Unapplied definitional formula for `sphereCauchyGreen`. -/
theorem sphereCauchyGreen_def :
    sphereCauchyGreen = fun lam ↦ shellBlockCauchyGreen (lam ^ 2 • 1) (lam ^ (-2 : ℤ)) := by rfl
/-- Entrywise evaluation of `sphereCauchyGreen`. -/
@[simp, grind =] theorem sphereCauchyGreen_apply (lam : ℝ) (i j : Fin 3) :
    sphereCauchyGreen lam i j =
      shellBlockCauchyGreen (lam ^ 2 • 1) (lam ^ (-2 : ℤ)) i j := by rfl

/-- Unimodularity `det(C) = 1` of the spherical Cauchy–Green tensor for `λ ≠ 0`. -/
theorem det_sphereCauchyGreen {lam : ℝ} (hlam : lam ≠ 0) :
    (sphereCauchyGreen lam).det = 1 := by
  rw [sphereCauchyGreen_def, det_shellBlockCauchyGreen, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one, mul_one, zpow_neg_two_sq' hlam, zpow_neg_four']
  field_simp [hlam]

/-- Exact inverse `(sphereCauchyGreen lam)⁻¹ = diag(λ⁻², λ⁻², λ⁴)` for `λ ≠ 0`. -/
theorem inv_sphereCauchyGreen {lam : ℝ} (hlam : lam ≠ 0) :
    (sphereCauchyGreen lam)⁻¹ = shellBlockCauchyGreen ((lam ^ (-2 : ℤ)) • 1) (lam ^ 2) := by
  have hdet : (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact pow_ne_zero 2 (pow_ne_zero 2 hlam)
  have h2 : lam ^ (-2 : ℤ) ≠ 0 := zpow_ne_zero (-2) hlam
  rw [sphereCauchyGreen_def, inv_shellBlockCauchyGreen hdet h2]
  have hinvM : (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (lam ^ (-2 : ℤ)) • 1 := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    all_goals field_simp [hlam]
  have hinv3 : (lam ^ (-2 : ℤ))⁻¹ = lam ^ 2 := by
    rw [zpow_neg_two', inv_inv]
  rw [hinvM, hinv3]

/-- Total electroelastic Mooney–Rivlin energy density per unit reference volume of a uniformly
inflated spherical dielectric shell with stretch `λ`. -/
def sphereEnergyDensity (c1 c2 ε ΔΦ hbar lam : ℝ) : ℝ :=
  totalEnergyDensity (mooneyRivlinEnergy c1 c2) (electricEnergyDensity ε)
    (sphereCauchyGreen lam)
    (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1))
/-- Unapplied definitional formula for `sphereEnergyDensity`. -/
theorem sphereEnergyDensity_def :
    sphereEnergyDensity = fun c1 c2 ε ΔΦ hbar lam ↦
      totalEnergyDensity (mooneyRivlinEnergy c1 c2) (electricEnergyDensity ε)
        (sphereCauchyGreen lam)
        (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1)) := by rfl
/-- Evaluation formula for `sphereEnergyDensity`. -/
@[simp, grind =] theorem sphereEnergyDensity_apply (c1 c2 ε ΔΦ hbar lam : ℝ) :
    sphereEnergyDensity c1 c2 ε ΔΦ hbar lam =
      totalEnergyDensity (mooneyRivlinEnergy c1 c2) (electricEnergyDensity ε)
        (sphereCauchyGreen lam)
        (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1)) := by rfl

/-- Closed-form expression for the spherical electroelastic energy density when `h̄ ≠ 0` and
`λ ≠ 0`. -/
theorem sphereEnergyDensity_eq (c1 c2 ε ΔΦ : ℝ) {hbar lam : ℝ} (hh : hbar ≠ 0)
    (hlam : lam ≠ 0) :
    sphereEnergyDensity c1 c2 ε ΔΦ hbar lam =
      c1 * (2 * lam ^ 2 + lam ^ (-4 : ℤ) - 3) +
        c2 * (lam ^ 4 + 2 * lam ^ (-2 : ℤ) - 3) -
        (1 / 2 : ℝ) * ε * (ΔΦ / hbar) ^ 2 * lam ^ 4 := by
  have hI1 : mechInvariant1 (sphereCauchyGreen lam) = 2 * lam ^ 2 + lam ^ (-4 : ℤ) := by
    rw [mechInvariant1_def, Matrix.trace, Fin.sum_univ_three]
    simp only [sphereCauchyGreen_apply, shellBlockCauchyGreen_def, Matrix.diag_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, zpow_neg_two_sq' hlam]
    ring
  have hI2 : mechInvariant2 (sphereCauchyGreen lam) = lam ^ 4 + 2 * lam ^ (-2 : ℤ) := by
    rw [mechInvariant2_def, ← mechInvariant1_def, hI1]
    have htr2 : (sphereCauchyGreen lam * sphereCauchyGreen lam).trace =
        2 * lam ^ 4 + lam ^ (-8 : ℤ) := by
      rw [Matrix.trace, Fin.sum_univ_three]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
        sphereCauchyGreen_apply, shellBlockCauchyGreen_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero,
        add_zero, zero_add, mul_one]
      rw [zpow_neg_two', zpow_neg_eight']
      field_simp [hlam]; ring
    rw [htr2, zpow_neg_two', zpow_neg_four', zpow_neg_eight']
    field_simp [hlam]; ring
  have hel : Matrix.frobInner
      (EuclideanGeometry.outerProd (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1))
        (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1)))
      (sphereCauchyGreen lam)⁻¹ = (ΔΦ / hbar) ^ 2 * lam ^ 4 := by
    rw [inv_sphereCauchyGreen hlam, Matrix.frobInner_eq_sum]
    simp only [Fin.sum_univ_three, EuclideanGeometry.outerProd_apply,
      refShellNormalElectricField_apply, PiLp.single_apply, shellBlockCauchyGreen_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    rw [div_pow]; field_simp [hh]
  rw [sphereEnergyDensity_apply, totalEnergyDensity_apply, mooneyRivlinEnergy_apply,
    electricEnergyDensity_def, hI1, hI2, hel]
  ring

/-- Analytical inflation pressure `p` of a spherical Mooney–Rivlin electroelastic shell of
reference radius `Rbar`, thickness `hbar`, permittivity `ε`, voltage `ΔΦ`, and stretch `λ`. -/
def sphereAnalyticalPressure (c1 c2 ε ΔΦ hbar Rbar lam : ℝ) : ℝ :=
  (4 * hbar / Rbar) *
    (c1 * (lam⁻¹ - lam ^ (-7 : ℤ)) - c2 * (lam ^ (-5 : ℤ) - lam) -
      ε * ΔΦ ^ 2 * lam / (2 * hbar ^ 2))
/-- Unapplied definitional formula for `sphereAnalyticalPressure`. -/
theorem sphereAnalyticalPressure_def :
    sphereAnalyticalPressure = fun c1 c2 ε ΔΦ hbar Rbar lam ↦
      (4 * hbar / Rbar) *
        (c1 * (lam⁻¹ - lam ^ (-7 : ℤ)) - c2 * (lam ^ (-5 : ℤ) - lam) -
          ε * ΔΦ ^ 2 * lam / (2 * hbar ^ 2)) := by rfl
/-- Evaluation formula for `sphereAnalyticalPressure`. -/
@[simp, grind =] theorem sphereAnalyticalPressure_apply (c1 c2 ε ΔΦ hbar Rbar lam : ℝ) :
    sphereAnalyticalPressure c1 c2 ε ΔΦ hbar Rbar lam =
      (4 * hbar / Rbar) *
        (c1 * (lam⁻¹ - lam ^ (-7 : ℤ)) - c2 * (lam ^ (-5 : ℤ) - lam) -
          ε * ΔΦ ^ 2 * lam / (2 * hbar ^ 2)) := by rfl

/-- Deformed enclosed volume `V(λ) = (4 / 3) π (λ R̄)³` of an inflated spherical shell. -/
def sphereDeformedVolume (Rbar lam : ℝ) : ℝ := (4 / 3 : ℝ) * Real.pi * (lam * Rbar) ^ 3
/-- Unapplied definitional formula for `sphereDeformedVolume`. -/
theorem sphereDeformedVolume_def (Rbar : ℝ) :
    sphereDeformedVolume Rbar = fun lam ↦ (4 / 3 : ℝ) * Real.pi * (lam * Rbar) ^ 3 := by rfl
/-- Evaluation formula for `sphereDeformedVolume`. -/
@[simp, grind =] theorem sphereDeformedVolume_apply (Rbar lam : ℝ) :
    sphereDeformedVolume Rbar lam = (4 / 3 : ℝ) * Real.pi * (lam * Rbar) ^ 3 := by rfl

/-- Exact radial derivative `dV/dλ = 4 π R̄³ λ²` of `sphereDeformedVolume`. -/
theorem hasDerivAt_sphereDeformedVolume (Rbar lam : ℝ) :
    HasDerivAt (sphereDeformedVolume Rbar) (4 * Real.pi * Rbar ^ 3 * lam ^ 2) lam := by
  have hfun : sphereDeformedVolume Rbar =
      fun x ↦ ((4 / 3 : ℝ) * Real.pi * Rbar ^ 3) * x ^ 3 := by
    ext x; rw [sphereDeformedVolume_apply]; ring
  rw [hfun]
  refine ((hasDerivAt_pow 3 lam).const_mul ((4 / 3 : ℝ) * Real.pi * Rbar ^ 3)).congr_deriv ?_
  norm_num; ring

/-- Variational derivation: for `h̄ ≠ 0`, `R̄ ≠ 0`, and `λ ≠ 0`, the derivative of total shell
energy `4 π R̄² h̄ W_tot(λ)` equals `(dV/dλ) * sphereAnalyticalPressure`. -/
theorem hasDerivAt_sphereTotalEnergy (c1 c2 ε ΔΦ : ℝ) {hbar Rbar lam : ℝ}
    (hh : hbar ≠ 0) (hR : Rbar ≠ 0) (hlam : lam ≠ 0) :
    HasDerivAt (fun x ↦ 4 * Real.pi * Rbar ^ 2 * hbar * sphereEnergyDensity c1 c2 ε ΔΦ hbar x)
      ((4 * Real.pi * Rbar ^ 3 * lam ^ 2) *
        sphereAnalyticalPressure c1 c2 ε ΔΦ hbar Rbar lam) lam := by
  let g : ℝ → ℝ := fun x ↦
    4 * Real.pi * Rbar ^ 2 * hbar *
      (c1 * (2 * x ^ 2 + x ^ (-4 : ℤ) - 3) +
        c2 * (x ^ 4 + 2 * x ^ (-2 : ℤ) - 3) -
        (1 / 2 : ℝ) * ε * (ΔΦ / hbar) ^ 2 * x ^ 4)
  have hev : (fun x ↦ 4 * Real.pi * Rbar ^ 2 * hbar * sphereEnergyDensity c1 c2 ε ΔΦ hbar x) =ᶠ[
      𝓝 lam] g := by
    filter_upwards [isOpen_ne.mem_nhds hlam] with x hx
    rw [sphereEnergyDensity_eq c1 c2 ε ΔΦ hh hx]
  have hI1 : HasDerivAt (fun x ↦ 2 * x ^ 2 + x ^ (-4 : ℤ) - 3)
      (2 * ((2 : ℕ) * lam ^ 1) + (-4 : ℤ) * lam ^ (-5 : ℤ)) lam := by
    have h1 := (hasDerivAt_pow 2 lam).const_mul 2
    have h2 := hasDerivAt_zpow (-4) lam (Or.inl hlam)
    simpa using (h1.add h2).sub_const 3
  have hI2 : HasDerivAt (fun x ↦ x ^ 4 + 2 * x ^ (-2 : ℤ) - 3)
      ((4 : ℕ) * lam ^ 3 + 2 * ((-2 : ℤ) * lam ^ (-3 : ℤ))) lam := by
    have h1 := hasDerivAt_pow 4 lam
    have h2 := (hasDerivAt_zpow (-2) lam (Or.inl hlam)).const_mul 2
    simpa using (h1.add h2).sub_const 3
  have hel : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * ε * (ΔΦ / hbar) ^ 2 * x ^ 4)
      ((1 / 2 : ℝ) * ε * (ΔΦ / hbar) ^ 2 * ((4 : ℕ) * lam ^ 3)) lam :=
    (hasDerivAt_pow 4 lam).const_mul _
  have hg := (((hI1.const_mul c1).add (hI2.const_mul c2)).sub hel).const_mul
    (4 * Real.pi * Rbar ^ 2 * hbar)
  refine (hg.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [sphereAnalyticalPressure_apply]
  have h3 : lam ^ (-3 : ℤ) = (lam ^ 3)⁻¹ := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]
  rw [div_pow, h3, zpow_neg_five', zpow_neg_seven']
  field_simp [hR, hh, hlam]
  ring

/-- Variational ratio identity `p = (dΠ_int / dλ) / (dV / dλ)` for the spherical shell. -/
theorem sphereAnalyticalPressure_eq_energyDeriv_div_volumeDeriv (c1 c2 ε ΔΦ : ℝ)
    {hbar Rbar lam : ℝ} (hh : hbar ≠ 0) (hR : Rbar ≠ 0) (hlam : lam ≠ 0) :
    deriv (fun x ↦ 4 * Real.pi * Rbar ^ 2 * hbar * sphereEnergyDensity c1 c2 ε ΔΦ hbar x) lam /
        deriv (sphereDeformedVolume Rbar) lam =
      sphereAnalyticalPressure c1 c2 ε ΔΦ hbar Rbar lam := by
  rw [(hasDerivAt_sphereTotalEnergy c1 c2 ε ΔΦ hh hR hlam).deriv,
    (hasDerivAt_sphereDeformedVolume Rbar lam).deriv]
  have hV : 4 * Real.pi * Rbar ^ 3 * lam ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero 3 hR))
      (pow_ne_zero 2 hlam)
  field_simp [hV]

/-- Young–Laplace membrane equilibrium derivation of spherical inflation pressure from the
Mooney–Rivlin active in-plane stress `mooneyRivlinActiveInPlaneStress`:
`p = 2 h σ / r` with `h = λ⁻² h̄`, `σ = λ² S̃⁰⁰`, and `r = λ R̄`. -/
theorem sphereYoungLaplace_eq_analyticalPressure (c1 c2 ε ΔΦ : ℝ)
    {hbar Rbar lam : ℝ} (hh : hbar ≠ 0) (hR : Rbar ≠ 0) (hlam : lam ≠ 0) :
    (2 * (lam ^ (-2 : ℤ) * hbar) *
        (lam ^ 2 * mooneyRivlinActiveInPlaneStress c1 c2 ε ΔΦ hbar (lam ^ 2 • 1) 0 0)) /
        (lam * Rbar) =
      sphereAnalyticalPressure c1 c2 ε ΔΦ hbar Rbar lam := by
  have hM : (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (lam ^ (-2 : ℤ)) • 1 := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    all_goals field_simp [hlam]
  have hdet : (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = lam ^ 4 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]; ring
  have htr : (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 * lam ^ 2 := by
    rw [Matrix.trace, Fin.sum_univ_two]; simp; ring
  have hS : mooneyRivlinActiveInPlaneStress c1 c2 ε ΔΦ hbar (lam ^ 2 • 1) 0 0 =
      2 * (c1 * (1 - lam ^ (-6 : ℤ)) + c2 * (lam ^ 2 - lam ^ (-4 : ℤ))) -
        ε * (ΔΦ / hbar) ^ 2 * lam ^ 2 := by
    rw [mooneyRivlinActiveInPlaneStress_apply, hM, hdet, htr]
    simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one]
    rw [zpow_neg_two', zpow_neg_four', zpow_neg_six']
    field_simp [hlam]; ring
  rw [hS, sphereAnalyticalPressure_apply]
  rw [div_pow, zpow_neg_two', zpow_neg_four', zpow_neg_five', zpow_neg_six', zpow_neg_seven']
  field_simp [hlam, hh, hR]; ring

/-- Electro-softening of the spherical shell: for fixed positive `Rbar`, `hbar`, `ε`, and `λ > 0`,
increasing `|ΔΦ|` strictly decreases the inflation pressure `sphereAnalyticalPressure`. -/
theorem sphereAnalyticalPressure_strictAnti_voltage (c1 c2 : ℝ)
    {ε hbar Rbar lam ΔΦ₁ ΔΦ₂ : ℝ} (hε : 0 < ε) (hh : 0 < hbar) (hR : 0 < Rbar) (hlam : 0 < lam)
    (hV : |ΔΦ₁| < |ΔΦ₂|) :
    sphereAnalyticalPressure c1 c2 ε ΔΦ₂ hbar Rbar lam <
      sphereAnalyticalPressure c1 c2 ε ΔΦ₁ hbar Rbar lam := by
  have hsq : ΔΦ₁ ^ 2 < ΔΦ₂ ^ 2 := sq_lt_sq.mpr hV
  have hcoeff : 0 < (4 * hbar / Rbar) * (ε * lam / (2 * hbar ^ 2)) := by positivity
  simp only [sphereAnalyticalPressure_apply]
  have hdiff : (4 * hbar / Rbar) *
      (c1 * (lam⁻¹ - lam ^ (-7 : ℤ)) - c2 * (lam ^ (-5 : ℤ) - lam) -
        ε * ΔΦ₁ ^ 2 * lam / (2 * hbar ^ 2)) -
      (4 * hbar / Rbar) * (c1 * (lam⁻¹ - lam ^ (-7 : ℤ)) - c2 * (lam ^ (-5 : ℤ) - lam) -
        ε * ΔΦ₂ ^ 2 * lam / (2 * hbar ^ 2)) =
      (4 * hbar / Rbar) * (ε * lam / (2 * hbar ^ 2)) * (ΔΦ₂ ^ 2 - ΔΦ₁ ^ 2) := by ring
  linarith [mul_pos hcoeff (sub_pos.mpr hsq)]

/-- Undeformed-radius (`λ = 1`) inflation pressure equals the negative electrostatic Maxwell
stress contribution `-2 ε (ΔΦ)² / (R̄ h̄)` when `h̄ ≠ 0` and `R̄ ≠ 0`. -/
theorem sphereAnalyticalPressure_at_one (c1 c2 ε ΔΦ : ℝ) {hbar Rbar : ℝ}
    (hh : hbar ≠ 0) (hR : Rbar ≠ 0) :
    sphereAnalyticalPressure c1 c2 ε ΔΦ hbar Rbar 1 = -(2 * ε * ΔΦ ^ 2) / (Rbar * hbar) := by
  rw [sphereAnalyticalPressure_apply]
  field_simp [hh, hR]; ring

/-- Strictly negative undeformed-radius pressure under nonzero applied potential (`ΔΦ ≠ 0`). -/
theorem sphereAnalyticalPressure_at_one_neg (c1 c2 : ℝ) {ε ΔΦ hbar Rbar : ℝ}
    (hε : 0 < ε) (hh : 0 < hbar) (hR : 0 < Rbar) (hΔΦ : ΔΦ ≠ 0) :
    sphereAnalyticalPressure c1 c2 ε ΔΦ hbar Rbar 1 < 0 := by
  rw [sphereAnalyticalPressure_at_one c1 c2 ε ΔΦ hh.ne' hR.ne']
  have hnum : 0 < 2 * ε * ΔΦ ^ 2 := mul_pos (mul_pos (by norm_num) hε) (sq_pos_of_ne_zero hΔΦ)
  have hden : 0 < Rbar * hbar := mul_pos hR hh
  rw [neg_div, neg_lt_zero]
  exact div_pos hnum hden

/-- Exact neo-Hookean (`c₂ = 0`, `ΔΦ = 0`) spherical snap-through limit stretch `λ = 7^(1/6)`. -/
def sphereNeoHookeanLimitStretch : ℝ := (7 : ℝ) ^ ((1 : ℝ) / 6)
/-- Definitional power formula for `sphereNeoHookeanLimitStretch`. -/
theorem sphereNeoHookeanLimitStretch_def :
    sphereNeoHookeanLimitStretch = (7 : ℝ) ^ ((1 : ℝ) / 6) := by rfl

/-- Positivity of `sphereNeoHookeanLimitStretch`. -/
theorem sphereNeoHookeanLimitStretch_pos : 0 < sphereNeoHookeanLimitStretch := by
  rw [sphereNeoHookeanLimitStretch_def]; exact Real.rpow_pos_of_pos (by norm_num) _

/-- `1 < sphereNeoHookeanLimitStretch`. -/
theorem sphereNeoHookeanLimitStretch_one_lt : 1 < sphereNeoHookeanLimitStretch := by
  rw [sphereNeoHookeanLimitStretch_def]; exact Real.one_lt_rpow (by norm_num) (by norm_num)

/-- Sixth-power identity `sphereNeoHookeanLimitStretch ^ 6 = 7`. -/
theorem sphereNeoHookeanLimitStretch_pow_six : sphereNeoHookeanLimitStretch ^ 6 = 7 := by
  rw [sphereNeoHookeanLimitStretch_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Exact derivative of the neo-Hookean spherical inflation pressure with respect to `λ ≠ 0`. -/
theorem hasDerivAt_sphereAnalyticalPressure_neoHookean (c1 ε hbar Rbar : ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (fun x ↦ sphereAnalyticalPressure c1 0 ε 0 hbar Rbar x)
      ((4 * hbar / Rbar) * c1 * lam ^ (-8 : ℤ) * (7 - lam ^ 6)) lam := by
  have hfun : (fun x ↦ sphereAnalyticalPressure c1 0 ε 0 hbar Rbar x) =
      fun x ↦ ((4 * hbar / Rbar) * c1) * (x⁻¹ - x ^ (-7 : ℤ)) := by
    ext x; rw [sphereAnalyticalPressure_apply]; ring
  rw [hfun]
  have hd := ((hasDerivAt_inv hlam).sub (hasDerivAt_zpow (-7) lam (Or.inl hlam))).const_mul
    ((4 * hbar / Rbar) * c1)
  refine hd.congr_deriv ?_
  rw [show (-7 - 1 : ℤ) = (-8 : ℤ) by rfl, zpow_neg_eight']
  norm_num; field_simp [hlam]; ring

/-- Positive slope of the neo-Hookean spherical pressure on `(0, 7^(1/6))`. -/
theorem deriv_sphereAnalyticalPressure_neoHookean_pos {c1 ε hbar Rbar lam : ℝ}
    (hc1 : 0 < c1) (hh : 0 < hbar) (hR : 0 < Rbar) (h0 : 0 < lam)
    (hlt : lam < sphereNeoHookeanLimitStretch) :
    0 < deriv (fun x ↦ sphereAnalyticalPressure c1 0 ε 0 hbar Rbar x) lam := by
  rw [(hasDerivAt_sphereAnalyticalPressure_neoHookean c1 ε hbar Rbar h0.ne').deriv]
  have h6 : lam ^ 6 < 7 := by
    rw [← sphereNeoHookeanLimitStretch_pow_six]
    exact pow_lt_pow_left₀ hlt h0.le (by norm_num)
  have hpos : 0 < (4 * hbar / Rbar) * c1 * lam ^ (-8 : ℤ) := by
    have hz : 0 < lam ^ (-8 : ℤ) := zpow_pos h0 (-8)
    positivity
  exact mul_pos hpos (sub_pos.mpr h6)

/-- Negative slope of the neo-Hookean spherical pressure on `(7^(1/6), ∞)`. -/
theorem deriv_sphereAnalyticalPressure_neoHookean_neg {c1 ε hbar Rbar lam : ℝ}
    (hc1 : 0 < c1) (hh : 0 < hbar) (hR : 0 < Rbar)
    (hgt : sphereNeoHookeanLimitStretch < lam) :
    deriv (fun x ↦ sphereAnalyticalPressure c1 0 ε 0 hbar Rbar x) lam < 0 := by
  have h0 : 0 < lam := lt_trans sphereNeoHookeanLimitStretch_pos hgt
  rw [(hasDerivAt_sphereAnalyticalPressure_neoHookean c1 ε hbar Rbar h0.ne').deriv]
  have h6 : 7 < lam ^ 6 := by
    rw [← sphereNeoHookeanLimitStretch_pow_six]
    exact pow_lt_pow_left₀ hgt sphereNeoHookeanLimitStretch_pos.le (by norm_num)
  have hpos : 0 < (4 * hbar / Rbar) * c1 * lam ^ (-8 : ℤ) := by
    have hz : 0 < lam ^ (-8 : ℤ) := zpow_pos h0 (-8)
    positivity
  exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr h6)

/-- Unique stationary point characterization on `(0, ∞)` for the neo-Hookean spherical shell. -/
theorem deriv_sphereAnalyticalPressure_neoHookean_eq_zero_iff {c1 ε hbar Rbar lam : ℝ}
    (hc1 : 0 < c1) (hh : 0 < hbar) (hR : 0 < Rbar) (h0 : 0 < lam) :
    deriv (fun x ↦ sphereAnalyticalPressure c1 0 ε 0 hbar Rbar x) lam = 0 ↔
      lam = sphereNeoHookeanLimitStretch := by
  rw [(hasDerivAt_sphereAnalyticalPressure_neoHookean c1 ε hbar Rbar h0.ne').deriv]
  have hpos : (4 * hbar / Rbar) * c1 * lam ^ (-8 : ℤ) ≠ 0 := by
    have hz : lam ^ (-8 : ℤ) ≠ 0 := zpow_ne_zero (-8) h0.ne'
    positivity
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hzero | hsub
    · exact absurd hzero hpos
    · have h6 : lam ^ 6 = sphereNeoHookeanLimitStretch ^ 6 := by
        rw [sphereNeoHookeanLimitStretch_pow_six]; linarith
      rcases lt_trichotomy lam sphereNeoHookeanLimitStretch with hlt | heq | hgt
      · exact absurd h6 (ne_of_lt (pow_lt_pow_left₀ hlt h0.le (by norm_num)))
      · exact heq
      · exact absurd h6 (ne_of_gt (pow_lt_pow_left₀ hgt sphereNeoHookeanLimitStretch_pos.le
          (by norm_num)))
  · intro heq; rw [heq, sphereNeoHookeanLimitStretch_pow_six, sub_self, mul_zero]

/-- Strict monotonicity of the neo-Hookean spherical inflation pressure on `(0, 7^(1/6)]`. -/
theorem sphereAnalyticalPressure_neoHookean_strictMonoOn {c1 : ℝ} (ε : ℝ) {hbar Rbar : ℝ}
    (hc1 : 0 < c1) (hh : 0 < hbar) (hR : 0 < Rbar) :
    StrictMonoOn (fun lam ↦ sphereAnalyticalPressure c1 0 ε 0 hbar Rbar lam)
      (Set.Ioc 0 sphereNeoHookeanLimitStretch) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 sphereNeoHookeanLimitStretch) ?_ ?_
  · intro x hx
    exact ((hasDerivAt_sphereAnalyticalPressure_neoHookean c1 ε hbar Rbar
      (ne_of_gt hx.1)).continuousAt).continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact deriv_sphereAnalyticalPressure_neoHookean_pos hc1 hh hR hx.1 hx.2

/-- Strict antitone post-limit decay of the neo-Hookean spherical inflation pressure on
`[7^(1/6), ∞)`. -/
theorem sphereAnalyticalPressure_neoHookean_strictAntiOn {c1 : ℝ} (ε : ℝ) {hbar Rbar : ℝ}
    (hc1 : 0 < c1) (hh : 0 < hbar) (hR : 0 < Rbar) :
    StrictAntiOn (fun lam ↦ sphereAnalyticalPressure c1 0 ε 0 hbar Rbar lam)
      (Set.Ici sphereNeoHookeanLimitStretch) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici sphereNeoHookeanLimitStretch) ?_ ?_
  · intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le sphereNeoHookeanLimitStretch_pos hx)
    exact ((hasDerivAt_sphereAnalyticalPressure_neoHookean c1 ε hbar Rbar
      hx0).continuousAt).continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact deriv_sphereAnalyticalPressure_neoHookean_neg hc1 hh hR hx

/-- Strict global maximum on `(0, ∞)` of the neo-Hookean spherical inflation pressure at
`λ = 7^(1/6)`. -/
theorem sphereAnalyticalPressure_neoHookean_strict_global_max {c1 : ℝ} (ε : ℝ) {hbar Rbar : ℝ}
    (hc1 : 0 < c1) (hh : 0 < hbar) (hR : 0 < Rbar) {lam : ℝ}
    (h0 : 0 < lam) (hne : lam ≠ sphereNeoHookeanLimitStretch) :
    sphereAnalyticalPressure c1 0 ε 0 hbar Rbar lam <
      sphereAnalyticalPressure c1 0 ε 0 hbar Rbar sphereNeoHookeanLimitStretch := by
  rcases lt_trichotomy lam sphereNeoHookeanLimitStretch with hlt | heq | hgt
  · exact sphereAnalyticalPressure_neoHookean_strictMonoOn ε hc1 hh hR
      ⟨h0, hlt.le⟩ ⟨sphereNeoHookeanLimitStretch_pos, le_rfl⟩ hlt
  · exact absurd heq hne
  · exact sphereAnalyticalPressure_neoHookean_strictAntiOn ε hc1 hh hR
      le_rfl hgt.le hgt

/-- Mooney–Rivlin critical voltage threshold `ΔΦ_crit = h̄ √(2 c₂ / ε)` separating asymptotic
strain hardening (`|ΔΦ| < ΔΦ_crit`) from complete voltage erosion (`ΔΦ_crit < |ΔΦ|`). -/
def sphereCriticalVoltage (c2 ε hbar : ℝ) : ℝ := hbar * Real.sqrt (2 * c2 / ε)
/-- Unapplied definitional formula for `sphereCriticalVoltage`. -/
theorem sphereCriticalVoltage_def :
    sphereCriticalVoltage = fun c2 ε hbar ↦ hbar * Real.sqrt (2 * c2 / ε) := by rfl
/-- Evaluation formula for `sphereCriticalVoltage`. -/
@[simp, grind =] theorem sphereCriticalVoltage_apply (c2 ε hbar : ℝ) :
    sphereCriticalVoltage c2 ε hbar = hbar * Real.sqrt (2 * c2 / ε) := by rfl

/-- Squared threshold identity `ΔΦ_crit² = 2 c₂ h̄² / ε` for `0 ≤ c₂` and `0 < ε`. -/
theorem sphereCriticalVoltage_sq {c2 ε : ℝ} (hc2 : 0 ≤ c2) (hε : 0 < ε) (hbar : ℝ) :
    sphereCriticalVoltage c2 ε hbar ^ 2 = 2 * c2 * hbar ^ 2 / ε := by
  rw [sphereCriticalVoltage_apply, mul_pow, Real.sq_sqrt (by positivity)]
  ring

private lemma sphereAnalyticalPressure_decomp (c1 c2 ε ΔΦ hbar Rbar lam : ℝ) :
    sphereAnalyticalPressure c1 c2 ε ΔΦ hbar Rbar lam =
      ((4 * hbar / Rbar) * (c2 - ε * ΔΦ ^ 2 / (2 * hbar ^ 2))) * lam +
        (4 * hbar / Rbar) * (c1 * lam⁻¹ - c2 * lam ^ (-5 : ℤ) - c1 * lam ^ (-7 : ℤ)) := by
  rw [sphereAnalyticalPressure_apply]; ring

private lemma sphereAnalyticalPressure_tail_tendsto_zero (c1 c2 hbar Rbar : ℝ) :
    Tendsto (fun lam : ℝ ↦
        (4 * hbar / Rbar) * (c1 * lam⁻¹ - c2 * lam ^ (-5 : ℤ) - c1 * lam ^ (-7 : ℤ)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun lam : ℝ ↦ c1 * lam⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := c1)).mul tendsto_inv_atTop_zero
  have h5 : Tendsto (fun lam : ℝ ↦ c2 * lam ^ (-5 : ℤ)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := c2)).mul
      (tendsto_zpow_atTop_zero (𝕜 := ℝ) (n := (-5 : ℤ)) (by norm_num))
  have h7 : Tendsto (fun lam : ℝ ↦ c1 * lam ^ (-7 : ℤ)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := c1)).mul
      (tendsto_zpow_atTop_zero (𝕜 := ℝ) (n := (-7 : ℤ)) (by norm_num))
  simpa using (tendsto_const_nhds (x := 4 * hbar / Rbar)).mul ((h1.sub h5).sub h7)

/-- Subcritical voltage (`|ΔΦ| < h̄ √(2 c₂ / ε)`): asymptotic Mooney–Rivlin strain hardening
persists (`p(λ) → +∞` as `λ → +∞`). -/
theorem sphereAnalyticalPressure_tendsto_atTop_of_lt_criticalVoltage (c1 : ℝ)
    {c2 ε ΔΦ hbar Rbar : ℝ} (hc2 : 0 < c2) (hε : 0 < ε) (hh : 0 < hbar) (hR : 0 < Rbar)
    (hV : |ΔΦ| < sphereCriticalVoltage c2 ε hbar) :
    Tendsto (fun lam ↦ sphereAnalyticalPressure c1 c2 ε ΔΦ hbar Rbar lam) atTop atTop := by
  have hsq : ΔΦ ^ 2 < sphereCriticalVoltage c2 ε hbar ^ 2 := by
    have hcrit : 0 ≤ sphereCriticalVoltage c2 ε hbar := by
      rw [sphereCriticalVoltage_apply]; positivity
    exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hcrit])
  rw [sphereCriticalVoltage_sq hc2.le hε hbar] at hsq
  have helec : ε * ΔΦ ^ 2 / (2 * hbar ^ 2) < c2 := by
    have hmul : ε * ΔΦ ^ 2 < ε * (2 * c2 * hbar ^ 2 / ε) := mul_lt_mul_of_pos_left hsq hε
    have heq : ε * (2 * c2 * hbar ^ 2 / ε) = 2 * c2 * hbar ^ 2 := by field_simp [hε.ne']
    rw [heq] at hmul
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hA : 0 < (4 * hbar / Rbar) * (c2 - ε * ΔΦ ^ 2 / (2 * hbar ^ 2)) :=
    mul_pos (by positivity) (sub_pos.mpr helec)
  have hfun : (fun lam ↦ sphereAnalyticalPressure c1 c2 ε ΔΦ hbar Rbar lam) =
      fun lam ↦ ((4 * hbar / Rbar) * (c2 - ε * ΔΦ ^ 2 / (2 * hbar ^ 2))) * lam +
        (4 * hbar / Rbar) * (c1 * lam⁻¹ - c2 * lam ^ (-5 : ℤ) - c1 * lam ^ (-7 : ℤ)) :=
    funext (sphereAnalyticalPressure_decomp c1 c2 ε ΔΦ hbar Rbar)
  rw [hfun]
  exact tendsto_add_nhds_zero_atTop (tendsto_id.const_mul_atTop hA)
    (sphereAnalyticalPressure_tail_tendsto_zero c1 c2 hbar Rbar)

/-- Supercritical voltage (`h̄ √(2 c₂ / ε) < |ΔΦ|`): electrostatic Maxwell stress completely
erodes asymptotic hardening (`p(λ) → -∞` as `λ → +∞`). -/
theorem sphereAnalyticalPressure_tendsto_atBot_of_criticalVoltage_lt (c1 : ℝ)
    {c2 ε ΔΦ hbar Rbar : ℝ} (hc2 : 0 ≤ c2) (hε : 0 < ε) (hh : 0 < hbar) (hR : 0 < Rbar)
    (hV : sphereCriticalVoltage c2 ε hbar < |ΔΦ|) :
    Tendsto (fun lam ↦ sphereAnalyticalPressure c1 c2 ε ΔΦ hbar Rbar lam) atTop atBot := by
  have hsq : sphereCriticalVoltage c2 ε hbar ^ 2 < ΔΦ ^ 2 := by
    have hcrit : 0 ≤ sphereCriticalVoltage c2 ε hbar := by
      rw [sphereCriticalVoltage_apply]; positivity
    exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hcrit])
  rw [sphereCriticalVoltage_sq hc2 hε hbar] at hsq
  have helec : c2 < ε * ΔΦ ^ 2 / (2 * hbar ^ 2) := by
    have hmul : ε * (2 * c2 * hbar ^ 2 / ε) < ε * ΔΦ ^ 2 := mul_lt_mul_of_pos_left hsq hε
    have heq : ε * (2 * c2 * hbar ^ 2 / ε) = 2 * c2 * hbar ^ 2 := by field_simp [hε.ne']
    rw [heq] at hmul
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hA : (4 * hbar / Rbar) * (c2 - ε * ΔΦ ^ 2 / (2 * hbar ^ 2)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr helec)
  have hfun : (fun lam ↦ sphereAnalyticalPressure c1 c2 ε ΔΦ hbar Rbar lam) =
      fun lam ↦ ((4 * hbar / Rbar) * (c2 - ε * ΔΦ ^ 2 / (2 * hbar ^ 2))) * lam +
        (4 * hbar / Rbar) * (c1 * lam⁻¹ - c2 * lam ^ (-5 : ℤ) - c1 * lam ^ (-7 : ℤ)) :=
    funext (sphereAnalyticalPressure_decomp c1 c2 ε ΔΦ hbar Rbar)
  rw [hfun]
  exact tendsto_add_nhds_zero_atBot (tendsto_id.const_mul_atTop_of_neg hA)
    (sphereAnalyticalPressure_tail_tendsto_zero c1 c2 hbar Rbar)

/-- Increasing the second Mooney–Rivlin constant `c₂` strictly increases spherical inflation
pressure at every expansive stretch `λ > 1`. -/
theorem sphereAnalyticalPressure_strictMono_c2 (c1 ε ΔΦ : ℝ)
    {hbar Rbar lam c2 c2' : ℝ} (hh : 0 < hbar) (hR : 0 < Rbar) (hlam : 1 < lam)
    (hc : c2 < c2') :
    sphereAnalyticalPressure c1 c2 ε ΔΦ hbar Rbar lam <
      sphereAnalyticalPressure c1 c2' ε ΔΦ hbar Rbar lam := by
  have hpow5 : 1 < lam ^ 5 := one_lt_pow₀ hlam (by norm_num)
  have hinv5 : lam ^ (-5 : ℤ) < 1 := by
    rw [zpow_neg_five']; exact inv_lt_one_of_one_lt₀ hpow5
  have hgap : 0 < lam - lam ^ (-5 : ℤ) := by linarith
  have hcoeff : 0 < (4 * hbar / Rbar) * (lam - lam ^ (-5 : ℤ)) :=
    mul_pos (by positivity) hgap
  simp only [sphereAnalyticalPressure_apply]
  have hdiff : (4 * hbar / Rbar) *
      (c1 * (lam⁻¹ - lam ^ (-7 : ℤ)) - c2' * (lam ^ (-5 : ℤ) - lam) -
        ε * ΔΦ ^ 2 * lam / (2 * hbar ^ 2)) -
      (4 * hbar / Rbar) * (c1 * (lam⁻¹ - lam ^ (-7 : ℤ)) - c2 * (lam ^ (-5 : ℤ) - lam) -
        ε * ΔΦ ^ 2 * lam / (2 * hbar ^ 2)) =
      (4 * hbar / Rbar) * (lam - lam ^ (-5 : ℤ)) * (c2' - c2) := by ring
  linarith [mul_pos hcoeff (sub_pos.mpr hc)]

/-- Concrete benchmark parameter verification for the electroelastic spherical shell (`R̄ = 10`,
`h̄ = 0.1`, `μ = 4.225 × 10⁵`, `c₁ = 0.4375 μ`, `c₂ = 0.0625 μ`, `ΔΦ ∈ {0, 10, 15, 20}`):
shear-modulus consistency `2 (c₁ + c₂) = μ`, strict electro-softening ordering across all four
benchmark potentials for any `ε > 0` and `λ > 0`, and negative Maxwell pressure at `λ = 1`. -/
theorem sphere_benchmark_params_voltage_ordering {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    let Rbar : ℝ := 10
    let hbar : ℝ := 0.1
    let mu : ℝ := 4.225e5
    let c1 : ℝ := 0.4375 * mu
    let c2 : ℝ := 0.0625 * mu
    2 * (c1 + c2) = mu ∧
      sphereAnalyticalPressure c1 c2 ε 20 hbar Rbar lam <
        sphereAnalyticalPressure c1 c2 ε 15 hbar Rbar lam ∧
      sphereAnalyticalPressure c1 c2 ε 15 hbar Rbar lam <
        sphereAnalyticalPressure c1 c2 ε 10 hbar Rbar lam ∧
      sphereAnalyticalPressure c1 c2 ε 10 hbar Rbar lam <
        sphereAnalyticalPressure c1 c2 ε 0 hbar Rbar lam ∧
      sphereAnalyticalPressure c1 c2 ε 0 hbar Rbar 1 = 0 ∧
      sphereAnalyticalPressure c1 c2 ε 20 hbar Rbar 1 < 0 := by
  intro Rbar hbar mu c1 c2
  refine ⟨by norm_num [c1, c2, mu], ?_, ?_, ?_, ?_, ?_⟩
  · exact sphereAnalyticalPressure_strictAnti_voltage c1 c2 hε (by norm_num) (by norm_num) hlam
      (by norm_num)
  · exact sphereAnalyticalPressure_strictAnti_voltage c1 c2 hε (by norm_num) (by norm_num) hlam
      (by norm_num)
  · exact sphereAnalyticalPressure_strictAnti_voltage c1 c2 hε (by norm_num) (by norm_num) hlam
      (by norm_num)
  · rw [sphereAnalyticalPressure_at_one c1 c2 ε 0 (by norm_num) (by norm_num)]; norm_num
  · exact sphereAnalyticalPressure_at_one_neg c1 c2 hε (by norm_num) (by norm_num) (by norm_num)

/-! ### Section 5.2: Prestretched circular plate geometry, stress, and competitive suppression -/

/-- Circular reference mid-surface immersion in the flat `z = 0` plane parameterized by radial
coordinate `θ 0` and polar angle `θ 1`. -/
def circularPlateMidSurface (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![θ 0 * Real.cos (θ 1), θ 0 * Real.sin (θ 1), 0]
/-- Unapplied definitional formula for `circularPlateMidSurface`. -/
theorem circularPlateMidSurface_def :
    circularPlateMidSurface =
      fun θ ↦ WithLp.toLp 2 ![θ 0 * Real.cos (θ 1), θ 0 * Real.sin (θ 1), 0] := by rfl
/-- Entrywise evaluation of `circularPlateMidSurface`. -/
@[simp, grind =] theorem circularPlateMidSurface_apply (θ : EuclideanSpace ℝ (Fin 2))
    (i : Fin 3) :
    circularPlateMidSurface θ i = ![θ 0 * Real.cos (θ 1), θ 0 * Real.sin (θ 1), 0] i := by rfl

/-- Global `C²` smoothness of `circularPlateMidSurface`. -/
theorem contDiff_circularPlateMidSurface : ContDiff ℝ 2 circularPlateMidSurface := by
  rw [contDiff_euclidean]; intro i
  have h0 := contDiff_coord2 0; have h1 := contDiff_coord2 1
  fin_cases i
  · simpa [circularPlateMidSurface_def] using h0.mul (Real.contDiff_cos.comp h1)
  · simpa [circularPlateMidSurface_def] using h0.mul (Real.contDiff_sin.comp h1)
  · simpa [circularPlateMidSurface_def] using contDiff_const

private lemma circularPlateMidSurface_tangent_zero (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceTangent circularPlateMidSurface 0 θ =
      WithLp.toLp 2 ![Real.cos (θ 1), Real.sin (θ 1), 0] := by
  have hx0 := hasFDerivAt_coord2 0 θ
  have hs1 := hasFDerivAt_sin_coord2 1 θ
  have hc1 := hasFDerivAt_cos_coord2 1 θ
  have hdf :=
    (contDiff_circularPlateMidSurface.contDiffAt (x := θ)).differentiableAt (by norm_num)
  ext i; rw [midSurfaceTangent_def, surfPartial_def, euclidean3_fderiv_coord hdf i]
  fin_cases i
  · have h := (hx0.fun_mul hc1).fderiv
    change fderiv ℝ (fun y ↦ y 0 * Real.cos (y 1)) θ (EuclideanSpace.single 0 1) =
      Real.cos (θ 1)
    rw [congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h]; simp
  · have h := (hx0.fun_mul hs1).fderiv
    change fderiv ℝ (fun y ↦ y 0 * Real.sin (y 1)) θ (EuclideanSpace.single 0 1) =
      Real.sin (θ 1)
    rw [congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h]; simp
  · simp [circularPlateMidSurface_def]

private lemma circularPlateMidSurface_tangent_one (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceTangent circularPlateMidSurface 1 θ =
      WithLp.toLp 2 ![-(θ 0) * Real.sin (θ 1), θ 0 * Real.cos (θ 1), 0] := by
  have hx0 := hasFDerivAt_coord2 0 θ
  have hs1 := hasFDerivAt_sin_coord2 1 θ
  have hc1 := hasFDerivAt_cos_coord2 1 θ
  have hdf :=
    (contDiff_circularPlateMidSurface.contDiffAt (x := θ)).differentiableAt (by norm_num)
  ext i; rw [midSurfaceTangent_def, surfPartial_def, euclidean3_fderiv_coord hdf i]
  fin_cases i
  · have h := (hx0.fun_mul hc1).fderiv
    change fderiv ℝ (fun y ↦ y 0 * Real.cos (y 1)) θ (EuclideanSpace.single 1 1) =
      -(θ 0) * Real.sin (θ 1)
    rw [congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h]; simp
  · have h := (hx0.fun_mul hs1).fderiv
    change fderiv ℝ (fun y ↦ y 0 * Real.sin (y 1)) θ (EuclideanSpace.single 1 1) =
      θ 0 * Real.cos (θ 1)
    rw [congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h]; simp
  · simp [circularPlateMidSurface_def]

/-- Regularity, polar metric `diag(1, r²)`, Jacobian `r > 0`, differentiable unit normal, and
vanishing second fundamental form `b = 0` (flat reference plate) of `circularPlateMidSurface` for
`0 < θ 0`. -/
theorem circularPlateMidSurface_regular {θ : EuclideanSpace ℝ (Fin 2)} (hr : 0 < θ 0) :
    ContDiffAt ℝ 2 circularPlateMidSurface θ ∧
      midSurfaceMetric2D circularPlateMidSurface θ = Matrix.diagonal ![1, θ 0 ^ 2] ∧
      midSurfaceJacobian circularPlateMidSurface θ = θ 0 ∧
      0 < midSurfaceJacobian circularPlateMidSurface θ ∧
      DifferentiableAt ℝ (midSurfaceNormal circularPlateMidSurface) θ ∧
      secondFundamentalForm circularPlateMidSurface θ = 0 := by
  have hc2 := contDiff_circularPlateMidSurface
  have ha0 := circularPlateMidSurface_tangent_zero
  have ha1 := circularPlateMidSurface_tangent_one
  have hmet : midSurfaceMetric2D circularPlateMidSurface θ = Matrix.diagonal ![1, θ 0 ^ 2] := by
    ext α β
    simp only [midSurfaceMetric2D_apply, Matrix.diagonal_apply]
    fin_cases α <;> fin_cases β
    · simp only [inner_fin3_eq, ha0 θ, ↓reduceIte, Fin.zero_eta, Fin.isValue]; simp
      linear_combination Real.cos_sq_add_sin_sq (θ 1)
    · simp [inner_fin3_eq, ha0 θ, ha1 θ]; ring
    · simp [inner_fin3_eq, ha0 θ, ha1 θ]; ring
    · simp only [inner_fin3_eq, ha1 θ, ↓reduceIte, Fin.mk_one, Fin.isValue]; simp
      linear_combination (θ 0 ^ 2) * Real.sin_sq_add_cos_sq (θ 1)
  have hcross : crossVec3 (midSurfaceTangent circularPlateMidSurface 0 θ)
      (midSurfaceTangent circularPlateMidSurface 1 θ) =
      (θ 0) • WithLp.toLp 2 ![0, 0, (1 : ℝ)] := by
    ext i; fin_cases i <;> simp only [ha0 θ, ha1 θ, crossVec3_apply_zero, crossVec3_apply_one,
      crossVec3_apply_two, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue]
    · ring
    · ring
    · linear_combination (θ 0) * Real.cos_sq_add_sin_sq (θ 1)
  have hu : ‖WithLp.toLp (p := 2) ![0, 0, (1 : ℝ)]‖ = 1 := by
    have hsq : ‖WithLp.toLp (p := 2) ![0, 0, (1 : ℝ)]‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_fin3_eq]; simp
    nlinarith [norm_nonneg (WithLp.toLp (p := 2) ![0, 0, (1 : ℝ)])]
  have hJ_eq : midSurfaceJacobian circularPlateMidSurface θ = θ 0 := by
    rw [midSurfaceJacobian_def, hcross, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hJ_pos : 0 < midSurfaceJacobian circularPlateMidSurface θ := by rw [hJ_eq]; exact hr
  have ha0_diff := diffAt_midSurfaceTangent_of_contDiffAt_two (hc2.contDiffAt (x := θ)) 0
  have ha1_diff := diffAt_midSurfaceTangent_of_contDiffAt_two (hc2.contDiffAt (x := θ)) 1
  have hn_diff := (differentiableAt_midSurfaceNormal ha0_diff ha1_diff (ne_of_gt hJ_pos)).1
  have hn_eq : midSurfaceNormal circularPlateMidSurface θ = WithLp.toLp 2 ![0, 0, 1] := by
    rw [midSurfaceNormal_def, hcross, hJ_eq, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hb : secondFundamentalForm circularPlateMidSurface θ = 0 := by
    ext α β; simp only [secondFundamentalForm_apply, Matrix.zero_apply]
    have ha_diff := diffAt_midSurfaceTangent_of_contDiffAt_two (hc2.contDiffAt (x := θ)) α
    have hz : surfPartial (midSurfaceTangent circularPlateMidSurface α) β θ 2 = 0 := by
      rw [surfPartial_def, euclidean3_fderiv_coord ha_diff 2]
      have hfun : (fun y ↦ midSurfaceTangent circularPlateMidSurface α y 2) = fun _ ↦ 0 := by
        ext y; fin_cases α <;> simp [ha0 y, ha1 y]
      rw [hfun]; simp
    rw [hn_eq, inner_fin3_eq, hz]; simp
  exact ⟨hc2.contDiffAt, hmet, hJ_eq, hJ_pos, hn_diff, hb⟩

private lemma zpow_neg_two_zpow_neg_two' {x : ℝ} (hx : x ≠ 0) :
    (x ^ (-2 : ℤ)) ^ (-2 : ℤ) = x ^ 4 := by
  rw [zpow_neg_two', zpow_neg_two']
  field_simp [hx]

/-- Equibiaxial active in-plane second Piola–Kirchhoff stress `S_eq` with isotropic prestretch
`λ_p` and incremental in-plane stretch `λ`. -/
def prestretchEquibiaxialStress (c1 c2 lam lamP eps ΔΦ hbar : ℝ) : ℝ :=
  2 * (c1 * (lamP ^ 2 - lamP ^ (-4 : ℤ) * lam ^ (-6 : ℤ)) +
      c2 * (lamP ^ 4 * lam ^ 2 - lamP ^ (-2 : ℤ) * lam ^ (-4 : ℤ))) -
    eps * (ΔΦ / hbar) ^ 2 * lam ^ 2
/-- Unapplied definitional formula for `prestretchEquibiaxialStress`. -/
theorem prestretchEquibiaxialStress_def :
    prestretchEquibiaxialStress = fun c1 c2 lam lamP eps ΔΦ hbar ↦
      2 * (c1 * (lamP ^ 2 - lamP ^ (-4 : ℤ) * lam ^ (-6 : ℤ)) +
          c2 * (lamP ^ 4 * lam ^ 2 - lamP ^ (-2 : ℤ) * lam ^ (-4 : ℤ))) -
        eps * (ΔΦ / hbar) ^ 2 * lam ^ 2 := by rfl
/-- Evaluation formula for `prestretchEquibiaxialStress`. -/
@[simp, grind =] theorem prestretchEquibiaxialStress_apply
    (c1 c2 lam lamP eps ΔΦ hbar : ℝ) :
    prestretchEquibiaxialStress c1 c2 lam lamP eps ΔΦ hbar =
      2 * (c1 * (lamP ^ 2 - lamP ^ (-4 : ℤ) * lam ^ (-6 : ℤ)) +
          c2 * (lamP ^ 4 * lam ^ 2 - lamP ^ (-2 : ℤ) * lam ^ (-4 : ℤ))) -
        eps * (ΔΦ / hbar) ^ 2 * lam ^ 2 := by rfl

/-- Equibiaxial reduction of `prestretchActiveInPlaneStress` on unit reference metric
(`ḡ⁻¹ = I`), `C₂D = λ² I`, `C⁻¹ = λ⁻² I`, `λ₃ = λ⁻²`, and `C₃₃ = λ⁻⁴`. -/
theorem prestretchActiveInPlaneStress_equibiaxial (c1 c2 : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (lamP eps ΔΦ hbar : ℝ) :
    prestretchActiveInPlaneStress c1 c2 1 (lam ^ 2 • 1) (lam ^ (-2 : ℤ) • 1)
        (lam ^ (-4 : ℤ)) (lam ^ (-2 : ℤ)) lamP eps ΔΦ hbar =
      (prestretchEquibiaxialStress c1 c2 lam lamP eps ΔΦ hbar) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have htr : ((lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * 1).trace = 2 * lam ^ 2 := by
    rw [Matrix.mul_one, Matrix.trace, Fin.sum_univ_two]; simp; ring
  have hmul : (1 : Matrix (Fin 2) (Fin 2) ℝ) * (lam ^ 2 • 1) * 1 = lam ^ 2 • 1 := by
    rw [Matrix.one_mul, Matrix.mul_one]
  ext α β
  simp only [prestretchActiveInPlaneStress_apply, prestretchEquibiaxialStress_apply, htr, hmul,
    Matrix.smul_apply, smul_eq_mul, zpow_neg_two_zpow_neg_two' hlam]
  simp only [zpow_neg_two', zpow_neg_four', zpow_neg_six']
  field_simp [hlam]; ring

/-- Entrywise `(0, 0)` specialization of `prestretchActiveInPlaneStress_equibiaxial`. -/
theorem prestretchActiveInPlaneStress_equibiaxial_zero_zero (c1 c2 : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (lamP eps ΔΦ hbar : ℝ) :
    prestretchActiveInPlaneStress c1 c2 1 (lam ^ 2 • 1) (lam ^ (-2 : ℤ) • 1)
        (lam ^ (-4 : ℤ)) (lam ^ (-2 : ℤ)) lamP eps ΔΦ hbar 0 0 =
      prestretchEquibiaxialStress c1 c2 lam lamP eps ΔΦ hbar := by
  rw [prestretchActiveInPlaneStress_equibiaxial c1 c2 hlam]
  simp

/-- Equibiaxial Cauchy stress `σ_eq = λ² S_eq` in the prestretched circular membrane. -/
def prestretchEquibiaxialCauchyStress (c1 c2 lam lamP eps ΔΦ hbar : ℝ) : ℝ :=
  lam ^ 2 * prestretchEquibiaxialStress c1 c2 lam lamP eps ΔΦ hbar
/-- Unapplied definitional formula for `prestretchEquibiaxialCauchyStress`. -/
theorem prestretchEquibiaxialCauchyStress_def :
    prestretchEquibiaxialCauchyStress = fun c1 c2 lam lamP eps ΔΦ hbar ↦
      lam ^ 2 * prestretchEquibiaxialStress c1 c2 lam lamP eps ΔΦ hbar := by rfl
/-- Evaluation formula for `prestretchEquibiaxialCauchyStress`. -/
@[simp, grind =] theorem prestretchEquibiaxialCauchyStress_apply
    (c1 c2 lam lamP eps ΔΦ hbar : ℝ) :
    prestretchEquibiaxialCauchyStress c1 c2 lam lamP eps ΔΦ hbar =
      lam ^ 2 * prestretchEquibiaxialStress c1 c2 lam lamP eps ΔΦ hbar := by rfl

/-- Closed-form total-stretch representation of `prestretchEquibiaxialCauchyStress` in terms of
`λ λ_p` for `λ ≠ 0` and `λ_p ≠ 0`. -/
theorem prestretchEquibiaxialCauchyStress_eq (c1 c2 : ℝ) {lam lamP : ℝ} (hlam : lam ≠ 0)
    (hP : lamP ≠ 0) (eps ΔΦ hbar : ℝ) :
    prestretchEquibiaxialCauchyStress c1 c2 lam lamP eps ΔΦ hbar =
      2 * (c1 * ((lam * lamP) ^ 2 - (lam * lamP) ^ (-4 : ℤ)) +
          c2 * ((lam * lamP) ^ 4 - (lam * lamP) ^ (-2 : ℤ))) -
        eps * (ΔΦ / hbar) ^ 2 * lam ^ 4 := by
  rw [prestretchEquibiaxialCauchyStress_apply, prestretchEquibiaxialStress_apply]
  simp only [zpow_neg_two', zpow_neg_four', zpow_neg_six']
  field_simp [hlam, hP]

/-- Prestretch stiffening: increasing isotropic prestretch `1 ≤ λ_p₁ < λ_p₂` strictly increases
the equibiaxial Cauchy stress for `0 < c₁`, `0 ≤ c₂`, and `1 ≤ λ`. -/
theorem prestretchEquibiaxialCauchyStress_strictMono_prestretch {c1 c2 lam lamP1 lamP2 : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 ≤ c2) (hlam : 1 ≤ lam) (hP1 : 1 ≤ lamP1) (hP12 : lamP1 < lamP2)
    (eps ΔΦ hbar : ℝ) :
    prestretchEquibiaxialCauchyStress c1 c2 lam lamP1 eps ΔΦ hbar <
      prestretchEquibiaxialCauchyStress c1 c2 lam lamP2 eps ΔΦ hbar := by
  have ht1_pos : 0 < lam * lamP1 := by nlinarith
  have ht12 : lam * lamP1 < lam * lamP2 := mul_lt_mul_of_pos_left hP12 (by linarith)
  have hsq : (lam * lamP1) ^ 2 < (lam * lamP2) ^ 2 :=
    pow_lt_pow_left₀ ht12 ht1_pos.le (by norm_num)
  have hq4 : (lam * lamP1) ^ 4 < (lam * lamP2) ^ 4 :=
    pow_lt_pow_left₀ ht12 ht1_pos.le (by norm_num)
  have hm4 : (lam * lamP2) ^ (-4 : ℤ) < (lam * lamP1) ^ (-4 : ℤ) := by
    simp only [zpow_neg_four']
    exact inv_strictAnti₀ (pow_pos ht1_pos 4) hq4
  have hm2 : (lam * lamP2) ^ (-2 : ℤ) < (lam * lamP1) ^ (-2 : ℤ) := by
    simp only [zpow_neg_two']
    exact inv_strictAnti₀ (pow_pos ht1_pos 2) hsq
  have h1 : (lam * lamP1) ^ 2 - (lam * lamP1) ^ (-4 : ℤ) <
      (lam * lamP2) ^ 2 - (lam * lamP2) ^ (-4 : ℤ) := by linarith
  have h2 : (lam * lamP1) ^ 4 - (lam * lamP1) ^ (-2 : ℤ) ≤
      (lam * lamP2) ^ 4 - (lam * lamP2) ^ (-2 : ℤ) := by linarith
  rw [prestretchEquibiaxialCauchyStress_eq c1 c2 (by linarith) (by linarith),
    prestretchEquibiaxialCauchyStress_eq c1 c2 (by linarith) (by linarith)]
  nlinarith

/-- Strict positivity of the zero-voltage prestretched equibiaxial Cauchy stress whenever
`0 < c₁`, `0 ≤ c₂`, `1 ≤ λ`, and `1 < λ_p`. -/
theorem prestretchEquibiaxialCauchyStress_pos_of_zero_voltage {c1 c2 lam lamP : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 ≤ c2) (hlam : 1 ≤ lam) (hP : 1 < lamP) (eps hbar : ℝ) :
    0 < prestretchEquibiaxialCauchyStress c1 c2 lam lamP eps 0 hbar := by
  have ht : 1 < lam * lamP := by nlinarith
  have ht2 : 1 < (lam * lamP) ^ 2 := one_lt_pow₀ ht (by norm_num)
  have ht4 : 1 < (lam * lamP) ^ 4 := one_lt_pow₀ ht (by norm_num)
  have hm4 : (lam * lamP) ^ (-4 : ℤ) < 1 := by
    rw [zpow_neg_four']; exact inv_lt_one_of_one_lt₀ ht4
  have hm2 : (lam * lamP) ^ (-2 : ℤ) < 1 := by
    rw [zpow_neg_two']; exact inv_lt_one_of_one_lt₀ ht2
  rw [prestretchEquibiaxialCauchyStress_eq c1 c2 (by linarith) (by linarith), zero_div,
    zero_pow (by norm_num), mul_zero, zero_mul, sub_zero]
  have h1 : 0 < c1 * ((lam * lamP) ^ 2 - (lam * lamP) ^ (-4 : ℤ)) := mul_pos hc1 (by linarith)
  have h2 : 0 ≤ c2 * ((lam * lamP) ^ 4 - (lam * lamP) ^ (-2 : ℤ)) := mul_nonneg hc2 (by linarith)
  linarith

/-- Electro-softening of the prestretched circular membrane: increasing `|ΔΦ|` strictly reduces
the equibiaxial Cauchy stress for `0 < ε`, `0 < h̄`, and `0 < λ`. -/
theorem prestretchEquibiaxialCauchyStress_strictAnti_voltage (c1 c2 lamP : ℝ)
    {lam eps hbar ΔΦ₁ ΔΦ₂ : ℝ} (hε : 0 < eps) (hh : 0 < hbar) (hlam : 0 < lam)
    (hV : |ΔΦ₁| < |ΔΦ₂|) :
    prestretchEquibiaxialCauchyStress c1 c2 lam lamP eps ΔΦ₂ hbar <
      prestretchEquibiaxialCauchyStress c1 c2 lam lamP eps ΔΦ₁ hbar := by
  have hsq : ΔΦ₁ ^ 2 < ΔΦ₂ ^ 2 := sq_lt_sq.mpr hV
  have hcoeff : 0 < eps * lam ^ 4 / hbar ^ 2 := by positivity
  simp only [prestretchEquibiaxialCauchyStress_apply, prestretchEquibiaxialStress_apply]
  have hdiff :
      lam ^ 2 * (2 * (c1 * (lamP ^ 2 - lamP ^ (-4 : ℤ) * lam ^ (-6 : ℤ)) +
          c2 * (lamP ^ 4 * lam ^ 2 - lamP ^ (-2 : ℤ) * lam ^ (-4 : ℤ))) -
        eps * (ΔΦ₁ / hbar) ^ 2 * lam ^ 2) -
      lam ^ 2 * (2 * (c1 * (lamP ^ 2 - lamP ^ (-4 : ℤ) * lam ^ (-6 : ℤ)) +
          c2 * (lamP ^ 4 * lam ^ 2 - lamP ^ (-2 : ℤ) * lam ^ (-4 : ℤ))) -
        eps * (ΔΦ₂ / hbar) ^ 2 * lam ^ 2) =
      (eps * lam ^ 4 / hbar ^ 2) * (ΔΦ₂ ^ 2 - ΔΦ₁ ^ 2) := by ring
  linarith [mul_pos hcoeff (sub_pos.mpr hsq)]

/-- Relative voltage-induced drop in equibiaxial Cauchy stress:
`(σ(λ_p, 0) - σ(λ_p, ΔΦ)) / σ(λ_p, 0)`. -/
def prestretchRelativeVoltageDrop (c1 c2 lam lamP eps ΔΦ hbar : ℝ) : ℝ :=
  (prestretchEquibiaxialCauchyStress c1 c2 lam lamP eps 0 hbar -
      prestretchEquibiaxialCauchyStress c1 c2 lam lamP eps ΔΦ hbar) /
    prestretchEquibiaxialCauchyStress c1 c2 lam lamP eps 0 hbar
/-- Unapplied definitional formula for `prestretchRelativeVoltageDrop`. -/
theorem prestretchRelativeVoltageDrop_def :
    prestretchRelativeVoltageDrop = fun c1 c2 lam lamP eps ΔΦ hbar ↦
      (prestretchEquibiaxialCauchyStress c1 c2 lam lamP eps 0 hbar -
          prestretchEquibiaxialCauchyStress c1 c2 lam lamP eps ΔΦ hbar) /
        prestretchEquibiaxialCauchyStress c1 c2 lam lamP eps 0 hbar := by rfl
/-- Evaluation formula for `prestretchRelativeVoltageDrop`. -/
@[simp, grind =] theorem prestretchRelativeVoltageDrop_apply
    (c1 c2 lam lamP eps ΔΦ hbar : ℝ) :
    prestretchRelativeVoltageDrop c1 c2 lam lamP eps ΔΦ hbar =
      (prestretchEquibiaxialCauchyStress c1 c2 lam lamP eps 0 hbar -
          prestretchEquibiaxialCauchyStress c1 c2 lam lamP eps ΔΦ hbar) /
        prestretchEquibiaxialCauchyStress c1 c2 lam lamP eps 0 hbar := by rfl

/-- Competitive suppression theorem: for nonzero applied voltage (`ΔΦ ≠ 0`), increasing the
mechanical prestretch `1 < λ_p₁ < λ_p₂` strictly decreases the relative electro-softening drop
`prestretchRelativeVoltageDrop` at any stretch `1 ≤ λ`. -/
theorem prestretchRelativeVoltageDrop_strictAnti_prestretch {c1 c2 lam lamP1 lamP2 eps ΔΦ hbar : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 ≤ c2) (hε : 0 < eps) (hh : 0 < hbar) (hΔΦ : ΔΦ ≠ 0)
    (hlam : 1 ≤ lam) (hP1 : 1 < lamP1) (hP12 : lamP1 < lamP2) :
    prestretchRelativeVoltageDrop c1 c2 lam lamP2 eps ΔΦ hbar <
      prestretchRelativeVoltageDrop c1 c2 lam lamP1 eps ΔΦ hbar := by
  have hnum_eq : ∀ p : ℝ,
      prestretchEquibiaxialCauchyStress c1 c2 lam p eps 0 hbar -
        prestretchEquibiaxialCauchyStress c1 c2 lam p eps ΔΦ hbar =
      eps * (ΔΦ / hbar) ^ 2 * lam ^ 4 := fun p ↦ by
    simp only [prestretchEquibiaxialCauchyStress_apply, prestretchEquibiaxialStress_apply]
    ring
  have hnum_pos : 0 < eps * (ΔΦ / hbar) ^ 2 * lam ^ 4 := by
    have hq : 0 < (ΔΦ / hbar) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hΔΦ hh.ne')
    positivity
  have hden1 : 0 < prestretchEquibiaxialCauchyStress c1 c2 lam lamP1 eps 0 hbar :=
    prestretchEquibiaxialCauchyStress_pos_of_zero_voltage hc1 hc2 hlam hP1 eps hbar
  have hmono : prestretchEquibiaxialCauchyStress c1 c2 lam lamP1 eps 0 hbar <
      prestretchEquibiaxialCauchyStress c1 c2 lam lamP2 eps 0 hbar :=
    prestretchEquibiaxialCauchyStress_strictMono_prestretch hc1 hc2 hlam hP1.le hP12 eps 0 hbar
  simp only [prestretchRelativeVoltageDrop_apply, hnum_eq]
  exact div_lt_div_of_pos_left hnum_pos hden1 hmono

/-- Concrete Section 5.2 benchmark parameter verification (`R̄ = 0.075`, `h̄ = 5 × 10⁻⁴`,
`c₁ = 8 × 10⁴`, `c₂ = 2 × 10⁴`, `λ_p ∈ {1.1, 1.2, 1.5}`, `ΔΦ ∈ {0, 5000, 10000, 15000}`):
flat plate geometry (`b = 0`), electro-softening across all four potentials, prestretch stiffening
across all three prestretches, and competitive suppression of relative voltage stress drop. -/
theorem plate_benchmark_competitive_suppression {eps lam : ℝ} (hε : 0 < eps) (hlam : 1 ≤ lam) :
    let Rbar : ℝ := 0.075
    let hbar : ℝ := 5e-4
    let c1 : ℝ := 8e4
    let c2 : ℝ := 2e4
    (0 < midSurfaceJacobian circularPlateMidSurface (WithLp.toLp 2 ![Rbar / 2, 0]) ∧
      secondFundamentalForm circularPlateMidSurface (WithLp.toLp 2 ![Rbar / 2, 0]) = 0) ∧
      (prestretchEquibiaxialCauchyStress c1 c2 lam 1.1 eps 15000 hbar <
          prestretchEquibiaxialCauchyStress c1 c2 lam 1.1 eps 10000 hbar ∧
        prestretchEquibiaxialCauchyStress c1 c2 lam 1.1 eps 10000 hbar <
          prestretchEquibiaxialCauchyStress c1 c2 lam 1.1 eps 5000 hbar ∧
        prestretchEquibiaxialCauchyStress c1 c2 lam 1.1 eps 5000 hbar <
          prestretchEquibiaxialCauchyStress c1 c2 lam 1.1 eps 0 hbar) ∧
      (prestretchEquibiaxialCauchyStress c1 c2 lam 1.1 eps 15000 hbar <
          prestretchEquibiaxialCauchyStress c1 c2 lam 1.2 eps 15000 hbar ∧
        prestretchEquibiaxialCauchyStress c1 c2 lam 1.2 eps 15000 hbar <
          prestretchEquibiaxialCauchyStress c1 c2 lam 1.5 eps 15000 hbar) ∧
      (prestretchRelativeVoltageDrop c1 c2 lam 1.5 eps 15000 hbar <
          prestretchRelativeVoltageDrop c1 c2 lam 1.2 eps 15000 hbar ∧
        prestretchRelativeVoltageDrop c1 c2 lam 1.2 eps 15000 hbar <
          prestretchRelativeVoltageDrop c1 c2 lam 1.1 eps 15000 hbar) := by
  intro Rbar hbar c1 c2
  have hreg := circularPlateMidSurface_regular
    (θ := WithLp.toLp 2 ![Rbar / 2, 0]) (by norm_num [Rbar])
  have hlam_pos : 0 < lam := by linarith
  refine ⟨⟨hreg.2.2.2.1, hreg.2.2.2.2.2⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact prestretchEquibiaxialCauchyStress_strictAnti_voltage c1 c2 1.1 hε (by norm_num) hlam_pos
      (by norm_num)
  · exact prestretchEquibiaxialCauchyStress_strictAnti_voltage c1 c2 1.1 hε (by norm_num) hlam_pos
      (by norm_num)
  · exact prestretchEquibiaxialCauchyStress_strictAnti_voltage c1 c2 1.1 hε (by norm_num) hlam_pos
      (by norm_num)
  · exact prestretchEquibiaxialCauchyStress_strictMono_prestretch (by norm_num) (by norm_num) hlam
      (by norm_num) (by norm_num) eps 15000 hbar
  · exact prestretchEquibiaxialCauchyStress_strictMono_prestretch (by norm_num) (by norm_num) hlam
      (by norm_num) (by norm_num) eps 15000 hbar
  · exact prestretchRelativeVoltageDrop_strictAnti_prestretch (by norm_num) (by norm_num) hε
      (by norm_num) (by norm_num) hlam (by norm_num) (by norm_num)
  · exact prestretchRelativeVoltageDrop_strictAnti_prestretch (by norm_num) (by norm_num) hε
      (by norm_num) (by norm_num) hlam (by norm_num) (by norm_num)

/-! ### Section 5.3: Toroidal shell geometry and joint Section 5 benchmark witness -/

/-- Toroidal reference mid-surface immersion with major radius `Rb` and minor radius `Rs`,
parameterized by poloidal angle `θ 0` and toroidal angle `θ 1`. -/
def toroidalMidSurface (Rb Rs : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(Rb + Rs * Real.cos (θ 0)) * Real.cos (θ 1),
      (Rb + Rs * Real.cos (θ 0)) * Real.sin (θ 1),
      Rs * Real.sin (θ 0)]
/-- Unapplied definitional formula for `toroidalMidSurface`. -/
theorem toroidalMidSurface_def (Rb Rs : ℝ) :
    toroidalMidSurface Rb Rs = fun θ ↦ WithLp.toLp 2
      ![(Rb + Rs * Real.cos (θ 0)) * Real.cos (θ 1),
        (Rb + Rs * Real.cos (θ 0)) * Real.sin (θ 1),
        Rs * Real.sin (θ 0)] := by rfl
/-- Entrywise evaluation of `toroidalMidSurface`. -/
@[simp, grind =] theorem toroidalMidSurface_apply (Rb Rs : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    toroidalMidSurface Rb Rs θ i =
      ![(Rb + Rs * Real.cos (θ 0)) * Real.cos (θ 1),
        (Rb + Rs * Real.cos (θ 0)) * Real.sin (θ 1),
        Rs * Real.sin (θ 0)] i := by rfl

/-- Global `C²` smoothness of `toroidalMidSurface Rb Rs`. -/
theorem contDiff_toroidalMidSurface (Rb Rs : ℝ) : ContDiff ℝ 2 (toroidalMidSurface Rb Rs) := by
  rw [contDiff_euclidean]; intro i
  have h0 := contDiff_coord2 0; have h1 := contDiff_coord2 1
  have hrho : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ Rb + Rs * Real.cos (θ 0)) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp h0))
  fin_cases i
  · simpa [toroidalMidSurface_def] using hrho.mul (Real.contDiff_cos.comp h1)
  · simpa [toroidalMidSurface_def] using hrho.mul (Real.contDiff_sin.comp h1)
  · simpa [toroidalMidSurface_def] using contDiff_const.mul (Real.contDiff_sin.comp h0)

private lemma toroidalMidSurface_tangent_zero (Rb Rs : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceTangent (toroidalMidSurface Rb Rs) 0 θ = WithLp.toLp 2
      ![-Rs * Real.sin (θ 0) * Real.cos (θ 1),
        -Rs * Real.sin (θ 0) * Real.sin (θ 1),
        Rs * Real.cos (θ 0)] := by
  have hs0 := hasFDerivAt_sin_coord2 0 θ
  have hrho := ((hasFDerivAt_cos_coord2 0 θ).const_mul Rs).const_add Rb
  have hs1 := hasFDerivAt_sin_coord2 1 θ
  have hc1 := hasFDerivAt_cos_coord2 1 θ
  have hdf :=
    ((contDiff_toroidalMidSurface Rb Rs).contDiffAt (x := θ)).differentiableAt (by norm_num)
  ext i; rw [midSurfaceTangent_def, surfPartial_def, euclidean3_fderiv_coord hdf i]
  fin_cases i
  · have h := (hrho.fun_mul hc1).fderiv
    change fderiv ℝ (fun y ↦ (Rb + Rs * Real.cos (y 0)) * Real.cos (y 1)) θ
      (EuclideanSpace.single 0 1) = -Rs * Real.sin (θ 0) * Real.cos (θ 1)
    rw [congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h]; simp; ring
  · have h := (hrho.fun_mul hs1).fderiv
    change fderiv ℝ (fun y ↦ (Rb + Rs * Real.cos (y 0)) * Real.sin (y 1)) θ
      (EuclideanSpace.single 0 1) = -Rs * Real.sin (θ 0) * Real.sin (θ 1)
    rw [congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h]; simp; ring
  · have h := (hs0.const_mul Rs).fderiv
    simpa [toroidalMidSurface_def] using congr_arg (fun L ↦ L (EuclideanSpace.single 0 1)) h

private lemma toroidalMidSurface_tangent_one (Rb Rs : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceTangent (toroidalMidSurface Rb Rs) 1 θ = WithLp.toLp 2
      ![-(Rb + Rs * Real.cos (θ 0)) * Real.sin (θ 1),
        (Rb + Rs * Real.cos (θ 0)) * Real.cos (θ 1),
        0] := by
  have hs0 := hasFDerivAt_sin_coord2 0 θ
  have hrho := ((hasFDerivAt_cos_coord2 0 θ).const_mul Rs).const_add Rb
  have hs1 := hasFDerivAt_sin_coord2 1 θ
  have hc1 := hasFDerivAt_cos_coord2 1 θ
  have hdf :=
    ((contDiff_toroidalMidSurface Rb Rs).contDiffAt (x := θ)).differentiableAt (by norm_num)
  ext i; rw [midSurfaceTangent_def, surfPartial_def, euclidean3_fderiv_coord hdf i]
  fin_cases i
  · have h := (hrho.fun_mul hc1).fderiv
    change fderiv ℝ (fun y ↦ (Rb + Rs * Real.cos (y 0)) * Real.cos (y 1)) θ
      (EuclideanSpace.single 1 1) = -(Rb + Rs * Real.cos (θ 0)) * Real.sin (θ 1)
    rw [congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h]; simp; ring
  · have h := (hrho.fun_mul hs1).fderiv
    change fderiv ℝ (fun y ↦ (Rb + Rs * Real.cos (y 0)) * Real.sin (y 1)) θ
      (EuclideanSpace.single 1 1) = (Rb + Rs * Real.cos (θ 0)) * Real.cos (θ 1)
    rw [congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h]; simp
  · have h := (hs0.const_mul Rs).fderiv
    simpa [toroidalMidSurface_def] using congr_arg (fun L ↦ L (EuclideanSpace.single 1 1)) h

/-- Global regularity of `toroidalMidSurface Rb Rs` when `0 < Rs < Rb`: everywhere `C²`,
orthogonal metric `diag(R_s², (R_b + R_s cos θ₁)²)`, positive Jacobian
`R_s (R_b + R_s cos θ₁) > 0`, and differentiable unit normal. -/
theorem toroidalMidSurface_regular {Rb Rs : ℝ} (hRs : 0 < Rs) (hRb : Rs < Rb)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ 2 (toroidalMidSurface Rb Rs) θ ∧
      midSurfaceMetric2D (toroidalMidSurface Rb Rs) θ =
        Matrix.diagonal ![Rs ^ 2, (Rb + Rs * Real.cos (θ 0)) ^ 2] ∧
      midSurfaceJacobian (toroidalMidSurface Rb Rs) θ =
        Rs * (Rb + Rs * Real.cos (θ 0)) ∧
      0 < midSurfaceJacobian (toroidalMidSurface Rb Rs) θ ∧
      DifferentiableAt ℝ (midSurfaceNormal (toroidalMidSurface Rb Rs)) θ := by
  have hc2 := contDiff_toroidalMidSurface Rb Rs
  have ha0 := toroidalMidSurface_tangent_zero Rb Rs
  have ha1 := toroidalMidSurface_tangent_one Rb Rs
  have hcos : -1 ≤ Real.cos (θ 0) := Real.neg_one_le_cos (θ 0)
  have hrho : 0 < Rb + Rs * Real.cos (θ 0) := by nlinarith
  have hmet : midSurfaceMetric2D (toroidalMidSurface Rb Rs) θ =
      Matrix.diagonal ![Rs ^ 2, (Rb + Rs * Real.cos (θ 0)) ^ 2] := by
    ext α β; simp only [midSurfaceMetric2D_apply, Matrix.diagonal_apply]
    fin_cases α <;> fin_cases β
    · simp only [inner_fin3_eq, ha0 θ, ↓reduceIte, Fin.zero_eta, Fin.isValue]; simp
      linear_combination (Rs ^ 2 * Real.sin (θ 0) ^ 2) * Real.cos_sq_add_sin_sq (θ 1) +
        Rs ^ 2 * Real.sin_sq_add_cos_sq (θ 0)
    · simp [inner_fin3_eq, ha0 θ, ha1 θ]; ring
    · simp [inner_fin3_eq, ha0 θ, ha1 θ]; ring
    · simp only [inner_fin3_eq, ha1 θ, ↓reduceIte, Fin.mk_one, Fin.isValue]; simp
      linear_combination (Rb + Rs * Real.cos (θ 0)) ^ 2 * Real.sin_sq_add_cos_sq (θ 1)
  have hJ_sq : midSurfaceJacobian (toroidalMidSurface Rb Rs) θ ^ 2 =
      (Rs * (Rb + Rs * Real.cos (θ 0))) ^ 2 := by
    rw [← det_midSurfaceMetric2D, hmet, Matrix.det_diagonal, Fin.prod_univ_two]
    simp; ring
  have hJ_eq : midSurfaceJacobian (toroidalMidSurface Rb Rs) θ =
      Rs * (Rb + Rs * Real.cos (θ 0)) := by
    nlinarith [midSurfaceJacobian_nonneg (toroidalMidSurface Rb Rs) θ, mul_pos hRs hrho]
  have hJ_pos : 0 < midSurfaceJacobian (toroidalMidSurface Rb Rs) θ := by
    rw [hJ_eq]; exact mul_pos hRs hrho
  have ha0_diff := diffAt_midSurfaceTangent_of_contDiffAt_two (hc2.contDiffAt (x := θ)) 0
  have ha1_diff := diffAt_midSurfaceTangent_of_contDiffAt_two (hc2.contDiffAt (x := θ)) 1
  have hn_diff := (differentiableAt_midSurfaceNormal ha0_diff ha1_diff (ne_of_gt hJ_pos)).1
  exact ⟨hc2.contDiffAt, hmet, hJ_eq, hJ_pos, hn_diff⟩

/-- Joint intended-domain benchmark witness covering all four Section 5 shell/plate geometries:
spherical shell (`R̄ = 10`, `h̄ = 0.1`), flat circular plate (`R̄ = 0.075`, `h̄ = 5 × 10⁻⁴`),
slender torus (`R_b = 10`, `R_s = 2`, `h̄ = 0.01`, `256 = 16 × 16` elements, aspect ratio `0.2`),
and thick torus (`R_b = 10`, `R_s = 4`, `h̄ = 0.01`, aspect ratio `0.4`). -/
theorem section5_benchmark_geometries_valid :
    let θ_sphere : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, 0]
    let θ_plate : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.0375, 0]
    let θ_torus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi, 0]
    (0 < midSurfaceJacobian (sphereMidSurface 10) θ_sphere ∧
      midSurfaceJacobian (sphereMidSurface 10) θ_sphere = 100 ∧
      secondFundamentalForm (sphereMidSurface 10) θ_sphere 0 0 = -10) ∧
      (0 < midSurfaceJacobian circularPlateMidSurface θ_plate ∧
        midSurfaceJacobian circularPlateMidSurface θ_plate = 0.0375 ∧
        secondFundamentalForm circularPlateMidSurface θ_plate = 0) ∧
      ((16 : ℕ) * 16 = 256 ∧ (2 : ℝ) / 10 = 0.2 ∧
        (∀ θ, 0 < midSurfaceJacobian (toroidalMidSurface 10 2) θ) ∧
        midSurfaceJacobian (toroidalMidSurface 10 2) θ_torus = 16) ∧
      ((4 : ℝ) / 10 = 0.4 ∧
        (∀ θ, 0 < midSurfaceJacobian (toroidalMidSurface 10 4) θ) ∧
        midSurfaceJacobian (toroidalMidSurface 10 4) θ_torus = 24) := by
  intro θ_sphere θ_plate θ_torus
  have hs := sphereMidSurface_regular (R := 10) (θ := θ_sphere) (by norm_num) (by simp [θ_sphere])
  have hsb := sphereMidSurface_secondFundamentalForm_of_sin_pos (R := 10) (θ := θ_sphere)
    (by norm_num) (by simp [θ_sphere])
  have hp := circularPlateMidSurface_regular (θ := θ_plate) (by norm_num [θ_plate])
  have ht2 := toroidalMidSurface_regular (Rb := 10) (Rs := 2) (by norm_num) (by norm_num)
  have ht4 := toroidalMidSurface_regular (Rb := 10) (Rs := 4) (by norm_num) (by norm_num)
  refine ⟨⟨hs.2.2.2.1, ?_, ?_⟩, ⟨hp.2.2.2.1, hp.2.2.1, hp.2.2.2.2.2⟩,
    ⟨by norm_num, by norm_num, fun θ ↦ (ht2 θ).2.2.2.1, ?_⟩,
    ⟨by norm_num, fun θ ↦ (ht4 θ).2.2.2.1, ?_⟩⟩
  · rw [hs.2.2.1]; simp [θ_sphere]; norm_num
  · rw [hsb]; simp
  · rw [(ht2 θ_torus).2.2.1]; simp [θ_torus]; norm_num
  · rw [(ht4 θ_torus).2.2.1]; simp [θ_torus]; norm_num

end

end Papers.arxiv_2606_30674

end
