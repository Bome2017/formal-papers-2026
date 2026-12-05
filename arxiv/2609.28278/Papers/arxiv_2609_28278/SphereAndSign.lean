module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, "The Naito--Okuda--Ouyang Biconcave
   Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force
   Residues", arXiv:2609.28278, https://arxiv.org/abs/2609.28278. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28278.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Outward Sphere Gauss--Bonnet Check and Original Mean-Curvature Sign Convention

Formalization of the outward sphere sign check (`c₁ = c₂ = -1/R`, Gauss--Bonnet integral `4π`) in
Section 2.1.1 and the mean-curvature sign equivalence (`H_old = -H`) in Section 2.1.3 of Hao Wu,
*The Naito--Okuda--Ouyang Biconcave Red Blood Cell Profile as a Finite-Energy Unbranched Weak
Immersion with Point-Force Residues* (`JCP_rev10b-3-2-2.tex`,
`arXiv:2609.28278`).

## Main declarations

- **Outward sphere check (`c₁ = c₂ = -1/R`, Gauss--Bonnet `4π`)**: `sphereParam`,
  `sphereParam_areaDensity`, `sphereParam_unitNormal`, `sphereParam_shapeMatrix`,
  `sphereParam_curvatures`, `sphereParam_gaussBonnet_integral`.
- **Original sign convention (`\eqref{eq:oldsign}`)**: `twoMeanCurvatureOld`, `meanCurvatureOld`,
  `eulerLagrangeCHOld`, `helfrichIntegrandOld_eq`, `eulerLagrangeCHOld_eq_neg_eulerLagrangeCH`.

## Source correspondence

- Section 2.1.1 (`\label{sec:variation}`, lines 99–114): outward sphere curvature signs
  `c₁ = c₂ = -1/R` and Gauss--Bonnet identity `\eqref{eq:GB}`.
- Section 2.1.3 (lines 154–164): `H_old = -H`, `(2H_old + c₀)² = (2H - c₀)²`, and
  `\eqref{eq:oldsign}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set
open scoped Topology Matrix

/-! ### Definitions for outward sphere and original sign convention -/

/-- Outward-oriented sphere parametrization `(θ, φ) ↦ R (sin θ cos φ, sin θ sin φ, cos θ)`. -/
noncomputable def sphereParam (R : ℝ) (u : Plane2) : Space3 :=
  space3Vec (R * Real.sin (u 0) * Real.cos (u 1))
    (R * Real.sin (u 0) * Real.sin (u 1)) (R * Real.cos (u 0))

/-- Defining equation for `sphereParam`. -/
theorem sphereParam_def (R : ℝ) (u : Plane2) :
    sphereParam R u =
      space3Vec (R * Real.sin (u 0) * Real.cos (u 1))
        (R * Real.sin (u 0) * Real.sin (u 1)) (R * Real.cos (u 0)) := by rfl

/-- Old convention twice mean curvature `2 H_old = -2 H`. -/
noncomputable def twoMeanCurvatureOld (X : Plane2 → Space3) (x : Plane2) : ℝ :=
  -twoMeanCurvature X x

/-- Defining equation for `twoMeanCurvatureOld`. -/
theorem twoMeanCurvatureOld_def (X : Plane2 → Space3) (x : Plane2) :
    twoMeanCurvatureOld X x = -twoMeanCurvature X x := by rfl

/-- Old convention mean curvature `H_old = -H`. -/
noncomputable def meanCurvatureOld (X : Plane2 → Space3) (x : Plane2) : ℝ :=
  -meanCurvature X x

/-- Defining equation for `meanCurvatureOld`. -/
theorem meanCurvatureOld_def (X : Plane2 → Space3) (x : Plane2) :
    meanCurvatureOld X x = -meanCurvature X x := by rfl

/-- Canham--Helfrich shape operator in the original Naito--Okuda--Ouyang sign convention
`Δ_g(2H_old) + (2H_old + c₀)(2H_old² - 2K - c₀ H_old)`. -/
noncomputable def eulerLagrangeCHOld (c₀ : ℝ) (X : Plane2 → Space3) (x : Plane2) : ℝ :=
  immersionLaplaceBeltrami X (twoMeanCurvatureOld X) x +
    (twoMeanCurvatureOld X x + c₀) *
      (2 * meanCurvatureOld X x ^ 2 - 2 * gaussCurvature X x - c₀ * meanCurvatureOld X x)

/-- Defining equation for `eulerLagrangeCHOld`. -/
theorem eulerLagrangeCHOld_def (c₀ : ℝ) (X : Plane2 → Space3) (x : Plane2) :
    eulerLagrangeCHOld c₀ X x =
      immersionLaplaceBeltrami X (twoMeanCurvatureOld X) x +
        (twoMeanCurvatureOld X x + c₀) *
          (2 * meanCurvatureOld X x ^ 2 - 2 * gaussCurvature X x -
            c₀ * meanCurvatureOld X x) := by rfl

/-! ### Outward sphere check (`c₁ = c₂ = -1/R`, Gauss--Bonnet `4π`) -/

private noncomputable def planeProj (c : Fin 2) : Plane2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) c).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma planeProj_apply (c : Fin 2) (u : Plane2) : planeProj c u = u c := by rfl

private lemma space3_inner_eq_aux (u v : Space3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

private lemma space3_norm_sq_aux (u : Space3) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, space3_inner_eq_aux]
  ring

private lemma hasFDerivAt_sphereParam (R : ℝ) (u : Plane2) :
    HasFDerivAt (sphereParam R)
      ((planeProj 0).smulRight
          (space3Vec (R * Real.cos (u 0) * Real.cos (u 1))
            (R * Real.cos (u 0) * Real.sin (u 1)) (-R * Real.sin (u 0))) +
        (planeProj 1).smulRight
          (space3Vec (-R * Real.sin (u 0) * Real.sin (u 1))
            (R * Real.sin (u 0) * Real.cos (u 1)) 0)) u := by
  have hcoord : ∀ c : Fin 2, HasFDerivAt (fun v : Plane2 ↦ v c) (planeProj c) u := fun c ↦
    (planeProj c).hasFDerivAt
  have h0 : HasFDerivAt (fun v : Plane2 ↦ R * Real.sin (v 0) * Real.cos (v 1))
      ((R * Real.cos (u 0) * Real.cos (u 1)) • planeProj 0 +
        (-R * Real.sin (u 0) * Real.sin (u 1)) • planeProj 1) u := by
    have ha := ((Real.hasDerivAt_sin (u 0)).comp_hasFDerivAt u (hcoord 0)).const_mul R
    have hb := (Real.hasDerivAt_cos (u 1)).comp_hasFDerivAt u (hcoord 1)
    exact (ha.mul hb).congr_fderiv (by ext v; simp [planeProj_apply]; ring)
  have h1 : HasFDerivAt (fun v : Plane2 ↦ R * Real.sin (v 0) * Real.sin (v 1))
      ((R * Real.cos (u 0) * Real.sin (u 1)) • planeProj 0 +
        (R * Real.sin (u 0) * Real.cos (u 1)) • planeProj 1) u := by
    have ha := ((Real.hasDerivAt_sin (u 0)).comp_hasFDerivAt u (hcoord 0)).const_mul R
    have hb := (Real.hasDerivAt_sin (u 1)).comp_hasFDerivAt u (hcoord 1)
    exact (ha.mul hb).congr_fderiv (by ext v; simp [planeProj_apply]; ring)
  have h2 : HasFDerivAt (fun v : Plane2 ↦ R * Real.cos (v 0))
      ((-R * Real.sin (u 0)) • planeProj 0 + (0 : ℝ) • planeProj 1) u := by
    have ha := ((Real.hasDerivAt_cos (u 0)).comp_hasFDerivAt u (hcoord 0)).const_mul R
    exact ha.congr_fderiv (by ext v; simp [planeProj_apply]; ring)
  have hfun : sphereParam R = fun v : Plane2 ↦
      (R * Real.sin (v 0) * Real.cos (v 1)) • space3Vec 1 0 0 +
        (R * Real.sin (v 0) * Real.sin (v 1)) • space3Vec 0 1 0 +
        (R * Real.cos (v 0)) • space3Vec 0 0 1 := by
    ext v i; fin_cases i <;> simp [sphereParam_def]
  rw [hfun]
  exact (((h0.smul_const (space3Vec 1 0 0)).add (h1.smul_const (space3Vec 0 1 0))).add
    (h2.smul_const (space3Vec 0 0 1))).congr_fderiv (by
      ext v i; fin_cases i <;> simp [planeProj_apply] <;> ring)

private lemma sphereParam_partial_zero (R : ℝ) (u : Plane2) :
    fderiv ℝ (sphereParam R) u (planeBasisVec 0) =
      space3Vec (R * Real.cos (u 0) * Real.cos (u 1))
        (R * Real.cos (u 0) * Real.sin (u 1)) (-R * Real.sin (u 0)) := by
  have happ := congrArg (fun L : Plane2 →L[ℝ] Space3 ↦ L (planeBasisVec 0))
    (hasFDerivAt_sphereParam R u).fderiv
  simpa [planeProj_apply] using happ

private lemma sphereParam_partial_one (R : ℝ) (u : Plane2) :
    fderiv ℝ (sphereParam R) u (planeBasisVec 1) =
      space3Vec (-R * Real.sin (u 0) * Real.sin (u 1))
        (R * Real.sin (u 0) * Real.cos (u 1)) 0 := by
  have happ := congrArg (fun L : Plane2 →L[ℝ] Space3 ↦ L (planeBasisVec 1))
    (hasFDerivAt_sphereParam R u).fderiv
  simpa [planeProj_apply] using happ

/-- Area density of the outward sphere parametrization equals `R² sin θ` when `sin θ ≥ 0`. -/
theorem sphereParam_areaDensity (R : ℝ) {u : Plane2}
    (hsin : 0 ≤ Real.sin (u 0)) :
    areaDensity (sphereParam R) u = R ^ 2 * Real.sin (u 0) := by
  rw [areaDensity_def, sphereParam_partial_zero, sphereParam_partial_one]
  have hcr : space3Cross
      (space3Vec (R * Real.cos (u 0) * Real.cos (u 1))
        (R * Real.cos (u 0) * Real.sin (u 1)) (-R * Real.sin (u 0)))
      (space3Vec (-R * Real.sin (u 0) * Real.sin (u 1))
        (R * Real.sin (u 0) * Real.cos (u 1)) 0) =
      (R ^ 2 * Real.sin (u 0)) •
        space3Vec (Real.sin (u 0) * Real.cos (u 1))
          (Real.sin (u 0) * Real.sin (u 1)) (Real.cos (u 0)) := by
    ext i
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl <;>
      simp only [space3Cross_apply_zero, space3Cross_apply_one, space3Cross_apply_two,
        space3Vec_apply_zero, space3Vec_apply_one, space3Vec_apply_two,
        PiLp.smul_apply, smul_eq_mul]
    · ring
    · ring
    · have hsc' : Real.sin (u 1) ^ 2 = 1 - Real.cos (u 1) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (u 1)]
      have hsc_mul : R * Real.cos (u 0) * Real.sin (u 1) * (-R * Real.sin (u 0) * Real.sin (u 1)) =
          -R ^ 2 * Real.sin (u 0) * Real.cos (u 0) * (1 - Real.cos (u 1) ^ 2) := by
        rw [← hsc']
        ring
      rw [hsc_mul]
      ring
  rw [hcr, norm_smul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg R) hsin)]
  have hsq : ‖space3Vec (Real.sin (u 0) * Real.cos (u 1))
      (Real.sin (u 0) * Real.sin (u 1)) (Real.cos (u 0))‖ ^ 2 = 1 := by
    rw [space3_norm_sq_aux]
    simp only [space3Vec_apply_zero, space3Vec_apply_one, space3Vec_apply_two]
    have h1 := Real.sin_sq_add_cos_sq (u 1)
    have h0 := Real.sin_sq_add_cos_sq (u 0)
    linear_combination Real.sin (u 0) ^ 2 * h1 + h0
  have hunit : ‖space3Vec (Real.sin (u 0) * Real.cos (u 1))
      (Real.sin (u 0) * Real.sin (u 1)) (Real.cos (u 0))‖ = 1 := by
    nlinarith [norm_nonneg (space3Vec (Real.sin (u 0) * Real.cos (u 1))
      (Real.sin (u 0) * Real.sin (u 1)) (Real.cos (u 0)))]
  rw [hunit, mul_one]

/-- Outward unit normal of `sphereParam R` for `R > 0`, `sin θ > 0`: `n = R⁻¹ • X`. -/
theorem sphereParam_unitNormal {R : ℝ} (hR : 0 < R) {u : Plane2} (hsin : 0 < Real.sin (u 0)) :
    unitNormal (sphereParam R) u = R⁻¹ • sphereParam R u := by
  rw [unitNormal_def, sphereParam_areaDensity R hsin.le, sphereParam_partial_zero,
    sphereParam_partial_one]
  ext i
  have hcs0 : Real.sin (u 0) ^ 2 = 1 - Real.cos (u 0) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (u 0)]
  have hcs1 : Real.sin (u 1) ^ 2 = 1 - Real.cos (u 1) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (u 1)]
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl <;>
    simp only [space3Cross_apply_zero, space3Cross_apply_one, space3Cross_apply_two,
      space3Vec_apply_zero, space3Vec_apply_one, space3Vec_apply_two, sphereParam_def,
      PiLp.smul_apply, smul_eq_mul] <;>
    field_simp [hR.ne', hsin.ne'] <;>
    ((try rw [hcs0]); (try rw [hcs1]); ring)

/-- Shape operator of the outward-oriented sphere of radius `R > 0` equals `(-1 / R) • 1`
(`c₁ = c₂ = -1 / R`). -/
theorem sphereParam_shapeMatrix {R : ℝ} (hR : 0 < R) {u : Plane2}
    (hsin : 0 < Real.sin (u 0)) :
    shapeMatrix (sphereParam R) u = (-1 / R) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hfin : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have hg : immersionMetric (sphereParam R) u =
      Matrix.diagonal ![R ^ 2, R ^ 2 * Real.sin (u 0) ^ 2] := by
    ext i j
    rw [immersionMetric_apply]
    rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl
    · rw [sphereParam_partial_zero, space3_inner_eq_aux]
      simp only [space3Vec_apply_zero, space3Vec_apply_one, space3Vec_apply_two,
        Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      have h1 := Real.sin_sq_add_cos_sq (u 1)
      have h0 := Real.sin_sq_add_cos_sq (u 0)
      linear_combination R ^ 2 * Real.cos (u 0) ^ 2 * h1 + R ^ 2 * h0
    · rw [sphereParam_partial_zero, sphereParam_partial_one, space3_inner_eq_aux]
      simp only [space3Vec_apply_zero, space3Vec_apply_one, space3Vec_apply_two,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
      ring
    · rw [sphereParam_partial_one, sphereParam_partial_zero, space3_inner_eq_aux]
      simp only [space3Vec_apply_zero, space3Vec_apply_one, space3Vec_apply_two,
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
      ring
    · rw [sphereParam_partial_one, space3_inner_eq_aux]
      simp only [space3Vec_apply_zero, space3Vec_apply_one, space3Vec_apply_two,
        Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h1 := Real.sin_sq_add_cos_sq (u 1)
      linear_combination R ^ 2 * Real.sin (u 0) ^ 2 * h1
  have h2nd : ∀ i j : Fin 2,
      secondFundMatrix (sphereParam R) u i j =
        if i = j then (if i = 0 then -R else -R * Real.sin (u 0) ^ 2) else 0 := by
    have hcoord : ∀ c : Fin 2, HasFDerivAt (fun v : Plane2 ↦ v c) (planeProj c) u := fun c ↦
      (planeProj c).hasFDerivAt
    have hd_vec : ∀ {a b c : Plane2 → ℝ} {a' b' c' : Plane2 →L[ℝ] ℝ},
        HasFDerivAt a a' u → HasFDerivAt b b' u → HasFDerivAt c c' u →
        ∀ k : Fin 2, fderiv ℝ (fun y ↦ space3Vec (a y) (b y) (c y)) u (planeBasisVec k) =
          space3Vec (a' (planeBasisVec k)) (b' (planeBasisVec k)) (c' (planeBasisVec k)) := by
      intro a b c a' b' c' ha hb hc k
      have hfun : (fun y ↦ space3Vec (a y) (b y) (c y)) =
          ((fun y ↦ a y • space3Vec 1 0 0) + fun y ↦ b y • space3Vec 0 1 0) +
            fun y ↦ c y • space3Vec 0 0 1 := by
        ext y idx; fin_cases idx <;> simp
      have hd := ((ha.smul_const (space3Vec 1 0 0)).add (hb.smul_const (space3Vec 0 1 0))).add
        (hc.smul_const (space3Vec 0 0 1))
      rw [hfun, hd.fderiv]
      ext idx
      fin_cases idx <;> simp
    have h0fun : (fun y ↦ fderiv ℝ (sphereParam R) y (planeBasisVec 0)) =
        fun y ↦ space3Vec (R * Real.cos (y 0) * Real.cos (y 1))
          (R * Real.cos (y 0) * Real.sin (y 1)) (-R * Real.sin (y 0)) :=
      funext (sphereParam_partial_zero R)
    have h1fun : (fun y ↦ fderiv ℝ (sphereParam R) y (planeBasisVec 1)) =
        fun y ↦ space3Vec (-R * Real.sin (y 0) * Real.sin (y 1))
          (R * Real.sin (y 0) * Real.cos (y 1)) 0 :=
      funext (sphereParam_partial_one R)
    have ha0 : HasFDerivAt (fun y : Plane2 ↦ R * Real.cos (y 0) * Real.cos (y 1))
        ((-R * Real.sin (u 0) * Real.cos (u 1)) • planeProj 0 +
          (-R * Real.cos (u 0) * Real.sin (u 1)) • planeProj 1) u := by
      have ha := ((Real.hasDerivAt_cos (u 0)).comp_hasFDerivAt u (hcoord 0)).const_mul R
      have hb := (Real.hasDerivAt_cos (u 1)).comp_hasFDerivAt u (hcoord 1)
      exact (ha.mul hb).congr_fderiv (by ext v; simp [planeProj_apply]; ring)
    have hb0 : HasFDerivAt (fun y : Plane2 ↦ R * Real.cos (y 0) * Real.sin (y 1))
        ((-R * Real.sin (u 0) * Real.sin (u 1)) • planeProj 0 +
          (R * Real.cos (u 0) * Real.cos (u 1)) • planeProj 1) u := by
      have ha := ((Real.hasDerivAt_cos (u 0)).comp_hasFDerivAt u (hcoord 0)).const_mul R
      have hb := (Real.hasDerivAt_sin (u 1)).comp_hasFDerivAt u (hcoord 1)
      exact (ha.mul hb).congr_fderiv (by ext v; simp [planeProj_apply]; ring)
    have hc0 : HasFDerivAt (fun y : Plane2 ↦ -R * Real.sin (y 0))
        ((-R * Real.cos (u 0)) • planeProj 0) u := by
      have ha := ((Real.hasDerivAt_sin (u 0)).comp_hasFDerivAt u (hcoord 0)).const_mul (-R)
      exact ha.congr_fderiv (by ext v; simp [planeProj_apply]; ring)
    have ha1 : HasFDerivAt (fun y : Plane2 ↦ -R * Real.sin (y 0) * Real.sin (y 1))
        ((-R * Real.cos (u 0) * Real.sin (u 1)) • planeProj 0 +
          (-R * Real.sin (u 0) * Real.cos (u 1)) • planeProj 1) u := by
      have ha := ((Real.hasDerivAt_sin (u 0)).comp_hasFDerivAt u (hcoord 0)).const_mul (-R)
      have hb := (Real.hasDerivAt_sin (u 1)).comp_hasFDerivAt u (hcoord 1)
      exact (ha.mul hb).congr_fderiv (by ext v; simp [planeProj_apply]; ring)
    have hb1 : HasFDerivAt (fun y : Plane2 ↦ R * Real.sin (y 0) * Real.cos (y 1))
        ((R * Real.cos (u 0) * Real.cos (u 1)) • planeProj 0 +
          (-R * Real.sin (u 0) * Real.sin (u 1)) • planeProj 1) u := by
      have ha := ((Real.hasDerivAt_sin (u 0)).comp_hasFDerivAt u (hcoord 0)).const_mul R
      have hb := (Real.hasDerivAt_cos (u 1)).comp_hasFDerivAt u (hcoord 1)
      exact (ha.mul hb).congr_fderiv (by ext v; simp [planeProj_apply]; ring)
    have hc1 : HasFDerivAt (fun _ : Plane2 ↦ (0 : ℝ)) 0 u := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u
    intro i j
    rw [secondFundMatrix_apply, sphereParam_unitNormal hR hsin]
    have hcs0 : Real.sin (u 0) ^ 2 = 1 - Real.cos (u 0) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (u 0)]
    have hcs1 : Real.sin (u 1) ^ 2 = 1 - Real.cos (u 1) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (u 1)]
    rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl
    · rw [h0fun, hd_vec ha0 hb0 hc0 0]
      simp [planeProj_apply, space3_inner_eq_aux, sphereParam_def]
      field_simp [hR.ne']
      rw [hcs0, hcs1]; ring
    · rw [h1fun, hd_vec ha1 hb1 hc1 0]
      simp [planeProj_apply, space3_inner_eq_aux, sphereParam_def]
      ring
    · rw [h0fun, hd_vec ha0 hb0 hc0 1]
      simp [planeProj_apply, space3_inner_eq_aux, sphereParam_def]
      ring
    · rw [h1fun, hd_vec ha1 hb1 hc1 1]
      simp [planeProj_apply, space3_inner_eq_aux, sphereParam_def]
      field_simp [hR.ne']
      rw [hcs1]; ring
  have h2nd_mat : secondFundMatrix (sphereParam R) u =
      Matrix.diagonal ![-R, -R * Real.sin (u 0) ^ 2] := by
    ext i j
    rw [h2nd i j]
    rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl <;> simp
  have hg_inv : (immersionMetric (sphereParam R) u)⁻¹ =
      Matrix.diagonal ![(R ^ 2)⁻¹, (R ^ 2 * Real.sin (u 0) ^ 2)⁻¹] := by
    rw [hg]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl <;>
      simp <;>
      field_simp [hR.ne', hsin.ne']
  rw [shapeMatrix_def, hg_inv, h2nd_mat, Matrix.diagonal_mul_diagonal]
  ext i j
  rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl <;>
    simp [smul_eq_mul] <;> field_simp [hR.ne', hsin.ne']

/-- Outward sphere has `2H = -2 / R` and `K = 1 / R²` (`c₁ = c₂ = -1 / R`). -/
theorem sphereParam_curvatures {R : ℝ} (hR : 0 < R) {u : Plane2} (hsin : 0 < Real.sin (u 0)) :
    twoMeanCurvature (sphereParam R) u = -2 / R ∧ gaussCurvature (sphereParam R) u = 1 / R ^ 2 := by
  have hs := sphereParam_shapeMatrix hR hsin
  refine ⟨?_, ?_⟩
  · rw [twoMeanCurvature_def, hs, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    ring
  · rw [gaussCurvature_def, hs, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    ring

/-- Smooth Gauss--Bonnet integral on the outward sphere `\eqref{eq:GB}`:
`∫_{(0,π)×(0,2π)} K dA = 4π` (equal to `2π χ(S²)` with `χ(S²) = 2`). -/
theorem sphereParam_gaussBonnet_integral {R : ℝ} (hR : 0 < R) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      gaussCurvature (sphereParam R) ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![θ, φ]) *
        areaDensity (sphereParam R) ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![θ, φ]) =
      4 * Real.pi := by
  have hint_in : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        gaussCurvature (sphereParam R) ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![θ, φ]) *
          areaDensity (sphereParam R) ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![θ, φ])) =
      2 * Real.pi * Real.sin θ := by
    intro θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hconst : ∀ φ : ℝ,
        gaussCurvature (sphereParam R) ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![θ, φ]) *
          areaDensity (sphereParam R) ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![θ, φ]) =
        Real.sin θ := by
      intro φ
      have hu0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![θ, φ] : Plane2) 0 = θ := rfl
      have hK := (sphereParam_curvatures hR (u := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![θ, φ])
        (by simpa [hu0] using hsin)).2
      have hA := sphereParam_areaDensity R (u := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![θ, φ])
        (by simpa [hu0] using hsin.le)
      rw [hK, hA, hu0]
      field_simp [hR.ne']
    simp_rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hfun_eq : EqOn (fun θ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
      gaussCurvature (sphereParam R) ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![θ, φ]) *
        areaDensity (sphereParam R) ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![θ, φ]))
      (fun θ ↦ 2 * Real.pi * Real.sin θ) (uIoo 0 Real.pi) := by
    rw [uIoo_of_le Real.pi_pos.le]
    exact hint_in
  rw [intervalIntegral.integral_congr_uIoo hfun_eq, intervalIntegral.integral_const_mul,
    integral_sin]
  norm_num
  ring

/-! ### Consistency of the original sign convention (`\eqref{eq:oldsign}`) -/

/-- The old-convention energy integrand `(2 H_old + c₀)²` equals `(2H - c₀)²` (line 159). -/
theorem helfrichIntegrandOld_eq (c₀ : ℝ) (X : Plane2 → Space3) (x : Plane2) :
    (twoMeanCurvatureOld X x + c₀) ^ 2 = (twoMeanCurvature X x - c₀) ^ 2 := by
  rw [twoMeanCurvatureOld_def]
  ring

/-- Consistency of the original Naito--Okuda--Ouyang shape equation `\eqref{eq:oldsign}`:
`eulerLagrangeCHOld c₀ X x = -eulerLagrangeCH c₀ X x`. -/
theorem eulerLagrangeCHOld_eq_neg_eulerLagrangeCH (c₀ : ℝ) (X : Plane2 → Space3) (x : Plane2) :
    eulerLagrangeCHOld c₀ X x = -eulerLagrangeCH c₀ X x := by
  rw [eulerLagrangeCHOld_def, eulerLagrangeCH_def, twoMeanCurvatureOld_def, meanCurvatureOld_def]
  have hlap : immersionLaplaceBeltrami X (fun y ↦ -twoMeanCurvature X y) x =
      -immersionLaplaceBeltrami X (twoMeanCurvature X) x := by
    rw [immersionLaplaceBeltrami_def, immersionLaplaceBeltrami_def]
    have hterm : ∀ i : Fin 2,
        (fun y ↦ areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
          fderiv ℝ (fun z ↦ -twoMeanCurvature X z) y (planeBasisVec j)) =
        -(fun y ↦ areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
          fderiv ℝ (twoMeanCurvature X) y (planeBasisVec j)) := by
      intro i
      ext y
      have hfneg : (fun z ↦ -twoMeanCurvature X z) = -(twoMeanCurvature X) := rfl
      rw [hfneg, fderiv_neg]
      simp
      ring
    have hsum : ∑ i : Fin 2, fderiv ℝ (fun y ↦ areaDensity X y *
        ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
          fderiv ℝ (fun z ↦ -twoMeanCurvature X z) y (planeBasisVec j)) x (planeBasisVec i) =
        -(∑ i : Fin 2, fderiv ℝ (fun y ↦ areaDensity X y *
          ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
            fderiv ℝ (twoMeanCurvature X) y (planeBasisVec j)) x (planeBasisVec i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hterm i, fderiv_neg]
      simp
    rw [hsum, mul_neg]
  have hfun_old : (fun y ↦ -twoMeanCurvature X y) = twoMeanCurvatureOld X :=
    funext fun y ↦ (twoMeanCurvatureOld_def X y).symm
  rw [← hfun_old, hlap]
  ring

end Papers.arxiv_2609_28278
