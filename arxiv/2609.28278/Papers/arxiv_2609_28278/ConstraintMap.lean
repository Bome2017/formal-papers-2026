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

public import Papers.arxiv_2609_28278.AdditiveFirstVariation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Three-Parameter Area/Volume Constraint Map and Parametric Differentiability

Three-parameter additive variation family `X_{t, a, b} = X + t V₀ + a V₁ + b V₂`, the nonlinear
area and oriented-volume constraint map `\mathcal{C}(t, a, b)`, the constraint Jacobian matrix `M`
(`\eqref{eq:constraintmatrix}`), uniform nondegeneracy bounds, strict differentiability of
`\mathcal{C}` at `(0, (0, 0))`, and punctured-domain Fréchet differentiability of the
Canham--Helfrich bending energy in `(a, b)` for Hao Wu, *The Naito--Okuda--Ouyang Biconcave Red
Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force Residues*
(`JCP_rev10b-3-2-2.tex`, `arXiv:2609.28278`).

## Main declarations

- **Three-parameter family, constraint map, and constraint Jacobian**: `threeParamVariation`,
  `areaVolumeConstraintMap`, `constraintMatrix`.
- **Uniform immersion nondegeneracy**: `exists_pos_delta_threeParamVariation`.
- **Differentiability of constraints and punctured bending energy**:
  `hasStrictFDerivAt_areaVolumeConstraintMap`, `hasFDerivAt_helfrichEnergy_twoParam_punc`.

## Source correspondence

- Section 2.5.3 (`\label{lem:constraintbump}`, `\eqref{eq:constraintmatrix}`, lines 318–355):
  `threeParamVariation`, `areaVolumeConstraintMap`, `constraintMatrix`,
  `hasStrictFDerivAt_areaVolumeConstraintMap`, and `hasFDerivAt_helfrichEnergy_twoParam_punc`.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### Three-parameter family, area/volume constraint map, and constraint matrix -/

/-- Three-parameter additive variation family `X_{t, a, b} = X + t V₀ + a V₁ + b V₂`. -/
noncomputable def threeParamVariation (X V₀ V₁ V₂ : Plane2 → Space3) (t a b : ℝ)
    (x : Plane2) : Space3 :=
  X x + t • V₀ x + a • V₁ x + b • V₂ x

/-- Defining equation for `threeParamVariation`. -/
theorem threeParamVariation_def (X V₀ V₁ V₂ : Plane2 → Space3) (t a b : ℝ) (x : Plane2) :
    threeParamVariation X V₀ V₁ V₂ t a b x = X x + t • V₀ x + a • V₁ x + b • V₂ x := by rfl

@[simp]
theorem threeParamVariation_zero (X V₀ V₁ V₂ : Plane2 → Space3) :
    threeParamVariation X V₀ V₁ V₂ 0 0 0 = X := by
  ext x i
  simp [threeParamVariation_def]

/-- Nonlinear area and oriented-volume constraint map
`C(t, (a, b)) = (A[X_{t, a, b}] - A[X], Vol[X_{t, a, b}] - Vol[X])`. -/
noncomputable def areaVolumeConstraintMap (S : Set Plane2) (X V₀ V₁ V₂ : Plane2 → Space3)
    (p : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  let Xp := threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2
  (surfaceArea S Xp - surfaceArea S X, orientedVolume S Xp - orientedVolume S X)

/-- Defining equation for `areaVolumeConstraintMap`. -/
theorem areaVolumeConstraintMap_def (S : Set Plane2) (X V₀ V₁ V₂ : Plane2 → Space3)
    (p : ℝ × (ℝ × ℝ)) :
    areaVolumeConstraintMap S X V₀ V₁ V₂ p =
      (surfaceArea S (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) - surfaceArea S X,
        orientedVolume S (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) -
          orientedVolume S X) := by
  rfl

@[simp]
theorem areaVolumeConstraintMap_zero (S : Set Plane2) (X V₀ V₁ V₂ : Plane2 → Space3) :
    areaVolumeConstraintMap S X V₀ V₁ V₂ (0, (0, 0)) = (0, 0) := by
  simp [areaVolumeConstraintMap_def]

/-- Two-by-two first-variation constraint Jacobian matrix `M` (`\eqref{eq:constraintmatrix}`,
line 321): row `0` is `(-2 ∫_U H β₁ dA, -2 ∫_U H β₂ dA)` and row `1` is
`(∫_U β₁ dA, ∫_U β₂ dA)` with `βᵢ = ⟨Vᵢ, n⟩`. -/
noncomputable def constraintMatrix (U : Set Plane2) (X V₁ V₂ : Plane2 → Space3) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-2 * ∫ x in U, meanCurvature X x * inner ℝ (V₁ x) (unitNormal X x) * areaDensity X x,
      -2 * ∫ x in U, meanCurvature X x * inner ℝ (V₂ x) (unitNormal X x) * areaDensity X x],
    ![∫ x in U, inner ℝ (V₁ x) (unitNormal X x) * areaDensity X x,
      ∫ x in U, inner ℝ (V₂ x) (unitNormal X x) * areaDensity X x]]

/-- Defining equation for `constraintMatrix`. -/
theorem constraintMatrix_def (U : Set Plane2) (X V₁ V₂ : Plane2 → Space3) :
    constraintMatrix U X V₁ V₂ =
      ![![-2 * ∫ x in U, meanCurvature X x * inner ℝ (V₁ x) (unitNormal X x) * areaDensity X x,
          -2 * ∫ x in U, meanCurvature X x * inner ℝ (V₂ x) (unitNormal X x) * areaDensity X x],
        ![∫ x in U, inner ℝ (V₁ x) (unitNormal X x) * areaDensity X x,
          ∫ x in U, inner ℝ (V₂ x) (unitNormal X x) * areaDensity X x]] := by
  rfl

/-! ### Private 2-jet calculus and parametric set-integral differentiation -/

private abbrev CJ1 := Fin 2 → Space3
private abbrev CJ2 := CJ1 × (Fin 2 → Fin 2 → Space3)

private noncomputable def cjProj (i : Fin 2) : CJ1 →L[ℝ] Space3 :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3) i

private noncomputable def cjCoordProj (i : Fin 2) (c : Fin 3) : CJ1 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).comp (cjProj i)

private noncomputable def cjCross (u : CJ1) : Space3 :=
  space3Cross (u 0) (u 1)

private noncomputable def cjArea (u : CJ1) : ℝ :=
  Real.sqrt (inner ℝ (cjCross u) (cjCross u))

private noncomputable def cjNormal (u : CJ1) : Space3 :=
  (cjArea u)⁻¹ • cjCross u

private noncomputable def cjCoeff (u : CJ1) (i j : Fin 2) : Space3 :=
  let s : ℝ := match i, j with
    | 0, 0 => inner ℝ (u 1) (u 1)
    | 0, 1 => -inner ℝ (u 0) (u 1)
    | 1, 0 => -inner ℝ (u 1) (u 0)
    | 1, 1 => inner ℝ (u 0) (u 0)
  (((cjArea u) ^ 2)⁻¹ * s) • cjNormal u

private noncomputable def cjetTwoH (p : CJ2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, inner ℝ (cjCoeff p.1 i j) (p.2 j i)

private noncomputable def cjetHelfrich (c₀ : ℝ) (p : CJ2) : ℝ :=
  (cjetTwoH p - c₀) ^ 2 * cjArea p.1

private noncomputable def cimmJet (X : Plane2 → Space3) (x : Plane2) : CJ2 :=
  (fun i ↦ fderiv ℝ X x (planeBasisVec i),
    fun i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x (planeBasisVec i))

private lemma cjArea_eq_norm (u : CJ1) : cjArea u = ‖cjCross u‖ := by
  rw [cjArea, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma cjCross_eq (u : CJ1) :
    cjCross u =
      (cjCoordProj 0 1 u * cjCoordProj 1 2 u - cjCoordProj 0 2 u * cjCoordProj 1 1 u) •
        space3Vec 1 0 0 +
      (cjCoordProj 0 2 u * cjCoordProj 1 0 u - cjCoordProj 0 0 u * cjCoordProj 1 2 u) •
        space3Vec 0 1 0 +
      (cjCoordProj 0 0 u * cjCoordProj 1 1 u - cjCoordProj 0 1 u * cjCoordProj 1 0 u) •
        space3Vec 0 0 1 := by
  ext c
  fin_cases c <;> simp [cjCross, cjCoordProj, cjProj, space3Cross_def]

private lemma contDiff_cjCross : ContDiff ℝ 2 cjCross := by
  have hfun : cjCross = fun u ↦
      (cjCoordProj 0 1 u * cjCoordProj 1 2 u - cjCoordProj 0 2 u * cjCoordProj 1 1 u) •
        space3Vec 1 0 0 +
      (cjCoordProj 0 2 u * cjCoordProj 1 0 u - cjCoordProj 0 0 u * cjCoordProj 1 2 u) •
        space3Vec 0 1 0 +
      (cjCoordProj 0 0 u * cjCoordProj 1 1 u - cjCoordProj 0 1 u * cjCoordProj 1 0 u) •
        space3Vec 0 0 1 := funext cjCross_eq
  rw [hfun]
  have hc : ∀ i c, ContDiff ℝ 2 (cjCoordProj i c) := fun i c ↦ (cjCoordProj i c).contDiff
  exact ((((hc 0 1).mul (hc 1 2)).sub ((hc 0 2).mul (hc 1 1))).smul contDiff_const |>.add
    ((((hc 0 2).mul (hc 1 0)).sub ((hc 0 0).mul (hc 1 2))).smul contDiff_const)).add
    ((((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))).smul contDiff_const)

private lemma contDiffAt_cjArea {u : CJ1} (hu : cjCross u ≠ 0) : ContDiffAt ℝ 2 cjArea u := by
  have hne : inner ℝ (cjCross u) (cjCross u) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  exact (contDiff_cjCross.contDiffAt.inner ℝ contDiff_cjCross.contDiffAt).sqrt hne

private lemma contDiffAt_cjCoeff {u : CJ1} (hu : cjCross u ≠ 0) (i j : Fin 2) :
    ContDiffAt ℝ 2 (fun v ↦ cjCoeff v i j) u := by
  have hρ := contDiffAt_cjArea hu
  have hρ_ne : cjArea u ≠ 0 := by rw [cjArea_eq_norm]; exact norm_ne_zero_iff.mpr hu
  have hn : ContDiffAt ℝ 2 cjNormal u := (hρ.inv hρ_ne).smul contDiff_cjCross.contDiffAt
  have hinv : ContDiffAt ℝ 2 (fun v ↦ ((cjArea v) ^ 2)⁻¹) u :=
    (hρ.pow 2).inv (pow_ne_zero 2 hρ_ne)
  have hp0 : ContDiffAt ℝ 2 (fun v : CJ1 ↦ cjProj 0 v) u := (cjProj 0).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ 2 (fun v : CJ1 ↦ cjProj 1 v) u := (cjProj 1).contDiff.contDiffAt
  fin_cases i <;> fin_cases j <;> dsimp only [cjCoeff]
  · exact (hinv.mul (hp1.inner ℝ hp1)).smul hn
  · exact (hinv.mul (hp0.inner ℝ hp1).neg).smul hn
  · exact (hinv.mul (hp1.inner ℝ hp0).neg).smul hn
  · exact (hinv.mul (hp0.inner ℝ hp0)).smul hn

private lemma contDiffAt_cjetHelfrich (c₀ : ℝ) {p : CJ2} (hp : cjCross p.1 ≠ 0) :
    ContDiffAt ℝ 2 (cjetHelfrich c₀) p := by
  have hfst : ContDiffAt ℝ 2 (fun q : CJ2 ↦ q.1) p :=
    (ContinuousLinearMap.fst ℝ CJ1 (Fin 2 → Fin 2 → Space3)).contDiff.contDiffAt
  have hρ : ContDiffAt ℝ 2 (fun q : CJ2 ↦ cjArea q.1) p := (contDiffAt_cjArea hp).comp p hfst
  have h2H : ContDiffAt ℝ 2 cjetTwoH p := by
    refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_
    have hc := (contDiffAt_cjCoeff hp i j).comp p hfst
    have hs : ContDiffAt ℝ 2 (fun q : CJ2 ↦ q.2 j i) p :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3) i).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → Space3) j).comp
          (ContinuousLinearMap.snd ℝ CJ1 (Fin 2 → Fin 2 → Space3)))).contDiff.contDiffAt
    exact hc.inner ℝ hs
  exact ((h2H.sub contDiffAt_const).pow 2).mul hρ

private lemma cimmJet_area {X : Plane2 → Space3} {x : Plane2} :
    cjArea (cimmJet X x).1 = areaDensity X x := by
  rw [cjArea_eq_norm, cjCross, areaDensity_def]; rfl

private lemma cimmJet_helfrich {c₀ : ℝ} {X : Plane2 → Space3} {x : Plane2} :
    cjetHelfrich c₀ (cimmJet X x) = (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x := by
  have hρ : cjArea (cimmJet X x).1 = areaDensity X x := cimmJet_area
  have hnorm : cjNormal (cimmJet X x).1 = unitNormal X x := by
    rw [cjNormal, hρ, unitNormal_def]; rfl
  have hdet_sq : (immersionMetric X x).det = areaDensity X x ^ 2 :=
    (areaDensity_sq_eq_det X x).symm
  have h2H : twoMeanCurvature X x = cjetTwoH (cimmJet X x) := by
    rw [twoMeanCurvature_def, shapeMatrix_def, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.inv_def,
      Ring.inverse_eq_inv, Matrix.adjugate_fin_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      immersionMetric_apply, secondFundMatrix_apply]
    rw [hdet_sq, cjetTwoH, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [cjCoeff, hρ, hnorm]
    dsimp only [cimmJet]
    simp only [real_inner_smul_left]
  rw [cjetHelfrich, h2H, hρ]

private lemma cimmJet_add {X₁ X₂ : Plane2 → Space3} {x : Plane2}
    (h₁ : ContDiffAt ℝ 2 X₁ x) (h₂ : ContDiffAt ℝ 2 X₂ x) :
    cimmJet (X₁ + X₂) x = cimmJet X₁ x + cimmJet X₂ x := by
  have h₁' : ContDiffAt ℝ 1 (fderiv ℝ X₁) x := h₁.fderiv_right (m := 1) (by norm_num)
  have h₂' : ContDiffAt ℝ 1 (fderiv ℝ X₂) x := h₂.fderiv_right (m := 1) (by norm_num)
  have h₁_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ X₁ y :=
    ((h₁.of_le (m := 1) (by norm_num)).eventually (by norm_num)).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  have h₂_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ X₂ y :=
    ((h₂.of_le (m := 1) (by norm_num)).eventually (by norm_num)).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  ext1
  · funext i
    simp only [cimmJet, Prod.fst_add, Pi.add_apply]
    rw [(h₁_ev.self_of_nhds.hasFDerivAt.add h₂_ev.self_of_nhds.hasFDerivAt).fderiv]
    simp
  · funext i j
    simp only [cimmJet, Prod.snd_add, Pi.add_apply]
    have hev : (fun y ↦ fderiv ℝ (X₁ + X₂) y (planeBasisVec j)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ X₁ y (planeBasisVec j) + fderiv ℝ X₂ y (planeBasisVec j) := by
      filter_upwards [h₁_ev, h₂_ev] with y hy₁ hy₂
      rw [(hy₁.hasFDerivAt.add hy₂.hasFDerivAt).fderiv]
      simp
    rw [hev.fderiv_eq]
    have hd₁ : DifferentiableAt ℝ (fun y ↦ fderiv ℝ X₁ y (planeBasisVec j)) x :=
      (h₁'.clm_apply contDiffAt_const).differentiableAt one_ne_zero
    have hd₂ : DifferentiableAt ℝ (fun y ↦ fderiv ℝ X₂ y (planeBasisVec j)) x :=
      (h₂'.clm_apply contDiffAt_const).differentiableAt one_ne_zero
    rw [(hd₁.hasFDerivAt.fun_add hd₂.hasFDerivAt).fderiv]
    simp

private lemma cimmJet_smul {X : Plane2 → Space3} {x : Plane2}
    (hX : ContDiffAt ℝ 2 X x) (c : ℝ) :
    cimmJet (c • X) x = c • cimmJet X x := by
  have hX' : ContDiffAt ℝ 1 (fderiv ℝ X) x := hX.fderiv_right (m := 1) (by norm_num)
  have hX_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ X y :=
    ((hX.of_le (m := 1) (by norm_num)).eventually (by norm_num)).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  ext1
  · funext i
    simp only [cimmJet, Prod.smul_fst, Pi.smul_apply]
    rw [(hX_ev.self_of_nhds.hasFDerivAt.const_smul c).fderiv]
    simp
  · funext i j
    simp only [cimmJet, Prod.smul_snd, Pi.smul_apply]
    have hev : (fun y ↦ fderiv ℝ (c • X) y (planeBasisVec j)) =ᶠ[𝓝 x]
        fun y ↦ c • fderiv ℝ X y (planeBasisVec j) := by
      filter_upwards [hX_ev] with y hy
      rw [(hy.hasFDerivAt.const_smul c).fderiv]
      simp
    rw [hev.fderiv_eq]
    have hd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x :=
      (hX'.clm_apply contDiffAt_const).differentiableAt one_ne_zero
    rw [show (fun y ↦ c • fderiv ℝ X y (planeBasisVec j)) =
      c • (fun y ↦ fderiv ℝ X y (planeBasisVec j)) from rfl,
      (hd.hasFDerivAt.const_smul c).fderiv]
    simp

private lemma space3Cross_norm_le_cj (u v : Space3) : ‖space3Cross u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖space3Cross u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    have hinner : ∀ a b : Space3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
      intro a b; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [RCLike.inner_apply, mul_comm]
    have h1 : ‖space3Cross u v‖ ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
          (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hinner]
      simp only [space3Cross_apply_zero, space3Cross_apply_one, space3Cross_apply_two]
      ring
    have hu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hinner]; ring
    have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hinner]; ring
    rw [mul_pow, hu, hv, h1]
    nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg u) (norm_nonneg v))).2

private lemma partial_threeParamVariation {X V₀ V₁ V₂ : Plane2 → Space3} {x : Plane2}
    (hX : DifferentiableAt ℝ X x) (hV₀ : DifferentiableAt ℝ V₀ x)
    (hV₁ : DifferentiableAt ℝ V₁ x) (hV₂ : DifferentiableAt ℝ V₂ x)
    (t a b : ℝ) (i : Fin 2) :
    fderiv ℝ (threeParamVariation X V₀ V₁ V₂ t a b) x (planeBasisVec i) =
      fderiv ℝ X x (planeBasisVec i) + t • fderiv ℝ V₀ x (planeBasisVec i) +
        a • fderiv ℝ V₁ x (planeBasisVec i) + b • fderiv ℝ V₂ x (planeBasisVec i) := by
  have hfun : threeParamVariation X V₀ V₁ V₂ t a b = X + t • V₀ + a • V₁ + b • V₂ := by
    ext y c; simp [threeParamVariation_def]
  rw [hfun,
    (((hX.hasFDerivAt.add (hV₀.hasFDerivAt.const_smul t)).add
      (hV₁.hasFDerivAt.const_smul a)).add (hV₂.hasFDerivAt.const_smul b)).fderiv]
  rfl

/-- Uniform positive lower bound on `areaDensity (threeParamVariation X V₀ V₁ V₂ t a b)` over a
compact subset `K ⊆ U` for small parameter triples `(t, (a, b))`. -/
theorem exists_pos_delta_threeParamVariation {U K : Set Plane2}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {X : Plane2 → Space3} (hX : ContDiffOn ℝ 1 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0)
    {V₀ V₁ V₂ : Plane2 → Space3} (hV₀ : ContDiff ℝ 1 V₀) (hV₁ : ContDiff ℝ 1 V₁)
    (hV₂ : ContDiff ℝ 1 V₂) :
    ∃ δ > 0, ∃ m₀ > 0, ∀ x ∈ K, ∀ p : ℝ × (ℝ × ℝ), ‖p‖ < δ →
      m₀ ≤ areaDensity (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ hxK ↦ False.elim hxK⟩
  have hc_dX : ∀ i : Fin 2, ContinuousOn (fun x ↦ ‖fderiv ℝ X x (planeBasisVec i)‖) U := by
    intro i x hxU
    have h1 := (hX.contDiffAt (hU.mem_nhds hxU)).fderiv_right (m := 0) (by norm_num)
    exact ((h1.continuousAt.clm_apply continuousAt_const).norm).continuousWithinAt
  have hc_dV : ∀ (V : Plane2 → Space3) (_ : ContDiff ℝ 1 V) (i : Fin 2),
      Continuous (fun x ↦ ‖fderiv ℝ V x (planeBasisVec i)‖) := fun V hV i ↦
    ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm
  obtain ⟨CX₀, hCX₀⟩ := (hK.image_of_continuousOn ((hc_dX 0).mono hKU)).bddAbove
  obtain ⟨CX₁, hCX₁⟩ := (hK.image_of_continuousOn ((hc_dX 1).mono hKU)).bddAbove
  obtain ⟨CV₀₀, hCV₀₀⟩ := (hK.image (hc_dV V₀ hV₀ 0)).bddAbove
  obtain ⟨CV₀₁, hCV₀₁⟩ := (hK.image (hc_dV V₀ hV₀ 1)).bddAbove
  obtain ⟨CV₁₀, hCV₁₀⟩ := (hK.image (hc_dV V₁ hV₁ 0)).bddAbove
  obtain ⟨CV₁₁, hCV₁₁⟩ := (hK.image (hc_dV V₁ hV₁ 1)).bddAbove
  obtain ⟨CV₂₀, hCV₂₀⟩ := (hK.image (hc_dV V₂ hV₂ 0)).bddAbove
  obtain ⟨CV₂₁, hCV₂₁⟩ := (hK.image (hc_dV V₂ hV₂ 1)).bddAbove
  set MX : ℝ := max (max CX₀ CX₁) 1
  set MV : ℝ := max (max (max CV₀₀ CV₀₁) (max CV₁₀ CV₁₁)) (max (max CV₂₀ CV₂₁) 1)
  set M₁ : ℝ := max MX MV
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans (le_max_left _ _))
  have hX_bd : ∀ x ∈ K, ∀ i : Fin 2, ‖fderiv ℝ X x (planeBasisVec i)‖ ≤ M₁ := fun x hxK i ↦ by
    have hMX : ‖fderiv ℝ X x (planeBasisVec i)‖ ≤ MX := by
      fin_cases i
      · exact (hCX₀ (mem_image_of_mem _ hxK)).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (hCX₁ (mem_image_of_mem _ hxK)).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact hMX.trans (le_max_left _ _)
  have hV_bd : ∀ x ∈ K, ∀ i : Fin 2,
      ‖fderiv ℝ V₀ x (planeBasisVec i)‖ ≤ M₁ ∧
      ‖fderiv ℝ V₁ x (planeBasisVec i)‖ ≤ M₁ ∧
      ‖fderiv ℝ V₂ x (planeBasisVec i)‖ ≤ M₁ := fun x hxK i ↦ by
    refine ⟨?_, ?_, ?_⟩
    · have h0 : ‖fderiv ℝ V₀ x (planeBasisVec i)‖ ≤ MV := by
        fin_cases i
        · exact (hCV₀₀ (mem_image_of_mem _ hxK)).trans
            (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
        · exact (hCV₀₁ (mem_image_of_mem _ hxK)).trans
            (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
      exact h0.trans (le_max_right _ _)
    · have h1 : ‖fderiv ℝ V₁ x (planeBasisVec i)‖ ≤ MV := by
        fin_cases i
        · exact (hCV₁₀ (mem_image_of_mem _ hxK)).trans
            (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
        · exact (hCV₁₁ (mem_image_of_mem _ hxK)).trans
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
      exact h1.trans (le_max_right _ _)
    · have h2 : ‖fderiv ℝ V₂ x (planeBasisVec i)‖ ≤ MV := by
        fin_cases i
        · exact (hCV₂₀ (mem_image_of_mem _ hxK)).trans
            (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
        · exact (hCV₂₁ (mem_image_of_mem _ hxK)).trans
            (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
      exact h2.trans (le_max_right _ _)
  have hc_ρ : ContinuousOn (areaDensity X) U := by
    intro x hxU
    have hx1 := (hX.contDiffAt (hU.mem_nhds hxU)).fderiv_right (m := 0) (by norm_num)
    have hcr : ContinuousAt (fun y ↦ space3Cross (fderiv ℝ X y (planeBasisVec 0))
        (fderiv ℝ X y (planeBasisVec 1))) x := by
      let proj : Fin 3 → Space3 →L[ℝ] ℝ := fun c ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).comp
          (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
      have hc0 := hx1.continuousAt.clm_apply (continuousAt_const (y := planeBasisVec 0))
      have hc1 := hx1.continuousAt.clm_apply (continuousAt_const (y := planeBasisVec 1))
      have hfn : (fun y ↦ space3Cross (fderiv ℝ X y (planeBasisVec 0))
          (fderiv ℝ X y (planeBasisVec 1))) = fun y ↦
          ((proj 1 (fderiv ℝ X y (planeBasisVec 0)) * proj 2 (fderiv ℝ X y (planeBasisVec 1)) -
            proj 2 (fderiv ℝ X y (planeBasisVec 0)) * proj 1 (fderiv ℝ X y (planeBasisVec 1))) •
              space3Vec 1 0 0 +
          (proj 2 (fderiv ℝ X y (planeBasisVec 0)) * proj 0 (fderiv ℝ X y (planeBasisVec 1)) -
            proj 0 (fderiv ℝ X y (planeBasisVec 0)) * proj 2 (fderiv ℝ X y (planeBasisVec 1))) •
              space3Vec 0 1 0) +
          (proj 0 (fderiv ℝ X y (planeBasisVec 0)) * proj 1 (fderiv ℝ X y (planeBasisVec 1)) -
            proj 1 (fderiv ℝ X y (planeBasisVec 0)) * proj 0 (fderiv ℝ X y (planeBasisVec 1))) •
              space3Vec 0 0 1 := by
        ext y c; fin_cases c <;> simp [proj, space3Cross_def]
      rw [hfn]
      have p0 := fun c ↦ (proj c).continuous.continuousAt.comp hc0
      have p1 := fun c ↦ (proj c).continuous.continuousAt.comp hc1
      exact (((((p0 1).mul (p1 2)).sub ((p0 2).mul (p1 1))).smul continuousAt_const).add
        ((((p0 2).mul (p1 0)).sub ((p0 0).mul (p1 2))).smul continuousAt_const)).add
        ((((p0 0).mul (p1 1)).sub ((p0 1).mul (p1 0))).smul continuousAt_const)
    have hfun : areaDensity X = fun y ↦
        ‖space3Cross (fderiv ℝ X y (planeBasisVec 0)) (fderiv ℝ X y (planeBasisVec 1))‖ :=
      funext fun y ↦ areaDensity_def X y
    rw [hfun]
    exact hcr.norm.continuousWithinAt
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hK.exists_isMinOn hKne (hc_ρ.mono hKU)
  set m : ℝ := areaDensity X x₀
  have hm_pos : 0 < m :=
    lt_of_le_of_ne (by dsimp only [m]; rw [areaDensity_def]; exact norm_nonneg _)
      (hx x₀ (hKU hx₀K)).symm
  set δ : ℝ := min 1 (m / (30 * M₁ ^ 2))
  refine ⟨δ, lt_min zero_lt_one (div_pos hm_pos (by positivity)), m / 2, half_pos hm_pos, ?_⟩
  intro x hxK p hp
  have hm_x : m ≤ areaDensity X x := hx₀min hxK
  have hXd := ((hX.contDiffAt (hU.mem_nhds (hKU hxK))).of_le (by norm_num)).differentiableAt
    one_ne_zero
  have hV₀d := hV₀.differentiable one_ne_zero x
  have hV₁d := hV₁.differentiable one_ne_zero x
  have hV₂d := hV₂.differentiable one_ne_zero x
  let d0 : Space3 :=
    p.1 • fderiv ℝ V₀ x (planeBasisVec 0) + p.2.1 • fderiv ℝ V₁ x (planeBasisVec 0) +
      p.2.2 • fderiv ℝ V₂ x (planeBasisVec 0)
  let d1 : Space3 :=
    p.1 • fderiv ℝ V₀ x (planeBasisVec 1) + p.2.1 • fderiv ℝ V₁ x (planeBasisVec 1) +
      p.2.2 • fderiv ℝ V₂ x (planeBasisVec 1)
  let e0 := fderiv ℝ X x (planeBasisVec 0)
  let e1 := fderiv ℝ X x (planeBasisVec 1)
  have hcr : space3Cross (fderiv ℝ (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x
        (planeBasisVec 0))
      (fderiv ℝ (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x (planeBasisVec 1)) =
      space3Cross e0 e1 + (space3Cross d0 e1 + space3Cross e0 d1 + space3Cross d0 d1) := by
    have h0 : fderiv ℝ (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x (planeBasisVec 0) =
        e0 + d0 := by
      rw [partial_threeParamVariation hXd hV₀d hV₁d hV₂d p.1 p.2.1 p.2.2 0]
      dsimp only [e0, d0]; module
    have h1 : fderiv ℝ (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x (planeBasisVec 1) =
        e1 + d1 := by
      rw [partial_threeParamVariation hXd hV₀d hV₁d hV₂d p.1 p.2.1 p.2.2 1]
      dsimp only [e1, d1]; module
    rw [h0, h1]
    ext c; fin_cases c <;> simp [space3Cross_def] <;> ring
  have hp1 : |p.1| ≤ ‖p‖ := (Real.norm_eq_abs p.1) ▸ norm_fst_le p
  have hp21 : |p.2.1| ≤ ‖p‖ := ((Real.norm_eq_abs p.2.1) ▸ norm_fst_le p.2).trans (norm_snd_le p)
  have hp22 : |p.2.2| ≤ ‖p‖ := ((Real.norm_eq_abs p.2.2) ▸ norm_snd_le p.2).trans (norm_snd_le p)
  have hp_lt : ‖p‖ < δ := hp
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hd_le : ∀ d : Space3, ∀ i : Fin 2,
      d = p.1 • fderiv ℝ V₀ x (planeBasisVec i) + p.2.1 • fderiv ℝ V₁ x (planeBasisVec i) +
        p.2.2 • fderiv ℝ V₂ x (planeBasisVec i) → ‖d‖ ≤ 3 * ‖p‖ * M₁ := by
    intro d i hd
    rw [hd]
    have h0 := (hV_bd x hxK i).1
    have h1 := (hV_bd x hxK i).2.1
    have h2 := (hV_bd x hxK i).2.2
    have htri1 := norm_add_le
      (p.1 • fderiv ℝ V₀ x (planeBasisVec i) + p.2.1 • fderiv ℝ V₁ x (planeBasisVec i))
      (p.2.2 • fderiv ℝ V₂ x (planeBasisVec i))
    have htri2 := norm_add_le
      (p.1 • fderiv ℝ V₀ x (planeBasisVec i))
      (p.2.1 • fderiv ℝ V₁ x (planeBasisVec i))
    have hn0 : ‖p.1 • fderiv ℝ V₀ x (planeBasisVec i)‖ ≤ ‖p‖ * M₁ := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr
    have hn1 : ‖p.2.1 • fderiv ℝ V₁ x (planeBasisVec i)‖ ≤ ‖p‖ * M₁ := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr
    have hn2 : ‖p.2.2 • fderiv ℝ V₂ x (planeBasisVec i)‖ ≤ ‖p‖ * M₁ := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr
    linarith
  have hd0_le := hd_le d0 0 rfl
  have hd1_le := hd_le d1 1 rfl
  have he0_le : ‖e0‖ ≤ M₁ := hX_bd x hxK 0
  have he1_le : ‖e1‖ ≤ M₁ := hX_bd x hxK 1
  have hp1_le : ‖p‖ ≤ 1 := hp_lt.le.trans hδ1
  have hpert : ‖space3Cross d0 e1 + space3Cross e0 d1 + space3Cross d0 d1‖ ≤ m / 2 := by
    have hA : ‖space3Cross d0 e1‖ ≤ 3 * ‖p‖ * M₁ ^ 2 :=
      (space3Cross_norm_le_cj _ _).trans
        ((mul_le_mul hd0_le he1_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hB : ‖space3Cross e0 d1‖ ≤ 3 * ‖p‖ * M₁ ^ 2 :=
      (space3Cross_norm_le_cj _ _).trans
        ((mul_le_mul he0_le hd1_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hC : ‖space3Cross d0 d1‖ ≤ 9 * ‖p‖ * M₁ ^ 2 := by
      have h1 := (space3Cross_norm_le_cj d0 d1).trans
        (mul_le_mul hd0_le hd1_le (norm_nonneg _) (by positivity))
      have h2 : (3 * ‖p‖ * M₁) * (3 * ‖p‖ * M₁) = 9 * (‖p‖ * ‖p‖) * M₁ ^ 2 := by ring
      have h3 : ‖p‖ * ‖p‖ ≤ ‖p‖ * 1 := mul_le_mul_of_nonneg_left hp1_le (norm_nonneg _)
      have h4 : 9 * (‖p‖ * ‖p‖) * M₁ ^ 2 ≤ 9 * (‖p‖ * 1) * M₁ ^ 2 := by gcongr
      linarith
    have htri1 := norm_add_le (space3Cross d0 e1 + space3Cross e0 d1) (space3Cross d0 d1)
    have htri2 := norm_add_le (space3Cross d0 e1) (space3Cross e0 d1)
    have h15 : 15 * ‖p‖ * M₁ ^ 2 ≤ m / 2 := by
      calc 15 * ‖p‖ * M₁ ^ 2 ≤ 15 * δ * M₁ ^ 2 := by gcongr
        _ ≤ 15 * (m / (30 * M₁ ^ 2)) * M₁ ^ 2 := by gcongr; exact min_le_right _ _
        _ = m / 2 := by field_simp [hM₁_pos.ne']; norm_num
    linarith
  have htri : ‖space3Cross e0 e1‖ -
      ‖space3Cross d0 e1 + space3Cross e0 d1 + space3Cross d0 d1‖ ≤
      ‖space3Cross e0 e1 + (space3Cross d0 e1 + space3Cross e0 d1 + space3Cross d0 d1)‖ := by
    have h := norm_add_le
      (space3Cross e0 e1 + (space3Cross d0 e1 + space3Cross e0 d1 + space3Cross d0 d1))
      (-(space3Cross d0 e1 + space3Cross e0 d1 + space3Cross d0 d1))
    rw [add_neg_cancel_right, norm_neg] at h
    linarith
  rw [areaDensity_def, hcr]
  have he01 : ‖space3Cross e0 e1‖ = areaDensity X x := (areaDensity_def X x).symm
  linarith

private lemma hasStrictFDerivAt_setIntegral_compact_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {G : E → Plane2 → ℝ} {G' : E → Plane2 → E →L[ℝ] ℝ}
    {K : Set Plane2} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hG_cont : ContinuousOn G.uncurry (Metric.ball 0 δ ×ˢ K))
    (hG'_cont : ContinuousOn (fun q : E × Plane2 ↦ G' q.1 q.2)
      (Metric.closedBall 0 (δ / 2) ×ˢ K))
    (hG_deriv : ∀ p ∈ Metric.ball (0 : E) δ, ∀ x ∈ K,
      HasFDerivAt (fun q ↦ G q x) (G' p x) p) :
    HasStrictFDerivAt (fun p ↦ ∫ x in K, G p x) (∫ x in K, G' 0 x) 0 := by
  have hball_sub_cb : Metric.ball (0 : E) (δ / 2) ⊆ Metric.closedBall (0 : E) (δ / 2) :=
    Metric.ball_subset_closedBall
  have hcb_sub_ball : Metric.closedBall (0 : E) (δ / 2) ⊆ Metric.ball (0 : E) δ :=
    Metric.closedBall_subset_ball (by linarith)
  have hball_sub_ball : Metric.ball (0 : E) (δ / 2) ⊆ Metric.ball (0 : E) δ :=
    hball_sub_cb.trans hcb_sub_ball
  have hF_deriv : ∀ p ∈ Metric.ball (0 : E) (δ / 2),
      HasFDerivAt (fun q ↦ ∫ x in K, G q x) (∫ x in K, G' p x) p := by
    intro p hp
    have hu : Metric.ball (0 : E) (δ / 2) ∈ 𝓝 p := Metric.isOpen_ball.mem_nhds hp
    have hG_sub : ContinuousOn G.uncurry (Metric.ball 0 (δ / 2) ×ˢ K) :=
      hG_cont.mono (prod_mono hball_sub_ball Subset.rfl)
    have hdiff : ∀ x ∈ K, DifferentiableOn ℝ (fun q ↦ G q x) (Metric.ball 0 (δ / 2)) :=
      fun x hx q hq ↦ (hG_deriv q (hball_sub_ball hq) x hx).differentiableAt.differentiableWithinAt
    have hfderiv_eq : ∀ q ∈ Metric.ball (0 : E) (δ / 2) ×ˢ K,
        fderiv ℝ (fun y ↦ G y q.2) q.1 = G' q.1 q.2 :=
      fun q hq ↦ (hG_deriv q.1 (hball_sub_ball hq.1) q.2 hq.2).fderiv
    have hcont_fd : ContinuousOn (fun q : E × Plane2 ↦ fderiv ℝ (fun y ↦ G y q.2) q.1)
        (Metric.ball 0 (δ / 2) ×ˢ K) :=
      (hG'_cont.mono (prod_mono hball_sub_cb Subset.rfl)).congr hfderiv_eq
    have hpar := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) hu hK
      hK.isClosed.measurableSet (hK.measure_lt_top (μ := volume)).ne Subset.rfl hG_sub hdiff
      hcont_fd
    have hint_eq : ∫ x in K, fderiv ℝ (fun y ↦ G y x) p = ∫ x in K, G' p x :=
      setIntegral_congr_fun hK.isClosed.measurableSet fun x hx ↦
        hfderiv_eq (p, x) ⟨hp, hx⟩
    rwa [hint_eq] at hpar
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall (0 : E) (δ / 2)).prod hK).exists_bound_of_continuousOn hG'_cont
  have hG'_cont_at : ContinuousAt (fun p ↦ ∫ x in K, G' p x) (0 : E) := by
    refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ max B 0) ?_ ?_
      (integrableOn_const (hK.measure_lt_top (μ := volume)).ne) ?_
    · filter_upwards [Metric.ball_mem_nhds (0 : E) (half_pos hδ)] with p hp
      exact (hG'_cont.uncurry_left p (hball_sub_cb hp)).aestronglyMeasurable
        hK.isClosed.measurableSet
    · filter_upwards [Metric.ball_mem_nhds (0 : E) (half_pos hδ)] with p hp
      filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
      exact (hB (p, x) ⟨hball_sub_cb hp, hx⟩).trans (le_max_left B 0)
    · filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
      have hc : ContinuousOn (fun p ↦ G' p x) (Metric.ball (0 : E) (δ / 2)) :=
        (hG'_cont.uncurry_right x hx).mono hball_sub_cb
      exact hc.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hδ)))
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (eventually_of_mem (Metric.ball_mem_nhds 0 (half_pos hδ)) hF_deriv) hG'_cont_at

/-! ### Strict differentiability of the area/volume constraint map -/

/-- Strict Fréchet differentiability of `areaVolumeConstraintMap S X V₀ V₁ V₂` at `(0, (0, 0))` for
smooth compactly supported `C¹` variations inside `Metric.ball 0 R ⊆ S`. -/
theorem hasStrictFDerivAt_areaVolumeConstraintMap {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {S : Set Plane2} (hS : MeasurableSet S) (hRS : Metric.ball (0 : Plane2) R ⊆ S)
    (hIntA : IntegrableOn (areaDensity (nooGraphImmersion c₀ ρB z₀)) S)
    (hIntV : IntegrableOn (fun x ↦ inner ℝ (nooGraphImmersion c₀ ρB z₀ x)
      (space3Cross (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0))
        (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1)))) S)
    {V₀ V₁ V₂ : Plane2 → Space3}
    (hV₀ : ContDiff ℝ 1 V₀) (hcV₀ : HasCompactSupport V₀)
    (hsuppV₀ : tsupport V₀ ⊆ Metric.ball (0 : Plane2) R)
    (hV₁ : ContDiff ℝ 1 V₁) (hcV₁ : HasCompactSupport V₁)
    (hsuppV₁ : tsupport V₁ ⊆ Metric.ball (0 : Plane2) R)
    (hV₂ : ContDiff ℝ 1 V₂) (hcV₂ : HasCompactSupport V₂)
    (hsuppV₂ : tsupport V₂ ⊆ Metric.ball (0 : Plane2) R) :
    ∃ D : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ),
      HasStrictFDerivAt
        (areaVolumeConstraintMap S (nooGraphImmersion c₀ ρB z₀) V₀ V₁ V₂) D (0, (0, 0)) := by
  classical
  let X := nooGraphImmersion c₀ ρB z₀
  let K : Set Plane2 := tsupport V₀ ∪ (tsupport V₁ ∪ tsupport V₂)
  have hK : IsCompact K := hcV₀.isCompact.union (hcV₁.isCompact.union hcV₂.isCompact)
  have hKR : K ⊆ Metric.ball (0 : Plane2) R :=
    union_subset hsuppV₀ (union_subset hsuppV₁ hsuppV₂)
  have hKS : K ⊆ S := hKR.trans hRS
  have hX1 : ContDiffOn ℝ 1 X (Metric.ball (0 : Plane2) R) :=
    contDiffOn_one_nooGraphImmersion hρB hq
  have hx_ne : ∀ x ∈ Metric.ball (0 : Plane2) R, areaDensity X x ≠ 0 := fun x hx ↦
    nooGraphImmersion_areaDensity_ne_zero hρB hq
      (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  obtain ⟨δ, hδ, m₀, hm₀, hm₀_bd⟩ := exists_pos_delta_threeParamVariation Metric.isOpen_ball hK hKR
    hX1 hx_ne hV₀ hV₁ hV₂
  let L₁_part : Fin 2 → Plane2 → (ℝ × (ℝ × ℝ)) →L[ℝ] Space3 := fun i x ↦
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (fderiv ℝ V₀ x (planeBasisVec i)) +
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (fderiv ℝ V₁ x (planeBasisVec i)) +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (fderiv ℝ V₂ x (planeBasisVec i))
  let toCJ1 : (Space3 × Space3) →L[ℝ] CJ1 :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
      | 0 => ContinuousLinearMap.fst ℝ Space3 Space3
      | 1 => ContinuousLinearMap.snd ℝ Space3 Space3
  let L₁ : Plane2 → (ℝ × (ℝ × ℝ)) →L[ℝ] CJ1 := fun x ↦
    toCJ1.comp ((L₁_part 0 x).prod (L₁_part 1 x))
  let L₀ : Plane2 → (ℝ × (ℝ × ℝ)) →L[ℝ] Space3 := fun x ↦
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (V₀ x) +
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (V₁ x) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (V₂ x)
  let uX : Plane2 → CJ1 := fun x i ↦ fderiv ℝ X x (planeBasisVec i)
  have huX_cont : ContinuousOn uX K := by
    rw [continuousOn_pi]
    intro i x hxK
    have hx1 := (hX1.contDiffAt (Metric.isOpen_ball.mem_nhds (hKR hxK))).fderiv_right (m := 0)
      (by norm_num)
    exact (hx1.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hL₁_part_cont : ∀ i : Fin 2, ContinuousOn (L₁_part i) K := fun i ↦ by
    have hc : ∀ (V : Plane2 → Space3), ContDiff ℝ 1 V → ContinuousOn (fun x ↦
        fderiv ℝ V x (planeBasisVec i)) K := fun V hV ↦
      ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    have hc0 := ((ContinuousLinearMap.smulRightL ℝ (ℝ × (ℝ × ℝ)) Space3
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).continuous.continuousOn.comp (hc V₀ hV₀)
      (mapsTo_univ _ _))
    have hc1 := ((ContinuousLinearMap.smulRightL ℝ (ℝ × (ℝ × ℝ)) Space3
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).continuous.continuousOn.comp (hc V₁ hV₁)
      (mapsTo_univ _ _))
    have hc2 := ((ContinuousLinearMap.smulRightL ℝ (ℝ × (ℝ × ℝ)) Space3
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).continuous.continuousOn.comp (hc V₂ hV₂)
      (mapsTo_univ _ _))
    exact (hc0.add hc1).add hc2
  have hL₁_cont : ContinuousOn L₁ K := by
    have hprod := ((ContinuousLinearMap.prodL ℝ (E := ℝ × (ℝ × ℝ)) (F := Space3)
      (G := Space3)).continuous.continuousOn.comp
      ((hL₁_part_cont 0).prodMk (hL₁_part_cont 1)) (mapsTo_univ _ _))
    exact continuousOn_const.clm_comp hprod
  have hL₀_cont : ContinuousOn L₀ K := by
    have hc0 : ContinuousOn (fun x ↦
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (V₀ x)) K :=
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × (ℝ × ℝ)) Space3
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).continuous.comp hV₀.continuous).continuousOn
    have hc1 : ContinuousOn (fun x ↦
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (V₁ x)) K :=
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × (ℝ × ℝ)) Space3
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).continuous.comp hV₁.continuous).continuousOn
    have hc2 : ContinuousOn (fun x ↦
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (V₂ x)) K :=
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × (ℝ × ℝ)) Space3
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).continuous.comp hV₂.continuous).continuousOn
    exact (hc0.add hc1).add hc2
  have hu_eq : ∀ (p : ℝ × (ℝ × ℝ)) (x : Plane2), x ∈ K →
      uX x + L₁ x p = fun i ↦
        fderiv ℝ (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x (planeBasisVec i) := by
    intro p x hxK
    have hXd := ((hX1.contDiffAt (Metric.isOpen_ball.mem_nhds (hKR hxK))).of_le
      (by norm_num)).differentiableAt one_ne_zero
    rw [funext fun i ↦ partial_threeParamVariation hXd (hV₀.differentiable one_ne_zero x)
      (hV₁.differentiable one_ne_zero x) (hV₂.differentiable one_ne_zero x)
      p.1 p.2.1 p.2.2 i]
    ext i c
    fin_cases i <;> simp [uX, L₁, toCJ1, L₁_part] <;> ring
  have hcross_ne : ∀ p ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ, ∀ x ∈ K,
      cjCross (uX x + L₁ x p) ≠ 0 := by
    intro p hp x hxK h0
    have hpos : m₀ ≤ areaDensity (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x :=
      hm₀_bd x hxK p (by simpa [Metric.mem_ball, dist_zero_right] using hp)
    have hzero : areaDensity (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x = 0 := by
      rw [areaDensity_def]
      change ‖cjCross (fun i ↦
        fderiv ℝ (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x (planeBasisVec i))‖ = 0
      rw [← hu_eq p x hxK, h0, norm_zero]
    linarith
  have hV_out : ∀ x ∉ K, ∀ p : ℝ × (ℝ × ℝ),
      threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2 =ᶠ[𝓝 x] X := by
    intro x hxK p
    have h0 : V₀ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hxK (Or.inl h)
    have h1 : V₁ =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hxK (Or.inr (Or.inl h))
    have h2 : V₂ =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hxK (Or.inr (Or.inr h))
    filter_upwards [h0, h1, h2] with y hy0 hy1 hy2
    simp [threeParamVariation_def, hy0, hy1, hy2]
  have hA_eq : ∀ p : ℝ × (ℝ × ℝ),
      surfaceArea S (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) - surfaceArea S X =
        ∫ x in K, (cjArea (uX x + L₁ x p) - cjArea (uX x)) := by
    intro p
    have hK_dens : IntegrableOn (fun x ↦ areaDensity (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1
        p.2.2) x) K := by
      have hc : ContinuousOn (fun x ↦
          areaDensity (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x) K := by
        have hcomp : ContinuousOn (fun x ↦ uX x + L₁ x p) K :=
          huX_cont.add ((ContinuousLinearMap.apply ℝ CJ1 p).continuous.continuousOn.comp
            hL₁_cont (mapsTo_univ _ _))
        have hcr : ContinuousOn (fun x ↦ cjArea (uX x + L₁ x p)) K :=
          (contDiff_cjCross.continuous.continuousOn.comp hcomp (mapsTo_univ _ _)).inner
            (contDiff_cjCross.continuous.continuousOn.comp hcomp (mapsTo_univ _ _)) |>.sqrt
        refine hcr.congr fun x hxK ↦ ?_
        dsimp only
        rw [areaDensity_def, cjArea_eq_norm, cjCross, hu_eq p x hxK]
      exact hc.integrableOn_compact hK
    have hK_X : IntegrableOn (areaDensity X) K := hIntA.mono_set hKS
    have hSK_eq : ∫ x in S \ K,
        areaDensity (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x =
        ∫ x in S \ K, areaDensity X x := by
      refine setIntegral_congr_fun (hS.diff hK.isClosed.measurableSet) fun x hx ↦ ?_
      simp [areaDensity_def, (hV_out x hx.2 p).fderiv_eq]
    have hSK_int : IntegrableOn (areaDensity X) (S \ K) := hIntA.mono_set sdiff_subset
    have hSK_p : IntegrableOn (fun x ↦
        areaDensity (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x) (S \ K) := by
      refine hSK_int.congr_fun (fun x hx ↦ ?_) (hS.diff hK.isClosed.measurableSet)
      simp [areaDensity_def, (hV_out x hx.2 p).fderiv_eq]
    rw [surfaceArea_def, surfaceArea_def, ← union_sdiff_cancel hKS,
      setIntegral_union disjoint_sdiff_self_right (hS.diff hK.isClosed.measurableSet)
        hK_dens hSK_p,
      setIntegral_union disjoint_sdiff_self_right (hS.diff hK.isClosed.measurableSet)
        hK_X hSK_int,
      hSK_eq]
    have hsub : (∫ x in K, areaDensity (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x) -
        ∫ x in K, areaDensity X x =
        ∫ x in K, (areaDensity (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x -
          areaDensity X x) := (integral_sub hK_dens hK_X).symm
    rw [add_sub_add_right_eq_sub, hsub]
    refine setIntegral_congr_fun hK.isClosed.measurableSet fun x hxK ↦ ?_
    rw [cjArea_eq_norm, cjArea_eq_norm, cjCross, cjCross, hu_eq p x hxK, areaDensity_def,
      areaDensity_def]
  let GA : (ℝ × (ℝ × ℝ)) → Plane2 → ℝ := fun p x ↦ cjArea (uX x + L₁ x p) - cjArea (uX x)
  let G'A : (ℝ × (ℝ × ℝ)) → Plane2 → (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := fun p x ↦
    (fderiv ℝ cjArea (uX x + L₁ x p)).comp (L₁ x)
  have hsnd_ball : ContinuousOn (Prod.snd : (ℝ × (ℝ × ℝ)) × Plane2 → Plane2)
      (Metric.ball 0 δ ×ˢ K) := continuousOn_snd
  have hsnd_cb : ContinuousOn (Prod.snd : (ℝ × (ℝ × ℝ)) × Plane2 → Plane2)
      (Metric.closedBall 0 (δ / 2) ×ˢ K) := continuousOn_snd
  have hGA_strict : HasStrictFDerivAt (fun p ↦ ∫ x in K, GA p x) (∫ x in K, G'A 0 x) 0 := by
    have harg_cont : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × Plane2 ↦ uX q.2 + L₁ q.2 q.1)
        (Metric.ball 0 δ ×ˢ K) := by
      have h1 : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × Plane2 ↦ uX q.2)
          (Metric.ball 0 δ ×ˢ K) := huX_cont.comp hsnd_ball (fun _ h ↦ h.2)
      have h2 : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × Plane2 ↦ L₁ q.2 q.1)
          (Metric.ball 0 δ ×ˢ K) :=
        (hL₁_cont.comp hsnd_ball (fun _ h ↦ h.2)).clm_apply continuousOn_fst
      exact h1.add h2
    have hGA_cont : ContinuousOn GA.uncurry (Metric.ball 0 δ ×ˢ K) := by
      have hsub : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × Plane2 ↦ cjArea (uX q.2 + L₁ q.2 q.1))
          (Metric.ball 0 δ ×ˢ K) := by
        intro q hq
        have hc := (contDiffAt_cjArea (hcross_ne q.1 hq.1 q.2 hq.2)).continuousAt
        exact hc.comp_continuousWithinAt
          (f := fun w : (ℝ × (ℝ × ℝ)) × Plane2 ↦ uX w.2 + L₁ w.2 w.1) (harg_cont q hq)
      have h0 : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × Plane2 ↦ cjArea (uX q.2))
          (Metric.ball 0 δ ×ˢ K) := by
        intro q hq
        have h0_cross : cjCross (uX q.2) ≠ 0 := by
          simpa using hcross_ne 0 (Metric.mem_ball_self hδ) q.2 hq.2
        have hc := (contDiffAt_cjArea h0_cross).continuousAt
        exact hc.comp_continuousWithinAt (f := fun w : (ℝ × (ℝ × ℝ)) × Plane2 ↦ uX w.2)
          ((huX_cont.comp hsnd_ball (fun _ h ↦ h.2)) q hq)
      exact hsub.sub h0
    have hG'A_cont : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × Plane2 ↦ G'A q.1 q.2)
        (Metric.closedBall 0 (δ / 2) ×ˢ K) := by
      have hcb_ball : Metric.closedBall (0 : ℝ × (ℝ × ℝ)) (δ / 2) ⊆ Metric.ball 0 δ :=
        Metric.closedBall_subset_ball (by linarith)
      have hfd_cont : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × Plane2 ↦
          fderiv ℝ cjArea (uX q.2 + L₁ q.2 q.1)) (Metric.closedBall 0 (δ / 2) ×ˢ K) := by
        intro q hq
        have hq' : q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ ×ˢ K := ⟨hcb_ball hq.1, hq.2⟩
        have h1 := ((contDiffAt_cjArea (hcross_ne q.1 hq'.1 q.2 hq'.2)).fderiv_right
          (m := 1) (by norm_num)).continuousAt
        exact h1.comp_continuousWithinAt
          (f := fun w : (ℝ × (ℝ × ℝ)) × Plane2 ↦ uX w.2 + L₁ w.2 w.1)
          ((harg_cont.mono (prod_mono hcb_ball Subset.rfl)) q hq)
      exact hfd_cont.clm_comp (hL₁_cont.comp hsnd_cb (fun _ h ↦ h.2))
    have hGA_deriv : ∀ p ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ, ∀ x ∈ K,
        HasFDerivAt (fun q ↦ GA q x) (G'A p x) p := by
      intro p hp x hxK
      have hlin : HasFDerivAt (fun q ↦ uX x + L₁ x q) (L₁ x) p :=
        (L₁ x).hasFDerivAt.const_add (uX x)
      have harea := ((contDiffAt_cjArea (hcross_ne p hp x hxK)).differentiableAt
        (by norm_num)).hasFDerivAt.comp p hlin
      exact (harea.sub_const (cjArea (uX x))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact hasStrictFDerivAt_setIntegral_compact_zero hK hδ hGA_cont hG'A_cont hGA_deriv
  let Fvol : Space3 × CJ1 → ℝ := fun w ↦ inner ℝ w.1 (cjCross w.2)
  have hFvol_cd : ContDiff ℝ 2 Fvol := by
    have hfst : ContDiff ℝ 2 (fun w : Space3 × CJ1 ↦ w.1) :=
      (ContinuousLinearMap.fst ℝ Space3 CJ1).contDiff
    have hsnd : ContDiff ℝ 2 (fun w : Space3 × CJ1 ↦ cjCross w.2) :=
      contDiff_cjCross.comp (ContinuousLinearMap.snd ℝ Space3 CJ1).contDiff
    exact ContDiff.inner ℝ hfst hsnd
  let JX : Plane2 → Space3 × CJ1 := fun x ↦ (X x, uX x)
  let JL : Plane2 → (ℝ × (ℝ × ℝ)) →L[ℝ] (Space3 × CJ1) := fun x ↦ (L₀ x).prod (L₁ x)
  have hJX_cont : ContinuousOn JX K :=
    (hX1.continuousOn.mono hKR).prodMk huX_cont
  have hJL_cont : ContinuousOn JL K :=
    ((ContinuousLinearMap.prodL ℝ (E := ℝ × (ℝ × ℝ)) (F := Space3)
      (G := CJ1)).continuous.continuousOn.comp
      (hL₀_cont.prodMk hL₁_cont) (mapsTo_univ _ _))
  have hJX_eq : ∀ (p : ℝ × (ℝ × ℝ)) (x : Plane2), x ∈ K →
      JX x + JL x p =
        (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2 x,
          fun i ↦ fderiv ℝ (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x
            (planeBasisVec i)) := by
    intro p x hxK
    ext1
    · dsimp only [JX, JL, L₀]
      simp [threeParamVariation_def]
      module
    · simp [JX, JL, hu_eq p x hxK]
  have hV_eq : ∀ p : ℝ × (ℝ × ℝ),
      orientedVolume S (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) - orientedVolume S X =
        (1 / 3 : ℝ) * ∫ x in K, (Fvol (JX x + JL x p) - Fvol (JX x)) := by
    intro p
    let fY : Plane2 → ℝ := fun x ↦
      inner ℝ (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2 x)
        (space3Cross (fderiv ℝ (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x
            (planeBasisVec 0))
          (fderiv ℝ (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) x (planeBasisVec 1)))
    let fX : Plane2 → ℝ := fun x ↦
      inner ℝ (X x) (space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1)))
    have hK_fY : IntegrableOn fY K := by
      have hc : ContinuousOn (fun x ↦ Fvol (JX x + JL x p)) K :=
        hFvol_cd.continuous.continuousOn.comp
          (hJX_cont.add ((ContinuousLinearMap.apply ℝ (Space3 × CJ1) p).continuous.continuousOn.comp
            hJL_cont (mapsTo_univ _ _))) (mapsTo_univ _ _)
      exact (hc.congr fun x hxK ↦ by
        simp only [Fvol, hJX_eq p x hxK, cjCross, fY]).integrableOn_compact hK
    have hK_fX : IntegrableOn fX K := hIntV.mono_set hKS
    have hSK_eq : ∫ x in S \ K, fY x = ∫ x in S \ K, fX x := by
      refine setIntegral_congr_fun (hS.diff hK.isClosed.measurableSet) fun x hx ↦ ?_
      have hev := hV_out x hx.2 p
      simp [fY, fX, hev.eq_of_nhds, hev.fderiv_eq]
    have hSK_fX : IntegrableOn fX (S \ K) := hIntV.mono_set sdiff_subset
    have hSK_fY : IntegrableOn fY (S \ K) := by
      refine hSK_fX.congr_fun (fun x hx ↦ ?_) (hS.diff hK.isClosed.measurableSet)
      have hev := hV_out x hx.2 p
      simp [fY, fX, hev.eq_of_nhds, hev.fderiv_eq]
    rw [orientedVolume_def, orientedVolume_def, ← union_sdiff_cancel hKS,
      setIntegral_union disjoint_sdiff_self_right (hS.diff hK.isClosed.measurableSet)
        hK_fY hSK_fY,
      setIntegral_union disjoint_sdiff_self_right (hS.diff hK.isClosed.measurableSet)
        hK_fX hSK_fX,
      hSK_eq]
    have hsub : (1 / 3 : ℝ) * ((∫ x in K, fY x) + ∫ x in S \ K, fX x) -
        (1 / 3 : ℝ) * ((∫ x in K, fX x) + ∫ x in S \ K, fX x) =
        (1 / 3 : ℝ) * ∫ x in K, (fY x - fX x) := by
      rw [← mul_sub, show ((∫ x in K, fY x) + ∫ x in S \ K, fX x) -
          ((∫ x in K, fX x) + ∫ x in S \ K, fX x) =
          (∫ x in K, fY x) - ∫ x in K, fX x by ring,
        integral_sub hK_fY hK_fX]
    rw [hsub]
    congr 1
    refine setIntegral_congr_fun hK.isClosed.measurableSet fun x hxK ↦ ?_
    simp only [Fvol, hJX_eq p x hxK, cjCross, fY, fX, JX, uX]
  let GV : (ℝ × (ℝ × ℝ)) → Plane2 → ℝ := fun p x ↦ Fvol (JX x + JL x p) - Fvol (JX x)
  let G'V : (ℝ × (ℝ × ℝ)) → Plane2 → (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := fun p x ↦
    (fderiv ℝ Fvol (JX x + JL x p)).comp (JL x)
  have hGV_strict : HasStrictFDerivAt (fun p ↦ ∫ x in K, GV p x) (∫ x in K, G'V 0 x) 0 := by
    have harg_cont : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × Plane2 ↦ JX q.2 + JL q.2 q.1)
        (Metric.ball 0 δ ×ˢ K) :=
      (hJX_cont.comp hsnd_ball (fun _ h ↦ h.2)).add
        ((hJL_cont.comp hsnd_ball (fun _ h ↦ h.2)).clm_apply continuousOn_fst)
    have hGV_cont : ContinuousOn GV.uncurry (Metric.ball 0 δ ×ˢ K) :=
      (hFvol_cd.continuous.continuousOn.comp harg_cont (mapsTo_univ _ _)).sub
        (hFvol_cd.continuous.continuousOn.comp (hJX_cont.comp hsnd_ball (fun _ h ↦ h.2))
          (mapsTo_univ _ _))
    have hG'V_cont : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × Plane2 ↦ G'V q.1 q.2)
        (Metric.closedBall 0 (δ / 2) ×ˢ K) := by
      have hcb_ball : Metric.closedBall (0 : ℝ × (ℝ × ℝ)) (δ / 2) ⊆ Metric.ball 0 δ :=
        Metric.closedBall_subset_ball (by linarith)
      have hfd : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × Plane2 ↦
          fderiv ℝ Fvol (JX q.2 + JL q.2 q.1)) (Metric.closedBall 0 (δ / 2) ×ˢ K) :=
        (hFvol_cd.continuous_fderiv (by norm_num)).continuousOn.comp
          (harg_cont.mono (prod_mono hcb_ball Subset.rfl)) (mapsTo_univ _ _)
      exact hfd.clm_comp (hJL_cont.comp hsnd_cb (fun _ h ↦ h.2))
    have hGV_deriv : ∀ p ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ, ∀ x ∈ K,
        HasFDerivAt (fun q ↦ GV q x) (G'V p x) p := by
      intro p _ x _
      have hlin : HasFDerivAt (fun q ↦ JX x + JL x q) (JL x) p :=
        (JL x).hasFDerivAt.const_add (JX x)
      have hfv := (hFvol_cd.differentiable (by norm_num) (JX x + JL x p)).hasFDerivAt.comp p hlin
      exact (hfv.sub_const (Fvol (JX x))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hasStrictFDerivAt_setIntegral_compact_zero hK hδ hGV_cont hG'V_cont hGV_deriv
  have h1 : HasStrictFDerivAt
      (fun p ↦ surfaceArea S (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) - surfaceArea S X)
      (∫ x in K, G'A 0 x) (0, (0, 0)) := by
    rw [show (fun p ↦ surfaceArea S (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) -
        surfaceArea S X) = fun p ↦ ∫ x in K, GA p x from funext hA_eq]
    exact hGA_strict
  have h2 : HasStrictFDerivAt
      (fun p ↦ orientedVolume S (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) -
        orientedVolume S X)
      ((1 / 3 : ℝ) • ∫ x in K, G'V 0 x) (0, (0, 0)) := by
    rw [show (fun p ↦ orientedVolume S (threeParamVariation X V₀ V₁ V₂ p.1 p.2.1 p.2.2) -
        orientedVolume S X) = fun p ↦ (1 / 3 : ℝ) * ∫ x in K, GV p x from funext hV_eq]
    exact hGV_strict.const_smul (1 / 3 : ℝ)
  exact ⟨(∫ x in K, G'A 0 x).prod ((1 / 3 : ℝ) • ∫ x in K, G'V 0 x), h1.prodMk h2⟩

/-! ### Punctured two-parameter Fréchet differentiability of the Helfrich energy -/

private lemma cimmJet_continuousOn_of_contDiffOn {U : Set Plane2} (hU : IsOpen U)
    {Y : Plane2 → Space3} (hY : ContDiffOn ℝ 2 Y U) : ContinuousOn (cimmJet Y) U := by
  refine ContinuousOn.prodMk ?_ ?_
  · rw [continuousOn_pi]
    intro i x hx
    have h1 := (hY.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
    exact (h1.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  · rw [continuousOn_pi]
    intro i
    rw [continuousOn_pi]
    intro j x hx
    have h1 := (hY.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
    have h0 := (h1.clm_apply (contDiffAt_const (c := planeBasisVec j))).fderiv_right
      (m := 0) (by norm_num)
    exact (h0.continuousAt.clm_apply continuousAt_const).continuousWithinAt

private lemma congr_eventuallyEq_cimmJet {Y Z : Plane2 → Space3} {x : Plane2}
    (h : Y =ᶠ[𝓝 x] Z) : cimmJet Y x = cimmJet Z x := by
  ext1
  · funext i
    simp only [cimmJet, h.fderiv_eq]
  · funext i j
    have h2 : (fun y ↦ fderiv ℝ Y y (planeBasisVec j)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ Z y (planeBasisVec j) :=
      h.eventuallyEq_nhds.mono fun y hy ↦ by simp [hy.fderiv_eq]
    simp only [cimmJet, h2.fderiv_eq]

/-- Differentiability of `(a, b) ↦ helfrichEnergy κ c₀ S₂ (threeParamVariation X 0 V₁ V₂ 0 a b)`
at `(0, 0)` together with local integrability on `S₂` when `tsupport V₁ ∪ tsupport V₂` is compact
inside the punctured disk `Metric.ball 0 R \ {0}` and contained in `S₂`. -/
theorem hasFDerivAt_helfrichEnergy_twoParam_punc {κ c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {S₂ : Set Plane2} (hS₂ : MeasurableSet S₂)
    {V₁ V₂ : Plane2 → Space3}
    (hV₁ : ContDiff ℝ 2 V₁) (hcV₁ : HasCompactSupport V₁)
    (hsuppV₁ : tsupport V₁ ⊆ Metric.ball (0 : Plane2) R \ {0})
    (hV₂ : ContDiff ℝ 2 V₂) (hcV₂ : HasCompactSupport V₂)
    (hsuppV₂ : tsupport V₂ ⊆ Metric.ball (0 : Plane2) R \ {0})
    (hKS₂ : tsupport V₁ ∪ tsupport V₂ ⊆ S₂)
    (hIntCH : IntegrableOn (fun x ↦
      (twoMeanCurvature (nooGraphImmersion c₀ ρB z₀) x - c₀) ^ 2 *
        areaDensity (nooGraphImmersion c₀ ρB z₀) x) S₂) :
    let X := nooGraphImmersion c₀ ρB z₀
    ∃ L : (ℝ × ℝ) →L[ℝ] ℝ,
      HasFDerivAt
        (fun q : ℝ × ℝ ↦ helfrichEnergy κ c₀ S₂ (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2))
        L (0, 0) ∧
      ∃ δ > 0, ∀ q ∈ Metric.ball (0 : ℝ × ℝ) δ,
        IntegrableOn (fun x ↦
          (twoMeanCurvature (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x - c₀) ^ 2 *
            areaDensity (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x) S₂ := by
  classical
  intro X
  let K : Set Plane2 := tsupport V₁ ∪ tsupport V₂
  let U_punc : Set Plane2 := Metric.ball (0 : Plane2) R \ {0}
  have hK : IsCompact K := hcV₁.isCompact.union hcV₂.isCompact
  have hKU : K ⊆ U_punc := union_subset hsuppV₁ hsuppV₂
  have hKR : K ⊆ Metric.ball (0 : Plane2) R := hKU.trans sdiff_subset
  have hU_open : IsOpen U_punc := Metric.isOpen_ball.sdiff isClosed_singleton
  have hX1 : ContDiffOn ℝ 1 X (Metric.ball (0 : Plane2) R) :=
    contDiffOn_one_nooGraphImmersion hρB hq
  have hX2_punc : ContDiffOn ℝ 2 X U_punc :=
    ((contDiffOn_nooGraphImmersion hρB hq 4).of_le (by norm_num)).mono fun x hx ↦
      ⟨norm_pos_iff.mpr hx.2, by simpa [Metric.mem_ball, dist_zero_right] using hx.1⟩
  have hx_ne : ∀ x ∈ Metric.ball (0 : Plane2) R, areaDensity X x ≠ 0 := fun x hx ↦
    nooGraphImmersion_areaDensity_ne_zero hρB hq
      (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  obtain ⟨δ, hδ, m₀, hm₀, hm₀_bd⟩ := exists_pos_delta_threeParamVariation Metric.isOpen_ball hK hKR
    hX1 hx_ne contDiff_const (hV₁.of_le (by norm_num)) (hV₂.of_le (by norm_num))
  let L₂ : Plane2 → (ℝ × ℝ) →L[ℝ] CJ2 := fun x ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cimmJet V₁ x) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cimmJet V₂ x)
  have hJX_cont : ContinuousOn (cimmJet X) K :=
    (cimmJet_continuousOn_of_contDiffOn hU_open hX2_punc).mono hKU
  have hJV₁_cont : Continuous (cimmJet V₁) :=
    continuousOn_univ.mp (cimmJet_continuousOn_of_contDiffOn isOpen_univ hV₁.contDiffOn)
  have hJV₂_cont : Continuous (cimmJet V₂) :=
    continuousOn_univ.mp (cimmJet_continuousOn_of_contDiffOn isOpen_univ hV₂.contDiffOn)
  have hL₂_cont : ContinuousOn L₂ K := by
    have hc1 : ContinuousOn (fun x ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cimmJet V₁ x)) K :=
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) CJ2
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp hJV₁_cont).continuousOn
    have hc2 : ContinuousOn (fun x ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cimmJet V₂ x)) K :=
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) CJ2
        (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp hJV₂_cont).continuousOn
    exact hc1.add hc2
  have hjet_eq : ∀ (q : ℝ × ℝ) (x : Plane2), x ∈ K →
      cimmJet X x + L₂ x q = cimmJet (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x := by
    intro q x hxK
    have hfun : threeParamVariation X 0 V₁ V₂ 0 q.1 q.2 = X + (q.1 • V₁ + q.2 • V₂) := by
      ext y c; simp [threeParamVariation_def, add_assoc]
    have hX_at := hX2_punc.contDiffAt (hU_open.mem_nhds (hKU hxK))
    have hV₁_at := hV₁.contDiffAt (x := x)
    have hV₂_at := hV₂.contDiffAt (x := x)
    have hcd1 : ContDiffAt ℝ 2 (q.1 • V₁) x := hV₁_at.const_smul q.1
    have hcd2 : ContDiffAt ℝ 2 (q.2 • V₂) x := hV₂_at.const_smul q.2
    have hcd12 : ContDiffAt ℝ 2 (q.1 • V₁ + q.2 • V₂) x := hcd1.add hcd2
    have ha1 := cimmJet_add hX_at hcd12
    have ha2 := cimmJet_add hcd1 hcd2
    have hs1 := cimmJet_smul hV₁_at q.1
    have hs2 := cimmJet_smul hV₂_at q.2
    rw [hfun, ha1, ha2, hs1, hs2]
    ext1 <;> simp [L₂]
  have hcross_ne : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) δ, ∀ x ∈ K,
      cjCross (cimmJet X x + L₂ x q).1 ≠ 0 := by
    intro q hq_mem x hxK h0
    have hp_lt : ‖((0 : ℝ), q)‖ < δ := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg q)]
      simpa [Metric.mem_ball, dist_zero_right] using hq_mem
    have hpos : m₀ ≤ areaDensity (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x :=
      hm₀_bd x hxK (0, q) hp_lt
    have hzero : areaDensity (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x = 0 := by
      rw [← cimmJet_area (X := threeParamVariation X 0 V₁ V₂ 0 q.1 q.2), ← hjet_eq q x hxK,
        cjArea_eq_norm, h0, norm_zero]
    linarith
  have hY_out : ∀ x ∉ K, ∀ q : ℝ × ℝ,
      threeParamVariation X 0 V₁ V₂ 0 q.1 q.2 =ᶠ[𝓝 x] X := by
    intro x hxK q
    have h1 : V₁ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hxK (Or.inl h)
    have h2 : V₂ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hxK (Or.inr h)
    filter_upwards [h1, h2] with y hy1 hy2
    simp [threeParamVariation_def, hy1, hy2]
  have hsnd_ball : ContinuousOn (Prod.snd : (ℝ × ℝ) × Plane2 → Plane2)
      (Metric.ball 0 δ ×ˢ K) := continuousOn_snd
  have hsnd_cb : ContinuousOn (Prod.snd : (ℝ × ℝ) × Plane2 → Plane2)
      (Metric.closedBall 0 (δ / 2) ×ˢ K) := continuousOn_snd
  have harg_cont : ContinuousOn (fun w : (ℝ × ℝ) × Plane2 ↦ cimmJet X w.2 + L₂ w.2 w.1)
      (Metric.ball 0 δ ×ˢ K) :=
    (hJX_cont.comp hsnd_ball (fun _ h ↦ h.2)).add
      ((hL₂_cont.comp hsnd_ball (fun _ h ↦ h.2)).clm_apply continuousOn_fst)
  have hInt_ball : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) δ,
      IntegrableOn (fun x ↦
        (twoMeanCurvature (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x - c₀) ^ 2 *
          areaDensity (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x) S₂ := by
    intro q hq_mem
    have hK_cont : ContinuousOn (fun x ↦ cjetHelfrich c₀ (cimmJet X x + L₂ x q)) K := by
      intro x hxK
      have hcd := (contDiffAt_cjetHelfrich c₀ (hcross_ne q hq_mem x hxK)).continuousAt
      have harg_x : ContinuousWithinAt (fun y ↦ cimmJet X y + L₂ y q) K x :=
        (harg_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun y hyK ↦ ⟨hq_mem, hyK⟩)) x hxK
      exact hcd.comp_continuousWithinAt (f := fun y ↦ cimmJet X y + L₂ y q) harg_x
    have hK_int : IntegrableOn (fun x ↦
        (twoMeanCurvature (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x - c₀) ^ 2 *
          areaDensity (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x) K := by
      refine (hK_cont.integrableOn_compact hK).congr_fun (fun x hxK ↦ ?_)
        hK.isClosed.measurableSet
      dsimp only
      rw [hjet_eq q x hxK, cimmJet_helfrich]
    have hSK_int : IntegrableOn (fun x ↦
        (twoMeanCurvature (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x - c₀) ^ 2 *
          areaDensity (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x) (S₂ \ K) := by
      refine (hIntCH.mono_set sdiff_subset).congr_fun (fun x hx ↦ ?_)
        (hS₂.diff hK.isClosed.measurableSet)
      have hje := congr_eventuallyEq_cimmJet (hY_out x hx.2 q)
      dsimp only
      rw [← cimmJet_helfrich, ← hje, cimmJet_helfrich]
    rw [← union_sdiff_cancel hKS₂]
    exact hK_int.union hSK_int
  let GH : (ℝ × ℝ) → Plane2 → ℝ := fun q x ↦
    cjetHelfrich c₀ (cimmJet X x + L₂ x q) - cjetHelfrich c₀ (cimmJet X x)
  let G'H : (ℝ × ℝ) → Plane2 → (ℝ × ℝ) →L[ℝ] ℝ := fun q x ↦
    (fderiv ℝ (cjetHelfrich c₀) (cimmJet X x + L₂ x q)).comp (L₂ x)
  have hGH_cont : ContinuousOn GH.uncurry (Metric.ball 0 δ ×ˢ K) := by
    have hsub : ContinuousOn (fun w : (ℝ × ℝ) × Plane2 ↦
        cjetHelfrich c₀ (cimmJet X w.2 + L₂ w.2 w.1)) (Metric.ball 0 δ ×ˢ K) := by
      intro w hw
      have hcd := (contDiffAt_cjetHelfrich c₀ (hcross_ne w.1 hw.1 w.2 hw.2)).continuousAt
      exact hcd.comp_continuousWithinAt
        (f := fun w : (ℝ × ℝ) × Plane2 ↦ cimmJet X w.2 + L₂ w.2 w.1) (harg_cont w hw)
    have h0 : ContinuousOn (fun w : (ℝ × ℝ) × Plane2 ↦ cjetHelfrich c₀ (cimmJet X w.2))
        (Metric.ball 0 δ ×ˢ K) := by
      intro w hw
      have h0c : cjCross (cimmJet X w.2).1 ≠ 0 := by
        simpa using hcross_ne 0 (Metric.mem_ball_self hδ) w.2 hw.2
      have hcd := (contDiffAt_cjetHelfrich c₀ h0c).continuousAt
      exact hcd.comp_continuousWithinAt (f := fun w : (ℝ × ℝ) × Plane2 ↦ cimmJet X w.2)
        ((hJX_cont.comp hsnd_ball (fun _ h ↦ h.2)) w hw)
    exact hsub.sub h0
  have hG'H_cont : ContinuousOn (fun w : (ℝ × ℝ) × Plane2 ↦ G'H w.1 w.2)
      (Metric.closedBall 0 (δ / 2) ×ˢ K) := by
    have hcb_ball : Metric.closedBall (0 : ℝ × ℝ) (δ / 2) ⊆ Metric.ball 0 δ :=
      Metric.closedBall_subset_ball (by linarith)
    have hfd : ContinuousOn (fun w : (ℝ × ℝ) × Plane2 ↦
        fderiv ℝ (cjetHelfrich c₀) (cimmJet X w.2 + L₂ w.2 w.1))
        (Metric.closedBall 0 (δ / 2) ×ˢ K) := by
      intro w hw
      have hw' : w ∈ Metric.ball (0 : ℝ × ℝ) δ ×ˢ K := ⟨hcb_ball hw.1, hw.2⟩
      have h1 := ((contDiffAt_cjetHelfrich c₀
        (hcross_ne w.1 hw'.1 w.2 hw'.2)).fderiv_right (m := 1) (by norm_num)).continuousAt
      exact h1.comp_continuousWithinAt
        (f := fun w : (ℝ × ℝ) × Plane2 ↦ cimmJet X w.2 + L₂ w.2 w.1)
        ((harg_cont.mono (prod_mono hcb_ball Subset.rfl)) w hw)
    exact hfd.clm_comp (hL₂_cont.comp hsnd_cb (fun _ h ↦ h.2))
  have hGH_deriv : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) δ, ∀ x ∈ K,
      HasFDerivAt (fun r ↦ GH r x) (G'H q x) q := by
    intro q hq_mem x hxK
    have hlin : HasFDerivAt (fun r ↦ cimmJet X x + L₂ x r) (L₂ x) q :=
      (L₂ x).hasFDerivAt.const_add (cimmJet X x)
    have hcf := ((contDiffAt_cjetHelfrich c₀ (hcross_ne q hq_mem x hxK)).differentiableAt
      (by norm_num)).hasFDerivAt.comp q hlin
    exact (hcf.sub_const (cjetHelfrich c₀ (cimmJet X x))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hGH_strict := hasStrictFDerivAt_setIntegral_compact_zero hK hδ hGH_cont hG'H_cont hGH_deriv
  have hF_ev : (fun q : ℝ × ℝ ↦
      helfrichEnergy κ c₀ S₂ (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2)) =ᶠ[𝓝 (0, 0)]
      fun q : ℝ × ℝ ↦ helfrichEnergy κ c₀ S₂ X + (κ / 2) * ∫ x in K, GH q x := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with q hq_mem
    have hK_q : IntegrableOn (fun x ↦
        (twoMeanCurvature (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x - c₀) ^ 2 *
          areaDensity (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x) K :=
      (hInt_ball q hq_mem).mono_set hKS₂
    have hK_X : IntegrableOn (fun x ↦ (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x) K :=
      hIntCH.mono_set hKS₂
    have hSK_q : IntegrableOn (fun x ↦
        (twoMeanCurvature (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x - c₀) ^ 2 *
          areaDensity (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x) (S₂ \ K) :=
      (hInt_ball q hq_mem).mono_set sdiff_subset
    have hSK_X : IntegrableOn (fun x ↦ (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x)
        (S₂ \ K) := hIntCH.mono_set sdiff_subset
    have hSK_eq : ∫ x in S₂ \ K,
        (twoMeanCurvature (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x - c₀) ^ 2 *
          areaDensity (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x =
        ∫ x in S₂ \ K, (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x := by
      refine setIntegral_congr_fun (hS₂.diff hK.isClosed.measurableSet) fun x hx ↦ ?_
      have hje := congr_eventuallyEq_cimmJet (hY_out x hx.2 q)
      rw [← cimmJet_helfrich, hje, cimmJet_helfrich]
    have hK_eq : (∫ x in K,
        (twoMeanCurvature (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x - c₀) ^ 2 *
          areaDensity (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2) x) -
        ∫ x in K, (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x = ∫ x in K, GH q x := by
      rw [← integral_sub hK_q hK_X]
      refine setIntegral_congr_fun hK.isClosed.measurableSet fun x hxK ↦ ?_
      dsimp only [GH]
      rw [← cimmJet_helfrich, ← cimmJet_helfrich, ← hjet_eq q x hxK]
    rw [helfrichEnergy_def, helfrichEnergy_def, ← union_sdiff_cancel hKS₂,
      setIntegral_union disjoint_sdiff_self_right (hS₂.diff hK.isClosed.measurableSet) hK_q hSK_q,
      setIntegral_union disjoint_sdiff_self_right (hS₂.diff hK.isClosed.measurableSet) hK_X hSK_X,
      hSK_eq]
    linear_combination (κ / 2) * hK_eq
  refine ⟨(κ / 2) • ∫ x in K, G'H 0 x, ?_, δ, hδ, hInt_ball⟩
  exact ((hGH_strict.hasFDerivAt.const_smul (κ / 2)).const_add
    (helfrichEnergy κ c₀ S₂ X)).congr_of_eventuallyEq hF_ev

end Papers.arxiv_2609_28278
