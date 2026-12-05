module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López,
   "Circles-foliated stationary surfaces of the Dirichlet energy", arXiv:2605.11646,
   https://arxiv.org/abs/2605.11646. Original paper copyright © 2026 Rafael López, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2605_11646.RevolutionFoliation

import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Anisotropic Mean Curvature of the Dirichlet Surface Energy

Anisotropic mean curvature `Λ` of the Dirichlet surface energy `F(ν₃) = 1 / ν₃ - ν₃` on canonical
`ParametricSurface` carriers: Wulff principal curvatures, singularity-free directional and vertical
anisotropic mean curvature definitions, denominator-free polynomial and principal-direction
(`\eqref{h2}`) characterizations, and Euclidean, homothety, and local diffeomorphism invariances.

## Main declarations

- `dirichletEnergyDensity`, `dirichletWulffInvCurv1`, `dirichletWulffInvCurv2`,
  `dirichletWulffInvCurv_formulas`.
- `dirichletAnisotropicMeanCurvatureDir`, `dirichletAnisotropicMeanCurvature`,
  `dirichletAnisotropicMeanCurvatureDir_eq_iff_poly`,
  `dirichletAnisotropicMeanCurvatureDir_h2_poly`,
  `dirichletAnisotropicMeanCurvatureDir_eq_h2`.
- `dirichletAnisotropicMeanCurvatureDir_add_const`,
  `dirichletAnisotropicMeanCurvatureDir_const_smul`,
  `dirichletAnisotropicMeanCurvatureDir_comp_isometry`,
  `dirichletAnisotropicMeanCurvature_comp_rotationZ`,
  `dirichletAnisotropicMeanCurvatureDir_comp_reparam`.

## Source correspondence

Corresponds to `arXiv:2605.11646`, Sections 1 (Equations (1)–(2)) and 2 (Equations (7), (8), (10)).
-/

public section

namespace Papers.arxiv_2605_11646

open Function Matrix ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Dirichlet Energy Density and Wulff Principal Curvatures -/

/-- **Dirichlet surface energy density** `F(ν₃) = 1 / ν₃ - ν₃`. -/
def dirichletEnergyDensity (ν₃ : ℝ) : ℝ := 1 / ν₃ - ν₃

/-- Defining formula for `dirichletEnergyDensity`. -/
theorem dirichletEnergyDensity_def (ν₃ : ℝ) : dirichletEnergyDensity ν₃ = 1 / ν₃ - ν₃ := by rfl

/-- Reciprocal first Wulff principal curvature `1 / μ₁(ν₃) = 2 / ν₃³` of the Dirichlet energy. -/
def dirichletWulffInvCurv1 (ν₃ : ℝ) : ℝ := 2 / ν₃ ^ 3

/-- Defining formula for `dirichletWulffInvCurv1`. -/
theorem dirichletWulffInvCurv1_def (ν₃ : ℝ) : dirichletWulffInvCurv1 ν₃ = 2 / ν₃ ^ 3 := by rfl

/-- Reciprocal second Wulff principal curvature `1 / μ₂(ν₃) = 2 / ν₃` of the Dirichlet energy. -/
def dirichletWulffInvCurv2 (ν₃ : ℝ) : ℝ := 2 / ν₃

/-- Defining formula for `dirichletWulffInvCurv2`. -/
theorem dirichletWulffInvCurv2_def (ν₃ : ℝ) : dirichletWulffInvCurv2 ν₃ = 2 / ν₃ := by rfl

/-- **Wulff principal curvature identities** for `F(ν₃) = 1 / ν₃ - ν₃`: whenever `ν₃ ≠ 0`,
`F(ν₃) - ν₃ F'(ν₃) = 2 / ν₃` and `(1 - ν₃²) F''(ν₃) + 2 / ν₃ = 2 / ν₃³`. -/
theorem dirichletWulffInvCurv_formulas {ν₃ : ℝ} (hν : ν₃ ≠ 0) :
    dirichletEnergyDensity ν₃ - ν₃ * deriv dirichletEnergyDensity ν₃ =
        dirichletWulffInvCurv2 ν₃ ∧
      (1 - ν₃ ^ 2) * deriv (deriv dirichletEnergyDensity) ν₃ + dirichletWulffInvCurv2 ν₃ =
        dirichletWulffInvCurv1 ν₃ := by
  have h1 : ∀ x : ℝ, x ≠ 0 → HasDerivAt dirichletEnergyDensity (-(x ^ 2)⁻¹ - 1) x := fun x hx ↦ by
    have hfun : dirichletEnergyDensity = (fun t : ℝ ↦ t⁻¹) - id := by
      funext t; simp [dirichletEnergyDensity_def]
    rw [hfun]
    exact (hasDerivAt_inv hx).sub (hasDerivAt_id x)
  have hd1 : deriv dirichletEnergyDensity ν₃ = -(ν₃ ^ 2)⁻¹ - 1 := (h1 ν₃ hν).deriv
  have hev : deriv dirichletEnergyDensity =ᶠ[𝓝 ν₃] fun x ↦ -(x ^ 2)⁻¹ - 1 := by
    filter_upwards [eventually_ne_nhds hν] with x hx
    exact (h1 x hx).deriv
  have h2 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)⁻¹ - 1) (2 / ν₃ ^ 3) ν₃ := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ν₃) ν₃ := by
      simpa using hasDerivAt_pow 2 ν₃
    have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * ν₃) / (ν₃ ^ 2) ^ 2) ν₃ :=
      hsq.inv (pow_ne_zero 2 hν)
    refine ((hinv.neg).sub (hasDerivAt_const ν₃ (1 : ℝ))).congr_deriv ?_
    field_simp [hν]; ring
  have hd2 : deriv (deriv dirichletEnergyDensity) ν₃ = 2 / ν₃ ^ 3 :=
    (h2.congr_of_eventuallyEq hev).deriv
  rw [dirichletEnergyDensity_def, dirichletWulffInvCurv1_def, dirichletWulffInvCurv2_def, hd1, hd2]
  constructor <;> (field_simp [hν]; ring)

/-! ### 2. Anisotropic Mean Curvature of the Dirichlet Energy -/

/-- **Directional anisotropic mean curvature** of the Dirichlet surface energy relative to an
anisotropy direction `e : ℝ³`: `(4 / νe) H + (2 / νe³) (cᵀ II c)`, where `νe = ⟪ν, e⟫` and
`c = I⁻¹ z` with `z_i = ⟪∂_i σ, e⟫`. Singularity-free at `νe = ±1`. -/
def dirichletAnisotropicMeanCurvatureDir (e : ℝ³) (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  let νe := inner ℝ (unitNormal σ p) e
  let gInv := (firstFundForm σ p)⁻¹
  let II := secondFundFormMat σ p
  let z : Fin 2 → ℝ := fun i ↦ inner ℝ (paramTangent σ p i) e
  let c : Fin 2 → ℝ := gInv *ᵥ z
  (4 / νe) * meanCurvature σ p + (2 / νe ^ 3) * (c ⬝ᵥ (II *ᵥ c))

/-- Defining formula for `dirichletAnisotropicMeanCurvatureDir`. -/
theorem dirichletAnisotropicMeanCurvatureDir_def (e : ℝ³) (σ : ℝ² → ℝ³) (p : ℝ²) :
    dirichletAnisotropicMeanCurvatureDir e σ p =
      let νe := inner ℝ (unitNormal σ p) e
      let gInv := (firstFundForm σ p)⁻¹
      let II := secondFundFormMat σ p
      let z : Fin 2 → ℝ := fun i ↦ inner ℝ (paramTangent σ p i) e
      let c : Fin 2 → ℝ := gInv *ᵥ z
      (4 / νe) * meanCurvature σ p + (2 / νe ^ 3) * (c ⬝ᵥ (II *ᵥ c)) := by rfl

/-- **Anisotropic mean curvature `Λ`** of the Dirichlet surface energy `F(ν₃) = 1 / ν₃ - ν₃` along
the vertical axis `e₂ = (0, 0, 1)`. -/
def dirichletAnisotropicMeanCurvature (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  dirichletAnisotropicMeanCurvatureDir (EuclideanSpace.single 2 1) σ p

/-- Defining formula for `dirichletAnisotropicMeanCurvature`. -/
theorem dirichletAnisotropicMeanCurvature_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    dirichletAnisotropicMeanCurvature σ p =
      dirichletAnisotropicMeanCurvatureDir (EuclideanSpace.single 2 1) σ p := by rfl

/-! ### 3. Denominator-Free Polynomial Characterization and `\eqref{h2}` Equivalence -/

private lemma firstFundForm_inv_mulVec {σ : ℝ² → ℝ³} {p : ℝ²} (z : Fin 2 → ℝ) :
    ((firstFundForm σ p)⁻¹ *ᵥ z) 0 =
        (firstFundForm σ p).det⁻¹ *
          (firstFundForm σ p 1 1 * z 0 - firstFundForm σ p 0 1 * z 1) ∧
      ((firstFundForm σ p)⁻¹ *ᵥ z) 1 =
        (firstFundForm σ p).det⁻¹ *
          (-firstFundForm σ p 0 1 * z 0 + firstFundForm σ p 0 0 * z 1) := by
  have hsymm : firstFundForm σ p 1 0 = firstFundForm σ p 0 1 := (firstFundForm_isSymm σ p).apply 0 1
  have hinv : (firstFundForm σ p)⁻¹ = (firstFundForm σ p).det⁻¹ • (firstFundForm σ p).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv, Matrix.smul_mulVec, Matrix.adjugate_fin_two]
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hsymm]

private lemma secondFundFormMat_apply_eq_div_norm (σ : ℝ² → ℝ³) (p : ℝ²) (i j : Fin 2) :
    secondFundFormMat σ p i j =
      ‖normalCross σ p‖⁻¹ * inner ℝ (paramSecondDeriv σ p i j) (normalCross σ p) := by
  rw [secondFundFormMat_apply, unitNormal_def, real_inner_smul_right]

private lemma quad_firstFundForm_inv_eq {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p)
    (hnc : normalCross σ p ≠ 0) (z : Fin 2 → ℝ) :
    ((firstFundForm σ p)⁻¹ *ᵥ z) ⬝ᵥ (secondFundFormMat σ p *ᵥ ((firstFundForm σ p)⁻¹ *ᵥ z)) =
      ((firstFundForm σ p 1 1 * z 0 - firstFundForm σ p 0 1 * z 1) ^ 2 *
          inner ℝ (paramSecondDeriv σ p 0 0) (normalCross σ p) +
        2 * (firstFundForm σ p 1 1 * z 0 - firstFundForm σ p 0 1 * z 1) *
          (-firstFundForm σ p 0 1 * z 0 + firstFundForm σ p 0 0 * z 1) *
          inner ℝ (paramSecondDeriv σ p 0 1) (normalCross σ p) +
        (-firstFundForm σ p 0 1 * z 0 + firstFundForm σ p 0 0 * z 1) ^ 2 *
          inner ℝ (paramSecondDeriv σ p 1 1) (normalCross σ p)) /
        ((firstFundForm σ p).det ^ 2 * ‖normalCross σ p‖) := by
  have hN_ne : ‖normalCross σ p‖ ≠ 0 := norm_ne_zero_iff.mpr hnc
  have hdet_ne : (firstFundForm σ p).det ≠ 0 := ((isUnit_firstFundForm_det_iff σ p).mpr hnc).ne_zero
  have hIIsymm : secondFundFormMat σ p 1 0 = secondFundFormMat σ p 0 1 :=
    (secondFundFormMat_isSymm hσ).apply 0 1
  have hc := firstFundForm_inv_mulVec (σ := σ) (p := p) z
  have hdot : ∀ c : Fin 2 → ℝ, c ⬝ᵥ (secondFundFormMat σ p *ᵥ c) =
      c 0 ^ 2 * secondFundFormMat σ p 0 0 + 2 * c 0 * c 1 * secondFundFormMat σ p 0 1 +
        c 1 ^ 2 * secondFundFormMat σ p 1 1 := fun c ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hIIsymm]; ring
  rw [hdot, hc.1, hc.2, secondFundFormMat_apply_eq_div_norm, secondFundFormMat_apply_eq_div_norm,
    secondFundFormMat_apply_eq_div_norm]
  field_simp [hN_ne, hdet_ne]

/-- **Universal denominator-free polynomial characterization of `Λ`.** At any `C²` regular point
with `Ne = ⟪N, e⟫ ≠ 0`, `dirichletAnisotropicMeanCurvatureDir e σ p = Λ` holds if and only if
`Λ Ne³ det G = 2 Ne² (G₁₁ h₀₀ - 2 G₀₁ h₀₁ + G₀₀ h₁₁) + 2 (w₀² h₀₀ + 2 w₀ w₁ h₀₁ + w₁² h₁₁)`
where `w₀ = G₁₁ z₀ - G₀₁ z₁` and `w₁ = -G₀₁ z₀ + G₀₀ z₁`. -/
theorem dirichletAnisotropicMeanCurvatureDir_eq_iff_poly {e : ℝ³} {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0)
    (hne : inner ℝ (normalCross σ p) e ≠ 0) (Λ : ℝ) :
    dirichletAnisotropicMeanCurvatureDir e σ p = Λ ↔
      Λ * inner ℝ (normalCross σ p) e ^ 3 * (firstFundForm σ p).det =
        2 * inner ℝ (normalCross σ p) e ^ 2 *
            (firstFundForm σ p 1 1 * inner ℝ (paramSecondDeriv σ p 0 0) (normalCross σ p) -
              2 * firstFundForm σ p 0 1 * inner ℝ (paramSecondDeriv σ p 0 1) (normalCross σ p) +
              firstFundForm σ p 0 0 * inner ℝ (paramSecondDeriv σ p 1 1) (normalCross σ p)) +
          2 * ((firstFundForm σ p 1 1 * inner ℝ (paramTangent σ p 0) e -
                firstFundForm σ p 0 1 * inner ℝ (paramTangent σ p 1) e) ^ 2 *
              inner ℝ (paramSecondDeriv σ p 0 0) (normalCross σ p) +
            2 * (firstFundForm σ p 1 1 * inner ℝ (paramTangent σ p 0) e -
                firstFundForm σ p 0 1 * inner ℝ (paramTangent σ p 1) e) *
              (-firstFundForm σ p 0 1 * inner ℝ (paramTangent σ p 0) e +
                firstFundForm σ p 0 0 * inner ℝ (paramTangent σ p 1) e) *
              inner ℝ (paramSecondDeriv σ p 0 1) (normalCross σ p) +
            (-firstFundForm σ p 0 1 * inner ℝ (paramTangent σ p 0) e +
                firstFundForm σ p 0 0 * inner ℝ (paramTangent σ p 1) e) ^ 2 *
              inner ℝ (paramSecondDeriv σ p 1 1) (normalCross σ p)) := by
  have hN_ne : ‖normalCross σ p‖ ≠ 0 := norm_ne_zero_iff.mpr hnc
  have hdet_eq : (firstFundForm σ p).det = ‖normalCross σ p‖ ^ 2 :=
    firstFundForm_det_eq_norm_sq_normalCross σ p
  have hdet_ne : (firstFundForm σ p).det ≠ 0 :=
    ((isUnit_firstFundForm_det_iff σ p).mpr hnc).ne_zero
  have hGsymm : firstFundForm σ p 1 0 = firstFundForm σ p 0 1 :=
    (firstFundForm_isSymm σ p).apply 0 1
  have hGdet_coord :
      firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - firstFundForm σ p 0 1 ^ 2 =
        (firstFundForm σ p).det := by
    rw [Matrix.det_fin_two, hGsymm]; ring
  have hνe : inner ℝ (unitNormal σ p) e = ‖normalCross σ p‖⁻¹ * inner ℝ (normalCross σ p) e := by
    rw [unitNormal_def, real_inner_smul_left]
  have hH : meanCurvature σ p =
      (firstFundForm σ p 1 1 * inner ℝ (paramSecondDeriv σ p 0 0) (normalCross σ p) -
          2 * firstFundForm σ p 0 1 * inner ℝ (paramSecondDeriv σ p 0 1) (normalCross σ p) +
          firstFundForm σ p 0 0 * inner ℝ (paramSecondDeriv σ p 1 1) (normalCross σ p)) /
        (2 * ‖normalCross σ p‖ * (firstFundForm σ p).det) := by
    have hdiv := meanCurvature_eq_div_symm hσ hnc
    dsimp only at hdiv
    rw [hdiv, hGdet_coord, secondFundFormMat_apply_eq_div_norm,
      secondFundFormMat_apply_eq_div_norm, secondFundFormMat_apply_eq_div_norm]
    field_simp [hN_ne, hdet_ne]
  have hquad := quad_firstFundForm_inv_eq hσ hnc (fun i ↦ inner ℝ (paramTangent σ p i) e)
  have hval : dirichletAnisotropicMeanCurvatureDir e σ p =
      (2 * inner ℝ (normalCross σ p) e ^ 2 *
          (firstFundForm σ p 1 1 * inner ℝ (paramSecondDeriv σ p 0 0) (normalCross σ p) -
            2 * firstFundForm σ p 0 1 * inner ℝ (paramSecondDeriv σ p 0 1) (normalCross σ p) +
            firstFundForm σ p 0 0 * inner ℝ (paramSecondDeriv σ p 1 1) (normalCross σ p)) +
        2 * ((firstFundForm σ p 1 1 * inner ℝ (paramTangent σ p 0) e -
              firstFundForm σ p 0 1 * inner ℝ (paramTangent σ p 1) e) ^ 2 *
            inner ℝ (paramSecondDeriv σ p 0 0) (normalCross σ p) +
          2 * (firstFundForm σ p 1 1 * inner ℝ (paramTangent σ p 0) e -
              firstFundForm σ p 0 1 * inner ℝ (paramTangent σ p 1) e) *
            (-firstFundForm σ p 0 1 * inner ℝ (paramTangent σ p 0) e +
              firstFundForm σ p 0 0 * inner ℝ (paramTangent σ p 1) e) *
            inner ℝ (paramSecondDeriv σ p 0 1) (normalCross σ p) +
          (-firstFundForm σ p 0 1 * inner ℝ (paramTangent σ p 0) e +
              firstFundForm σ p 0 0 * inner ℝ (paramTangent σ p 1) e) ^ 2 *
            inner ℝ (paramSecondDeriv σ p 1 1) (normalCross σ p))) /
      (inner ℝ (normalCross σ p) e ^ 3 * (firstFundForm σ p).det) := by
    rw [dirichletAnisotropicMeanCurvatureDir_def]
    dsimp only
    rw [hνe, hH, hquad, hdet_eq]
    field_simp [hN_ne, hne]; ring
  rw [hval, div_eq_iff (mul_ne_zero (pow_ne_zero 3 hne) hdet_ne), eq_comm, ← mul_assoc]

private lemma lagrange_tangent_projection_sq {e X₀ X₁ : ℝ³} (he : ‖e‖ = 1) :
    (inner ℝ X₀ X₀ * inner ℝ X₁ X₁ - inner ℝ X₀ X₁ ^ 2) -
        inner ℝ (toLp 2 (ofLp X₀ ⨯₃ ofLp X₁)) e ^ 2 =
      inner ℝ X₁ X₁ * inner ℝ X₀ e ^ 2 - 2 * inner ℝ X₀ X₁ * inner ℝ X₀ e * inner ℝ X₁ e +
        inner ℝ X₀ X₀ * inner ℝ X₁ e ^ 2 := by
  have hesq : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq e
    rw [he, one_pow, Fin.sum_univ_three] at h
    linarith
  have hinner : ∀ u v : ℝ³, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hN0 : (toLp 2 (ofLp X₀ ⨯₃ ofLp X₁) : ℝ³) 0 = X₀ 1 * X₁ 2 - X₀ 2 * X₁ 1 := by
    simp [cross_apply]
  have hN1 : (toLp 2 (ofLp X₀ ⨯₃ ofLp X₁) : ℝ³) 1 = X₀ 2 * X₁ 0 - X₀ 0 * X₁ 2 := by
    simp [cross_apply]
  have hN2 : (toLp 2 (ofLp X₀ ⨯₃ ofLp X₁) : ℝ³) 2 = X₀ 0 * X₁ 1 - X₀ 1 * X₁ 0 := by
    simp [cross_apply]
  rw [hinner X₀ X₀, hinner X₀ X₁, hinner X₁ X₁, hinner X₀ e, hinner X₁ e, hinner _ e,
    hN0, hN1, hN2]
  linear_combination
    -((X₀ 1 * X₁ 2 - X₀ 2 * X₁ 1) ^ 2 + (X₀ 2 * X₁ 0 - X₀ 0 * X₁ 2) ^ 2 +
      (X₀ 0 * X₁ 1 - X₀ 1 * X₁ 0) ^ 2) * hesq

private lemma dirichlet_h2_poly_algebra {g00 g01 g11 d Ne h00 h01 h11 z0 z1 Λ : ℝ}
    (hdet : d = g00 * g11 - g01 ^ 2)
    (hlag : d - Ne ^ 2 = g11 * z0 ^ 2 - 2 * g01 * z0 * z1 + g00 * z1 ^ 2) :
    d * (Λ * Ne ^ 3 * (d - Ne ^ 2) -
        (2 * ((g11 * z0 - g01 * z1) ^ 2 * h00 +
            2 * (g11 * z0 - g01 * z1) * (-g01 * z0 + g00 * z1) * h01 +
            (-g01 * z0 + g00 * z1) ^ 2 * h11) +
          2 * Ne ^ 2 * (z1 ^ 2 * h00 - 2 * z0 * z1 * h01 + z0 ^ 2 * h11))) =
      (d - Ne ^ 2) * (Λ * Ne ^ 3 * d -
        (2 * Ne ^ 2 * (g11 * h00 - 2 * g01 * h01 + g00 * h11) +
          2 * ((g11 * z0 - g01 * z1) ^ 2 * h00 +
            2 * (g11 * z0 - g01 * z1) * (-g01 * z0 + g00 * z1) * h01 +
            (-g01 * z0 + g00 * z1) ^ 2 * h11))) := by
  have h1 : g11 * (d - Ne ^ 2) = (g11 * z0 - g01 * z1) ^ 2 + d * z1 ^ 2 := by
    rw [hlag, hdet]; ring
  have h2 : -g01 * (d - Ne ^ 2) =
      (g11 * z0 - g01 * z1) * (-g01 * z0 + g00 * z1) - d * z0 * z1 := by
    rw [hlag, hdet]; ring
  have h3 : g00 * (d - Ne ^ 2) = (-g01 * z0 + g00 * z1) ^ 2 + d * z0 ^ 2 := by
    rw [hlag, hdet]; ring
  linear_combination 2 * Ne ^ 2 * h00 * h1 + 4 * Ne ^ 2 * h01 * h2 + 2 * Ne ^ 2 * h11 * h3

private lemma firstFundForm_det_sub_inner_sq {e : ℝ³} (he : ‖e‖ = 1) (σ : ℝ² → ℝ³) (p : ℝ²) :
    (firstFundForm σ p).det - inner ℝ (normalCross σ p) e ^ 2 =
      firstFundForm σ p 1 1 * inner ℝ (paramTangent σ p 0) e ^ 2 -
        2 * firstFundForm σ p 0 1 * inner ℝ (paramTangent σ p 0) e *
          inner ℝ (paramTangent σ p 1) e +
        firstFundForm σ p 0 0 * inner ℝ (paramTangent σ p 1) e ^ 2 := by
  have hdet : (firstFundForm σ p).det =
      firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - firstFundForm σ p 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, (firstFundForm_isSymm σ p).apply 0 1]; ring
  rw [hdet]
  simpa only [normalCross_def, firstFundForm_apply] using
    lagrange_tangent_projection_sq he (X₀ := paramTangent σ p 0) (X₁ := paramTangent σ p 1)

/-- **Polynomial form of `\eqref{h2}` / `\eqref{h3}`.** For any unit vector `e` (`‖e‖ = 1`),
`dirichletAnisotropicMeanCurvatureDir e σ p = Λ` implies the principal-direction polynomial
identity (valid even at critical points `G.det = Ne ^ 2`). -/
theorem dirichletAnisotropicMeanCurvatureDir_h2_poly {e : ℝ³} (he : ‖e‖ = 1) {σ : ℝ² → ℝ³}
    {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0)
    (hne : inner ℝ (normalCross σ p) e ≠ 0) {Λ : ℝ}
    (hΛ : dirichletAnisotropicMeanCurvatureDir e σ p = Λ) :
    Λ * inner ℝ (normalCross σ p) e ^ 3 *
        ((firstFundForm σ p).det - inner ℝ (normalCross σ p) e ^ 2) =
      2 * ((firstFundForm σ p 1 1 * inner ℝ (paramTangent σ p 0) e -
              firstFundForm σ p 0 1 * inner ℝ (paramTangent σ p 1) e) ^ 2 *
            inner ℝ (paramSecondDeriv σ p 0 0) (normalCross σ p) +
          2 * (firstFundForm σ p 1 1 * inner ℝ (paramTangent σ p 0) e -
              firstFundForm σ p 0 1 * inner ℝ (paramTangent σ p 1) e) *
            (-firstFundForm σ p 0 1 * inner ℝ (paramTangent σ p 0) e +
              firstFundForm σ p 0 0 * inner ℝ (paramTangent σ p 1) e) *
            inner ℝ (paramSecondDeriv σ p 0 1) (normalCross σ p) +
          (-firstFundForm σ p 0 1 * inner ℝ (paramTangent σ p 0) e +
              firstFundForm σ p 0 0 * inner ℝ (paramTangent σ p 1) e) ^ 2 *
            inner ℝ (paramSecondDeriv σ p 1 1) (normalCross σ p)) +
        2 * inner ℝ (normalCross σ p) e ^ 2 *
          (inner ℝ (paramTangent σ p 1) e ^ 2 *
              inner ℝ (paramSecondDeriv σ p 0 0) (normalCross σ p) -
            2 * inner ℝ (paramTangent σ p 0) e * inner ℝ (paramTangent σ p 1) e *
              inner ℝ (paramSecondDeriv σ p 0 1) (normalCross σ p) +
            inner ℝ (paramTangent σ p 0) e ^ 2 *
              inner ℝ (paramSecondDeriv σ p 1 1) (normalCross σ p)) := by
  have hpoly := (dirichletAnisotropicMeanCurvatureDir_eq_iff_poly hσ hnc hne Λ).mp hΛ
  have hdet_coord : (firstFundForm σ p).det =
      firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - firstFundForm σ p 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, (firstFundForm_isSymm σ p).apply 0 1]; ring
  have hid := dirichlet_h2_poly_algebra
    (h00 := inner ℝ (paramSecondDeriv σ p 0 0) (normalCross σ p))
    (h01 := inner ℝ (paramSecondDeriv σ p 0 1) (normalCross σ p))
    (h11 := inner ℝ (paramSecondDeriv σ p 1 1) (normalCross σ p))
    (Λ := Λ) hdet_coord (firstFundForm_det_sub_inner_sq he σ p)
  have hdet_ne : (firstFundForm σ p).det ≠ 0 :=
    ((isUnit_firstFundForm_det_iff σ p).mpr hnc).ne_zero
  rw [sub_eq_zero.mpr hpoly, mul_zero] at hid
  exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left hdet_ne)

/-- **Exact equivalence with `\eqref{h2}`.** When `‖e‖ = 1`, `normalCross σ p ≠ 0`, `νe ≠ 0`, and
`νe² ≠ 1`, `dirichletAnisotropicMeanCurvatureDir e σ p = Λ` is equivalent to
`Λ νe³ (1 - νe²) = 2 (h(E₁, E₁) + νe² h(E₂, E₂))`, where `E₁` has tangent coordinates `c₁ = G⁻¹ z`
and `E₂ = ν × E₁` has tangent coordinates `c₂ = ‖N‖⁻¹ (-z₁, z₀)`. -/
theorem dirichletAnisotropicMeanCurvatureDir_eq_h2 {e : ℝ³} (he : ‖e‖ = 1) {σ : ℝ² → ℝ³}
    {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0)
    (hν : inner ℝ (unitNormal σ p) e ≠ 0) (hν1 : inner ℝ (unitNormal σ p) e ^ 2 ≠ 1) (Λ : ℝ) :
    let νe := inner ℝ (unitNormal σ p) e
    let G := firstFundForm σ p
    let II := secondFundFormMat σ p
    let z : Fin 2 → ℝ := fun i ↦ inner ℝ (paramTangent σ p i) e
    let c₁ : Fin 2 → ℝ := G⁻¹ *ᵥ z
    let c₂ : Fin 2 → ℝ := ‖normalCross σ p‖⁻¹ • ![-z 1, z 0]
    dirichletAnisotropicMeanCurvatureDir e σ p = Λ ↔
      Λ * νe ^ 3 * (1 - νe ^ 2) =
        2 * (c₁ ⬝ᵥ (II *ᵥ c₁) + νe ^ 2 * (c₂ ⬝ᵥ (II *ᵥ c₂))) := by
  intro νe G II z c₁ c₂
  have hN_ne : ‖normalCross σ p‖ ≠ 0 := norm_ne_zero_iff.mpr hnc
  have hdet_eq : (firstFundForm σ p).det = ‖normalCross σ p‖ ^ 2 :=
    firstFundForm_det_eq_norm_sq_normalCross σ p
  have hdet_ne : (firstFundForm σ p).det ≠ 0 :=
    ((isUnit_firstFundForm_det_iff σ p).mpr hnc).ne_zero
  have hνe_eq : inner ℝ (unitNormal σ p) e =
      ‖normalCross σ p‖⁻¹ * inner ℝ (normalCross σ p) e := by
    rw [unitNormal_def, real_inner_smul_left]
  have hne : inner ℝ (normalCross σ p) e ≠ 0 := fun h ↦
    hν (by rw [hνe_eq, h, mul_zero])
  have hsub_ne : (firstFundForm σ p).det - inner ℝ (normalCross σ p) e ^ 2 ≠ 0 := fun h ↦ hν1 (by
    rw [hνe_eq, mul_pow, inv_pow, ← hdet_eq]
    have hNe_sq : inner ℝ (normalCross σ p) e ^ 2 = (firstFundForm σ p).det := by linarith
    rw [hNe_sq, inv_mul_cancel₀ hdet_ne])
  have hIIsymm : secondFundFormMat σ p 1 0 = secondFundFormMat σ p 0 1 :=
    (secondFundFormMat_isSymm hσ).apply 0 1
  have hq1 : c₁ ⬝ᵥ (II *ᵥ c₁) = _ := quad_firstFundForm_inv_eq hσ hnc z
  have hq2 : c₂ ⬝ᵥ (II *ᵥ c₂) =
      (z 1 ^ 2 * inner ℝ (paramSecondDeriv σ p 0 0) (normalCross σ p) -
        2 * z 0 * z 1 * inner ℝ (paramSecondDeriv σ p 0 1) (normalCross σ p) +
        z 0 ^ 2 * inner ℝ (paramSecondDeriv σ p 1 1) (normalCross σ p)) /
        ((firstFundForm σ p).det * ‖normalCross σ p‖) := by
    have hdot : c₂ ⬝ᵥ (II *ᵥ c₂) =
        c₂ 0 ^ 2 * secondFundFormMat σ p 0 0 + 2 * c₂ 0 * c₂ 1 * secondFundFormMat σ p 0 1 +
          c₂ 1 ^ 2 * secondFundFormMat σ p 1 1 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, II, hIIsymm]; ring
    rw [hdot]
    simp only [c₂, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      secondFundFormMat_apply_eq_div_norm, hdet_eq]
    field_simp [hN_ne]; ring
  have hscale :
      Λ * νe ^ 3 * (1 - νe ^ 2) = 2 * (c₁ ⬝ᵥ (II *ᵥ c₁) + νe ^ 2 * (c₂ ⬝ᵥ (II *ᵥ c₂))) ↔
      Λ * inner ℝ (normalCross σ p) e ^ 3 *
          ((firstFundForm σ p).det - inner ℝ (normalCross σ p) e ^ 2) =
        2 * ((firstFundForm σ p 1 1 * z 0 - firstFundForm σ p 0 1 * z 1) ^ 2 *
              inner ℝ (paramSecondDeriv σ p 0 0) (normalCross σ p) +
            2 * (firstFundForm σ p 1 1 * z 0 - firstFundForm σ p 0 1 * z 1) *
              (-firstFundForm σ p 0 1 * z 0 + firstFundForm σ p 0 0 * z 1) *
              inner ℝ (paramSecondDeriv σ p 0 1) (normalCross σ p) +
            (-firstFundForm σ p 0 1 * z 0 + firstFundForm σ p 0 0 * z 1) ^ 2 *
              inner ℝ (paramSecondDeriv σ p 1 1) (normalCross σ p)) +
          2 * inner ℝ (normalCross σ p) e ^ 2 *
            (z 1 ^ 2 * inner ℝ (paramSecondDeriv σ p 0 0) (normalCross σ p) -
              2 * z 0 * z 1 * inner ℝ (paramSecondDeriv σ p 0 1) (normalCross σ p) +
              z 0 ^ 2 * inner ℝ (paramSecondDeriv σ p 1 1) (normalCross σ p)) := by
    change Λ * inner ℝ (unitNormal σ p) e ^ 3 * (1 - inner ℝ (unitNormal σ p) e ^ 2) =
      2 * (c₁ ⬝ᵥ (II *ᵥ c₁) + inner ℝ (unitNormal σ p) e ^ 2 * (c₂ ⬝ᵥ (II *ᵥ c₂))) ↔ _
    rw [hνe_eq, hq1, hq2, hdet_eq]
    constructor <;> intro h
    · have h' := congrArg (· * ‖normalCross σ p‖ ^ 5) h
      field_simp [hN_ne] at h' ⊢; linarith
    · field_simp [hN_ne]; linarith
  rw [hscale, dirichletAnisotropicMeanCurvatureDir_eq_iff_poly hσ hnc hne Λ]
  have hdet_coord : (firstFundForm σ p).det =
      firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - firstFundForm σ p 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, (firstFundForm_isSymm σ p).apply 0 1]; ring
  have hid := dirichlet_h2_poly_algebra
    (h00 := inner ℝ (paramSecondDeriv σ p 0 0) (normalCross σ p))
    (h01 := inner ℝ (paramSecondDeriv σ p 0 1) (normalCross σ p))
    (h11 := inner ℝ (paramSecondDeriv σ p 1 1) (normalCross σ p))
    (Λ := Λ) hdet_coord (firstFundForm_det_sub_inner_sq he σ p)
  constructor <;> intro h
  · rw [sub_eq_zero.mpr h, mul_zero] at hid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left hdet_ne)
  · rw [sub_eq_zero.mpr h, mul_zero] at hid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid.symm).resolve_left hsub_ne)

/-! ### 4. Euclidean, Scaling, and Reparametrization Invariances -/

/-- Translation invariance of `dirichletAnisotropicMeanCurvatureDir`. -/
theorem dirichletAnisotropicMeanCurvatureDir_add_const (e : ℝ³) (σ : ℝ² → ℝ³) (c : ℝ³) (p : ℝ²) :
    dirichletAnisotropicMeanCurvatureDir e (fun q ↦ σ q + c) p =
      dirichletAnisotropicMeanCurvatureDir e σ p := by
  simp only [dirichletAnisotropicMeanCurvatureDir_def, unitNormal_add_const,
    firstFundForm_add_const, secondFundFormMat_add_const, paramTangent_add_const,
    meanCurvature_add_const]

private lemma matrix_fin_two_inv_smul {a : ℝ} (ha : a ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (a • M)⁻¹ = a⁻¹ • M⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv, Matrix.det_smul,
    Fintype.card_fin]
  ext i j
  fin_cases i <;> fin_cases j <;> (simp [Matrix.adjugate_fin_two]; field_simp [ha])

/-- Homothety scaling law of `dirichletAnisotropicMeanCurvatureDir`: scaling `σ` by `c ≠ 0`
scales `Λ` by `c⁻¹`. -/
theorem dirichletAnisotropicMeanCurvatureDir_const_smul {c : ℝ} (hc : c ≠ 0) (e : ℝ³)
    (σ : ℝ² → ℝ³) (p : ℝ²) :
    dirichletAnisotropicMeanCurvatureDir e (fun q ↦ c • σ q) p =
      c⁻¹ * dirichletAnisotropicMeanCurvatureDir e σ p := by
  rw [dirichletAnisotropicMeanCurvatureDir_def, dirichletAnisotropicMeanCurvatureDir_def]
  dsimp only
  rw [unitNormal_const_smul hc, firstFundForm_const_smul hc, secondFundFormMat_const_smul hc,
    meanCurvature_const_smul hc, matrix_fin_two_inv_smul (pow_ne_zero 2 hc)]
  have hz : (fun i ↦ inner ℝ (paramTangent (fun q ↦ c • σ q) p i) e) =
      c • fun i ↦ inner ℝ (paramTangent σ p i) e := by
    ext i; simp [paramTangent_const_smul hc, real_inner_smul_left]
  rw [hz, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp [hc]

/-- Equivariance of `dirichletAnisotropicMeanCurvatureDir` under orientation-preserving linear
isometries. -/
theorem dirichletAnisotropicMeanCurvatureDir_comp_isometry (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (e : ℝ³) (σ : ℝ² → ℝ³) (p : ℝ²) :
    dirichletAnisotropicMeanCurvatureDir (Q e) (Q ∘ σ) p =
      dirichletAnisotropicMeanCurvatureDir e σ p := by
  simp only [dirichletAnisotropicMeanCurvatureDir_def, unitNormal_comp_isometry Q hQ,
    firstFundForm_comp_isometry Q, secondFundFormMat_comp_isometry Q hQ,
    paramTangent_comp_isometry Q, meanCurvature_comp_isometry Q hQ, Q.inner_map_map]

/-- Vertical-axis rotation invariance of `dirichletAnisotropicMeanCurvature`. -/
theorem dirichletAnisotropicMeanCurvature_comp_rotationZ (θ : ℝ) (σ : ℝ² → ℝ³) (p : ℝ²) :
    dirichletAnisotropicMeanCurvature (rotationZ θ ∘ σ) p =
      dirichletAnisotropicMeanCurvature σ p := by
  have he2 : rotationZ θ (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
    ext k; fin_cases k <;> simp [rotationZ_apply_zero, rotationZ_apply_one, rotationZ_apply_two]
  rw [dirichletAnisotropicMeanCurvature_def, dirichletAnisotropicMeanCurvature_def]
  simpa only [he2] using dirichletAnisotropicMeanCurvatureDir_comp_isometry (rotationZ θ)
    (rotationZ_preserves_cross θ) (EuclideanSpace.single 2 1) σ p

private lemma quad_conj_reparam {G II J : Matrix (Fin 2) (Fin 2) ℝ} (hG : IsUnit G.det)
    (hJ : IsUnit J.det) (z : Fin 2 → ℝ) :
    let c' := (Jᵀ * G * J)⁻¹ *ᵥ (Jᵀ *ᵥ z)
    let c := G⁻¹ *ᵥ z
    c' ⬝ᵥ ((Jᵀ * II * J) *ᵥ c') = c ⬝ᵥ (II *ᵥ c) := by
  intro c' c
  have hJT : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
  have hinv : (Jᵀ * G * J)⁻¹ = J⁻¹ * G⁻¹ * Jᵀ⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    calc
      (J⁻¹ * G⁻¹ * Jᵀ⁻¹) * (Jᵀ * G * J)
        = J⁻¹ * (G⁻¹ * ((Jᵀ⁻¹ * Jᵀ) * G)) * J := by simp only [Matrix.mul_assoc]
      _ = J⁻¹ * (G⁻¹ * G) * J := by rw [Matrix.nonsing_inv_mul _ hJT, Matrix.one_mul]
      _ = J⁻¹ * J := by rw [Matrix.nonsing_inv_mul _ hG, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ hJ
  have hc' : c' = J⁻¹ *ᵥ c := by
    change (Jᵀ * G * J)⁻¹ *ᵥ (Jᵀ *ᵥ z) = J⁻¹ *ᵥ (G⁻¹ *ᵥ z)
    rw [hinv, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hJT, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hJc : J *ᵥ (J⁻¹ *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJ, Matrix.one_mulVec]
  calc
    c' ⬝ᵥ ((Jᵀ * II * J) *ᵥ c')
      = (J⁻¹ *ᵥ c) ⬝ᵥ (Jᵀ *ᵥ (II *ᵥ (J *ᵥ (J⁻¹ *ᵥ c)))) := by
        rw [hc', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (J⁻¹ *ᵥ c) ⬝ᵥ (Jᵀ *ᵥ (II *ᵥ c)) := by rw [hJc]
    _ = (J *ᵥ (J⁻¹ *ᵥ c)) ⬝ᵥ (II *ᵥ c) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = c ⬝ᵥ (II *ᵥ c) := by rw [hJc]

/-- **Reparametrization invariance** of `dirichletAnisotropicMeanCurvatureDir` under any local
`C²` diffeomorphism `φ : ℝ² → ℝ²` (both orientation-preserving and orientation-reversing). -/
theorem dirichletAnisotropicMeanCurvatureDir_comp_reparam {e : ℝ³} {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²}
    {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det ≠ 0) :
    dirichletAnisotropicMeanCurvatureDir e (σ ∘ φ) p =
      dirichletAnisotropicMeanCurvatureDir e σ (φ p) := by
  have hσd := hσ.differentiableAt (by norm_num)
  have hφd := hφ.differentiableAt (by norm_num)
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let J := LinearMap.toMatrix b b (fderiv ℝ φ p)
  by_cases hnc : normalCross σ (φ p) = 0
  · have hnc' : normalCross (σ ∘ φ) p = 0 := by rw [normalCross_comp hσd hφd, hnc, smul_zero]
    simp [dirichletAnisotropicMeanCurvatureDir_def, unitNormal_of_normalCross_eq_zero hnc,
      unitNormal_of_normalCross_eq_zero hnc']
  · have hG : IsUnit (firstFundForm σ (φ p)).det := (isUnit_firstFundForm_det_iff _ _).mpr hnc
    have hz : (fun i ↦ inner ℝ (paramTangent (σ ∘ φ) p i) e) =
        Jᵀ *ᵥ fun i ↦ inner ℝ (paramTangent σ (φ p) i) e := by
      ext i
      rw [paramTangent_def, fderiv_comp p hσd hφd, ContinuousLinearMap.comp_apply,
        fderiv_eq_sum_paramTangent, sum_inner]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, real_inner_smul_left]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [J, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · rw [dirichletAnisotropicMeanCurvatureDir_def, dirichletAnisotropicMeanCurvatureDir_def]
      dsimp only
      rw [unitNormal_comp_of_det_neg hσd hφd hneg, inner_neg_left,
        meanCurvature_comp_of_det_neg hσ hφ hneg, firstFundForm_comp hσd hφd,
        secondFundFormMat_comp_of_det_neg hσ hφ hneg, hz, Matrix.neg_mulVec, dotProduct_neg,
        quad_conj_reparam hG hdet.isUnit]
      have hcube : (-inner ℝ (unitNormal σ (φ p)) e) ^ 3 = -(inner ℝ (unitNormal σ (φ p)) e ^ 3) :=
        by ring
      rw [hcube]
      simp only [div_neg, neg_mul, mul_neg, neg_neg]
    · rw [dirichletAnisotropicMeanCurvatureDir_def, dirichletAnisotropicMeanCurvatureDir_def]
      dsimp only
      rw [unitNormal_comp_of_det_pos hσd hφd hpos, meanCurvature_comp_of_det_pos hσ hφ hpos,
        firstFundForm_comp hσd hφd, secondFundFormMat_comp_of_det_pos hσ hφ hpos, hz,
        quad_conj_reparam hG hdet.isUnit]

end

end Papers.arxiv_2605_11646

end
