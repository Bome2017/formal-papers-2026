/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Rubinstein, Gershon Wolansky,
   "Weighted least action principle for Maxwell equations", arXiv:2606.10745 (v1),
   https://arxiv.org/abs/2606.10745v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10745.Defs
public import Papers.arxiv_2606_10745.FresnelSurface
public import Papers.arxiv_2606_10745.LeastAction

/-!
# Isotropic and Uniaxial Media, Strict Convexity, and Monge Uniqueness

Formalization of Section 4 (isotropic and uniaxial examples, equations `\label{p59}` and
`\label{p61}`) and the Section 1/3/5 optical cost strict convexity arguments (`monge_maxwell_k.tex`
lines 108, 132, 245–252, 294–310) of `arXiv:2606.10745v1` under standard Lean axioms.

## Main declarations

* `isotropicEps`, `uniaxialEps`, `isotropicRayCost`, `uniaxialRayCost`: diagonal dielectric
  profiles and explicit ray-cost integrands `n √(1 + ‖v‖²)` and `n √(1 + λ ‖v‖²)`.
* `fresnelHPlus_isotropic_eq_zero_iff`, `inv_coord3_isotropic_of_fresnelHStarPlus`,
  `fresnelPolyStar_uniaxial`, `inv_coord3_uniaxial_extraordinary_of_ge`,
  `norm_sq_eq_inv_of_uniaxial_ordinary_sheet`: isotropic sphere, uniaxial sheet factorizations,
  explicit ordinary/extraordinary ray-surface actions, and repaired `‖q‖² = ε₁⁻¹` identity.
* `strictConvexOn_uniaxialRayCost`, `strictConvexOn_isotropicRayCost`,
  `leastActionCost_isotropic_eq`, `leastActionCost_uniaxial_eq`,
  `exists_unique_uniaxial_monge_minimizer`, `not_strictConvexOn_norm_vec2`: strict convexity of
  optical ray costs, explicit `Q` reductions, Monge uniqueness, and contrast with Dupin's linear
  norm cost.

## Source correspondence & errata

* `monge_maxwell_k.tex`, Sec. 1 (line 108), Sec. 2 (line 132),
  Sec. 3 (lines 245–252), Sec. 4 (lines 294–303), Sec. 5 (line 309).
* Errata repaired: `norm_sq_eq_inv_of_uniaxial_ordinary_sheet` proves `‖q‖² = ε₁⁻¹` rather than
  `q² = ε⁻²` (`line 299`); `ExamplesAndErrata.lean` exhibits counterexamples to both Eq. `(25)`
  and line 299.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open scoped Topology ENNReal

namespace Papers.arxiv_2606_10745

/-! ### Dielectric Profiles and Explicit Optical Ray Costs -/

section MediaDefinitions

/-- Isotropic diagonal dielectric tensor `(n², n², n²)` (`εᵢ ≡ n²`, line 294). -/
def isotropicEps (n : ℝ) : Vec3 := !₂[n ^ 2, n ^ 2, n ^ 2]

theorem isotropicEps_def (n : ℝ) : isotropicEps n = !₂[n ^ 2, n ^ 2, n ^ 2] := by
  unfold isotropicEps; rfl

@[simp]
theorem isotropicEps_apply (n : ℝ) (i : Fin 3) : isotropicEps n i = n ^ 2 := by
  rw [isotropicEps_def]; fin_cases i <;> rfl

/-- Uniaxial diagonal dielectric tensor `(n², n², ε₃)` with `ε₁ = ε₂ = n²` (lines 298–302). -/
def uniaxialEps (n ε₃ : ℝ) : Vec3 := !₂[n ^ 2, n ^ 2, ε₃]

theorem uniaxialEps_def (n ε₃ : ℝ) : uniaxialEps n ε₃ = !₂[n ^ 2, n ^ 2, ε₃] := by
  unfold uniaxialEps; rfl

@[simp]
theorem uniaxialEps_zero (n ε₃ : ℝ) : uniaxialEps n ε₃ 0 = n ^ 2 := by
  rw [uniaxialEps_def]; rfl

@[simp]
theorem uniaxialEps_one (n ε₃ : ℝ) : uniaxialEps n ε₃ 1 = n ^ 2 := by
  rw [uniaxialEps_def]; rfl

@[simp]
theorem uniaxialEps_two (n ε₃ : ℝ) : uniaxialEps n ε₃ 2 = ε₃ := by
  rw [uniaxialEps_def]; rfl

/-- Isotropic optical integrand `D*₀(v) = n √(1 + ‖v‖²)` (line 108 and Eq. `\label{p59}`). -/
def isotropicRayCost (n : ℝ) (v : Vec2) : ℝ := n * Real.sqrt (1 + ‖v‖ ^ 2)

theorem isotropicRayCost_def (n : ℝ) (v : Vec2) :
    isotropicRayCost n v = n * Real.sqrt (1 + ‖v‖ ^ 2) := by
  unfold isotropicRayCost; rfl

/-- Uniaxial extraordinary ray integrand `D*₀(v) = n √(1 + λ ‖v‖²)` (Eq. `\label{p61}`). -/
def uniaxialRayCost (n lam : ℝ) (v : Vec2) : ℝ := n * Real.sqrt (1 + lam * ‖v‖ ^ 2)

theorem uniaxialRayCost_def (n lam : ℝ) (v : Vec2) :
    uniaxialRayCost n lam v = n * Real.sqrt (1 + lam * ‖v‖ ^ 2) := by
  unfold uniaxialRayCost; rfl

theorem uniaxialRayCost_one_eq_isotropicRayCost (n : ℝ) (v : Vec2) :
    uniaxialRayCost n 1 v = isotropicRayCost n v := by
  rw [uniaxialRayCost_def, isotropicRayCost_def, one_mul]

end MediaDefinitions

/-! ### Isotropic Wave-Normal Sphere and Ray Surface (`line 132`, `lines 294–297`) -/

section Isotropic

private lemma norm_sq_vec2 (v : Vec2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_vec3 (p : Vec3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

theorem fresnelPhi_isotropic (n : ℝ) (p : Vec3) :
    fresnelPhi (isotropicEps n) p = n⁻¹ ^ 2 * ‖p‖ ^ 2 := by
  rw [fresnelPhi_def, norm_sq_vec3]
  simp only [isotropicEps_apply, inv_pow]; ring

theorem fresnelPsi_isotropic (n : ℝ) (p : Vec3) :
    fresnelPsi (isotropicEps n) p = (n⁻¹ ^ 2 * ‖p‖ ^ 2) ^ 2 := by
  rw [fresnelPsi_def, norm_sq_vec3]
  simp only [isotropicEps_apply, div_eq_mul_inv, mul_inv_rev, inv_pow]; ring

theorem fresnelPhi_sq_sub_fresnelPsi_isotropic (n : ℝ) (p : Vec3) :
    fresnelPhi (isotropicEps n) p ^ 2 - fresnelPsi (isotropicEps n) p = 0 := by
  rw [fresnelPhi_isotropic, fresnelPsi_isotropic, sub_self]

theorem fresnelHPlus_isotropic (n : ℝ) (p : Vec3) :
    fresnelHPlus (isotropicEps n) p = n⁻¹ ^ 2 * ‖p‖ ^ 2 - 1 := by
  rw [fresnelHPlus_def, fresnelPhi_sq_sub_fresnelPsi_isotropic, Real.sqrt_zero, add_zero,
    fresnelPhi_isotropic]

theorem fresnelHMinus_isotropic (n : ℝ) (p : Vec3) :
    fresnelHMinus (isotropicEps n) p = n⁻¹ ^ 2 * ‖p‖ ^ 2 - 1 := by
  rw [fresnelHMinus_def, fresnelPhi_sq_sub_fresnelPsi_isotropic, Real.sqrt_zero, sub_zero,
    fresnelPhi_isotropic]

/-- In an isotropic medium (`n ≠ 0`), both Fresnel wave-normal sheets collapse to the sphere
`‖p‖² = n²` (`line 132`: `|p|² - n² = 0`). -/
theorem fresnelHPlus_isotropic_eq_zero_iff {n : ℝ} (hn : n ≠ 0) (p : Vec3) :
    fresnelHPlus (isotropicEps n) p = 0 ↔ ‖p‖ ^ 2 = n ^ 2 := by
  rw [fresnelHPlus_isotropic, sub_eq_zero, inv_pow]
  constructor <;> intro h
  · field_simp [hn] at h ⊢; linarith
  · rw [h, inv_mul_cancel₀ (pow_ne_zero 2 hn)]

theorem fresnelHMinus_isotropic_eq_zero_iff {n : ℝ} (hn : n ≠ 0) (p : Vec3) :
    fresnelHMinus (isotropicEps n) p = 0 ↔ ‖p‖ ^ 2 = n ^ 2 := by
  rw [fresnelHMinus_isotropic, ← fresnelHPlus_isotropic n p]
  exact fresnelHPlus_isotropic_eq_zero_iff hn p

theorem rayAlpha_isotropic (n : ℝ) (v : Vec2) :
    rayAlpha (isotropicEps n) v = n ^ 2 * (1 + ‖v‖ ^ 2) := by
  rw [rayAlpha_def, norm_sq_vec2]; simp only [isotropicEps_apply]; ring

theorem rayBeta_isotropic (n : ℝ) (v : Vec2) :
    rayBeta (isotropicEps n) v = (n ^ 2 * (1 + ‖v‖ ^ 2)) ^ 2 := by
  rw [rayBeta_def, norm_sq_vec2]; simp only [isotropicEps_apply]; ring

theorem rayAlpha_sq_sub_rayBeta_isotropic (n : ℝ) (v : Vec2) :
    rayAlpha (isotropicEps n) v ^ 2 - rayBeta (isotropicEps n) v = 0 := by
  rw [rayAlpha_isotropic, rayBeta_isotropic, sub_self]

/-- **Isotropic ray surface action** (`lines 294–297`): for `0 < n` and forward
ray `0 < q 2` with `v = (q 2)⁻¹ • proj2 q`, either dual Fresnel sheet vanishes iff
`(q 2)⁻¹ = n √(1 + ‖v‖²)`. -/
theorem inv_coord3_isotropic_of_fresnelHStarPlus {n : ℝ} (hn : 0 < n) {q : Vec3} (hq2 : 0 < q 2)
    {v : Vec2} (hv : v = (q 2)⁻¹ • proj2 q) :
    fresnelHStarPlus (isotropicEps n) q = 0 ↔ (q 2)⁻¹ = isotropicRayCost n v := by
  rw [inv_coord3_eq_sqrt_of_fresnelHStarPlus hq2 hv, rayAlpha_sq_sub_rayBeta_isotropic,
    Real.sqrt_zero, add_zero, rayAlpha_isotropic, isotropicRayCost_def,
    Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn.le]

theorem inv_coord3_isotropic_of_fresnelHStarMinus {n : ℝ} (hn : 0 < n) {q : Vec3} (hq2 : 0 < q 2)
    {v : Vec2} (hv : v = (q 2)⁻¹ • proj2 q) :
    fresnelHStarMinus (isotropicEps n) q = 0 ↔ (q 2)⁻¹ = isotropicRayCost n v := by
  rw [inv_coord3_eq_sqrt_of_fresnelHStarMinus hq2 hv, rayAlpha_sq_sub_rayBeta_isotropic,
    Real.sqrt_zero, sub_zero, rayAlpha_isotropic, isotropicRayCost_def,
    Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn.le]

end Isotropic

/-! ### Uniaxial Factorization and Ray Sheets (`lines 298–302`) -/

section Uniaxial

/-- Exact factorization of the dual Fresnel quartic `P*(ε, q)` in a uniaxial medium
`ε = (n², n², ε₃)`: one factor `n² ‖q‖² - 1` is the ordinary sphere `‖q‖² = ε₁⁻¹` and the other
`ε₃ (q₀² + q₁²) + n² q₂² - 1` is the extraordinary ellipsoid. -/
theorem fresnelPolyStar_uniaxial (n ε₃ : ℝ) (q : Vec3) :
    fresnelPolyStar (uniaxialEps n ε₃) q =
      (n ^ 2 * ‖q‖ ^ 2 - 1) * (ε₃ * (q 0 ^ 2 + q 1 ^ 2) + n ^ 2 * q 2 ^ 2 - 1) := by
  rw [fresnelPolyStar_def, fresnelPhiStar_def, fresnelPsiStar_def, norm_sq_vec3]
  simp only [uniaxialEps_zero, uniaxialEps_one, uniaxialEps_two]; ring

/-- Exact factorization of the Fresnel wave-normal quartic `P(ε, p)` in a uniaxial medium. -/
theorem fresnelPoly_uniaxial {n ε₃ : ℝ} (hn : n ≠ 0) (hε : ε₃ ≠ 0) (p : Vec3) :
    fresnelPoly (uniaxialEps n ε₃) p =
      (n⁻¹ ^ 2 * ‖p‖ ^ 2 - 1) * (ε₃⁻¹ * (p 0 ^ 2 + p 1 ^ 2) + n⁻¹ ^ 2 * p 2 ^ 2 - 1) := by
  rw [fresnelPoly_def, fresnelPhi_def, fresnelPsi_def, norm_sq_vec3]
  simp only [uniaxialEps_zero, uniaxialEps_one, uniaxialEps_two, div_eq_mul_inv, mul_inv_rev,
    inv_pow]
  field_simp [hn, hε]; ring

theorem rayAlpha_uniaxial {n : ℝ} (hn : n ≠ 0) (ε₃ : ℝ) (v : Vec2) :
    rayAlpha (uniaxialEps n ε₃) v = n ^ 2 * ((1 + ε₃ / n ^ 2) * ‖v‖ ^ 2 + 2) / 2 := by
  rw [rayAlpha_def, norm_sq_vec2]
  simp only [uniaxialEps_zero, uniaxialEps_one, uniaxialEps_two]
  field_simp [hn]; ring

theorem rayBeta_uniaxial {n : ℝ} (hn : n ≠ 0) (ε₃ : ℝ) (v : Vec2) :
    rayBeta (uniaxialEps n ε₃) v = n ^ 4 * (‖v‖ ^ 2 + 1) * ((ε₃ / n ^ 2) * ‖v‖ ^ 2 + 1) := by
  rw [rayBeta_def, norm_sq_vec2]
  simp only [uniaxialEps_zero, uniaxialEps_one, uniaxialEps_two]
  field_simp [hn]

theorem rayAlpha_sq_sub_rayBeta_uniaxial {n : ℝ} (hn : n ≠ 0) (ε₃ : ℝ) (v : Vec2) :
    rayAlpha (uniaxialEps n ε₃) v ^ 2 - rayBeta (uniaxialEps n ε₃) v =
      (n ^ 2 * (1 - ε₃ / n ^ 2) * ‖v‖ ^ 2 / 2) ^ 2 := by
  rw [rayAlpha_uniaxial hn, rayBeta_uniaxial hn]
  field_simp [hn]; ring

private lemma uniaxial_plus_of_ge {n ε₃ : ℝ} (hn : 0 < n) (hle : n ^ 2 ≤ ε₃) (v : Vec2) :
    rayAlpha (uniaxialEps n ε₃) v +
        Real.sqrt (rayAlpha (uniaxialEps n ε₃) v ^ 2 - rayBeta (uniaxialEps n ε₃) v) =
      n ^ 2 * (1 + (ε₃ / n ^ 2) * ‖v‖ ^ 2) := by
  have hn2 : 0 < n ^ 2 := sq_pos_of_pos hn
  have hdiff : 0 ≤ -(n ^ 2 * (1 - ε₃ / n ^ 2) * ‖v‖ ^ 2 / 2) := by
    have h1 : ε₃ / n ^ 2 - 1 ≥ 0 := sub_nonneg.2 ((one_le_div hn2).2 hle)
    rw [show -(n ^ 2 * (1 - ε₃ / n ^ 2) * ‖v‖ ^ 2 / 2) =
      n ^ 2 * (ε₃ / n ^ 2 - 1) * ‖v‖ ^ 2 / 2 by ring]
    positivity
  rw [rayAlpha_sq_sub_rayBeta_uniaxial hn.ne', ← neg_sq, Real.sqrt_sq hdiff,
    rayAlpha_uniaxial hn.ne']
  ring

private lemma uniaxial_minus_of_ge {n ε₃ : ℝ} (hn : 0 < n) (hle : n ^ 2 ≤ ε₃) (v : Vec2) :
    rayAlpha (uniaxialEps n ε₃) v -
        Real.sqrt (rayAlpha (uniaxialEps n ε₃) v ^ 2 - rayBeta (uniaxialEps n ε₃) v) =
      n ^ 2 * (1 + ‖v‖ ^ 2) := by
  have hn2 : 0 < n ^ 2 := sq_pos_of_pos hn
  have hdiff : 0 ≤ -(n ^ 2 * (1 - ε₃ / n ^ 2) * ‖v‖ ^ 2 / 2) := by
    have h1 : ε₃ / n ^ 2 - 1 ≥ 0 := sub_nonneg.2 ((one_le_div hn2).2 hle)
    rw [show -(n ^ 2 * (1 - ε₃ / n ^ 2) * ‖v‖ ^ 2 / 2) =
      n ^ 2 * (ε₃ / n ^ 2 - 1) * ‖v‖ ^ 2 / 2 by ring]
    positivity
  rw [rayAlpha_sq_sub_rayBeta_uniaxial hn.ne', ← neg_sq, Real.sqrt_sq hdiff,
    rayAlpha_uniaxial hn.ne']
  ring

private lemma uniaxial_plus_of_le {n ε₃ : ℝ} (hn : 0 < n) (hle : ε₃ ≤ n ^ 2) (v : Vec2) :
    rayAlpha (uniaxialEps n ε₃) v +
        Real.sqrt (rayAlpha (uniaxialEps n ε₃) v ^ 2 - rayBeta (uniaxialEps n ε₃) v) =
      n ^ 2 * (1 + ‖v‖ ^ 2) := by
  have hn2 : 0 < n ^ 2 := sq_pos_of_pos hn
  have hdiff : 0 ≤ n ^ 2 * (1 - ε₃ / n ^ 2) * ‖v‖ ^ 2 / 2 := by
    have h1 : 0 ≤ 1 - ε₃ / n ^ 2 := sub_nonneg.2 ((div_le_one hn2).2 hle)
    positivity
  rw [rayAlpha_sq_sub_rayBeta_uniaxial hn.ne', Real.sqrt_sq hdiff, rayAlpha_uniaxial hn.ne']
  ring

private lemma uniaxial_minus_of_le {n ε₃ : ℝ} (hn : 0 < n) (hle : ε₃ ≤ n ^ 2) (v : Vec2) :
    rayAlpha (uniaxialEps n ε₃) v -
        Real.sqrt (rayAlpha (uniaxialEps n ε₃) v ^ 2 - rayBeta (uniaxialEps n ε₃) v) =
      n ^ 2 * (1 + (ε₃ / n ^ 2) * ‖v‖ ^ 2) := by
  have hn2 : 0 < n ^ 2 := sq_pos_of_pos hn
  have hdiff : 0 ≤ n ^ 2 * (1 - ε₃ / n ^ 2) * ‖v‖ ^ 2 / 2 := by
    have h1 : 0 ≤ 1 - ε₃ / n ^ 2 := sub_nonneg.2 ((div_le_one hn2).2 hle)
    positivity
  rw [rayAlpha_sq_sub_rayBeta_uniaxial hn.ne', Real.sqrt_sq hdiff, rayAlpha_uniaxial hn.ne']
  ring

/-- Extraordinary ray sheet equation `\label{p61}` for `n² ≤ ε₃` (`λ = ε₃ / n² ≥ 1`). -/
theorem inv_coord3_uniaxial_extraordinary_of_ge {n ε₃ : ℝ} (hn : 0 < n) (hle : n ^ 2 ≤ ε₃)
    {q : Vec3} (hq2 : 0 < q 2) {v : Vec2} (hv : v = (q 2)⁻¹ • proj2 q) :
    fresnelHStarPlus (uniaxialEps n ε₃) q = 0 ↔
      (q 2)⁻¹ = uniaxialRayCost n (ε₃ / n ^ 2) v := by
  rw [inv_coord3_eq_sqrt_of_fresnelHStarPlus hq2 hv, uniaxial_plus_of_ge hn hle v,
    uniaxialRayCost_def, Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn.le]

/-- Ordinary ray sheet equation `\label{p59}` for `n² ≤ ε₃`. -/
theorem inv_coord3_uniaxial_ordinary_of_ge {n ε₃ : ℝ} (hn : 0 < n) (hle : n ^ 2 ≤ ε₃)
    {q : Vec3} (hq2 : 0 < q 2) {v : Vec2} (hv : v = (q 2)⁻¹ • proj2 q) :
    fresnelHStarMinus (uniaxialEps n ε₃) q = 0 ↔ (q 2)⁻¹ = isotropicRayCost n v := by
  rw [inv_coord3_eq_sqrt_of_fresnelHStarMinus hq2 hv, uniaxial_minus_of_ge hn hle v,
    isotropicRayCost_def, Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn.le]

/-- Ordinary ray sheet equation `\label{p59}` for `ε₃ ≤ n²`. -/
theorem inv_coord3_uniaxial_ordinary_of_le {n ε₃ : ℝ} (hn : 0 < n) (hle : ε₃ ≤ n ^ 2)
    {q : Vec3} (hq2 : 0 < q 2) {v : Vec2} (hv : v = (q 2)⁻¹ • proj2 q) :
    fresnelHStarPlus (uniaxialEps n ε₃) q = 0 ↔ (q 2)⁻¹ = isotropicRayCost n v := by
  rw [inv_coord3_eq_sqrt_of_fresnelHStarPlus hq2 hv, uniaxial_plus_of_le hn hle v,
    isotropicRayCost_def, Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn.le]

/-- Extraordinary ray sheet equation `\label{p61}` for `ε₃ ≤ n²`. -/
theorem inv_coord3_uniaxial_extraordinary_of_le {n ε₃ : ℝ} (hn : 0 < n) (hle : ε₃ ≤ n ^ 2)
    {q : Vec3} (hq2 : 0 < q 2) {v : Vec2} (hv : v = (q 2)⁻¹ • proj2 q) :
    fresnelHStarMinus (uniaxialEps n ε₃) q = 0 ↔
      (q 2)⁻¹ = uniaxialRayCost n (ε₃ / n ^ 2) v := by
  rw [inv_coord3_eq_sqrt_of_fresnelHStarMinus hq2 hv, uniaxial_minus_of_le hn hle v,
    uniaxialRayCost_def, Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn.le]

private lemma norm_sq_ordinary_formula {q : Vec3} {v : Vec2} (hq2 : q 2 ≠ 0)
    (hv : v = (q 2)⁻¹ • proj2 q) :
    ‖q‖ ^ 2 = q 2 ^ 2 * (1 + ‖v‖ ^ 2) := by
  have h0 : q 0 = q 2 * v 0 := by
    have h := congrArg (fun w : Vec2 ↦ w 0) hv
    simp only [PiLp.smul_apply, smul_eq_mul, proj2_zero_coord] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hq2, one_mul]
  have h1 : q 1 = q 2 * v 1 := by
    have h := congrArg (fun w : Vec2 ↦ w 1) hv
    simp only [PiLp.smul_apply, smul_eq_mul, proj2_one_coord] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hq2, one_mul]
  rw [norm_sq_vec3, norm_sq_vec2, h0, h1]; ring

/-- **Repaired ordinary ray-surface identity (`lines 298–299`)**: on the ordinary sheet of a
uniaxial medium `ε = (n², n², ε₃)` (where `ε₁ = ε₂ = n²`), `‖q‖² = ε₁⁻¹` rather than `ε₁⁻²`. -/
theorem norm_sq_eq_inv_of_uniaxial_ordinary_sheet {n ε₃ : ℝ} (hn : 0 < n) {q : Vec3}
    (hq2 : 0 < q 2)
    (hord : (ε₃ ≤ n ^ 2 ∧ fresnelHStarPlus (uniaxialEps n ε₃) q = 0) ∨
      (n ^ 2 ≤ ε₃ ∧ fresnelHStarMinus (uniaxialEps n ε₃) q = 0)) :
    ‖q‖ ^ 2 = (uniaxialEps n ε₃ 0)⁻¹ := by
  set v : Vec2 := (q 2)⁻¹ • proj2 q
  have hqinv : (q 2)⁻¹ = isotropicRayCost n v := by
    rcases hord with ⟨hle, hH⟩ | ⟨hle, hH⟩
    · exact (inv_coord3_uniaxial_ordinary_of_le hn hle hq2 rfl).1 hH
    · exact (inv_coord3_uniaxial_ordinary_of_ge hn hle hq2 rfl).1 hH
  rw [isotropicRayCost_def] at hqinv
  have h1 : q 2 * (q 2)⁻¹ = 1 := mul_inv_cancel₀ hq2.ne'
  have hs : q 2 ^ 2 * (q 2)⁻¹ ^ 2 = q 2 ^ 2 * (n * Real.sqrt (1 + ‖v‖ ^ 2)) ^ 2 :=
    congrArg (fun t ↦ q 2 ^ 2 * t ^ 2) hqinv
  have hsq : q 2 ^ 2 * (n ^ 2 * (1 + ‖v‖ ^ 2)) = 1 := by
    rw [show q 2 ^ 2 * (q 2)⁻¹ ^ 2 = (q 2 * (q 2)⁻¹) ^ 2 by ring, h1, one_pow,
      mul_pow, Real.sq_sqrt (by positivity)] at hs
    exact hs.symm
  rw [norm_sq_ordinary_formula hq2.ne' (v := v) rfl, uniaxialEps_zero]
  field_simp [hn.ne']
  linarith

end Uniaxial

/-! ### Strict Convexity, Homogeneous Cost `Q`, and Monge Uniqueness (`lines 108, 245–309`) -/

section StrictConvexityAndMonge

private lemma norm_pack3_sqrt_smul (lam : ℝ) (hlam : 0 ≤ lam) (v : Vec2) :
    ‖pack3 (Real.sqrt lam • v) 1‖ ^ 2 = 1 + lam * ‖v‖ ^ 2 := by
  rw [norm_sq_vec3, norm_sq_vec2]
  simp only [pack3_zero_coord, pack3_one_coord, pack3_two_coord, PiLp.smul_apply, smul_eq_mul]
  rw [show (Real.sqrt lam * v 0) ^ 2 + (Real.sqrt lam * v 1) ^ 2 + 1 ^ 2 =
    1 + Real.sqrt lam ^ 2 * (v 0 ^ 2 + v 1 ^ 2) by ring, Real.sq_sqrt hlam]

/-- **Strict convexity of `n √(1 + λ ‖v‖²)`** for all `n > 0` and `λ > 0`: lifts `v` to
`pack3 (√λ • v) 1 : Vec3` and applies strict Euclidean triangle inequality. -/
theorem strictConvexOn_uniaxialRayCost {n lam : ℝ} (hn : 0 < n) (hlam : 0 < lam) :
    StrictConvexOn ℝ Set.univ (uniaxialRayCost n lam) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  let s := Real.sqrt lam
  have hs : 0 < s := Real.sqrt_pos.2 hlam
  let X : Vec3 := pack3 (s • x) 1
  let Y : Vec3 := pack3 (s • y) 1
  have hXsq : ‖X‖ ^ 2 = 1 + lam * ‖x‖ ^ 2 := norm_pack3_sqrt_smul lam hlam.le x
  have hYsq : ‖Y‖ ^ 2 = 1 + lam * ‖y‖ ^ 2 := norm_pack3_sqrt_smul lam hlam.le y
  have hXpos : 0 < ‖X‖ := by
    have : 1 ≤ ‖X‖ ^ 2 := by rw [hXsq]; linarith [mul_nonneg hlam.le (sq_nonneg ‖x‖)]
    nlinarith [norm_nonneg X]
  have hYpos : 0 < ‖Y‖ := by
    have : 1 ≤ ‖Y‖ ^ 2 := by rw [hYsq]; linarith [mul_nonneg hlam.le (sq_nonneg ‖y‖)]
    nlinarith [norm_nonneg Y]
  have hXY_ne : ‖Y‖ • X - ‖X‖ • Y ≠ 0 := by
    intro hzero
    have hz2 := congrArg (fun w : Vec3 ↦ w 2) hzero
    simp only [X, Y, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pack3_two_coord,
      PiLp.zero_apply, mul_one, sub_eq_zero] at hz2
    rw [← hz2, ← smul_sub, smul_eq_zero] at hzero
    have hXY : X = Y := sub_eq_zero.1 (hzero.resolve_left hYpos.ne')
    have hp0 : x 0 = y 0 := by
      have h := congrArg (fun w : Vec3 ↦ w 0) hXY
      simp only [X, Y, pack3_zero_coord, PiLp.smul_apply, smul_eq_mul] at h
      exact mul_left_cancel₀ hs.ne' h
    have hp1 : x 1 = y 1 := by
      have h := congrArg (fun w : Vec3 ↦ w 1) hXY
      simp only [X, Y, pack3_one_coord, PiLp.smul_apply, smul_eq_mul] at h
      exact mul_left_cancel₀ hs.ne' h
    exact hxy (by ext i; fin_cases i <;> [exact hp0; exact hp1])
  have hdiff_pos : 0 < ‖‖Y‖ • X - ‖X‖ • Y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hXY_ne)
  have hdiff_id : ‖‖Y‖ • X - ‖X‖ • Y‖ ^ 2 =
      2 * ‖X‖ * ‖Y‖ * (‖X‖ * ‖Y‖ - inner ℝ X Y) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, real_inner_comm Y X]
    ring
  have hinner_lt : inner ℝ X Y < ‖X‖ * ‖Y‖ := by
    rw [hdiff_id] at hdiff_pos
    nlinarith [mul_pos hXpos hYpos]
  have hcomb : a • X + b • Y = pack3 (s • (a • x + b • y)) 1 := by
    dsimp only [X, Y]
    rw [← pack3CLM_apply (s • x, (1 : ℝ)), ← pack3CLM_apply (s • y, (1 : ℝ)),
      ← pack3CLM_apply (s • (a • x + b • y), (1 : ℝ)),
      ← pack3CLM.map_smul, ← pack3CLM.map_smul, ← pack3CLM.map_add]
    congr 1
    refine Prod.ext ?_ (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, hab])
    dsimp only [Prod.fst_add, Prod.smul_fst]
    rw [smul_add, smul_comm a s x, smul_comm b s y]
  have hCsq : ‖a • X + b • Y‖ ^ 2 = 1 + lam * ‖a • x + b • y‖ ^ 2 := by
    rw [hcomb]; exact norm_pack3_sqrt_smul lam hlam.le (a • x + b • y)
  have hC_lt_sq : ‖a • X + b • Y‖ ^ 2 < (a * ‖X‖ + b * ‖Y‖) ^ 2 := by
    have hnorm : ‖a • X + b • Y‖ ^ 2 =
        a ^ 2 * ‖X‖ ^ 2 + 2 * a * b * inner ℝ X Y + b ^ 2 * ‖Y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, real_inner_comm Y X]
      ring
    rw [hnorm]
    nlinarith [mul_pos ha hb]
  have hsqrt_lt : Real.sqrt (1 + lam * ‖a • x + b • y‖ ^ 2) <
      a * Real.sqrt (1 + lam * ‖x‖ ^ 2) + b * Real.sqrt (1 + lam * ‖y‖ ^ 2) := by
    rw [← hCsq, ← hXsq, ← hYsq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hC_lt_sq
  simp only [uniaxialRayCost_def, smul_eq_mul]
  nlinarith [hn]

/-- **Strict convexity of the isotropic cost `n √(1 + ‖v‖²)`** for `0 < n`. -/
theorem strictConvexOn_isotropicRayCost {n : ℝ} (hn : 0 < n) :
    StrictConvexOn ℝ Set.univ (isotropicRayCost n) := by
  have heq : isotropicRayCost n = uniaxialRayCost n 1 :=
    funext fun v ↦ (uniaxialRayCost_one_eq_isotropicRayCost n v).symm
  rw [heq]
  exact strictConvexOn_uniaxialRayCost hn zero_lt_one

/-- Exact closed form for the isotropic least-action cost `\label{p59}` (`lines 294–297`). -/
theorem leastActionCost_isotropic_eq {n h : ℝ} (hn : 0 < n) (hh : 0 < h) (x₁ x₂ : Vec2) :
    leastActionCost (fun v _ ↦ isotropicRayCost n v) h x₁ x₂ =
      h * isotropicRayCost n ((1 / h) • (x₂ - x₁)) :=
  leastActionCost_homogeneous_eq (strictConvexOn_isotropicRayCost hn).convexOn hh x₁ x₂

/-- Unit-distance specialization `h = 1`: scalar Helmholtz optical cost `n √(1 + ‖x₂ - x₁‖²)`
(`line 108`). -/
theorem leastActionCost_helmholtz_unit_eq {n : ℝ} (hn : 0 < n) (x₁ x₂ : Vec2) :
    leastActionCost (fun v _ ↦ isotropicRayCost n v) 1 x₁ x₂ =
      isotropicRayCost n (x₂ - x₁) := by
  rw [leastActionCost_isotropic_eq hn zero_lt_one, one_mul, div_one, one_smul]

/-- Exact closed form for the uniaxial extraordinary least-action cost `\label{p61}`
(`lines 299–302`). -/
theorem leastActionCost_uniaxial_eq {n lam h : ℝ} (hn : 0 < n) (hlam : 0 < lam) (hh : 0 < h)
    (x₁ x₂ : Vec2) :
    leastActionCost (fun v _ ↦ uniaxialRayCost n lam v) h x₁ x₂ =
      h * uniaxialRayCost n lam ((1 / h) • (x₂ - x₁)) :=
  leastActionCost_homogeneous_eq (strictConvexOn_uniaxialRayCost hn hlam).convexOn hh x₁ x₂

/-- **Monge existence and uniqueness for uniaxial/isotropic optical costs** (`lines 245–252`,
`294–302`): specializes `exists_unique_homogeneous_monge_minimizer` to `uniaxialRayCost n lam`. -/
theorem exists_unique_uniaxial_monge_minimizer {h₀ n lam : ℝ} (hh₀ : 0 < h₀) (hn : 0 < n)
    (hlam : 0 < lam) {Ω₁ Ω₂ : Set Vec2} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    {K₁ K₂ : Set Vec2} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {I₁ I₂ : Vec2 → ℝ} (hI₁_nonneg : ∀ x ∈ Ω₁, 0 ≤ I₁ x) (hI₂_nonneg : ∀ y ∈ Ω₂, 0 ≤ I₂ y)
    (hI₁_int : IntegrableOn I₁ Ω₁) (hI₂_int : IntegrableOn I₂ Ω₂)
    (hI₁_supp : ∀ x ∈ Ω₁, x ∉ K₁ → I₁ x = 0) (hI₂_supp : ∀ y ∈ Ω₂, y ∉ K₂ → I₂ y = 0)
    (hmass : ∫ x in Ω₁, I₁ x = ∫ y in Ω₂, I₂ y) :
    ∃ Tbar : Vec2 → Vec2,
      Measurable Tbar ∧
      HasLaw Tbar (intensityMeasure Ω₂ I₂) (intensityMeasure Ω₁ I₁) ∧
      (∀ S : Vec2 → Vec2, HasLaw S (intensityMeasure Ω₂ I₂) (intensityMeasure Ω₁ I₁) →
        h₀ * ∫ x in Ω₁, I₁ x * uniaxialRayCost n lam ((1 / h₀) • (Tbar x - x)) ≤
          h₀ * ∫ x in Ω₁, I₁ x * uniaxialRayCost n lam ((1 / h₀) • (S x - x))) ∧
      (∀ S : Vec2 → Vec2, HasLaw S (intensityMeasure Ω₂ I₂) (intensityMeasure Ω₁ I₁) →
        h₀ * ∫ x in Ω₁, I₁ x * uniaxialRayCost n lam ((1 / h₀) • (S x - x)) ≤
          h₀ * ∫ x in Ω₁, I₁ x * uniaxialRayCost n lam ((1 / h₀) • (Tbar x - x)) →
        S =ᵐ[intensityMeasure Ω₁ I₁] Tbar) :=
  exists_unique_homogeneous_monge_minimizer hh₀ (strictConvexOn_uniaxialRayCost hn hlam)
    hΩ₁ hΩ₂ hK₁ hK₂ hI₁_nonneg hI₂_nonneg hI₁_int hI₂_int hI₁_supp hI₂_supp hmass

/-- **Section 5 remark (`line 309`)**: unlike the optical ray costs `n √(1 + λ ‖v‖²)`, Monge's
original civil-engineering cost `‖v‖` conjectured by Dupin is NOT strictly convex on `Vec2`. -/
theorem not_strictConvexOn_norm_vec2 :
    ¬ StrictConvexOn ℝ Set.univ (fun v : Vec2 ↦ ‖v‖) := by
  intro hstrict
  let x : Vec2 := !₂[1, 0]
  let y : Vec2 := !₂[2, 0]
  have hxy : x ≠ y := fun h ↦ by
    have := congrArg (fun w : Vec2 ↦ w 0) h
    norm_num [x, y] at this
  have hlt := hstrict.2 (mem_univ x) (mem_univ y) hxy (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hx : ‖x‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_vec2]; norm_num [x]
  have hy : ‖y‖ = 2 := by
    rw [← Real.sqrt_sq (norm_nonneg y), norm_sq_vec2]
    rw [show y 0 ^ 2 + y 1 ^ 2 = (2 : ℝ) ^ 2 by norm_num [y], Real.sqrt_sq (by norm_num)]
  have hm : ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ = 3 / 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2]
    have hsq : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 0 ^ 2 +
        ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 1 ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x, y,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  simp only [smul_eq_mul] at hlt
  linarith [hx, hy, hm, hlt]

end StrictConvexityAndMonge

end Papers.arxiv_2606_10745
