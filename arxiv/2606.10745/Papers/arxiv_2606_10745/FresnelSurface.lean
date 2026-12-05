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
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Triaxial Fresnel Surfaces, Legendre Action, and Ray-Normal Reciprocity

Formalization of Section 4 (equations `(26)–(33)`) of `arXiv:2606.10745v1` under standard Lean
axioms: auxiliary functions `Φ`, `Ψ`, sheets `H_±`, discriminant nonnegativity `0 ≤ Φ² - Ψ`,
degree-2 homogeneity and Euler's identity `p · ∇_p H_± = 2`, Legendre transform
`D* = p · q / q₃ = 1 / q₃` and ray surface `q₃² (α ± √(α² - β)) = 1`, and triaxial reciprocity.

## Main declarations

* `fresnelPhi`, `fresnelPsi`, `fresnelHPlus`, `fresnelHMinus` (and `*Star` duals `εᵢ ↦ εᵢ⁻¹`),
  `fresnelPoly`, `fresnelPolyStar`: Fresnel forms, sheets, and quartics in
  `Papers.arxiv_2606_10745`.
* `fresnelPhi_sq_sub_fresnelPsi_nonneg`: unconditional cyclic sum-of-squares `0 ≤ Φ² - Ψ`.
* `inner_gradient_fresnelHPlus`, `inner_gradient_fresnelHMinus`: Euler identities `p · ∇H_± = 2`.
* `legendre_eq_inv_coord3`, `rayAlpha`, `rayBeta`, `fresnelHStarPlus_eq_zero_iff_raySurface`,
  `fresnelHStarMinus_eq_zero_iff_raySurface`: Legendre transform and ray-surface equations.
* `fresnelReciprocity_poly`, `fresnelReciprocity_sheet_plus`, `fresnelReciprocity_sheet_minus`:
  full triaxial reciprocity `H_±(p) = 0 ⇒ H*_+(q) = 0 ∨ H*_-(q) = 0` for `ε > 0`.

## Source correspondence & errata

* `monge_maxwell_k.tex`, Sec. 4, lines 253–293
  (`\label{p12}`–`\label{p59}`).
* Source discrepancies: None for lines 253–293.
-/

public section

noncomputable section

open InnerProductSpace

namespace Papers.arxiv_2606_10745

/-! ### Auxiliary functions, Fresnel sheets, and dual ray-surface counterparts -/

/-- Auxiliary quadratic form `Φ(ε, p)` in equation `\label{p12}` of Section 4. -/
def fresnelPhi (ε p : Vec3) : ℝ :=
  (((ε 1)⁻¹ + (ε 2)⁻¹) * p 0 ^ 2 + ((ε 0)⁻¹ + (ε 2)⁻¹) * p 1 ^ 2 +
    ((ε 0)⁻¹ + (ε 1)⁻¹) * p 2 ^ 2) / 2
theorem fresnelPhi_def (ε p : Vec3) : fresnelPhi ε p = (((ε 1)⁻¹ + (ε 2)⁻¹) * p 0 ^ 2 +
    ((ε 0)⁻¹ + (ε 2)⁻¹) * p 1 ^ 2 + ((ε 0)⁻¹ + (ε 1)⁻¹) * p 2 ^ 2) / 2 := by
  unfold fresnelPhi; rfl

/-- Auxiliary quartic form `Ψ(ε, p)` in equation `\label{p14}` of Section 4. -/
def fresnelPsi (ε p : Vec3) : ℝ :=
  (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) *
    (p 0 ^ 2 / (ε 1 * ε 2) + p 1 ^ 2 / (ε 0 * ε 2) + p 2 ^ 2 / (ε 0 * ε 1))
theorem fresnelPsi_def (ε p : Vec3) : fresnelPsi ε p = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) *
    (p 0 ^ 2 / (ε 1 * ε 2) + p 1 ^ 2 / (ε 0 * ε 2) + p 2 ^ 2 / (ε 0 * ε 1)) := by
  unfold fresnelPsi; rfl

/-- Upper-sign sheet `H_+(ε, p) = Φ - 1 + √(Φ² - Ψ)` of the Fresnel wave-normal surface. -/
def fresnelHPlus (ε p : Vec3) : ℝ :=
  fresnelPhi ε p - 1 + Real.sqrt (fresnelPhi ε p ^ 2 - fresnelPsi ε p)
theorem fresnelHPlus_def (ε p : Vec3) :
    fresnelHPlus ε p = fresnelPhi ε p - 1 + Real.sqrt (fresnelPhi ε p ^ 2 - fresnelPsi ε p) := by
  unfold fresnelHPlus; rfl

/-- Lower-sign sheet `H_-(ε, p) = Φ - 1 - √(Φ² - Ψ)` of the Fresnel wave-normal surface. -/
def fresnelHMinus (ε p : Vec3) : ℝ :=
  fresnelPhi ε p - 1 - Real.sqrt (fresnelPhi ε p ^ 2 - fresnelPsi ε p)
theorem fresnelHMinus_def (ε p : Vec3) :
    fresnelHMinus ε p = fresnelPhi ε p - 1 - Real.sqrt (fresnelPhi ε p ^ 2 - fresnelPsi ε p) := by
  unfold fresnelHMinus; rfl

/-- Dual auxiliary quadratic form `Φ*(ε, q)` obtained by `εᵢ ↦ εᵢ⁻¹`. -/
def fresnelPhiStar (ε q : Vec3) : ℝ :=
  ((ε 1 + ε 2) * q 0 ^ 2 + (ε 0 + ε 2) * q 1 ^ 2 + (ε 0 + ε 1) * q 2 ^ 2) / 2
theorem fresnelPhiStar_def (ε q : Vec3) : fresnelPhiStar ε q =
    ((ε 1 + ε 2) * q 0 ^ 2 + (ε 0 + ε 2) * q 1 ^ 2 + (ε 0 + ε 1) * q 2 ^ 2) / 2 := by
  unfold fresnelPhiStar; rfl

/-- Dual auxiliary quartic form `Ψ*(ε, q)` obtained by `εᵢ ↦ εᵢ⁻¹`. -/
def fresnelPsiStar (ε q : Vec3) : ℝ :=
  (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) *
    (ε 1 * ε 2 * q 0 ^ 2 + ε 0 * ε 2 * q 1 ^ 2 + ε 0 * ε 1 * q 2 ^ 2)
theorem fresnelPsiStar_def (ε q : Vec3) : fresnelPsiStar ε q = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) *
    (ε 1 * ε 2 * q 0 ^ 2 + ε 0 * ε 2 * q 1 ^ 2 + ε 0 * ε 1 * q 2 ^ 2) := by
  unfold fresnelPsiStar; rfl

/-- Upper-sign sheet `H*_+(ε, q) = Φ* - 1 + √((Φ*)² - Ψ*)` of the Fresnel ray surface. -/
def fresnelHStarPlus (ε q : Vec3) : ℝ :=
  fresnelPhiStar ε q - 1 + Real.sqrt (fresnelPhiStar ε q ^ 2 - fresnelPsiStar ε q)
theorem fresnelHStarPlus_def (ε q : Vec3) : fresnelHStarPlus ε q =
    fresnelPhiStar ε q - 1 + Real.sqrt (fresnelPhiStar ε q ^ 2 - fresnelPsiStar ε q) := by
  unfold fresnelHStarPlus; rfl

/-- Lower-sign sheet `H*_-(ε, q) = Φ* - 1 - √((Φ*)² - Ψ*)` of the Fresnel ray surface. -/
def fresnelHStarMinus (ε q : Vec3) : ℝ :=
  fresnelPhiStar ε q - 1 - Real.sqrt (fresnelPhiStar ε q ^ 2 - fresnelPsiStar ε q)
theorem fresnelHStarMinus_def (ε q : Vec3) : fresnelHStarMinus ε q =
    fresnelPhiStar ε q - 1 - Real.sqrt (fresnelPhiStar ε q ^ 2 - fresnelPsiStar ε q) := by
  unfold fresnelHStarMinus; rfl

/-- Fresnel wave-normal quartic polynomial `P(ε, p) = 1 - 2Φ + Ψ`. -/
def fresnelPoly (ε p : Vec3) : ℝ := 1 - 2 * fresnelPhi ε p + fresnelPsi ε p
theorem fresnelPoly_def (ε p : Vec3) :
    fresnelPoly ε p = 1 - 2 * fresnelPhi ε p + fresnelPsi ε p := by unfold fresnelPoly; rfl

/-- Dual Fresnel ray quartic polynomial `P*(ε, q) = 1 - 2Φ* + Ψ*`. -/
def fresnelPolyStar (ε q : Vec3) : ℝ := 1 - 2 * fresnelPhiStar ε q + fresnelPsiStar ε q
theorem fresnelPolyStar_def (ε q : Vec3) :
    fresnelPolyStar ε q = 1 - 2 * fresnelPhiStar ε q + fresnelPsiStar ε q := by
  unfold fresnelPolyStar; rfl

theorem fresnelPhiStar_eq_fresnelPhi_inv (ε q : Vec3) :
    fresnelPhiStar ε q = fresnelPhi !₂[(ε 0)⁻¹, (ε 1)⁻¹, (ε 2)⁻¹] q := by
  rw [fresnelPhiStar_def, fresnelPhi_def]; simp [inv_inv]
theorem fresnelPsiStar_eq_fresnelPsi_inv (ε q : Vec3) :
    fresnelPsiStar ε q = fresnelPsi !₂[(ε 0)⁻¹, (ε 1)⁻¹, (ε 2)⁻¹] q := by
  rw [fresnelPsiStar_def, fresnelPsi_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
theorem fresnelHStarPlus_eq_fresnelHPlus_inv (ε q : Vec3) :
    fresnelHStarPlus ε q = fresnelHPlus !₂[(ε 0)⁻¹, (ε 1)⁻¹, (ε 2)⁻¹] q := by
  rw [fresnelHStarPlus_def, fresnelHPlus_def,
    fresnelPhiStar_eq_fresnelPhi_inv, fresnelPsiStar_eq_fresnelPsi_inv]
theorem fresnelHStarMinus_eq_fresnelHMinus_inv (ε q : Vec3) :
    fresnelHStarMinus ε q = fresnelHMinus !₂[(ε 0)⁻¹, (ε 1)⁻¹, (ε 2)⁻¹] q := by
  rw [fresnelHStarMinus_def, fresnelHMinus_def,
    fresnelPhiStar_eq_fresnelPhi_inv, fresnelPsiStar_eq_fresnelPsi_inv]
theorem fresnelPolyStar_eq_fresnelPoly_inv (ε q : Vec3) :
    fresnelPolyStar ε q = fresnelPoly !₂[(ε 0)⁻¹, (ε 1)⁻¹, (ε 2)⁻¹] q := by
  rw [fresnelPolyStar_def, fresnelPoly_def,
    fresnelPhiStar_eq_fresnelPhi_inv, fresnelPsiStar_eq_fresnelPsi_inv]

/-! ### Unconditional discriminant nonnegativity and quartic factorization -/

private lemma disc_nonneg_of_max (b₀ b₁ b₂ w₀ w₁ w₂ : ℝ)
    (hb₀ : b₀ ≤ b₂) (hb₁ : b₁ ≤ b₂) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) :
    0 ≤ ((b₁ + b₂) * w₀ + (b₀ + b₂) * w₁ + (b₀ + b₁) * w₂) ^ 2 -
      4 * (w₀ + w₁ + w₂) * (b₁ * b₂ * w₀ + b₀ * b₂ * w₁ + b₀ * b₁ * w₂) := by
  rw [show ((b₁ + b₂) * w₀ + (b₀ + b₂) * w₁ + (b₀ + b₁) * w₂) ^ 2 -
      4 * (w₀ + w₁ + w₂) * (b₁ * b₂ * w₀ + b₀ * b₂ * w₁ + b₀ * b₁ * w₂) =
    ((b₀ - b₁) * w₂ - (b₁ - b₂) * w₀ - (b₂ - b₀) * w₁) ^ 2 +
      4 * (b₂ - b₀) * (b₂ - b₁) * w₀ * w₁ by ring]
  have hprod : 0 ≤ 4 * (b₂ - b₀) * (b₂ - b₁) * w₀ * w₁ := mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hb₀)) (sub_nonneg.mpr hb₁)) hw₀) hw₁
  linarith [sq_nonneg ((b₀ - b₁) * w₂ - (b₁ - b₂) * w₀ - (b₂ - b₀) * w₁)]

private lemma disc_nonneg_aux {a₀ a₁ a₂ u₀ u₁ u₂ : ℝ}
    (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    0 ≤ ((a₁ + a₂) * u₀ + (a₀ + a₂) * u₁ + (a₀ + a₁) * u₂) ^ 2 -
      4 * (u₀ + u₁ + u₂) * (a₁ * a₂ * u₀ + a₀ * a₂ * u₁ + a₀ * a₁ * u₂) := by
  have hcyc : ∀ x y z p q r : ℝ, ((x + y) * p + (z + y) * q + (z + x) * r) ^ 2 -
      4 * (p + q + r) * (x * y * p + z * y * q + z * x * r) =
    ((y + z) * q + (x + z) * r + (x + y) * p) ^ 2 -
      4 * (q + r + p) * (y * z * q + x * z * r + x * y * p) := fun _ _ _ _ _ _ ↦ by ring
  rcases le_total a₀ a₂ with h₀₂ | h₂₀
  · rcases le_total a₁ a₂ with h₁₂ | h₂₁
    · exact disc_nonneg_of_max a₀ a₁ a₂ u₀ u₁ u₂ h₀₂ h₁₂ hu₀ hu₁
    · rw [hcyc a₁ a₂ a₀ u₀ u₁ u₂, hcyc a₂ a₀ a₁ u₁ u₂ u₀]
      exact disc_nonneg_of_max a₂ a₀ a₁ u₂ u₀ u₁ h₂₁ (h₀₂.trans h₂₁) hu₂ hu₀
  · rcases le_total a₁ a₀ with h₁₀ | h₀₁
    · rw [hcyc a₁ a₂ a₀ u₀ u₁ u₂]
      exact disc_nonneg_of_max a₁ a₂ a₀ u₁ u₂ u₀ h₁₀ h₂₀ hu₁ hu₂
    · rw [hcyc a₁ a₂ a₀ u₀ u₁ u₂, hcyc a₂ a₀ a₁ u₁ u₂ u₀]
      exact disc_nonneg_of_max a₂ a₀ a₁ u₂ u₀ u₁ (h₂₀.trans h₀₁) h₀₁ hu₂ hu₀

/-- Unconditional nonnegativity of the Fresnel discriminant `Φ² - Ψ ≥ 0` for all `ε, p : Vec3`. -/
theorem fresnelPhi_sq_sub_fresnelPsi_nonneg (ε p : Vec3) :
    0 ≤ fresnelPhi ε p ^ 2 - fresnelPsi ε p := by
  have h := disc_nonneg_aux (a₀ := (ε 0)⁻¹) (a₁ := (ε 1)⁻¹) (a₂ := (ε 2)⁻¹)
    (sq_nonneg (p 0)) (sq_nonneg (p 1)) (sq_nonneg (p 2))
  have h4 : 4 * (fresnelPhi ε p ^ 2 - fresnelPsi ε p) =
      (((ε 1)⁻¹ + (ε 2)⁻¹) * p 0 ^ 2 + ((ε 0)⁻¹ + (ε 2)⁻¹) * p 1 ^ 2 +
        ((ε 0)⁻¹ + (ε 1)⁻¹) * p 2 ^ 2) ^ 2 - 4 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) *
        ((ε 1)⁻¹ * (ε 2)⁻¹ * p 0 ^ 2 + (ε 0)⁻¹ * (ε 2)⁻¹ * p 1 ^ 2 +
          (ε 0)⁻¹ * (ε 1)⁻¹ * p 2 ^ 2) := by
    rw [fresnelPhi_def, fresnelPsi_def]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  linarith

theorem fresnelHPlus_mul_fresnelHMinus (ε p : Vec3) :
    fresnelHPlus ε p * fresnelHMinus ε p = fresnelPoly ε p := by
  rw [fresnelHPlus_def, fresnelHMinus_def, fresnelPoly_def]
  linear_combination -Real.sq_sqrt (fresnelPhi_sq_sub_fresnelPsi_nonneg ε p)
theorem fresnelHPlus_eq_zero_or_fresnelHMinus_eq_zero_iff (ε p : Vec3) :
    fresnelHPlus ε p = 0 ∨ fresnelHMinus ε p = 0 ↔ fresnelPoly ε p = 0 := by
  rw [← fresnelHPlus_mul_fresnelHMinus ε p, mul_eq_zero]
theorem fresnelPhiStar_sq_sub_fresnelPsiStar_nonneg (ε q : Vec3) :
    0 ≤ fresnelPhiStar ε q ^ 2 - fresnelPsiStar ε q := by
  rw [fresnelPhiStar_eq_fresnelPhi_inv, fresnelPsiStar_eq_fresnelPsi_inv]
  exact fresnelPhi_sq_sub_fresnelPsi_nonneg _ q
theorem fresnelHStarPlus_mul_fresnelHStarMinus (ε q : Vec3) :
    fresnelHStarPlus ε q * fresnelHStarMinus ε q = fresnelPolyStar ε q := by
  simp only [fresnelHStarPlus_eq_fresnelHPlus_inv, fresnelHStarMinus_eq_fresnelHMinus_inv,
    fresnelPolyStar_eq_fresnelPoly_inv]; exact fresnelHPlus_mul_fresnelHMinus _ q
theorem fresnelHStarPlus_eq_zero_or_fresnelHStarMinus_eq_zero_iff (ε q : Vec3) :
    fresnelHStarPlus ε q = 0 ∨ fresnelHStarMinus ε q = 0 ↔ fresnelPolyStar ε q = 0 := by
  rw [← fresnelHStarPlus_mul_fresnelHStarMinus ε q, mul_eq_zero]

/-! ### Degree-2 homogeneity, explicit gradients, and Euler identity -/

theorem fresnelPhi_smul (ε : Vec3) (t : ℝ) (p : Vec3) :
    fresnelPhi ε (t • p) = t ^ 2 * fresnelPhi ε p := by
  rw [fresnelPhi_def, fresnelPhi_def]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
theorem fresnelPsi_smul (ε : Vec3) (t : ℝ) (p : Vec3) :
    fresnelPsi ε (t • p) = t ^ 4 * fresnelPsi ε p := by
  rw [fresnelPsi_def, fresnelPsi_def]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
private lemma fresnelDisc_smul (ε : Vec3) (t : ℝ) (p : Vec3) :
    Real.sqrt (fresnelPhi ε (t • p) ^ 2 - fresnelPsi ε (t • p)) =
      t ^ 2 * Real.sqrt (fresnelPhi ε p ^ 2 - fresnelPsi ε p) := by
  rw [show fresnelPhi ε (t • p) ^ 2 - fresnelPsi ε (t • p) =
    (t ^ 2) ^ 2 * (fresnelPhi ε p ^ 2 - fresnelPsi ε p) by
      rw [fresnelPhi_smul, fresnelPsi_smul]; ring]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
theorem fresnelHPlus_smul (ε : Vec3) (t : ℝ) (p : Vec3) :
    fresnelHPlus ε (t • p) + 1 = t ^ 2 * (fresnelHPlus ε p + 1) := by
  rw [fresnelHPlus_def, fresnelHPlus_def, fresnelDisc_smul, fresnelPhi_smul]; ring
theorem fresnelHMinus_smul (ε : Vec3) (t : ℝ) (p : Vec3) :
    fresnelHMinus ε (t • p) + 1 = t ^ 2 * (fresnelHMinus ε p + 1) := by
  rw [fresnelHMinus_def, fresnelHMinus_def, fresnelDisc_smul, fresnelPhi_smul]; ring

theorem fresnelPhiStar_smul (ε : Vec3) (t : ℝ) (q : Vec3) :
    fresnelPhiStar ε (t • q) = t ^ 2 * fresnelPhiStar ε q := by
  simp only [fresnelPhiStar_eq_fresnelPhi_inv]; exact fresnelPhi_smul _ t q
theorem fresnelPsiStar_smul (ε : Vec3) (t : ℝ) (q : Vec3) :
    fresnelPsiStar ε (t • q) = t ^ 4 * fresnelPsiStar ε q := by
  simp only [fresnelPsiStar_eq_fresnelPsi_inv]; exact fresnelPsi_smul _ t q
theorem fresnelHStarPlus_smul (ε : Vec3) (t : ℝ) (q : Vec3) :
    fresnelHStarPlus ε (t • q) + 1 = t ^ 2 * (fresnelHStarPlus ε q + 1) := by
  simp only [fresnelHStarPlus_eq_fresnelHPlus_inv]; exact fresnelHPlus_smul _ t q
theorem fresnelHStarMinus_smul (ε : Vec3) (t : ℝ) (q : Vec3) :
    fresnelHStarMinus ε (t • q) + 1 = t ^ 2 * (fresnelHStarMinus ε q + 1) := by
  simp only [fresnelHStarMinus_eq_fresnelHMinus_inv]; exact fresnelHMinus_smul _ t q

/-- Explicit gradient vector `∇_p Φ(ε, p)`. -/
def fresnelPhiGrad (ε p : Vec3) : Vec3 :=
  !₂[((ε 1)⁻¹ + (ε 2)⁻¹) * p 0, ((ε 0)⁻¹ + (ε 2)⁻¹) * p 1, ((ε 0)⁻¹ + (ε 1)⁻¹) * p 2]
theorem fresnelPhiGrad_def (ε p : Vec3) : fresnelPhiGrad ε p =
    !₂[((ε 1)⁻¹ + (ε 2)⁻¹) * p 0, ((ε 0)⁻¹ + (ε 2)⁻¹) * p 1, ((ε 0)⁻¹ + (ε 1)⁻¹) * p 2] := by
  unfold fresnelPhiGrad; rfl

/-- Explicit gradient vector `∇_p Ψ(ε, p)`. -/
def fresnelPsiGrad (ε p : Vec3) : Vec3 :=
  let r := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
  let s := p 0 ^ 2 / (ε 1 * ε 2) + p 1 ^ 2 / (ε 0 * ε 2) + p 2 ^ 2 / (ε 0 * ε 1)
  !₂[2 * (s + r / (ε 1 * ε 2)) * p 0, 2 * (s + r / (ε 0 * ε 2)) * p 1,
    2 * (s + r / (ε 0 * ε 1)) * p 2]
theorem fresnelPsiGrad_def (ε p : Vec3) : fresnelPsiGrad ε p =
    let r := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
    let s := p 0 ^ 2 / (ε 1 * ε 2) + p 1 ^ 2 / (ε 0 * ε 2) + p 2 ^ 2 / (ε 0 * ε 1)
    !₂[2 * (s + r / (ε 1 * ε 2)) * p 0, 2 * (s + r / (ε 0 * ε 2)) * p 1,
      2 * (s + r / (ε 0 * ε 1)) * p 2] := by unfold fresnelPsiGrad; rfl

/-- Explicit gradient vector `∇_p P(ε, p)` of the Fresnel quartic. -/
def fresnelPolyGrad (ε p : Vec3) : Vec3 := fresnelPsiGrad ε p - (2 : ℝ) • fresnelPhiGrad ε p
theorem fresnelPolyGrad_def (ε p : Vec3) :
    fresnelPolyGrad ε p = fresnelPsiGrad ε p - (2 : ℝ) • fresnelPhiGrad ε p := by
  unfold fresnelPolyGrad; rfl

private lemma hasGradientAt_coord (i : Fin 3) (p : Vec3) :
    HasGradientAt (fun y : Vec3 ↦ y i) (EuclideanSpace.single i (1 : ℝ)) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : toDual ℝ Vec3 (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.proj i := by
    ext y; simp [toDual_apply_apply, EuclideanSpace.inner_single_left]
  rw [hdual]; exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
private lemma hasGradientAt_add_fun {f g : Vec3 → ℝ} {f' g' p : Vec3}
    (hf : HasGradientAt f f' p) (hg : HasGradientAt g g' p) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') p := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢; rw [map_add]; exact hf.add hg
private lemma hasGradientAt_sub_fun {f g : Vec3 → ℝ} {f' g' p : Vec3}
    (hf : HasGradientAt f f' p) (hg : HasGradientAt g g' p) :
    HasGradientAt (fun y ↦ f y - g y) (f' - g') p := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢; rw [map_sub]; exact hf.sub hg
private lemma hasGradientAt_const_mul_fun {f : Vec3 → ℝ} {f' p : Vec3} (c : ℝ)
    (hf : HasGradientAt f f' p) : HasGradientAt (fun y ↦ c * f y) (c • f') p := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢; rw [map_smul]; exact hf.const_smul c
private lemma hasGradientAt_mul_fun {f g : Vec3 → ℝ} {f' g' p : Vec3}
    (hf : HasGradientAt f f' p) (hg : HasGradientAt g g' p) :
    HasGradientAt (fun y ↦ f y * g y) (g p • f' + f p • g') p := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  rw [map_add, map_smul, map_smul, add_comm]; exact hf.mul hg
private lemma hasGradientAt_sq_coord (i : Fin 3) (p : Vec3) :
    HasGradientAt (fun y : Vec3 ↦ y i ^ 2) ((2 * p i) • EuclideanSpace.single i (1 : ℝ)) p := by
  have h := hasGradientAt_mul_fun (hasGradientAt_coord i p) (hasGradientAt_coord i p)
  rw [show (fun y : Vec3 ↦ y i ^ 2) = (fun y ↦ y i * y i) by ext y; ring]
  convert h using 1; rw [← add_smul, two_mul]
private lemma hasGradientAt_quadSum (a b c : ℝ) (p : Vec3) :
    HasGradientAt (fun y : Vec3 ↦ a * y 0 ^ 2 + b * y 1 ^ 2 + c * y 2 ^ 2)
      !₂[2 * a * p 0, 2 * b * p 1, 2 * c * p 2] p := by
  have h := hasGradientAt_add_fun (hasGradientAt_add_fun
    (hasGradientAt_const_mul_fun a (hasGradientAt_sq_coord 0 p))
    (hasGradientAt_const_mul_fun b (hasGradientAt_sq_coord 1 p)))
    (hasGradientAt_const_mul_fun c (hasGradientAt_sq_coord 2 p))
  convert h using 1; ext i; fin_cases i <;> simp [EuclideanSpace.single] <;> ring

theorem hasGradientAt_fresnelPhi (ε p : Vec3) :
    HasGradientAt (fresnelPhi ε) (fresnelPhiGrad ε p) p := by
  have h := hasGradientAt_const_mul_fun (2 : ℝ)⁻¹
    (hasGradientAt_quadSum ((ε 1)⁻¹ + (ε 2)⁻¹) ((ε 0)⁻¹ + (ε 2)⁻¹) ((ε 0)⁻¹ + (ε 1)⁻¹) p)
  rw [show fresnelPhi ε = fun y ↦ (2 : ℝ)⁻¹ * (((ε 1)⁻¹ + (ε 2)⁻¹) * y 0 ^ 2 +
    ((ε 0)⁻¹ + (ε 2)⁻¹) * y 1 ^ 2 + ((ε 0)⁻¹ + (ε 1)⁻¹) * y 2 ^ 2) by
      ext y; rw [fresnelPhi_def]; ring]
  convert h using 1; ext i; fin_cases i <;> simp [fresnelPhiGrad_def] <;> ring
theorem gradient_fresnelPhi (ε p : Vec3) : gradient (fresnelPhi ε) p = fresnelPhiGrad ε p :=
  (hasGradientAt_fresnelPhi ε p).gradient

theorem hasGradientAt_fresnelPsi (ε p : Vec3) :
    HasGradientAt (fresnelPsi ε) (fresnelPsiGrad ε p) p := by
  have h := hasGradientAt_mul_fun (hasGradientAt_quadSum 1 1 1 p)
    (hasGradientAt_quadSum (ε 1 * ε 2)⁻¹ (ε 0 * ε 2)⁻¹ (ε 0 * ε 1)⁻¹ p)
  rw [show fresnelPsi ε = fun y ↦ (1 * y 0 ^ 2 + 1 * y 1 ^ 2 + 1 * y 2 ^ 2) *
    ((ε 1 * ε 2)⁻¹ * y 0 ^ 2 + (ε 0 * ε 2)⁻¹ * y 1 ^ 2 + (ε 0 * ε 1)⁻¹ * y 2 ^ 2) by
      ext y; rw [fresnelPsi_def]; simp only [one_mul, div_eq_inv_mul]]
  convert h using 1; ext i; fin_cases i <;> simp [fresnelPsiGrad_def, div_eq_mul_inv] <;> ring
theorem gradient_fresnelPsi (ε p : Vec3) : gradient (fresnelPsi ε) p = fresnelPsiGrad ε p :=
  (hasGradientAt_fresnelPsi ε p).gradient

theorem hasGradientAt_fresnelPoly (ε p : Vec3) :
    HasGradientAt (fresnelPoly ε) (fresnelPolyGrad ε p) p := by
  have h2 := hasGradientAt_add_fun (hasGradientAt_sub_fun (hasGradientAt_const p (1 : ℝ))
    (hasGradientAt_const_mul_fun 2 (hasGradientAt_fresnelPhi ε p))) (hasGradientAt_fresnelPsi ε p)
  rw [show fresnelPoly ε = fun y ↦ 1 - 2 * fresnelPhi ε y + fresnelPsi ε y by
    ext y; exact fresnelPoly_def ε y]
  convert h2 using 1; rw [fresnelPolyGrad_def, zero_sub, neg_add_eq_sub]
theorem gradient_fresnelPoly (ε p : Vec3) : gradient (fresnelPoly ε) p = fresnelPolyGrad ε p :=
  (hasGradientAt_fresnelPoly ε p).gradient

private lemma hasGradientAt_sqrt_disc (ε p : Vec3)
    (hD : 0 < fresnelPhi ε p ^ 2 - fresnelPsi ε p) :
    HasGradientAt (fun y ↦ Real.sqrt (fresnelPhi ε y ^ 2 - fresnelPsi ε y))
      ((2 * Real.sqrt (fresnelPhi ε p ^ 2 - fresnelPsi ε p))⁻¹ •
        ((2 * fresnelPhi ε p) • fresnelPhiGrad ε p - fresnelPsiGrad ε p)) p := by
  have hPhi := hasGradientAt_fresnelPhi ε p
  have hPhi2 : HasGradientAt (fun y ↦ fresnelPhi ε y ^ 2)
      ((2 * fresnelPhi ε p) • fresnelPhiGrad ε p) p := by
    rw [show (fun y ↦ fresnelPhi ε y ^ 2) = fun y ↦ fresnelPhi ε y * fresnelPhi ε y by ext y; ring]
    convert hasGradientAt_mul_fun hPhi hPhi using 1; rw [← add_smul, two_mul]
  have hd := hasGradientAt_sub_fun hPhi2 (hasGradientAt_fresnelPsi ε p)
  rw [hasGradientAt_iff_hasFDerivAt] at hd ⊢; rw [map_smul, ← one_div]
  exact (Real.hasDerivAt_sqrt hD.ne').comp_hasFDerivAt p hd

theorem hasGradientAt_fresnelHPlus (ε p : Vec3)
    (hD : 0 < fresnelPhi ε p ^ 2 - fresnelPsi ε p) :
    HasGradientAt (fresnelHPlus ε) (fresnelPhiGrad ε p +
      (2 * Real.sqrt (fresnelPhi ε p ^ 2 - fresnelPsi ε p))⁻¹ •
        ((2 * fresnelPhi ε p) • fresnelPhiGrad ε p - fresnelPsiGrad ε p)) p := by
  have hTot := hasGradientAt_add_fun (hasGradientAt_sub_fun (hasGradientAt_fresnelPhi ε p)
    (hasGradientAt_const p (1 : ℝ))) (hasGradientAt_sqrt_disc ε p hD)
  rw [show fresnelHPlus ε = fun y ↦ fresnelPhi ε y - 1 +
    Real.sqrt (fresnelPhi ε y ^ 2 - fresnelPsi ε y) by ext y; exact fresnelHPlus_def ε y]
  convert hTot using 1; rw [sub_zero]
theorem gradient_fresnelHPlus (ε p : Vec3) (hD : 0 < fresnelPhi ε p ^ 2 - fresnelPsi ε p) :
    gradient (fresnelHPlus ε) p = fresnelPhiGrad ε p +
      (2 * Real.sqrt (fresnelPhi ε p ^ 2 - fresnelPsi ε p))⁻¹ •
        ((2 * fresnelPhi ε p) • fresnelPhiGrad ε p - fresnelPsiGrad ε p) :=
  (hasGradientAt_fresnelHPlus ε p hD).gradient

theorem hasGradientAt_fresnelHMinus (ε p : Vec3)
    (hD : 0 < fresnelPhi ε p ^ 2 - fresnelPsi ε p) :
    HasGradientAt (fresnelHMinus ε) (fresnelPhiGrad ε p -
      (2 * Real.sqrt (fresnelPhi ε p ^ 2 - fresnelPsi ε p))⁻¹ •
        ((2 * fresnelPhi ε p) • fresnelPhiGrad ε p - fresnelPsiGrad ε p)) p := by
  have hTot := hasGradientAt_sub_fun (hasGradientAt_sub_fun (hasGradientAt_fresnelPhi ε p)
    (hasGradientAt_const p (1 : ℝ))) (hasGradientAt_sqrt_disc ε p hD)
  rw [show fresnelHMinus ε = fun y ↦ fresnelPhi ε y - 1 -
    Real.sqrt (fresnelPhi ε y ^ 2 - fresnelPsi ε y) by ext y; exact fresnelHMinus_def ε y]
  convert hTot using 1; rw [sub_zero]
theorem gradient_fresnelHMinus (ε p : Vec3) (hD : 0 < fresnelPhi ε p ^ 2 - fresnelPsi ε p) :
    gradient (fresnelHMinus ε) p = fresnelPhiGrad ε p -
      (2 * Real.sqrt (fresnelPhi ε p ^ 2 - fresnelPsi ε p))⁻¹ •
        ((2 * fresnelPhi ε p) • fresnelPhiGrad ε p - fresnelPsiGrad ε p) :=
  (hasGradientAt_fresnelHMinus ε p hD).gradient

private lemma inner_vec3 (x y : Vec3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring

theorem inner_gradient_fresnelPhi (ε p : Vec3) :
    inner ℝ p (gradient (fresnelPhi ε) p) = 2 * fresnelPhi ε p := by
  rw [gradient_fresnelPhi, inner_vec3, fresnelPhiGrad_def, fresnelPhi_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
theorem inner_gradient_fresnelPsi (ε p : Vec3) :
    inner ℝ p (gradient (fresnelPsi ε) p) = 4 * fresnelPsi ε p := by
  rw [gradient_fresnelPsi, inner_vec3, fresnelPsiGrad_def, fresnelPsi_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
theorem inner_gradient_fresnelPoly (ε p : Vec3) :
    inner ℝ p (gradient (fresnelPoly ε) p) = 4 * (fresnelPsi ε p - fresnelPhi ε p) := by
  rw [gradient_fresnelPoly, fresnelPolyGrad_def, inner_sub_right, inner_smul_right,
    ← gradient_fresnelPsi, ← gradient_fresnelPhi, inner_gradient_fresnelPsi,
    inner_gradient_fresnelPhi]; ring

private lemma inner_sheet_grad {ε p : Vec3} {s : ℝ} (hs : s ≠ 0)
    (hsq : s ^ 2 = fresnelPhi ε p ^ 2 - fresnelPsi ε p) :
    inner ℝ p (fresnelPhiGrad ε p + (2 * s)⁻¹ •
      ((2 * fresnelPhi ε p) • fresnelPhiGrad ε p - fresnelPsiGrad ε p)) =
      2 * (fresnelPhi ε p + s) := by
  rw [inner_add_right, inner_smul_right, inner_sub_right, inner_smul_right,
    ← gradient_fresnelPhi, ← gradient_fresnelPsi, inner_gradient_fresnelPhi,
    inner_gradient_fresnelPsi]
  field_simp [hs]; linarith [hsq]

/-- **Euler identity** for the upper Fresnel sheet `H_+`: `p · ∇_p H_+(p) = 2 (H_+(p) + 1)`. -/
theorem inner_gradient_fresnelHPlus (ε p : Vec3)
    (hD : 0 < fresnelPhi ε p ^ 2 - fresnelPsi ε p) :
    inner ℝ p (gradient (fresnelHPlus ε) p) = 2 * (fresnelHPlus ε p + 1) := by
  rw [gradient_fresnelHPlus ε p hD, fresnelHPlus_def]
  have h := inner_sheet_grad (Real.sqrt_pos.mpr hD).ne' (Real.sq_sqrt hD.le); linarith

/-- **Euler identity** for the lower Fresnel sheet `H_-`: `p · ∇_p H_-(p) = 2 (H_-(p) + 1)`. -/
theorem inner_gradient_fresnelHMinus (ε p : Vec3)
    (hD : 0 < fresnelPhi ε p ^ 2 - fresnelPsi ε p) :
    inner ℝ p (gradient (fresnelHMinus ε) p) = 2 * (fresnelHMinus ε p + 1) := by
  rw [gradient_fresnelHMinus ε p hD, fresnelHMinus_def]
  have h := inner_sheet_grad (ε := ε) (p := p) (neg_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne')
    (by rw [neg_sq, Real.sq_sqrt hD.le])
  rw [mul_neg, inv_neg, neg_smul, ← sub_eq_add_neg] at h; linarith

theorem inner_gradient_fresnelHPlus_eq_two {ε p : Vec3}
    (hD : 0 < fresnelPhi ε p ^ 2 - fresnelPsi ε p) (hH : fresnelHPlus ε p = 0) :
    inner ℝ p (gradient (fresnelHPlus ε) p) = 2 := by
  rw [inner_gradient_fresnelHPlus ε p hD, hH]; ring
theorem inner_gradient_fresnelHMinus_eq_two {ε p : Vec3}
    (hD : 0 < fresnelPhi ε p ^ 2 - fresnelPsi ε p) (hH : fresnelHMinus ε p = 0) :
    inner ℝ p (gradient (fresnelHMinus ε) p) = 2 := by
  rw [inner_gradient_fresnelHMinus ε p hD, hH]; ring
theorem inner_half_gradient_fresnelHPlus_eq_one {ε p : Vec3}
    (hD : 0 < fresnelPhi ε p ^ 2 - fresnelPsi ε p) (hH : fresnelHPlus ε p = 0) :
    inner ℝ p ((1 / 2 : ℝ) • gradient (fresnelHPlus ε) p) = 1 := by
  rw [inner_smul_right, inner_gradient_fresnelHPlus_eq_two hD hH]; norm_num
theorem inner_half_gradient_fresnelHMinus_eq_one {ε p : Vec3}
    (hD : 0 < fresnelPhi ε p ^ 2 - fresnelPsi ε p) (hH : fresnelHMinus ε p = 0) :
    inner ℝ p ((1 / 2 : ℝ) • gradient (fresnelHMinus ε) p) = 1 := by
  rw [inner_smul_right, inner_gradient_fresnelHMinus_eq_two hD hH]; norm_num

private lemma half_sheet_grad_eq_normalized {ε p : Vec3} {s : ℝ} (hs : s ≠ 0)
    (hsq : s ^ 2 = fresnelPhi ε p ^ 2 - fresnelPsi ε p) (hsum : fresnelPhi ε p - 1 + s = 0) :
    inner ℝ p (gradient (fresnelPoly ε) p) ≠ 0 ∧
      (1 / 2 : ℝ) • (fresnelPhiGrad ε p + (2 * s)⁻¹ •
        ((2 * fresnelPhi ε p) • fresnelPhiGrad ε p - fresnelPsiGrad ε p)) =
        (inner ℝ p (gradient (fresnelPoly ε) p))⁻¹ • gradient (fresnelPoly ε) p := by
  have hs1 : s = 1 - fresnelPhi ε p := by linarith
  have h1 : 1 - fresnelPhi ε p ≠ 0 := by rwa [← hs1]
  have hpsi : fresnelPsi ε p = 2 * fresnelPhi ε p - 1 := by have h := hsq; rw [hs1] at h; linarith
  have hdot : inner ℝ p (gradient (fresnelPoly ε) p) = 4 * (fresnelPhi ε p - 1) := by
    rw [inner_gradient_fresnelPoly, hpsi]; ring
  have hphi_ne : fresnelPhi ε p - 1 ≠ 0 := fun h0 ↦ hs (by linarith)
  refine ⟨by rw [hdot]; exact mul_ne_zero (by norm_num) hphi_ne, ?_⟩
  rw [hs1, hdot, gradient_fresnelPoly, fresnelPolyGrad_def]
  ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [h1, hphi_ne]; ring

theorem half_gradient_fresnelHPlus_eq_normalized_polyGrad {ε p : Vec3}
    (hD : 0 < fresnelPhi ε p ^ 2 - fresnelPsi ε p) (hH : fresnelHPlus ε p = 0) :
    inner ℝ p (gradient (fresnelPoly ε) p) ≠ 0 ∧
      (1 / 2 : ℝ) • gradient (fresnelHPlus ε) p =
        (inner ℝ p (gradient (fresnelPoly ε) p))⁻¹ • gradient (fresnelPoly ε) p := by
  rw [gradient_fresnelHPlus ε p hD]
  exact half_sheet_grad_eq_normalized (Real.sqrt_pos.mpr hD).ne' (Real.sq_sqrt hD.le)
    (by linarith [hH, fresnelHPlus_def ε p])

theorem half_gradient_fresnelHMinus_eq_normalized_polyGrad {ε p : Vec3}
    (hD : 0 < fresnelPhi ε p ^ 2 - fresnelPsi ε p) (hH : fresnelHMinus ε p = 0) :
    inner ℝ p (gradient (fresnelPoly ε) p) ≠ 0 ∧
      (1 / 2 : ℝ) • gradient (fresnelHMinus ε) p =
        (inner ℝ p (gradient (fresnelPoly ε) p))⁻¹ • gradient (fresnelPoly ε) p := by
  rw [gradient_fresnelHMinus ε p hD]
  have h := half_sheet_grad_eq_normalized (ε := ε) (p := p)
    (neg_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne') (by rw [neg_sq, Real.sq_sqrt hD.le])
    (by linarith [hH, fresnelHMinus_def ε p])
  rwa [mul_neg, inv_neg, neg_smul, ← sub_eq_add_neg] at h

/-! ### Legendre transform `D* = 1 / q₃` and ray-surface equations `(p51)–(p59)` -/

theorem coord3_add_inner_proj2_eq_inner_div {p q : Vec3} (hq₂ : q 2 ≠ 0) :
    p 2 + inner ℝ (proj2 p) ((q 2)⁻¹ • proj2 q) = inner ℝ p q / q 2 := by
  rw [inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two, inner_vec3]
  simp only [RCLike.inner_apply, conj_trivial, proj2_zero_coord, proj2_one_coord]
  field_simp [hq₂]; ring

/-- Equation `\label{p51}` / `\label{p53}`: when `p · q = 1` and `v = q₂⁻¹ • proj2 q`,
the Legendre transform equals `p₂ + proj2 p · v = q₂⁻¹`. -/
theorem legendre_eq_inv_coord3 {p q : Vec3} (hpq : inner ℝ p q = 1) (hq₂ : q 2 ≠ 0)
    {v : Vec2} (hv : v = (q 2)⁻¹ • proj2 q) : p 2 + inner ℝ (proj2 p) v = (q 2)⁻¹ := by
  rw [hv, coord3_add_inner_proj2_eq_inner_div hq₂, hpq, one_div]

/-- Ray-surface auxiliary quadratic `α(ε, v)` in equation `\label{p57}`. -/
def rayAlpha (ε : Vec3) (v : Vec2) : ℝ :=
  ((ε 1 + ε 2) * v 0 ^ 2 + (ε 0 + ε 2) * v 1 ^ 2 + (ε 0 + ε 1)) / 2
theorem rayAlpha_def (ε : Vec3) (v : Vec2) :
    rayAlpha ε v = ((ε 1 + ε 2) * v 0 ^ 2 + (ε 0 + ε 2) * v 1 ^ 2 + (ε 0 + ε 1)) / 2 := by
  unfold rayAlpha; rfl

/-- Ray-surface auxiliary quartic `β(ε, v)` in equation `\label{p59}`. -/
def rayBeta (ε : Vec3) (v : Vec2) : ℝ :=
  (v 0 ^ 2 + v 1 ^ 2 + 1) * (ε 1 * ε 2 * v 0 ^ 2 + ε 0 * ε 2 * v 1 ^ 2 + ε 0 * ε 1)
theorem rayBeta_def (ε : Vec3) (v : Vec2) : rayBeta ε v =
    (v 0 ^ 2 + v 1 ^ 2 + 1) * (ε 1 * ε 2 * v 0 ^ 2 + ε 0 * ε 2 * v 1 ^ 2 + ε 0 * ε 1) := by
  unfold rayBeta; rfl

theorem fresnelPhiStar_pack3_one (ε : Vec3) (v : Vec2) :
    fresnelPhiStar ε (pack3 v 1) = rayAlpha ε v := by
  rw [fresnelPhiStar_def, rayAlpha_def]; simp [pack3_zero_coord, pack3_one_coord, pack3_two_coord]
theorem fresnelPsiStar_pack3_one (ε : Vec3) (v : Vec2) :
    fresnelPsiStar ε (pack3 v 1) = rayBeta ε v := by
  rw [fresnelPsiStar_def, rayBeta_def]; simp [pack3_zero_coord, pack3_one_coord, pack3_two_coord]
theorem rayAlpha_sq_sub_rayBeta_nonneg (ε : Vec3) (v : Vec2) :
    0 ≤ rayAlpha ε v ^ 2 - rayBeta ε v := by
  rw [← fresnelPhiStar_pack3_one, ← fresnelPsiStar_pack3_one]
  exact fresnelPhiStar_sq_sub_fresnelPsiStar_nonneg ε (pack3 v 1)

theorem fresnelHStarPlus_smul_pack3_one (ε : Vec3) (v : Vec2) (q₃ : ℝ) :
    fresnelHStarPlus ε (q₃ • pack3 v 1) =
      q₃ ^ 2 * (rayAlpha ε v + Real.sqrt (rayAlpha ε v ^ 2 - rayBeta ε v)) - 1 := by
  have h := fresnelHStarPlus_smul ε q₃ (pack3 v 1)
  rw [fresnelHStarPlus_def ε (pack3 v 1), fresnelPhiStar_pack3_one,
    fresnelPsiStar_pack3_one] at h; linarith
theorem fresnelHStarMinus_smul_pack3_one (ε : Vec3) (v : Vec2) (q₃ : ℝ) :
    fresnelHStarMinus ε (q₃ • pack3 v 1) =
      q₃ ^ 2 * (rayAlpha ε v - Real.sqrt (rayAlpha ε v ^ 2 - rayBeta ε v)) - 1 := by
  have h := fresnelHStarMinus_smul ε q₃ (pack3 v 1)
  rw [fresnelHStarMinus_def ε (pack3 v 1), fresnelPhiStar_pack3_one,
    fresnelPsiStar_pack3_one] at h; linarith

private lemma smul_pack3_proj2_one {q : Vec3} (hq₂ : q 2 ≠ 0) :
    q 2 • pack3 ((q 2)⁻¹ • proj2 q) 1 = q := by
  ext i; fin_cases i <;>
    simp [pack3_zero_coord, pack3_one_coord, pack3_two_coord,
      proj2_zero_coord, proj2_one_coord, mul_inv_cancel_left₀ hq₂]

/-- Equation `\label{p55}` for the upper ray-surface sheet `H*_+ = 0`. -/
theorem fresnelHStarPlus_eq_zero_iff_raySurface (ε : Vec3) (v : Vec2) (q₃ : ℝ) :
    fresnelHStarPlus ε (q₃ • pack3 v 1) = 0 ↔
      q₃ ^ 2 * (rayAlpha ε v + Real.sqrt (rayAlpha ε v ^ 2 - rayBeta ε v)) = 1 := by
  rw [fresnelHStarPlus_smul_pack3_one, sub_eq_zero]
/-- Equation `\label{p55}` for the lower ray-surface sheet `H*_- = 0`. -/
theorem fresnelHStarMinus_eq_zero_iff_raySurface (ε : Vec3) (v : Vec2) (q₃ : ℝ) :
    fresnelHStarMinus ε (q₃ • pack3 v 1) = 0 ↔
      q₃ ^ 2 * (rayAlpha ε v - Real.sqrt (rayAlpha ε v ^ 2 - rayBeta ε v)) = 1 := by
  rw [fresnelHStarMinus_smul_pack3_one, sub_eq_zero]
theorem fresnelHStarPlus_eq_zero_iff_raySurface' {ε q : Vec3} (hq₂ : q 2 ≠ 0)
    {v : Vec2} (hv : v = (q 2)⁻¹ • proj2 q) : fresnelHStarPlus ε q = 0 ↔
      q 2 ^ 2 * (rayAlpha ε v + Real.sqrt (rayAlpha ε v ^ 2 - rayBeta ε v)) = 1 := by
  rw [← fresnelHStarPlus_eq_zero_iff_raySurface, hv, smul_pack3_proj2_one hq₂]
theorem fresnelHStarMinus_eq_zero_iff_raySurface' {ε q : Vec3} (hq₂ : q 2 ≠ 0)
    {v : Vec2} (hv : v = (q 2)⁻¹ • proj2 q) : fresnelHStarMinus ε q = 0 ↔
      q 2 ^ 2 * (rayAlpha ε v - Real.sqrt (rayAlpha ε v ^ 2 - rayBeta ε v)) = 1 := by
  rw [← fresnelHStarMinus_eq_zero_iff_raySurface, hv, smul_pack3_proj2_one hq₂]

private lemma inv_coord_eq_sqrt_iff {q₃ A : ℝ} (hq₃ : 0 < q₃) :
    q₃ ^ 2 * A = 1 ↔ q₃⁻¹ = Real.sqrt A := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hA : A = (q₃⁻¹) ^ 2 := by field_simp [hq₃.ne'] at h ⊢; linarith
    rw [hA, Real.sqrt_sq (inv_pos.mpr hq₃).le]
  · have hs : 0 < Real.sqrt A := by rw [← h]; exact inv_pos.mpr hq₃
    have hsq : (q₃⁻¹) ^ 2 = A := by rw [h, Real.sq_sqrt (Real.sqrt_pos.mp hs).le]
    field_simp [hq₃.ne'] at hsq ⊢; linarith

theorem inv_coord3_eq_sqrt_of_fresnelHStarPlus {ε q : Vec3} (hq₂ : 0 < q 2)
    {v : Vec2} (hv : v = (q 2)⁻¹ • proj2 q) : fresnelHStarPlus ε q = 0 ↔
      (q 2)⁻¹ = Real.sqrt (rayAlpha ε v + Real.sqrt (rayAlpha ε v ^ 2 - rayBeta ε v)) :=
  (fresnelHStarPlus_eq_zero_iff_raySurface' hq₂.ne' hv).trans (inv_coord_eq_sqrt_iff hq₂)
theorem inv_coord3_eq_sqrt_of_fresnelHStarMinus {ε q : Vec3} (hq₂ : 0 < q 2)
    {v : Vec2} (hv : v = (q 2)⁻¹ • proj2 q) : fresnelHStarMinus ε q = 0 ↔
      (q 2)⁻¹ = Real.sqrt (rayAlpha ε v - Real.sqrt (rayAlpha ε v ^ 2 - rayBeta ε v)) :=
  (fresnelHStarMinus_eq_zero_iff_raySurface' hq₂.ne' hv).trans (inv_coord_eq_sqrt_iff hq₂)

/-! ### Full triaxial algebraic reciprocity `P(ε, p) = 0 ⇒ P*(ε, q) = 0` -/

private lemma fresnelPoly_mul_eps {ε p : Vec3} (h0 : ε 0 ≠ 0) (h1 : ε 1 ≠ 0) (h2 : ε 2 ≠ 0) :
    let r := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
    ε 0 * ε 1 * ε 2 * fresnelPoly ε p =
      p 0 ^ 2 * (r - ε 1) * (r - ε 2) + p 1 ^ 2 * (r - ε 0) * (r - ε 2) +
        p 2 ^ 2 * (r - ε 0) * (r - ε 1) - (r - ε 0) * (r - ε 1) * (r - ε 2) := by
  rw [fresnelPoly_def, fresnelPhi_def, fresnelPsi_def]; field_simp [h0, h1, h2]; ring
private lemma fresnelPolyStar_eq_poly (ε q : Vec3) :
    let R := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2
    fresnelPolyStar ε q =
      ε 0 * q 0 ^ 2 * (ε 1 * R - 1) * (ε 2 * R - 1) +
        ε 1 * q 1 ^ 2 * (ε 0 * R - 1) * (ε 2 * R - 1) +
        ε 2 * q 2 ^ 2 * (ε 0 * R - 1) * (ε 1 * R - 1) -
        (ε 0 * R - 1) * (ε 1 * R - 1) * (ε 2 * R - 1) := by
  rw [fresnelPolyStar_def, fresnelPhiStar_def, fresnelPsiStar_def]; ring
private lemma fresnelPolyGrad_zero {ε p : Vec3} (h0 : ε 0 ≠ 0) (h1 : ε 1 ≠ 0) (h2 : ε 2 ≠ 0) :
    let r := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
    ε 0 * ε 1 * ε 2 * fresnelPolyGrad ε p 0 =
      2 * p 0 * (ε 0 * r + p 0 ^ 2 * ε 0 + p 1 ^ 2 * ε 1 + p 2 ^ 2 * ε 2 -
        ε 0 * (ε 1 + ε 2)) := by
  rw [fresnelPolyGrad_def, fresnelPsiGrad_def, fresnelPhiGrad_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  field_simp [h0, h1, h2]; ring

private def shift3 (x : Vec3) : Vec3 := !₂[x 1, x 2, x 0]
private lemma shift3_zero (x : Vec3) : shift3 x 0 = x 1 := rfl
private lemma shift3_one (x : Vec3) : shift3 x 1 = x 2 := rfl
private lemma shift3_two (x : Vec3) : shift3 x 2 = x 0 := rfl
private lemma shift3_smul (a : ℝ) (x : Vec3) : shift3 (a • x) = a • shift3 x := by
  ext i; fin_cases i <;> rfl
private lemma fresnelPoly_shift3 (ε p : Vec3) :
    fresnelPoly (shift3 ε) (shift3 p) = fresnelPoly ε p := by
  simp only [fresnelPoly_def, fresnelPhi_def, fresnelPsi_def, shift3_zero, shift3_one,
    shift3_two, div_eq_mul_inv, mul_inv_rev]; ring
private lemma fresnelPolyStar_shift3 (ε q : Vec3) :
    fresnelPolyStar (shift3 ε) (shift3 q) = fresnelPolyStar ε q := by
  simp only [fresnelPolyStar_def, fresnelPhiStar_def, fresnelPsiStar_def,
    shift3_zero, shift3_one, shift3_two]; ring
private lemma fresnelPolyGrad_shift3 (ε p : Vec3) :
    fresnelPolyGrad (shift3 ε) (shift3 p) = shift3 (fresnelPolyGrad ε p) := by
  ext i; fin_cases i <;> (simp [fresnelPolyGrad_def, fresnelPsiGrad_def, fresnelPhiGrad_def, shift3,
    -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring)
private lemma inner_shift3 (x y : Vec3) : inner ℝ (shift3 x) (shift3 y) = inner ℝ x y := by
  rw [inner_vec3, inner_vec3]; simp only [shift3_zero, shift3_one, shift3_two]; ring

private lemma fresnelPolyGrad_one {ε p : Vec3} (h0 : ε 0 ≠ 0) (h1 : ε 1 ≠ 0) (h2 : ε 2 ≠ 0) :
    let r := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
    ε 0 * ε 1 * ε 2 * fresnelPolyGrad ε p 1 = 2 * p 1 * (ε 1 * r + p 0 ^ 2 * ε 0 +
      p 1 ^ 2 * ε 1 + p 2 ^ 2 * ε 2 - ε 1 * (ε 0 + ε 2)) := by
  have h := fresnelPolyGrad_zero (ε := shift3 ε) (p := shift3 p) h1 h2 h0
  rw [fresnelPolyGrad_shift3, shift3_zero] at h
  simp only [shift3_zero, shift3_one, shift3_two] at h; dsimp only; linear_combination h
private lemma fresnelPolyGrad_two {ε p : Vec3} (h0 : ε 0 ≠ 0) (h1 : ε 1 ≠ 0) (h2 : ε 2 ≠ 0) :
    let r := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
    ε 0 * ε 1 * ε 2 * fresnelPolyGrad ε p 2 = 2 * p 2 * (ε 2 * r + p 0 ^ 2 * ε 0 +
      p 1 ^ 2 * ε 1 + p 2 ^ 2 * ε 2 - ε 2 * (ε 0 + ε 1)) := by
  have h := fresnelPolyGrad_one (ε := shift3 ε) (p := shift3 p) h1 h2 h0
  rw [fresnelPolyGrad_shift3, shift3_one] at h
  simp only [shift3_zero, shift3_one, shift3_two] at h; dsimp only; linear_combination h

private lemma fresnelPolyStar_eq_zero_of_normSq_eq_zero {ε p : Vec3}
    (hε₀ : 0 < ε 0) (hε₁ : 0 < ε 1) (hε₂ : 0 < ε 2) (hP : fresnelPoly ε p = 0)
    (hdot : inner ℝ p (fresnelPolyGrad ε p) ≠ 0) (hr : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = ε 0) :
    fresnelPolyStar ε ((inner ℝ p (fresnelPolyGrad ε p))⁻¹ • fresnelPolyGrad ε p) = 0 := by
  have hmul := fresnelPoly_mul_eps (p := p) hε₀.ne' hε₁.ne' hε₂.ne'
  dsimp only at hmul; rw [hr, hP, mul_zero] at hmul
  have hp0_sq : p 0 ^ 2 * (ε 0 - ε 1) * (ε 0 - ε 2) = 0 := by linarith
  have hp0_prod : p 0 * (ε 0 - ε 1) * (ε 0 - ε 2) = 0 :=
    sq_eq_zero_iff.mp (by linear_combination ((ε 0 - ε 1) * (ε 0 - ε 2)) * hp0_sq)
  set c : ℝ := 2 * (p 0 ^ 2 * ε 0 + p 1 ^ 2 * ε 1 + p 2 ^ 2 * ε 2 - ε 1 * ε 2)
  have hgrad : (ε 0 * ε 1 * ε 2) • fresnelPolyGrad ε p = c • p := by
    ext i; fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul]
    · erw [fresnelPolyGrad_zero hε₀.ne' hε₁.ne' hε₂.ne', hr]
      dsimp [c]; linear_combination 2 * hp0_prod
    · erw [fresnelPolyGrad_one hε₀.ne' hε₁.ne' hε₂.ne', hr]; dsimp [c]; ring
    · erw [fresnelPolyGrad_two hε₀.ne' hε₁.ne' hε₂.ne', hr]; dsimp [c]; ring
  have hinner_eq : ε 0 * ε 1 * ε 2 * inner ℝ p (fresnelPolyGrad ε p) = c * ε 0 := by
    rw [← inner_smul_right, hgrad, inner_smul_right, inner_vec3]; linear_combination c * hr
  have hq : (inner ℝ p (fresnelPolyGrad ε p))⁻¹ • fresnelPolyGrad ε p = (ε 0)⁻¹ • p := by
    refine smul_right_injective Vec3
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hε₀.ne' hε₁.ne') hε₂.ne') hdot) ?_
    dsimp only
    calc (ε 0 * ε 1 * ε 2 * inner ℝ p (fresnelPolyGrad ε p)) •
          ((inner ℝ p (fresnelPolyGrad ε p))⁻¹ • fresnelPolyGrad ε p)
        = (ε 0 * ε 1 * ε 2) • fresnelPolyGrad ε p := by rw [mul_smul, smul_inv_smul₀ hdot]
      _ = (ε 0 * ε 1 * ε 2 * inner ℝ p (fresnelPolyGrad ε p)) • ((ε 0)⁻¹ • p) := by
          rw [hgrad, smul_smul, show ε 0 * ε 1 * ε 2 * inner ℝ p (fresnelPolyGrad ε p) *
            (ε 0)⁻¹ = c by rw [hinner_eq]; field_simp [hε₀.ne']]
  rw [hq, fresnelPolyStar_eq_poly]
  have hR : ((ε 0)⁻¹ • p) 0 ^ 2 + ((ε 0)⁻¹ • p) 1 ^ 2 + ((ε 0)⁻¹ • p) 2 ^ 2 = (ε 0)⁻¹ := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show ((ε 0)⁻¹ * p 0) ^ 2 + ((ε 0)⁻¹ * p 1) ^ 2 + ((ε 0)⁻¹ * p 2) ^ 2 =
      (ε 0)⁻¹ ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) by ring, hr]; field_simp [hε₀.ne']
  dsimp only; rw [hR, show ε 0 * (ε 0)⁻¹ - 1 = 0 by field_simp [hε₀.ne']; ring]
  simp only [mul_zero, zero_mul, add_zero, sub_zero, PiLp.smul_apply, smul_eq_mul]
  field_simp [hε₀.ne']; linarith

private lemma poly_grad_generic_id (e0 e1 e2 u0 u1 u2 r d0 d1 d2 S1 S2 : ℝ)
    (hd0 : d0 ≠ 0) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hr : r = u0 + u1 + u2)
    (hde0 : d0 = r - e0) (hde1 : d1 = r - e1) (hde2 : d2 = r - e2)
    (hS1_def : S1 = u0 / d0 + u1 / d1 + u2 / d2)
    (hS2_def : S2 = u0 / d0 ^ 2 + u1 / d1 ^ 2 + u2 / d2 ^ 2) (hS1 : S1 = 1) :
    e0 * r + u0 * e0 + u1 * e1 + u2 * e2 - e0 * (e1 + e2) = d0 * d1 * d2 * (d0⁻¹ - S2) := by
  have hcomb : (d1 * d2 + d0 * d2 + d0 * d1) * S1 - d0 * d1 * d2 * S2 =
      u0 * (d1 + d2) + u1 * (d0 + d2) + u2 * (d0 + d1) := by
    rw [hS1_def, hS2_def]; field_simp [hd0, hd1, hd2]; ring
  rw [hS1, mul_one] at hcomb
  rw [show d0 * d1 * d2 * (d0⁻¹ - S2) = d1 * d2 - (d1 * d2 + d0 * d2 + d0 * d1) +
    (u0 * (d1 + d2) + u1 * (d0 + d2) + u2 * (d0 + d1)) by rw [← hcomb]; field_simp [hd0]; ring,
    hde0, hde1, hde2, hr]; ring

private lemma bornWolf_ray_coords {ε p : Vec3}
    (hε₀ : 0 < ε 0) (hε₁ : 0 < ε 1) (hε₂ : 0 < ε 2) (hP : fresnelPoly ε p = 0)
    (hdot : inner ℝ p (fresnelPolyGrad ε p) ≠ 0) (hr₀ : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≠ ε 0)
    (hr₁ : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≠ ε 1) (hr₂ : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≠ ε 2) :
    let r := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
    let d₀ := r - ε 0; let d₁ := r - ε 1; let d₂ := r - ε 2
    let S₁ := p 0 ^ 2 / d₀ + p 1 ^ 2 / d₁ + p 2 ^ 2 / d₂
    let S₂ := p 0 ^ 2 / d₀ ^ 2 + p 1 ^ 2 / d₁ ^ 2 + p 2 ^ 2 / d₂ ^ 2
    let K := 1 - r * S₂
    let q := (inner ℝ p (fresnelPolyGrad ε p))⁻¹ • fresnelPolyGrad ε p
    S₁ = 1 ∧ K ≠ 0 ∧ q 0 = p 0 * (d₀⁻¹ - S₂) / K ∧
      q 1 = p 1 * (d₁⁻¹ - S₂) / K ∧ q 2 = p 2 * (d₂⁻¹ - S₂) / K := by
  intro r d₀ d₁ d₂ S₁ S₂ K q
  have hd₀ : d₀ ≠ 0 := sub_ne_zero.mpr hr₀
  have hd₁ : d₁ ≠ 0 := sub_ne_zero.mpr hr₁
  have hd₂ : d₂ ≠ 0 := sub_ne_zero.mpr hr₂
  have hS₁ : S₁ = 1 := by
    have hmul := fresnelPoly_mul_eps (p := p) hε₀.ne' hε₁.ne' hε₂.ne'
    dsimp only at hmul; rw [hP, mul_zero] at hmul
    have hprod : d₀ * d₁ * d₂ * (S₁ - 1) = 0 := by
      dsimp [S₁]; field_simp [hd₀, hd₁, hd₂]; dsimp [d₀, d₁, d₂, r]; linarith
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero hd₀ hd₁) hd₂))
  have hg0 : ε 0 * ε 1 * ε 2 * fresnelPolyGrad ε p 0 = 2 * d₀ * d₁ * d₂ * (p 0 * (d₀⁻¹ - S₂)) := by
    rw [fresnelPolyGrad_zero hε₀.ne' hε₁.ne' hε₂.ne']
    linear_combination 2 * p 0 * poly_grad_generic_id (ε 0) (ε 1) (ε 2) (p 0 ^ 2) (p 1 ^ 2)
      (p 2 ^ 2) r d₀ d₁ d₂ S₁ S₂ hd₀ hd₁ hd₂ rfl rfl rfl rfl rfl rfl hS₁
  have hg1 : ε 0 * ε 1 * ε 2 * fresnelPolyGrad ε p 1 = 2 * d₀ * d₁ * d₂ * (p 1 * (d₁⁻¹ - S₂)) := by
    rw [fresnelPolyGrad_one hε₀.ne' hε₁.ne' hε₂.ne']
    linear_combination 2 * p 1 * poly_grad_generic_id (ε 1) (ε 2) (ε 0) (p 1 ^ 2) (p 2 ^ 2)
      (p 0 ^ 2) r d₁ d₂ d₀ S₁ S₂ hd₁ hd₂ hd₀ (by dsimp [r]; ring) rfl rfl rfl
      (by dsimp [S₁]; ring) (by dsimp [S₂]; ring) hS₁
  have hg2 : ε 0 * ε 1 * ε 2 * fresnelPolyGrad ε p 2 = 2 * d₀ * d₁ * d₂ * (p 2 * (d₂⁻¹ - S₂)) := by
    rw [fresnelPolyGrad_two hε₀.ne' hε₁.ne' hε₂.ne']
    linear_combination 2 * p 2 * poly_grad_generic_id (ε 2) (ε 0) (ε 1) (p 2 ^ 2) (p 0 ^ 2)
      (p 1 ^ 2) r d₂ d₀ d₁ S₁ S₂ hd₂ hd₀ hd₁ (by dsimp [r]; ring) rfl rfl rfl
      (by dsimp [S₁]; ring) (by dsimp [S₂]; ring) hS₁
  have hinner_eq : ε 0 * ε 1 * ε 2 * inner ℝ p (fresnelPolyGrad ε p) = 2 * d₀ * d₁ * d₂ * K := by
    have hS : p 0 * (p 0 * (d₀⁻¹ - S₂)) + p 1 * (p 1 * (d₁⁻¹ - S₂)) +
        p 2 * (p 2 * (d₂⁻¹ - S₂)) = K := by
      dsimp [K]; rw [← hS₁]; dsimp [S₁, S₂, r]; field_simp [hd₀, hd₁, hd₂]; ring
    rw [inner_vec3]
    linear_combination p 0 * hg0 + p 1 * hg1 + p 2 * hg2 + 2 * d₀ * d₁ * d₂ * hS
  have hK : K ≠ 0 := fun hK0 ↦ absurd (by rwa [hK0, mul_zero] at hinner_eq)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hε₀.ne' hε₁.ne') hε₂.ne') hdot)
  have hcoord : ∀ g y : ℝ, ε 0 * ε 1 * ε 2 * g = 2 * d₀ * d₁ * d₂ * y →
      (inner ℝ p (fresnelPolyGrad ε p))⁻¹ * g = y / K := fun g y hg ↦
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hε₀.ne' hε₁.ne') hε₂.ne') hdot) <|
      by rw [show _ * ((inner ℝ p (fresnelPolyGrad ε p))⁻¹ * g) = ε 0 * ε 1 * ε 2 * g by
          field_simp [hdot], hg, hinner_eq]; field_simp [hK]
  exact ⟨hS₁, hK, hcoord _ _ hg0, hcoord _ _ hg1, hcoord _ _ hg2⟩

private lemma polyStar_bw_factor (ε₀ ε₁ ε₂ a₀ a₁ a₂ B₀ B₁ B₂ : ℝ) :
    ε₀ * (-a₀ * B₀) ^ 2 * B₁ * B₂ + ε₁ * (-a₁ * B₁) ^ 2 * B₀ * B₂ +
      ε₂ * (-a₂ * B₂) ^ 2 * B₀ * B₁ - B₀ * B₁ * B₂ =
    B₀ * B₁ * B₂ * (ε₀ * a₀ ^ 2 * B₀ + ε₁ * a₁ ^ 2 * B₁ + ε₂ * a₂ ^ 2 * B₂ - 1) := by ring

private lemma fresnelPolyStar_generic_case {ε p : Vec3}
    (hε₀ : 0 < ε 0) (hε₁ : 0 < ε 1) (hε₂ : 0 < ε 2) (hP : fresnelPoly ε p = 0)
    (hdot : inner ℝ p (fresnelPolyGrad ε p) ≠ 0) (hr₀ : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≠ ε 0)
    (hr₁ : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≠ ε 1) (hr₂ : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≠ ε 2) :
    fresnelPolyStar ε ((inner ℝ p (fresnelPolyGrad ε p))⁻¹ • fresnelPolyGrad ε p) = 0 := by
  set r := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
  set d₀ := r - ε 0; set d₁ := r - ε 1; set d₂ := r - ε 2
  have hd₀ : d₀ ≠ 0 := sub_ne_zero.mpr hr₀
  have hd₁ : d₁ ≠ 0 := sub_ne_zero.mpr hr₁
  have hd₂ : d₂ ≠ 0 := sub_ne_zero.mpr hr₂
  set S₁ := p 0 ^ 2 / d₀ + p 1 ^ 2 / d₁ + p 2 ^ 2 / d₂
  set S₂ := p 0 ^ 2 / d₀ ^ 2 + p 1 ^ 2 / d₁ ^ 2 + p 2 ^ 2 / d₂ ^ 2
  set K := 1 - r * S₂; set q := (inner ℝ p (fresnelPolyGrad ε p))⁻¹ • fresnelPolyGrad ε p
  obtain ⟨hS₁, hK, hq0, hq1, hq2⟩ := bornWolf_ray_coords hε₀ hε₁ hε₂ hP hdot hr₀ hr₁ hr₂
  change S₁ = 1 at hS₁; change K ≠ 0 at hK; change q 0 = p 0 * (d₀⁻¹ - S₂) / K at hq0
  change q 1 = p 1 * (d₁⁻¹ - S₂) / K at hq1; change q 2 = p 2 * (d₂⁻¹ - S₂) / K at hq2
  have hR : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = -S₂ / K := by
    rw [hq0, hq1, hq2, show (p 0 * (d₀⁻¹ - S₂) / K) ^ 2 + (p 1 * (d₁⁻¹ - S₂) / K) ^ 2 +
      (p 2 * (d₂⁻¹ - S₂) / K) ^ 2 = (S₂ - 2 * S₂ * S₁ + r * S₂ ^ 2) / K ^ 2 by
        dsimp [S₁, S₂, r]; ring, hS₁, show (S₂ - 2 * S₂ * 1 + r * S₂ ^ 2) / K ^ 2 =
      S₂ * (-K) / K ^ 2 by dsimp [K]; ring]; field_simp [hK]
  set R := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2
  set B₀ := ε 0 * R - 1; set B₁ := ε 1 * R - 1; set B₂ := ε 2 * R - 1
  have hB (ei di pi : ℝ) (hdi : di = r - ei) (hne : di ≠ 0) :
      pi * (di⁻¹ - S₂) / K = -(pi / di) * (ei * R - 1) := by
    rw [hR, show ei = r - di by linarith]; field_simp [hne, hK]; dsimp [K]; ring
  have hq0_B : q 0 = -(p 0 / d₀) * B₀ := hq0.trans (hB _ _ _ rfl hd₀)
  have hq1_B : q 1 = -(p 1 / d₁) * B₁ := hq1.trans (hB _ _ _ rfl hd₁)
  have hq2_B : q 2 = -(p 2 / d₂) * B₂ := hq2.trans (hB _ _ _ rfl hd₂)
  have he : ε 0 = r - d₀ ∧ ε 1 = r - d₁ ∧ ε 2 = r - d₂ :=
    ⟨by dsimp [d₀]; ring, by dsimp [d₁]; ring, by dsimp [d₂]; ring⟩
  have hsum1 : ε 0 * (p 0 / d₀) ^ 2 + ε 1 * (p 1 / d₁) ^ 2 + ε 2 * (p 2 / d₂) ^ 2 = -K := by
    rw [he.1, he.2.1, he.2.2, show (r - d₀) * (p 0 / d₀) ^ 2 + (r - d₁) * (p 1 / d₁) ^ 2 +
      (r - d₂) * (p 2 / d₂) ^ 2 = r * S₂ - S₁ by dsimp [S₁, S₂]; field_simp [hd₀, hd₁, hd₂]; ring,
      hS₁]; dsimp [K]; ring
  have hsum2 : ε 0 ^ 2 * (p 0 / d₀) ^ 2 + ε 1 ^ 2 * (p 1 / d₁) ^ 2 +
      ε 2 ^ 2 * (p 2 / d₂) ^ 2 = -r * K := by
    rw [he.1, he.2.1, he.2.2, show (r - d₀) ^ 2 * (p 0 / d₀) ^ 2 + (r - d₁) ^ 2 * (p 1 / d₁) ^ 2 +
      (r - d₂) ^ 2 * (p 2 / d₂) ^ 2 = r ^ 2 * S₂ - 2 * r * S₁ + r by
        dsimp [S₁, S₂, r]; field_simp [hd₀, hd₁, hd₂]; ring, hS₁]; dsimp [K]; ring
  have hbracket : ε 0 * (p 0 / d₀) ^ 2 * B₀ + ε 1 * (p 1 / d₁) ^ 2 * B₁ +
      ε 2 * (p 2 / d₂) ^ 2 * B₂ - 1 = 0 := by
    rw [show ε 0 * (p 0 / d₀) ^ 2 * B₀ + ε 1 * (p 1 / d₁) ^ 2 * B₁ + ε 2 * (p 2 / d₂) ^ 2 * B₂ -
      1 = R * (ε 0 ^ 2 * (p 0 / d₀) ^ 2 + ε 1 ^ 2 * (p 1 / d₁) ^ 2 + ε 2 ^ 2 * (p 2 / d₂) ^ 2) -
      (ε 0 * (p 0 / d₀) ^ 2 + ε 1 * (p 1 / d₁) ^ 2 + ε 2 * (p 2 / d₂) ^ 2) - 1 by
        dsimp [B₀, B₁, B₂]; ring, hsum1, hsum2, hR]
    field_simp [hK]; dsimp [K]; ring
  have hstar := fresnelPolyStar_eq_poly ε q; dsimp only at hstar
  change fresnelPolyStar ε q = ε 0 * q 0 ^ 2 * B₁ * B₂ + ε 1 * q 1 ^ 2 * B₀ * B₂ +
      ε 2 * q 2 ^ 2 * B₀ * B₁ - B₀ * B₁ * B₂ at hstar
  rw [hstar, hq0_B, hq1_B, hq2_B,
    polyStar_bw_factor (ε 0) (ε 1) (ε 2) (p 0 / d₀) (p 1 / d₁) (p 2 / d₂) B₀ B₁ B₂,
    hbracket, mul_zero]

/-- Born-Wolf orthogonality in the generic triaxial case (`‖p‖² ≠ εᵢ`): setting
`uᵢ = pᵢ / (‖p‖² - εᵢ)`, the ray vector `q = ∇_p P / (p · ∇_p P)` satisfies `u · q = 0`. -/
theorem bornWolf_orthogonality {ε p : Vec3}
    (hε₀ : 0 < ε 0) (hε₁ : 0 < ε 1) (hε₂ : 0 < ε 2)
    (hP : fresnelPoly ε p = 0) (hdot : inner ℝ p (gradient (fresnelPoly ε) p) ≠ 0)
    (hr₀ : ‖p‖ ^ 2 ≠ ε 0) (hr₁ : ‖p‖ ^ 2 ≠ ε 1) (hr₂ : ‖p‖ ^ 2 ≠ ε 2) :
    let r := ‖p‖ ^ 2
    let u : Vec3 := !₂[p 0 / (r - ε 0), p 1 / (r - ε 1), p 2 / (r - ε 2)]
    let q := (inner ℝ p (gradient (fresnelPoly ε) p))⁻¹ • gradient (fresnelPoly ε) p
    inner ℝ u q = 0 := by
  intro r u q
  have hr_eq : r = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    dsimp [r]; rw [← real_inner_self_eq_norm_sq, inner_vec3]; ring
  have hdot' : inner ℝ p (fresnelPolyGrad ε p) ≠ 0 := by rwa [← gradient_fresnelPoly]
  obtain ⟨hS₁, hK, hq0, hq1, hq2⟩ :=
    bornWolf_ray_coords hε₀ hε₁ hε₂ hP hdot' (hr_eq ▸ hr₀) (hr_eq ▸ hr₁) (hr_eq ▸ hr₂)
  rw [← hr_eq] at hq0 hq1 hq2 hS₁ hK
  set d₀ := r - ε 0; set d₁ := r - ε 1; set d₂ := r - ε 2
  set S₁ := p 0 ^ 2 / d₀ + p 1 ^ 2 / d₁ + p 2 ^ 2 / d₂
  set S₂ := p 0 ^ 2 / d₀ ^ 2 + p 1 ^ 2 / d₁ ^ 2 + p 2 ^ 2 / d₂ ^ 2
  change S₁ = 1 at hS₁; change 1 - r * S₂ ≠ 0 at hK
  have hq' : q = (inner ℝ p (fresnelPolyGrad ε p))⁻¹ • fresnelPolyGrad ε p := by
    dsimp [q]; rw [gradient_fresnelPoly]
  rw [inner_vec3, show u 0 = p 0 / d₀ from rfl, show u 1 = p 1 / d₁ from rfl,
    show u 2 = p 2 / d₂ from rfl, hq', hq0, hq1, hq2]
  rw [show (p 0 / d₀) * (p 0 * (d₀⁻¹ - S₂) / (1 - r * S₂)) +
    (p 1 / d₁) * (p 1 * (d₁⁻¹ - S₂) / (1 - r * S₂)) +
    (p 2 / d₂) * (p 2 * (d₂⁻¹ - S₂) / (1 - r * S₂)) = (S₂ - S₁ * S₂) / (1 - r * S₂) by
      dsimp [S₁, S₂]; field_simp [hK, sub_ne_zero.mpr hr₀, sub_ne_zero.mpr hr₁,
        sub_ne_zero.mpr hr₂]; ring, hS₁]; ring

private lemma fresnelPolyStar_shift3_eq {ε p : Vec3}
    (h : fresnelPolyStar (shift3 ε) ((inner ℝ (shift3 p)
      (fresnelPolyGrad (shift3 ε) (shift3 p)))⁻¹ • fresnelPolyGrad (shift3 ε) (shift3 p)) = 0) :
    fresnelPolyStar ε ((inner ℝ p (fresnelPolyGrad ε p))⁻¹ • fresnelPolyGrad ε p) = 0 := by
  rwa [fresnelPolyGrad_shift3, inner_shift3, ← shift3_smul, fresnelPolyStar_shift3] at h

/-- **Full triaxial algebraic reciprocity**: for any `ε > 0` and any nonsingular point `p` of
the Fresnel wave-normal quartic (`P(ε, p) = 0`, `p · ∇_p P(ε, p) ≠ 0`), the normalized ray
vector `q = (p · ∇_p P)⁻¹ • ∇_p P` lies on the Fresnel ray surface (`P*(ε, q) = 0`, hence
`H*_+(ε, q) = 0 ∨ H*_-(ε, q) = 0`). -/
theorem fresnelReciprocity_poly {ε p : Vec3}
    (hε₀ : 0 < ε 0) (hε₁ : 0 < ε 1) (hε₂ : 0 < ε 2)
    (hP : fresnelPoly ε p = 0) (hdot : inner ℝ p (gradient (fresnelPoly ε) p) ≠ 0) :
    let q := (inner ℝ p (gradient (fresnelPoly ε) p))⁻¹ • gradient (fresnelPoly ε) p
    fresnelPolyStar ε q = 0 ∧ (fresnelHStarPlus ε q = 0 ∨ fresnelHStarMinus ε q = 0) := by
  intro q
  have hstar : fresnelPolyStar ε q = 0 := by
    have hdot' : inner ℝ p (fresnelPolyGrad ε p) ≠ 0 := by rwa [← gradient_fresnelPoly]
    rw [show q = (inner ℝ p (fresnelPolyGrad ε p))⁻¹ • fresnelPolyGrad ε p by
      dsimp [q]; rw [gradient_fresnelPoly]]
    by_cases hr₀ : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = ε 0
    · exact fresnelPolyStar_eq_zero_of_normSq_eq_zero hε₀ hε₁ hε₂ hP hdot' hr₀
    · by_cases hr₁ : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = ε 1
      · exact fresnelPolyStar_shift3_eq <| fresnelPolyStar_eq_zero_of_normSq_eq_zero hε₁ hε₂ hε₀
          (by rwa [fresnelPoly_shift3]) (by rwa [fresnelPolyGrad_shift3, inner_shift3])
          (by simp only [shift3_zero, shift3_one, shift3_two]; linarith)
      · by_cases hr₂ : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = ε 2
        · exact fresnelPolyStar_shift3_eq <| fresnelPolyStar_shift3_eq <|
            fresnelPolyStar_eq_zero_of_normSq_eq_zero hε₂ hε₀ hε₁
              (by rwa [fresnelPoly_shift3, fresnelPoly_shift3])
              (by rwa [fresnelPolyGrad_shift3, fresnelPolyGrad_shift3, inner_shift3, inner_shift3])
              (by simp only [shift3_zero, shift3_one, shift3_two]; linarith)
        · exact fresnelPolyStar_generic_case hε₀ hε₁ hε₂ hP hdot' hr₀ hr₁ hr₂
  exact ⟨hstar, (fresnelHStarPlus_eq_zero_or_fresnelHStarMinus_eq_zero_iff ε q).mpr hstar⟩

/-- Triaxial sheet reciprocity on the upper Fresnel sheet `H_+ = 0` off the conical locus
`Φ² - Ψ = 0`. -/
theorem fresnelReciprocity_sheet_plus {ε p : Vec3}
    (hε₀ : 0 < ε 0) (hε₁ : 0 < ε 1) (hε₂ : 0 < ε 2)
    (hD : 0 < fresnelPhi ε p ^ 2 - fresnelPsi ε p) (hH : fresnelHPlus ε p = 0) :
    let q := (1 / 2 : ℝ) • gradient (fresnelHPlus ε) p
    fresnelPolyStar ε q = 0 ∧ (fresnelHStarPlus ε q = 0 ∨ fresnelHStarMinus ε q = 0) := by
  intro q
  obtain ⟨hdot, hq⟩ := half_gradient_fresnelHPlus_eq_normalized_polyGrad hD hH
  have hrec := fresnelReciprocity_poly hε₀ hε₁ hε₂
    ((fresnelHPlus_eq_zero_or_fresnelHMinus_eq_zero_iff ε p).mp (Or.inl hH)) hdot
  dsimp only at hrec; dsimp [q]; rwa [hq]

/-- Triaxial sheet reciprocity on the lower Fresnel sheet `H_- = 0` off the conical locus
`Φ² - Ψ = 0`. -/
theorem fresnelReciprocity_sheet_minus {ε p : Vec3}
    (hε₀ : 0 < ε 0) (hε₁ : 0 < ε 1) (hε₂ : 0 < ε 2)
    (hD : 0 < fresnelPhi ε p ^ 2 - fresnelPsi ε p) (hH : fresnelHMinus ε p = 0) :
    let q := (1 / 2 : ℝ) • gradient (fresnelHMinus ε) p
    fresnelPolyStar ε q = 0 ∧ (fresnelHStarPlus ε q = 0 ∨ fresnelHStarMinus ε q = 0) := by
  intro q
  obtain ⟨hdot, hq⟩ := half_gradient_fresnelHMinus_eq_normalized_polyGrad hD hH
  have hrec := fresnelReciprocity_poly hε₀ hε₁ hε₂
    ((fresnelHPlus_eq_zero_or_fresnelHMinus_eq_zero_iff ε p).mp (Or.inr hH)) hdot
  dsimp only at hrec; dsimp [q]; rwa [hq]

end Papers.arxiv_2606_10745
