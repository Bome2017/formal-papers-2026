module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coppini, Barbara Prinari, "Novel
   periodic solutions and rogue waves of the defocusing scalar and coupled Ablowitz-Ladik
   systems on a nonzero background", arXiv:2606.05123 (v1), https://arxiv.org/abs/2606.05123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05123.DoubleKMBreather

/-!
# Symbolic Hirota Polynomials and Orbit Vanishing for the Double KM Breather (`Sec. 2.4`)

This module defines the symbolic fourth-order Hirota polynomials `doubleKMPolyG`,
`doubleKMPolyF`, `doubleKMPolyDG`, `doubleKMPolyDF` and establishes the vanishing of the eight
base orbit and dispersion-elimination polynomials needed for the bilinear decomposition of the
double Kuznetsov–Ma breather (`arXiv:2606.05123v1`, Section 2.4) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.doubleKMPolyG`, `doubleKMPolyF`, `doubleKMPolyDG`, `doubleKMPolyDF`:
  16-monomial symbolic Hirota polynomials and their symbolic time derivatives.
* `Papers.arxiv_2606_05123.doubleKM_D`, `doubleKM_K11`, `doubleKM_K12`, `doubleKM_K12c`,
  `doubleKM_L12`, `doubleKM_L12c`, `doubleKM_J12`, `doubleKM_J12c`, `doubleKM_Q0111`,
  `doubleKM_d0111`, `doubleKM_Q1111`, `doubleKM_d1111`: base dispersion and orbit polynomials
  and their exact vanishing lemmas modulo the dispersion and coupling-coefficient relations.

## Source correspondence

* `paper.tex:766-818`: symbolic polynomials and coefficient elimination
  underlying the bilinear verification in `Papers.arxiv_2606_05123.DoubleKMBilinear`.
-/

public section

namespace Papers.arxiv_2606_05123

/-! ### Symbolic fourth-order Hirota polynomials -/

/-- Symbolic fourth-order Hirota numerator polynomial `doubleKMPolyG` in `(x₁, y₁, x₂, y₂)`. -/
noncomputable def doubleKMPolyG (W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e x₁ y₁ x₂ y₂ : ℂ) : ℂ :=
  1 - e * (W₁ * x₁ + W₁⁻¹ * y₁ + W₂ * x₂ + W₂⁻¹ * y₂) +
    e ^ 2 * (a₁₁ * x₁ * y₁ + a₂₂ * x₂ * y₂ +
      a₁₂ * (W₁ * W₂ * x₁ * x₂ + W₁⁻¹ * W₂⁻¹ * y₁ * y₂) +
      a₂₁ * (W₁ * W₂⁻¹ * x₁ * y₂ + W₁⁻¹ * W₂ * y₁ * x₂)) -
    e ^ 3 * (a₁₁ * a₁₂ * a₂₁ * (W₂ * x₁ * y₁ * x₂ + W₂⁻¹ * x₁ * y₁ * y₂) +
      a₂₂ * a₁₂ * a₂₁ * (W₁ * x₁ * x₂ * y₂ + W₁⁻¹ * y₁ * x₂ * y₂)) +
    e ^ 4 * (a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 * x₁ * y₁ * x₂ * y₂)

@[simp] theorem doubleKMPolyG_apply (W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e x₁ y₁ x₂ y₂ : ℂ) :
    doubleKMPolyG W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e x₁ y₁ x₂ y₂ =
      1 - e * (W₁ * x₁ + W₁⁻¹ * y₁ + W₂ * x₂ + W₂⁻¹ * y₂) +
        e ^ 2 * (a₁₁ * x₁ * y₁ + a₂₂ * x₂ * y₂ +
          a₁₂ * (W₁ * W₂ * x₁ * x₂ + W₁⁻¹ * W₂⁻¹ * y₁ * y₂) +
          a₂₁ * (W₁ * W₂⁻¹ * x₁ * y₂ + W₁⁻¹ * W₂ * y₁ * x₂)) -
        e ^ 3 * (a₁₁ * a₁₂ * a₂₁ * (W₂ * x₁ * y₁ * x₂ + W₂⁻¹ * x₁ * y₁ * y₂) +
          a₂₂ * a₁₂ * a₂₁ * (W₁ * x₁ * x₂ * y₂ + W₁⁻¹ * y₁ * x₂ * y₂)) +
        e ^ 4 * (a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 * x₁ * y₁ * x₂ * y₂) := by rfl

/-- Symbolic fourth-order Hirota denominator polynomial `doubleKMPolyF` in `(x₁, y₁, x₂, y₂)`. -/
noncomputable def doubleKMPolyF (a₁₁ a₂₂ a₁₂ a₂₁ e x₁ y₁ x₂ y₂ : ℂ) : ℂ :=
  1 + e * (x₁ + y₁ + x₂ + y₂) +
    e ^ 2 * (a₁₁ * x₁ * y₁ + a₂₂ * x₂ * y₂ +
      a₁₂ * (x₁ * x₂ + y₁ * y₂) + a₂₁ * (x₁ * y₂ + y₁ * x₂)) +
    e ^ 3 * (a₁₁ * a₁₂ * a₂₁ * (x₁ * y₁ * x₂ + x₁ * y₁ * y₂) +
      a₂₂ * a₁₂ * a₂₁ * (x₁ * x₂ * y₂ + y₁ * x₂ * y₂)) +
    e ^ 4 * (a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 * x₁ * y₁ * x₂ * y₂)

@[simp] theorem doubleKMPolyF_apply (a₁₁ a₂₂ a₁₂ a₂₁ e x₁ y₁ x₂ y₂ : ℂ) :
    doubleKMPolyF a₁₁ a₂₂ a₁₂ a₂₁ e x₁ y₁ x₂ y₂ =
      1 + e * (x₁ + y₁ + x₂ + y₂) +
        e ^ 2 * (a₁₁ * x₁ * y₁ + a₂₂ * x₂ * y₂ +
          a₁₂ * (x₁ * x₂ + y₁ * y₂) + a₂₁ * (x₁ * y₂ + y₁ * x₂)) +
        e ^ 3 * (a₁₁ * a₁₂ * a₂₁ * (x₁ * y₁ * x₂ + x₁ * y₁ * y₂) +
          a₂₂ * a₁₂ * a₂₁ * (x₁ * x₂ * y₂ + y₁ * x₂ * y₂)) +
        e ^ 4 * (a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 * x₁ * y₁ * x₂ * y₂) := by rfl

/-- Symbolic `i ∂_t` numerator polynomial `doubleKMPolyDG` in `(x₁, y₁, x₂, y₂)`. -/
noncomputable def doubleKMPolyDG
    (W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e d₁ d₁c d₂ d₂c x₁ y₁ x₂ y₂ : ℂ) : ℂ :=
  -(e * (W₁ * d₁ * x₁ + W₁⁻¹ * d₁c * y₁ + W₂ * d₂ * x₂ + W₂⁻¹ * d₂c * y₂)) +
    e ^ 2 * (a₁₁ * (d₁ + d₁c) * x₁ * y₁ + a₂₂ * (d₂ + d₂c) * x₂ * y₂ +
      a₁₂ * (W₁ * W₂ * (d₁ + d₂) * x₁ * x₂ + W₁⁻¹ * W₂⁻¹ * (d₁c + d₂c) * y₁ * y₂) +
      a₂₁ * (W₁ * W₂⁻¹ * (d₁ + d₂c) * x₁ * y₂ + W₁⁻¹ * W₂ * (d₁c + d₂) * y₁ * x₂)) -
    e ^ 3 * (a₁₁ * a₁₂ * a₂₁ *
        (W₂ * (d₁ + d₁c + d₂) * x₁ * y₁ * x₂ + W₂⁻¹ * (d₁ + d₁c + d₂c) * x₁ * y₁ * y₂) +
      a₂₂ * a₁₂ * a₂₁ *
        (W₁ * (d₁ + d₂ + d₂c) * x₁ * x₂ * y₂ + W₁⁻¹ * (d₁c + d₂ + d₂c) * y₁ * x₂ * y₂)) +
    e ^ 4 * (a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 * (d₁ + d₁c + d₂ + d₂c) * x₁ * y₁ * x₂ * y₂)

@[simp] theorem doubleKMPolyDG_apply
    (W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e d₁ d₁c d₂ d₂c x₁ y₁ x₂ y₂ : ℂ) :
    doubleKMPolyDG W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e d₁ d₁c d₂ d₂c x₁ y₁ x₂ y₂ =
      -(e * (W₁ * d₁ * x₁ + W₁⁻¹ * d₁c * y₁ + W₂ * d₂ * x₂ + W₂⁻¹ * d₂c * y₂)) +
        e ^ 2 * (a₁₁ * (d₁ + d₁c) * x₁ * y₁ + a₂₂ * (d₂ + d₂c) * x₂ * y₂ +
          a₁₂ * (W₁ * W₂ * (d₁ + d₂) * x₁ * x₂ + W₁⁻¹ * W₂⁻¹ * (d₁c + d₂c) * y₁ * y₂) +
          a₂₁ * (W₁ * W₂⁻¹ * (d₁ + d₂c) * x₁ * y₂ + W₁⁻¹ * W₂ * (d₁c + d₂) * y₁ * x₂)) -
        e ^ 3 * (a₁₁ * a₁₂ * a₂₁ *
            (W₂ * (d₁ + d₁c + d₂) * x₁ * y₁ * x₂ + W₂⁻¹ * (d₁ + d₁c + d₂c) * x₁ * y₁ * y₂) +
          a₂₂ * a₁₂ * a₂₁ *
            (W₁ * (d₁ + d₂ + d₂c) * x₁ * x₂ * y₂ + W₁⁻¹ * (d₁c + d₂ + d₂c) * y₁ * x₂ * y₂)) +
        e ^ 4 * (a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 *
          (d₁ + d₁c + d₂ + d₂c) * x₁ * y₁ * x₂ * y₂) := by rfl

/-- Symbolic `i ∂_t` denominator polynomial `doubleKMPolyDF` in `(x₁, y₁, x₂, y₂)`. -/
noncomputable def doubleKMPolyDF (a₁₁ a₂₂ a₁₂ a₂₁ e d₁ d₁c d₂ d₂c x₁ y₁ x₂ y₂ : ℂ) : ℂ :=
  e * (d₁ * x₁ + d₁c * y₁ + d₂ * x₂ + d₂c * y₂) +
    e ^ 2 * (a₁₁ * (d₁ + d₁c) * x₁ * y₁ + a₂₂ * (d₂ + d₂c) * x₂ * y₂ +
      a₁₂ * ((d₁ + d₂) * x₁ * x₂ + (d₁c + d₂c) * y₁ * y₂) +
      a₂₁ * ((d₁ + d₂c) * x₁ * y₂ + (d₁c + d₂) * y₁ * x₂)) +
    e ^ 3 * (a₁₁ * a₁₂ * a₂₁ *
        ((d₁ + d₁c + d₂) * x₁ * y₁ * x₂ + (d₁ + d₁c + d₂c) * x₁ * y₁ * y₂) +
      a₂₂ * a₁₂ * a₂₁ *
        ((d₁ + d₂ + d₂c) * x₁ * x₂ * y₂ + (d₁c + d₂ + d₂c) * y₁ * x₂ * y₂)) +
    e ^ 4 * (a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 * (d₁ + d₁c + d₂ + d₂c) * x₁ * y₁ * x₂ * y₂)

@[simp] theorem doubleKMPolyDF_apply (a₁₁ a₂₂ a₁₂ a₂₁ e d₁ d₁c d₂ d₂c x₁ y₁ x₂ y₂ : ℂ) :
    doubleKMPolyDF a₁₁ a₂₂ a₁₂ a₂₁ e d₁ d₁c d₂ d₂c x₁ y₁ x₂ y₂ =
      e * (d₁ * x₁ + d₁c * y₁ + d₂ * x₂ + d₂c * y₂) +
        e ^ 2 * (a₁₁ * (d₁ + d₁c) * x₁ * y₁ + a₂₂ * (d₂ + d₂c) * x₂ * y₂ +
          a₁₂ * ((d₁ + d₂) * x₁ * x₂ + (d₁c + d₂c) * y₁ * y₂) +
          a₂₁ * ((d₁ + d₂c) * x₁ * y₂ + (d₁c + d₂) * y₁ * x₂)) +
        e ^ 3 * (a₁₁ * a₁₂ * a₂₁ *
            ((d₁ + d₁c + d₂) * x₁ * y₁ * x₂ + (d₁ + d₁c + d₂c) * x₁ * y₁ * y₂) +
          a₂₂ * a₁₂ * a₂₁ *
            ((d₁ + d₂ + d₂c) * x₁ * x₂ * y₂ + (d₁c + d₂ + d₂c) * y₁ * x₂ * y₂)) +
        e ^ 4 * (a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 *
          (d₁ + d₁c + d₂ + d₂c) * x₁ * y₁ * x₂ * y₂) := by rfl

/-! ### Base dispersion and orbit polynomials -/

/-- Dispersion residual polynomial `R (U + W) (U W + 1) - W (U - 1)^2`. -/
noncomputable def doubleKM_D (R U W : ℂ) : ℂ :=
  R * (U + W) * (U * W + 1) - W * (U - 1) ^ 2

@[simp] theorem doubleKM_D_apply (R U W : ℂ) :
    doubleKM_D R U W = R * (U + W) * (U * W + 1) - W * (U - 1) ^ 2 := by rfl

/-- Self-interaction quadratic residual polynomial `K₁₁(R, U, W, a)`. -/
noncomputable def doubleKM_K11 (R U W a : ℂ) : ℂ :=
  R * U ^ 4 * W ^ 2 * a - R * U ^ 2 * W ^ 4 - 2 * R * U ^ 2 * W ^ 2 * a +
    2 * R * U ^ 2 * W ^ 2 - R * U ^ 2 + R * W ^ 2 * a - U ^ 4 * W ^ 2 * a +
    2 * U ^ 2 * W ^ 2 * a - W ^ 2 * a

@[simp] theorem doubleKM_K11_apply (R U W a : ℂ) :
    doubleKM_K11 R U W a =
      R * U ^ 4 * W ^ 2 * a - R * U ^ 2 * W ^ 4 - 2 * R * U ^ 2 * W ^ 2 * a +
        2 * R * U ^ 2 * W ^ 2 - R * U ^ 2 + R * W ^ 2 * a - U ^ 4 * W ^ 2 * a +
        2 * U ^ 2 * W ^ 2 * a - W ^ 2 * a := by rfl

/-- Cross-interaction `H₂` residual polynomial `K₁₂(R, U₁, U₂, W₁, W₂, a₁₂)`. -/
noncomputable def doubleKM_K12 (R U₁ U₂ W₁ W₂ a₁₂ : ℂ) : ℂ :=
  R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ * a₁₂ + R * U₁ ^ 2 * W₁ * W₂ -
    R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 * a₁₂ - R * U₁ * U₂ * W₁ ^ 2 - R * U₁ * U₂ * W₂ ^ 2 -
    R * U₁ * U₂ * a₁₂ + R * U₂ ^ 2 * W₁ * W₂ + R * W₁ * W₂ * a₁₂ -
    U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ * a₁₂ - U₁ ^ 2 * W₁ * W₂ + 2 * U₁ * U₂ * W₁ * W₂ * a₁₂ +
    2 * U₁ * U₂ * W₁ * W₂ - U₂ ^ 2 * W₁ * W₂ - W₁ * W₂ * a₁₂

@[simp] theorem doubleKM_K12_apply (R U₁ U₂ W₁ W₂ a₁₂ : ℂ) :
    doubleKM_K12 R U₁ U₂ W₁ W₂ a₁₂ =
      R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ * a₁₂ + R * U₁ ^ 2 * W₁ * W₂ -
        R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 * a₁₂ - R * U₁ * U₂ * W₁ ^ 2 - R * U₁ * U₂ * W₂ ^ 2 -
        R * U₁ * U₂ * a₁₂ + R * U₂ ^ 2 * W₁ * W₂ + R * W₁ * W₂ * a₁₂ -
        U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ * a₁₂ - U₁ ^ 2 * W₁ * W₂ + 2 * U₁ * U₂ * W₁ * W₂ * a₁₂ +
        2 * U₁ * U₂ * W₁ * W₂ - U₂ ^ 2 * W₁ * W₂ - W₁ * W₂ * a₁₂ := by rfl

/-- Conjugate cross-interaction `H₂` residual polynomial `K₁₂*(R, U₁, U₂, W₁, W₂, a₂₁)`. -/
noncomputable def doubleKM_K12c (R U₁ U₂ W₁ W₂ a₂₁ : ℂ) : ℂ :=
  R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ * a₂₁ + R * U₁ ^ 2 * W₁ * W₂ -
    R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 - R * U₁ * U₂ * W₁ ^ 2 * a₂₁ -
    R * U₁ * U₂ * W₂ ^ 2 * a₂₁ - R * U₁ * U₂ + R * U₂ ^ 2 * W₁ * W₂ +
    R * W₁ * W₂ * a₂₁ - U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ * a₂₁ - U₁ ^ 2 * W₁ * W₂ +
    2 * U₁ * U₂ * W₁ * W₂ * a₂₁ + 2 * U₁ * U₂ * W₁ * W₂ - U₂ ^ 2 * W₁ * W₂ - W₁ * W₂ * a₂₁

@[simp] theorem doubleKM_K12c_apply (R U₁ U₂ W₁ W₂ a₂₁ : ℂ) :
    doubleKM_K12c R U₁ U₂ W₁ W₂ a₂₁ =
      R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ * a₂₁ + R * U₁ ^ 2 * W₁ * W₂ -
        R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 - R * U₁ * U₂ * W₁ ^ 2 * a₂₁ -
        R * U₁ * U₂ * W₂ ^ 2 * a₂₁ - R * U₁ * U₂ + R * U₂ ^ 2 * W₁ * W₂ +
        R * W₁ * W₂ * a₂₁ - U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ * a₂₁ - U₁ ^ 2 * W₁ * W₂ +
        2 * U₁ * U₂ * W₁ * W₂ * a₂₁ + 2 * U₁ * U₂ * W₁ * W₂ - U₂ ^ 2 * W₁ * W₂ -
        W₁ * W₂ * a₂₁ := by rfl

/-- Quadratic cross-interaction `H₁` residual polynomial `L₁₂(R, U₁, U₂, W₁, W₂, a₁₂)`. -/
noncomputable def doubleKM_L12 (R U₁ U₂ W₁ W₂ a₁₂ : ℂ) : ℂ :=
  -(R * U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 * a₁₂ +
    R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ * a₁₂ - R * U₁ ^ 2 * W₁ ^ 2 * W₂ -
    R * U₁ ^ 2 * W₁ * W₂ ^ 2 + R * U₁ * U₂ * W₁ ^ 3 * W₂ ^ 2 * a₁₂ -
    R * U₁ * U₂ * W₁ ^ 3 * W₂ + R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 3 * a₁₂ -
    2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 * a₁₂ + 2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 -
    2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ * a₁₂ + 2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ -
    R * U₁ * U₂ * W₁ ^ 2 - R * U₁ * U₂ * W₁ * W₂ ^ 3 -
    2 * R * U₁ * U₂ * W₁ * W₂ ^ 2 * a₁₂ + 2 * R * U₁ * U₂ * W₁ * W₂ ^ 2 -
    2 * R * U₁ * U₂ * W₁ * W₂ * a₁₂ + 2 * R * U₁ * U₂ * W₁ * W₂ + R * U₁ * U₂ * W₁ * a₁₂ -
    R * U₁ * U₂ * W₂ ^ 2 + R * U₁ * U₂ * W₂ * a₁₂ - R * U₂ ^ 2 * W₁ ^ 2 * W₂ -
    R * U₂ ^ 2 * W₁ * W₂ ^ 2 + R * W₁ ^ 2 * W₂ ^ 2 * a₁₂ + R * W₁ * W₂ * a₁₂ -
    U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 * a₁₂ - U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ * a₁₂ +
    U₁ ^ 2 * W₁ ^ 2 * W₂ + U₁ ^ 2 * W₁ * W₂ ^ 2 + 2 * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 * a₁₂ -
    2 * U₁ * U₂ * W₁ ^ 2 * W₂ - 2 * U₁ * U₂ * W₁ * W₂ ^ 2 +
    2 * U₁ * U₂ * W₁ * W₂ * a₁₂ + U₂ ^ 2 * W₁ ^ 2 * W₂ + U₂ ^ 2 * W₁ * W₂ ^ 2 -
    W₁ ^ 2 * W₂ ^ 2 * a₁₂ - W₁ * W₂ * a₁₂)

@[simp] theorem doubleKM_L12_apply (R U₁ U₂ W₁ W₂ a₁₂ : ℂ) :
    doubleKM_L12 R U₁ U₂ W₁ W₂ a₁₂ =
      -(R * U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 * a₁₂ +
        R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ * a₁₂ - R * U₁ ^ 2 * W₁ ^ 2 * W₂ -
        R * U₁ ^ 2 * W₁ * W₂ ^ 2 + R * U₁ * U₂ * W₁ ^ 3 * W₂ ^ 2 * a₁₂ -
        R * U₁ * U₂ * W₁ ^ 3 * W₂ + R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 3 * a₁₂ -
        2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 * a₁₂ + 2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 -
        2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ * a₁₂ + 2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ -
        R * U₁ * U₂ * W₁ ^ 2 - R * U₁ * U₂ * W₁ * W₂ ^ 3 -
        2 * R * U₁ * U₂ * W₁ * W₂ ^ 2 * a₁₂ + 2 * R * U₁ * U₂ * W₁ * W₂ ^ 2 -
        2 * R * U₁ * U₂ * W₁ * W₂ * a₁₂ + 2 * R * U₁ * U₂ * W₁ * W₂ + R * U₁ * U₂ * W₁ * a₁₂ -
        R * U₁ * U₂ * W₂ ^ 2 + R * U₁ * U₂ * W₂ * a₁₂ - R * U₂ ^ 2 * W₁ ^ 2 * W₂ -
        R * U₂ ^ 2 * W₁ * W₂ ^ 2 + R * W₁ ^ 2 * W₂ ^ 2 * a₁₂ + R * W₁ * W₂ * a₁₂ -
        U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 * a₁₂ - U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ * a₁₂ +
        U₁ ^ 2 * W₁ ^ 2 * W₂ + U₁ ^ 2 * W₁ * W₂ ^ 2 + 2 * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 * a₁₂ -
        2 * U₁ * U₂ * W₁ ^ 2 * W₂ - 2 * U₁ * U₂ * W₁ * W₂ ^ 2 +
        2 * U₁ * U₂ * W₁ * W₂ * a₁₂ + U₂ ^ 2 * W₁ ^ 2 * W₂ + U₂ ^ 2 * W₁ * W₂ ^ 2 -
        W₁ ^ 2 * W₂ ^ 2 * a₁₂ - W₁ * W₂ * a₁₂) := by rfl

/-- Conjugate quadratic cross-interaction `H₁` residual polynomial
`L₁₂*(R, U₁, U₂, W₁, W₂, a₂₁)`. -/
noncomputable def doubleKM_L12c (R U₁ U₂ W₁ W₂ a₂₁ : ℂ) : ℂ :=
  -(-R * U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * W₂ * a₂₁ -
    R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 * a₂₁ + R * U₁ ^ 2 * W₁ ^ 2 * W₂ ^ 2 +
    R * U₁ ^ 2 * W₁ * W₂ + R * U₁ * U₂ * W₁ ^ 3 * W₂ ^ 2 - R * U₁ * U₂ * W₁ ^ 3 * W₂ * a₂₁ +
    R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 3 + 2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 * a₂₁ -
    2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 + 2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ * a₂₁ -
    2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ - R * U₁ * U₂ * W₁ ^ 2 * a₂₁ -
    R * U₁ * U₂ * W₁ * W₂ ^ 3 * a₂₁ + 2 * R * U₁ * U₂ * W₁ * W₂ ^ 2 * a₂₁ -
    2 * R * U₁ * U₂ * W₁ * W₂ ^ 2 + 2 * R * U₁ * U₂ * W₁ * W₂ * a₂₁ -
    2 * R * U₁ * U₂ * W₁ * W₂ + R * U₁ * U₂ * W₁ - R * U₁ * U₂ * W₂ ^ 2 * a₂₁ +
    R * U₁ * U₂ * W₂ + R * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 + R * U₂ ^ 2 * W₁ * W₂ -
    R * W₁ ^ 2 * W₂ * a₂₁ - R * W₁ * W₂ ^ 2 * a₂₁ + U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * W₂ * a₂₁ +
    U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 * a₂₁ - U₁ ^ 2 * W₁ ^ 2 * W₂ ^ 2 - U₁ ^ 2 * W₁ * W₂ +
    2 * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 - 2 * U₁ * U₂ * W₁ ^ 2 * W₂ * a₂₁ -
    2 * U₁ * U₂ * W₁ * W₂ ^ 2 * a₂₁ + 2 * U₁ * U₂ * W₁ * W₂ - U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 -
    U₂ ^ 2 * W₁ * W₂ + W₁ ^ 2 * W₂ * a₂₁ + W₁ * W₂ ^ 2 * a₂₁)

@[simp] theorem doubleKM_L12c_apply (R U₁ U₂ W₁ W₂ a₂₁ : ℂ) :
    doubleKM_L12c R U₁ U₂ W₁ W₂ a₂₁ =
      -(-R * U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * W₂ * a₂₁ -
        R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 * a₂₁ + R * U₁ ^ 2 * W₁ ^ 2 * W₂ ^ 2 +
        R * U₁ ^ 2 * W₁ * W₂ + R * U₁ * U₂ * W₁ ^ 3 * W₂ ^ 2 -
        R * U₁ * U₂ * W₁ ^ 3 * W₂ * a₂₁ + R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 3 +
        2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 * a₂₁ - 2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 +
        2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ * a₂₁ - 2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ -
        R * U₁ * U₂ * W₁ ^ 2 * a₂₁ - R * U₁ * U₂ * W₁ * W₂ ^ 3 * a₂₁ +
        2 * R * U₁ * U₂ * W₁ * W₂ ^ 2 * a₂₁ - 2 * R * U₁ * U₂ * W₁ * W₂ ^ 2 +
        2 * R * U₁ * U₂ * W₁ * W₂ * a₂₁ - 2 * R * U₁ * U₂ * W₁ * W₂ + R * U₁ * U₂ * W₁ -
        R * U₁ * U₂ * W₂ ^ 2 * a₂₁ + R * U₁ * U₂ * W₂ + R * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 +
        R * U₂ ^ 2 * W₁ * W₂ - R * W₁ ^ 2 * W₂ * a₂₁ - R * W₁ * W₂ ^ 2 * a₂₁ +
        U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * W₂ * a₂₁ + U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 * a₂₁ -
        U₁ ^ 2 * W₁ ^ 2 * W₂ ^ 2 - U₁ ^ 2 * W₁ * W₂ + 2 * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 -
        2 * U₁ * U₂ * W₁ ^ 2 * W₂ * a₂₁ - 2 * U₁ * U₂ * W₁ * W₂ ^ 2 * a₂₁ +
        2 * U₁ * U₂ * W₁ * W₂ - U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 - U₂ ^ 2 * W₁ * W₂ +
        W₁ ^ 2 * W₂ * a₂₁ + W₁ * W₂ ^ 2 * a₂₁) := by rfl

/-- `J`-coefficient coupling residual `a₁₂ (U₁ U₂ - 1) (W₁ W₂ - 1) + (U₁ - U₂) (W₁ - W₂)`. -/
noncomputable def doubleKM_J12 (U₁ U₂ W₁ W₂ a₁₂ : ℂ) : ℂ :=
  a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) + (U₁ - U₂) * (W₁ - W₂)

@[simp] theorem doubleKM_J12_apply (U₁ U₂ W₁ W₂ a₁₂ : ℂ) :
    doubleKM_J12 U₁ U₂ W₁ W₂ a₁₂ =
      a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) + (U₁ - U₂) * (W₁ - W₂) := by rfl

/-- Conjugate `J`-coefficient coupling residual
`a₂₁ (U₁ U₂ - 1) (W₁ - W₂) + (U₁ - U₂) (W₁ W₂ - 1)`. -/
noncomputable def doubleKM_J12c (U₁ U₂ W₁ W₂ a₂₁ : ℂ) : ℂ :=
  a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) + (U₁ - U₂) * (W₁ * W₂ - 1)

@[simp] theorem doubleKM_J12c_apply (U₁ U₂ W₁ W₂ a₂₁ : ℂ) :
    doubleKM_J12c U₁ U₂ W₁ W₂ a₂₁ =
      a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) + (U₁ - U₂) * (W₁ * W₂ - 1) := by rfl

/-- Cubic `(0, 1, 1, 1)` `H₂` orbit polynomial `doubleKM_Q0111`. -/
noncomputable def doubleKM_Q0111 (R U₁ U₂ W₁ W₂ a₂₂ a₁₂ a₂₁ : ℂ) : ℂ :=
  let P₁ := R * U₁ ^ 2 * U₂ ^ 4 * W₁ * W₂ ^ 2 + R * U₁ * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 +
    R * U₁ * U₂ ^ 2 * W₂ ^ 2 + R * W₁ * W₂ ^ 2 - U₁ ^ 2 * U₂ ^ 4 * W₁ * W₂ ^ 2 +
    2 * U₁ * U₂ ^ 2 * W₁ * W₂ ^ 2 - W₁ * W₂ ^ 2
  let P₂ := R * U₁ ^ 2 * W₁ * W₂ ^ 2 + R * U₁ * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 +
    R * U₁ * U₂ ^ 2 * W₂ ^ 2 + R * U₂ ^ 4 * W₁ * W₂ ^ 2 - U₁ ^ 2 * W₁ * W₂ ^ 2 +
    2 * U₁ * U₂ ^ 2 * W₁ * W₂ ^ 2 - U₂ ^ 4 * W₁ * W₂ ^ 2
  let P₃ := R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 + R * U₁ * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 4 +
    R * U₁ * U₂ ^ 2 + R * U₂ ^ 2 * W₁ * W₂ ^ 2 - U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 +
    2 * U₁ * U₂ ^ 2 * W₁ * W₂ ^ 2 - U₂ ^ 2 * W₁ * W₂ ^ 2
  let P₄ := R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 + R * U₁ * U₂ ^ 2 * W₁ ^ 2 +
    R * U₁ * U₂ ^ 2 * W₂ ^ 4 + R * U₂ ^ 2 * W₁ * W₂ ^ 2 - U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 +
    2 * U₁ * U₂ ^ 2 * W₁ * W₂ ^ 2 - U₂ ^ 2 * W₁ * W₂ ^ 2
  a₂₂ * (a₁₂ * a₂₁ * P₁ + P₂) + (a₁₂ * P₃ + a₂₁ * P₄)

@[simp] theorem doubleKM_Q0111_apply (R U₁ U₂ W₁ W₂ a₂₂ a₁₂ a₂₁ : ℂ) :
    doubleKM_Q0111 R U₁ U₂ W₁ W₂ a₂₂ a₁₂ a₂₁ =
      a₂₂ * (a₁₂ * a₂₁ * (R * U₁ ^ 2 * U₂ ^ 4 * W₁ * W₂ ^ 2 +
          R * U₁ * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 + R * U₁ * U₂ ^ 2 * W₂ ^ 2 + R * W₁ * W₂ ^ 2 -
          U₁ ^ 2 * U₂ ^ 4 * W₁ * W₂ ^ 2 + 2 * U₁ * U₂ ^ 2 * W₁ * W₂ ^ 2 - W₁ * W₂ ^ 2) +
        (R * U₁ ^ 2 * W₁ * W₂ ^ 2 + R * U₁ * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 +
          R * U₁ * U₂ ^ 2 * W₂ ^ 2 + R * U₂ ^ 4 * W₁ * W₂ ^ 2 - U₁ ^ 2 * W₁ * W₂ ^ 2 +
          2 * U₁ * U₂ ^ 2 * W₁ * W₂ ^ 2 - U₂ ^ 4 * W₁ * W₂ ^ 2)) +
      (a₁₂ * (R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 + R * U₁ * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 4 +
          R * U₁ * U₂ ^ 2 + R * U₂ ^ 2 * W₁ * W₂ ^ 2 - U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 +
          2 * U₁ * U₂ ^ 2 * W₁ * W₂ ^ 2 - U₂ ^ 2 * W₁ * W₂ ^ 2) +
        a₂₁ * (R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 + R * U₁ * U₂ ^ 2 * W₁ ^ 2 +
          R * U₁ * U₂ ^ 2 * W₂ ^ 4 + R * U₂ ^ 2 * W₁ * W₂ ^ 2 -
          U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 + 2 * U₁ * U₂ ^ 2 * W₁ * W₂ ^ 2 -
          U₂ ^ 2 * W₁ * W₂ ^ 2)) := by rfl

/-- Cubic `(0, 1, 1, 1)` `H₁` orbit remainder polynomial `doubleKM_d0111`. -/
noncomputable def doubleKM_d0111 (R U₁ W₁ W₂ a₁₂ a₂₁ : ℂ) : ℂ :=
  a₁₂ * (W₁ * W₂ - 1) * (R * U₁ ^ 2 * W₁ * W₂ + R * U₁ * W₁ ^ 2 * W₂ ^ 2 +
      R * U₁ * W₁ * W₂ ^ 2 - 2 * R * U₁ * W₁ * W₂ + R * U₁ * W₁ + R * U₁ + R * W₁ * W₂ -
      U₁ ^ 2 * W₁ * W₂ + 2 * U₁ * W₁ * W₂ - W₁ * W₂) +
    a₂₁ * (W₁ - W₂) * (R * U₁ ^ 2 * W₁ * W₂ + R * U₁ * W₁ ^ 2 + R * U₁ * W₁ * W₂ ^ 2 -
      2 * R * U₁ * W₁ * W₂ + R * U₁ * W₁ + R * U₁ * W₂ ^ 2 + R * W₁ * W₂ -
      U₁ ^ 2 * W₁ * W₂ + 2 * U₁ * W₁ * W₂ - W₁ * W₂)

@[simp] theorem doubleKM_d0111_apply (R U₁ W₁ W₂ a₁₂ a₂₁ : ℂ) :
    doubleKM_d0111 R U₁ W₁ W₂ a₁₂ a₂₁ =
      a₁₂ * (W₁ * W₂ - 1) * (R * U₁ ^ 2 * W₁ * W₂ + R * U₁ * W₁ ^ 2 * W₂ ^ 2 +
          R * U₁ * W₁ * W₂ ^ 2 - 2 * R * U₁ * W₁ * W₂ + R * U₁ * W₁ + R * U₁ + R * W₁ * W₂ -
          U₁ ^ 2 * W₁ * W₂ + 2 * U₁ * W₁ * W₂ - W₁ * W₂) +
        a₂₁ * (W₁ - W₂) * (R * U₁ ^ 2 * W₁ * W₂ + R * U₁ * W₁ ^ 2 + R * U₁ * W₁ * W₂ ^ 2 -
          2 * R * U₁ * W₁ * W₂ + R * U₁ * W₁ + R * U₁ * W₂ ^ 2 + R * W₁ * W₂ -
          U₁ ^ 2 * W₁ * W₂ + 2 * U₁ * W₁ * W₂ - W₁ * W₂) := by rfl

/-- Quartic `(1, 1, 1, 1)` `H₂` orbit polynomial `doubleKM_Q1111`. -/
noncomputable def doubleKM_Q1111 (R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ : ℂ) : ℂ :=
  a₂₁ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ - W₂) ^ 2 * (W₁ + W₂) ^ 2) +
    a₁₂ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ * W₂ - 1) ^ 2 * (W₁ * W₂ + 1) ^ 2) +
    a₂₂ * a₁₂ * a₂₁ * (2 * U₁ ^ 2 * W₂ ^ 2 * (R * U₂ ^ 4 * W₁ ^ 2 - R * U₂ ^ 2 * W₁ ^ 4 -
      R * U₂ ^ 2 + R * W₁ ^ 2 - U₂ ^ 4 * W₁ ^ 2 + 2 * U₂ ^ 2 * W₁ ^ 2 - W₁ ^ 2)) +
    a₁₁ * a₁₂ * a₂₁ * (2 * U₂ ^ 2 * W₁ ^ 2 * (R * U₁ ^ 4 * W₂ ^ 2 - R * U₁ ^ 2 * W₂ ^ 4 -
      R * U₁ ^ 2 + R * W₂ ^ 2 - U₁ ^ 4 * W₂ ^ 2 + 2 * U₁ ^ 2 * W₂ ^ 2 - W₂ ^ 2)) +
    a₁₁ * a₂₂ * (W₁ ^ 2 * W₂ ^ 2 * (R - 1) * (U₁ - U₂) ^ 2 * (U₁ + U₂) ^ 2) +
    a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 *
      (W₁ ^ 2 * W₂ ^ 2 * (R - 1) * (U₁ * U₂ - 1) ^ 2 * (U₁ * U₂ + 1) ^ 2)

@[simp] theorem doubleKM_Q1111_apply (R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ : ℂ) :
    doubleKM_Q1111 R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ =
      a₂₁ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ - W₂) ^ 2 * (W₁ + W₂) ^ 2) +
        a₁₂ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ * W₂ - 1) ^ 2 * (W₁ * W₂ + 1) ^ 2) +
        a₂₂ * a₁₂ * a₂₁ * (2 * U₁ ^ 2 * W₂ ^ 2 * (R * U₂ ^ 4 * W₁ ^ 2 - R * U₂ ^ 2 * W₁ ^ 4 -
          R * U₂ ^ 2 + R * W₁ ^ 2 - U₂ ^ 4 * W₁ ^ 2 + 2 * U₂ ^ 2 * W₁ ^ 2 - W₁ ^ 2)) +
        a₁₁ * a₁₂ * a₂₁ * (2 * U₂ ^ 2 * W₁ ^ 2 * (R * U₁ ^ 4 * W₂ ^ 2 - R * U₁ ^ 2 * W₂ ^ 4 -
          R * U₁ ^ 2 + R * W₂ ^ 2 - U₁ ^ 4 * W₂ ^ 2 + 2 * U₁ ^ 2 * W₂ ^ 2 - W₂ ^ 2)) +
        a₁₁ * a₂₂ * (W₁ ^ 2 * W₂ ^ 2 * (R - 1) * (U₁ - U₂) ^ 2 * (U₁ + U₂) ^ 2) +
        a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 *
          (W₁ ^ 2 * W₂ ^ 2 * (R - 1) * (U₁ * U₂ - 1) ^ 2 * (U₁ * U₂ + 1) ^ 2) := by rfl

/-- Quartic `(1, 1, 1, 1)` `H₁` orbit remainder polynomial `doubleKM_d1111`. -/
noncomputable def doubleKM_d1111 (R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ : ℂ) : ℂ :=
  a₂₁ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + 1) * (W₁ - W₂) ^ 2 * (W₁ + W₂) * (W₂ + 1)) +
    a₁₂ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + 1) * (W₂ + 1) * (W₁ * W₂ - 1) ^ 2 *
      (W₁ * W₂ + 1)) +
    a₂₂ * a₁₂ * a₂₁ * (U₁ ^ 2 * W₁ * W₂ ^ 2 * (R - 1) * (U₂ - 1) ^ 2 * (U₂ + 1) ^ 2 *
      (W₁ + 1) ^ 2) +
    a₁₁ * a₁₂ * a₂₁ * (U₂ ^ 2 * W₁ ^ 2 * W₂ * (R - 1) * (U₁ - 1) ^ 2 * (U₁ + 1) ^ 2 *
      (W₂ + 1) ^ 2)

@[simp] theorem doubleKM_d1111_apply (R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ : ℂ) :
    doubleKM_d1111 R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ =
      a₂₁ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + 1) * (W₁ - W₂) ^ 2 * (W₁ + W₂) * (W₂ + 1)) +
        a₁₂ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + 1) * (W₂ + 1) * (W₁ * W₂ - 1) ^ 2 *
          (W₁ * W₂ + 1)) +
        a₂₂ * a₁₂ * a₂₁ * (U₁ ^ 2 * W₁ * W₂ ^ 2 * (R - 1) * (U₂ - 1) ^ 2 * (U₂ + 1) ^ 2 *
          (W₁ + 1) ^ 2) +
        a₁₁ * a₁₂ * a₂₁ * (U₂ ^ 2 * W₁ ^ 2 * W₂ * (R - 1) * (U₁ - 1) ^ 2 * (U₁ + 1) ^ 2 *
          (W₂ + 1) ^ 2) := by rfl

/-! ### Orbit vanishing lemmas -/

/-- Vanishing of the self-interaction polynomial `doubleKM_K11`. -/
theorem doubleKM_K11_vanish {R U W a : ℂ} (hU₁ : U + 1 ≠ 0)
    (hD : doubleKM_D R U W = 0) (ha : a * W * (U + 1) ^ 2 = -U * (W - 1) ^ 2) :
    doubleKM_K11 R U W a = 0 := by
  rw [doubleKM_K11_apply]
  rw [doubleKM_D_apply] at hD
  have ha' : a * W * (U + 1) ^ 2 + U * (W - 1) ^ 2 = 0 := by linear_combination ha
  apply mul_left_cancel₀ (pow_ne_zero 2 hU₁); rw [mul_zero]
  linear_combination
    (R * U ^ 4 * W - 2 * R * U ^ 2 * W + R * W - U ^ 4 * W + 2 * U ^ 2 * W - W) * ha' +
    (-U * (W - 1) ^ 2 * (U + 1) ^ 2) * hD

/-- Vanishing of the cross-interaction polynomial `doubleKM_K12`. -/
theorem doubleKM_K12_vanish {R U₁ U₂ W₁ W₂ a₁₂ : ℂ}
    (hU₁₂ : U₁ * U₂ - 1 ≠ 0) (hW₁₂ : W₁ * W₂ - 1 ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0)
    (ha₁₂ : a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) = -(U₁ - U₂) * (W₁ - W₂)) :
    doubleKM_K12 R U₁ U₂ W₁ W₂ a₁₂ = 0 := by
  rw [doubleKM_K12_apply]
  rw [doubleKM_D_apply] at hD₁ hD₂
  have ha₁₂' : a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) + (U₁ - U₂) * (W₁ - W₂) = 0 := by
    linear_combination ha₁₂
  have hM : U₂ * W₂ * (R * (U₁ + W₁) * (U₁ * W₁ + 1) - W₁ * (U₁ - 1) ^ 2) -
      U₁ * W₁ * (R * (U₂ + W₂) * (U₂ * W₂ + 1) - W₂ * (U₂ - 1) ^ 2) = 0 := by
    rw [hD₁, hD₂]; ring
  apply mul_left_cancel₀ (mul_ne_zero hU₁₂ hW₁₂); rw [mul_zero]
  linear_combination
    (R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ - R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 - R * U₁ * U₂ +
      R * W₁ * W₂ - U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ + 2 * U₁ * U₂ * W₁ * W₂ - W₁ * W₂) * ha₁₂' +
    (-U₁ * U₂ * W₁ + U₁ * U₂ * W₂ + U₁ * W₁ * W₂ - U₁ - U₂ * W₁ * W₂ + U₂ + W₁ - W₂) * hM

/-- Vanishing of the conjugate cross-interaction polynomial `doubleKM_K12c`. -/
theorem doubleKM_K12c_vanish {R U₁ U₂ W₁ W₂ a₂₁ : ℂ}
    (hU₁₂ : U₁ * U₂ - 1 ≠ 0) (hW₁m₂ : W₁ - W₂ ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0)
    (ha₂₁ : a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) = -(U₁ - U₂) * (W₁ * W₂ - 1)) :
    doubleKM_K12c R U₁ U₂ W₁ W₂ a₂₁ = 0 := by
  rw [doubleKM_K12c_apply]
  rw [doubleKM_D_apply] at hD₁ hD₂
  have ha₂₁' : a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) + (U₁ - U₂) * (W₁ * W₂ - 1) = 0 := by
    linear_combination ha₂₁
  have hM : U₂ * W₂ * (R * (U₁ + W₁) * (U₁ * W₁ + 1) - W₁ * (U₁ - 1) ^ 2) -
      U₁ * W₁ * (R * (U₂ + W₂) * (U₂ * W₂ + 1) - W₂ * (U₂ - 1) ^ 2) = 0 := by
    rw [hD₁, hD₂]; ring
  apply mul_left_cancel₀ (mul_ne_zero hU₁₂ hW₁m₂); rw [mul_zero]
  linear_combination
    (R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ - R * U₁ * U₂ * W₁ ^ 2 - R * U₁ * U₂ * W₂ ^ 2 +
      R * W₁ * W₂ - U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ + 2 * U₁ * U₂ * W₁ * W₂ - W₁ * W₂) * ha₂₁' +
    (-U₁ * U₂ * W₁ * W₂ + U₁ * U₂ + U₁ * W₁ - U₁ * W₂ - U₂ * W₁ + U₂ * W₂ +
      W₁ * W₂ - 1) * hM

/-- Vanishing of the quadratic `H₁` interaction remainder `doubleKM_L12`. -/
theorem doubleKM_L12_vanish {R U₁ U₂ W₁ W₂ a₁₂ : ℂ}
    (hU₁₂ : U₁ * U₂ - 1 ≠ 0) (hW₁₂ : W₁ * W₂ - 1 ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0)
    (ha₁₂ : a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) = -(U₁ - U₂) * (W₁ - W₂)) :
    doubleKM_L12 R U₁ U₂ W₁ W₂ a₁₂ = 0 := by
  rw [doubleKM_L12_apply]
  rw [doubleKM_D_apply] at hD₁ hD₂
  have ha₁₂' : a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) + (U₁ - U₂) * (W₁ - W₂) = 0 := by
    linear_combination ha₁₂
  have hM : U₂ * W₂ * (R * (U₁ + W₁) * (U₁ * W₁ + 1) - W₁ * (U₁ - 1) ^ 2) -
      U₁ * W₁ * (R * (U₂ + W₂) * (U₂ * W₂ + 1) - W₂ * (U₂ - 1) ^ 2) = 0 := by
    rw [hD₁, hD₂]; ring
  apply mul_left_cancel₀ (mul_ne_zero hU₁₂ hW₁₂); rw [mul_zero]
  linear_combination
    (-(R * U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 + R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ +
      R * U₁ * U₂ * W₁ ^ 3 * W₂ ^ 2 + R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 3 -
      2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 - 2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ -
      2 * R * U₁ * U₂ * W₁ * W₂ ^ 2 - 2 * R * U₁ * U₂ * W₁ * W₂ + R * U₁ * U₂ * W₁ +
      R * U₁ * U₂ * W₂ + R * W₁ ^ 2 * W₂ ^ 2 + R * W₁ * W₂ -
      U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 - U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ +
      2 * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 + 2 * U₁ * U₂ * W₁ * W₂ -
      W₁ ^ 2 * W₂ ^ 2 - W₁ * W₂)) * ha₁₂' +
    (-(-U₁ * U₂ * W₁ ^ 2 * W₂ + U₁ * U₂ * W₁ * W₂ ^ 2 - U₁ * U₂ * W₁ + U₁ * U₂ * W₂ -
      U₁ * W₁ ^ 2 * W₂ - U₁ * W₁ * W₂ ^ 2 + U₁ * W₁ + U₁ * W₂ + U₂ * W₁ ^ 2 * W₂ +
      U₂ * W₁ * W₂ ^ 2 - U₂ * W₁ - U₂ * W₂ + W₁ ^ 2 * W₂ - W₁ * W₂ ^ 2 + W₁ - W₂)) * hM

/-- Vanishing of the conjugate quadratic `H₁` interaction remainder `doubleKM_L12c`. -/
theorem doubleKM_L12c_vanish {R U₁ U₂ W₁ W₂ a₂₁ : ℂ}
    (hU₁₂ : U₁ * U₂ - 1 ≠ 0) (hW₁m₂ : W₁ - W₂ ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0)
    (ha₂₁ : a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) = -(U₁ - U₂) * (W₁ * W₂ - 1)) :
    doubleKM_L12c R U₁ U₂ W₁ W₂ a₂₁ = 0 := by
  rw [doubleKM_L12c_apply]
  rw [doubleKM_D_apply] at hD₁ hD₂
  have ha₂₁' : a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) + (U₁ - U₂) * (W₁ * W₂ - 1) = 0 := by
    linear_combination ha₂₁
  have hM : U₂ * W₂ * (R * (U₁ + W₁) * (U₁ * W₁ + 1) - W₁ * (U₁ - 1) ^ 2) -
      U₁ * W₁ * (R * (U₂ + W₂) * (U₂ * W₂ + 1) - W₂ * (U₂ - 1) ^ 2) = 0 := by
    rw [hD₁, hD₂]; ring
  apply mul_left_cancel₀ (mul_ne_zero hU₁₂ hW₁m₂); rw [mul_zero]
  linear_combination
    (-(-R * U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * W₂ - R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 -
      R * U₁ * U₂ * W₁ ^ 3 * W₂ + 2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 +
      2 * R * U₁ * U₂ * W₁ ^ 2 * W₂ - R * U₁ * U₂ * W₁ ^ 2 - R * U₁ * U₂ * W₁ * W₂ ^ 3 +
      2 * R * U₁ * U₂ * W₁ * W₂ ^ 2 + 2 * R * U₁ * U₂ * W₁ * W₂ - R * U₁ * U₂ * W₂ ^ 2 -
      R * W₁ ^ 2 * W₂ - R * W₁ * W₂ ^ 2 + U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * W₂ +
      U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 - 2 * U₁ * U₂ * W₁ ^ 2 * W₂ -
      2 * U₁ * U₂ * W₁ * W₂ ^ 2 + W₁ ^ 2 * W₂ + W₁ * W₂ ^ 2)) * ha₂₁' +
    (-(U₁ * U₂ * W₁ ^ 2 * W₂ + U₁ * U₂ * W₁ * W₂ ^ 2 - U₁ * U₂ * W₁ - U₁ * U₂ * W₂ +
      U₁ * W₁ ^ 2 * W₂ - U₁ * W₁ * W₂ ^ 2 + U₁ * W₁ - U₁ * W₂ - U₂ * W₁ ^ 2 * W₂ +
      U₂ * W₁ * W₂ ^ 2 - U₂ * W₁ + U₂ * W₂ - W₁ ^ 2 * W₂ - W₁ * W₂ ^ 2 + W₁ + W₂)) * hM

/-- Vanishing of `doubleKM_J12`. -/
theorem doubleKM_J12_vanish {U₁ U₂ W₁ W₂ a₁₂ : ℂ}
    (ha₁₂ : a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) = -(U₁ - U₂) * (W₁ - W₂)) :
    doubleKM_J12 U₁ U₂ W₁ W₂ a₁₂ = 0 := by
  rw [doubleKM_J12_apply]; linear_combination ha₁₂

/-- Vanishing of `doubleKM_J12c`. -/
theorem doubleKM_J12c_vanish {U₁ U₂ W₁ W₂ a₂₁ : ℂ}
    (ha₂₁ : a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) = -(U₁ - U₂) * (W₁ * W₂ - 1)) :
    doubleKM_J12c U₁ U₂ W₁ W₂ a₂₁ = 0 := by
  rw [doubleKM_J12c_apply]; linear_combination ha₂₁

/-- Product identity `a₁₂ * a₂₁ * (U₁ * U₂ - 1) ^ 2 - (U₁ - U₂) ^ 2 = 0`. -/
theorem doubleKM_a12_mul_a21 {U₁ U₂ W₁ W₂ a₁₂ a₂₁ : ℂ}
    (hW₁₂ : W₁ * W₂ - 1 ≠ 0) (hW₁m₂ : W₁ - W₂ ≠ 0)
    (ha₁₂ : a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) = -(U₁ - U₂) * (W₁ - W₂))
    (ha₂₁ : a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) = -(U₁ - U₂) * (W₁ * W₂ - 1)) :
    a₁₂ * a₂₁ * (U₁ * U₂ - 1) ^ 2 - (U₁ - U₂) ^ 2 = 0 := by
  have ha₁₂' : a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) + (U₁ - U₂) * (W₁ - W₂) = 0 := by
    linear_combination ha₁₂
  have ha₂₁' : a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) + (U₁ - U₂) * (W₁ * W₂ - 1) = 0 := by
    linear_combination ha₂₁
  apply mul_right_cancel₀ (mul_ne_zero hW₁₂ hW₁m₂); rw [zero_mul]
  linear_combination (a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1)) * ha₂₁' +
    (-(U₁ - U₂) * (W₁ * W₂ - 1)) * ha₁₂'

private lemma doubleKM_coupling_zero_forms {U₁ U₂ W₁ W₂ a₂₂ a₁₂ a₂₁ : ℂ}
    (hW₁₂ : W₁ * W₂ - 1 ≠ 0) (hW₁m₂ : W₁ - W₂ ≠ 0)
    (ha₂₂ : a₂₂ * W₂ * (U₂ + 1) ^ 2 = -U₂ * (W₂ - 1) ^ 2)
    (ha₁₂ : a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) = -(U₁ - U₂) * (W₁ - W₂))
    (ha₂₁ : a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) = -(U₁ - U₂) * (W₁ * W₂ - 1)) :
    (a₂₂ * W₂ * (U₂ + 1) ^ 2 + U₂ * (W₂ - 1) ^ 2 = 0) ∧
      (a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) + (U₁ - U₂) * (W₁ - W₂) = 0) ∧
      (a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) + (U₁ - U₂) * (W₁ * W₂ - 1) = 0) ∧
      (a₁₂ * a₂₁ * (U₁ * U₂ - 1) ^ 2 - (U₁ - U₂) ^ 2 = 0) :=
  ⟨by linear_combination ha₂₂, by linear_combination ha₁₂, by linear_combination ha₂₁,
    doubleKM_a12_mul_a21 hW₁₂ hW₁m₂ ha₁₂ ha₂₁⟩

/-- Vanishing of the cubic `(0, 1, 1, 1)` `H₂` orbit polynomial `doubleKM_Q0111`. -/
theorem doubleKM_Q0111_vanish {R U₁ U₂ W₁ W₂ a₂₂ a₁₂ a₂₁ : ℂ}
    (hU₂₁ : U₂ + 1 ≠ 0) (hU₁₂ : U₁ * U₂ - 1 ≠ 0) (hW₂ : W₂ ≠ 0)
    (hW₁₂ : W₁ * W₂ - 1 ≠ 0) (hW₁m₂ : W₁ - W₂ ≠ 0)
    (hA₁ : (U₁ + W₁) * (U₁ * W₁ + 1) ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0)
    (ha₂₂ : a₂₂ * W₂ * (U₂ + 1) ^ 2 = -U₂ * (W₂ - 1) ^ 2)
    (ha₁₂ : a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) = -(U₁ - U₂) * (W₁ - W₂))
    (ha₂₁ : a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) = -(U₁ - U₂) * (W₁ * W₂ - 1)) :
    doubleKM_Q0111 R U₁ U₂ W₁ W₂ a₂₂ a₁₂ a₂₁ = 0 := by
  rw [doubleKM_Q0111_apply]
  rw [doubleKM_D_apply] at hD₁ hD₂
  set A₁ := (U₁ + W₁) * (U₁ * W₁ + 1)
  set A₂ := (U₂ + W₂) * (U₂ * W₂ + 1)
  set P₁ := R * U₁ ^ 2 * U₂ ^ 4 * W₁ * W₂ ^ 2 + R * U₁ * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 +
    R * U₁ * U₂ ^ 2 * W₂ ^ 2 + R * W₁ * W₂ ^ 2 - U₁ ^ 2 * U₂ ^ 4 * W₁ * W₂ ^ 2 +
    2 * U₁ * U₂ ^ 2 * W₁ * W₂ ^ 2 - W₁ * W₂ ^ 2
  set P₂ := R * U₁ ^ 2 * W₁ * W₂ ^ 2 + R * U₁ * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 +
    R * U₁ * U₂ ^ 2 * W₂ ^ 2 + R * U₂ ^ 4 * W₁ * W₂ ^ 2 - U₁ ^ 2 * W₁ * W₂ ^ 2 +
    2 * U₁ * U₂ ^ 2 * W₁ * W₂ ^ 2 - U₂ ^ 4 * W₁ * W₂ ^ 2
  set P₃ := R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 + R * U₁ * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 4 +
    R * U₁ * U₂ ^ 2 + R * U₂ ^ 2 * W₁ * W₂ ^ 2 - U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 +
    2 * U₁ * U₂ ^ 2 * W₁ * W₂ ^ 2 - U₂ ^ 2 * W₁ * W₂ ^ 2
  set P₄ := R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 + R * U₁ * U₂ ^ 2 * W₁ ^ 2 +
    R * U₁ * U₂ ^ 2 * W₂ ^ 4 + R * U₂ ^ 2 * W₁ * W₂ ^ 2 - U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 +
    2 * U₁ * U₂ ^ 2 * W₁ * W₂ ^ 2 - U₂ ^ 2 * W₁ * W₂ ^ 2
  set r₁ := -U₁ * W₁ * W₂ ^ 2 * (U₂ - 1) * (U₂ + 1) * (W₁ + 1) ^ 2 * (U₁ * U₂ - 1) * (U₁ * U₂ + 1)
  set r₂ := U₁ * W₁ * W₂ ^ 2 * (U₁ - U₂) * (U₁ + U₂) * (U₂ - 1) * (U₂ + 1) * (W₁ + 1) ^ 2
  set r₃ := U₁ * U₂ ^ 2 * W₁ * (U₁ - 1) ^ 2 * (W₂ - 1) * (W₂ + 1) * (W₁ * W₂ - 1) * (W₁ * W₂ + 1)
  set r₄ := -U₁ * U₂ ^ 2 * W₁ * (U₁ - 1) ^ 2 * (W₁ - W₂) * (W₁ + W₂) * (W₂ - 1) * (W₂ + 1)
  have hP₁ : A₁ * P₁ = r₁ := by
    dsimp only [A₁, P₁, r₁]
    linear_combination (U₁ ^ 2 * U₂ ^ 4 * W₁ * W₂ ^ 2 + U₁ * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 +
      U₁ * U₂ ^ 2 * W₂ ^ 2 + W₁ * W₂ ^ 2) * hD₁
  have hP₂ : A₁ * P₂ = r₂ := by
    dsimp only [A₁, P₂, r₂]
    linear_combination (U₁ ^ 2 * W₁ * W₂ ^ 2 + U₁ * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 2 +
      U₁ * U₂ ^ 2 * W₂ ^ 2 + U₂ ^ 4 * W₁ * W₂ ^ 2) * hD₁
  have hP₃ : A₁ * P₃ = r₃ := by
    dsimp only [A₁, P₃, r₃]
    linear_combination (U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 + U₁ * U₂ ^ 2 * W₁ ^ 2 * W₂ ^ 4 +
      U₁ * U₂ ^ 2 + U₂ ^ 2 * W₁ * W₂ ^ 2) * hD₁
  have hP₄ : A₁ * P₄ = r₄ := by
    dsimp only [A₁, P₄, r₄]
    linear_combination (U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ ^ 2 + U₁ * U₂ ^ 2 * W₁ ^ 2 +
      U₁ * U₂ ^ 2 * W₂ ^ 4 + U₂ ^ 2 * W₁ * W₂ ^ 2) * hD₁
  rcases doubleKM_coupling_zero_forms hW₁₂ hW₁m₂ ha₂₂ ha₁₂ ha₂₁ with
    ⟨ha₂₂', ha₁₂', ha₂₁', ha12p⟩
  have hS₁₂ : W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * (a₂₂ * (a₁₂ * a₂₁ * r₁ + r₂)) =
      -2 * U₁ ^ 2 * U₂ * W₁ * W₂ ^ 2 * (U₁ - U₂) * (U₂ - 1) ^ 2 * (U₂ + 1) ^ 2 *
        (W₁ + 1) ^ 2 * (W₂ - 1) ^ 2 * (U₁ * U₂ - 1) := by
    have hcomb : (U₁ - U₂) ^ 2 * r₁ + (U₁ * U₂ - 1) ^ 2 * r₂ =
        2 * U₁ ^ 2 * W₁ * W₂ ^ 2 * (U₁ - U₂) * (U₂ - 1) ^ 2 * (U₂ + 1) ^ 2 *
          (W₁ + 1) ^ 2 * (U₁ * U₂ - 1) := by dsimp only [r₁, r₂]; ring
    linear_combination (a₂₂ * W₂ * (U₂ + 1) ^ 2 * r₁) * ha12p +
      ((U₁ - U₂) ^ 2 * r₁ + (U₁ * U₂ - 1) ^ 2 * r₂) * ha₂₂' +
      (-U₂ * (W₂ - 1) ^ 2) * hcomb
  have hS₃₄ : W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * (a₁₂ * r₃ + a₂₁ * r₄) =
      2 * U₁ * U₂ ^ 2 * W₁ ^ 2 * W₂ * (U₁ - 1) ^ 2 * (U₂ + 1) ^ 2 *
        (W₂ - 1) ^ 2 * (W₂ + 1) ^ 2 * (U₁ - U₂) * (U₁ * U₂ - 1) := by
    dsimp only [r₃, r₄]
    linear_combination
      (W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) * U₁ * U₂ ^ 2 * W₁ * (U₁ - 1) ^ 2 *
        (W₂ - 1) * (W₂ + 1) * (W₁ * W₂ + 1)) * ha₁₂' +
      (-W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) * U₁ * U₂ ^ 2 * W₁ * (U₁ - 1) ^ 2 *
        (W₁ + W₂) * (W₂ - 1) * (W₂ + 1)) * ha₂₁'
  have hA_diff : W₁ * (U₁ - 1) ^ 2 * U₂ * (W₂ + 1) ^ 2 -
      W₂ * (U₂ - 1) ^ 2 * U₁ * (W₁ + 1) ^ 2 = 0 := by
    linear_combination ((U₁ + W₁) * (U₁ * W₁ + 1)) * hD₂ -
      ((U₂ + W₂) * (U₂ * W₂ + 1)) * hD₁
  have hscale : A₁ * W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hA₁ hW₂) (pow_ne_zero 2 hU₂₁)) (pow_ne_zero 2 hU₁₂)
  apply mul_left_cancel₀ hscale; rw [mul_zero]
  change A₁ * W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 *
      (a₂₂ * (a₁₂ * a₂₁ * P₁ + P₂) + (a₁₂ * P₃ + a₂₁ * P₄)) = 0
  calc A₁ * W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 *
        (a₂₂ * (a₁₂ * a₂₁ * P₁ + P₂) + (a₁₂ * P₃ + a₂₁ * P₄))
      = W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 *
          (a₂₂ * (a₁₂ * a₂₁ * (A₁ * P₁) + (A₁ * P₂)) +
            (a₁₂ * (A₁ * P₃) + a₂₁ * (A₁ * P₄))) := by ring
    _ = W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * (a₂₂ * (a₁₂ * a₂₁ * r₁ + r₂)) +
          W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * (a₁₂ * r₃ + a₂₁ * r₄) := by
        rw [hP₁, hP₂, hP₃, hP₄]; ring
    _ = 0 := by
        rw [hS₁₂, hS₃₄]
        linear_combination
          (2 * U₁ * U₂ * W₁ * W₂ * (U₂ + 1) ^ 2 * (W₂ - 1) ^ 2 *
            (U₁ - U₂) * (U₁ * U₂ - 1)) * hA_diff

/-- Vanishing of the cubic `(0, 1, 1, 1)` `H₁` orbit remainder polynomial `doubleKM_d0111`. -/
theorem doubleKM_d0111_vanish {R U₁ U₂ W₁ W₂ a₁₂ a₂₁ : ℂ}
    (hU₁₂ : U₁ * U₂ - 1 ≠ 0) (hA₁ : (U₁ + W₁) * (U₁ * W₁ + 1) ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0)
    (ha₁₂ : a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) = -(U₁ - U₂) * (W₁ - W₂))
    (ha₂₁ : a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) = -(U₁ - U₂) * (W₁ * W₂ - 1)) :
    doubleKM_d0111 R U₁ W₁ W₂ a₁₂ a₂₁ = 0 := by
  rw [doubleKM_D_apply] at hD₁
  have ha₁₂' : a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) + (U₁ - U₂) * (W₁ - W₂) = 0 := by
    linear_combination ha₁₂
  have ha₂₁' : a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) + (U₁ - U₂) * (W₁ * W₂ - 1) = 0 := by
    linear_combination ha₂₁
  have hlin : (U₁ + W₁) * (U₁ * W₁ + 1) * doubleKM_d0111 R U₁ W₁ W₂ a₁₂ a₂₁ =
      (a₁₂ * (W₁ * W₂ - 1) * (U₁ ^ 2 * W₁ * W₂ + U₁ * W₁ ^ 2 * W₂ ^ 2 + U₁ * W₁ * W₂ ^ 2 -
          2 * U₁ * W₁ * W₂ + U₁ * W₁ + U₁ + W₁ * W₂) +
        a₂₁ * (W₁ - W₂) * (U₁ ^ 2 * W₁ * W₂ + U₁ * W₁ ^ 2 + U₁ * W₁ * W₂ ^ 2 -
          2 * U₁ * W₁ * W₂ + U₁ * W₁ + U₁ * W₂ ^ 2 + W₁ * W₂)) *
        (R * (U₁ + W₁) * (U₁ * W₁ + 1) - W₁ * (U₁ - 1) ^ 2) +
      U₁ * W₁ * (U₁ - 1) ^ 2 * (W₁ + 1) * (W₂ - 1) *
        ((W₁ * W₂ - 1) ^ 2 * a₁₂ - (W₁ - W₂) ^ 2 * a₂₁) := by
    rw [doubleKM_d0111_apply]; ring
  have hdiff : (U₁ * U₂ - 1) * ((W₁ * W₂ - 1) ^ 2 * a₁₂ - (W₁ - W₂) ^ 2 * a₂₁) = 0 := by
    linear_combination (W₁ * W₂ - 1) * ha₁₂' - (W₁ - W₂) * ha₂₁'
  apply mul_left_cancel₀ (mul_ne_zero hA₁ hU₁₂); rw [mul_zero]
  calc (U₁ + W₁) * (U₁ * W₁ + 1) * (U₁ * U₂ - 1) * doubleKM_d0111 R U₁ W₁ W₂ a₁₂ a₂₁
      = (U₁ * U₂ - 1) * ((U₁ + W₁) * (U₁ * W₁ + 1) * doubleKM_d0111 R U₁ W₁ W₂ a₁₂ a₂₁) := by
        ring
    _ = 0 := by
        rw [hlin, hD₁, mul_zero, zero_add]
        linear_combination (U₁ * W₁ * (U₁ - 1) ^ 2 * (W₁ + 1) * (W₂ - 1)) * hdiff

/-- Vanishing of the quartic `(1, 1, 1, 1)` `H₂` orbit polynomial `doubleKM_Q1111`. -/
theorem doubleKM_Q1111_vanish {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ : ℂ}
    (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hU₁₁ : U₁ + 1 ≠ 0) (hU₂₁ : U₂ + 1 ≠ 0) (hU₁₂ : U₁ * U₂ - 1 ≠ 0)
    (hW₁₂ : W₁ * W₂ - 1 ≠ 0) (hW₁m₂ : W₁ - W₂ ≠ 0)
    (hA₂ : (U₂ + W₂) * (U₂ * W₂ + 1) ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0)
    (ha₁₁ : a₁₁ * W₁ * (U₁ + 1) ^ 2 = -U₁ * (W₁ - 1) ^ 2)
    (ha₂₂ : a₂₂ * W₂ * (U₂ + 1) ^ 2 = -U₂ * (W₂ - 1) ^ 2)
    (ha₁₂ : a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) = -(U₁ - U₂) * (W₁ - W₂))
    (ha₂₁ : a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) = -(U₁ - U₂) * (W₁ * W₂ - 1)) :
    doubleKM_Q1111 R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ = 0 := by
  rw [doubleKM_Q1111_apply]
  rw [doubleKM_D_apply] at hD₁ hD₂
  set A₁ := (U₁ + W₁) * (U₁ * W₁ + 1)
  set A₂ := (U₂ + W₂) * (U₂ * W₂ + 1)
  have hS : A₂ * W₁ * (U₁ + 1) ^ 2 * W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA₂ hW₁)
      (pow_ne_zero 2 hU₁₁)) hW₂) (pow_ne_zero 2 hU₂₁)) (pow_ne_zero 2 hU₁₂)
  rcases doubleKM_coupling_zero_forms hW₁₂ hW₁m₂ ha₂₂ ha₁₂ ha₂₁ with
    ⟨ha₂₂', ha₁₂', ha₂₁', ha12p⟩
  have ha12p2 : a₁₂ ^ 2 * a₂₁ ^ 2 * (U₁ * U₂ - 1) ^ 4 - (U₁ - U₂) ^ 4 = 0 := by
    linear_combination (a₁₂ * a₂₁ * (U₁ * U₂ - 1) ^ 2 + (U₁ - U₂) ^ 2) * ha12p
  have ha₁₁' : a₁₁ * W₁ * (U₁ + 1) ^ 2 + U₁ * (W₁ - 1) ^ 2 = 0 := by linear_combination ha₁₁
  have ht₁ : (U₁ * U₂ - 1) ^ 2 *
      (a₂₁ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ - W₂) ^ 2 * (W₁ + W₂) ^ 2)) =
      -R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + W₂) ^ 2 * (U₁ - U₂) ^ 2 * (W₁ * W₂ - 1) ^ 2 := by
    linear_combination (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + W₂) ^ 2 *
      (a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) - (U₁ - U₂) * (W₁ * W₂ - 1))) * ha₂₁'
  have ht₂ : (U₁ * U₂ - 1) ^ 2 *
      (a₁₂ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ * W₂ - 1) ^ 2 * (W₁ * W₂ + 1) ^ 2)) =
      -R * U₁ ^ 2 * U₂ ^ 2 * (W₁ * W₂ + 1) ^ 2 * (U₁ - U₂) ^ 2 * (W₁ - W₂) ^ 2 := by
    linear_combination (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ * W₂ + 1) ^ 2 *
      (a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) - (U₁ - U₂) * (W₁ - W₂))) * ha₁₂'
  set P₂₂ := R * U₂ ^ 4 * W₁ ^ 2 - R * U₂ ^ 2 * W₁ ^ 4 - R * U₂ ^ 2 + R * W₁ ^ 2 -
    U₂ ^ 4 * W₁ ^ 2 + 2 * U₂ ^ 2 * W₁ ^ 2 - W₁ ^ 2
  set P₁₁ := R * U₁ ^ 4 * W₂ ^ 2 - R * U₁ ^ 2 * W₂ ^ 4 - R * U₁ ^ 2 + R * W₂ ^ 2 -
    U₁ ^ 4 * W₂ ^ 2 + 2 * U₁ ^ 2 * W₂ ^ 2 - W₂ ^ 2
  have ht₃ : W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 *
      (a₂₂ * a₁₂ * a₂₁ * (2 * U₁ ^ 2 * W₂ ^ 2 * P₂₂)) =
      -2 * U₁ ^ 2 * U₂ * W₂ ^ 2 * (U₁ - U₂) ^ 2 * (W₂ - 1) ^ 2 * P₂₂ := by
    linear_combination (2 * U₁ ^ 2 * W₂ ^ 2 * P₂₂ * a₂₂ * W₂ * (U₂ + 1) ^ 2) * ha12p +
      (2 * U₁ ^ 2 * W₂ ^ 2 * P₂₂ * (U₁ - U₂) ^ 2) * ha₂₂'
  have ht₄ : W₁ * (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 *
      (a₁₁ * a₁₂ * a₂₁ * (2 * U₂ ^ 2 * W₁ ^ 2 * P₁₁)) =
      -2 * U₁ * U₂ ^ 2 * W₁ ^ 2 * (U₁ - U₂) ^ 2 * (W₁ - 1) ^ 2 * P₁₁ := by
    linear_combination (2 * U₂ ^ 2 * W₁ ^ 2 * P₁₁ * a₁₁ * W₁ * (U₁ + 1) ^ 2) * ha12p +
      (2 * U₂ ^ 2 * W₁ ^ 2 * P₁₁ * (U₁ - U₂) ^ 2) * ha₁₁'
  have ht₅ : W₁ * (U₁ + 1) ^ 2 * W₂ * (U₂ + 1) ^ 2 *
      (a₁₁ * a₂₂ * (W₁ ^ 2 * W₂ ^ 2 * (R - 1) * (U₁ - U₂) ^ 2 * (U₁ + U₂) ^ 2)) =
      U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 * (R - 1) * (W₁ - 1) ^ 2 * (W₂ - 1) ^ 2 *
        (U₁ - U₂) ^ 2 * (U₁ + U₂) ^ 2 := by
    linear_combination (W₁ ^ 2 * W₂ ^ 2 * (R - 1) * (U₁ - U₂) ^ 2 * (U₁ + U₂) ^ 2) *
      ((a₁₁ * W₁ * (U₁ + 1) ^ 2) * ha₂₂' + (-U₂ * (W₂ - 1) ^ 2) * ha₁₁')
  have ht₆ : W₁ * (U₁ + 1) ^ 2 * W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 *
      (a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 *
        (W₁ ^ 2 * W₂ ^ 2 * (R - 1) * (U₁ * U₂ - 1) ^ 2 * (U₁ * U₂ + 1) ^ 2)) =
      U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 * (R - 1) * (W₁ - 1) ^ 2 * (W₂ - 1) ^ 2 *
        (U₁ - U₂) ^ 4 * (U₁ * U₂ + 1) ^ 2 := by
    linear_combination (W₁ ^ 2 * W₂ ^ 2 * (R - 1) * (U₁ * U₂ + 1) ^ 2) *
      ((a₁₁ * W₁ * (U₁ + 1) ^ 2 * a₂₂ * W₂ * (U₂ + 1) ^ 2) * ha12p2 +
        (U₁ - U₂) ^ 4 * ((a₁₁ * W₁ * (U₁ + 1) ^ 2) * ha₂₂' + (-U₂ * (W₂ - 1) ^ 2) * ha₁₁'))
  have hR₂ : R = W₂ * (U₂ - 1) ^ 2 / A₂ := eq_div_of_mul_eq hA₂ (by linear_combination hD₂)
  have hM : W₁ * (U₁ - 1) ^ 2 * A₂ - W₂ * (U₂ - 1) ^ 2 * A₁ = 0 := by
    dsimp only [A₁, A₂]; linear_combination A₁ * hD₂ - A₂ * hD₁
  apply mul_left_cancel₀ hS; rw [mul_zero]
  calc A₂ * W₁ * (U₁ + 1) ^ 2 * W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 *
        (a₂₁ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ - W₂) ^ 2 * (W₁ + W₂) ^ 2) +
          a₁₂ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ * W₂ - 1) ^ 2 * (W₁ * W₂ + 1) ^ 2) +
          a₂₂ * a₁₂ * a₂₁ * (2 * U₁ ^ 2 * W₂ ^ 2 * P₂₂) +
          a₁₁ * a₁₂ * a₂₁ * (2 * U₂ ^ 2 * W₁ ^ 2 * P₁₁) +
          a₁₁ * a₂₂ * (W₁ ^ 2 * W₂ ^ 2 * (R - 1) * (U₁ - U₂) ^ 2 * (U₁ + U₂) ^ 2) +
          a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 *
            (W₁ ^ 2 * W₂ ^ 2 * (R - 1) * (U₁ * U₂ - 1) ^ 2 * (U₁ * U₂ + 1) ^ 2))
      = A₂ * W₁ * (U₁ + 1) ^ 2 * W₂ * (U₂ + 1) ^ 2 * ((U₁ * U₂ - 1) ^ 2 *
            (a₂₁ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ - W₂) ^ 2 * (W₁ + W₂) ^ 2)) +
          (U₁ * U₂ - 1) ^ 2 *
            (a₁₂ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ * W₂ - 1) ^ 2 * (W₁ * W₂ + 1) ^ 2))) +
        A₂ * W₁ * (U₁ + 1) ^ 2 * (W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 *
          (a₂₂ * a₁₂ * a₂₁ * (2 * U₁ ^ 2 * W₂ ^ 2 * P₂₂))) +
        A₂ * W₂ * (U₂ + 1) ^ 2 * (W₁ * (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 *
          (a₁₁ * a₁₂ * a₂₁ * (2 * U₂ ^ 2 * W₁ ^ 2 * P₁₁))) +
        A₂ * (U₁ * U₂ - 1) ^ 2 * (W₁ * (U₁ + 1) ^ 2 * W₂ * (U₂ + 1) ^ 2 *
          (a₁₁ * a₂₂ * (W₁ ^ 2 * W₂ ^ 2 * (R - 1) * (U₁ - U₂) ^ 2 * (U₁ + U₂) ^ 2))) +
        A₂ * (W₁ * (U₁ + 1) ^ 2 * W₂ * (U₂ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 *
          (a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 *
            (W₁ ^ 2 * W₂ ^ 2 * (R - 1) * (U₁ * U₂ - 1) ^ 2 * (U₁ * U₂ + 1) ^ 2))) := by ring
    _ = A₂ * (-R * U₁ ^ 2 * U₂ ^ 2 * W₁ * W₂ * (U₁ + 1) ^ 2 * (U₂ + 1) ^ 2 *
            ((W₁ + W₂) ^ 2 * (U₁ - U₂) ^ 2 * (W₁ * W₂ - 1) ^ 2 +
              (W₁ * W₂ + 1) ^ 2 * (U₁ - U₂) ^ 2 * (W₁ - W₂) ^ 2) -
          2 * U₁ ^ 2 * U₂ * W₁ * W₂ ^ 2 * (U₁ + 1) ^ 2 * (U₁ - U₂) ^ 2 * (W₂ - 1) ^ 2 * P₂₂ -
          2 * U₁ * U₂ ^ 2 * W₁ ^ 2 * W₂ * (U₂ + 1) ^ 2 * (U₁ - U₂) ^ 2 * (W₁ - 1) ^ 2 * P₁₁ +
          U₁ * U₂ * W₁ ^ 2 * W₂ ^ 2 * (R - 1) * (W₁ - 1) ^ 2 * (W₂ - 1) ^ 2 *
            ((U₁ - U₂) ^ 2 * (U₁ + U₂) ^ 2 * (U₁ * U₂ - 1) ^ 2 +
              (U₁ - U₂) ^ 4 * (U₁ * U₂ + 1) ^ 2)) := by
        rw [ht₁, ht₂, ht₃, ht₄, ht₅, ht₆]; ring
    _ = 0 := by
        dsimp only [P₂₂, P₁₁]; rw [hR₂]; field_simp [hA₂]
        linear_combination
          (2 * U₁ * U₂ ^ 2 * W₁ * W₂ ^ 2 * (U₁ + 1) ^ 2 * (U₁ - U₂) ^ 2 * (W₁ - 1) ^ 2 *
            (U₂ ^ 2 * W₂ - U₂ * W₂ ^ 2 + 4 * U₂ * W₂ - U₂ + W₂)) * hM

/-- Vanishing of the quartic `(1, 1, 1, 1)` `H₁` orbit remainder polynomial `doubleKM_d1111`. -/
theorem doubleKM_d1111_vanish {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ : ℂ}
    (hU₁₂ : U₁ * U₂ - 1 ≠ 0) (hW₁₂ : W₁ * W₂ - 1 ≠ 0) (hW₁m₂ : W₁ - W₂ ≠ 0)
    (hA₂ : (U₂ + W₂) * (U₂ * W₂ + 1) ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0)
    (ha₁₁ : a₁₁ * W₁ * (U₁ + 1) ^ 2 = -U₁ * (W₁ - 1) ^ 2)
    (ha₂₂ : a₂₂ * W₂ * (U₂ + 1) ^ 2 = -U₂ * (W₂ - 1) ^ 2)
    (ha₁₂ : a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) = -(U₁ - U₂) * (W₁ - W₂))
    (ha₂₁ : a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) = -(U₁ - U₂) * (W₁ * W₂ - 1)) :
    doubleKM_d1111 R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ = 0 := by
  rw [doubleKM_d1111_apply]
  rw [doubleKM_D_apply] at hD₁ hD₂
  set A₁ := (U₁ + W₁) * (U₁ * W₁ + 1)
  set A₂ := (U₂ + W₂) * (U₂ * W₂ + 1)
  have hS : A₂ * (U₁ * U₂ - 1) ^ 2 ≠ 0 := mul_ne_zero hA₂ (pow_ne_zero 2 hU₁₂)
  rcases doubleKM_coupling_zero_forms hW₁₂ hW₁m₂ ha₂₂ ha₁₂ ha₂₁ with
    ⟨ha₂₂', ha₁₂', ha₂₁', ha12p⟩
  have ha₁₁' : a₁₁ * W₁ * (U₁ + 1) ^ 2 + U₁ * (W₁ - 1) ^ 2 = 0 := by linear_combination ha₁₁
  have ht₁ : (U₁ * U₂ - 1) ^ 2 *
      (a₂₁ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + 1) * (W₁ - W₂) ^ 2 * (W₁ + W₂) * (W₂ + 1))) =
      -R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + 1) * (W₂ + 1) * (W₁ + W₂) *
        (U₁ - U₂) ^ 2 * (W₁ * W₂ - 1) ^ 2 := by
    linear_combination (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + 1) * (W₁ + W₂) * (W₂ + 1) *
      (a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) - (U₁ - U₂) * (W₁ * W₂ - 1))) * ha₂₁'
  have ht₂ : (U₁ * U₂ - 1) ^ 2 *
      (a₁₂ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + 1) * (W₂ + 1) * (W₁ * W₂ - 1) ^ 2 *
        (W₁ * W₂ + 1))) =
      -R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + 1) * (W₂ + 1) * (W₁ * W₂ + 1) *
        (U₁ - U₂) ^ 2 * (W₁ - W₂) ^ 2 := by
    linear_combination (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + 1) * (W₂ + 1) * (W₁ * W₂ + 1) *
      (a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) - (U₁ - U₂) * (W₁ - W₂))) * ha₁₂'
  have ht₃ : (U₁ * U₂ - 1) ^ 2 *
      (a₂₂ * a₁₂ * a₂₁ * (U₁ ^ 2 * W₁ * W₂ ^ 2 * (R - 1) * (U₂ - 1) ^ 2 * (U₂ + 1) ^ 2 *
        (W₁ + 1) ^ 2)) =
      -U₁ ^ 2 * U₂ * W₁ * W₂ * (R - 1) * (U₁ - U₂) ^ 2 * (U₂ - 1) ^ 2 *
        (W₁ + 1) ^ 2 * (W₂ - 1) ^ 2 := by
    linear_combination (U₁ ^ 2 * W₁ * W₂ * (R - 1) * (U₂ - 1) ^ 2 * (W₁ + 1) ^ 2) *
      ((a₂₂ * W₂ * (U₂ + 1) ^ 2) * ha12p + (U₁ - U₂) ^ 2 * ha₂₂')
  have ht₄ : (U₁ * U₂ - 1) ^ 2 *
      (a₁₁ * a₁₂ * a₂₁ * (U₂ ^ 2 * W₁ ^ 2 * W₂ * (R - 1) * (U₁ - 1) ^ 2 * (U₁ + 1) ^ 2 *
        (W₂ + 1) ^ 2)) =
      -U₁ * U₂ ^ 2 * W₁ * W₂ * (R - 1) * (U₁ - U₂) ^ 2 * (U₁ - 1) ^ 2 *
        (W₁ - 1) ^ 2 * (W₂ + 1) ^ 2 := by
    linear_combination (U₂ ^ 2 * W₁ * W₂ * (R - 1) * (U₁ - 1) ^ 2 * (W₂ + 1) ^ 2) *
      ((a₁₁ * W₁ * (U₁ + 1) ^ 2) * ha12p + (U₁ - U₂) ^ 2 * ha₁₁')
  have hR₂ : R = W₂ * (U₂ - 1) ^ 2 / A₂ := eq_div_of_mul_eq hA₂ (by linear_combination hD₂)
  have hM : W₁ * (U₁ - 1) ^ 2 * A₂ - W₂ * (U₂ - 1) ^ 2 * A₁ = 0 := by
    dsimp only [A₁, A₂]; linear_combination A₁ * hD₂ - A₂ * hD₁
  apply mul_left_cancel₀ hS; rw [mul_zero]
  calc A₂ * (U₁ * U₂ - 1) ^ 2 *
        (a₂₁ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + 1) * (W₁ - W₂) ^ 2 * (W₁ + W₂) * (W₂ + 1)) +
          a₁₂ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + 1) * (W₂ + 1) * (W₁ * W₂ - 1) ^ 2 *
            (W₁ * W₂ + 1)) +
          a₂₂ * a₁₂ * a₂₁ * (U₁ ^ 2 * W₁ * W₂ ^ 2 * (R - 1) * (U₂ - 1) ^ 2 * (U₂ + 1) ^ 2 *
            (W₁ + 1) ^ 2) +
          a₁₁ * a₁₂ * a₂₁ * (U₂ ^ 2 * W₁ ^ 2 * W₂ * (R - 1) * (U₁ - 1) ^ 2 * (U₁ + 1) ^ 2 *
            (W₂ + 1) ^ 2))
      = A₂ * ((U₁ * U₂ - 1) ^ 2 *
            (a₂₁ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + 1) * (W₁ - W₂) ^ 2 * (W₁ + W₂) *
              (W₂ + 1))) +
          (U₁ * U₂ - 1) ^ 2 *
            (a₁₂ ^ 2 * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + 1) * (W₂ + 1) * (W₁ * W₂ - 1) ^ 2 *
              (W₁ * W₂ + 1))) +
          (U₁ * U₂ - 1) ^ 2 *
            (a₂₂ * a₁₂ * a₂₁ * (U₁ ^ 2 * W₁ * W₂ ^ 2 * (R - 1) * (U₂ - 1) ^ 2 * (U₂ + 1) ^ 2 *
              (W₁ + 1) ^ 2)) +
          (U₁ * U₂ - 1) ^ 2 *
            (a₁₁ * a₁₂ * a₂₁ * (U₂ ^ 2 * W₁ ^ 2 * W₂ * (R - 1) * (U₁ - 1) ^ 2 * (U₁ + 1) ^ 2 *
              (W₂ + 1) ^ 2))) := by ring
    _ = A₂ * (-R * U₁ ^ 2 * U₂ ^ 2 * (W₁ + 1) * (W₂ + 1) * (U₁ - U₂) ^ 2 *
            ((W₁ + W₂) * (W₁ * W₂ - 1) ^ 2 + (W₁ * W₂ + 1) * (W₁ - W₂) ^ 2) -
          U₁ ^ 2 * U₂ * W₁ * W₂ * (R - 1) * (U₁ - U₂) ^ 2 * (U₂ - 1) ^ 2 * (W₁ + 1) ^ 2 *
            (W₂ - 1) ^ 2 -
          U₁ * U₂ ^ 2 * W₁ * W₂ * (R - 1) * (U₁ - U₂) ^ 2 * (U₁ - 1) ^ 2 * (W₁ - 1) ^ 2 *
            (W₂ + 1) ^ 2) := by
        rw [ht₁, ht₂, ht₃, ht₄]; ring
    _ = 0 := by
        rw [hR₂]; field_simp [hA₂]
        linear_combination
          (U₁ * U₂ ^ 2 * W₂ * (U₁ - U₂) ^ 2 * (W₁ - 1) ^ 2 * (W₂ + 1) ^ 2) * hM

end Papers.arxiv_2606_05123

end
