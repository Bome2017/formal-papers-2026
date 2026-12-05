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

public import Papers.arxiv_2606_05123.KMDarkInteraction

/-!
# Algebraic Monomial Decompositions for Dark–KM Interaction (`Sec. 2.3`)

This module isolates the purely algebraic polynomial and rational identities establishing the
vanishing of both scalar Hirota bilinear residuals (`scalarHirotaH1` and `scalarHirotaH2`) for
the dark-soliton / Kuznetsov–Ma breather interaction solution of `arXiv:2606.05123v1`
(Section 2.3) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.kmDarkPolyG`, `kmDarkPolyF`, `kmDarkPolyDG`, `kmDarkPolyDF`:
  symbolic monomial polynomials for the third-order Hirota interaction ansatz and its time
  derivatives.
* `Papers.arxiv_2606_05123.kmDark_K_vanish`, `kmDark_L_vanish`: coefficient elimination
  identities modulo the two dispersion relations and coupling-constant equations.
* `Papers.arxiv_2606_05123.kmDark_H2_decomp`, `kmDark_H1_decomp`: degree-by-degree monomial
  vanishing of the `H₂` and `H₁` bilinear polynomials.

## Source correspondence

* `paper.tex:691-744`: algebraic core of the bilinear
  verification proved in `Papers.arxiv_2606_05123.KMDarkBilinear`.
-/

public section

namespace Papers.arxiv_2606_05123

/-! ### Polynomial definitions and coefficient elimination -/

/-- Symbolic `H₂`/`H₁` quadratic-interaction remainder polynomial `L₁₂`. -/
noncomputable def kmDarkPolyL12 (R U₁ U₂ W₁ Z₂ a₁₂ : ℂ) : ℂ :=
  R * U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * Z₂ ^ 2 * a₁₂ +
    R * U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ * a₁₂ - R * U₁ ^ 2 * W₁ ^ 2 * Z₂ -
    R * U₁ ^ 2 * W₁ * Z₂ ^ 2 + R * U₁ * U₂ * W₁ ^ 3 * Z₂ ^ 2 * a₁₂ -
    R * U₁ * U₂ * W₁ ^ 3 * Z₂ + R * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 3 * a₁₂ -
    2 * R * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 2 * a₁₂ + 2 * R * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 2 -
    2 * R * U₁ * U₂ * W₁ ^ 2 * Z₂ * a₁₂ + 2 * R * U₁ * U₂ * W₁ ^ 2 * Z₂ -
    R * U₁ * U₂ * W₁ ^ 2 - R * U₁ * U₂ * W₁ * Z₂ ^ 3 -
    2 * R * U₁ * U₂ * W₁ * Z₂ ^ 2 * a₁₂ + 2 * R * U₁ * U₂ * W₁ * Z₂ ^ 2 -
    2 * R * U₁ * U₂ * W₁ * Z₂ * a₁₂ + 2 * R * U₁ * U₂ * W₁ * Z₂ + R * U₁ * U₂ * W₁ * a₁₂ -
    R * U₁ * U₂ * Z₂ ^ 2 + R * U₁ * U₂ * Z₂ * a₁₂ - R * U₂ ^ 2 * W₁ ^ 2 * Z₂ -
    R * U₂ ^ 2 * W₁ * Z₂ ^ 2 + R * W₁ ^ 2 * Z₂ ^ 2 * a₁₂ + R * W₁ * Z₂ * a₁₂ -
    U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * Z₂ ^ 2 * a₁₂ - U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ * a₁₂ +
    U₁ ^ 2 * W₁ ^ 2 * Z₂ + U₁ ^ 2 * W₁ * Z₂ ^ 2 + 2 * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 2 * a₁₂ -
    2 * U₁ * U₂ * W₁ ^ 2 * Z₂ - 2 * U₁ * U₂ * W₁ * Z₂ ^ 2 +
    2 * U₁ * U₂ * W₁ * Z₂ * a₁₂ + U₂ ^ 2 * W₁ ^ 2 * Z₂ + U₂ ^ 2 * W₁ * Z₂ ^ 2 -
    W₁ ^ 2 * Z₂ ^ 2 * a₁₂ - W₁ * Z₂ * a₁₂

/-- Symbolic conjugate quadratic-interaction remainder polynomial `L₁₂*`. -/
noncomputable def kmDarkPolyL12c (R U₁ U₂ W₁ Z₂ a₁₂c : ℂ) : ℂ :=
  -R * U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * Z₂ * a₁₂c -
    R * U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ ^ 2 * a₁₂c + R * U₁ ^ 2 * W₁ ^ 2 * Z₂ ^ 2 +
    R * U₁ ^ 2 * W₁ * Z₂ + R * U₁ * U₂ * W₁ ^ 3 * Z₂ ^ 2 - R * U₁ * U₂ * W₁ ^ 3 * Z₂ * a₁₂c +
    R * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 3 + 2 * R * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 2 * a₁₂c -
    2 * R * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 2 + 2 * R * U₁ * U₂ * W₁ ^ 2 * Z₂ * a₁₂c -
    2 * R * U₁ * U₂ * W₁ ^ 2 * Z₂ - R * U₁ * U₂ * W₁ ^ 2 * a₁₂c -
    R * U₁ * U₂ * W₁ * Z₂ ^ 3 * a₁₂c + 2 * R * U₁ * U₂ * W₁ * Z₂ ^ 2 * a₁₂c -
    2 * R * U₁ * U₂ * W₁ * Z₂ ^ 2 + 2 * R * U₁ * U₂ * W₁ * Z₂ * a₁₂c -
    2 * R * U₁ * U₂ * W₁ * Z₂ + R * U₁ * U₂ * W₁ - R * U₁ * U₂ * Z₂ ^ 2 * a₁₂c +
    R * U₁ * U₂ * Z₂ + R * U₂ ^ 2 * W₁ ^ 2 * Z₂ ^ 2 + R * U₂ ^ 2 * W₁ * Z₂ -
    R * W₁ ^ 2 * Z₂ * a₁₂c - R * W₁ * Z₂ ^ 2 * a₁₂c + U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * Z₂ * a₁₂c +
    U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ ^ 2 * a₁₂c - U₁ ^ 2 * W₁ ^ 2 * Z₂ ^ 2 - U₁ ^ 2 * W₁ * Z₂ +
    2 * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 2 - 2 * U₁ * U₂ * W₁ ^ 2 * Z₂ * a₁₂c -
    2 * U₁ * U₂ * W₁ * Z₂ ^ 2 * a₁₂c + 2 * U₁ * U₂ * W₁ * Z₂ - U₂ ^ 2 * W₁ ^ 2 * Z₂ ^ 2 -
    U₂ ^ 2 * W₁ * Z₂ + W₁ ^ 2 * Z₂ * a₁₂c + W₁ * Z₂ ^ 2 * a₁₂c

/-- Auxiliary cubic-interaction polynomial factor `C₁`. -/
noncomputable def kmDarkPolyC1 (R U₁ U₂ Z₂ : ℂ) : ℂ :=
  R * U₁ ^ 4 * U₂ ^ 2 * Z₂ + R * U₁ ^ 2 * U₂ * Z₂ ^ 2 + R * U₁ ^ 2 * U₂ + R * Z₂ -
    U₁ ^ 4 * U₂ ^ 2 * Z₂ + 2 * U₁ ^ 2 * U₂ * Z₂ - Z₂

/-- Auxiliary cubic-interaction polynomial factor `C₂`. -/
noncomputable def kmDarkPolyC2 (R U₁ U₂ Z₂ : ℂ) : ℂ :=
  R * U₁ ^ 4 * Z₂ + R * U₁ ^ 2 * U₂ * Z₂ ^ 2 + R * U₁ ^ 2 * U₂ + R * U₂ ^ 2 * Z₂ -
    U₁ ^ 4 * Z₂ + 2 * U₁ ^ 2 * U₂ * Z₂ - U₂ ^ 2 * Z₂

/-- Auxiliary cubic-interaction polynomial factor `C₃`. -/
noncomputable def kmDarkPolyC3 (R U₂ W₁ Z₂ : ℂ) : ℂ :=
  R * U₂ ^ 2 * W₁ ^ 2 * Z₂ + R * U₂ * W₁ ^ 4 * Z₂ ^ 2 + R * U₂ + R * W₁ ^ 2 * Z₂ -
    U₂ ^ 2 * W₁ ^ 2 * Z₂ + 2 * U₂ * W₁ ^ 2 * Z₂ - W₁ ^ 2 * Z₂

/-- Auxiliary cubic-interaction polynomial factor `C₄`. -/
noncomputable def kmDarkPolyC4 (R U₂ W₁ Z₂ : ℂ) : ℂ :=
  R * U₂ ^ 2 * W₁ ^ 2 * Z₂ + R * U₂ * W₁ ^ 4 + R * U₂ * Z₂ ^ 2 + R * W₁ ^ 2 * Z₂ -
    U₂ ^ 2 * W₁ ^ 2 * Z₂ + 2 * U₂ * W₁ ^ 2 * Z₂ - W₁ ^ 2 * Z₂

/-- Auxiliary cubic-interaction polynomial factor `N₁₂`. -/
noncomputable def kmDarkPolyN12 (R U₂ W₁ Z₂ : ℂ) : ℂ :=
  -(R * U₂ ^ 2 * W₁ ^ 3 * Z₂ ^ 2 - R * U₂ ^ 2 * W₁ * Z₂ +
    2 * R * U₂ * W₁ ^ 4 * Z₂ ^ 2 + R * U₂ * W₁ ^ 3 * Z₂ ^ 3 -
    2 * R * U₂ * W₁ ^ 3 * Z₂ ^ 2 - R * U₂ * W₁ ^ 3 * Z₂ - 2 * R * U₂ * W₁ ^ 2 * Z₂ ^ 2 +
    2 * R * U₂ * W₁ ^ 2 * Z₂ + R * U₂ * W₁ * Z₂ ^ 2 + 2 * R * U₂ * W₁ * Z₂ -
    R * U₂ * W₁ - 2 * R * U₂ * Z₂ + R * W₁ ^ 3 * Z₂ ^ 2 - R * W₁ * Z₂ -
    U₂ ^ 2 * W₁ ^ 3 * Z₂ ^ 2 + U₂ ^ 2 * W₁ * Z₂ + 2 * U₂ * W₁ ^ 3 * Z₂ ^ 2 -
    2 * U₂ * W₁ * Z₂ - W₁ ^ 3 * Z₂ ^ 2 + W₁ * Z₂)

/-- Auxiliary cubic-interaction polynomial factor `N₁₂*`. -/
noncomputable def kmDarkPolyN12c (R U₂ W₁ Z₂ : ℂ) : ℂ :=
  R * U₂ ^ 2 * W₁ ^ 3 * Z₂ - R * U₂ ^ 2 * W₁ * Z₂ ^ 2 +
    2 * R * U₂ * W₁ ^ 4 * Z₂ - R * U₂ * W₁ ^ 3 * Z₂ ^ 2 - 2 * R * U₂ * W₁ ^ 3 * Z₂ +
    R * U₂ * W₁ ^ 3 + 2 * R * U₂ * W₁ ^ 2 * Z₂ ^ 2 - 2 * R * U₂ * W₁ ^ 2 * Z₂ -
    R * U₂ * W₁ * Z₂ ^ 3 + 2 * R * U₂ * W₁ * Z₂ ^ 2 + R * U₂ * W₁ * Z₂ -
    2 * R * U₂ * Z₂ ^ 2 + R * W₁ ^ 3 * Z₂ - R * W₁ * Z₂ ^ 2 -
    U₂ ^ 2 * W₁ ^ 3 * Z₂ + U₂ ^ 2 * W₁ * Z₂ ^ 2 + 2 * U₂ * W₁ ^ 3 * Z₂ -
    2 * U₂ * W₁ * Z₂ ^ 2 - W₁ ^ 3 * Z₂ + W₁ * Z₂ ^ 2

/-- Symbolic third-order Hirota numerator polynomial `kmDarkPolyG`. -/
noncomputable def kmDarkPolyG (W₁ Z₂ a₁₁ a₁₂ a₁₂c e x₁ y₁ x₂ : ℂ) : ℂ :=
  1 - e * W₁ * x₁ - e * W₁⁻¹ * y₁ - e * Z₂ * x₂ +
    e ^ 2 * a₁₁ * x₁ * y₁ + e ^ 2 * a₁₂ * W₁ * Z₂ * x₁ * x₂ +
    e ^ 2 * a₁₂c * W₁⁻¹ * Z₂ * y₁ * x₂ - e ^ 3 * a₁₁ * a₁₂ * a₁₂c * Z₂ * x₁ * y₁ * x₂

@[simp] theorem kmDarkPolyG_apply (W₁ Z₂ a₁₁ a₁₂ a₁₂c e x₁ y₁ x₂ : ℂ) :
    kmDarkPolyG W₁ Z₂ a₁₁ a₁₂ a₁₂c e x₁ y₁ x₂ =
      1 - e * W₁ * x₁ - e * W₁⁻¹ * y₁ - e * Z₂ * x₂ +
        e ^ 2 * a₁₁ * x₁ * y₁ + e ^ 2 * a₁₂ * W₁ * Z₂ * x₁ * x₂ +
        e ^ 2 * a₁₂c * W₁⁻¹ * Z₂ * y₁ * x₂ - e ^ 3 * a₁₁ * a₁₂ * a₁₂c * Z₂ * x₁ * y₁ * x₂ := by
  rfl

/-- Symbolic third-order Hirota denominator polynomial `kmDarkPolyF`. -/
noncomputable def kmDarkPolyF (a₁₁ a₁₂ a₁₂c e x₁ y₁ x₂ : ℂ) : ℂ :=
  1 + e * x₁ + e * y₁ + e * x₂ + e ^ 2 * a₁₁ * x₁ * y₁ +
    e ^ 2 * a₁₂ * x₁ * x₂ + e ^ 2 * a₁₂c * y₁ * x₂ + e ^ 3 * a₁₁ * a₁₂ * a₁₂c * x₁ * y₁ * x₂

@[simp] theorem kmDarkPolyF_apply (a₁₁ a₁₂ a₁₂c e x₁ y₁ x₂ : ℂ) :
    kmDarkPolyF a₁₁ a₁₂ a₁₂c e x₁ y₁ x₂ =
      1 + e * x₁ + e * y₁ + e * x₂ + e ^ 2 * a₁₁ * x₁ * y₁ +
        e ^ 2 * a₁₂ * x₁ * x₂ + e ^ 2 * a₁₂c * y₁ * x₂ +
        e ^ 3 * a₁₁ * a₁₂ * a₁₂c * x₁ * y₁ * x₂ := by
  rfl

/-- Symbolic `i ∂_t` numerator polynomial `kmDarkPolyDG`. -/
noncomputable def kmDarkPolyDG (W₁ Z₂ a₁₁ a₁₂ a₁₂c e dx₁ dy₁ dx₂ x₁ y₁ x₂ : ℂ) : ℂ :=
  -e * W₁ * (dx₁ * x₁) - e * W₁⁻¹ * (dy₁ * y₁) - e * Z₂ * (dx₂ * x₂) +
    e ^ 2 * a₁₁ * ((dx₁ + dy₁) * (x₁ * y₁)) +
    e ^ 2 * a₁₂ * W₁ * Z₂ * ((dx₁ + dx₂) * (x₁ * x₂)) +
    e ^ 2 * a₁₂c * W₁⁻¹ * Z₂ * ((dy₁ + dx₂) * (y₁ * x₂)) -
    e ^ 3 * a₁₁ * a₁₂ * a₁₂c * Z₂ * ((dx₁ + dy₁ + dx₂) * (x₁ * y₁ * x₂))

@[simp] theorem kmDarkPolyDG_apply (W₁ Z₂ a₁₁ a₁₂ a₁₂c e dx₁ dy₁ dx₂ x₁ y₁ x₂ : ℂ) :
    kmDarkPolyDG W₁ Z₂ a₁₁ a₁₂ a₁₂c e dx₁ dy₁ dx₂ x₁ y₁ x₂ =
      -e * W₁ * (dx₁ * x₁) - e * W₁⁻¹ * (dy₁ * y₁) - e * Z₂ * (dx₂ * x₂) +
        e ^ 2 * a₁₁ * ((dx₁ + dy₁) * (x₁ * y₁)) +
        e ^ 2 * a₁₂ * W₁ * Z₂ * ((dx₁ + dx₂) * (x₁ * x₂)) +
        e ^ 2 * a₁₂c * W₁⁻¹ * Z₂ * ((dy₁ + dx₂) * (y₁ * x₂)) -
        e ^ 3 * a₁₁ * a₁₂ * a₁₂c * Z₂ * ((dx₁ + dy₁ + dx₂) * (x₁ * y₁ * x₂)) := by
  rfl

/-- Symbolic `i ∂_t` denominator polynomial `kmDarkPolyDF`. -/
noncomputable def kmDarkPolyDF (a₁₁ a₁₂ a₁₂c e dx₁ dy₁ dx₂ x₁ y₁ x₂ : ℂ) : ℂ :=
  e * (dx₁ * x₁) + e * (dy₁ * y₁) + e * (dx₂ * x₂) +
    e ^ 2 * a₁₁ * ((dx₁ + dy₁) * (x₁ * y₁)) +
    e ^ 2 * a₁₂ * ((dx₁ + dx₂) * (x₁ * x₂)) +
    e ^ 2 * a₁₂c * ((dy₁ + dx₂) * (y₁ * x₂)) +
    e ^ 3 * a₁₁ * a₁₂ * a₁₂c * ((dx₁ + dy₁ + dx₂) * (x₁ * y₁ * x₂))

@[simp] theorem kmDarkPolyDF_apply (a₁₁ a₁₂ a₁₂c e dx₁ dy₁ dx₂ x₁ y₁ x₂ : ℂ) :
    kmDarkPolyDF a₁₁ a₁₂ a₁₂c e dx₁ dy₁ dx₂ x₁ y₁ x₂ =
      e * (dx₁ * x₁) + e * (dy₁ * y₁) + e * (dx₂ * x₂) +
        e ^ 2 * a₁₁ * ((dx₁ + dy₁) * (x₁ * y₁)) +
        e ^ 2 * a₁₂ * ((dx₁ + dx₂) * (x₁ * x₂)) +
        e ^ 2 * a₁₂c * ((dy₁ + dx₂) * (y₁ * x₂)) +
        e ^ 3 * a₁₁ * a₁₂ * a₁₂c * ((dx₁ + dy₁ + dx₂) * (x₁ * y₁ * x₂)) := by
  rfl

/-- Vanishing of the dispersion polynomials and the three quadratic `H₂` coefficients `K₁₁`,
`K₁₂`, `K₁₂*`. -/
theorem kmDark_K_vanish {R U₁ U₂ W₁ Z₂ a₁₁ a₁₂ a₁₂c : ℂ}
    (hU₁₁ : U₁ + 1 ≠ 0) (hU₁₂ : U₁ * U₂ - 1 ≠ 0)
    (hW₁Z₂ : W₁ * Z₂ - 1 ≠ 0) (hW₁mZ₂ : W₁ - Z₂ ≠ 0)
    (hR₁ : R * ((U₁ + W₁) * (U₁ * W₁ + 1)) = W₁ * (U₁ - 1) ^ 2)
    (hR₂ : R * ((U₂ + Z₂) * (U₂ * Z₂ + 1)) = Z₂ * (U₂ - 1) ^ 2)
    (ha₁₁ : a₁₁ * W₁ * (U₁ + 1) ^ 2 = -U₁ * (W₁ - 1) ^ 2)
    (ha₁₂ : a₁₂ * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1) = -(U₁ - U₂) * (W₁ - Z₂))
    (ha₁₂c : a₁₂c * (U₁ * U₂ - 1) * (W₁ - Z₂) = -(U₁ - U₂) * (W₁ * Z₂ - 1)) :
    let D₁ := R * (U₁ + W₁) * (U₁ * W₁ + 1) - W₁ * (U₁ - 1) ^ 2
    let D₂ := R * (U₂ + Z₂) * (U₂ * Z₂ + 1) - Z₂ * (U₂ - 1) ^ 2
    let K₁₁ := R * U₁ ^ 4 * W₁ ^ 2 * a₁₁ - R * U₁ ^ 2 * W₁ ^ 4 -
      2 * R * U₁ ^ 2 * W₁ ^ 2 * a₁₁ + 2 * R * U₁ ^ 2 * W₁ ^ 2 - R * U₁ ^ 2 +
      R * W₁ ^ 2 * a₁₁ - U₁ ^ 4 * W₁ ^ 2 * a₁₁ + 2 * U₁ ^ 2 * W₁ ^ 2 * a₁₁ - W₁ ^ 2 * a₁₁
    let K₁₂ := R * U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ * a₁₂ + R * U₁ ^ 2 * W₁ * Z₂ -
      R * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 2 * a₁₂ - R * U₁ * U₂ * W₁ ^ 2 - R * U₁ * U₂ * Z₂ ^ 2 -
      R * U₁ * U₂ * a₁₂ + R * U₂ ^ 2 * W₁ * Z₂ + R * W₁ * Z₂ * a₁₂ -
      U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ * a₁₂ - U₁ ^ 2 * W₁ * Z₂ + 2 * U₁ * U₂ * W₁ * Z₂ * a₁₂ +
      2 * U₁ * U₂ * W₁ * Z₂ - U₂ ^ 2 * W₁ * Z₂ - W₁ * Z₂ * a₁₂
    let K₁₂c := R * U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ * a₁₂c + R * U₁ ^ 2 * W₁ * Z₂ -
      R * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 2 - R * U₁ * U₂ * W₁ ^ 2 * a₁₂c -
      R * U₁ * U₂ * Z₂ ^ 2 * a₁₂c - R * U₁ * U₂ + R * U₂ ^ 2 * W₁ * Z₂ +
      R * W₁ * Z₂ * a₁₂c - U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ * a₁₂c - U₁ ^ 2 * W₁ * Z₂ +
      2 * U₁ * U₂ * W₁ * Z₂ * a₁₂c + 2 * U₁ * U₂ * W₁ * Z₂ - U₂ ^ 2 * W₁ * Z₂ - W₁ * Z₂ * a₁₂c
    D₁ = 0 ∧ D₂ = 0 ∧ K₁₁ = 0 ∧ K₁₂ = 0 ∧ K₁₂c = 0 := by
  dsimp only
  have hD₁ : R * (U₁ + W₁) * (U₁ * W₁ + 1) - W₁ * (U₁ - 1) ^ 2 = 0 := by linear_combination hR₁
  have hD₂ : R * (U₂ + Z₂) * (U₂ * Z₂ + 1) - Z₂ * (U₂ - 1) ^ 2 = 0 := by linear_combination hR₂
  have hM : U₂ * Z₂ * (R * (U₁ + W₁) * (U₁ * W₁ + 1) - W₁ * (U₁ - 1) ^ 2) -
      U₁ * W₁ * (R * (U₂ + Z₂) * (U₂ * Z₂ + 1) - Z₂ * (U₂ - 1) ^ 2) = 0 := by
    rw [hD₁, hD₂]; ring
  refine ⟨hD₁, hD₂, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hU₁₁); rw [mul_zero]
    linear_combination
      (R * U₁ ^ 4 * W₁ - 2 * R * U₁ ^ 2 * W₁ + R * W₁ - U₁ ^ 4 * W₁ + 2 * U₁ ^ 2 * W₁ - W₁) *
        ha₁₁ + (-U₁ * (W₁ - 1) ^ 2 * (U₁ + 1) ^ 2) * hD₁
  · apply mul_left_cancel₀ (mul_ne_zero hU₁₂ hW₁Z₂); rw [mul_zero]
    linear_combination
      (R * U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ - R * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 2 - R * U₁ * U₂ + R * W₁ * Z₂ -
        U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ + 2 * U₁ * U₂ * W₁ * Z₂ - W₁ * Z₂) * ha₁₂ +
      (-U₁ * U₂ * W₁ + U₁ * U₂ * Z₂ + U₁ * W₁ * Z₂ - U₁ - U₂ * W₁ * Z₂ + U₂ + W₁ - Z₂) * hM
  · apply mul_left_cancel₀ (mul_ne_zero hU₁₂ hW₁mZ₂); rw [mul_zero]
    linear_combination
      (R * U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ - R * U₁ * U₂ * W₁ ^ 2 - R * U₁ * U₂ * Z₂ ^ 2 +
        R * W₁ * Z₂ - U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ + 2 * U₁ * U₂ * W₁ * Z₂ - W₁ * Z₂) * ha₁₂c +
      (-U₁ * U₂ * W₁ * Z₂ + U₁ * U₂ + U₁ * W₁ - U₁ * Z₂ - U₂ * W₁ + U₂ * Z₂ + W₁ * Z₂ - 1) * hM

/-- Vanishing of the quadratic and cubic `H₁`/`H₂` interaction polynomials `L₁₂`, `L₁₂*`, `M₂`,
and `M₁`. -/
theorem kmDark_L_vanish {R U₁ U₂ W₁ Z₂ a₁₁ a₁₂ a₁₂c : ℂ}
    (hU₁₁ : U₁ + 1 ≠ 0) (hU₁₂ : U₁ * U₂ - 1 ≠ 0) (hW₁Z₂ : W₁ * Z₂ - 1 ≠ 0)
    (hW₁mZ₂ : W₁ - Z₂ ≠ 0) (hA₂ : (U₂ + Z₂) * (U₂ * Z₂ + 1) ≠ 0)
    (hR₁ : R * ((U₁ + W₁) * (U₁ * W₁ + 1)) = W₁ * (U₁ - 1) ^ 2)
    (hR₂ : R * ((U₂ + Z₂) * (U₂ * Z₂ + 1)) = Z₂ * (U₂ - 1) ^ 2)
    (ha₁₁ : a₁₁ * W₁ * (U₁ + 1) ^ 2 = -U₁ * (W₁ - 1) ^ 2)
    (ha₁₂ : a₁₂ * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1) = -(U₁ - U₂) * (W₁ - Z₂))
    (ha₁₂c : a₁₂c * (U₁ * U₂ - 1) * (W₁ - Z₂) = -(U₁ - U₂) * (W₁ * Z₂ - 1)) :
    kmDarkPolyL12 R U₁ U₂ W₁ Z₂ a₁₂ = 0 ∧ kmDarkPolyL12c R U₁ U₂ W₁ Z₂ a₁₂c = 0 ∧
      W₁ ^ 2 * a₁₁ * (a₁₂ * a₁₂c * kmDarkPolyC1 R U₁ U₂ Z₂ + kmDarkPolyC2 R U₁ U₂ Z₂) +
        U₁ ^ 2 * (a₁₂ * kmDarkPolyC3 R U₂ W₁ Z₂ + a₁₂c * kmDarkPolyC4 R U₂ W₁ Z₂) = 0 ∧
      (Z₂ - 1) * (W₁ ^ 2 * a₁₁ * (a₁₂ * a₁₂c * kmDarkPolyC1 R U₁ U₂ Z₂ +
          kmDarkPolyC2 R U₁ U₂ Z₂)) +
        U₁ ^ 2 * (a₁₂ * kmDarkPolyN12 R U₂ W₁ Z₂ + a₁₂c * kmDarkPolyN12c R U₂ W₁ Z₂) = 0 := by
  set L₁₂ := kmDarkPolyL12 R U₁ U₂ W₁ Z₂ a₁₂
  set L₁₂c := kmDarkPolyL12c R U₁ U₂ W₁ Z₂ a₁₂c
  set C₁ := kmDarkPolyC1 R U₁ U₂ Z₂
  set C₂ := kmDarkPolyC2 R U₁ U₂ Z₂
  set C₃ := kmDarkPolyC3 R U₂ W₁ Z₂
  set C₄ := kmDarkPolyC4 R U₂ W₁ Z₂
  set N₁₂ := kmDarkPolyN12 R U₂ W₁ Z₂
  set N₁₂c := kmDarkPolyN12c R U₂ W₁ Z₂
  set A₁ := (U₁ + W₁) * (U₁ * W₁ + 1)
  set A₂ := (U₂ + Z₂) * (U₂ * Z₂ + 1)
  have hD₁ : R * A₁ - W₁ * (U₁ - 1) ^ 2 = 0 := by dsimp only [A₁]; linear_combination hR₁
  have hD₂ : R * A₂ - Z₂ * (U₂ - 1) ^ 2 = 0 := by dsimp only [A₂]; linear_combination hR₂
  have hM : U₂ * Z₂ * (R * A₁ - W₁ * (U₁ - 1) ^ 2) -
      U₁ * W₁ * (R * A₂ - Z₂ * (U₂ - 1) ^ 2) = 0 := by rw [hD₁, hD₂]; ring
  have hL₁₂ : L₁₂ = 0 := by
    dsimp only [L₁₂, kmDarkPolyL12]
    apply mul_left_cancel₀ (mul_ne_zero hU₁₂ hW₁Z₂); rw [mul_zero]
    linear_combination
      (R * U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * Z₂ ^ 2 + R * U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ +
        R * U₁ * U₂ * W₁ ^ 3 * Z₂ ^ 2 + R * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 3 -
        2 * R * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 2 - 2 * R * U₁ * U₂ * W₁ ^ 2 * Z₂ -
        2 * R * U₁ * U₂ * W₁ * Z₂ ^ 2 - 2 * R * U₁ * U₂ * W₁ * Z₂ + R * U₁ * U₂ * W₁ +
        R * U₁ * U₂ * Z₂ + R * W₁ ^ 2 * Z₂ ^ 2 + R * W₁ * Z₂ -
        U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * Z₂ ^ 2 - U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ +
        2 * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 2 + 2 * U₁ * U₂ * W₁ * Z₂ -
        W₁ ^ 2 * Z₂ ^ 2 - W₁ * Z₂) * ha₁₂ +
      (-U₁ * U₂ * W₁ ^ 2 * Z₂ + U₁ * U₂ * W₁ * Z₂ ^ 2 - U₁ * U₂ * W₁ + U₁ * U₂ * Z₂ -
        U₁ * W₁ ^ 2 * Z₂ - U₁ * W₁ * Z₂ ^ 2 + U₁ * W₁ + U₁ * Z₂ + U₂ * W₁ ^ 2 * Z₂ +
        U₂ * W₁ * Z₂ ^ 2 - U₂ * W₁ - U₂ * Z₂ + W₁ ^ 2 * Z₂ - W₁ * Z₂ ^ 2 + W₁ - Z₂) * hM
  have hL₁₂c : L₁₂c = 0 := by
    dsimp only [L₁₂c, kmDarkPolyL12c]
    apply mul_left_cancel₀ (mul_ne_zero hU₁₂ hW₁mZ₂); rw [mul_zero]
    linear_combination
      (-R * U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * Z₂ - R * U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ ^ 2 -
        R * U₁ * U₂ * W₁ ^ 3 * Z₂ + 2 * R * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 2 +
        2 * R * U₁ * U₂ * W₁ ^ 2 * Z₂ - R * U₁ * U₂ * W₁ ^ 2 - R * U₁ * U₂ * W₁ * Z₂ ^ 3 +
        2 * R * U₁ * U₂ * W₁ * Z₂ ^ 2 + 2 * R * U₁ * U₂ * W₁ * Z₂ - R * U₁ * U₂ * Z₂ ^ 2 -
        R * W₁ ^ 2 * Z₂ - R * W₁ * Z₂ ^ 2 + U₁ ^ 2 * U₂ ^ 2 * W₁ ^ 2 * Z₂ +
        U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ ^ 2 - 2 * U₁ * U₂ * W₁ ^ 2 * Z₂ -
        2 * U₁ * U₂ * W₁ * Z₂ ^ 2 + W₁ ^ 2 * Z₂ + W₁ * Z₂ ^ 2) * ha₁₂c +
      (U₁ * U₂ * W₁ ^ 2 * Z₂ + U₁ * U₂ * W₁ * Z₂ ^ 2 - U₁ * U₂ * W₁ - U₁ * U₂ * Z₂ +
        U₁ * W₁ ^ 2 * Z₂ - U₁ * W₁ * Z₂ ^ 2 + U₁ * W₁ - U₁ * Z₂ - U₂ * W₁ ^ 2 * Z₂ +
        U₂ * W₁ * Z₂ ^ 2 - U₂ * W₁ + U₂ * Z₂ - W₁ ^ 2 * Z₂ - W₁ * Z₂ ^ 2 + W₁ + Z₂) * hM
  have ha12p : a₁₂ * a₁₂c * (U₁ * U₂ - 1) ^ 2 = (U₁ - U₂) ^ 2 := by
    apply mul_right_cancel₀ (mul_ne_zero hW₁Z₂ hW₁mZ₂)
    linear_combination (a₁₂ * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1)) * ha₁₂c +
      (-(U₁ - U₂) * (W₁ * Z₂ - 1)) * ha₁₂
  set r₁ := -U₂ * Z₂ * (U₁ - 1) * (U₁ + 1) * (Z₂ + 1) ^ 2 * (U₁ * U₂ - 1) * (U₁ * U₂ + 1)
  set r₂ := -U₂ * Z₂ * (U₁ - 1) * (U₁ + 1) * (U₁ - U₂) * (U₁ + U₂) * (Z₂ + 1) ^ 2
  set r₃ := U₂ * Z₂ * (U₂ - 1) ^ 2 * (W₁ - 1) * (W₁ + 1) * (W₁ * Z₂ - 1) * (W₁ * Z₂ + 1)
  set r₄ := U₂ * Z₂ * (U₂ - 1) ^ 2 * (W₁ - 1) * (W₁ + 1) * (W₁ - Z₂) * (W₁ + Z₂)
  set r₅ := -2 * U₂ * Z₂ ^ 2 * (U₂ - 1) ^ 2 * (W₁ - 1) ^ 2 * (W₁ + 1) * (W₁ * Z₂ - 1)
  set r₆ := 2 * U₂ * Z₂ ^ 2 * (U₂ - 1) ^ 2 * (W₁ - 1) ^ 2 * (W₁ + 1) * (W₁ - Z₂)
  have hC₁ : A₂ * C₁ = r₁ := by
    dsimp only [C₁, kmDarkPolyC1, r₁]
    linear_combination (U₁ ^ 2 * U₂ + Z₂) * (U₁ ^ 2 * U₂ * Z₂ + 1) * hD₂
  have hC₂ : A₂ * C₂ = r₂ := by
    dsimp only [C₂, kmDarkPolyC2, r₂]
    linear_combination (U₁ ^ 2 + U₂ * Z₂) * (U₁ ^ 2 * Z₂ + U₂) * hD₂
  have hC₃ : A₂ * C₃ = r₃ := by
    dsimp only [C₃, kmDarkPolyC3, r₃]
    linear_combination (U₂ + W₁ ^ 2 * Z₂) * (U₂ * W₁ ^ 2 * Z₂ + 1) * hD₂
  have hC₄ : A₂ * C₄ = r₄ := by
    dsimp only [C₄, kmDarkPolyC4, r₄]
    linear_combination (U₂ * W₁ ^ 2 + Z₂) * (U₂ * Z₂ + W₁ ^ 2) * hD₂
  have hN₁₂ : A₂ * N₁₂ = r₅ := by
    dsimp only [N₁₂, kmDarkPolyN12, r₅]
    linear_combination (-U₂ ^ 2 * W₁ ^ 3 * Z₂ ^ 2 + U₂ ^ 2 * W₁ * Z₂ -
      2 * U₂ * W₁ ^ 4 * Z₂ ^ 2 - U₂ * W₁ ^ 3 * Z₂ ^ 3 + 2 * U₂ * W₁ ^ 3 * Z₂ ^ 2 +
      U₂ * W₁ ^ 3 * Z₂ + 2 * U₂ * W₁ ^ 2 * Z₂ ^ 2 - 2 * U₂ * W₁ ^ 2 * Z₂ -
      U₂ * W₁ * Z₂ ^ 2 - 2 * U₂ * W₁ * Z₂ + U₂ * W₁ + 2 * U₂ * Z₂ - W₁ ^ 3 * Z₂ ^ 2 + W₁ * Z₂) *
      hD₂
  have hN₁₂c : A₂ * N₁₂c = r₆ := by
    dsimp only [N₁₂c, kmDarkPolyN12c, r₆]
    linear_combination (U₂ ^ 2 * W₁ ^ 3 * Z₂ - U₂ ^ 2 * W₁ * Z₂ ^ 2 +
      2 * U₂ * W₁ ^ 4 * Z₂ - U₂ * W₁ ^ 3 * Z₂ ^ 2 - 2 * U₂ * W₁ ^ 3 * Z₂ +
      U₂ * W₁ ^ 3 + 2 * U₂ * W₁ ^ 2 * Z₂ ^ 2 - 2 * U₂ * W₁ ^ 2 * Z₂ -
      U₂ * W₁ * Z₂ ^ 3 + 2 * U₂ * W₁ * Z₂ ^ 2 + U₂ * W₁ * Z₂ - 2 * U₂ * Z₂ ^ 2 +
      W₁ ^ 3 * Z₂ - W₁ * Z₂ ^ 2) * hD₂
  have hD_scale : A₂ * (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hA₂ (pow_ne_zero 2 hU₁₁)) (pow_ne_zero 2 hU₁₂)
  have hS1 : (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * W₁ ^ 2 * a₁₁ * (a₁₂ * a₁₂c * r₁ + r₂) =
      2 * U₁ * U₂ ^ 2 * W₁ * Z₂ * (U₁ + 1) ^ 2 * (U₁ - U₂) * (U₁ * U₂ - 1) *
        (W₁ - 1) ^ 2 * (U₁ - 1) ^ 2 * (Z₂ + 1) ^ 2 := by
    have hcomb : (U₁ - U₂) ^ 2 * r₁ + (U₁ * U₂ - 1) ^ 2 * r₂ =
        -2 * U₂ ^ 2 * Z₂ * (U₁ - 1) ^ 2 * (U₁ + 1) ^ 2 * (U₁ - U₂) *
          (U₁ * U₂ - 1) * (Z₂ + 1) ^ 2 := by dsimp only [r₁, r₂]; ring
    linear_combination (a₁₁ * W₁ ^ 2 * (U₁ + 1) ^ 2 * r₁) * ha12p +
      (W₁ * (U₁ - U₂) ^ 2 * r₁ + W₁ * (U₁ * U₂ - 1) ^ 2 * r₂) * ha₁₁ +
      (-U₁ * W₁ * (W₁ - 1) ^ 2) * hcomb
  have hS2 : (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * U₁ ^ 2 * (a₁₂ * r₃ + a₁₂c * r₄) =
      -2 * U₁ ^ 2 * U₂ * Z₂ ^ 2 * (U₁ + 1) ^ 2 * (U₁ - U₂) * (U₁ * U₂ - 1) *
        (W₁ - 1) ^ 2 * (U₂ - 1) ^ 2 * (W₁ + 1) ^ 2 := by
    linear_combination (U₁ ^ 2 * (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) * U₂ * Z₂ * (U₂ - 1) ^ 2 *
        (W₁ - 1) * (W₁ + 1) * (W₁ * Z₂ + 1)) * ha₁₂ +
      (U₁ ^ 2 * (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) * U₂ * Z₂ * (U₂ - 1) ^ 2 *
        (W₁ - 1) * (W₁ + 1) * (W₁ + Z₂)) * ha₁₂c
  have hA_diff : W₁ * (U₁ - 1) ^ 2 * U₂ * (Z₂ + 1) ^ 2 -
      Z₂ * (U₂ - 1) ^ 2 * U₁ * (W₁ + 1) ^ 2 = 0 := by linear_combination A₁ * hD₂ - A₂ * hD₁
  refine ⟨hL₁₂, hL₁₂c, ?_, ?_⟩
  · have hp : A₂ * (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 *
        (W₁ ^ 2 * a₁₁ * (a₁₂ * a₁₂c * C₁ + C₂) + U₁ ^ 2 * (a₁₂ * C₃ + a₁₂c * C₄)) = 0 := by
      calc A₂ * (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 *
            (W₁ ^ 2 * a₁₁ * (a₁₂ * a₁₂c * C₁ + C₂) + U₁ ^ 2 * (a₁₂ * C₃ + a₁₂c * C₄))
          = (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * W₁ ^ 2 * a₁₁ *
              (a₁₂ * a₁₂c * (A₂ * C₁) + (A₂ * C₂)) +
            (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * U₁ ^ 2 *
              (a₁₂ * (A₂ * C₃) + a₁₂c * (A₂ * C₄)) := by ring
        _ = (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * W₁ ^ 2 * a₁₁ * (a₁₂ * a₁₂c * r₁ + r₂) +
            (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * U₁ ^ 2 * (a₁₂ * r₃ + a₁₂c * r₄) := by
            rw [hC₁, hC₂, hC₃, hC₄]
        _ = 0 := by
            rw [hS1, hS2]
            linear_combination
              (2 * U₁ * U₂ * Z₂ * (U₁ + 1) ^ 2 * (U₁ - U₂) * (U₁ * U₂ - 1) * (W₁ - 1) ^ 2) *
                hA_diff
    exact (mul_eq_zero.mp hp).resolve_left hD_scale
  · have hS2' : (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * U₁ ^ 2 * (a₁₂ * r₅ + a₁₂c * r₆) =
        (Z₂ - 1) * ((U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * U₁ ^ 2 * (a₁₂ * r₃ + a₁₂c * r₄)) := by
      rw [hS2]
      linear_combination
        (-2 * U₁ ^ 2 * (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) * U₂ * Z₂ ^ 2 *
          (U₂ - 1) ^ 2 * (W₁ - 1) ^ 2 * (W₁ + 1)) * ha₁₂ +
        (2 * U₁ ^ 2 * (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) * U₂ * Z₂ ^ 2 *
          (U₂ - 1) ^ 2 * (W₁ - 1) ^ 2 * (W₁ + 1)) * ha₁₂c
    have hp : A₂ * (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 *
        ((Z₂ - 1) * (W₁ ^ 2 * a₁₁ * (a₁₂ * a₁₂c * C₁ + C₂)) +
          U₁ ^ 2 * (a₁₂ * N₁₂ + a₁₂c * N₁₂c)) = 0 := by
      calc A₂ * (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 *
            ((Z₂ - 1) * (W₁ ^ 2 * a₁₁ * (a₁₂ * a₁₂c * C₁ + C₂)) +
              U₁ ^ 2 * (a₁₂ * N₁₂ + a₁₂c * N₁₂c))
          = (Z₂ - 1) * ((U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * W₁ ^ 2 * a₁₁ *
              (a₁₂ * a₁₂c * (A₂ * C₁) + (A₂ * C₂))) +
            (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * U₁ ^ 2 *
              (a₁₂ * (A₂ * N₁₂) + a₁₂c * (A₂ * N₁₂c)) := by ring
        _ = (Z₂ - 1) * ((U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * W₁ ^ 2 * a₁₁ *
              (a₁₂ * a₁₂c * r₁ + r₂)) +
            (U₁ + 1) ^ 2 * (U₁ * U₂ - 1) ^ 2 * U₁ ^ 2 * (a₁₂ * r₅ + a₁₂c * r₆) := by
            rw [hC₁, hC₂, hN₁₂, hN₁₂c]
        _ = 0 := by
            rw [hS1, hS2', hS2]
            linear_combination
              ((Z₂ - 1) * 2 * U₁ * U₂ * Z₂ * (U₁ + 1) ^ 2 * (U₁ - U₂) * (U₁ * U₂ - 1) *
                (W₁ - 1) ^ 2) * hA_diff
    exact (mul_eq_zero.mp hp).resolve_left hD_scale

/-! ### Bilinear polynomial decompositions for `H₂` and `H₁` -/

/-- Monomial decomposition establishing the vanishing of the symbolic `H₂` bilinear polynomial. -/
theorem kmDark_H2_decomp {R U₁ U₂ W₁ Z₂ a₁₁ a₁₂ a₁₂c X₁ Y₁ X₂ e : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (hD₁ : R * (U₁ + W₁) * (U₁ * W₁ + 1) - W₁ * (U₁ - 1) ^ 2 = 0)
    (hD₂ : R * (U₂ + Z₂) * (U₂ * Z₂ + 1) - Z₂ * (U₂ - 1) ^ 2 = 0)
    (hK₁₁ : R * U₁ ^ 4 * W₁ ^ 2 * a₁₁ - R * U₁ ^ 2 * W₁ ^ 4 -
      2 * R * U₁ ^ 2 * W₁ ^ 2 * a₁₁ + 2 * R * U₁ ^ 2 * W₁ ^ 2 - R * U₁ ^ 2 +
      R * W₁ ^ 2 * a₁₁ - U₁ ^ 4 * W₁ ^ 2 * a₁₁ + 2 * U₁ ^ 2 * W₁ ^ 2 * a₁₁ - W₁ ^ 2 * a₁₁ = 0)
    (hK₁₂ : R * U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ * a₁₂ + R * U₁ ^ 2 * W₁ * Z₂ -
      R * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 2 * a₁₂ - R * U₁ * U₂ * W₁ ^ 2 - R * U₁ * U₂ * Z₂ ^ 2 -
      R * U₁ * U₂ * a₁₂ + R * U₂ ^ 2 * W₁ * Z₂ + R * W₁ * Z₂ * a₁₂ -
      U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ * a₁₂ - U₁ ^ 2 * W₁ * Z₂ + 2 * U₁ * U₂ * W₁ * Z₂ * a₁₂ +
      2 * U₁ * U₂ * W₁ * Z₂ - U₂ ^ 2 * W₁ * Z₂ - W₁ * Z₂ * a₁₂ = 0)
    (hK₁₂c : R * U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ * a₁₂c + R * U₁ ^ 2 * W₁ * Z₂ -
      R * U₁ * U₂ * W₁ ^ 2 * Z₂ ^ 2 - R * U₁ * U₂ * W₁ ^ 2 * a₁₂c -
      R * U₁ * U₂ * Z₂ ^ 2 * a₁₂c - R * U₁ * U₂ + R * U₂ ^ 2 * W₁ * Z₂ +
      R * W₁ * Z₂ * a₁₂c - U₁ ^ 2 * U₂ ^ 2 * W₁ * Z₂ * a₁₂c - U₁ ^ 2 * W₁ * Z₂ +
      2 * U₁ * U₂ * W₁ * Z₂ * a₁₂c + 2 * U₁ * U₂ * W₁ * Z₂ - U₂ ^ 2 * W₁ * Z₂ - W₁ * Z₂ * a₁₂c = 0)
    (hM₂ : W₁ ^ 2 * a₁₁ * (a₁₂ * a₁₂c * kmDarkPolyC1 R U₁ U₂ Z₂ + kmDarkPolyC2 R U₁ U₂ Z₂) +
      U₁ ^ 2 * (a₁₂ * kmDarkPolyC3 R U₂ W₁ Z₂ + a₁₂c * kmDarkPolyC4 R U₂ W₁ Z₂) = 0) :
    kmDarkPolyF a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂ ^ 2 -
      R * (kmDarkPolyG W₁ Z₂ a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂ *
        kmDarkPolyG W₁ Z₂⁻¹ a₁₁ a₁₂c a₁₂ e Y₁ X₁ X₂) -
      (1 - R) * (kmDarkPolyF a₁₁ a₁₂ a₁₂c e (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) *
        kmDarkPolyF a₁₁ a₁₂ a₁₂c e (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂)) = 0 := by
  set f₁ := X₁ + Y₁ + X₂
  set f₂ := a₁₁ * X₁ * Y₁ + a₁₂ * X₁ * X₂ + a₁₂c * Y₁ * X₂
  set f₃ := a₁₁ * a₁₂ * a₁₂c * X₁ * Y₁ * X₂
  set g₁ := -W₁ * X₁ - W₁⁻¹ * Y₁ - Z₂ * X₂
  set g₂ := a₁₁ * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * X₁ * X₂ + a₁₂c * W₁⁻¹ * Z₂ * Y₁ * X₂
  set g₃ := -a₁₁ * a₁₂ * a₁₂c * Z₂ * X₁ * Y₁ * X₂
  set gb₁ := -W₁ * Y₁ - W₁⁻¹ * X₁ - Z₂⁻¹ * X₂
  set gb₂ := a₁₁ * X₁ * Y₁ + a₁₂c * W₁ * Z₂⁻¹ * Y₁ * X₂ + a₁₂ * W₁⁻¹ * Z₂⁻¹ * X₁ * X₂
  set gb₃ := -a₁₁ * a₁₂ * a₁₂c * Z₂⁻¹ * X₁ * Y₁ * X₂
  set fp₁ := U₁ * X₁ + U₁ * Y₁ + U₂ * X₂
  set fp₂ := a₁₁ * U₁ ^ 2 * X₁ * Y₁ + a₁₂ * U₁ * U₂ * X₁ * X₂ + a₁₂c * U₁ * U₂ * Y₁ * X₂
  set fp₃ := a₁₁ * a₁₂ * a₁₂c * U₁ ^ 2 * U₂ * X₁ * Y₁ * X₂
  set fm₁ := U₁⁻¹ * X₁ + U₁⁻¹ * Y₁ + U₂⁻¹ * X₂
  set fm₂ := a₁₁ * U₁⁻¹ ^ 2 * X₁ * Y₁ + a₁₂ * U₁⁻¹ * U₂⁻¹ * X₁ * X₂ + a₁₂c * U₁⁻¹ * U₂⁻¹ * Y₁ * X₂
  set fm₃ := a₁₁ * a₁₂ * a₁₂c * U₁⁻¹ ^ 2 * U₂⁻¹ * X₁ * Y₁ * X₂
  have hgroup : (1 + e * f₁ + e ^ 2 * f₂ + e ^ 3 * f₃) ^ 2 -
        R * (1 + e * g₁ + e ^ 2 * g₂ + e ^ 3 * g₃) * (1 + e * gb₁ + e ^ 2 * gb₂ + e ^ 3 * gb₃) -
        (1 - R) * (1 + e * fm₁ + e ^ 2 * fm₂ + e ^ 3 * fm₃) *
          (1 + e * fp₁ + e ^ 2 * fp₂ + e ^ 3 * fp₃) =
      e * (2 * f₁ - R * (g₁ + gb₁) - (1 - R) * (fm₁ + fp₁)) +
      e ^ 2 * (f₁ ^ 2 + 2 * f₂ - R * (g₂ + g₁ * gb₁ + gb₂) - (1 - R) * (fm₂ + fm₁ * fp₁ + fp₂)) +
      e ^ 3 * (2 * f₁ * f₂ + 2 * f₃ - R * (g₃ + g₁ * gb₂ + g₂ * gb₁ + gb₃) -
        (1 - R) * (fm₃ + fm₁ * fp₂ + fm₂ * fp₁ + fp₃)) +
      e ^ 4 * (f₂ ^ 2 + 2 * f₁ * f₃ - R * (g₁ * gb₃ + g₂ * gb₂ + g₃ * gb₁) -
        (1 - R) * (fm₁ * fp₃ + fm₂ * fp₂ + fm₃ * fp₁)) +
      e ^ 5 * (2 * f₂ * f₃ - R * (g₂ * gb₃ + g₃ * gb₂) - (1 - R) * (fm₂ * fp₃ + fm₃ * fp₂)) +
      e ^ 6 * (f₃ ^ 2 - R * g₃ * gb₃ - (1 - R) * fm₃ * fp₃) := by ring
  have hLHS : kmDarkPolyF a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂ ^ 2 -
        R * (kmDarkPolyG W₁ Z₂ a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂ *
          kmDarkPolyG W₁ Z₂⁻¹ a₁₁ a₁₂c a₁₂ e Y₁ X₁ X₂) -
        (1 - R) * (kmDarkPolyF a₁₁ a₁₂ a₁₂c e (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) *
          kmDarkPolyF a₁₁ a₁₂ a₁₂c e (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂)) =
      (1 + e * f₁ + e ^ 2 * f₂ + e ^ 3 * f₃) ^ 2 -
        R * (1 + e * g₁ + e ^ 2 * g₂ + e ^ 3 * g₃) * (1 + e * gb₁ + e ^ 2 * gb₂ + e ^ 3 * gb₃) -
        (1 - R) * (1 + e * fm₁ + e ^ 2 * fm₂ + e ^ 3 * fm₃) *
          (1 + e * fp₁ + e ^ 2 * fp₂ + e ^ 3 * fp₃) := by
    simp only [kmDarkPolyF, kmDarkPolyG]
    dsimp only [f₁, f₂, f₃, g₁, g₂, g₃, gb₁, gb₂, gb₃, fp₁, fp₂, fp₃, fm₁, fm₂, fm₃]
    ring
  rw [hLHS, hgroup]
  have hc₁ : 2 * f₁ - R * (g₁ + gb₁) - (1 - R) * (fm₁ + fp₁) = 0 := by
    dsimp only [f₁, g₁, gb₁, fp₁, fm₁]; field_simp [hU₁, hU₂, hW₁, hZ₂]
    linear_combination ((X₁ + Y₁) * U₂ * Z₂) * hD₁ + (X₂ * U₁ * W₁) * hD₂
  have hc₂ : f₁ ^ 2 + 2 * f₂ - R * (g₂ + g₁ * gb₁ + gb₂) -
      (1 - R) * (fm₂ + fm₁ * fp₁ + fp₂) = 0 := by
    dsimp only [f₁, f₂, g₁, g₂, gb₁, gb₂, fp₁, fp₂, fm₁, fm₂]; field_simp [hU₁, hU₂, hW₁, hZ₂]
    linear_combination (X₁ * Y₁ * U₂ * Z₂) * hK₁₁ +
      (X₁ * X₂ * U₁ * W₁) * hK₁₂ + (Y₁ * X₂ * U₁ * W₁) * hK₁₂c
  have hc₃ : 2 * f₁ * f₂ + 2 * f₃ - R * (g₃ + g₁ * gb₂ + g₂ * gb₁ + gb₃) -
      (1 - R) * (fm₃ + fm₁ * fp₂ + fm₂ * fp₁ + fp₃) = 0 := by
    dsimp only [f₁, f₂, f₃, g₁, g₂, g₃, gb₁, gb₂, gb₃, fp₁, fp₂, fp₃, fm₁, fm₂, fm₃]
    simp only [kmDarkPolyC1, kmDarkPolyC2, kmDarkPolyC3, kmDarkPolyC4] at hM₂
    field_simp [hU₁, hU₂, hW₁, hZ₂]
    linear_combination
      ((a₁₁ * (X₁ ^ 2 * Y₁ + X₁ * Y₁ ^ 2) + a₁₂ * X₁ * X₂ ^ 2 + a₁₂c * Y₁ * X₂ ^ 2) *
          U₁ * U₂ * W₁ * Z₂) * hD₁ +
      ((a₁₂ * X₁ ^ 2 * X₂ + a₁₂c * Y₁ ^ 2 * X₂) * U₁ ^ 2 * W₁ ^ 2) * hD₂ +
      (X₁ * Y₁ * X₂) * hM₂
  have hc₄ : f₂ ^ 2 + 2 * f₁ * f₃ - R * (g₁ * gb₃ + g₂ * gb₂ + g₃ * gb₁) -
      (1 - R) * (fm₁ * fp₃ + fm₂ * fp₂ + fm₃ * fp₁) = 0 := by
    dsimp only [f₁, f₂, f₃, g₁, g₂, g₃, gb₁, gb₂, gb₃, fp₁, fp₂, fp₃, fm₁, fm₂, fm₃]
    field_simp [hU₁, hU₂, hW₁, hZ₂]
    linear_combination (a₁₂ * a₁₂c * X₁ * Y₁ * X₂ ^ 2 * U₂ * Z₂) * hK₁₁ +
      (a₁₁ * a₁₂c * X₁ * Y₁ ^ 2 * X₂ * U₁ * W₁) * hK₁₂ +
      (a₁₁ * a₁₂ * X₁ ^ 2 * Y₁ * X₂ * U₁ * W₁) * hK₁₂c
  have hc₅ : 2 * f₂ * f₃ - R * (g₂ * gb₃ + g₃ * gb₂) - (1 - R) * (fm₂ * fp₃ + fm₃ * fp₂) = 0 := by
    dsimp only [f₂, f₃, g₂, g₃, gb₂, gb₃, fp₂, fp₃, fm₂, fm₃]; field_simp [hU₁, hU₂, hW₁, hZ₂]
    linear_combination
      (a₁₁ * a₁₂ * a₁₂c * (a₁₂ * X₁ ^ 2 * Y₁ * X₂ ^ 2 + a₁₂c * X₁ * Y₁ ^ 2 * X₂ ^ 2) *
          U₂ * Z₂) * hD₁ +
      (a₁₁ ^ 2 * a₁₂ * a₁₂c * X₁ ^ 2 * Y₁ ^ 2 * X₂ * U₁ * W₁) * hD₂
  have hc₆ : f₃ ^ 2 - R * g₃ * gb₃ - (1 - R) * fm₃ * fp₃ = 0 := by
    dsimp only [f₃, g₃, gb₃, fp₃, fm₃]; field_simp [hU₁, hU₂, hZ₂]; ring
  rw [hc₁, hc₂, hc₃, hc₄, hc₅, hc₆]; ring

private lemma kmDark_H1_hc2 {R U₁ U₂ W₁ Z₂ a₁₁ a₁₂ a₁₂c X₁ Y₁ X₂ c₀ J : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (hK₁₁ : R * U₁ ^ 4 * W₁ ^ 2 * a₁₁ - R * U₁ ^ 2 * W₁ ^ 4 -
      2 * R * U₁ ^ 2 * W₁ ^ 2 * a₁₁ + 2 * R * U₁ ^ 2 * W₁ ^ 2 - R * U₁ ^ 2 +
      R * W₁ ^ 2 * a₁₁ - U₁ ^ 4 * W₁ ^ 2 * a₁₁ + 2 * U₁ ^ 2 * W₁ ^ 2 * a₁₁ - W₁ ^ 2 * a₁₁ = 0)
    (hL₁₂ : kmDarkPolyL12 R U₁ U₂ W₁ Z₂ a₁₂ = 0)
    (hL₁₂c : kmDarkPolyL12c R U₁ U₂ W₁ Z₂ a₁₂c = 0)
    (hS₁₂ : (U₁ - 1) * (U₂ - 1) * (a₁₂ * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1) +
      (U₁ - U₂) * (W₁ - Z₂)) = 0)
    (hS₁₂c : (U₁ - 1) * (U₂ - 1) * (a₁₂c * (U₁ * U₂ - 1) * (W₁ - Z₂) +
      (U₁ - U₂) * (W₁ * Z₂ - 1)) = 0) :
    let Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
    let Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
    let Idz₂ := -R * (Z₂ - Z₂⁻¹) * c₀ - (1 - R) * (U₂ - U₂⁻¹) * J
    let f₁ := X₁ + Y₁ + X₂
    let f₂ := a₁₁ * X₁ * Y₁ + a₁₂ * X₁ * X₂ + a₁₂c * Y₁ * X₂
    let g₁ := -W₁ * X₁ - W₁⁻¹ * Y₁ - Z₂ * X₂
    let g₂ := a₁₁ * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * X₁ * X₂ + a₁₂c * W₁⁻¹ * Z₂ * Y₁ * X₂
    let fp₁ := U₁ * X₁ + U₁ * Y₁ + U₂ * X₂
    let fp₂ := a₁₁ * U₁ ^ 2 * X₁ * Y₁ + a₁₂ * U₁ * U₂ * X₁ * X₂ + a₁₂c * U₁ * U₂ * Y₁ * X₂
    let fm₁ := U₁⁻¹ * X₁ + U₁⁻¹ * Y₁ + U₂⁻¹ * X₂
    let fm₂ := a₁₁ * U₁⁻¹ ^ 2 * X₁ * Y₁ + a₁₂ * U₁⁻¹ * U₂⁻¹ * X₁ * X₂ + a₁₂c * U₁⁻¹ * U₂⁻¹ * Y₁ * X₂
    let gp₁ := -W₁ * U₁ * X₁ - W₁⁻¹ * U₁ * Y₁ - Z₂ * U₂ * X₂
    let gp₂ := a₁₁ * U₁ ^ 2 * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * U₁ * U₂ * X₁ * X₂ +
      a₁₂c * W₁⁻¹ * Z₂ * U₁ * U₂ * Y₁ * X₂
    let gm₁ := -W₁ * U₁⁻¹ * X₁ - W₁⁻¹ * U₁⁻¹ * Y₁ - Z₂ * U₂⁻¹ * X₂
    let gm₂ := a₁₁ * U₁⁻¹ ^ 2 * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * U₁⁻¹ * U₂⁻¹ * X₁ * X₂ +
      a₁₂c * W₁⁻¹ * Z₂ * U₁⁻¹ * U₂⁻¹ * Y₁ * X₂
    let dg₁ := -W₁ * Idz₁ * X₁ - W₁⁻¹ * Idz₁c * Y₁ - Z₂ * Idz₂ * X₂
    let dg₂ := a₁₁ * (Idz₁ + Idz₁c) * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * (Idz₁ + Idz₂) * X₁ * X₂ +
      a₁₂c * W₁⁻¹ * Z₂ * (Idz₁c + Idz₂) * Y₁ * X₂
    let df₁ := Idz₁ * X₁ + Idz₁c * Y₁ + Idz₂ * X₂
    let df₂ := a₁₁ * (Idz₁ + Idz₁c) * X₁ * Y₁ + a₁₂ * (Idz₁ + Idz₂) * X₁ * X₂ +
      a₁₂c * (Idz₁c + Idz₂) * Y₁ * X₂
    dg₂ + dg₁ * f₁ - df₂ - df₁ * g₁ + (1 - R) * ((c₀ + J) * (gp₂ + gp₁ * fm₁ + fm₂) +
      (c₀ - J) * (gm₂ + gm₁ * fp₁ + fp₂) - 2 * c₀ * (g₂ + g₁ * f₁ + f₂)) = 0 := by
  dsimp only
  dsimp only [kmDarkPolyL12] at hL₁₂
  dsimp only [kmDarkPolyL12c] at hL₁₂c
  set Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
  set Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
  set Idz₂ := -R * (Z₂ - Z₂⁻¹) * c₀ - (1 - R) * (U₂ - U₂⁻¹) * J
  set c₂_xy := 2 * R * c₀ * (W₁ - W₁⁻¹) ^ 2 + 2 * (1 - R) * c₀ * a₁₁ * (U₁ ^ 2 + U₁⁻¹ ^ 2 - 2)
  set c₂_12 := a₁₂ * (W₁ * Z₂ - 1) * (Idz₁ + Idz₂) + (Z₂ - W₁) * (Idz₁ - Idz₂) +
    (1 - R) * ((c₀ + J) * (a₁₂ * W₁ * Z₂ * U₁ * U₂ - W₁ * U₁ * U₂⁻¹ - Z₂ * U₂ * U₁⁻¹ +
        a₁₂ * U₁⁻¹ * U₂⁻¹) +
      (c₀ - J) * (a₁₂ * W₁ * Z₂ * U₁⁻¹ * U₂⁻¹ - W₁ * U₁⁻¹ * U₂ - Z₂ * U₂⁻¹ * U₁ +
        a₁₂ * U₁ * U₂) -
      2 * c₀ * (a₁₂ * W₁ * Z₂ - W₁ - Z₂ + a₁₂))
  set c₂_y12 := a₁₂c * (W₁⁻¹ * Z₂ - 1) * (Idz₁c + Idz₂) + (Z₂ - W₁⁻¹) * (Idz₁c - Idz₂) +
    (1 - R) * ((c₀ + J) * (a₁₂c * W₁⁻¹ * Z₂ * U₁ * U₂ - W₁⁻¹ * U₁ * U₂⁻¹ - Z₂ * U₂ * U₁⁻¹ +
        a₁₂c * U₁⁻¹ * U₂⁻¹) +
      (c₀ - J) * (a₁₂c * W₁⁻¹ * Z₂ * U₁⁻¹ * U₂⁻¹ - W₁⁻¹ * U₁⁻¹ * U₂ - Z₂ * U₂⁻¹ * U₁ +
        a₁₂c * U₁ * U₂) -
      2 * c₀ * (a₁₂c * W₁⁻¹ * Z₂ - W₁⁻¹ - Z₂ + a₁₂c))
  have hsplit : -W₁ * Idz₁ * X₁ - W₁⁻¹ * Idz₁c * Y₁ - Z₂ * Idz₂ * X₂ |> fun dg₁ ↦
        a₁₁ * (Idz₁ + Idz₁c) * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * (Idz₁ + Idz₂) * X₁ * X₂ +
          a₁₂c * W₁⁻¹ * Z₂ * (Idz₁c + Idz₂) * Y₁ * X₂ + dg₁ * (X₁ + Y₁ + X₂) -
        (a₁₁ * (Idz₁ + Idz₁c) * X₁ * Y₁ + a₁₂ * (Idz₁ + Idz₂) * X₁ * X₂ +
          a₁₂c * (Idz₁c + Idz₂) * Y₁ * X₂) -
        (Idz₁ * X₁ + Idz₁c * Y₁ + Idz₂ * X₂) * (-W₁ * X₁ - W₁⁻¹ * Y₁ - Z₂ * X₂) +
        (1 - R) * ((c₀ + J) * (a₁₁ * U₁ ^ 2 * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * U₁ * U₂ * X₁ * X₂ +
              a₁₂c * W₁⁻¹ * Z₂ * U₁ * U₂ * Y₁ * X₂ +
              (-W₁ * U₁ * X₁ - W₁⁻¹ * U₁ * Y₁ - Z₂ * U₂ * X₂) *
                (U₁⁻¹ * X₁ + U₁⁻¹ * Y₁ + U₂⁻¹ * X₂) +
              (a₁₁ * U₁⁻¹ ^ 2 * X₁ * Y₁ + a₁₂ * U₁⁻¹ * U₂⁻¹ * X₁ * X₂ +
                a₁₂c * U₁⁻¹ * U₂⁻¹ * Y₁ * X₂)) +
          (c₀ - J) * (a₁₁ * U₁⁻¹ ^ 2 * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * U₁⁻¹ * U₂⁻¹ * X₁ * X₂ +
              a₁₂c * W₁⁻¹ * Z₂ * U₁⁻¹ * U₂⁻¹ * Y₁ * X₂ +
              (-W₁ * U₁⁻¹ * X₁ - W₁⁻¹ * U₁⁻¹ * Y₁ - Z₂ * U₂⁻¹ * X₂) *
                (U₁ * X₁ + U₁ * Y₁ + U₂ * X₂) +
              (a₁₁ * U₁ ^ 2 * X₁ * Y₁ + a₁₂ * U₁ * U₂ * X₁ * X₂ + a₁₂c * U₁ * U₂ * Y₁ * X₂)) -
          2 * c₀ * (a₁₁ * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * X₁ * X₂ + a₁₂c * W₁⁻¹ * Z₂ * Y₁ * X₂ +
            (-W₁ * X₁ - W₁⁻¹ * Y₁ - Z₂ * X₂) * (X₁ + Y₁ + X₂) +
            (a₁₁ * X₁ * Y₁ + a₁₂ * X₁ * X₂ + a₁₂c * Y₁ * X₂))) =
      c₂_xy * (X₁ * Y₁) + c₂_12 * (X₁ * X₂) + c₂_y12 * (Y₁ * X₂) := by
    dsimp only [c₂_xy, c₂_12, c₂_y12, Idz₁, Idz₁c, Idz₂]
    field_simp [hU₁, hU₂, hW₁, hZ₂]; ring
  have hxy : c₂_xy = 0 := by
    dsimp only [c₂_xy]; field_simp [hU₁, hW₁]; linear_combination (-2 * c₀) * hK₁₁
  have h12 : c₂_12 = 0 := by
    dsimp only [c₂_12, Idz₁, Idz₂]; field_simp [hU₁, hU₂, hW₁, hZ₂]
    linear_combination (-c₀) * hL₁₂ + ((1 - R) * J * W₁ * Z₂) * hS₁₂
  have hy12 : c₂_y12 = 0 := by
    dsimp only [c₂_y12, Idz₁c, Idz₂]; field_simp [hU₁, hU₂, hW₁, hZ₂]
    linear_combination c₀ * hL₁₂c + (-(1 - R) * J * W₁ * Z₂) * hS₁₂c
  dsimp only at hsplit
  rw [hsplit, hxy, h12, hy12]; ring

private lemma kmDark_H1_c3_xyz {R U₁ U₂ W₁ Z₂ a₁₁ a₁₂ a₁₂c c₀ J : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (hM₁ : (Z₂ - 1) * (W₁ ^ 2 * a₁₁ * (a₁₂ * a₁₂c * kmDarkPolyC1 R U₁ U₂ Z₂ +
          kmDarkPolyC2 R U₁ U₂ Z₂)) +
        U₁ ^ 2 * (a₁₂ * kmDarkPolyN12 R U₂ W₁ Z₂ + a₁₂c * kmDarkPolyN12c R U₂ W₁ Z₂) = 0)
    (ha12p : a₁₂ * a₁₂c * (U₁ * U₂ - 1) ^ 2 - (U₁ - U₂) ^ 2 = 0) :
    let Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
    let Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
    let Idz₂ := -R * (Z₂ - Z₂⁻¹) * c₀ - (1 - R) * (U₂ - U₂⁻¹) * J
    a₁₁ * a₁₂ * a₁₂c * (-(Z₂ + 1) * (Idz₁ + Idz₁c + Idz₂) +
        (1 - R) * ((c₀ + J) * (-Z₂ * U₁ ^ 2 * U₂ + U₁⁻¹ ^ 2 * U₂⁻¹) +
          (c₀ - J) * (-Z₂ * U₁⁻¹ ^ 2 * U₂⁻¹ + U₁ ^ 2 * U₂) - 2 * c₀ * (1 - Z₂))) +
      a₁₁ * ((Z₂ + 1) * (Idz₁ + Idz₁c - Idz₂) +
        (1 - R) * ((c₀ + J) * (U₁ ^ 2 * U₂⁻¹ - Z₂ * U₂ * U₁⁻¹ ^ 2) +
          (c₀ - J) * (U₂ * U₁⁻¹ ^ 2 - Z₂ * U₁ ^ 2 * U₂⁻¹) - 2 * c₀ * (1 - Z₂))) +
      a₁₂ * ((W₁ * Z₂ + W₁⁻¹) * (Idz₁ - Idz₁c + Idz₂ + (1 - R) * J * (U₂ - U₂⁻¹)) +
        (1 - R) * c₀ * (U₂ - 1) ^ 2 * U₂⁻¹ * (W₁ * Z₂ - W₁⁻¹)) +
      a₁₂c * (-(W₁ + W₁⁻¹ * Z₂) * (Idz₁ - Idz₁c - Idz₂ - (1 - R) * J * (U₂ - U₂⁻¹)) -
        (1 - R) * c₀ * (U₂ - 1) ^ 2 * U₂⁻¹ * (W₁ - W₁⁻¹ * Z₂)) = 0 := by
  dsimp only
  set Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
  set Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
  set Idz₂ := -R * (Z₂ - Z₂⁻¹) * c₀ - (1 - R) * (U₂ - U₂⁻¹) * J
  have hden : U₁ ^ 2 * U₂ * W₁ ^ 2 * Z₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hU₁) hU₂) (pow_ne_zero 2 hW₁)) hZ₂
  apply mul_left_cancel₀ hden
  rw [mul_zero]
  have hId_sum : U₁ * (Idz₁ + Idz₁c) = -2 * (1 - R) * (U₁ ^ 2 - 1) * J := by
    dsimp only [Idz₁, Idz₁c]; field_simp [hU₁]; ring
  have hId_diff : W₁ * (Idz₁ - Idz₁c) = -2 * R * (W₁ ^ 2 - 1) * c₀ := by
    dsimp only [Idz₁, Idz₁c]; field_simp [hW₁]; ring
  have hId_2 : U₂ * Z₂ * Idz₂ = -R * U₂ * (Z₂ ^ 2 - 1) * c₀ - (1 - R) * (U₂ ^ 2 - 1) * Z₂ * J := by
    dsimp only [Idz₂]; field_simp [hU₂, hZ₂]
  have hu1i : U₁ ^ 2 * U₁⁻¹ ^ 2 = 1 := by field_simp [hU₁]
  have hu2i : U₂ * U₂⁻¹ = 1 := mul_inv_cancel₀ hU₂
  have hw1i : W₁ * W₁⁻¹ = 1 := mul_inv_cancel₀ hW₁
  have hp111 : U₁ ^ 2 * U₂ * W₁ ^ 2 * Z₂ * (-(Z₂ + 1) * (Idz₁ + Idz₁c + Idz₂) +
        (1 - R) * ((c₀ + J) * (-Z₂ * U₁ ^ 2 * U₂ + U₁⁻¹ ^ 2 * U₂⁻¹) +
          (c₀ - J) * (-Z₂ * U₁⁻¹ ^ 2 * U₂⁻¹ + U₁ ^ 2 * U₂) - 2 * c₀ * (1 - Z₂))) =
      c₀ * ((Z₂ - 1) * W₁ ^ 2 * kmDarkPolyC1 R U₁ U₂ Z₂) -
        (1 - R) * J * W₁ ^ 2 * Z₂ * (U₁ - 1) * (U₁ + 1) * (Z₂ + 1) * (U₁ * U₂ - 1) ^ 2 := by
    calc _ = W₁ ^ 2 * (-(Z₂ + 1) * (U₁ * U₂ * Z₂ * (U₁ * (Idz₁ + Idz₁c)) +
          U₁ ^ 2 * (U₂ * Z₂ * Idz₂)) + (1 - R) * ((c₀ + J) * (-Z₂ * U₁ ^ 4 * U₂ ^ 2 * Z₂ +
            (U₁ ^ 2 * U₁⁻¹ ^ 2) * (U₂ * U₂⁻¹) * Z₂) +
          (c₀ - J) * (-Z₂ * (U₁ ^ 2 * U₁⁻¹ ^ 2) * (U₂ * U₂⁻¹) * Z₂ + U₁ ^ 4 * U₂ ^ 2 * Z₂) -
          2 * c₀ * U₁ ^ 2 * U₂ * Z₂ * (1 - Z₂))) := by ring
      _ = _ := by rw [hId_sum, hId_2, hu1i, hu2i]; simp only [kmDarkPolyC1]; ring
  have hp100 : U₁ ^ 2 * U₂ * W₁ ^ 2 * Z₂ * ((Z₂ + 1) * (Idz₁ + Idz₁c - Idz₂) +
        (1 - R) * ((c₀ + J) * (U₁ ^ 2 * U₂⁻¹ - Z₂ * U₂ * U₁⁻¹ ^ 2) +
          (c₀ - J) * (U₂ * U₁⁻¹ ^ 2 - Z₂ * U₁ ^ 2 * U₂⁻¹) - 2 * c₀ * (1 - Z₂))) =
      c₀ * ((Z₂ - 1) * W₁ ^ 2 * kmDarkPolyC2 R U₁ U₂ Z₂) +
        (1 - R) * J * W₁ ^ 2 * Z₂ * (U₁ - 1) * (U₁ + 1) * (Z₂ + 1) * (U₁ - U₂) ^ 2 := by
    calc _ = W₁ ^ 2 * ((Z₂ + 1) * (U₁ * U₂ * Z₂ * (U₁ * (Idz₁ + Idz₁c)) -
          U₁ ^ 2 * (U₂ * Z₂ * Idz₂)) + (1 - R) * ((c₀ + J) * (U₁ ^ 4 * (U₂ * U₂⁻¹) * Z₂ -
            Z₂ ^ 2 * U₂ ^ 2 * (U₁ ^ 2 * U₁⁻¹ ^ 2)) +
          (c₀ - J) * (U₂ ^ 2 * Z₂ * (U₁ ^ 2 * U₁⁻¹ ^ 2) - Z₂ ^ 2 * U₁ ^ 4 * (U₂ * U₂⁻¹)) -
          2 * c₀ * U₁ ^ 2 * U₂ * Z₂ * (1 - Z₂))) := by ring
      _ = _ := by rw [hId_sum, hId_2, hu1i, hu2i]; simp only [kmDarkPolyC2]; ring
  have hp010 : U₁ ^ 2 * U₂ * W₁ ^ 2 * Z₂ *
        ((W₁ * Z₂ + W₁⁻¹) * (Idz₁ - Idz₁c + Idz₂ + (1 - R) * J * (U₂ - U₂⁻¹)) +
          (1 - R) * c₀ * (U₂ - 1) ^ 2 * U₂⁻¹ * (W₁ * Z₂ - W₁⁻¹)) =
      c₀ * (U₁ ^ 2 * kmDarkPolyN12 R U₂ W₁ Z₂) := by
    calc _ = U₁ ^ 2 * ((W₁ ^ 2 * Z₂ + W₁ * W₁⁻¹) * (U₂ * Z₂ * (W₁ * (Idz₁ - Idz₁c)) +
          W₁ * (U₂ * Z₂ * Idz₂) + (1 - R) * J * W₁ * Z₂ * (U₂ ^ 2 - U₂ * U₂⁻¹)) +
        (1 - R) * c₀ * (U₂ - 1) ^ 2 * (U₂ * U₂⁻¹) * Z₂ * W₁ * (W₁ ^ 2 * Z₂ - W₁ * W₁⁻¹)) := by
          ring
      _ = _ := by rw [hId_diff, hId_2, hu2i, hw1i]; simp only [kmDarkPolyN12]; ring
  have hp001 : U₁ ^ 2 * U₂ * W₁ ^ 2 * Z₂ *
        (-(W₁ + W₁⁻¹ * Z₂) * (Idz₁ - Idz₁c - Idz₂ - (1 - R) * J * (U₂ - U₂⁻¹)) -
          (1 - R) * c₀ * (U₂ - 1) ^ 2 * U₂⁻¹ * (W₁ - W₁⁻¹ * Z₂)) =
      c₀ * (U₁ ^ 2 * kmDarkPolyN12c R U₂ W₁ Z₂) := by
    calc _ = U₁ ^ 2 * (-(W₁ ^ 2 + W₁ * W₁⁻¹ * Z₂) * (U₂ * Z₂ * (W₁ * (Idz₁ - Idz₁c)) -
          W₁ * (U₂ * Z₂ * Idz₂) - (1 - R) * J * W₁ * Z₂ * (U₂ ^ 2 - U₂ * U₂⁻¹)) -
        (1 - R) * c₀ * (U₂ - 1) ^ 2 * (U₂ * U₂⁻¹) * Z₂ * W₁ *
          (W₁ ^ 2 - W₁ * W₁⁻¹ * Z₂)) := by ring
      _ = _ := by rw [hId_diff, hId_2, hu2i, hw1i]; simp only [kmDarkPolyN12c]; ring
  have hpoly : U₁ ^ 2 * U₂ * W₁ ^ 2 * Z₂ *
        (a₁₁ * a₁₂ * a₁₂c * (-(Z₂ + 1) * (Idz₁ + Idz₁c + Idz₂) +
            (1 - R) * ((c₀ + J) * (-Z₂ * U₁ ^ 2 * U₂ + U₁⁻¹ ^ 2 * U₂⁻¹) +
              (c₀ - J) * (-Z₂ * U₁⁻¹ ^ 2 * U₂⁻¹ + U₁ ^ 2 * U₂) - 2 * c₀ * (1 - Z₂))) +
          a₁₁ * ((Z₂ + 1) * (Idz₁ + Idz₁c - Idz₂) +
            (1 - R) * ((c₀ + J) * (U₁ ^ 2 * U₂⁻¹ - Z₂ * U₂ * U₁⁻¹ ^ 2) +
              (c₀ - J) * (U₂ * U₁⁻¹ ^ 2 - Z₂ * U₁ ^ 2 * U₂⁻¹) - 2 * c₀ * (1 - Z₂))) +
          a₁₂ * ((W₁ * Z₂ + W₁⁻¹) * (Idz₁ - Idz₁c + Idz₂ + (1 - R) * J * (U₂ - U₂⁻¹)) +
            (1 - R) * c₀ * (U₂ - 1) ^ 2 * U₂⁻¹ * (W₁ * Z₂ - W₁⁻¹)) +
          a₁₂c * (-(W₁ + W₁⁻¹ * Z₂) * (Idz₁ - Idz₁c - Idz₂ - (1 - R) * J * (U₂ - U₂⁻¹)) -
            (1 - R) * c₀ * (U₂ - 1) ^ 2 * U₂⁻¹ * (W₁ - W₁⁻¹ * Z₂))) =
      c₀ * ((Z₂ - 1) * (W₁ ^ 2 * a₁₁ * (a₁₂ * a₁₂c * kmDarkPolyC1 R U₁ U₂ Z₂ +
          kmDarkPolyC2 R U₁ U₂ Z₂)) +
        U₁ ^ 2 * (a₁₂ * kmDarkPolyN12 R U₂ W₁ Z₂ + a₁₂c * kmDarkPolyN12c R U₂ W₁ Z₂)) +
      (-(1 - R) * J * W₁ ^ 2 * Z₂ * a₁₁ * (U₁ - 1) * (U₁ + 1) * (Z₂ + 1)) *
        (a₁₂ * a₁₂c * (U₁ * U₂ - 1) ^ 2 - (U₁ - U₂) ^ 2) := by
    calc _ = (a₁₁ * a₁₂ * a₁₂c) *
            (U₁ ^ 2 * U₂ * W₁ ^ 2 * Z₂ * (-(Z₂ + 1) * (Idz₁ + Idz₁c + Idz₂) +
              (1 - R) * ((c₀ + J) * (-Z₂ * U₁ ^ 2 * U₂ + U₁⁻¹ ^ 2 * U₂⁻¹) +
                (c₀ - J) * (-Z₂ * U₁⁻¹ ^ 2 * U₂⁻¹ + U₁ ^ 2 * U₂) - 2 * c₀ * (1 - Z₂)))) +
          a₁₁ * (U₁ ^ 2 * U₂ * W₁ ^ 2 * Z₂ * ((Z₂ + 1) * (Idz₁ + Idz₁c - Idz₂) +
              (1 - R) * ((c₀ + J) * (U₁ ^ 2 * U₂⁻¹ - Z₂ * U₂ * U₁⁻¹ ^ 2) +
                (c₀ - J) * (U₂ * U₁⁻¹ ^ 2 - Z₂ * U₁ ^ 2 * U₂⁻¹) - 2 * c₀ * (1 - Z₂)))) +
          a₁₂ * (U₁ ^ 2 * U₂ * W₁ ^ 2 * Z₂ *
              ((W₁ * Z₂ + W₁⁻¹) * (Idz₁ - Idz₁c + Idz₂ + (1 - R) * J * (U₂ - U₂⁻¹)) +
                (1 - R) * c₀ * (U₂ - 1) ^ 2 * U₂⁻¹ * (W₁ * Z₂ - W₁⁻¹))) +
          a₁₂c * (U₁ ^ 2 * U₂ * W₁ ^ 2 * Z₂ *
              (-(W₁ + W₁⁻¹ * Z₂) * (Idz₁ - Idz₁c - Idz₂ - (1 - R) * J * (U₂ - U₂⁻¹)) -
                (1 - R) * c₀ * (U₂ - 1) ^ 2 * U₂⁻¹ * (W₁ - W₁⁻¹ * Z₂))) := by ring
      _ = _ := by rw [hp111, hp100, hp010, hp001]; ring
  rw [hpoly]
  linear_combination c₀ * hM₁ +
    (-(1 - R) * J * W₁ ^ 2 * Z₂ * a₁₁ * (U₁ - 1) * (U₁ + 1) * (Z₂ + 1)) * ha12p

private lemma kmDark_H1_hc34 {R U₁ U₂ W₁ Z₂ a₁₁ a₁₂ a₁₂c X₁ Y₁ X₂ c₀ J : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (hD₁ : R * (U₁ + W₁) * (U₁ * W₁ + 1) - W₁ * (U₁ - 1) ^ 2 = 0)
    (hK₁₁ : R * U₁ ^ 4 * W₁ ^ 2 * a₁₁ - R * U₁ ^ 2 * W₁ ^ 4 -
      2 * R * U₁ ^ 2 * W₁ ^ 2 * a₁₁ + 2 * R * U₁ ^ 2 * W₁ ^ 2 - R * U₁ ^ 2 +
      R * W₁ ^ 2 * a₁₁ - U₁ ^ 4 * W₁ ^ 2 * a₁₁ + 2 * U₁ ^ 2 * W₁ ^ 2 * a₁₁ - W₁ ^ 2 * a₁₁ = 0)
    (hL₁₂ : kmDarkPolyL12 R U₁ U₂ W₁ Z₂ a₁₂ = 0)
    (hL₁₂c : kmDarkPolyL12c R U₁ U₂ W₁ Z₂ a₁₂c = 0)
    (hM₁ : (Z₂ - 1) * (W₁ ^ 2 * a₁₁ * (a₁₂ * a₁₂c * kmDarkPolyC1 R U₁ U₂ Z₂ +
          kmDarkPolyC2 R U₁ U₂ Z₂)) +
        U₁ ^ 2 * (a₁₂ * kmDarkPolyN12 R U₂ W₁ Z₂ + a₁₂c * kmDarkPolyN12c R U₂ W₁ Z₂) = 0)
    (ha12p : a₁₂ * a₁₂c * (U₁ * U₂ - 1) ^ 2 - (U₁ - U₂) ^ 2 = 0)
    (hS₁₂ : (U₁ - 1) * (U₂ - 1) * (a₁₂ * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1) +
      (U₁ - U₂) * (W₁ - Z₂)) = 0)
    (hS₁₂c : (U₁ - 1) * (U₂ - 1) * (a₁₂c * (U₁ * U₂ - 1) * (W₁ - Z₂) +
      (U₁ - U₂) * (W₁ * Z₂ - 1)) = 0)
    (hxxy : a₁₁ * ((W₁ + 1) * (-(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀) +
      (1 - R) * ((c₀ + J) * (-W₁ * U₁⁻¹ + U₁) + (c₀ - J) * (-W₁ * U₁ + U₁⁻¹) -
        2 * c₀ * (1 - W₁))) = 0)
    (hxyy : a₁₁ * ((W₁⁻¹ + 1) * (-(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀) +
      (1 - R) * ((c₀ + J) * (-W₁⁻¹ * U₁⁻¹ + U₁) + (c₀ - J) * (-W₁⁻¹ * U₁ + U₁⁻¹) -
        2 * c₀ * (1 - W₁⁻¹))) = 0)
    (hZ₂_vanish : (Z₂ + 1) * (-R * (Z₂ - Z₂⁻¹) * c₀ - (1 - R) * (U₂ - U₂⁻¹) * J) +
      (1 - R) * ((c₀ + J) * (Z₂ * U₂ - U₂⁻¹) + (c₀ - J) * (Z₂ * U₂⁻¹ - U₂) -
        2 * c₀ * (Z₂ - 1)) = 0) :
    let Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
    let Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
    let Idz₂ := -R * (Z₂ - Z₂⁻¹) * c₀ - (1 - R) * (U₂ - U₂⁻¹) * J
    let f₁ := X₁ + Y₁ + X₂
    let f₂ := a₁₁ * X₁ * Y₁ + a₁₂ * X₁ * X₂ + a₁₂c * Y₁ * X₂
    let f₃ := a₁₁ * a₁₂ * a₁₂c * X₁ * Y₁ * X₂
    let g₁ := -W₁ * X₁ - W₁⁻¹ * Y₁ - Z₂ * X₂
    let g₂ := a₁₁ * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * X₁ * X₂ + a₁₂c * W₁⁻¹ * Z₂ * Y₁ * X₂
    let g₃ := -a₁₁ * a₁₂ * a₁₂c * Z₂ * X₁ * Y₁ * X₂
    let fp₁ := U₁ * X₁ + U₁ * Y₁ + U₂ * X₂
    let fp₂ := a₁₁ * U₁ ^ 2 * X₁ * Y₁ + a₁₂ * U₁ * U₂ * X₁ * X₂ + a₁₂c * U₁ * U₂ * Y₁ * X₂
    let fp₃ := a₁₁ * a₁₂ * a₁₂c * U₁ ^ 2 * U₂ * X₁ * Y₁ * X₂
    let fm₁ := U₁⁻¹ * X₁ + U₁⁻¹ * Y₁ + U₂⁻¹ * X₂
    let fm₂ := a₁₁ * U₁⁻¹ ^ 2 * X₁ * Y₁ + a₁₂ * U₁⁻¹ * U₂⁻¹ * X₁ * X₂ + a₁₂c * U₁⁻¹ * U₂⁻¹ * Y₁ * X₂
    let fm₃ := a₁₁ * a₁₂ * a₁₂c * U₁⁻¹ ^ 2 * U₂⁻¹ * X₁ * Y₁ * X₂
    let gp₁ := -W₁ * U₁ * X₁ - W₁⁻¹ * U₁ * Y₁ - Z₂ * U₂ * X₂
    let gp₂ := a₁₁ * U₁ ^ 2 * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * U₁ * U₂ * X₁ * X₂ +
      a₁₂c * W₁⁻¹ * Z₂ * U₁ * U₂ * Y₁ * X₂
    let gp₃ := -a₁₁ * a₁₂ * a₁₂c * Z₂ * U₁ ^ 2 * U₂ * X₁ * Y₁ * X₂
    let gm₁ := -W₁ * U₁⁻¹ * X₁ - W₁⁻¹ * U₁⁻¹ * Y₁ - Z₂ * U₂⁻¹ * X₂
    let gm₂ := a₁₁ * U₁⁻¹ ^ 2 * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * U₁⁻¹ * U₂⁻¹ * X₁ * X₂ +
      a₁₂c * W₁⁻¹ * Z₂ * U₁⁻¹ * U₂⁻¹ * Y₁ * X₂
    let gm₃ := -a₁₁ * a₁₂ * a₁₂c * Z₂ * U₁⁻¹ ^ 2 * U₂⁻¹ * X₁ * Y₁ * X₂
    let dg₁ := -W₁ * Idz₁ * X₁ - W₁⁻¹ * Idz₁c * Y₁ - Z₂ * Idz₂ * X₂
    let dg₂ := a₁₁ * (Idz₁ + Idz₁c) * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * (Idz₁ + Idz₂) * X₁ * X₂ +
      a₁₂c * W₁⁻¹ * Z₂ * (Idz₁c + Idz₂) * Y₁ * X₂
    let dg₃ := -a₁₁ * a₁₂ * a₁₂c * Z₂ * (Idz₁ + Idz₁c + Idz₂) * X₁ * Y₁ * X₂
    let df₁ := Idz₁ * X₁ + Idz₁c * Y₁ + Idz₂ * X₂
    let df₂ := a₁₁ * (Idz₁ + Idz₁c) * X₁ * Y₁ + a₁₂ * (Idz₁ + Idz₂) * X₁ * X₂ +
      a₁₂c * (Idz₁c + Idz₂) * Y₁ * X₂
    let df₃ := a₁₁ * a₁₂ * a₁₂c * (Idz₁ + Idz₁c + Idz₂) * X₁ * Y₁ * X₂
    (dg₃ + dg₂ * f₁ + dg₁ * f₂ - df₃ - df₂ * g₁ - df₁ * g₂ +
      (1 - R) * ((c₀ + J) * (gp₃ + gp₁ * fm₂ + gp₂ * fm₁ + fm₃) +
        (c₀ - J) * (gm₃ + gm₁ * fp₂ + gm₂ * fp₁ + fp₃) -
        2 * c₀ * (g₃ + g₁ * f₂ + g₂ * f₁ + f₃)) = 0) ∧
    (dg₃ * f₁ + dg₂ * f₂ + dg₁ * f₃ - df₃ * g₁ - df₂ * g₂ - df₁ * g₃ +
      (1 - R) * ((c₀ + J) * (gp₁ * fm₃ + gp₂ * fm₂ + gp₃ * fm₁) +
        (c₀ - J) * (gm₁ * fp₃ + gm₂ * fp₂ + gm₃ * fp₁) -
        2 * c₀ * (g₁ * f₃ + g₂ * f₂ + g₃ * f₁)) = 0) := by
  dsimp only
  dsimp only [kmDarkPolyL12] at hL₁₂
  dsimp only [kmDarkPolyL12c] at hL₁₂c
  set Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
  set Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
  set Idz₂ := -R * (Z₂ - Z₂⁻¹) * c₀ - (1 - R) * (U₂ - U₂⁻¹) * J
  constructor
  · set c₃_xxy := a₁₁ * ((W₁ + 1) * Idz₁c + (1 - R) * ((c₀ + J) * (-W₁ * U₁⁻¹ + U₁) +
      (c₀ - J) * (-W₁ * U₁ + U₁⁻¹) - 2 * c₀ * (1 - W₁)))
    set c₃_xyy := a₁₁ * ((W₁⁻¹ + 1) * Idz₁ + (1 - R) * ((c₀ + J) * (-W₁⁻¹ * U₁⁻¹ + U₁) +
      (c₀ - J) * (-W₁⁻¹ * U₁ + U₁⁻¹) - 2 * c₀ * (1 - W₁⁻¹)))
    set c₃_Z₂ := (Z₂ + 1) * Idz₂ + (1 - R) * ((c₀ + J) * (Z₂ * U₂ - U₂⁻¹) +
      (c₀ - J) * (Z₂ * U₂⁻¹ - U₂) - 2 * c₀ * (Z₂ - 1))
    set c₃_xzz := a₁₂ * Z₂ * ((W₁ + 1) * Idz₁ + (1 - R) * ((c₀ + J) * (W₁ * U₁ - U₁⁻¹) +
      (c₀ - J) * (W₁ * U₁⁻¹ - U₁) - 2 * c₀ * (W₁ - 1)))
    set c₃_yzz := a₁₂c * Z₂ * ((W₁⁻¹ + 1) * Idz₁c + (1 - R) * ((c₀ + J) * (W₁⁻¹ * U₁ - U₁⁻¹) +
      (c₀ - J) * (W₁⁻¹ * U₁⁻¹ - U₁) - 2 * c₀ * (W₁⁻¹ - 1)))
    set c₃_xxz := a₁₂ * W₁ * c₃_Z₂
    set c₃_yyz := a₁₂c * W₁⁻¹ * c₃_Z₂
    set c₃_xyz := a₁₁ * a₁₂ * a₁₂c * (-(Z₂ + 1) * (Idz₁ + Idz₁c + Idz₂) +
        (1 - R) * ((c₀ + J) * (-Z₂ * U₁ ^ 2 * U₂ + U₁⁻¹ ^ 2 * U₂⁻¹) +
          (c₀ - J) * (-Z₂ * U₁⁻¹ ^ 2 * U₂⁻¹ + U₁ ^ 2 * U₂) - 2 * c₀ * (1 - Z₂))) +
      a₁₁ * ((Z₂ + 1) * (Idz₁ + Idz₁c - Idz₂) +
        (1 - R) * ((c₀ + J) * (U₁ ^ 2 * U₂⁻¹ - Z₂ * U₂ * U₁⁻¹ ^ 2) +
          (c₀ - J) * (U₂ * U₁⁻¹ ^ 2 - Z₂ * U₁ ^ 2 * U₂⁻¹) - 2 * c₀ * (1 - Z₂))) +
      a₁₂ * ((W₁ * Z₂ + W₁⁻¹) * (Idz₁ - Idz₁c + Idz₂ + (1 - R) * J * (U₂ - U₂⁻¹)) +
        (1 - R) * c₀ * (U₂ - 1) ^ 2 * U₂⁻¹ * (W₁ * Z₂ - W₁⁻¹)) +
      a₁₂c * (-(W₁ + W₁⁻¹ * Z₂) * (Idz₁ - Idz₁c - Idz₂ - (1 - R) * J * (U₂ - U₂⁻¹)) -
        (1 - R) * c₀ * (U₂ - 1) ^ 2 * U₂⁻¹ * (W₁ - W₁⁻¹ * Z₂))
    have hsplit : -a₁₁ * a₁₂ * a₁₂c * Z₂ * (Idz₁ + Idz₁c + Idz₂) * X₁ * Y₁ * X₂ +
          (a₁₁ * (Idz₁ + Idz₁c) * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * (Idz₁ + Idz₂) * X₁ * X₂ +
            a₁₂c * W₁⁻¹ * Z₂ * (Idz₁c + Idz₂) * Y₁ * X₂) * (X₁ + Y₁ + X₂) +
          (-W₁ * Idz₁ * X₁ - W₁⁻¹ * Idz₁c * Y₁ - Z₂ * Idz₂ * X₂) *
            (a₁₁ * X₁ * Y₁ + a₁₂ * X₁ * X₂ + a₁₂c * Y₁ * X₂) -
          a₁₁ * a₁₂ * a₁₂c * (Idz₁ + Idz₁c + Idz₂) * X₁ * Y₁ * X₂ -
          (a₁₁ * (Idz₁ + Idz₁c) * X₁ * Y₁ + a₁₂ * (Idz₁ + Idz₂) * X₁ * X₂ +
            a₁₂c * (Idz₁c + Idz₂) * Y₁ * X₂) * (-W₁ * X₁ - W₁⁻¹ * Y₁ - Z₂ * X₂) -
          (Idz₁ * X₁ + Idz₁c * Y₁ + Idz₂ * X₂) *
            (a₁₁ * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * X₁ * X₂ + a₁₂c * W₁⁻¹ * Z₂ * Y₁ * X₂) +
          (1 - R) * ((c₀ + J) * (-a₁₁ * a₁₂ * a₁₂c * Z₂ * U₁ ^ 2 * U₂ * X₁ * Y₁ * X₂ +
              (-W₁ * U₁ * X₁ - W₁⁻¹ * U₁ * Y₁ - Z₂ * U₂ * X₂) *
                (a₁₁ * U₁⁻¹ ^ 2 * X₁ * Y₁ + a₁₂ * U₁⁻¹ * U₂⁻¹ * X₁ * X₂ +
                  a₁₂c * U₁⁻¹ * U₂⁻¹ * Y₁ * X₂) +
              (a₁₁ * U₁ ^ 2 * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * U₁ * U₂ * X₁ * X₂ +
                a₁₂c * W₁⁻¹ * Z₂ * U₁ * U₂ * Y₁ * X₂) * (U₁⁻¹ * X₁ + U₁⁻¹ * Y₁ + U₂⁻¹ * X₂) +
              a₁₁ * a₁₂ * a₁₂c * U₁⁻¹ ^ 2 * U₂⁻¹ * X₁ * Y₁ * X₂) +
            (c₀ - J) * (-a₁₁ * a₁₂ * a₁₂c * Z₂ * U₁⁻¹ ^ 2 * U₂⁻¹ * X₁ * Y₁ * X₂ +
              (-W₁ * U₁⁻¹ * X₁ - W₁⁻¹ * U₁⁻¹ * Y₁ - Z₂ * U₂⁻¹ * X₂) *
                (a₁₁ * U₁ ^ 2 * X₁ * Y₁ + a₁₂ * U₁ * U₂ * X₁ * X₂ + a₁₂c * U₁ * U₂ * Y₁ * X₂) +
              (a₁₁ * U₁⁻¹ ^ 2 * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * U₁⁻¹ * U₂⁻¹ * X₁ * X₂ +
                a₁₂c * W₁⁻¹ * Z₂ * U₁⁻¹ * U₂⁻¹ * Y₁ * X₂) * (U₁ * X₁ + U₁ * Y₁ + U₂ * X₂) +
              a₁₁ * a₁₂ * a₁₂c * U₁ ^ 2 * U₂ * X₁ * Y₁ * X₂) -
            2 * c₀ * (-a₁₁ * a₁₂ * a₁₂c * Z₂ * X₁ * Y₁ * X₂ +
              (-W₁ * X₁ - W₁⁻¹ * Y₁ - Z₂ * X₂) * (a₁₁ * X₁ * Y₁ + a₁₂ * X₁ * X₂ + a₁₂c * Y₁ * X₂) +
              (a₁₁ * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * X₁ * X₂ + a₁₂c * W₁⁻¹ * Z₂ * Y₁ * X₂) *
                (X₁ + Y₁ + X₂) +
              a₁₁ * a₁₂ * a₁₂c * X₁ * Y₁ * X₂)) =
        c₃_xxy * (X₁ ^ 2 * Y₁) + c₃_xyy * (X₁ * Y₁ ^ 2) + c₃_xzz * (X₁ * X₂ ^ 2) +
          c₃_yzz * (Y₁ * X₂ ^ 2) + c₃_xxz * (X₁ ^ 2 * X₂) + c₃_yyz * (Y₁ ^ 2 * X₂) +
          c₃_xyz * (X₁ * Y₁ * X₂) := by
      dsimp only [c₃_xxy, c₃_xyy, c₃_Z₂, c₃_xzz, c₃_yzz, c₃_xxz, c₃_yyz, c₃_xyz, Idz₁, Idz₁c, Idz₂]
      field_simp [hU₁, hU₂, hW₁, hZ₂]; ring
    have hxzz : c₃_xzz = 0 := by
      dsimp only [c₃_xzz, Idz₁]; field_simp [hU₁, hW₁]
      linear_combination (-c₀ * a₁₂ * Z₂ * (W₁ - 1)) * hD₁
    have hyzz : c₃_yzz = 0 := by
      dsimp only [c₃_yzz, Idz₁c]; field_simp [hU₁, hW₁]
      linear_combination (c₀ * a₁₂c * Z₂ * (W₁ - 1)) * hD₁
    have hxxz : c₃_xxz = 0 := by dsimp only [c₃_xxz]; rw [hZ₂_vanish, mul_zero]
    have hyyz : c₃_yyz = 0 := by dsimp only [c₃_yyz]; rw [hZ₂_vanish, mul_zero]
    have hxyz : c₃_xyz = 0 := kmDark_H1_c3_xyz hU₁ hU₂ hW₁ hZ₂ hM₁ ha12p
    rw [hsplit, hxxy, hxyy, hxzz, hyzz, hxxz, hyyz, hxyz]; ring
  · set c₄_xyzz := a₁₂ * a₁₂c * Z₂ * (W₁ - W₁⁻¹) * (Idz₁ - Idz₁c) +
      a₁₁ * a₁₂ * a₁₂c * Z₂ * (1 - R) *
        ((c₀ + J) * (-(U₁ ^ 2 + U₁⁻¹ ^ 2)) + (c₀ - J) * (-(U₁ ^ 2 + U₁⁻¹ ^ 2)) + 4 * c₀)
    set c₄_xyyz := a₁₁ * a₁₂c * (a₁₂ * (W₁⁻¹ - Z₂) * (Idz₁ + Idz₂) +
      (1 - W₁⁻¹ * Z₂) * (Idz₁ - Idz₂) +
      (1 - R) * ((c₀ + J) * (-a₁₂ * Z₂ * U₁ * U₂ - a₁₂ * W₁⁻¹ * U₁⁻¹ * U₂⁻¹ +
            U₁ * U₂⁻¹ + W₁⁻¹ * Z₂ * U₁⁻¹ * U₂) +
        (c₀ - J) * (-a₁₂ * Z₂ * U₁⁻¹ * U₂⁻¹ - a₁₂ * W₁⁻¹ * U₁ * U₂ +
            U₁⁻¹ * U₂ + W₁⁻¹ * Z₂ * U₁ * U₂⁻¹) -
        2 * c₀ * (-a₁₂ * W₁⁻¹ - a₁₂ * Z₂ + 1 + W₁⁻¹ * Z₂)))
    set c₄_xxyz := a₁₁ * a₁₂ * (a₁₂c * (W₁ - Z₂) * (Idz₁c + Idz₂) +
      (1 - W₁ * Z₂) * (Idz₁c - Idz₂) +
      (1 - R) * ((c₀ + J) * (-a₁₂c * Z₂ * U₁ * U₂ - a₁₂c * W₁ * U₁⁻¹ * U₂⁻¹ +
            U₁ * U₂⁻¹ + W₁ * Z₂ * U₁⁻¹ * U₂) +
        (c₀ - J) * (-a₁₂c * Z₂ * U₁⁻¹ * U₂⁻¹ - a₁₂c * W₁ * U₁ * U₂ +
            U₁⁻¹ * U₂ + W₁ * Z₂ * U₁ * U₂⁻¹) -
        2 * c₀ * (-a₁₂c * W₁ - a₁₂c * Z₂ + 1 + W₁ * Z₂)))
    have hsplit : (-a₁₁ * a₁₂ * a₁₂c * Z₂ * (Idz₁ + Idz₁c + Idz₂) * X₁ * Y₁ * X₂) * (X₁ + Y₁ + X₂) +
          (a₁₁ * (Idz₁ + Idz₁c) * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * (Idz₁ + Idz₂) * X₁ * X₂ +
            a₁₂c * W₁⁻¹ * Z₂ * (Idz₁c + Idz₂) * Y₁ * X₂) *
            (a₁₁ * X₁ * Y₁ + a₁₂ * X₁ * X₂ + a₁₂c * Y₁ * X₂) +
          (-W₁ * Idz₁ * X₁ - W₁⁻¹ * Idz₁c * Y₁ - Z₂ * Idz₂ * X₂) *
            (a₁₁ * a₁₂ * a₁₂c * X₁ * Y₁ * X₂) -
          (a₁₁ * a₁₂ * a₁₂c * (Idz₁ + Idz₁c + Idz₂) * X₁ * Y₁ * X₂) *
            (-W₁ * X₁ - W₁⁻¹ * Y₁ - Z₂ * X₂) -
          (a₁₁ * (Idz₁ + Idz₁c) * X₁ * Y₁ + a₁₂ * (Idz₁ + Idz₂) * X₁ * X₂ +
            a₁₂c * (Idz₁c + Idz₂) * Y₁ * X₂) *
            (a₁₁ * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * X₁ * X₂ + a₁₂c * W₁⁻¹ * Z₂ * Y₁ * X₂) -
          (Idz₁ * X₁ + Idz₁c * Y₁ + Idz₂ * X₂) * (-a₁₁ * a₁₂ * a₁₂c * Z₂ * X₁ * Y₁ * X₂) +
          (1 - R) * ((c₀ + J) * ((-W₁ * U₁ * X₁ - W₁⁻¹ * U₁ * Y₁ - Z₂ * U₂ * X₂) *
                (a₁₁ * a₁₂ * a₁₂c * U₁⁻¹ ^ 2 * U₂⁻¹ * X₁ * Y₁ * X₂) +
              (a₁₁ * U₁ ^ 2 * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * U₁ * U₂ * X₁ * X₂ +
                a₁₂c * W₁⁻¹ * Z₂ * U₁ * U₂ * Y₁ * X₂) *
                (a₁₁ * U₁⁻¹ ^ 2 * X₁ * Y₁ + a₁₂ * U₁⁻¹ * U₂⁻¹ * X₁ * X₂ +
                  a₁₂c * U₁⁻¹ * U₂⁻¹ * Y₁ * X₂) +
              (-a₁₁ * a₁₂ * a₁₂c * Z₂ * U₁ ^ 2 * U₂ * X₁ * Y₁ * X₂) *
                (U₁⁻¹ * X₁ + U₁⁻¹ * Y₁ + U₂⁻¹ * X₂)) +
            (c₀ - J) * ((-W₁ * U₁⁻¹ * X₁ - W₁⁻¹ * U₁⁻¹ * Y₁ - Z₂ * U₂⁻¹ * X₂) *
                (a₁₁ * a₁₂ * a₁₂c * U₁ ^ 2 * U₂ * X₁ * Y₁ * X₂) +
              (a₁₁ * U₁⁻¹ ^ 2 * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * U₁⁻¹ * U₂⁻¹ * X₁ * X₂ +
                a₁₂c * W₁⁻¹ * Z₂ * U₁⁻¹ * U₂⁻¹ * Y₁ * X₂) *
                (a₁₁ * U₁ ^ 2 * X₁ * Y₁ + a₁₂ * U₁ * U₂ * X₁ * X₂ + a₁₂c * U₁ * U₂ * Y₁ * X₂) +
              (-a₁₁ * a₁₂ * a₁₂c * Z₂ * U₁⁻¹ ^ 2 * U₂⁻¹ * X₁ * Y₁ * X₂) *
                (U₁ * X₁ + U₁ * Y₁ + U₂ * X₂)) -
            2 * c₀ * ((-W₁ * X₁ - W₁⁻¹ * Y₁ - Z₂ * X₂) * (a₁₁ * a₁₂ * a₁₂c * X₁ * Y₁ * X₂) +
              (a₁₁ * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * X₁ * X₂ + a₁₂c * W₁⁻¹ * Z₂ * Y₁ * X₂) *
                (a₁₁ * X₁ * Y₁ + a₁₂ * X₁ * X₂ + a₁₂c * Y₁ * X₂) +
              (-a₁₁ * a₁₂ * a₁₂c * Z₂ * X₁ * Y₁ * X₂) * (X₁ + Y₁ + X₂))) =
        c₄_xyzz * (X₁ * Y₁ * X₂ ^ 2) + c₄_xyyz * (X₁ * Y₁ ^ 2 * X₂) +
          c₄_xxyz * (X₁ ^ 2 * Y₁ * X₂) := by
      dsimp only [c₄_xyzz, c₄_xyyz, c₄_xxyz, Idz₁, Idz₁c, Idz₂]
      field_simp [hU₁, hU₂, hW₁, hZ₂]; ring
    have hxyzz : c₄_xyzz = 0 := by
      dsimp only [c₄_xyzz, Idz₁, Idz₁c]; field_simp [hU₁, hW₁]
      linear_combination (2 * c₀ * Z₂ * a₁₂ * a₁₂c) * hK₁₁
    have hxyyz : c₄_xyyz = 0 := by
      dsimp only [c₄_xyyz, Idz₁, Idz₂]; field_simp [hU₁, hU₂, hW₁, hZ₂]
      linear_combination (a₁₁ * a₁₂c * c₀) * hL₁₂ + (-a₁₁ * a₁₂c * (1 - R) * J * W₁ * Z₂) * hS₁₂
    have hxxyz : c₄_xxyz = 0 := by
      dsimp only [c₄_xxyz, Idz₁c, Idz₂]; field_simp [hU₁, hU₂, hW₁, hZ₂]
      linear_combination (-a₁₁ * a₁₂ * c₀) * hL₁₂c + (a₁₁ * a₁₂ * (1 - R) * J * W₁ * Z₂) * hS₁₂c
    rw [hsplit, hxyzz, hxyyz, hxxyz]; ring

/-- Monomial decomposition establishing the vanishing of the symbolic `H₁` bilinear polynomial. -/
theorem kmDark_H1_decomp {R U₁ U₂ W₁ Z₂ a₁₁ a₁₂ a₁₂c X₁ Y₁ X₂ e c₀ J : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (hD₁ : R * (U₁ + W₁) * (U₁ * W₁ + 1) - W₁ * (U₁ - 1) ^ 2 = 0)
    (hD₂ : R * (U₂ + Z₂) * (U₂ * Z₂ + 1) - Z₂ * (U₂ - 1) ^ 2 = 0)
    (hK₁₁ : R * U₁ ^ 4 * W₁ ^ 2 * a₁₁ - R * U₁ ^ 2 * W₁ ^ 4 -
      2 * R * U₁ ^ 2 * W₁ ^ 2 * a₁₁ + 2 * R * U₁ ^ 2 * W₁ ^ 2 - R * U₁ ^ 2 +
      R * W₁ ^ 2 * a₁₁ - U₁ ^ 4 * W₁ ^ 2 * a₁₁ + 2 * U₁ ^ 2 * W₁ ^ 2 * a₁₁ - W₁ ^ 2 * a₁₁ = 0)
    (hL₁₂ : kmDarkPolyL12 R U₁ U₂ W₁ Z₂ a₁₂ = 0)
    (hL₁₂c : kmDarkPolyL12c R U₁ U₂ W₁ Z₂ a₁₂c = 0)
    (hM₁ : (Z₂ - 1) * (W₁ ^ 2 * a₁₁ * (a₁₂ * a₁₂c * kmDarkPolyC1 R U₁ U₂ Z₂ +
          kmDarkPolyC2 R U₁ U₂ Z₂)) +
        U₁ ^ 2 * (a₁₂ * kmDarkPolyN12 R U₂ W₁ Z₂ + a₁₂c * kmDarkPolyN12c R U₂ W₁ Z₂) = 0)
    (hW₁Z₂ : W₁ * Z₂ - 1 ≠ 0) (hW₁mZ₂ : W₁ - Z₂ ≠ 0)
    (ha₁₂ : a₁₂ * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1) = -(U₁ - U₂) * (W₁ - Z₂))
    (ha₁₂c : a₁₂c * (U₁ * U₂ - 1) * (W₁ - Z₂) = -(U₁ - U₂) * (W₁ * Z₂ - 1)) :
    let Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
    let Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
    let Idz₂ := -R * (Z₂ - Z₂⁻¹) * c₀ - (1 - R) * (U₂ - U₂⁻¹) * J
    kmDarkPolyDG W₁ Z₂ a₁₁ a₁₂ a₁₂c e Idz₁ Idz₁c Idz₂ X₁ Y₁ X₂ *
        kmDarkPolyF a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂ -
      kmDarkPolyDF a₁₁ a₁₂ a₁₂c e Idz₁ Idz₁c Idz₂ X₁ Y₁ X₂ *
        kmDarkPolyG W₁ Z₂ a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂ +
      (1 - R) * ((c₀ + J) * kmDarkPolyG W₁ Z₂ a₁₁ a₁₂ a₁₂c e (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) *
          kmDarkPolyF a₁₁ a₁₂ a₁₂c e (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) +
        (c₀ - J) * kmDarkPolyG W₁ Z₂ a₁₁ a₁₂ a₁₂c e (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) *
          kmDarkPolyF a₁₁ a₁₂ a₁₂c e (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) -
        2 * c₀ * kmDarkPolyG W₁ Z₂ a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂ *
          kmDarkPolyF a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂) = 0 := by
  dsimp only
  have hS₁₂ : (U₁ - 1) * (U₂ - 1) * (a₁₂ * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1) +
      (U₁ - U₂) * (W₁ - Z₂)) = 0 := by linear_combination (U₁ - 1) * (U₂ - 1) * ha₁₂
  have hS₁₂c : (U₁ - 1) * (U₂ - 1) * (a₁₂c * (U₁ * U₂ - 1) * (W₁ - Z₂) +
      (U₁ - U₂) * (W₁ * Z₂ - 1)) = 0 := by linear_combination (U₁ - 1) * (U₂ - 1) * ha₁₂c
  have ha12p : a₁₂ * a₁₂c * (U₁ * U₂ - 1) ^ 2 - (U₁ - U₂) ^ 2 = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero hW₁Z₂ hW₁mZ₂)
    rw [zero_mul]
    linear_combination (a₁₂ * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1)) * ha₁₂c +
      (-(U₁ - U₂) * (W₁ * Z₂ - 1)) * ha₁₂
  set Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
  set Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
  set Idz₂ := -R * (Z₂ - Z₂⁻¹) * c₀ - (1 - R) * (U₂ - U₂⁻¹) * J
  set f₁ := X₁ + Y₁ + X₂
  set f₂ := a₁₁ * X₁ * Y₁ + a₁₂ * X₁ * X₂ + a₁₂c * Y₁ * X₂
  set f₃ := a₁₁ * a₁₂ * a₁₂c * X₁ * Y₁ * X₂
  set g₁ := -W₁ * X₁ - W₁⁻¹ * Y₁ - Z₂ * X₂
  set g₂ := a₁₁ * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * X₁ * X₂ + a₁₂c * W₁⁻¹ * Z₂ * Y₁ * X₂
  set g₃ := -a₁₁ * a₁₂ * a₁₂c * Z₂ * X₁ * Y₁ * X₂
  set fp₁ := U₁ * X₁ + U₁ * Y₁ + U₂ * X₂
  set fp₂ := a₁₁ * U₁ ^ 2 * X₁ * Y₁ + a₁₂ * U₁ * U₂ * X₁ * X₂ + a₁₂c * U₁ * U₂ * Y₁ * X₂
  set fp₃ := a₁₁ * a₁₂ * a₁₂c * U₁ ^ 2 * U₂ * X₁ * Y₁ * X₂
  set fm₁ := U₁⁻¹ * X₁ + U₁⁻¹ * Y₁ + U₂⁻¹ * X₂
  set fm₂ := a₁₁ * U₁⁻¹ ^ 2 * X₁ * Y₁ + a₁₂ * U₁⁻¹ * U₂⁻¹ * X₁ * X₂ + a₁₂c * U₁⁻¹ * U₂⁻¹ * Y₁ * X₂
  set fm₃ := a₁₁ * a₁₂ * a₁₂c * U₁⁻¹ ^ 2 * U₂⁻¹ * X₁ * Y₁ * X₂
  set gp₁ := -W₁ * U₁ * X₁ - W₁⁻¹ * U₁ * Y₁ - Z₂ * U₂ * X₂
  set gp₂ := a₁₁ * U₁ ^ 2 * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * U₁ * U₂ * X₁ * X₂ +
    a₁₂c * W₁⁻¹ * Z₂ * U₁ * U₂ * Y₁ * X₂
  set gp₃ := -a₁₁ * a₁₂ * a₁₂c * Z₂ * U₁ ^ 2 * U₂ * X₁ * Y₁ * X₂
  set gm₁ := -W₁ * U₁⁻¹ * X₁ - W₁⁻¹ * U₁⁻¹ * Y₁ - Z₂ * U₂⁻¹ * X₂
  set gm₂ := a₁₁ * U₁⁻¹ ^ 2 * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * U₁⁻¹ * U₂⁻¹ * X₁ * X₂ +
    a₁₂c * W₁⁻¹ * Z₂ * U₁⁻¹ * U₂⁻¹ * Y₁ * X₂
  set gm₃ := -a₁₁ * a₁₂ * a₁₂c * Z₂ * U₁⁻¹ ^ 2 * U₂⁻¹ * X₁ * Y₁ * X₂
  set dg₁ := -W₁ * Idz₁ * X₁ - W₁⁻¹ * Idz₁c * Y₁ - Z₂ * Idz₂ * X₂
  set dg₂ := a₁₁ * (Idz₁ + Idz₁c) * X₁ * Y₁ + a₁₂ * W₁ * Z₂ * (Idz₁ + Idz₂) * X₁ * X₂ +
    a₁₂c * W₁⁻¹ * Z₂ * (Idz₁c + Idz₂) * Y₁ * X₂
  set dg₃ := -a₁₁ * a₁₂ * a₁₂c * Z₂ * (Idz₁ + Idz₁c + Idz₂) * X₁ * Y₁ * X₂
  set df₁ := Idz₁ * X₁ + Idz₁c * Y₁ + Idz₂ * X₂
  set df₂ := a₁₁ * (Idz₁ + Idz₁c) * X₁ * Y₁ + a₁₂ * (Idz₁ + Idz₂) * X₁ * X₂ +
    a₁₂c * (Idz₁c + Idz₂) * Y₁ * X₂
  set df₃ := a₁₁ * a₁₂ * a₁₂c * (Idz₁ + Idz₁c + Idz₂) * X₁ * Y₁ * X₂
  have hgroup : (e * dg₁ + e ^ 2 * dg₂ + e ^ 3 * dg₃) * (1 + e * f₁ + e ^ 2 * f₂ + e ^ 3 * f₃) -
        (e * df₁ + e ^ 2 * df₂ + e ^ 3 * df₃) * (1 + e * g₁ + e ^ 2 * g₂ + e ^ 3 * g₃) +
        (1 - R) * ((c₀ + J) * (1 + e * gp₁ + e ^ 2 * gp₂ + e ^ 3 * gp₃) *
            (1 + e * fm₁ + e ^ 2 * fm₂ + e ^ 3 * fm₃) +
          (c₀ - J) * (1 + e * gm₁ + e ^ 2 * gm₂ + e ^ 3 * gm₃) *
            (1 + e * fp₁ + e ^ 2 * fp₂ + e ^ 3 * fp₃) -
          2 * c₀ * (1 + e * g₁ + e ^ 2 * g₂ + e ^ 3 * g₃) *
            (1 + e * f₁ + e ^ 2 * f₂ + e ^ 3 * f₃)) =
      e * (dg₁ - df₁ + (1 - R) * ((c₀ + J) * (gp₁ + fm₁) + (c₀ - J) * (gm₁ + fp₁) -
        2 * c₀ * (g₁ + f₁))) +
      e ^ 2 * (dg₂ + dg₁ * f₁ - df₂ - df₁ * g₁ + (1 - R) * ((c₀ + J) * (gp₂ + gp₁ * fm₁ + fm₂) +
        (c₀ - J) * (gm₂ + gm₁ * fp₁ + fp₂) - 2 * c₀ * (g₂ + g₁ * f₁ + f₂))) +
      e ^ 3 * (dg₃ + dg₂ * f₁ + dg₁ * f₂ - df₃ - df₂ * g₁ - df₁ * g₂ +
        (1 - R) * ((c₀ + J) * (gp₃ + gp₁ * fm₂ + gp₂ * fm₁ + fm₃) +
          (c₀ - J) * (gm₃ + gm₁ * fp₂ + gm₂ * fp₁ + fp₃) -
          2 * c₀ * (g₃ + g₁ * f₂ + g₂ * f₁ + f₃))) +
      e ^ 4 * (dg₃ * f₁ + dg₂ * f₂ + dg₁ * f₃ - df₃ * g₁ - df₂ * g₂ - df₁ * g₃ +
        (1 - R) * ((c₀ + J) * (gp₁ * fm₃ + gp₂ * fm₂ + gp₃ * fm₁) +
          (c₀ - J) * (gm₁ * fp₃ + gm₂ * fp₂ + gm₃ * fp₁) -
          2 * c₀ * (g₁ * f₃ + g₂ * f₂ + g₃ * f₁))) +
      e ^ 5 * (dg₃ * f₂ + dg₂ * f₃ - df₃ * g₂ - df₂ * g₃ +
        (1 - R) * ((c₀ + J) * (gp₂ * fm₃ + gp₃ * fm₂) + (c₀ - J) * (gm₂ * fp₃ + gm₃ * fp₂) -
          2 * c₀ * (g₂ * f₃ + g₃ * f₂))) +
      e ^ 6 * (dg₃ * f₃ - df₃ * g₃ +
        (1 - R) * ((c₀ + J) * (gp₃ * fm₃) + (c₀ - J) * (gm₃ * fp₃) - 2 * c₀ * (g₃ * f₃))) := by ring
  have hLHS : kmDarkPolyDG W₁ Z₂ a₁₁ a₁₂ a₁₂c e Idz₁ Idz₁c Idz₂ X₁ Y₁ X₂ *
          kmDarkPolyF a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂ -
        kmDarkPolyDF a₁₁ a₁₂ a₁₂c e Idz₁ Idz₁c Idz₂ X₁ Y₁ X₂ *
          kmDarkPolyG W₁ Z₂ a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂ +
        (1 - R) * ((c₀ + J) * kmDarkPolyG W₁ Z₂ a₁₁ a₁₂ a₁₂c e (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) *
            kmDarkPolyF a₁₁ a₁₂ a₁₂c e (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) +
          (c₀ - J) * kmDarkPolyG W₁ Z₂ a₁₁ a₁₂ a₁₂c e (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) *
            kmDarkPolyF a₁₁ a₁₂ a₁₂c e (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) -
          2 * c₀ * kmDarkPolyG W₁ Z₂ a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂ *
            kmDarkPolyF a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂) =
      (e * dg₁ + e ^ 2 * dg₂ + e ^ 3 * dg₃) * (1 + e * f₁ + e ^ 2 * f₂ + e ^ 3 * f₃) -
        (e * df₁ + e ^ 2 * df₂ + e ^ 3 * df₃) * (1 + e * g₁ + e ^ 2 * g₂ + e ^ 3 * g₃) +
        (1 - R) * ((c₀ + J) * (1 + e * gp₁ + e ^ 2 * gp₂ + e ^ 3 * gp₃) *
            (1 + e * fm₁ + e ^ 2 * fm₂ + e ^ 3 * fm₃) +
          (c₀ - J) * (1 + e * gm₁ + e ^ 2 * gm₂ + e ^ 3 * gm₃) *
            (1 + e * fp₁ + e ^ 2 * fp₂ + e ^ 3 * fp₃) -
          2 * c₀ * (1 + e * g₁ + e ^ 2 * g₂ + e ^ 3 * g₃) *
            (1 + e * f₁ + e ^ 2 * f₂ + e ^ 3 * f₃)) := by
    simp only [kmDarkPolyDG, kmDarkPolyDF, kmDarkPolyG, kmDarkPolyF]
    dsimp only [f₁, f₂, f₃, g₁, g₂, g₃, fp₁, fp₂, fp₃, fm₁, fm₂, fm₃, gp₁, gp₂, gp₃, gm₁, gm₂, gm₃,
      dg₁, dg₂, dg₃, df₁, df₂, df₃]; ring
  rw [hLHS, hgroup]
  have hc₁ : dg₁ - df₁ + (1 - R) * ((c₀ + J) * (gp₁ + fm₁) + (c₀ - J) * (gm₁ + fp₁) -
      2 * c₀ * (g₁ + f₁)) = 0 := by
    dsimp only [dg₁, df₁, Idz₁, Idz₁c, Idz₂, gp₁, fm₁, gm₁, fp₁, g₁, f₁]
    field_simp [hU₁, hU₂, hW₁, hZ₂]
    linear_combination (c₀ * (W₁ - 1) * (X₁ * W₁ - Y₁) * U₂ * Z₂) * hD₁ +
      (c₀ * (Z₂ - 1) * X₂ * U₁ * W₁ ^ 2) * hD₂
  have hc₂ := kmDark_H1_hc2 (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (c₀ := c₀) (J := J)
    hU₁ hU₂ hW₁ hZ₂ hK₁₁ hL₁₂ hL₁₂c hS₁₂ hS₁₂c
  set c₃_xxy := a₁₁ * ((W₁ + 1) * Idz₁c + (1 - R) * ((c₀ + J) * (-W₁ * U₁⁻¹ + U₁) +
    (c₀ - J) * (-W₁ * U₁ + U₁⁻¹) - 2 * c₀ * (1 - W₁)))
  set c₃_xyy := a₁₁ * ((W₁⁻¹ + 1) * Idz₁ + (1 - R) * ((c₀ + J) * (-W₁⁻¹ * U₁⁻¹ + U₁) +
    (c₀ - J) * (-W₁⁻¹ * U₁ + U₁⁻¹) - 2 * c₀ * (1 - W₁⁻¹)))
  set c₃_Z₂ := (Z₂ + 1) * Idz₂ + (1 - R) * ((c₀ + J) * (Z₂ * U₂ - U₂⁻¹) +
    (c₀ - J) * (Z₂ * U₂⁻¹ - U₂) - 2 * c₀ * (Z₂ - 1))
  have hxxy : c₃_xxy = 0 := by
    dsimp only [c₃_xxy, Idz₁c]; field_simp [hU₁, hW₁]
    linear_combination (c₀ * a₁₁ * (W₁ - 1)) * hD₁
  have hxyy : c₃_xyy = 0 := by
    dsimp only [c₃_xyy, Idz₁]; field_simp [hU₁, hW₁]
    linear_combination (-c₀ * a₁₁ * (W₁ - 1)) * hD₁
  have hZ₂_vanish : c₃_Z₂ = 0 := by
    dsimp only [c₃_Z₂, Idz₂]; field_simp [hU₂, hZ₂]
    linear_combination (-c₀ * (Z₂ - 1)) * hD₂
  rcases kmDark_H1_hc34 (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (c₀ := c₀) (J := J)
    hU₁ hU₂ hW₁ hZ₂ hD₁ hK₁₁ hL₁₂ hL₁₂c hM₁ ha12p hS₁₂ hS₁₂c hxxy hxyy hZ₂_vanish with
    ⟨hc₃, hc₄⟩
  have hc₅ : dg₃ * f₂ + dg₂ * f₃ - df₃ * g₂ - df₂ * g₃ +
      (1 - R) * ((c₀ + J) * (gp₂ * fm₃ + gp₃ * fm₂) + (c₀ - J) * (gm₂ * fp₃ + gm₃ * fp₂) -
        2 * c₀ * (g₂ * f₃ + g₃ * f₂)) = 0 := by
    have hsplit : dg₃ * f₂ + dg₂ * f₃ - df₃ * g₂ - df₂ * g₃ +
          (1 - R) * ((c₀ + J) * (gp₂ * fm₃ + gp₃ * fm₂) + (c₀ - J) * (gm₂ * fp₃ + gm₃ * fp₂) -
            2 * c₀ * (g₂ * f₃ + g₃ * f₂)) =
        (-Z₂ * a₁₂ ^ 2 * a₁₂c * c₃_xxy) * (X₁ ^ 2 * Y₁ * X₂ ^ 2) +
          (-Z₂ * a₁₂ * a₁₂c ^ 2 * c₃_xyy) * (X₁ * Y₁ ^ 2 * X₂ ^ 2) +
          (-a₁₁ ^ 2 * a₁₂ * a₁₂c * c₃_Z₂) * (X₁ ^ 2 * Y₁ ^ 2 * X₂) := by
      dsimp only [c₃_xxy, c₃_xyy, c₃_Z₂, dg₂, dg₃, df₂, df₃, gp₂, gp₃, fm₂, fm₃, gm₂, gm₃, fp₂,
        fp₃, g₂, g₃, f₂, f₃]
      field_simp [hU₁, hU₂, hW₁, hZ₂]
      ring
    rw [hsplit, hxxy, hxyy, hZ₂_vanish]; ring
  have hc₆ : dg₃ * f₃ - df₃ * g₃ +
      (1 - R) * ((c₀ + J) * (gp₃ * fm₃) + (c₀ - J) * (gm₃ * fp₃) - 2 * c₀ * (g₃ * f₃)) = 0 := by
    dsimp only [dg₃, df₃, Idz₁, Idz₁c, Idz₂, gp₃, fm₃, gm₃, fp₃, g₃, f₃]
    field_simp [hU₁, hU₂, hZ₂]; ring
  dsimp only at hc₂ hc₃ hc₄
  rw [hc₁, hc₂, hc₃, hc₄, hc₅, hc₆]; ring

end Papers.arxiv_2606_05123

end
