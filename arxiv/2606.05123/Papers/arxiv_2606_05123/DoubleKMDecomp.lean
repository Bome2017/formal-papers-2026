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

public import Papers.arxiv_2606_05123.DoubleKMOrbits

/-!
# Algebraic Monomial Decompositions for the Double KM Breather (`Sec. 2.4`)

This module proves the symbolic fourth-order Hirota bilinear polynomial decompositions
(`doubleKM_H2_decomp`, `doubleKM_H1_decomp`) and their equal-wavenumber single-mode collapse
(`doubleKM_H2_self`, `doubleKM_H1_self`) for the double Kuznetsov–Ma breather of
`arXiv:2606.05123v1` (Section 2.4) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.doubleKM_H2_decomp`, `doubleKM_H1_decomp`: degree-by-degree
  monomial vanishing of the `H₂` and `H₁` bilinear polynomials for distinct KM modes.
* `Papers.arxiv_2606_05123.doubleKM_H2_self`, `doubleKM_H1_self`: single-mode collapse
  vanishing of the `H₂` and `H₁` bilinear polynomials at equal wavenumbers (`k₁ = k₂`).

## Source correspondence

* `paper.tex:766-818`: symbolic algebraic core of the bilinear verification in
  `Papers.arxiv_2606_05123.DoubleKMBilinear`.
-/

public section

namespace Papers.arxiv_2606_05123

/-! ### Degree-homogeneous polynomial blocks -/

private def dkmF1 (X₁ Y₁ X₂ Y₂ : ℂ) : ℂ := X₁ + Y₁ + X₂ + Y₂

private def dkmF2 (a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ : ℂ) : ℂ :=
  a₁₁ * X₁ * Y₁ + a₂₂ * X₂ * Y₂ + a₁₂ * (X₁ * X₂ + Y₁ * Y₂) + a₂₁ * (X₁ * Y₂ + Y₁ * X₂)

private def dkmF3 (a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ : ℂ) : ℂ :=
  a₁₁ * a₁₂ * a₂₁ * (X₁ * Y₁ * X₂ + X₁ * Y₁ * Y₂) +
    a₂₂ * a₁₂ * a₂₁ * (X₁ * X₂ * Y₂ + Y₁ * X₂ * Y₂)

private def dkmF4 (a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ : ℂ) : ℂ :=
  a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 * X₁ * Y₁ * X₂ * Y₂

private noncomputable def dkmG1 (W₁ W₂ X₁ Y₁ X₂ Y₂ : ℂ) : ℂ :=
  -(W₁ * X₁ + W₁⁻¹ * Y₁ + W₂ * X₂ + W₂⁻¹ * Y₂)

private noncomputable def dkmG2 (W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ : ℂ) : ℂ :=
  a₁₁ * X₁ * Y₁ + a₂₂ * X₂ * Y₂ +
    a₁₂ * (W₁ * W₂ * X₁ * X₂ + W₁⁻¹ * W₂⁻¹ * Y₁ * Y₂) +
    a₂₁ * (W₁ * W₂⁻¹ * X₁ * Y₂ + W₁⁻¹ * W₂ * Y₁ * X₂)

private noncomputable def dkmG3 (W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ : ℂ) : ℂ :=
  -(a₁₁ * a₁₂ * a₂₁ * (W₂ * X₁ * Y₁ * X₂ + W₂⁻¹ * X₁ * Y₁ * Y₂) +
    a₂₂ * a₁₂ * a₂₁ * (W₁ * X₁ * X₂ * Y₂ + W₁⁻¹ * Y₁ * X₂ * Y₂))

private noncomputable def dkmDG1 (W₁ W₂ d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ : ℂ) : ℂ :=
  -(W₁ * d₁ * X₁ + W₁⁻¹ * d₁c * Y₁ + W₂ * d₂ * X₂ + W₂⁻¹ * d₂c * Y₂)

private noncomputable def dkmDG2 (W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ : ℂ) : ℂ :=
  a₁₁ * (d₁ + d₁c) * X₁ * Y₁ + a₂₂ * (d₂ + d₂c) * X₂ * Y₂ +
    a₁₂ * (W₁ * W₂ * (d₁ + d₂) * X₁ * X₂ + W₁⁻¹ * W₂⁻¹ * (d₁c + d₂c) * Y₁ * Y₂) +
    a₂₁ * (W₁ * W₂⁻¹ * (d₁ + d₂c) * X₁ * Y₂ + W₁⁻¹ * W₂ * (d₁c + d₂) * Y₁ * X₂)

private noncomputable def dkmDG3 (W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ : ℂ) : ℂ :=
  -(a₁₁ * a₁₂ * a₂₁ * (W₂ * (d₁ + d₁c + d₂) * X₁ * Y₁ * X₂ +
      W₂⁻¹ * (d₁ + d₁c + d₂c) * X₁ * Y₁ * Y₂) +
    a₂₂ * a₁₂ * a₂₁ * (W₁ * (d₁ + d₂ + d₂c) * X₁ * X₂ * Y₂ +
      W₁⁻¹ * (d₁c + d₂ + d₂c) * Y₁ * X₂ * Y₂))

private def dkmDF1 (d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ : ℂ) : ℂ :=
  d₁ * X₁ + d₁c * Y₁ + d₂ * X₂ + d₂c * Y₂

private def dkmDF2 (a₁₁ a₂₂ a₁₂ a₂₁ d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ : ℂ) : ℂ :=
  a₁₁ * (d₁ + d₁c) * X₁ * Y₁ + a₂₂ * (d₂ + d₂c) * X₂ * Y₂ +
    a₁₂ * ((d₁ + d₂) * X₁ * X₂ + (d₁c + d₂c) * Y₁ * Y₂) +
    a₂₁ * ((d₁ + d₂c) * X₁ * Y₂ + (d₁c + d₂) * Y₁ * X₂)

private def dkmDF3 (a₁₁ a₂₂ a₁₂ a₂₁ d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ : ℂ) : ℂ :=
  a₁₁ * a₁₂ * a₂₁ * ((d₁ + d₁c + d₂) * X₁ * Y₁ * X₂ + (d₁ + d₁c + d₂c) * X₁ * Y₁ * Y₂) +
    a₂₂ * a₁₂ * a₂₁ * ((d₁ + d₂ + d₂c) * X₁ * X₂ * Y₂ + (d₁c + d₂ + d₂c) * Y₁ * X₂ * Y₂)

private def dkmD4 (a₁₁ a₂₂ a₁₂ a₂₁ d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ : ℂ) : ℂ :=
  a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 * (d₁ + d₁c + d₂ + d₂c) * X₁ * Y₁ * X₂ * Y₂

private lemma doubleKMPolyF_eq_graded (a₁₁ a₂₂ a₁₂ a₂₁ e X₁ Y₁ X₂ Y₂ : ℂ) :
    doubleKMPolyF a₁₁ a₂₂ a₁₂ a₂₁ e X₁ Y₁ X₂ Y₂ =
      1 + e * dkmF1 X₁ Y₁ X₂ Y₂ + e ^ 2 * dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
        e ^ 3 * dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
        e ^ 4 * dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ := by
  simp only [doubleKMPolyF_apply, dkmF1, dkmF2, dkmF3, dkmF4]

private lemma doubleKMPolyG_eq_graded (W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e X₁ Y₁ X₂ Y₂ : ℂ) :
    doubleKMPolyG W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e X₁ Y₁ X₂ Y₂ =
      1 + e * dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂ + e ^ 2 * dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
        e ^ 3 * dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
        e ^ 4 * dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ := by
  simp only [doubleKMPolyG_apply, dkmG1, dkmG2, dkmG3, dkmF4]; ring

private lemma doubleKMPolyDG_eq_graded
    (W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ : ℂ) :
    doubleKMPolyDG W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ =
      e * dkmDG1 W₁ W₂ d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ +
        e ^ 2 * dkmDG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ +
        e ^ 3 * dkmDG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ +
        e ^ 4 * dkmD4 a₁₁ a₂₂ a₁₂ a₂₁ d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ := by
  simp only [doubleKMPolyDG_apply, dkmDG1, dkmDG2, dkmDG3, dkmD4]; ring

private lemma doubleKMPolyDF_eq_graded
    (a₁₁ a₂₂ a₁₂ a₂₁ e d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ : ℂ) :
    doubleKMPolyDF a₁₁ a₂₂ a₁₂ a₂₁ e d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ =
      e * dkmDF1 d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ +
        e ^ 2 * dkmDF2 a₁₁ a₂₂ a₁₂ a₂₁ d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ +
        e ^ 3 * dkmDF3 a₁₁ a₂₂ a₁₂ a₂₁ d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ +
        e ^ 4 * dkmD4 a₁₁ a₂₂ a₁₂ a₂₁ d₁ d₁c d₂ d₂c X₁ Y₁ X₂ Y₂ := by
  simp only [doubleKMPolyDF_apply, dkmDF1, dkmDF2, dkmDF3, dkmD4]

/-! ### Degree-by-degree lemmas for `H₂` -/

private lemma doubleKM_H2_hc1 {R U₁ U₂ W₁ W₂ X₁ Y₁ X₂ Y₂ : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0) :
    2 * dkmF1 X₁ Y₁ X₂ Y₂ - R * (dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂ + dkmG1 W₁ W₂ Y₁ X₁ Y₂ X₂) -
      (1 - R) * (dkmF1 (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
        dkmF1 (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)) = 0 := by
  simp only [dkmF1, dkmG1, doubleKM_D_apply] at hD₁ hD₂ ⊢
  field_simp [hU₁, hU₂, hW₁, hW₂]
  linear_combination (U₂ * W₂ * (X₁ + Y₁)) * hD₁ + (U₁ * W₁ * (X₂ + Y₂)) * hD₂

private lemma doubleKM_H2_hc2 {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hK₁₁ : doubleKM_K11 R U₁ W₁ a₁₁ = 0) (hK₂₂ : doubleKM_K11 R U₂ W₂ a₂₂ = 0)
    (hK₁₂ : doubleKM_K12 R U₁ U₂ W₁ W₂ a₁₂ = 0)
    (hK₁₂c : doubleKM_K12c R U₁ U₂ W₁ W₂ a₂₁ = 0) :
    dkmF1 X₁ Y₁ X₂ Y₂ ^ 2 + 2 * dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      R * (dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
        dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂ * dkmG1 W₁ W₂ Y₁ X₁ Y₂ X₂ +
        dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂) -
      (1 - R) * (dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
        dkmF1 (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          dkmF1 (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
        dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)) = 0 := by
  simp only [dkmF1, dkmF2, dkmG1, dkmG2, doubleKM_K11_apply, doubleKM_K12_apply,
    doubleKM_K12c_apply] at hK₁₁ hK₂₂ hK₁₂ hK₁₂c ⊢
  field_simp [hU₁, hU₂, hW₁, hW₂]
  linear_combination (U₂ ^ 2 * W₂ ^ 2 * X₁ * Y₁) * hK₁₁ +
    (U₁ ^ 2 * W₁ ^ 2 * X₂ * Y₂) * hK₂₂ +
    (U₁ * U₂ * W₁ * W₂ * (X₁ * X₂ + Y₁ * Y₂)) * hK₁₂ +
    (U₁ * U₂ * W₁ * W₂ * (X₁ * Y₂ + Y₁ * X₂)) * hK₁₂c

private lemma doubleKM_H2_hc3 {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0)
    (hQ₀₁₁₁ : doubleKM_Q0111 R U₁ U₂ W₁ W₂ a₂₂ a₁₂ a₂₁ = 0)
    (hQ₁₀₁₁ : doubleKM_Q0111 R U₂ U₁ W₂ W₁ a₁₁ a₁₂ a₂₁ = 0) :
    2 * dkmF1 X₁ Y₁ X₂ Y₂ * dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
      2 * dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      R * (dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
        dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂ * dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂ +
        dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmG1 W₁ W₂ Y₁ X₁ Y₂ X₂ +
        dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂) -
      (1 - R) * (dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
        dkmF1 (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
        dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          dkmF1 (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
        dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)) = 0 := by
  simp only [dkmF1, dkmF2, dkmF3, dkmG1, dkmG2, dkmG3, doubleKM_D_apply,
    doubleKM_Q0111_apply] at hD₁ hD₂ hQ₀₁₁₁ hQ₁₀₁₁ ⊢
  field_simp [hU₁, hU₂, hW₁, hW₂]
  linear_combination
    (U₁ * U₂ ^ 2 * W₁ * W₂ ^ 2 * (a₁₁ * (X₁ ^ 2 * Y₁ + X₁ * Y₁ ^ 2) +
      a₁₂ * (X₁ * X₂ ^ 2 + Y₁ * Y₂ ^ 2) + a₂₁ * (X₁ * Y₂ ^ 2 + Y₁ * X₂ ^ 2))) * hD₁ +
    (U₁ ^ 2 * U₂ * W₁ ^ 2 * W₂ * (a₂₂ * (X₂ ^ 2 * Y₂ + X₂ * Y₂ ^ 2) +
      a₁₂ * (X₁ ^ 2 * X₂ + Y₁ ^ 2 * Y₂) + a₂₁ * (X₁ ^ 2 * Y₂ + Y₁ ^ 2 * X₂))) * hD₂ +
    (U₁ * W₁ * (X₁ * X₂ * Y₂ + Y₁ * X₂ * Y₂)) * hQ₀₁₁₁ +
    (U₂ * W₂ * (X₁ * Y₁ * X₂ + X₁ * Y₁ * Y₂)) * hQ₁₀₁₁

private lemma doubleKM_H2_hc4 {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hK₁₁ : doubleKM_K11 R U₁ W₁ a₁₁ = 0) (hK₂₂ : doubleKM_K11 R U₂ W₂ a₂₂ = 0)
    (hK₁₂ : doubleKM_K12 R U₁ U₂ W₁ W₂ a₁₂ = 0)
    (hK₁₂c : doubleKM_K12c R U₁ U₂ W₁ W₂ a₂₁ = 0)
    (hQ₁₁₁₁ : doubleKM_Q1111 R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ = 0) :
    dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ ^ 2 +
      2 * dkmF1 X₁ Y₁ X₂ Y₂ * dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
      2 * dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      R * (dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
        dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂ * dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂ +
        dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂ +
        dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmG1 W₁ W₂ Y₁ X₁ Y₂ X₂ +
        dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂) -
      (1 - R) * (dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
        dkmF1 (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
        dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
        dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          dkmF1 (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
        dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)) = 0 := by
  simp only [dkmF1, dkmF2, dkmF3, dkmF4, dkmG1, dkmG2, dkmG3, doubleKM_K11_apply,
    doubleKM_K12_apply, doubleKM_K12c_apply, doubleKM_Q1111_apply]
    at hK₁₁ hK₂₂ hK₁₂ hK₁₂c hQ₁₁₁₁ ⊢
  field_simp [hU₁, hU₂, hW₁, hW₂]
  linear_combination (U₂ ^ 2 * W₂ ^ 2 * a₁₂ * a₂₁ * (X₁ * Y₁ * X₂ ^ 2 + X₁ * Y₁ * Y₂ ^ 2)) *
      hK₁₁ +
    (U₁ ^ 2 * W₁ ^ 2 * a₁₂ * a₂₁ * (X₁ ^ 2 * X₂ * Y₂ + Y₁ ^ 2 * X₂ * Y₂)) * hK₂₂ +
    (U₁ * U₂ * W₁ * W₂ * (a₂₂ * a₂₁ * (X₁ * X₂ * Y₂ ^ 2 + Y₁ * X₂ ^ 2 * Y₂) +
      a₁₁ * a₂₁ * (X₁ * Y₁ ^ 2 * X₂ + X₁ ^ 2 * Y₁ * Y₂))) * hK₁₂ +
    (U₁ * U₂ * W₁ * W₂ * (a₂₂ * a₁₂ * (X₁ * X₂ ^ 2 * Y₂ + Y₁ * X₂ * Y₂ ^ 2) +
      a₁₁ * a₁₂ * (X₁ * Y₁ ^ 2 * Y₂ + X₁ ^ 2 * Y₁ * X₂))) * hK₁₂c +
    (X₁ * Y₁ * X₂ * Y₂) * hQ₁₁₁₁

private lemma doubleKM_H2_hc5 {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0)
    (hQ₀₁₁₁ : doubleKM_Q0111 R U₁ U₂ W₁ W₂ a₂₂ a₁₂ a₂₁ = 0)
    (hQ₁₀₁₁ : doubleKM_Q0111 R U₂ U₁ W₂ W₁ a₁₁ a₁₂ a₂₁ = 0) :
    2 * dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
      2 * dkmF1 X₁ Y₁ X₂ Y₂ * dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      R * (dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂ * dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂ +
        dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂ +
        dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂ +
        dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmG1 W₁ W₂ Y₁ X₁ Y₂ X₂) -
      (1 - R) * (dkmF1 (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
        dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
        dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
        dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          dkmF1 (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)) = 0 := by
  simp only [dkmF1, dkmF2, dkmF3, dkmF4, dkmG1, dkmG2, dkmG3, doubleKM_D_apply,
    doubleKM_Q0111_apply] at hD₁ hD₂ hQ₀₁₁₁ hQ₁₀₁₁ ⊢
  field_simp [hU₁, hU₂, hW₁, hW₂]
  linear_combination
    (U₁ * U₂ ^ 2 * W₁ * W₂ ^ 2 * a₁₂ * a₂₁ * (a₂₂ ^ 2 * (X₁ * X₂ ^ 2 * Y₂ ^ 2 +
        Y₁ * X₂ ^ 2 * Y₂ ^ 2) +
      a₁₁ * a₁₂ * (X₁ * Y₁ ^ 2 * Y₂ ^ 2 + X₁ ^ 2 * Y₁ * X₂ ^ 2) +
      a₁₁ * a₂₁ * (X₁ * Y₁ ^ 2 * X₂ ^ 2 + X₁ ^ 2 * Y₁ * Y₂ ^ 2))) * hD₁ +
    (U₁ ^ 2 * U₂ * W₁ ^ 2 * W₂ * a₁₂ * a₂₁ * (a₁₁ ^ 2 * (X₁ ^ 2 * Y₁ ^ 2 * X₂ +
        X₁ ^ 2 * Y₁ ^ 2 * Y₂) +
      a₂₂ * a₁₂ * (Y₁ ^ 2 * X₂ * Y₂ ^ 2 + X₁ ^ 2 * X₂ ^ 2 * Y₂) +
      a₂₂ * a₂₁ * (Y₁ ^ 2 * X₂ ^ 2 * Y₂ + X₁ ^ 2 * X₂ * Y₂ ^ 2))) * hD₂ +
    (U₁ * W₁ * a₁₁ * a₁₂ * a₂₁ * (X₁ * Y₁ ^ 2 * X₂ * Y₂ + X₁ ^ 2 * Y₁ * X₂ * Y₂)) * hQ₀₁₁₁ +
    (U₂ * W₂ * a₂₂ * a₁₂ * a₂₁ * (X₁ * Y₁ * X₂ * Y₂ ^ 2 + X₁ * Y₁ * X₂ ^ 2 * Y₂)) * hQ₁₀₁₁

private lemma doubleKM_H2_hc6 {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hK₁₁ : doubleKM_K11 R U₁ W₁ a₁₁ = 0) (hK₂₂ : doubleKM_K11 R U₂ W₂ a₂₂ = 0)
    (hK₁₂ : doubleKM_K12 R U₁ U₂ W₁ W₂ a₁₂ = 0)
    (hK₁₂c : doubleKM_K12c R U₁ U₂ W₁ W₂ a₂₁ = 0) :
    dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ ^ 2 +
      2 * dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      R * (dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂ +
        dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂ +
        dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂) -
      (1 - R) * (dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
        dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
        dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)) = 0 := by
  simp only [dkmF2, dkmF3, dkmF4, dkmG2, dkmG3, doubleKM_K11_apply, doubleKM_K12_apply,
    doubleKM_K12c_apply] at hK₁₁ hK₂₂ hK₁₂ hK₁₂c ⊢
  field_simp [hU₁, hU₂, hW₁, hW₂]
  linear_combination (U₂ ^ 2 * W₂ ^ 2 * a₁₂ ^ 2 * a₂₁ ^ 2 * a₂₂ ^ 2 * X₁ * Y₁ * X₂ ^ 2 * Y₂ ^ 2) *
      hK₁₁ +
    (U₁ ^ 2 * W₁ ^ 2 * a₁₁ ^ 2 * a₁₂ ^ 2 * a₂₁ ^ 2 * X₁ ^ 2 * Y₁ ^ 2 * X₂ * Y₂) * hK₂₂ +
    (U₁ * U₂ * W₁ * W₂ * a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 *
      (X₁ * Y₁ ^ 2 * X₂ * Y₂ ^ 2 + X₁ ^ 2 * Y₁ * X₂ ^ 2 * Y₂)) * hK₁₂ +
    (U₁ * U₂ * W₁ * W₂ * a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 *
      (X₁ * Y₁ ^ 2 * X₂ ^ 2 * Y₂ + X₁ ^ 2 * Y₁ * X₂ * Y₂ ^ 2)) * hK₁₂c

private lemma doubleKM_H2_hc7 {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0) :
    2 * dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      R * (dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂ +
        dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂) -
      (1 - R) * (dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
        dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)) = 0 := by
  simp only [dkmF3, dkmF4, dkmG3, doubleKM_D_apply] at hD₁ hD₂ ⊢
  field_simp [hU₁, hU₂, hW₁, hW₂]
  linear_combination (U₂ * W₂ * a₁₁ * a₁₂ ^ 3 * a₂₁ ^ 3 * a₂₂ ^ 2 *
      (X₁ * Y₁ ^ 2 * X₂ ^ 2 * Y₂ ^ 2 + X₁ ^ 2 * Y₁ * X₂ ^ 2 * Y₂ ^ 2)) * hD₁ +
    (U₁ * W₁ * a₁₁ ^ 2 * a₁₂ ^ 3 * a₂₁ ^ 3 * a₂₂ *
      (X₁ ^ 2 * Y₁ ^ 2 * X₂ * Y₂ ^ 2 + X₁ ^ 2 * Y₁ ^ 2 * X₂ ^ 2 * Y₂)) * hD₂

/-- Degree-by-degree monomial decomposition establishing `H₂ = 0` for two distinct KM modes. -/
theorem doubleKM_H2_decomp {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ e : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0)
    (hK₁₁ : doubleKM_K11 R U₁ W₁ a₁₁ = 0) (hK₂₂ : doubleKM_K11 R U₂ W₂ a₂₂ = 0)
    (hK₁₂ : doubleKM_K12 R U₁ U₂ W₁ W₂ a₁₂ = 0)
    (hK₁₂c : doubleKM_K12c R U₁ U₂ W₁ W₂ a₂₁ = 0)
    (hQ₀₁₁₁ : doubleKM_Q0111 R U₁ U₂ W₁ W₂ a₂₂ a₁₂ a₂₁ = 0)
    (hQ₁₀₁₁ : doubleKM_Q0111 R U₂ U₁ W₂ W₁ a₁₁ a₁₂ a₂₁ = 0)
    (hQ₁₁₁₁ : doubleKM_Q1111 R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ = 0) :
    doubleKMPolyF a₁₁ a₂₂ a₁₂ a₂₁ e X₁ Y₁ X₂ Y₂ ^ 2 -
      R * (doubleKMPolyG W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e X₁ Y₁ X₂ Y₂ *
        doubleKMPolyG W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e Y₁ X₁ Y₂ X₂) -
      (1 - R) *
        (doubleKMPolyF a₁₁ a₂₂ a₁₂ a₂₁ e (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
          doubleKMPolyF a₁₁ a₂₂ a₁₂ a₂₁ e (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)) = 0 := by
  set f₁ := dkmF1 X₁ Y₁ X₂ Y₂; set f₂ := dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂
  set f₃ := dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂; set f₄ := dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂
  set g₁ := dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂; set g₂ := dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂
  set g₃ := dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂; set g₄ := dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂
  set gb₁ := dkmG1 W₁ W₂ Y₁ X₁ Y₂ X₂; set gb₂ := dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂
  set gb₃ := dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂; set gb₄ := dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ Y₁ X₁ Y₂ X₂
  set fp₁ := dkmF1 (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)
  set fp₂ := dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)
  set fp₃ := dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)
  set fp₄ := dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)
  set fm₁ := dkmF1 (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)
  set fm₂ := dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)
  set fm₃ := dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)
  set fm₄ := dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)
  have hgroup : (1 + e * f₁ + e ^ 2 * f₂ + e ^ 3 * f₃ + e ^ 4 * f₄) ^ 2 -
        R * (1 + e * g₁ + e ^ 2 * g₂ + e ^ 3 * g₃ + e ^ 4 * g₄) *
          (1 + e * gb₁ + e ^ 2 * gb₂ + e ^ 3 * gb₃ + e ^ 4 * gb₄) -
        (1 - R) * (1 + e * fm₁ + e ^ 2 * fm₂ + e ^ 3 * fm₃ + e ^ 4 * fm₄) *
          (1 + e * fp₁ + e ^ 2 * fp₂ + e ^ 3 * fp₃ + e ^ 4 * fp₄) =
      e * (2 * f₁ - R * (g₁ + gb₁) - (1 - R) * (fm₁ + fp₁)) +
      e ^ 2 * (f₁ ^ 2 + 2 * f₂ - R * (g₂ + g₁ * gb₁ + gb₂) -
        (1 - R) * (fm₂ + fm₁ * fp₁ + fp₂)) +
      e ^ 3 * (2 * f₁ * f₂ + 2 * f₃ - R * (g₃ + g₁ * gb₂ + g₂ * gb₁ + gb₃) -
        (1 - R) * (fm₃ + fm₁ * fp₂ + fm₂ * fp₁ + fp₃)) +
      e ^ 4 * (f₂ ^ 2 + 2 * f₁ * f₃ + 2 * f₄ -
        R * (g₄ + g₁ * gb₃ + g₂ * gb₂ + g₃ * gb₁ + gb₄) -
        (1 - R) * (fm₄ + fm₁ * fp₃ + fm₂ * fp₂ + fm₃ * fp₁ + fp₄)) +
      e ^ 5 * (2 * f₂ * f₃ + 2 * f₁ * f₄ - R * (g₁ * gb₄ + g₂ * gb₃ + g₃ * gb₂ + g₄ * gb₁) -
        (1 - R) * (fm₁ * fp₄ + fm₂ * fp₃ + fm₃ * fp₂ + fm₄ * fp₁)) +
      e ^ 6 * (f₃ ^ 2 + 2 * f₂ * f₄ - R * (g₂ * gb₄ + g₃ * gb₃ + g₄ * gb₂) -
        (1 - R) * (fm₂ * fp₄ + fm₃ * fp₃ + fm₄ * fp₂)) +
      e ^ 7 * (2 * f₃ * f₄ - R * (g₃ * gb₄ + g₄ * gb₃) -
        (1 - R) * (fm₃ * fp₄ + fm₄ * fp₃)) +
      e ^ 8 * (f₄ ^ 2 - R * g₄ * gb₄ - (1 - R) * fm₄ * fp₄) := by ring
  rw [doubleKMPolyF_eq_graded, doubleKMPolyG_eq_graded, doubleKMPolyG_eq_graded,
    doubleKMPolyF_eq_graded, doubleKMPolyF_eq_graded]
  change (1 + e * f₁ + e ^ 2 * f₂ + e ^ 3 * f₃ + e ^ 4 * f₄) ^ 2 -
      R * ((1 + e * g₁ + e ^ 2 * g₂ + e ^ 3 * g₃ + e ^ 4 * g₄) *
        (1 + e * gb₁ + e ^ 2 * gb₂ + e ^ 3 * gb₃ + e ^ 4 * gb₄)) -
      (1 - R) * ((1 + e * fm₁ + e ^ 2 * fm₂ + e ^ 3 * fm₃ + e ^ 4 * fm₄) *
        (1 + e * fp₁ + e ^ 2 * fp₂ + e ^ 3 * fp₃ + e ^ 4 * fp₄)) = 0
  rw [← mul_assoc (R), ← mul_assoc (1 - R), hgroup]
  have hc₁ := doubleKM_H2_hc1 (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂)
    hU₁ hU₂ hW₁ hW₂ hD₁ hD₂
  have hc₂ := doubleKM_H2_hc2 (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂)
    hU₁ hU₂ hW₁ hW₂ hK₁₁ hK₂₂ hK₁₂ hK₁₂c
  have hc₃ := doubleKM_H2_hc3 (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂)
    hU₁ hU₂ hW₁ hW₂ hD₁ hD₂ hQ₀₁₁₁ hQ₁₀₁₁
  have hc₄ := doubleKM_H2_hc4 (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂)
    hU₁ hU₂ hW₁ hW₂ hK₁₁ hK₂₂ hK₁₂ hK₁₂c hQ₁₁₁₁
  have hc₅ := doubleKM_H2_hc5 (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂)
    hU₁ hU₂ hW₁ hW₂ hD₁ hD₂ hQ₀₁₁₁ hQ₁₀₁₁
  have hc₆ := doubleKM_H2_hc6 (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂)
    hU₁ hU₂ hW₁ hW₂ hK₁₁ hK₂₂ hK₁₂ hK₁₂c
  have hc₇ := doubleKM_H2_hc7 (a₁₁ := a₁₁) (a₂₂ := a₂₂) (a₁₂ := a₁₂) (a₂₁ := a₂₁)
    (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂) hU₁ hU₂ hW₁ hW₂ hD₁ hD₂
  have hc₈ : f₄ ^ 2 - R * g₄ * gb₄ - (1 - R) * fm₄ * fp₄ = 0 := by
    simp only [f₄, g₄, gb₄, fm₄, fp₄, dkmF4]; field_simp [hU₁, hU₂]; ring
  rw [hc₁, hc₂, hc₃, hc₄, hc₅, hc₆, hc₇, hc₈]
  ring

/-! ### Degree-by-degree lemmas for `H₁` -/

private lemma doubleKM_H1_hc1 {R U₁ U₂ W₁ W₂ X₁ Y₁ X₂ Y₂ c₀ J : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0) :
    let Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
    let Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
    let Idz₂ := -(1 - R) * (U₂ - U₂⁻¹) * J - R * (W₂ - W₂⁻¹) * c₀
    let Idz₂c := -(1 - R) * (U₂ - U₂⁻¹) * J + R * (W₂ - W₂⁻¹) * c₀
    dkmDG1 W₁ W₂ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ -
      dkmDF1 Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ +
      (1 - R) *
        ((c₀ + J) * (dkmG1 W₁ W₂ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmF1 (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)) +
          (c₀ - J) * (dkmG1 W₁ W₂ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmF1 (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)) -
          2 * c₀ * (dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂ + dkmF1 X₁ Y₁ X₂ Y₂)) = 0 := by
  simp only [dkmDG1, dkmDF1, dkmG1, dkmF1, doubleKM_D_apply] at hD₁ hD₂ ⊢
  field_simp [hU₁, hU₂, hW₁, hW₂]
  linear_combination (c₀ * U₂ * W₂ ^ 2 * (W₁ - 1) * (W₁ * X₁ - Y₁)) * hD₁ +
    (c₀ * U₁ * W₁ ^ 2 * (W₂ - 1) * (W₂ * X₂ - Y₂)) * hD₂

private lemma doubleKM_H1_hc2 {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ c₀ J : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hK₁₁ : doubleKM_K11 R U₁ W₁ a₁₁ = 0) (hK₂₂ : doubleKM_K11 R U₂ W₂ a₂₂ = 0)
    (hL₁₂ : doubleKM_L12 R U₁ U₂ W₁ W₂ a₁₂ = 0)
    (hL₁₂c : doubleKM_L12c R U₁ U₂ W₁ W₂ a₂₁ = 0)
    (hJ₁₂ : doubleKM_J12 U₁ U₂ W₁ W₂ a₁₂ = 0)
    (hJ₁₂c : doubleKM_J12c U₁ U₂ W₁ W₂ a₂₁ = 0) :
    let Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
    let Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
    let Idz₂ := -(1 - R) * (U₂ - U₂⁻¹) * J - R * (W₂ - W₂⁻¹) * c₀
    let Idz₂c := -(1 - R) * (U₂ - U₂⁻¹) * J + R * (W₂ - W₂⁻¹) * c₀
    dkmDG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ +
      dkmDG1 W₁ W₂ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ * dkmF1 X₁ Y₁ X₂ Y₂ -
      dkmDF2 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ -
      dkmDF1 Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ * dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂ +
      (1 - R) *
        ((c₀ + J) * (dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmG1 W₁ W₂ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
              dkmF1 (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)) +
          (c₀ - J) * (dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmG1 W₁ W₂ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
              dkmF1 (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)) -
          2 * c₀ * (dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
            dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂ * dkmF1 X₁ Y₁ X₂ Y₂ +
            dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂)) = 0 := by
  simp only [dkmF1, dkmF2, dkmG1, dkmG2, dkmDG1, dkmDG2, dkmDF1, dkmDF2, doubleKM_K11_apply,
    doubleKM_L12_apply, doubleKM_L12c_apply, doubleKM_J12_apply, doubleKM_J12c_apply]
    at hK₁₁ hK₂₂ hL₁₂ hL₁₂c hJ₁₂ hJ₁₂c ⊢
  field_simp [hU₁, hU₂, hW₁, hW₂]
  linear_combination
    (-2 * c₀ * U₂ ^ 2 * W₂ ^ 2 * X₁ * Y₁) * hK₁₁ +
    (-2 * c₀ * U₁ ^ 2 * W₁ ^ 2 * X₂ * Y₂) * hK₂₂ +
    (c₀ * U₁ * U₂ * (Y₁ * Y₂ + W₁ * W₂ * X₁ * X₂)) * hL₁₂ +
    (-c₀ * U₁ * U₂ * (W₂ * Y₁ * X₂ + W₁ * X₁ * Y₂)) * hL₁₂c +
    (J * (R - 1) * U₁ * U₂ * W₁ * W₂ * (U₁ - 1) * (U₂ - 1) *
      (Y₁ * Y₂ - W₁ * W₂ * X₁ * X₂)) * hJ₁₂ +
    (J * (R - 1) * U₁ * U₂ * W₁ * W₂ * (U₁ - 1) * (U₂ - 1) *
      (W₂ * Y₁ * X₂ - W₁ * X₁ * Y₂)) * hJ₁₂c

private lemma doubleKM_H1_hc3 {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ c₀ J : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0)
    (hQ₀₁₁₁ : doubleKM_Q0111 R U₁ U₂ W₁ W₂ a₂₂ a₁₂ a₂₁ = 0)
    (hQ₁₀₁₁ : doubleKM_Q0111 R U₂ U₁ W₂ W₁ a₁₁ a₁₂ a₂₁ = 0)
    (hd₀₁₁₁ : doubleKM_d0111 R U₁ W₁ W₂ a₁₂ a₂₁ = 0)
    (hd₁₀₁₁ : doubleKM_d0111 R U₂ W₂ W₁ a₁₂ a₂₁ = 0)
    (ha12p : a₁₂ * a₂₁ * (U₁ * U₂ - 1) ^ 2 - (U₁ - U₂) ^ 2 = 0) :
    let Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
    let Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
    let Idz₂ := -(1 - R) * (U₂ - U₂⁻¹) * J - R * (W₂ - W₂⁻¹) * c₀
    let Idz₂c := -(1 - R) * (U₂ - U₂⁻¹) * J + R * (W₂ - W₂⁻¹) * c₀
    dkmDG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ +
      dkmDG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ * dkmF1 X₁ Y₁ X₂ Y₂ +
      dkmDG1 W₁ W₂ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ * dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      dkmDF3 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ -
      dkmDF2 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ * dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂ -
      dkmDF1 Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ * dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
      (1 - R) *
        ((c₀ + J) * (dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmG1 W₁ W₂ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
              dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
              dkmF1 (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)) +
          (c₀ - J) * (dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmG1 W₁ W₂ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
              dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
              dkmF1 (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)) -
          2 * c₀ * (dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
            dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂ * dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
            dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF1 X₁ Y₁ X₂ Y₂ +
            dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂)) = 0 := by
  simp only [dkmF1, dkmF2, dkmF3, dkmG1, dkmG2, dkmG3, dkmDG1, dkmDG2, dkmDG3, dkmDF1,
    dkmDF2, dkmDF3, doubleKM_D_apply, doubleKM_Q0111_apply, doubleKM_d0111_apply]
    at hD₁ hD₂ hQ₀₁₁₁ hQ₁₀₁₁ hd₀₁₁₁ hd₁₀₁₁ ⊢
  field_simp [hU₁, hU₂, hW₁, hW₂]
  linear_combination
    (c₀ * U₁ * U₂ ^ 2 * (W₁ - 1) * (a₁₁ * W₂ ^ 2 * (W₁ * X₁ - Y₁) * X₁ * Y₁ +
      a₁₂ * W₂ * (Y₁ * Y₂ ^ 2 - W₁ * W₂ ^ 2 * X₁ * X₂ ^ 2) +
      a₂₁ * W₂ * (W₂ ^ 2 * Y₁ * X₂ ^ 2 - W₁ * X₁ * Y₂ ^ 2))) * hD₁ +
    (c₀ * U₁ ^ 2 * U₂ * (W₂ - 1) * (a₂₂ * W₁ ^ 2 * (W₂ * X₂ - Y₂) * X₂ * Y₂ +
      a₁₂ * W₁ * (Y₁ ^ 2 * Y₂ - W₁ ^ 2 * W₂ * X₁ ^ 2 * X₂) +
      a₂₁ * W₁ * (W₁ ^ 2 * X₁ ^ 2 * Y₂ - W₂ * Y₁ ^ 2 * X₂))) * hD₂ +
    (c₀ * U₁ * (W₁ - 1) * (W₁ * X₁ - Y₁) * X₂ * Y₂) * hQ₀₁₁₁ +
    (c₀ * U₁ * U₂ ^ 2 * (W₂ + 1) * (Y₁ - W₁ * X₁) * X₂ * Y₂) * hd₀₁₁₁ +
    (c₀ * U₂ * (W₂ - 1) * (W₂ * X₂ - Y₂) * X₁ * Y₁) * hQ₁₀₁₁ +
    (c₀ * U₁ ^ 2 * U₂ * (W₁ + 1) * (Y₂ - W₂ * X₂) * X₁ * Y₁) * hd₁₀₁₁ +
    (J * (R - 1) * (U₁ * W₁ * W₂ ^ 2 * a₂₂ * (U₂ - 1) * (U₂ + 1) * (W₁ + 1) *
        (Y₁ + W₁ * X₁) * X₂ * Y₂ +
      U₂ * W₁ ^ 2 * W₂ * a₁₁ * (U₁ - 1) * (U₁ + 1) * (W₂ + 1) *
        (Y₂ + W₂ * X₂) * X₁ * Y₁)) * ha12p

private lemma doubleKM_H1_hc4 {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ c₀ J : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hK₁₁ : doubleKM_K11 R U₁ W₁ a₁₁ = 0) (hK₂₂ : doubleKM_K11 R U₂ W₂ a₂₂ = 0)
    (hL₁₂ : doubleKM_L12 R U₁ U₂ W₁ W₂ a₁₂ = 0)
    (hL₁₂c : doubleKM_L12c R U₁ U₂ W₁ W₂ a₂₁ = 0)
    (hJ₁₂ : doubleKM_J12 U₁ U₂ W₁ W₂ a₁₂ = 0)
    (hJ₁₂c : doubleKM_J12c U₁ U₂ W₁ W₂ a₂₁ = 0)
    (hQ₁₁₁₁ : doubleKM_Q1111 R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ = 0)
    (hd₁₁₁₁ : doubleKM_d1111 R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ = 0) :
    let Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
    let Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
    let Idz₂ := -(1 - R) * (U₂ - U₂⁻¹) * J - R * (W₂ - W₂⁻¹) * c₀
    let Idz₂c := -(1 - R) * (U₂ - U₂⁻¹) * J + R * (W₂ - W₂⁻¹) * c₀
    dkmD4 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ +
      dkmDG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ * dkmF1 X₁ Y₁ X₂ Y₂ +
      dkmDG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
      dkmDG1 W₁ W₂ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ * dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      dkmD4 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ -
      dkmDF3 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ * dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂ -
      dkmDF2 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      dkmDF1 Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ * dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
      (1 - R) *
        ((c₀ + J) * (dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmG1 W₁ W₂ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
              dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
              dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
              dkmF1 (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)) +
          (c₀ - J) * (dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmG1 W₁ W₂ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
              dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
              dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
              dkmF1 (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)) -
          2 * c₀ * (dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
            dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂ * dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
            dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
            dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF1 X₁ Y₁ X₂ Y₂ +
            dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂)) = 0 := by
  simp only [dkmF1, dkmF2, dkmF3, dkmF4, dkmG1, dkmG2, dkmG3, dkmDG1, dkmDG2, dkmDG3, dkmDF1,
    dkmDF2, dkmDF3, dkmD4, doubleKM_K11_apply, doubleKM_L12_apply, doubleKM_L12c_apply,
    doubleKM_J12_apply, doubleKM_J12c_apply, doubleKM_Q1111_apply, doubleKM_d1111_apply]
    at hK₁₁ hK₂₂ hL₁₂ hL₁₂c hJ₁₂ hJ₁₂c hQ₁₁₁₁ hd₁₁₁₁ ⊢
  field_simp [hU₁, hU₂, hW₁, hW₂]
  linear_combination
    (c₀ * 2 * U₂ ^ 2 * W₂ * a₁₂ * a₂₁ * (X₁ * Y₁ * Y₂ ^ 2 + W₂ ^ 2 * X₁ * Y₁ * X₂ ^ 2)) * hK₁₁ +
    (c₀ * 2 * U₁ ^ 2 * W₁ * a₁₂ * a₂₁ * (W₁ ^ 2 * X₁ ^ 2 * X₂ * Y₂ + Y₁ ^ 2 * X₂ * Y₂)) * hK₂₂ +
    (c₀ * U₁ * U₂ * (a₁₂ * a₂₂ * (Y₁ * X₂ * Y₂ ^ 2 + W₁ * W₂ * X₁ * X₂ ^ 2 * Y₂) +
      a₁₁ * a₁₂ * (X₁ * Y₁ ^ 2 * Y₂ + W₁ * W₂ * X₁ ^ 2 * Y₁ * X₂))) * hL₁₂c +
    (-c₀ * U₁ * U₂ * (a₂₁ * a₂₂ * (W₂ * Y₁ * X₂ ^ 2 * Y₂ + W₁ * X₁ * X₂ * Y₂ ^ 2) +
      a₁₁ * a₂₁ * (W₂ * X₁ * Y₁ ^ 2 * X₂ + W₁ * X₁ ^ 2 * Y₁ * Y₂))) * hL₁₂ +
    (2 * c₀ * X₁ * Y₁ * X₂ * Y₂) * hd₁₁₁₁ +
    (-2 * c₀ * X₁ * Y₁ * X₂ * Y₂) * hQ₁₁₁₁ +
    (J * (R - 1) * U₁ * U₂ * W₁ * W₂ * (U₁ - 1) * (U₂ - 1) *
      (a₁₂ * a₂₂ * (-Y₁ * X₂ * Y₂ ^ 2 + W₁ * W₂ * X₁ * X₂ ^ 2 * Y₂) +
        a₁₁ * a₁₂ * (X₁ * Y₁ ^ 2 * Y₂ - W₁ * W₂ * X₁ ^ 2 * Y₁ * X₂))) * hJ₁₂c +
    (J * (R - 1) * U₁ * U₂ * W₁ * W₂ * (U₁ - 1) * (U₂ - 1) *
      (a₂₁ * a₂₂ * (-W₂ * Y₁ * X₂ ^ 2 * Y₂ + W₁ * X₁ * X₂ * Y₂ ^ 2) +
        a₁₁ * a₂₁ * (W₂ * X₁ * Y₁ ^ 2 * X₂ - W₁ * X₁ ^ 2 * Y₁ * Y₂))) * hJ₁₂

private lemma doubleKM_H1_hc5 {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ c₀ J : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0)
    (hQ₀₁₁₁ : doubleKM_Q0111 R U₁ U₂ W₁ W₂ a₂₂ a₁₂ a₂₁ = 0)
    (hQ₁₀₁₁ : doubleKM_Q0111 R U₂ U₁ W₂ W₁ a₁₁ a₁₂ a₂₁ = 0)
    (hd₀₁₁₁ : doubleKM_d0111 R U₁ W₁ W₂ a₁₂ a₂₁ = 0)
    (hd₁₀₁₁ : doubleKM_d0111 R U₂ W₂ W₁ a₁₂ a₂₁ = 0)
    (ha12p : a₁₂ * a₂₁ * (U₁ * U₂ - 1) ^ 2 - (U₁ - U₂) ^ 2 = 0) :
    let Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
    let Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
    let Idz₂ := -(1 - R) * (U₂ - U₂⁻¹) * J - R * (W₂ - W₂⁻¹) * c₀
    let Idz₂c := -(1 - R) * (U₂ - U₂⁻¹) * J + R * (W₂ - W₂⁻¹) * c₀
    dkmD4 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ * dkmF1 X₁ Y₁ X₂ Y₂ +
      dkmDG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
      dkmDG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
      dkmDG1 W₁ W₂ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ * dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      dkmD4 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ * dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂ -
      dkmDF3 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      dkmDF2 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      dkmDF1 Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ * dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
      (1 - R) *
        ((c₀ + J) * (dkmG1 W₁ W₂ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
              dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
              dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
              dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
              dkmF1 (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)) +
          (c₀ - J) * (dkmG1 W₁ W₂ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
              dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
              dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
              dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
              dkmF1 (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)) -
          2 * c₀ * (dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂ * dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
            dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
            dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
            dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF1 X₁ Y₁ X₂ Y₂)) = 0 := by
  simp only [dkmF1, dkmF2, dkmF3, dkmF4, dkmG1, dkmG2, dkmG3, dkmDG1, dkmDG2, dkmDG3, dkmDF1,
    dkmDF2, dkmDF3, dkmD4, doubleKM_D_apply, doubleKM_Q0111_apply, doubleKM_d0111_apply]
    at hD₁ hD₂ hQ₀₁₁₁ hQ₁₀₁₁ hd₀₁₁₁ hd₁₀₁₁ ⊢
  field_simp [hU₁, hU₂, hW₁, hW₂]
  linear_combination
    (c₀ * U₁ * U₂ ^ 2 * (W₁ - 1) * a₁₂ * a₂₁ * (a₂₂ ^ 2 * W₂ ^ 2 * (W₁ * X₁ - Y₁) *
        X₂ ^ 2 * Y₂ ^ 2 +
      a₁₁ * a₁₂ * W₂ * (Y₁ * Y₂ ^ 2 - W₁ * W₂ ^ 2 * X₁ * X₂ ^ 2) * X₁ * Y₁ +
      a₁₁ * a₂₁ * W₂ * (W₂ ^ 2 * Y₁ * X₂ ^ 2 - W₁ * X₁ * Y₂ ^ 2) * X₁ * Y₁)) * hD₁ +
    (c₀ * U₁ ^ 2 * U₂ * (W₂ - 1) * a₁₂ * a₂₁ * (a₁₁ ^ 2 * W₁ ^ 2 * (W₂ * X₂ - Y₂) *
        X₁ ^ 2 * Y₁ ^ 2 +
      a₂₂ * a₁₂ * W₁ * (Y₁ ^ 2 * Y₂ - W₁ ^ 2 * W₂ * X₁ ^ 2 * X₂) * X₂ * Y₂ +
      a₂₂ * a₂₁ * W₁ * (W₁ ^ 2 * X₁ ^ 2 * Y₂ - W₂ * Y₁ ^ 2 * X₂) * X₂ * Y₂)) * hD₂ +
    (c₀ * a₁₁ * a₁₂ * a₂₁ * U₁ * (W₁ - 1) * (W₁ * X₁ - Y₁) * X₁ * Y₁ * X₂ * Y₂) * hQ₀₁₁₁ +
    (c₀ * a₁₁ * a₁₂ * a₂₁ * U₁ * U₂ ^ 2 * (W₂ + 1) * (Y₁ - W₁ * X₁) * X₁ * Y₁ * X₂ * Y₂) *
      hd₀₁₁₁ +
    (c₀ * a₂₂ * a₁₂ * a₂₁ * U₂ * (W₂ - 1) * (W₂ * X₂ - Y₂) * X₁ * Y₁ * X₂ * Y₂) * hQ₁₀₁₁ +
    (c₀ * a₂₂ * a₁₂ * a₂₁ * U₁ ^ 2 * U₂ * (W₁ + 1) * (Y₂ - W₂ * X₂) * X₁ * Y₁ * X₂ * Y₂) *
      hd₁₀₁₁ +
    (-J * (R - 1) * a₁₂ * a₂₁ * (U₁ * W₁ * W₂ ^ 2 * a₁₁ * a₂₂ * (U₂ - 1) * (U₂ + 1) *
        (W₁ + 1) * (Y₁ + W₁ * X₁) * X₁ * Y₁ * X₂ * Y₂ +
      U₂ * W₁ ^ 2 * W₂ * a₁₁ * a₂₂ * (U₁ - 1) * (U₁ + 1) * (W₂ + 1) *
        (Y₂ + W₂ * X₂) * X₁ * Y₁ * X₂ * Y₂)) * ha12p

private lemma doubleKM_H1_hc6 {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ c₀ J : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hK₁₁ : doubleKM_K11 R U₁ W₁ a₁₁ = 0) (hK₂₂ : doubleKM_K11 R U₂ W₂ a₂₂ = 0)
    (hL₁₂ : doubleKM_L12 R U₁ U₂ W₁ W₂ a₁₂ = 0)
    (hL₁₂c : doubleKM_L12c R U₁ U₂ W₁ W₂ a₂₁ = 0)
    (hJ₁₂ : doubleKM_J12 U₁ U₂ W₁ W₂ a₁₂ = 0)
    (hJ₁₂c : doubleKM_J12c U₁ U₂ W₁ W₂ a₂₁ = 0) :
    let Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
    let Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
    let Idz₂ := -(1 - R) * (U₂ - U₂⁻¹) * J - R * (W₂ - W₂⁻¹) * c₀
    let Idz₂c := -(1 - R) * (U₂ - U₂⁻¹) * J + R * (W₂ - W₂⁻¹) * c₀
    dkmD4 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
      dkmDG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
      dkmDG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      dkmD4 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      dkmDF3 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      dkmDF2 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
      (1 - R) *
        ((c₀ + J) * (dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
              dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
              dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
              dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)) +
          (c₀ - J) * (dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
              dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
              dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
              dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)) -
          2 * c₀ * (dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
            dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
            dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂)) = 0 := by
  simp only [dkmF2, dkmF3, dkmF4, dkmG2, dkmG3, dkmDG2, dkmDG3, dkmDF2, dkmDF3, dkmD4,
    doubleKM_K11_apply, doubleKM_L12_apply, doubleKM_L12c_apply, doubleKM_J12_apply,
    doubleKM_J12c_apply] at hK₁₁ hK₂₂ hL₁₂ hL₁₂c hJ₁₂ hJ₁₂c ⊢
  field_simp [hU₁, hU₂, hW₁, hW₂]
  linear_combination
    (-2 * c₀ * U₂ ^ 2 * W₂ ^ 2 * a₁₂ ^ 2 * a₂₁ ^ 2 * a₂₂ ^ 2 * X₁ * Y₁ * X₂ ^ 2 * Y₂ ^ 2) *
      hK₁₁ +
    (-2 * c₀ * U₁ ^ 2 * W₁ ^ 2 * a₁₁ ^ 2 * a₁₂ ^ 2 * a₂₁ ^ 2 * X₁ ^ 2 * Y₁ ^ 2 * X₂ * Y₂) *
      hK₂₂ +
    (c₀ * U₁ * U₂ * a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 *
      (X₁ * Y₁ ^ 2 * X₂ * Y₂ ^ 2 + W₁ * W₂ * X₁ ^ 2 * Y₁ * X₂ ^ 2 * Y₂)) * hL₁₂ +
    (-c₀ * U₁ * U₂ * a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 *
      (W₂ * X₁ * Y₁ ^ 2 * X₂ ^ 2 * Y₂ + W₁ * X₁ ^ 2 * Y₁ * X₂ * Y₂ ^ 2)) * hL₁₂c +
    (J * (R - 1) * U₁ * U₂ * W₁ * W₂ * (U₁ - 1) * (U₂ - 1) * a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 *
      (W₁ * W₂ * X₁ ^ 2 * Y₁ * X₂ ^ 2 * Y₂ - X₁ * Y₁ ^ 2 * X₂ * Y₂ ^ 2)) * hJ₁₂ +
    (J * (R - 1) * U₁ * U₂ * W₁ * W₂ * (U₁ - 1) * (U₂ - 1) * a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 *
      (-W₂ * X₁ * Y₁ ^ 2 * X₂ ^ 2 * Y₂ + W₁ * X₁ ^ 2 * Y₁ * X₂ * Y₂ ^ 2)) * hJ₁₂c

private lemma doubleKM_H1_hc7 {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ c₀ J : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0) :
    let Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
    let Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
    let Idz₂ := -(1 - R) * (U₂ - U₂⁻¹) * J - R * (W₂ - W₂⁻¹) * c₀
    let Idz₂c := -(1 - R) * (U₂ - U₂⁻¹) * J + R * (W₂ - W₂⁻¹) * c₀
    dkmD4 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
      dkmDG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      dkmD4 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ -
      dkmDF3 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
      (1 - R) *
        ((c₀ + J) * (dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
              dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
            dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
              dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)) +
          (c₀ - J) * (dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
              dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) +
            dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
              dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)) -
          2 * c₀ * (dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ +
            dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ * dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂)) = 0 := by
  simp only [dkmF3, dkmF4, dkmG3, dkmDG3, dkmDF3, dkmD4, doubleKM_D_apply] at hD₁ hD₂ ⊢
  field_simp [hU₁, hU₂, hW₁, hW₂]
  linear_combination
    (c₀ * U₂ * W₂ ^ 2 * (W₁ - 1) * a₁₁ * a₁₂ ^ 3 * a₂₁ ^ 3 * a₂₂ ^ 2 *
      (W₁ * X₁ - Y₁) * X₁ * Y₁ * X₂ ^ 2 * Y₂ ^ 2) * hD₁ +
    (c₀ * U₁ * W₁ ^ 2 * (W₂ - 1) * a₁₁ ^ 2 * a₁₂ ^ 3 * a₂₁ ^ 3 * a₂₂ *
      (W₂ * X₂ - Y₂) * X₁ ^ 2 * Y₁ ^ 2 * X₂ * Y₂) * hD₂

/-- Degree-by-degree monomial decomposition establishing `H₁ = 0` for two distinct KM modes. -/
theorem doubleKM_H1_decomp {R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂ e c₀ J : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hD₁ : doubleKM_D R U₁ W₁ = 0) (hD₂ : doubleKM_D R U₂ W₂ = 0)
    (hK₁₁ : doubleKM_K11 R U₁ W₁ a₁₁ = 0) (hK₂₂ : doubleKM_K11 R U₂ W₂ a₂₂ = 0)
    (hL₁₂ : doubleKM_L12 R U₁ U₂ W₁ W₂ a₁₂ = 0)
    (hL₁₂c : doubleKM_L12c R U₁ U₂ W₁ W₂ a₂₁ = 0)
    (hJ₁₂ : doubleKM_J12 U₁ U₂ W₁ W₂ a₁₂ = 0)
    (hJ₁₂c : doubleKM_J12c U₁ U₂ W₁ W₂ a₂₁ = 0)
    (hQ₀₁₁₁ : doubleKM_Q0111 R U₁ U₂ W₁ W₂ a₂₂ a₁₂ a₂₁ = 0)
    (hQ₁₀₁₁ : doubleKM_Q0111 R U₂ U₁ W₂ W₁ a₁₁ a₁₂ a₂₁ = 0)
    (hd₀₁₁₁ : doubleKM_d0111 R U₁ W₁ W₂ a₁₂ a₂₁ = 0)
    (hd₁₀₁₁ : doubleKM_d0111 R U₂ W₂ W₁ a₁₂ a₂₁ = 0)
    (hQ₁₁₁₁ : doubleKM_Q1111 R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ = 0)
    (hd₁₁₁₁ : doubleKM_d1111 R U₁ U₂ W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ = 0)
    (ha12p : a₁₂ * a₂₁ * (U₁ * U₂ - 1) ^ 2 - (U₁ - U₂) ^ 2 = 0) :
    let Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
    let Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
    let Idz₂ := -(1 - R) * (U₂ - U₂⁻¹) * J - R * (W₂ - W₂⁻¹) * c₀
    let Idz₂c := -(1 - R) * (U₂ - U₂⁻¹) * J + R * (W₂ - W₂⁻¹) * c₀
    doubleKMPolyDG W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        doubleKMPolyF a₁₁ a₂₂ a₁₂ a₂₁ e X₁ Y₁ X₂ Y₂ -
      doubleKMPolyDF a₁₁ a₂₂ a₁₂ a₂₁ e Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂ *
        doubleKMPolyG W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e X₁ Y₁ X₂ Y₂ +
      (1 - R) *
        ((c₀ + J) *
            doubleKMPolyG W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) *
            doubleKMPolyF a₁₁ a₂₂ a₁₂ a₂₁ e (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) +
          (c₀ - J) *
            doubleKMPolyG W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e
              (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂) *
            doubleKMPolyF a₁₁ a₂₂ a₁₂ a₂₁ e (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂) -
          2 * c₀ * doubleKMPolyG W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ e X₁ Y₁ X₂ Y₂ *
            doubleKMPolyF a₁₁ a₂₂ a₁₂ a₂₁ e X₁ Y₁ X₂ Y₂) = 0 := by
  dsimp only
  set Idz₁ := -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀
  set Idz₁c := -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀
  set Idz₂ := -(1 - R) * (U₂ - U₂⁻¹) * J - R * (W₂ - W₂⁻¹) * c₀
  set Idz₂c := -(1 - R) * (U₂ - U₂⁻¹) * J + R * (W₂ - W₂⁻¹) * c₀
  set f₁ := dkmF1 X₁ Y₁ X₂ Y₂; set f₂ := dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂
  set f₃ := dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂; set f₄ := dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂
  set g₁ := dkmG1 W₁ W₂ X₁ Y₁ X₂ Y₂; set g₂ := dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂
  set g₃ := dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂; set g₄ := dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ X₁ Y₁ X₂ Y₂
  set fp₁ := dkmF1 (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)
  set fp₂ := dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)
  set fp₃ := dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)
  set fp₄ := dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)
  set fm₁ := dkmF1 (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)
  set fm₂ := dkmF2 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)
  set fm₃ := dkmF3 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)
  set fm₄ := dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)
  set gp₁ := dkmG1 W₁ W₂ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)
  set gp₂ := dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)
  set gp₃ := dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)
  set gp₄ := dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) (U₂ * Y₂)
  set gm₁ := dkmG1 W₁ W₂ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)
  set gm₂ := dkmG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)
  set gm₃ := dkmG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)
  set gm₄ := dkmF4 a₁₁ a₂₂ a₁₂ a₂₁ (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) (U₂⁻¹ * Y₂)
  set dg₁ := dkmDG1 W₁ W₂ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂
  set dg₂ := dkmDG2 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂
  set dg₃ := dkmDG3 W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂
  set dg₄ := dkmD4 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂
  set df₁ := dkmDF1 Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂
  set df₂ := dkmDF2 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂
  set df₃ := dkmDF3 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂
  set df₄ := dkmD4 a₁₁ a₂₂ a₁₂ a₂₁ Idz₁ Idz₁c Idz₂ Idz₂c X₁ Y₁ X₂ Y₂
  have hgroup : (e * dg₁ + e ^ 2 * dg₂ + e ^ 3 * dg₃ + e ^ 4 * dg₄) *
          (1 + e * f₁ + e ^ 2 * f₂ + e ^ 3 * f₃ + e ^ 4 * f₄) -
        (e * df₁ + e ^ 2 * df₂ + e ^ 3 * df₃ + e ^ 4 * df₄) *
          (1 + e * g₁ + e ^ 2 * g₂ + e ^ 3 * g₃ + e ^ 4 * g₄) +
        (1 - R) * ((c₀ + J) * (1 + e * gp₁ + e ^ 2 * gp₂ + e ^ 3 * gp₃ + e ^ 4 * gp₄) *
            (1 + e * fm₁ + e ^ 2 * fm₂ + e ^ 3 * fm₃ + e ^ 4 * fm₄) +
          (c₀ - J) * (1 + e * gm₁ + e ^ 2 * gm₂ + e ^ 3 * gm₃ + e ^ 4 * gm₄) *
            (1 + e * fp₁ + e ^ 2 * fp₂ + e ^ 3 * fp₃ + e ^ 4 * fp₄) -
          2 * c₀ * (1 + e * g₁ + e ^ 2 * g₂ + e ^ 3 * g₃ + e ^ 4 * g₄) *
            (1 + e * f₁ + e ^ 2 * f₂ + e ^ 3 * f₃ + e ^ 4 * f₄)) =
      e * (dg₁ - df₁ + (1 - R) * ((c₀ + J) * (gp₁ + fm₁) + (c₀ - J) * (gm₁ + fp₁) -
        2 * c₀ * (g₁ + f₁))) +
      e ^ 2 * (dg₂ + dg₁ * f₁ - df₂ - df₁ * g₁ + (1 - R) * ((c₀ + J) * (gp₂ + gp₁ * fm₁ + fm₂) +
        (c₀ - J) * (gm₂ + gm₁ * fp₁ + fp₂) - 2 * c₀ * (g₂ + g₁ * f₁ + f₂))) +
      e ^ 3 * (dg₃ + dg₂ * f₁ + dg₁ * f₂ - df₃ - df₂ * g₁ - df₁ * g₂ +
        (1 - R) * ((c₀ + J) * (gp₃ + gp₁ * fm₂ + gp₂ * fm₁ + fm₃) +
          (c₀ - J) * (gm₃ + gm₁ * fp₂ + gm₂ * fp₁ + fp₃) -
          2 * c₀ * (g₃ + g₁ * f₂ + g₂ * f₁ + f₃))) +
      e ^ 4 * (dg₄ + dg₃ * f₁ + dg₂ * f₂ + dg₁ * f₃ - df₄ - df₃ * g₁ - df₂ * g₂ - df₁ * g₃ +
        (1 - R) * ((c₀ + J) * (gp₄ + gp₁ * fm₃ + gp₂ * fm₂ + gp₃ * fm₁ + fm₄) +
          (c₀ - J) * (gm₄ + gm₁ * fp₃ + gm₂ * fp₂ + gm₃ * fp₁ + fp₄) -
          2 * c₀ * (g₄ + g₁ * f₃ + g₂ * f₂ + g₃ * f₁ + f₄))) +
      e ^ 5 * (dg₄ * f₁ + dg₃ * f₂ + dg₂ * f₃ + dg₁ * f₄ -
          df₄ * g₁ - df₃ * g₂ - df₂ * g₃ - df₁ * g₄ +
        (1 - R) * ((c₀ + J) * (gp₁ * fm₄ + gp₂ * fm₃ + gp₃ * fm₂ + gp₄ * fm₁) +
          (c₀ - J) * (gm₁ * fp₄ + gm₂ * fp₃ + gm₃ * fp₂ + gm₄ * fp₁) -
          2 * c₀ * (g₁ * f₄ + g₂ * f₃ + g₃ * f₂ + g₄ * f₁))) +
      e ^ 6 * (dg₄ * f₂ + dg₃ * f₃ + dg₂ * f₄ - df₄ * g₂ - df₃ * g₃ - df₂ * g₄ +
        (1 - R) * ((c₀ + J) * (gp₂ * fm₄ + gp₃ * fm₃ + gp₄ * fm₂) +
          (c₀ - J) * (gm₂ * fp₄ + gm₃ * fp₃ + gm₄ * fp₂) -
          2 * c₀ * (g₂ * f₄ + g₃ * f₃ + g₄ * f₂))) +
      e ^ 7 * (dg₄ * f₃ + dg₃ * f₄ - df₄ * g₃ - df₃ * g₄ +
        (1 - R) * ((c₀ + J) * (gp₃ * fm₄ + gp₄ * fm₃) +
          (c₀ - J) * (gm₃ * fp₄ + gm₄ * fp₃) - 2 * c₀ * (g₃ * f₄ + g₄ * f₃))) +
      e ^ 8 * (dg₄ * f₄ - df₄ * g₄ +
        (1 - R) * ((c₀ + J) * (gp₄ * fm₄) + (c₀ - J) * (gm₄ * fp₄) -
          2 * c₀ * (g₄ * f₄))) := by ring
  rw [doubleKMPolyDG_eq_graded, doubleKMPolyDF_eq_graded, doubleKMPolyG_eq_graded,
    doubleKMPolyG_eq_graded, doubleKMPolyG_eq_graded, doubleKMPolyF_eq_graded,
    doubleKMPolyF_eq_graded, doubleKMPolyF_eq_graded]
  change (e * dg₁ + e ^ 2 * dg₂ + e ^ 3 * dg₃ + e ^ 4 * dg₄) *
        (1 + e * f₁ + e ^ 2 * f₂ + e ^ 3 * f₃ + e ^ 4 * f₄) -
      (e * df₁ + e ^ 2 * df₂ + e ^ 3 * df₃ + e ^ 4 * df₄) *
        (1 + e * g₁ + e ^ 2 * g₂ + e ^ 3 * g₃ + e ^ 4 * g₄) +
      (1 - R) * ((c₀ + J) * (1 + e * gp₁ + e ^ 2 * gp₂ + e ^ 3 * gp₃ + e ^ 4 * gp₄) *
          (1 + e * fm₁ + e ^ 2 * fm₂ + e ^ 3 * fm₃ + e ^ 4 * fm₄) +
        (c₀ - J) * (1 + e * gm₁ + e ^ 2 * gm₂ + e ^ 3 * gm₃ + e ^ 4 * gm₄) *
          (1 + e * fp₁ + e ^ 2 * fp₂ + e ^ 3 * fp₃ + e ^ 4 * fp₄) -
        2 * c₀ * (1 + e * g₁ + e ^ 2 * g₂ + e ^ 3 * g₃ + e ^ 4 * g₄) *
          (1 + e * f₁ + e ^ 2 * f₂ + e ^ 3 * f₃ + e ^ 4 * f₄)) = 0
  rw [hgroup]
  have hc₁ := doubleKM_H1_hc1 (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂) (c₀ := c₀) (J := J)
    hU₁ hU₂ hW₁ hW₂ hD₁ hD₂
  have hc₂ := doubleKM_H1_hc2 (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂) (c₀ := c₀) (J := J)
    hU₁ hU₂ hW₁ hW₂ hK₁₁ hK₂₂ hL₁₂ hL₁₂c hJ₁₂ hJ₁₂c
  have hc₃ := doubleKM_H1_hc3 (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂) (c₀ := c₀) (J := J)
    hU₁ hU₂ hW₁ hW₂ hD₁ hD₂ hQ₀₁₁₁ hQ₁₀₁₁ hd₀₁₁₁ hd₁₀₁₁ ha12p
  have hc₄ := doubleKM_H1_hc4 (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂) (c₀ := c₀) (J := J)
    hU₁ hU₂ hW₁ hW₂ hK₁₁ hK₂₂ hL₁₂ hL₁₂c hJ₁₂ hJ₁₂c hQ₁₁₁₁ hd₁₁₁₁
  have hc₅ := doubleKM_H1_hc5 (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂) (c₀ := c₀) (J := J)
    hU₁ hU₂ hW₁ hW₂ hD₁ hD₂ hQ₀₁₁₁ hQ₁₀₁₁ hd₀₁₁₁ hd₁₀₁₁ ha12p
  have hc₆ := doubleKM_H1_hc6 (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂) (c₀ := c₀) (J := J)
    hU₁ hU₂ hW₁ hW₂ hK₁₁ hK₂₂ hL₁₂ hL₁₂c hJ₁₂ hJ₁₂c
  have hc₇ := doubleKM_H1_hc7 (a₁₁ := a₁₁) (a₂₂ := a₂₂) (a₁₂ := a₁₂) (a₂₁ := a₂₁)
    (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂) (c₀ := c₀) (J := J) hU₁ hU₂ hW₁ hW₂ hD₁ hD₂
  have hc₈ : dg₄ * f₄ - df₄ * g₄ +
      (1 - R) * ((c₀ + J) * (gp₄ * fm₄) + (c₀ - J) * (gm₄ * fp₄) - 2 * c₀ * (g₄ * f₄)) = 0 := by
    simp only [dg₄, df₄, g₄, f₄, gp₄, fm₄, gm₄, fp₄, dkmD4, dkmF4]
    field_simp [hU₁, hU₂]; ring
  dsimp only at hc₁ hc₂ hc₃ hc₄ hc₅ hc₆ hc₇
  rw [hc₁, hc₂, hc₃, hc₄, hc₅, hc₆, hc₇, hc₈]
  ring

/-! ### Equal-wavenumber single-mode collapse decompositions -/

private lemma doubleKMPolyG_self {W a e x₁ y₁ x₂ y₂ : ℂ} (hW : W ≠ 0) :
    doubleKMPolyG W W a a 0 a e x₁ y₁ x₂ y₂ =
      1 - e * (W * (x₁ + x₂) + W⁻¹ * (y₁ + y₂)) + e ^ 2 * a * (x₁ + x₂) * (y₁ + y₂) := by
  rw [doubleKMPolyG_apply]; field_simp [hW]; ring

private lemma doubleKMPolyF_self {a e x₁ y₁ x₂ y₂ : ℂ} :
    doubleKMPolyF a a 0 a e x₁ y₁ x₂ y₂ =
      1 + e * ((x₁ + x₂) + (y₁ + y₂)) + e ^ 2 * a * (x₁ + x₂) * (y₁ + y₂) := by
  rw [doubleKMPolyF_apply]; ring

private lemma doubleKMPolyDG_self {W a e d₁ d₁c x₁ y₁ x₂ y₂ : ℂ} (hW : W ≠ 0) :
    doubleKMPolyDG W W a a 0 a e d₁ d₁c d₁ d₁c x₁ y₁ x₂ y₂ =
      -(e * (W * d₁ * (x₁ + x₂) + W⁻¹ * d₁c * (y₁ + y₂))) +
        e ^ 2 * a * (d₁ + d₁c) * (x₁ + x₂) * (y₁ + y₂) := by
  rw [doubleKMPolyDG_apply]; field_simp [hW]; ring

private lemma doubleKMPolyDF_self {a e d₁ d₁c x₁ y₁ x₂ y₂ : ℂ} :
    doubleKMPolyDF a a 0 a e d₁ d₁c d₁ d₁c x₁ y₁ x₂ y₂ =
      e * (d₁ * (x₁ + x₂) + d₁c * (y₁ + y₂)) +
        e ^ 2 * a * (d₁ + d₁c) * (x₁ + x₂) * (y₁ + y₂) := by
  rw [doubleKMPolyDF_apply]; ring

/-- Single-mode collapse decomposition for `H₂` at equal wavenumbers `k₁ = k₂` (`a₁₂ = 0`,
`a₂₁ = a₂₂ = a₁₁`). -/
theorem doubleKM_H2_self {R U W a X₁ Y₁ X₂ Y₂ e : ℂ}
    (hU : U ≠ 0) (hW : W ≠ 0)
    (hD : doubleKM_D R U W = 0) (hK : doubleKM_K11 R U W a = 0) :
    doubleKMPolyF a a 0 a e X₁ Y₁ X₂ Y₂ ^ 2 -
      R * (doubleKMPolyG W W a a 0 a e X₁ Y₁ X₂ Y₂ *
        doubleKMPolyG W W a a 0 a e Y₁ X₁ Y₂ X₂) -
      (1 - R) *
        (doubleKMPolyF a a 0 a e (U⁻¹ * X₁) (U⁻¹ * Y₁) (U⁻¹ * X₂) (U⁻¹ * Y₂) *
          doubleKMPolyF a a 0 a e (U * X₁) (U * Y₁) (U * X₂) (U * Y₂)) = 0 := by
  rw [doubleKMPolyF_self, doubleKMPolyF_self, doubleKMPolyF_self,
    doubleKMPolyG_self hW, doubleKMPolyG_self hW]
  rw [doubleKM_D_apply] at hD; rw [doubleKM_K11_apply] at hK
  set X := X₁ + X₂; set Y := Y₁ + Y₂
  have h1 : U⁻¹ * X₁ + U⁻¹ * X₂ = U⁻¹ * X := by dsimp only [X]; ring
  have h2 : U⁻¹ * Y₁ + U⁻¹ * Y₂ = U⁻¹ * Y := by dsimp only [Y]; ring
  have h3 : U * X₁ + U * X₂ = U * X := by dsimp only [X]; ring
  have h4 : U * Y₁ + U * Y₂ = U * Y := by dsimp only [Y]; ring
  rw [h1, h2, h3, h4]
  change (1 + e * (X + Y) + e ^ 2 * a * X * Y) ^ 2 -
      R * ((1 - e * (W * X + W⁻¹ * Y) + e ^ 2 * a * X * Y) *
        (1 - e * (W * Y + W⁻¹ * X) + e ^ 2 * a * Y * X)) -
      (1 - R) * ((1 + e * (U⁻¹ * X + U⁻¹ * Y) + e ^ 2 * a * (U⁻¹ * X) * (U⁻¹ * Y)) *
        (1 + e * (U * X + U * Y) + e ^ 2 * a * (U * X) * (U * Y))) = 0
  field_simp [hU, hW]
  linear_combination
    (U * W * e * (X + Y) * (1 + a * e ^ 2 * X * Y)) * hD + (e ^ 2 * X * Y) * hK

/-- Single-mode collapse decomposition for `H₁` at equal wavenumbers `k₁ = k₂` (`a₁₂ = 0`,
`a₂₁ = a₂₂ = a₁₁`). -/
theorem doubleKM_H1_self {R U W a X₁ Y₁ X₂ Y₂ e c₀ J : ℂ}
    (hU : U ≠ 0) (hW : W ≠ 0)
    (hD : doubleKM_D R U W = 0) (hK : doubleKM_K11 R U W a = 0) :
    let Idz := -(1 - R) * (U - U⁻¹) * J - R * (W - W⁻¹) * c₀
    let Idzc := -(1 - R) * (U - U⁻¹) * J + R * (W - W⁻¹) * c₀
    doubleKMPolyDG W W a a 0 a e Idz Idzc Idz Idzc X₁ Y₁ X₂ Y₂ *
        doubleKMPolyF a a 0 a e X₁ Y₁ X₂ Y₂ -
      doubleKMPolyDF a a 0 a e Idz Idzc Idz Idzc X₁ Y₁ X₂ Y₂ *
        doubleKMPolyG W W a a 0 a e X₁ Y₁ X₂ Y₂ +
      (1 - R) *
        ((c₀ + J) * doubleKMPolyG W W a a 0 a e (U * X₁) (U * Y₁) (U * X₂) (U * Y₂) *
            doubleKMPolyF a a 0 a e (U⁻¹ * X₁) (U⁻¹ * Y₁) (U⁻¹ * X₂) (U⁻¹ * Y₂) +
          (c₀ - J) *
            doubleKMPolyG W W a a 0 a e (U⁻¹ * X₁) (U⁻¹ * Y₁) (U⁻¹ * X₂) (U⁻¹ * Y₂) *
            doubleKMPolyF a a 0 a e (U * X₁) (U * Y₁) (U * X₂) (U * Y₂) -
          2 * c₀ * doubleKMPolyG W W a a 0 a e X₁ Y₁ X₂ Y₂ *
            doubleKMPolyF a a 0 a e X₁ Y₁ X₂ Y₂) = 0 := by
  dsimp only
  rw [doubleKMPolyDG_self hW, doubleKMPolyDF_self, doubleKMPolyF_self, doubleKMPolyF_self,
    doubleKMPolyF_self, doubleKMPolyG_self hW, doubleKMPolyG_self hW, doubleKMPolyG_self hW]
  rw [doubleKM_D_apply] at hD; rw [doubleKM_K11_apply] at hK
  set Idz := -(1 - R) * (U - U⁻¹) * J - R * (W - W⁻¹) * c₀
  set Idzc := -(1 - R) * (U - U⁻¹) * J + R * (W - W⁻¹) * c₀
  set X := X₁ + X₂; set Y := Y₁ + Y₂
  have h1 : U⁻¹ * X₁ + U⁻¹ * X₂ = U⁻¹ * X := by dsimp only [X]; ring
  have h2 : U⁻¹ * Y₁ + U⁻¹ * Y₂ = U⁻¹ * Y := by dsimp only [Y]; ring
  have h3 : U * X₁ + U * X₂ = U * X := by dsimp only [X]; ring
  have h4 : U * Y₁ + U * Y₂ = U * Y := by dsimp only [Y]; ring
  rw [h1, h2, h3, h4]
  change (-(e * (W * Idz * X + W⁻¹ * Idzc * Y)) + e ^ 2 * a * (Idz + Idzc) * X * Y) *
        (1 + e * (X + Y) + e ^ 2 * a * X * Y) -
      (e * (Idz * X + Idzc * Y) + e ^ 2 * a * (Idz + Idzc) * X * Y) *
        (1 - e * (W * X + W⁻¹ * Y) + e ^ 2 * a * X * Y) +
      (1 - R) * ((c₀ + J) * (1 - e * (W * (U * X) + W⁻¹ * (U * Y)) +
            e ^ 2 * a * (U * X) * (U * Y)) *
          (1 + e * (U⁻¹ * X + U⁻¹ * Y) + e ^ 2 * a * (U⁻¹ * X) * (U⁻¹ * Y)) +
        (c₀ - J) * (1 - e * (W * (U⁻¹ * X) + W⁻¹ * (U⁻¹ * Y)) +
            e ^ 2 * a * (U⁻¹ * X) * (U⁻¹ * Y)) *
          (1 + e * (U * X + U * Y) + e ^ 2 * a * (U * X) * (U * Y)) -
        2 * c₀ * (1 - e * (W * X + W⁻¹ * Y) + e ^ 2 * a * X * Y) *
          (1 + e * (X + Y) + e ^ 2 * a * X * Y)) = 0
  dsimp only [Idz, Idzc]
  field_simp [hU, hW]
  linear_combination
    (c₀ * U * e * (W * X - Y) * (W - 1) * (1 + a * e ^ 2 * X * Y)) * hD +
    (-2 * c₀ * e ^ 2 * X * Y) * hK

end Papers.arxiv_2606_05123

end
