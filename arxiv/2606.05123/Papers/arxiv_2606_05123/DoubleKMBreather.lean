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

public import Papers.arxiv_2606_05123.KMBreather

/-!
# Double Kuznetsov–Ma Breathers (`Sec. 2.4`)

This module formalizes the fourth-order Hirota two-breather (double Kuznetsov–Ma breather)
solution of the scalar defocusing Ablowitz–Ladik equation on a small plane-wave background
`0 < ρ < 1` (`arXiv:2606.05123v1`, Section 2.4), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.doubleKMA11`, `doubleKMA22`, `doubleKMA12Num`, `doubleKMA12Den`,
  `doubleKMA12`, `doubleKMA21Num`, `doubleKMA21Den`, `doubleKMA21`: second-order interaction
  coefficients, strict denominator negativity, and factored rational representations.
* `Papers.arxiv_2606_05123.doubleKMZ`, `doubleKMG1`, `doubleKMF1`, `doubleKMG2`, `doubleKMF2`,
  `doubleKMG3`, `doubleKMF3`, `doubleKMG4`, `doubleKMF4`, `doubleKMG`, `doubleKMF`, `doubleKMFRaw`,
  `doubleKMSol`: fourth-order Hirota polynomials, real denominator equivalence, and exact time
  derivatives.
* Continued in `Papers.arxiv_2606_05123.DoubleKMBilinear` (`scalarHirotaH1_doubleKMHirota`,
  `scalarHirotaH2_doubleKMHirota`, `isDefocusingALAt_doubleKMSol`) and
  `Papers.arxiv_2606_05123.DoubleKMRegularity` (global lattice regularity `IsDefocusingAL` for
  Fig. 5).

## Source correspondence

* `paper.tex:766-818`: `doubleKMA11`, `doubleKMA22`, `doubleKMA12`, `doubleKMA21`,
  `doubleKMZ`, `doubleKMG1`–`doubleKMG4`, `doubleKMF1`–`doubleKMF4`, `doubleKMG`, `doubleKMF`,
  `doubleKMSol` (bilinear verification in `DoubleKMBilinear`).
* `paper.tex:819-827` (Fig. 5): global lattice regularity in `DoubleKMRegularity`.
-/

public section

namespace Papers.arxiv_2606_05123

open Complex

/-! ### Section 1: Interaction coefficients, denominator negativity, and factored forms -/

/-- Self-interaction coefficient `a₁₁ = -sinh² φ₁ / cosh²(k₁ / 2)` for the first KM mode. -/
noncomputable def doubleKMA11 (ρ k₁ : ℝ) : ℝ := kmA11 ρ k₁

@[simp] theorem doubleKMA11_apply (ρ k₁ : ℝ) : doubleKMA11 ρ k₁ = kmA11 ρ k₁ := by rfl

/-- Self-interaction coefficient `a₂₂ = -sinh² φ₂ / cosh²(k₂ / 2)` for the second KM mode. -/
noncomputable def doubleKMA22 (ρ k₂ : ℝ) : ℝ := kmA11 ρ k₂

@[simp] theorem doubleKMA22_apply (ρ k₂ : ℝ) : doubleKMA22 ρ k₂ = kmA11 ρ k₂ := by rfl

/-- Numerator `1 - ρ² cosh(2(φ₁ - φ₂)) - (1 - ρ²) cosh(k₁ - k₂)` of `-a₁₂`. -/
noncomputable def doubleKMA12Num (ρ k₁ k₂ : ℝ) : ℝ :=
  1 - ρ ^ 2 * Real.cosh (2 * (kmPhi ρ k₁ - kmPhi ρ k₂)) - (1 - ρ ^ 2) * Real.cosh (k₁ - k₂)

@[simp] theorem doubleKMA12Num_apply (ρ k₁ k₂ : ℝ) :
    doubleKMA12Num ρ k₁ k₂ =
      1 - ρ ^ 2 * Real.cosh (2 * (kmPhi ρ k₁ - kmPhi ρ k₂)) -
        (1 - ρ ^ 2) * Real.cosh (k₁ - k₂) := by rfl

/-- Denominator `1 - ρ² cosh(2(φ₁ + φ₂)) - (1 - ρ²) cosh(k₁ + k₂)` of `a₁₂`. -/
noncomputable def doubleKMA12Den (ρ k₁ k₂ : ℝ) : ℝ :=
  1 - ρ ^ 2 * Real.cosh (2 * (kmPhi ρ k₁ + kmPhi ρ k₂)) - (1 - ρ ^ 2) * Real.cosh (k₁ + k₂)

@[simp] theorem doubleKMA12Den_apply (ρ k₁ k₂ : ℝ) :
    doubleKMA12Den ρ k₁ k₂ =
      1 - ρ ^ 2 * Real.cosh (2 * (kmPhi ρ k₁ + kmPhi ρ k₂)) -
        (1 - ρ ^ 2) * Real.cosh (k₁ + k₂) := by rfl

/-- Cross-interaction coefficient `a₁₂` of the double KM breather. -/
noncomputable def doubleKMA12 (ρ k₁ k₂ : ℝ) : ℝ :=
  -(doubleKMA12Num ρ k₁ k₂) / doubleKMA12Den ρ k₁ k₂

@[simp] theorem doubleKMA12_apply (ρ k₁ k₂ : ℝ) :
    doubleKMA12 ρ k₁ k₂ = -(doubleKMA12Num ρ k₁ k₂) / doubleKMA12Den ρ k₁ k₂ := by rfl

/-- Numerator `1 - ρ² cosh(2(φ₁ + φ₂)) - (1 - ρ²) cosh(k₁ - k₂)` of `-a₂₁`. -/
noncomputable def doubleKMA21Num (ρ k₁ k₂ : ℝ) : ℝ :=
  1 - ρ ^ 2 * Real.cosh (2 * (kmPhi ρ k₁ + kmPhi ρ k₂)) - (1 - ρ ^ 2) * Real.cosh (k₁ - k₂)

@[simp] theorem doubleKMA21Num_apply (ρ k₁ k₂ : ℝ) :
    doubleKMA21Num ρ k₁ k₂ =
      1 - ρ ^ 2 * Real.cosh (2 * (kmPhi ρ k₁ + kmPhi ρ k₂)) -
        (1 - ρ ^ 2) * Real.cosh (k₁ - k₂) := by rfl

/-- Denominator `1 - ρ² cosh(2(φ₁ - φ₂)) - (1 - ρ²) cosh(k₁ + k₂)` of `a₂₁`. -/
noncomputable def doubleKMA21Den (ρ k₁ k₂ : ℝ) : ℝ :=
  1 - ρ ^ 2 * Real.cosh (2 * (kmPhi ρ k₁ - kmPhi ρ k₂)) - (1 - ρ ^ 2) * Real.cosh (k₁ + k₂)

@[simp] theorem doubleKMA21Den_apply (ρ k₁ k₂ : ℝ) :
    doubleKMA21Den ρ k₁ k₂ =
      1 - ρ ^ 2 * Real.cosh (2 * (kmPhi ρ k₁ - kmPhi ρ k₂)) -
        (1 - ρ ^ 2) * Real.cosh (k₁ + k₂) := by rfl

/-- Cross-interaction coefficient `a₂₁` of the double KM breather. -/
noncomputable def doubleKMA21 (ρ k₁ k₂ : ℝ) : ℝ :=
  -(doubleKMA21Num ρ k₁ k₂) / doubleKMA21Den ρ k₁ k₂

@[simp] theorem doubleKMA21_apply (ρ k₁ k₂ : ℝ) :
    doubleKMA21 ρ k₁ k₂ = -(doubleKMA21Num ρ k₁ k₂) / doubleKMA21Den ρ k₁ k₂ := by rfl

/-- Strict negativity `doubleKMA11 ρ k₁ < 0` when `1 < kmDelta ρ k₁`. -/
theorem doubleKMA11_neg {ρ k₁ : ℝ} (hδ₁ : 1 < kmDelta ρ k₁) : doubleKMA11 ρ k₁ < 0 :=
  kmA11_neg hδ₁

/-- Strict negativity `doubleKMA22 ρ k₂ < 0` when `1 < kmDelta ρ k₂`. -/
theorem doubleKMA22_neg {ρ k₂ : ℝ} (hδ₂ : 1 < kmDelta ρ k₂) : doubleKMA22 ρ k₂ < 0 :=
  kmA11_neg hδ₂

private lemma doubleKM_den_lt_zero {ρ k₁ k₂ ψ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    1 - ρ ^ 2 * Real.cosh (2 * ψ) - (1 - ρ ^ 2) * Real.cosh (k₁ + k₂) < 0 := by
  have hc2 : Real.cosh (2 * ψ) = 2 * Real.cosh ψ ^ 2 - 1 := by
    linarith [Real.cosh_two_mul ψ, Real.cosh_sq_sub_sinh_sq ψ]
  have hk2 : Real.cosh (k₁ + k₂) = 2 * Real.sinh ((k₁ + k₂) / 2) ^ 2 + 1 := by
    have h1 := Real.cosh_two_mul ((k₁ + k₂) / 2)
    rw [show 2 * ((k₁ + k₂) / 2) = k₁ + k₂ by ring] at h1
    linarith [h1, Real.cosh_sq_sub_sinh_sq ((k₁ + k₂) / 2)]
  have hcosh_ge : 1 ≤ Real.cosh ψ ^ 2 := by nlinarith [Real.one_le_cosh ψ]
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith
  have hsh1 : Real.sinh (k₁ / 2) < Real.sinh ((k₁ + k₂) / 2) := Real.sinh_strictMono (by linarith)
  have hsh2 : Real.sinh (k₂ / 2) < Real.sinh ((k₁ + k₂) / 2) := Real.sinh_strictMono (by linarith)
  have hsh1_pos : 0 < Real.sinh (k₁ / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hsh2_pos : 0 < Real.sinh (k₂ / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hdisp1 : (1 - ρ ^ 2) * Real.sinh (k₁ / 2) ^ 2 = ρ ^ 2 * kmDelta ρ k₁ ^ 2 := by
    rw [km_dispersion_sq hρ0 hρ1 hδ₁, cosh_kmPhi hδ₁]
  have hdisp2 : (1 - ρ ^ 2) * Real.sinh (k₂ / 2) ^ 2 = ρ ^ 2 * kmDelta ρ k₂ ^ 2 := by
    rw [km_dispersion_sq hρ0 hρ1 hδ₂, cosh_kmPhi hδ₂]
  have hsq1 : (1 - ρ ^ 2) * Real.sinh (k₁ / 2) ^ 2 <
      (1 - ρ ^ 2) * Real.sinh ((k₁ + k₂) / 2) ^ 2 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsh1 hsh1_pos.le two_ne_zero) h1m
  have hsq2 : (1 - ρ ^ 2) * Real.sinh (k₂ / 2) ^ 2 <
      (1 - ρ ^ 2) * Real.sinh ((k₁ + k₂) / 2) ^ 2 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsh2 hsh2_pos.le two_ne_zero) h1m
  have hrho_lt : ρ ^ 2 < (1 - ρ ^ 2) * Real.sinh (k₁ / 2) ^ 2 := by
    have hk1_sq : (1 : ℝ) < kmDelta ρ k₁ ^ 2 := by nlinarith
    rw [hdisp1]
    exact lt_mul_of_one_lt_right (pow_pos hρ0 2) hk1_sq
  have havg : 2 * ρ ^ 2 < 2 * ((1 - ρ ^ 2) * Real.sinh ((k₁ + k₂) / 2) ^ 2) := by
    linarith [hsq1, hrho_lt]
  rw [hc2, hk2]
  nlinarith [pow_pos hρ0 2]

/-- Strict negativity `doubleKMA12Den ρ k₁ k₂ < 0` on the supercritical KM domain. -/
theorem doubleKMA12Den_neg {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    doubleKMA12Den ρ k₁ k₂ < 0 :=
  doubleKM_den_lt_zero hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂

/-- Nonvanishing of `doubleKMA12Den ρ k₁ k₂` on the supercritical KM domain. -/
theorem doubleKMA12Den_ne_zero {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    doubleKMA12Den ρ k₁ k₂ ≠ 0 :=
  (doubleKMA12Den_neg hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂).ne

/-- Strict negativity `doubleKMA21Den ρ k₁ k₂ < 0` on the supercritical KM domain. -/
theorem doubleKMA21Den_neg {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    doubleKMA21Den ρ k₁ k₂ < 0 :=
  doubleKM_den_lt_zero hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂

/-- Nonvanishing of `doubleKMA21Den ρ k₁ k₂` on the supercritical KM domain. -/
theorem doubleKMA21Den_ne_zero {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    doubleKMA21Den ρ k₁ k₂ ≠ 0 :=
  (doubleKMA21Den_neg hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂).ne

private lemma kmPhi_lt_kmPhi_of_lt {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂) (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    kmPhi ρ k₁ < kmPhi ρ k₂ := by
  have hsh : Real.sinh (k₁ / 2) < Real.sinh (k₂ / 2) := Real.sinh_strictMono (by linarith)
  have hdel : kmDelta ρ k₁ < kmDelta ρ k₂ := by
    rw [kmDelta_apply, kmDelta_apply, abs_of_pos hk₁, abs_of_pos (by linarith)]
    exact mul_lt_mul_of_pos_left hsh (div_pos (Real.sqrt_pos.mpr (by nlinarith)) hρ0)
  rw [← cosh_kmPhi hδ₁, ← cosh_kmPhi hδ₂] at hdel
  have habs := Real.cosh_lt_cosh.mp hdel
  rwa [abs_of_pos (kmPhi_pos hδ₁), abs_of_pos (kmPhi_pos hδ₂)] at habs

private lemma doubleKM_disp_poly {ρ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 1 < kmDelta ρ k) :
    let U : ℝ := Real.exp k
    let W : ℝ := Real.exp (2 * kmPhi ρ k)
    ρ ^ 2 * ((U + W) * (U * W + 1)) = W * (U - 1) ^ 2 := by
  intro U W
  have hdisp := km_dispersion_sq hρ0 hρ1 hδ
  set u := Real.exp (k / 2)
  set w := Real.exp (kmPhi ρ k)
  have hu_ne : u ≠ 0 := Real.exp_ne_zero _
  have hw_ne : w ≠ 0 := Real.exp_ne_zero _
  have hu2 : u ^ 2 = U := by rw [sq, ← Real.exp_add, add_halves]
  have hw2 : w ^ 2 = W := by rw [sq, ← Real.exp_add, ← two_mul]
  rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg] at hdisp
  change (1 - ρ ^ 2) * ((u - u⁻¹) / 2) ^ 2 = ρ ^ 2 * ((w + w⁻¹) / 2) ^ 2 at hdisp
  have hmul := congrArg (· * (4 * u ^ 2 * w ^ 2)) hdisp
  have h1 : (1 - ρ ^ 2) * ((u - u⁻¹) / 2) ^ 2 * (4 * u ^ 2 * w ^ 2) =
      (1 - ρ ^ 2) * w ^ 2 * (u ^ 2 - 1) ^ 2 := by
    field_simp [hu_ne]; ring
  have h2 : ρ ^ 2 * ((w + w⁻¹) / 2) ^ 2 * (4 * u ^ 2 * w ^ 2) =
      ρ ^ 2 * u ^ 2 * (w ^ 2 + 1) ^ 2 := by
    field_simp [hw_ne]; ring
  rw [h1, h2, hu2, hw2] at hmul
  linear_combination -hmul

private lemma doubleKM_a11_poly (ρ k : ℝ) :
    let U : ℝ := Real.exp k
    let W : ℝ := Real.exp (2 * kmPhi ρ k)
    kmA11 ρ k * W * (U + 1) ^ 2 = -U * (W - 1) ^ 2 := by
  intro U W
  set u := Real.exp (k / 2)
  set w := Real.exp (kmPhi ρ k)
  have hu_ne : u ≠ 0 := Real.exp_ne_zero _
  have hw_ne : w ≠ 0 := Real.exp_ne_zero _
  have hu2 : u ^ 2 = U := by rw [sq, ← Real.exp_add, add_halves]
  have hw2 : w ^ 2 = W := by rw [sq, ← Real.exp_add, ← two_mul]
  rw [kmA11_apply, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  change -((w - w⁻¹) / 2) ^ 2 / ((u + u⁻¹) / 2) ^ 2 * W * (U + 1) ^ 2 = -U * (W - 1) ^ 2
  rw [← hu2, ← hw2]
  field_simp [hu_ne, hw_ne, (show 0 < u ^ 2 + 1 by positivity).ne']

private lemma doubleKM_a12_alg {R U₁ U₂ W₁ Z₂ : ℝ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (hA₁ : (U₁ + W₁) * (U₁ * W₁ + 1) ≠ 0)
    (hR₁ : R * ((U₁ + W₁) * (U₁ * W₁ + 1)) = W₁ * (U₁ - 1) ^ 2)
    (hR₂ : R * ((U₂ + Z₂) * (U₂ * Z₂ + 1)) = Z₂ * (U₂ - 1) ^ 2)
    (hRne : R ≠ 0) :
    let num12 := 1 - R * ((Z₂ / W₁ + W₁ / Z₂) / 2) - (1 - R) * ((U₁ / U₂ + U₂ / U₁) / 2)
    let den12 := 1 - R * ((Z₂ * W₁ + (Z₂ * W₁)⁻¹) / 2) - (1 - R) * ((U₁ * U₂ + (U₁ * U₂)⁻¹) / 2)
    den12 * (U₁ - U₂) * (W₁ - Z₂) = num12 * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1) := by
  intro num12 den12
  have helim : ((U₁ + W₁) * (U₁ * W₁ + 1)) * (Z₂ * (U₂ - 1) ^ 2) -
      ((U₂ + Z₂) * (U₂ * Z₂ + 1)) * (W₁ * (U₁ - 1) ^ 2) = 0 := by
    apply mul_left_cancel₀ hRne
    rw [mul_zero]
    linear_combination (Z₂ * (U₂ - 1) ^ 2) * hR₁ - (W₁ * (U₁ - 1) ^ 2) * hR₂
  have hD : 2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hU₁) hU₂)
      hW₁) hZ₂) hA₁
  have h1 : (Z₂ * W₁ + (Z₂ * W₁)⁻¹) * (Z₂ * W₁) = Z₂ ^ 2 * W₁ ^ 2 + 1 := by
    rw [add_mul, inv_mul_cancel₀ (mul_ne_zero hZ₂ hW₁)]; ring
  have h2 : (U₁ * U₂ + (U₁ * U₂)⁻¹) * (U₁ * U₂) = U₁ ^ 2 * U₂ ^ 2 + 1 := by
    rw [add_mul, inv_mul_cancel₀ (mul_ne_zero hU₁ hU₂)]; ring
  have h3 : (Z₂ / W₁ + W₁ / Z₂) * (W₁ * Z₂) = Z₂ ^ 2 + W₁ ^ 2 := by
    calc (Z₂ / W₁ + W₁ / Z₂) * (W₁ * Z₂) = Z₂ * (Z₂ / W₁ * W₁) + W₁ * (W₁ / Z₂ * Z₂) := by ring
      _ = Z₂ ^ 2 + W₁ ^ 2 := by rw [div_mul_cancel₀ _ hW₁, div_mul_cancel₀ _ hZ₂]; ring
  have h4 : (U₁ / U₂ + U₂ / U₁) * (U₁ * U₂) = U₁ ^ 2 + U₂ ^ 2 := by
    calc (U₁ / U₂ + U₂ / U₁) * (U₁ * U₂) = U₁ * (U₁ / U₂ * U₂) + U₂ * (U₂ / U₁ * U₁) := by ring
      _ = U₁ ^ 2 + U₂ ^ 2 := by rw [div_mul_cancel₀ _ hU₂, div_mul_cancel₀ _ hU₁]; ring
  apply mul_right_cancel₀ hD
  dsimp only [num12, den12]
  have hL : (1 - R * ((Z₂ * W₁ + (Z₂ * W₁)⁻¹) / 2) -
        (1 - R) * ((U₁ * U₂ + (U₁ * U₂)⁻¹) / 2)) * (U₁ - U₂) * (W₁ - Z₂) *
      (2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1))) =
      (2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1)) -
        W₁ * (U₁ - 1) ^ 2 * (Z₂ ^ 2 * W₁ ^ 2 + 1) * U₁ * U₂ -
        ((U₁ + W₁) * (U₁ * W₁ + 1) - W₁ * (U₁ - 1) ^ 2) *
          (U₁ ^ 2 * U₂ ^ 2 + 1) * W₁ * Z₂) * (U₁ - U₂) * (W₁ - Z₂) := by
    calc _ = (2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1)) -
            (R * ((U₁ + W₁) * (U₁ * W₁ + 1))) * ((Z₂ * W₁ + (Z₂ * W₁)⁻¹) * (Z₂ * W₁)) * U₁ * U₂ -
            ((U₁ + W₁) * (U₁ * W₁ + 1) - R * ((U₁ + W₁) * (U₁ * W₁ + 1))) *
              ((U₁ * U₂ + (U₁ * U₂)⁻¹) * (U₁ * U₂)) * W₁ * Z₂) * (U₁ - U₂) * (W₁ - Z₂) := by ring
      _ = _ := by rw [hR₁, h1, h2]
  have hRhs : (1 - R * ((Z₂ / W₁ + W₁ / Z₂) / 2) -
        (1 - R) * ((U₁ / U₂ + U₂ / U₁) / 2)) * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1) *
      (2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1))) =
      (2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1)) -
        W₁ * (U₁ - 1) ^ 2 * (Z₂ ^ 2 + W₁ ^ 2) * U₁ * U₂ -
        ((U₁ + W₁) * (U₁ * W₁ + 1) - W₁ * (U₁ - 1) ^ 2) *
          (U₁ ^ 2 + U₂ ^ 2) * W₁ * Z₂) * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1) := by
    calc _ = (2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1)) -
            (R * ((U₁ + W₁) * (U₁ * W₁ + 1))) * ((Z₂ / W₁ + W₁ / Z₂) * (W₁ * Z₂)) * U₁ * U₂ -
            ((U₁ + W₁) * (U₁ * W₁ + 1) - R * ((U₁ + W₁) * (U₁ * W₁ + 1))) *
              ((U₁ / U₂ + U₂ / U₁) * (U₁ * U₂)) * W₁ * Z₂) * (U₁ * U₂ - 1) *
            (W₁ * Z₂ - 1) := by ring
      _ = _ := by rw [hR₁, h3, h4]
  rw [hL, hRhs]
  linear_combination
    U₁ * W₁ * (U₁ * U₂ * W₁ - U₁ * U₂ * Z₂ - U₁ * W₁ * Z₂ + U₁ +
      U₂ * W₁ * Z₂ - U₂ - W₁ + Z₂) * helim

private lemma cosh_diff_sum_exp (a b : ℝ) :
    Real.cosh (a - b) = (Real.exp a / Real.exp b + Real.exp b / Real.exp a) / 2 ∧
      Real.cosh (a + b) = (Real.exp a * Real.exp b + (Real.exp a * Real.exp b)⁻¹) / 2 :=
  ⟨by rw [Real.cosh_eq, Real.exp_sub, neg_sub, Real.exp_sub],
    by rw [Real.cosh_eq, Real.exp_neg, Real.exp_add]⟩

/-- Factored rational form of `doubleKMA12 ρ k₁ k₂` in `Uⱼ = exp kⱼ`, `Wⱼ = exp(2 φⱼ)`. -/
theorem doubleKMA12_eq_factored {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    doubleKMA12 ρ k₁ k₂ =
      -((Real.exp k₁ - Real.exp k₂) *
          (Real.exp (2 * kmPhi ρ k₁) - Real.exp (2 * kmPhi ρ k₂))) /
        ((Real.exp k₁ * Real.exp k₂ - 1) *
          (Real.exp (2 * kmPhi ρ k₁) * Real.exp (2 * kmPhi ρ k₂) - 1)) := by
  set U₁ := Real.exp k₁; set U₂ := Real.exp k₂
  set W₁ := Real.exp (2 * kmPhi ρ k₁); set W₂ := Real.exp (2 * kmPhi ρ k₂)
  have hA₁ : (U₁ + W₁) * (U₁ * W₁ + 1) ≠ 0 := by positivity
  have halg := doubleKM_a12_alg (R := ρ ^ 2) (U₁ := U₁) (U₂ := U₂) (W₁ := W₁) (Z₂ := W₂)
    (Real.exp_pos _).ne' (Real.exp_pos _).ne' (Real.exp_pos _).ne' (Real.exp_pos _).ne' hA₁
    (doubleKM_disp_poly hρ0 hρ1 hδ₁) (doubleKM_disp_poly hρ0 hρ1 hδ₂) (pow_ne_zero 2 hρ0.ne')
  dsimp only at halg
  have hcφ := cosh_diff_sum_exp (2 * kmPhi ρ k₁) (2 * kmPhi ρ k₂)
  have hck := cosh_diff_sum_exp k₁ k₂
  have hnum : doubleKMA12Num ρ k₁ k₂ =
      1 - ρ ^ 2 * ((W₂ / W₁ + W₁ / W₂) / 2) - (1 - ρ ^ 2) * ((U₁ / U₂ + U₂ / U₁) / 2) := by
    rw [doubleKMA12Num_apply, mul_sub, hcφ.1, hck.1]; ring
  have hden : doubleKMA12Den ρ k₁ k₂ =
      1 - ρ ^ 2 * ((W₂ * W₁ + (W₂ * W₁)⁻¹) / 2) -
        (1 - ρ ^ 2) * ((U₁ * U₂ + (U₁ * U₂)⁻¹) / 2) := by
    rw [doubleKMA12Den_apply, mul_add, hcφ.2, hck.2]; ring
  have hUU_ne : U₁ * U₂ - 1 ≠ 0 := by
    have : 1 < U₁ * U₂ := by rw [← Real.exp_add]; exact Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  have hWW_ne : W₁ * W₂ - 1 ≠ 0 := by
    have : 1 < W₁ * W₂ := by
      rw [← Real.exp_add]
      exact Real.one_lt_exp_iff.mpr (by linarith [kmPhi_pos hδ₁, kmPhi_pos hδ₂])
    linarith
  rw [doubleKMA12_apply, div_eq_div_iff (doubleKMA12Den_ne_zero hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂)
    (mul_ne_zero hUU_ne hWW_ne), hnum, hden]
  linear_combination halg

/-- Factored rational form of `doubleKMA21 ρ k₁ k₂` in `Uⱼ = exp kⱼ`, `Wⱼ = exp(2 φⱼ)` when
`k₁ ≠ k₂`. -/
theorem doubleKMA21_eq_factored {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk_ne : k₁ ≠ k₂) :
    doubleKMA21 ρ k₁ k₂ =
      -((Real.exp k₁ - Real.exp k₂) *
          (Real.exp (2 * kmPhi ρ k₁) * Real.exp (2 * kmPhi ρ k₂) - 1)) /
        ((Real.exp k₁ * Real.exp k₂ - 1) *
          (Real.exp (2 * kmPhi ρ k₁) - Real.exp (2 * kmPhi ρ k₂))) := by
  set U₁ := Real.exp k₁; set U₂ := Real.exp k₂
  set W₁ := Real.exp (2 * kmPhi ρ k₁); set W₂ := Real.exp (2 * kmPhi ρ k₂)
  set Z₂ := W₂⁻¹
  have hW₁_pos : 0 < W₁ := Real.exp_pos _; have hW₂_pos : 0 < W₂ := Real.exp_pos _
  have hR₂ : ρ ^ 2 * ((U₂ + Z₂) * (U₂ * Z₂ + 1)) = Z₂ * (U₂ - 1) ^ 2 := by
    have h : ρ ^ 2 * ((U₂ + W₂) * (U₂ * W₂ + 1)) = W₂ * (U₂ - 1) ^ 2 :=
      doubleKM_disp_poly hρ0 hρ1 hδ₂
    apply mul_left_cancel₀ (pow_ne_zero 2 hW₂_pos.ne')
    calc W₂ ^ 2 * (ρ ^ 2 * ((U₂ + Z₂) * (U₂ * Z₂ + 1)))
        = ρ ^ 2 * ((W₂ * (U₂ + Z₂)) * (W₂ * (U₂ * Z₂ + 1))) := by ring
      _ = ρ ^ 2 * ((U₂ * W₂ + 1) * (U₂ + W₂)) := by
          dsimp only [Z₂]; field_simp [hW₂_pos.ne']
      _ = W₂ * (U₂ - 1) ^ 2 := by rw [← h]; ring
      _ = W₂ ^ 2 * (Z₂ * (U₂ - 1) ^ 2) := by dsimp only [Z₂]; field_simp [hW₂_pos.ne']
  have halg := doubleKM_a12_alg (R := ρ ^ 2) (U₁ := U₁) (U₂ := U₂) (W₁ := W₁) (Z₂ := Z₂)
    (Real.exp_pos _).ne' (Real.exp_pos _).ne' hW₁_pos.ne' (inv_pos.mpr hW₂_pos).ne'
    (by positivity) (doubleKM_disp_poly hρ0 hρ1 hδ₁) hR₂ (pow_ne_zero 2 hρ0.ne')
  dsimp only at halg
  have hcφ := cosh_diff_sum_exp (2 * kmPhi ρ k₁) (2 * kmPhi ρ k₂)
  have hck := cosh_diff_sum_exp k₁ k₂
  have hnum : doubleKMA21Num ρ k₁ k₂ =
      1 - ρ ^ 2 * ((Z₂ / W₁ + W₁ / Z₂) / 2) - (1 - ρ ^ 2) * ((U₁ / U₂ + U₂ / U₁) / 2) := by
    rw [doubleKMA21Num_apply, mul_add, hcφ.2, hck.1]
    dsimp only [Z₂, W₁, W₂, U₁, U₂]; field_simp [(Real.exp_pos _).ne']; ring
  have hden : doubleKMA21Den ρ k₁ k₂ =
      1 - ρ ^ 2 * ((Z₂ * W₁ + (Z₂ * W₁)⁻¹) / 2) -
        (1 - ρ ^ 2) * ((U₁ * U₂ + (U₁ * U₂)⁻¹) / 2) := by
    rw [doubleKMA21Den_apply, mul_sub, hcφ.1, hck.2]
    dsimp only [Z₂, W₁, W₂, U₁, U₂]; field_simp [(Real.exp_pos _).ne']
  have hUU_ne : U₁ * U₂ - 1 ≠ 0 := by
    have : 1 < U₁ * U₂ := by rw [← Real.exp_add]; exact Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  have hWW_ne : W₁ - W₂ ≠ 0 := by
    intro h0
    have hphi : 2 * kmPhi ρ k₁ = 2 * kmPhi ρ k₂ := Real.exp_injective (sub_eq_zero.mp h0)
    have hphi' : kmPhi ρ k₁ = kmPhi ρ k₂ := by linarith
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact (kmPhi_lt_kmPhi_of_lt hρ0 hρ1 hδ₁ hδ₂ hk₁ hlt).ne hphi'
    · exact (kmPhi_lt_kmPhi_of_lt hρ0 hρ1 hδ₂ hδ₁ hk₂ hgt).ne' hphi'
  rw [doubleKMA21_apply, div_eq_div_iff (doubleKMA21Den_ne_zero hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂)
    (mul_ne_zero hUU_ne hWW_ne), hnum, hden]
  dsimp only [Z₂] at halg ⊢
  have h1 : (W₁ - W₂⁻¹) * W₂ = W₁ * W₂ - 1 := by field_simp [hW₂_pos.ne']
  have h2 : (W₁ * W₂⁻¹ - 1) * W₂ = W₁ - W₂ := by field_simp [hW₂_pos.ne']
  apply mul_left_cancel₀ hW₂_pos.ne'
  calc W₂ * (-(1 - ρ ^ 2 * ((W₂⁻¹ / W₁ + W₁ / W₂⁻¹) / 2) -
          (1 - ρ ^ 2) * ((U₁ / U₂ + U₂ / U₁) / 2)) * ((U₁ * U₂ - 1) * (W₁ - W₂)))
      = -(1 - ρ ^ 2 * ((W₂⁻¹ / W₁ + W₁ / W₂⁻¹) / 2) -
          (1 - ρ ^ 2) * ((U₁ / U₂ + U₂ / U₁) / 2)) * (U₁ * U₂ - 1) *
          ((W₁ * W₂⁻¹ - 1) * W₂) * W₂ := by rw [h2]; ring
    _ = -((1 - ρ ^ 2 * ((W₂⁻¹ * W₁ + (W₂⁻¹ * W₁)⁻¹) / 2) -
          (1 - ρ ^ 2) * ((U₁ * U₂ + (U₁ * U₂)⁻¹) / 2)) * (U₁ - U₂) * (W₁ - W₂⁻¹)) *
          W₂ * W₂ := by linear_combination W₂ ^ 2 * halg
    _ = W₂ * (-((U₁ - U₂) * (W₁ * W₂ - 1)) *
          (1 - ρ ^ 2 * ((W₂⁻¹ * W₁ + (W₂⁻¹ * W₁)⁻¹) / 2) -
            (1 - ρ ^ 2) * ((U₁ * U₂ + (U₁ * U₂)⁻¹) / 2))) := by
        rw [← h1]; ring

/-- Product identity `a₁₂ * a₂₁ = ((exp k₁ - exp k₂) / (exp k₁ * exp k₂ - 1)) ^ 2`. -/
theorem doubleKMA12_mul_doubleKMA21 {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂ =
      ((Real.exp k₁ - Real.exp k₂) / (Real.exp k₁ * Real.exp k₂ - 1)) ^ 2 := by
  by_cases hk : k₁ = k₂
  · subst hk; rw [doubleKMA12_eq_factored hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂]; simp
  · rw [doubleKMA12_eq_factored hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂,
      doubleKMA21_eq_factored hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂ hk]
    have hWW : Real.exp (2 * kmPhi ρ k₁) * Real.exp (2 * kmPhi ρ k₂) - 1 ≠ 0 := by
      have : 1 < Real.exp (2 * kmPhi ρ k₁) * Real.exp (2 * kmPhi ρ k₂) := by
        rw [← Real.exp_add]
        exact Real.one_lt_exp_iff.mpr (by linarith [kmPhi_pos hδ₁, kmPhi_pos hδ₂])
      linarith
    have hWdiff : Real.exp (2 * kmPhi ρ k₁) - Real.exp (2 * kmPhi ρ k₂) ≠ 0 := by
      intro h0
      have hphi : 2 * kmPhi ρ k₁ = 2 * kmPhi ρ k₂ := Real.exp_injective (sub_eq_zero.mp h0)
      have hphi' : kmPhi ρ k₁ = kmPhi ρ k₂ := by linarith
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · exact (kmPhi_lt_kmPhi_of_lt hρ0 hρ1 hδ₁ hδ₂ hk₁ hlt).ne hphi'
      · exact (kmPhi_lt_kmPhi_of_lt hρ0 hρ1 hδ₂ hδ₁ hk₂ hgt).ne' hphi'
    field_simp [hWW, hWdiff]

/-- At equal wavenumbers `k₁ = k₂`, `doubleKMA12 ρ k₁ k₁ = 0`. -/
theorem doubleKMA12_eq_zero_self (ρ k₁ : ℝ) : doubleKMA12 ρ k₁ k₁ = 0 := by
  simp [doubleKMA12_apply, doubleKMA12Num_apply]

/-- At equal wavenumbers `k₁ = k₂`, `doubleKMA21 ρ k₁ k₁ = kmA11 ρ k₁`. -/
theorem doubleKMA21_eq_self {ρ k₁ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hk₁ : 0 < k₁) :
    doubleKMA21 ρ k₁ k₁ = kmA11 ρ k₁ := by
  have hden := doubleKMA21Den_ne_zero hρ0 hρ1 hδ₁ hδ₁ hk₁ hk₁
  set U := Real.exp k₁; set W := Real.exp (2 * kmPhi ρ k₁)
  have hU_pos : 0 < U := Real.exp_pos _; have hW_pos : 0 < W := Real.exp_pos _
  have hdisp := doubleKM_disp_poly hρ0 hρ1 hδ₁
  have ha11 := doubleKM_a11_poly ρ k₁
  have hnum : doubleKMA21Num ρ k₁ k₁ = ρ ^ 2 * (1 - (W ^ 2 + W⁻¹ ^ 2) / 2) := by
    rw [doubleKMA21Num_apply, sub_self, Real.cosh_zero, mul_one,
      show 2 * (kmPhi ρ k₁ + kmPhi ρ k₁) = 2 * kmPhi ρ k₁ + 2 * kmPhi ρ k₁ by ring,
      (cosh_diff_sum_exp (2 * kmPhi ρ k₁) (2 * kmPhi ρ k₁)).2]
    dsimp only [W]; field_simp [hW_pos.ne']; ring
  have hden_eq : doubleKMA21Den ρ k₁ k₁ = (1 - ρ ^ 2) * (1 - (U ^ 2 + U⁻¹ ^ 2) / 2) := by
    rw [doubleKMA21Den_apply, sub_self, mul_zero, Real.cosh_zero, mul_one,
      (cosh_diff_sum_exp k₁ k₁).2]
    dsimp only [U]; field_simp [hU_pos.ne']
  have h1sub : (1 - ρ ^ 2) * ((U + W) * (U * W + 1)) = U * (W + 1) ^ 2 := by
    linear_combination -hdisp
  rw [doubleKMA21_apply, div_eq_iff hden, hnum, hden_eq]
  apply mul_left_cancel₀ (show W * (U + 1) ^ 2 * ((U + W) * (U * W + 1)) * (2 * U ^ 2 * W ^ 2) ≠ 0
    by positivity)
  have hL : W * (U + 1) ^ 2 * ((U + W) * (U * W + 1)) * (2 * U ^ 2 * W ^ 2) *
      -(ρ ^ 2 * (1 - (W ^ 2 + W⁻¹ ^ 2) / 2)) =
      (ρ ^ 2 * ((U + W) * (U * W + 1))) * (U ^ 2 * (W ^ 2 - 1) ^ 2 * W * (U + 1) ^ 2) := by
    field_simp [hW_pos.ne']; ring
  have hR : W * (U + 1) ^ 2 * ((U + W) * (U * W + 1)) * (2 * U ^ 2 * W ^ 2) *
      (kmA11 ρ k₁ * ((1 - ρ ^ 2) * (1 - (U ^ 2 + U⁻¹ ^ 2) / 2))) =
      (kmA11 ρ k₁ * W * (U + 1) ^ 2) * ((1 - ρ ^ 2) * ((U + W) * (U * W + 1))) *
        (-(W ^ 2 * (U ^ 2 - 1) ^ 2)) := by
    field_simp [hU_pos.ne']; ring
  rw [hL, hR, hdisp, ha11, h1sub]; ring

/-- Strict negativity `doubleKMA12 ρ k₁ k₂ < 0` on the supercritical KM domain when `k₁ ≠ k₂`. -/
theorem doubleKMA12_neg {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk_ne : k₁ ≠ k₂) : doubleKMA12 ρ k₁ k₂ < 0 := by
  rw [doubleKMA12_eq_factored hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂]
  have h1 : 1 < Real.exp k₁ * Real.exp k₂ := by
    rw [← Real.exp_add]; exact Real.one_lt_exp_iff.mpr (by linarith)
  have h2 : 1 < Real.exp (2 * kmPhi ρ k₁) * Real.exp (2 * kmPhi ρ k₂) := by
    rw [← Real.exp_add]
    exact Real.one_lt_exp_iff.mpr (by linarith [kmPhi_pos hδ₁, kmPhi_pos hδ₂])
  have hnum_pos : 0 < (Real.exp k₁ - Real.exp k₂) *
      (Real.exp (2 * kmPhi ρ k₁) - Real.exp (2 * kmPhi ρ k₂)) := by
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr hlt)) (sub_neg.mpr
        (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left
          (kmPhi_lt_kmPhi_of_lt hρ0 hρ1 hδ₁ hδ₂ hk₁ hlt) two_pos)))
    · exact mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hgt)) (sub_pos.mpr
        (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left
          (kmPhi_lt_kmPhi_of_lt hρ0 hρ1 hδ₂ hδ₁ hk₂ hgt) two_pos)))
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) (mul_pos (by linarith) (by linarith))

/-- Strict negativity `doubleKMA21 ρ k₁ k₂ < 0` on the supercritical KM domain. -/
theorem doubleKMA21_neg {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    doubleKMA21 ρ k₁ k₂ < 0 := by
  by_cases hk : k₁ = k₂
  · subst hk; rw [doubleKMA21_eq_self hρ0 hρ1 hδ₁ hk₁]; exact kmA11_neg hδ₁
  · rw [doubleKMA21_eq_factored hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂ hk]
    have h1 : 1 < Real.exp k₁ * Real.exp k₂ := by
      rw [← Real.exp_add]; exact Real.one_lt_exp_iff.mpr (by linarith)
    have h2 : 1 < Real.exp (2 * kmPhi ρ k₁) * Real.exp (2 * kmPhi ρ k₂) := by
      rw [← Real.exp_add]
      exact Real.one_lt_exp_iff.mpr (by linarith [kmPhi_pos hδ₁, kmPhi_pos hδ₂])
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hU := sub_neg.mpr (Real.exp_lt_exp.mpr hlt)
      have hW := sub_neg.mpr (Real.exp_lt_exp.mpr
        (mul_lt_mul_of_pos_left (kmPhi_lt_kmPhi_of_lt hρ0 hρ1 hδ₁ hδ₂ hk₁ hlt) two_pos))
      exact div_neg_of_pos_of_neg (neg_pos.mpr (mul_neg_of_neg_of_pos hU (by linarith)))
        (mul_neg_of_pos_of_neg (by linarith) hW)
    · have hU := sub_pos.mpr (Real.exp_lt_exp.mpr hgt)
      have hW := sub_pos.mpr (Real.exp_lt_exp.mpr
        (mul_lt_mul_of_pos_left (kmPhi_lt_kmPhi_of_lt hρ0 hρ1 hδ₂ hδ₁ hk₂ hgt) two_pos))
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hU (by linarith)))
        (mul_pos (by linarith) hW)

/-! ### Section 2: Fourth-order Hirota polynomials, realness, and time derivatives -/

/-- Complex phase `z_j(n, t) = k_j (n - n_j) - σ_r^{(j)} t + i σ_i^{(j)} (t - t_j)` of the
`j`-th KM breather component. -/
noncomputable def doubleKMZ (ρ k₀ kⱼ nⱼ tⱼ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  ((kⱼ * ((n : ℝ) - nⱼ) - kmSigmaR ρ k₀ kⱼ * t : ℝ) : ℂ) +
    I * ((kmSigmaI ρ k₀ kⱼ * (t - tⱼ) : ℝ) : ℂ)

@[simp] theorem doubleKMZ_apply (ρ k₀ kⱼ nⱼ tⱼ : ℝ) (n : ℤ) (t : ℝ) :
    doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n t =
      ((kⱼ * ((n : ℝ) - nⱼ) - kmSigmaR ρ k₀ kⱼ * t : ℝ) : ℂ) +
        I * ((kmSigmaI ρ k₀ kⱼ * (t - tⱼ) : ℝ) : ℂ) := by rfl

/-- First-order Hirota numerator `g_n^{(1)}(t)` of the double KM breather. -/
noncomputable def doubleKMG1 (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  -Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t + 2 * (kmPhi ρ k₁ : ℂ)) -
    Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) - 2 * (kmPhi ρ k₁ : ℂ)) -
    Complex.exp (doubleKMZ ρ k₀ k₂ n₂ t₂ n t + 2 * (kmPhi ρ k₂ : ℂ)) -
    Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t) - 2 * (kmPhi ρ k₂ : ℂ))

@[simp] theorem doubleKMG1_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ : ℝ) (n : ℤ) (t : ℝ) :
    doubleKMG1 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t =
      -Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t + 2 * (kmPhi ρ k₁ : ℂ)) -
        Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) - 2 * (kmPhi ρ k₁ : ℂ)) -
        Complex.exp (doubleKMZ ρ k₀ k₂ n₂ t₂ n t + 2 * (kmPhi ρ k₂ : ℂ)) -
        Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t) - 2 * (kmPhi ρ k₂ : ℂ)) := by
  rfl

/-- First-order real Hirota denominator `f_n^{(1)}(t)` of the double KM breather. -/
noncomputable def doubleKMF1 (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  2 * Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) *
      Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁)) +
    2 * Real.exp (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t) *
      Real.cos (kmSigmaI ρ k₀ k₂ * (t - t₂))

@[simp] theorem doubleKMF1_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ : ℝ) (n : ℤ) (t : ℝ) :
    doubleKMF1 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t =
      2 * Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) *
          Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁)) +
        2 * Real.exp (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t) *
          Real.cos (kmSigmaI ρ k₀ k₂ * (t - t₂)) := by rfl

/-- Second-order Hirota numerator `g_n^{(2)}(t)` of the double KM breather. -/
noncomputable def doubleKMG2 (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  let z₁ := doubleKMZ ρ k₀ k₁ n₁ t₁ n t; let z₂ := doubleKMZ ρ k₀ k₂ n₂ t₂ n t
  (doubleKMA11 ρ k₁ : ℂ) * Complex.exp (z₁ + starRingEnd ℂ z₁) +
    (doubleKMA22 ρ k₂ : ℂ) * Complex.exp (z₂ + starRingEnd ℂ z₂) +
    (doubleKMA12 ρ k₁ k₂ : ℂ) *
      (Complex.exp (z₁ + z₂ + 2 * ((kmPhi ρ k₁ + kmPhi ρ k₂ : ℝ) : ℂ)) +
        Complex.exp (starRingEnd ℂ z₁ + starRingEnd ℂ z₂ -
          2 * ((kmPhi ρ k₁ + kmPhi ρ k₂ : ℝ) : ℂ))) +
    (doubleKMA21 ρ k₁ k₂ : ℂ) *
      (Complex.exp (z₁ + starRingEnd ℂ z₂ + 2 * ((kmPhi ρ k₁ - kmPhi ρ k₂ : ℝ) : ℂ)) +
        Complex.exp (starRingEnd ℂ z₁ + z₂ - 2 * ((kmPhi ρ k₁ - kmPhi ρ k₂ : ℝ) : ℂ)))

@[simp] theorem doubleKMG2_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ : ℝ) (n : ℤ) (t : ℝ) :
    doubleKMG2 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t =
      (doubleKMA11 ρ k₁ : ℂ) *
          Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t + starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t)) +
        (doubleKMA22 ρ k₂ : ℂ) *
          Complex.exp (doubleKMZ ρ k₀ k₂ n₂ t₂ n t + starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t)) +
        (doubleKMA12 ρ k₁ k₂ : ℂ) *
          (Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t + doubleKMZ ρ k₀ k₂ n₂ t₂ n t +
              2 * ((kmPhi ρ k₁ + kmPhi ρ k₂ : ℝ) : ℂ)) +
            Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) +
              starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t) -
              2 * ((kmPhi ρ k₁ + kmPhi ρ k₂ : ℝ) : ℂ))) +
        (doubleKMA21 ρ k₁ k₂ : ℂ) *
          (Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t +
              starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t) +
              2 * ((kmPhi ρ k₁ - kmPhi ρ k₂ : ℝ) : ℂ)) +
            Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) +
              doubleKMZ ρ k₀ k₂ n₂ t₂ n t - 2 * ((kmPhi ρ k₁ - kmPhi ρ k₂ : ℝ) : ℂ))) := by rfl

/-- Second-order real Hirota denominator `f_n^{(2)}(t)` of the double KM breather. -/
noncomputable def doubleKMF2 (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  let X₁ := k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t
  let X₂ := k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t
  doubleKMA11 ρ k₁ * Real.exp (2 * X₁) + doubleKMA22 ρ k₂ * Real.exp (2 * X₂) +
    2 * doubleKMA12 ρ k₁ k₂ * Real.exp (X₁ + X₂) *
      Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁) + kmSigmaI ρ k₀ k₂ * (t - t₂)) +
    2 * doubleKMA21 ρ k₁ k₂ * Real.exp (X₁ + X₂) *
      Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁) - kmSigmaI ρ k₀ k₂ * (t - t₂))

@[simp] theorem doubleKMF2_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ : ℝ) (n : ℤ) (t : ℝ) :
    doubleKMF2 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t =
      doubleKMA11 ρ k₁ * Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t)) +
        doubleKMA22 ρ k₂ * Real.exp (2 * (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t)) +
        2 * doubleKMA12 ρ k₁ k₂ *
          Real.exp ((k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) +
            (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
          Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁) + kmSigmaI ρ k₀ k₂ * (t - t₂)) +
        2 * doubleKMA21 ρ k₁ k₂ *
          Real.exp ((k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) +
            (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
          Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁) - kmSigmaI ρ k₀ k₂ * (t - t₂)) := by rfl

/-- Third-order Hirota numerator `g_n^{(3)}(t)` of the double KM breather. -/
noncomputable def doubleKMG3 (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  let z₁ := doubleKMZ ρ k₀ k₁ n₁ t₁ n t;
  let z₂ := doubleKMZ ρ k₀ k₂ n₂ t₂ n t;
  -((doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂ : ℝ) : ℂ) *
      (Complex.exp (z₁ + starRingEnd ℂ z₁ + z₂ + 2 * (kmPhi ρ k₂ : ℂ)) +
        Complex.exp (z₁ + starRingEnd ℂ z₁ + starRingEnd ℂ z₂ - 2 * (kmPhi ρ k₂ : ℂ))) -
    ((doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂ : ℝ) : ℂ) *
      (Complex.exp (z₁ + z₂ + starRingEnd ℂ z₂ + 2 * (kmPhi ρ k₁ : ℂ)) +
        Complex.exp (starRingEnd ℂ z₁ + z₂ + starRingEnd ℂ z₂ - 2 * (kmPhi ρ k₁ : ℂ)))

@[simp] theorem doubleKMG3_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ : ℝ) (n : ℤ) (t : ℝ) :
    doubleKMG3 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t =
      -((doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂ : ℝ) : ℂ) *
          (Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t +
              starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) +
              doubleKMZ ρ k₀ k₂ n₂ t₂ n t + 2 * (kmPhi ρ k₂ : ℂ)) +
            Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t +
              starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) +
              starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t) - 2 * (kmPhi ρ k₂ : ℂ))) -
        ((doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂ : ℝ) : ℂ) *
          (Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t + doubleKMZ ρ k₀ k₂ n₂ t₂ n t +
              starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t) + 2 * (kmPhi ρ k₁ : ℂ)) +
            Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) +
              doubleKMZ ρ k₀ k₂ n₂ t₂ n t + starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t) -
              2 * (kmPhi ρ k₁ : ℂ))) := by rfl

/-- Third-order real Hirota denominator `f_n^{(3)}(t)` of the double KM breather. -/
noncomputable def doubleKMF3 (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  let X₁ := k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t
  let X₂ := k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t
  2 * (doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂) *
      Real.exp (2 * X₁ + X₂) * Real.cos (kmSigmaI ρ k₀ k₂ * (t - t₂)) +
    2 * (doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂) *
      Real.exp (X₁ + 2 * X₂) * Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁))

@[simp] theorem doubleKMF3_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ : ℝ) (n : ℤ) (t : ℝ) :
    doubleKMF3 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t =
      2 * (doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂) *
          Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) +
            (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
          Real.cos (kmSigmaI ρ k₀ k₂ * (t - t₂)) +
        2 * (doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂) *
          Real.exp ((k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) +
            2 * (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
          Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁)) := by rfl

/-- Fourth-order Hirota numerator `g_n^{(4)}(t)` of the double KM breather. -/
noncomputable def doubleKMG4 (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  ((doubleKMA11 ρ k₁ * doubleKMA22 ρ k₂ *
      doubleKMA12 ρ k₁ k₂ ^ 2 * doubleKMA21 ρ k₁ k₂ ^ 2 : ℝ) : ℂ) *
    Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t + starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) +
      doubleKMZ ρ k₀ k₂ n₂ t₂ n t + starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t))

@[simp] theorem doubleKMG4_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ : ℝ) (n : ℤ) (t : ℝ) :
    doubleKMG4 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t =
      ((doubleKMA11 ρ k₁ * doubleKMA22 ρ k₂ *
          doubleKMA12 ρ k₁ k₂ ^ 2 * doubleKMA21 ρ k₁ k₂ ^ 2 : ℝ) : ℂ) *
        Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t + starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) +
          doubleKMZ ρ k₀ k₂ n₂ t₂ n t + starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t)) := by rfl

/-- Fourth-order real Hirota denominator `f_n^{(4)}(t)` of the double KM breather. -/
noncomputable def doubleKMF4 (ρ k₀ k₁ k₂ n₁ n₂ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  doubleKMA11 ρ k₁ * doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ ^ 2 * doubleKMA21 ρ k₁ k₂ ^ 2 *
    Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) +
      2 * (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t))

@[simp] theorem doubleKMF4_apply (ρ k₀ k₁ k₂ n₁ n₂ : ℝ) (n : ℤ) (t : ℝ) :
    doubleKMF4 ρ k₀ k₁ k₂ n₁ n₂ n t =
      doubleKMA11 ρ k₁ * doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ ^ 2 * doubleKMA21 ρ k₁ k₂ ^ 2 *
        Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) +
          2 * (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t)) := by rfl

/-- Total fourth-order Hirota numerator `g_n(t) = 1 + ε g⁽¹⁾ + ε² g⁽²⁾ + ε³ g⁽³⁾ + ε⁴ g⁽⁴⁾`. -/
noncomputable def doubleKMG (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  1 + (ε : ℂ) * doubleKMG1 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t +
    (ε : ℂ) ^ 2 * doubleKMG2 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t +
    (ε : ℂ) ^ 3 * doubleKMG3 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t +
    (ε : ℂ) ^ 4 * doubleKMG4 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t

@[simp] theorem doubleKMG_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t =
      1 + (ε : ℂ) * doubleKMG1 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t +
        (ε : ℂ) ^ 2 * doubleKMG2 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t +
        (ε : ℂ) ^ 3 * doubleKMG3 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t +
        (ε : ℂ) ^ 4 * doubleKMG4 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t := by rfl

/-- Total fourth-order real Hirota denominator
`f_n(t) = 1 + ε f⁽¹⁾ + ε² f⁽²⁾ + ε³ f⁽³⁾ + ε⁴ f⁽⁴⁾`. -/
noncomputable def doubleKMF (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  1 + ε * doubleKMF1 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t +
    ε ^ 2 * doubleKMF2 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t +
    ε ^ 3 * doubleKMF3 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t +
    ε ^ 4 * doubleKMF4 ρ k₀ k₁ k₂ n₁ n₂ n t

@[simp] theorem doubleKMF_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t =
      1 + ε * doubleKMF1 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t +
        ε ^ 2 * doubleKMF2 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t +
        ε ^ 3 * doubleKMF3 ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ n t +
        ε ^ 4 * doubleKMF4 ρ k₀ k₁ k₂ n₁ n₂ n t := by rfl

/-- Complex-exponential representation of the double KM Hirota denominator `f_n(t)`. -/
noncomputable def doubleKMFRaw (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  let z₁ := doubleKMZ ρ k₀ k₁ n₁ t₁ n t; let z₂ := doubleKMZ ρ k₀ k₂ n₂ t₂ n t
  1 + (ε : ℂ) * (Complex.exp z₁ + Complex.exp (starRingEnd ℂ z₁) +
        Complex.exp z₂ + Complex.exp (starRingEnd ℂ z₂)) +
    (ε : ℂ) ^ 2 * ((doubleKMA11 ρ k₁ : ℂ) * Complex.exp (z₁ + starRingEnd ℂ z₁) +
        (doubleKMA22 ρ k₂ : ℂ) * Complex.exp (z₂ + starRingEnd ℂ z₂) +
        (doubleKMA12 ρ k₁ k₂ : ℂ) *
          (Complex.exp (z₁ + z₂) + Complex.exp (starRingEnd ℂ z₁ + starRingEnd ℂ z₂)) +
        (doubleKMA21 ρ k₁ k₂ : ℂ) *
          (Complex.exp (z₁ + starRingEnd ℂ z₂) + Complex.exp (starRingEnd ℂ z₁ + z₂))) +
    (ε : ℂ) ^ 3 * (((doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂ : ℝ) : ℂ) *
          (Complex.exp (z₁ + starRingEnd ℂ z₁ + z₂) +
            Complex.exp (z₁ + starRingEnd ℂ z₁ + starRingEnd ℂ z₂)) +
        ((doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂ : ℝ) : ℂ) *
          (Complex.exp (z₁ + z₂ + starRingEnd ℂ z₂) +
            Complex.exp (starRingEnd ℂ z₁ + z₂ + starRingEnd ℂ z₂))) +
    (ε : ℂ) ^ 4 * ((doubleKMA11 ρ k₁ * doubleKMA22 ρ k₂ *
        doubleKMA12 ρ k₁ k₂ ^ 2 * doubleKMA21 ρ k₁ k₂ ^ 2 : ℝ) : ℂ) *
      Complex.exp (z₁ + starRingEnd ℂ z₁ + z₂ + starRingEnd ℂ z₂)

@[simp] theorem doubleKMFRaw_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    doubleKMFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t =
      1 + (ε : ℂ) * (Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) +
            Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t)) +
            Complex.exp (doubleKMZ ρ k₀ k₂ n₂ t₂ n t) +
            Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t))) +
        (ε : ℂ) ^ 2 * ((doubleKMA11 ρ k₁ : ℂ) *
              Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t +
                starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t)) +
            (doubleKMA22 ρ k₂ : ℂ) *
              Complex.exp (doubleKMZ ρ k₀ k₂ n₂ t₂ n t +
                starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t)) +
            (doubleKMA12 ρ k₁ k₂ : ℂ) *
              (Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t + doubleKMZ ρ k₀ k₂ n₂ t₂ n t) +
                Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) +
                  starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t))) +
            (doubleKMA21 ρ k₁ k₂ : ℂ) *
              (Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t +
                  starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t)) +
                Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) +
                  doubleKMZ ρ k₀ k₂ n₂ t₂ n t))) +
        (ε : ℂ) ^ 3 *
          (((doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂ : ℝ) : ℂ) *
              (Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t +
                  starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) + doubleKMZ ρ k₀ k₂ n₂ t₂ n t) +
                Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t +
                  starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) +
                  starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t))) +
            ((doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂ : ℝ) : ℂ) *
              (Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t + doubleKMZ ρ k₀ k₂ n₂ t₂ n t +
                  starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t)) +
                Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) +
                  doubleKMZ ρ k₀ k₂ n₂ t₂ n t +
                  starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t)))) +
        (ε : ℂ) ^ 4 * ((doubleKMA11 ρ k₁ * doubleKMA22 ρ k₂ *
            doubleKMA12 ρ k₁ k₂ ^ 2 * doubleKMA21 ρ k₁ k₂ ^ 2 : ℝ) : ℂ) *
          Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t +
            starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) +
            doubleKMZ ρ k₀ k₂ n₂ t₂ n t + starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t)) := by rfl

/-- Fourth-order Hirota double KM breather solution `q_n(t) = planeWaveAL * doubleKMG / doubleKMF`.
-/
noncomputable def doubleKMSol (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  scalarHirotaAnsatz ρ k₀ (doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε)
    (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε) n t

@[simp] theorem doubleKMSol_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    doubleKMSol ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t =
      scalarHirotaAnsatz ρ k₀ (doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε)
        (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε) n t := by rfl

private lemma exp_add_exp_conj_eq {z : ℂ} :
    Complex.exp z + Complex.exp (starRingEnd ℂ z) =
      ((2 * Real.exp z.re * Real.cos z.im : ℝ) : ℂ) := by
  rw [Complex.exp_conj, Complex.add_conj, Complex.exp_re]; push_cast; ring

/-- Exact identity `doubleKMFRaw = (doubleKMF : ℂ)` and vanishing imaginary part. -/
theorem doubleKMFRaw_eq_ofReal (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    doubleKMFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t =
        (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t : ℂ) ∧
      (doubleKMFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t).im = 0 := by
  set z₁ := doubleKMZ ρ k₀ k₁ n₁ t₁ n t; set z₂ := doubleKMZ ρ k₀ k₂ n₂ t₂ n t
  set X₁ := k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t
  set X₂ := k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t
  set θ₁ := kmSigmaI ρ k₀ k₁ * (t - t₁); set θ₂ := kmSigmaI ρ k₀ k₂ * (t - t₂)
  have hz₁_re : z₁.re = X₁ := by
    simp only [z₁, X₁, doubleKMZ_apply, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; ring
  have hz₁_im : z₁.im = θ₁ := by
    simp only [z₁, θ₁, doubleKMZ_apply, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
  have hz₂_re : z₂.re = X₂ := by
    simp only [z₂, X₂, doubleKMZ_apply, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; ring
  have hz₂_im : z₂.im = θ₂ := by
    simp only [z₂, θ₂, doubleKMZ_apply, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
  have he₁ : Complex.exp z₁ + Complex.exp (starRingEnd ℂ z₁) =
      ((2 * Real.exp X₁ * Real.cos θ₁ : ℝ) : ℂ) := by
    rw [exp_add_exp_conj_eq, hz₁_re, hz₁_im]
  have he₂ : Complex.exp z₂ + Complex.exp (starRingEnd ℂ z₂) =
      ((2 * Real.exp X₂ * Real.cos θ₂ : ℝ) : ℂ) := by
    rw [exp_add_exp_conj_eq, hz₂_re, hz₂_im]
  have h11 : Complex.exp (z₁ + starRingEnd ℂ z₁) = (Real.exp (2 * X₁) : ℂ) := by
    rw [Complex.add_conj, Complex.ofReal_exp, hz₁_re]
  have h22 : Complex.exp (z₂ + starRingEnd ℂ z₂) = (Real.exp (2 * X₂) : ℂ) := by
    rw [Complex.add_conj, Complex.ofReal_exp, hz₂_re]
  have h12p : Complex.exp (z₁ + z₂) + Complex.exp (starRingEnd ℂ z₁ + starRingEnd ℂ z₂) =
      ((2 * Real.exp (X₁ + X₂) * Real.cos (θ₁ + θ₂) : ℝ) : ℂ) := by
    rw [← map_add, exp_add_exp_conj_eq, Complex.add_re, Complex.add_im,
      hz₁_re, hz₂_re, hz₁_im, hz₂_im]
  have h12m : Complex.exp (z₁ + starRingEnd ℂ z₂) + Complex.exp (starRingEnd ℂ z₁ + z₂) =
      ((2 * Real.exp (X₁ + X₂) * Real.cos (θ₁ - θ₂) : ℝ) : ℂ) := by
    rw [show starRingEnd ℂ z₁ + z₂ = starRingEnd ℂ (z₁ + starRingEnd ℂ z₂) by simp [map_add],
      exp_add_exp_conj_eq, Complex.add_re, Complex.conj_re, Complex.add_im, Complex.conj_im,
      hz₁_re, hz₂_re, hz₁_im, hz₂_im, ← sub_eq_add_neg]
  have h3a : Complex.exp (z₁ + starRingEnd ℂ z₁ + z₂) +
      Complex.exp (z₁ + starRingEnd ℂ z₁ + starRingEnd ℂ z₂) =
      ((2 * Real.exp (2 * X₁ + X₂) * Real.cos θ₂ : ℝ) : ℂ) := by
    rw [Complex.exp_add (z₁ + starRingEnd ℂ z₁) z₂,
      Complex.exp_add (z₁ + starRingEnd ℂ z₁) (starRingEnd ℂ z₂),
      ← mul_add, h11, he₂, ← Complex.ofReal_mul]
    congr 1
    rw [show Real.exp (2 * X₁) * (2 * Real.exp X₂ * Real.cos θ₂) =
        2 * (Real.exp (2 * X₁) * Real.exp X₂) * Real.cos θ₂ by ring, ← Real.exp_add]
  have h3b : Complex.exp (z₁ + z₂ + starRingEnd ℂ z₂) +
      Complex.exp (starRingEnd ℂ z₁ + z₂ + starRingEnd ℂ z₂) =
      ((2 * Real.exp (X₁ + 2 * X₂) * Real.cos θ₁ : ℝ) : ℂ) := by
    rw [show z₁ + z₂ + starRingEnd ℂ z₂ = (z₂ + starRingEnd ℂ z₂) + z₁ by ring,
      show starRingEnd ℂ z₁ + z₂ + starRingEnd ℂ z₂ = (z₂ + starRingEnd ℂ z₂) +
        starRingEnd ℂ z₁ by ring,
      Complex.exp_add (z₂ + starRingEnd ℂ z₂) z₁,
      Complex.exp_add (z₂ + starRingEnd ℂ z₂) (starRingEnd ℂ z₁),
      ← mul_add, h22, he₁, ← Complex.ofReal_mul]
    congr 1
    rw [show Real.exp (2 * X₂) * (2 * Real.exp X₁ * Real.cos θ₁) =
        2 * (Real.exp X₁ * Real.exp (2 * X₂)) * Real.cos θ₁ by ring, ← Real.exp_add]
  have h4 : Complex.exp (z₁ + starRingEnd ℂ z₁ + z₂ + starRingEnd ℂ z₂) =
      (Real.exp (2 * X₁ + 2 * X₂) : ℂ) := by
    rw [show z₁ + starRingEnd ℂ z₁ + z₂ + starRingEnd ℂ z₂ =
        (z₁ + starRingEnd ℂ z₁) + (z₂ + starRingEnd ℂ z₂) by ring,
      Complex.exp_add, h11, h22, ← Complex.ofReal_mul, ← Real.exp_add]
  have hraw : doubleKMFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t =
      (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t : ℂ) := by
    simp only [doubleKMFRaw_apply, doubleKMF_apply, doubleKMF1_apply, doubleKMF2_apply,
      doubleKMF3_apply, doubleKMF4_apply]
    dsimp only [z₁, z₂, X₁, X₂, θ₁, θ₂] at he₁ he₂ h11 h22 h12p h12m h3a h3b h4
    rw [add_assoc (Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) +
        Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t))),
      he₁, he₂, h11, h22, h12p, h12m, h3a, h3b, h4]
    push_cast; ring
  exact ⟨hraw, by rw [hraw, Complex.ofReal_im]⟩

private lemma hasDerivAt_doubleKMZ (ρ k₀ kⱼ nⱼ tⱼ : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n)
      ((-kmSigmaR ρ k₀ kⱼ : ℂ) + I * (kmSigmaI ρ k₀ kⱼ : ℂ)) t := by
  have hre : HasDerivAt (fun s : ℝ ↦ kⱼ * ((n : ℝ) - nⱼ) - kmSigmaR ρ k₀ kⱼ * s)
      (-kmSigmaR ρ k₀ kⱼ) t :=
    (((hasDerivAt_id t).const_mul (kmSigmaR ρ k₀ kⱼ)).const_sub
      (kⱼ * ((n : ℝ) - nⱼ))).congr_deriv (by ring)
  have him : HasDerivAt (fun s : ℝ ↦ kmSigmaI ρ k₀ kⱼ * (s - tⱼ)) (kmSigmaI ρ k₀ kⱼ) t :=
    (((hasDerivAt_id t).sub_const tⱼ).const_mul (kmSigmaI ρ k₀ kⱼ)).congr_deriv (by ring)
  exact ((hre.ofReal_comp.add (him.ofReal_comp.const_mul I)).congr_deriv
    (by push_cast; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      simp only [doubleKMZ_apply, Pi.add_apply])

private lemma hasDerivAt_cexp_doubleKMZ (ρ k₀ kⱼ nⱼ tⱼ : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n s))
      (((-kmSigmaR ρ k₀ kⱼ : ℂ) + I * (kmSigmaI ρ k₀ kⱼ : ℂ)) *
        Complex.exp (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n t)) t :=
  (hasDerivAt_doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n t).cexp.congr_deriv (by ring)

private lemma hasDerivAt_cexp_conj_doubleKMZ (ρ k₀ kⱼ nⱼ tⱼ : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n s)))
      (((-kmSigmaR ρ k₀ kⱼ : ℂ) - I * (kmSigmaI ρ k₀ kⱼ : ℂ)) *
        Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n t))) t := by
  have hc : HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n s))
      ((-kmSigmaR ρ k₀ kⱼ : ℂ) - I * (kmSigmaI ρ k₀ kⱼ : ℂ)) t := by
    refine ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n t)).congr_deriv ?_
    change starRingEnd ℂ ((-kmSigmaR ρ k₀ kⱼ : ℂ) + I * (kmSigmaI ρ k₀ kⱼ : ℂ)) = _
    simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
  exact hc.cexp.congr_deriv (by ring)

/-- Exact time derivative of `doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n`. -/
theorem hasDerivAt_doubleKMG (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    let z₁ := doubleKMZ ρ k₀ k₁ n₁ t₁ n t; let z₂ := doubleKMZ ρ k₀ k₂ n₂ t₂ n t
    let X₁ := (ε : ℂ) * Complex.exp z₁; let Y₁ := (ε : ℂ) * Complex.exp (starRingEnd ℂ z₁)
    let X₂ := (ε : ℂ) * Complex.exp z₂; let Y₂ := (ε : ℂ) * Complex.exp (starRingEnd ℂ z₂)
    let W₁ := (Real.exp (2 * kmPhi ρ k₁) : ℂ); let W₂ := (Real.exp (2 * kmPhi ρ k₂) : ℂ)
    let α₁ := (-kmSigmaR ρ k₀ k₁ : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)
    let β₁ := (-kmSigmaR ρ k₀ k₁ : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ)
    let α₂ := (-kmSigmaR ρ k₀ k₂ : ℂ) + I * (kmSigmaI ρ k₀ k₂ : ℂ)
    let β₂ := (-kmSigmaR ρ k₀ k₂ : ℂ) - I * (kmSigmaI ρ k₀ k₂ : ℂ)
    let a₁₁ := (doubleKMA11 ρ k₁ : ℂ); let a₂₂ := (doubleKMA22 ρ k₂ : ℂ)
    let a₁₂ := (doubleKMA12 ρ k₁ k₂ : ℂ); let a₂₁ := (doubleKMA21 ρ k₁ k₂ : ℂ)
    HasDerivAt (doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n)
      (-(α₁ * X₁ * W₁ + β₁ * Y₁ * W₁⁻¹ + α₂ * X₂ * W₂ + β₂ * Y₂ * W₂⁻¹) +
        a₁₁ * (α₁ + β₁) * X₁ * Y₁ + a₂₂ * (α₂ + β₂) * X₂ * Y₂ +
        a₁₂ * ((α₁ + α₂) * X₁ * X₂ * W₁ * W₂ + (β₁ + β₂) * Y₁ * Y₂ * (W₁ * W₂)⁻¹) +
        a₂₁ * ((α₁ + β₂) * X₁ * Y₂ * W₁ * W₂⁻¹ + (β₁ + α₂) * Y₁ * X₂ * W₂ * W₁⁻¹) -
        a₁₁ * a₁₂ * a₂₁ * ((α₁ + β₁ + α₂) * X₁ * Y₁ * X₂ * W₂ +
          (α₁ + β₁ + β₂) * X₁ * Y₁ * Y₂ * W₂⁻¹) -
        a₂₂ * a₁₂ * a₂₁ * ((α₁ + α₂ + β₂) * X₁ * X₂ * Y₂ * W₁ +
          (β₁ + α₂ + β₂) * Y₁ * X₂ * Y₂ * W₁⁻¹) +
        a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 * (α₁ + β₁ + α₂ + β₂) * X₁ * Y₁ * X₂ * Y₂) t := by
  have hx₁ := (hasDerivAt_cexp_doubleKMZ ρ k₀ k₁ n₁ t₁ n t).const_mul (ε : ℂ)
  have hy₁ := (hasDerivAt_cexp_conj_doubleKMZ ρ k₀ k₁ n₁ t₁ n t).const_mul (ε : ℂ)
  have hx₂ := (hasDerivAt_cexp_doubleKMZ ρ k₀ k₂ n₂ t₂ n t).const_mul (ε : ℂ)
  have hy₂ := (hasDerivAt_cexp_conj_doubleKMZ ρ k₀ k₂ n₂ t₂ n t).const_mul (ε : ℂ)
  set W₁ := (Real.exp (2 * kmPhi ρ k₁) : ℂ); set W₂ := (Real.exp (2 * kmPhi ρ k₂) : ℂ)
  have hw₁ : Complex.exp (2 * (kmPhi ρ k₁ : ℂ)) = W₁ := by
    dsimp only [W₁]; rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_exp]
  have hw₂ : Complex.exp (2 * (kmPhi ρ k₂ : ℂ)) = W₂ := by
    dsimp only [W₂]; rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_exp]
  have hwp : Complex.exp (2 * ((kmPhi ρ k₁ + kmPhi ρ k₂ : ℝ) : ℂ)) = W₁ * W₂ := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, hw₁, hw₂]
  have hwm : Complex.exp (2 * ((kmPhi ρ k₁ - kmPhi ρ k₂ : ℝ) : ℂ)) = W₁ * W₂⁻¹ := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, hw₁, hw₂, div_eq_mul_inv]
  have hd := (((((((((hasDerivAt_const t (1 : ℂ)).sub
    ((((hx₁.mul_const W₁).add (hy₁.mul_const W₁⁻¹)).add (hx₂.mul_const W₂)).add
      (hy₂.mul_const W₂⁻¹))).add
    ((hx₁.mul hy₁).const_mul (doubleKMA11 ρ k₁ : ℂ))).add
    ((hx₂.mul hy₂).const_mul (doubleKMA22 ρ k₂ : ℂ))).add
    ((((hx₁.mul hx₂).mul_const (W₁ * W₂)).add
      ((hy₁.mul hy₂).mul_const (W₁ * W₂)⁻¹)).const_mul (doubleKMA12 ρ k₁ k₂ : ℂ))).add
    ((((hx₁.mul hy₂).mul_const (W₁ * W₂⁻¹)).add
      ((hy₁.mul hx₂).mul_const (W₂ * W₁⁻¹))).const_mul (doubleKMA21 ρ k₁ k₂ : ℂ))).sub
    (((((hx₁.mul hy₁).mul hx₂).mul_const W₂).add
      (((hx₁.mul hy₁).mul hy₂).mul_const W₂⁻¹)).const_mul
      ((doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂ : ℝ) : ℂ))).sub
    (((((hx₁.mul hx₂).mul hy₂).mul_const W₁).add
      (((hy₁.mul hx₂).mul hy₂).mul_const W₁⁻¹)).const_mul
      ((doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂ : ℝ) : ℂ))).add
    (((hx₁.mul hy₁).mul (hx₂.mul hy₂)).const_mul
      ((doubleKMA11 ρ k₁ * doubleKMA22 ρ k₂ *
        doubleKMA12 ρ k₁ k₂ ^ 2 * doubleKMA21 ρ k₁ k₂ ^ 2 : ℝ) : ℂ)))
  refine (hd.congr_deriv (by
      simp only [Pi.mul_apply]; push_cast; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, doubleKMG_apply, doubleKMG1_apply,
    doubleKMG2_apply, doubleKMG3_apply, doubleKMG4_apply]
  have hw₁n : Complex.exp (-(2 * (kmPhi ρ k₁ : ℂ))) = W₁⁻¹ := by rw [Complex.exp_neg, hw₁]
  have hw₂n : Complex.exp (-(2 * (kmPhi ρ k₂ : ℂ))) = W₂⁻¹ := by rw [Complex.exp_neg, hw₂]
  have hwpn : Complex.exp (-(2 * ((kmPhi ρ k₁ + kmPhi ρ k₂ : ℝ) : ℂ))) = (W₁ * W₂)⁻¹ := by
    rw [Complex.exp_neg, hwp]
  have hwmn : Complex.exp (-(2 * ((kmPhi ρ k₁ - kmPhi ρ k₂ : ℝ) : ℂ))) = W₂ * W₁⁻¹ := by
    rw [Complex.exp_neg, hwm, mul_inv, inv_inv, mul_comm]
  simp only [sub_eq_add_neg (starRingEnd ℂ _),
    sub_eq_add_neg (_ + starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n s)),
    sub_eq_add_neg (_ + doubleKMZ ρ k₀ k₂ n₂ t₂ n s)]
  simp only [Complex.exp_add, hw₁, hw₂, hwp, hwm, hw₁n, hw₂n, hwpn, hwmn]
  push_cast; ring

private lemma hasDerivAt_doubleKMFRaw (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    let z₁ := doubleKMZ ρ k₀ k₁ n₁ t₁ n t; let z₂ := doubleKMZ ρ k₀ k₂ n₂ t₂ n t
    let X₁ := (ε : ℂ) * Complex.exp z₁; let Y₁ := (ε : ℂ) * Complex.exp (starRingEnd ℂ z₁)
    let X₂ := (ε : ℂ) * Complex.exp z₂; let Y₂ := (ε : ℂ) * Complex.exp (starRingEnd ℂ z₂)
    let α₁ := (-kmSigmaR ρ k₀ k₁ : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)
    let β₁ := (-kmSigmaR ρ k₀ k₁ : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ)
    let α₂ := (-kmSigmaR ρ k₀ k₂ : ℂ) + I * (kmSigmaI ρ k₀ k₂ : ℂ)
    let β₂ := (-kmSigmaR ρ k₀ k₂ : ℂ) - I * (kmSigmaI ρ k₀ k₂ : ℂ)
    let a₁₁ := (doubleKMA11 ρ k₁ : ℂ); let a₂₂ := (doubleKMA22 ρ k₂ : ℂ)
    let a₁₂ := (doubleKMA12 ρ k₁ k₂ : ℂ); let a₂₁ := (doubleKMA21 ρ k₁ k₂ : ℂ)
    HasDerivAt (doubleKMFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n)
      ((α₁ * X₁ + β₁ * Y₁ + α₂ * X₂ + β₂ * Y₂) +
        a₁₁ * (α₁ + β₁) * X₁ * Y₁ + a₂₂ * (α₂ + β₂) * X₂ * Y₂ +
        a₁₂ * ((α₁ + α₂) * X₁ * X₂ + (β₁ + β₂) * Y₁ * Y₂) +
        a₂₁ * ((α₁ + β₂) * X₁ * Y₂ + (β₁ + α₂) * Y₁ * X₂) +
        a₁₁ * a₁₂ * a₂₁ * ((α₁ + β₁ + α₂) * X₁ * Y₁ * X₂ + (α₁ + β₁ + β₂) * X₁ * Y₁ * Y₂) +
        a₂₂ * a₁₂ * a₂₁ * ((α₁ + α₂ + β₂) * X₁ * X₂ * Y₂ + (β₁ + α₂ + β₂) * Y₁ * X₂ * Y₂) +
        a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2 * (α₁ + β₁ + α₂ + β₂) * X₁ * Y₁ * X₂ * Y₂) t := by
  have hx₁ := (hasDerivAt_cexp_doubleKMZ ρ k₀ k₁ n₁ t₁ n t).const_mul (ε : ℂ)
  have hy₁ := (hasDerivAt_cexp_conj_doubleKMZ ρ k₀ k₁ n₁ t₁ n t).const_mul (ε : ℂ)
  have hx₂ := (hasDerivAt_cexp_doubleKMZ ρ k₀ k₂ n₂ t₂ n t).const_mul (ε : ℂ)
  have hy₂ := (hasDerivAt_cexp_conj_doubleKMZ ρ k₀ k₂ n₂ t₂ n t).const_mul (ε : ℂ)
  have hd := (((((((((hasDerivAt_const t (1 : ℂ)).add
    (((hx₁.add hy₁).add hx₂).add hy₂)).add
    ((hx₁.mul hy₁).const_mul (doubleKMA11 ρ k₁ : ℂ))).add
    ((hx₂.mul hy₂).const_mul (doubleKMA22 ρ k₂ : ℂ))).add
    (((hx₁.mul hx₂).add (hy₁.mul hy₂)).const_mul (doubleKMA12 ρ k₁ k₂ : ℂ))).add
    (((hx₁.mul hy₂).add (hy₁.mul hx₂)).const_mul (doubleKMA21 ρ k₁ k₂ : ℂ))).add
    ((((hx₁.mul hy₁).mul hx₂).add ((hx₁.mul hy₁).mul hy₂)).const_mul
      ((doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂ : ℝ) : ℂ))).add
    ((((hx₁.mul hx₂).mul hy₂).add ((hy₁.mul hx₂).mul hy₂)).const_mul
      ((doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂ : ℝ) : ℂ))).add
    (((hx₁.mul hy₁).mul (hx₂.mul hy₂)).const_mul
      ((doubleKMA11 ρ k₁ * doubleKMA22 ρ k₂ *
        doubleKMA12 ρ k₁ k₂ ^ 2 * doubleKMA21 ρ k₁ k₂ ^ 2 : ℝ) : ℂ)))
  refine (hd.congr_deriv (by simp only [Pi.mul_apply]; push_cast; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply, Pi.mul_apply, doubleKMFRaw_apply, Complex.exp_add]
  push_cast; ring

private lemma hasDerivAt_exp_sub_mul_dkm (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a - b * s)) (-b * Real.exp (a - b * t)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ a - b * s) (-b) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul b).const_sub a
  exact hd.exp.congr_deriv (by ring)

private lemma hasDerivAt_exp_cos2 (a b c₁ d₁ c₂ d₂ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a - b * s) * Real.cos (c₁ * (s - d₁) + c₂ * (s - d₂)))
      (Real.exp (a - b * t) *
        (-b * Real.cos (c₁ * (t - d₁) + c₂ * (t - d₂)) -
          (c₁ + c₂) * Real.sin (c₁ * (t - d₁) + c₂ * (t - d₂)))) t := by
  have he := hasDerivAt_exp_sub_mul_dkm a b t
  have hlin : HasDerivAt (fun s : ℝ ↦ c₁ * (s - d₁) + c₂ * (s - d₂)) (c₁ + c₂) t := by
    refine (((((hasDerivAt_id t).sub_const d₁).const_mul c₁).add
      (((hasDerivAt_id t).sub_const d₂).const_mul c₂)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp only [Pi.add_apply, id_eq])
  exact (he.mul hlin.cos).congr_deriv (by ring)

/-- Exact real time derivative of `doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n`. -/
theorem hasDerivAt_doubleKMF (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    let X₁ := k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t
    let X₂ := k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t
    let θ₁ := kmSigmaI ρ k₀ k₁ * (t - t₁); let θ₂ := kmSigmaI ρ k₀ k₂ * (t - t₂)
    let sr₁ := kmSigmaR ρ k₀ k₁; let sr₂ := kmSigmaR ρ k₀ k₂
    let si₁ := kmSigmaI ρ k₀ k₁; let si₂ := kmSigmaI ρ k₀ k₂
    let a₁₁ := doubleKMA11 ρ k₁; let a₂₂ := doubleKMA22 ρ k₂
    let a₁₂ := doubleKMA12 ρ k₁ k₂; let a₂₁ := doubleKMA21 ρ k₁ k₂
    HasDerivAt (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n)
      (ε * (2 * Real.exp X₁ * (-sr₁ * Real.cos θ₁ - si₁ * Real.sin θ₁) +
          2 * Real.exp X₂ * (-sr₂ * Real.cos θ₂ - si₂ * Real.sin θ₂)) +
        ε ^ 2 * (-2 * sr₁ * a₁₁ * Real.exp (2 * X₁) - 2 * sr₂ * a₂₂ * Real.exp (2 * X₂) +
          2 * a₁₂ * Real.exp (X₁ + X₂) *
            (-(sr₁ + sr₂) * Real.cos (θ₁ + θ₂) - (si₁ + si₂) * Real.sin (θ₁ + θ₂)) +
          2 * a₂₁ * Real.exp (X₁ + X₂) *
            (-(sr₁ + sr₂) * Real.cos (θ₁ - θ₂) - (si₁ - si₂) * Real.sin (θ₁ - θ₂))) +
        ε ^ 3 * (2 * (a₁₁ * a₁₂ * a₂₁) * Real.exp (2 * X₁ + X₂) *
            (-(2 * sr₁ + sr₂) * Real.cos θ₂ - si₂ * Real.sin θ₂) +
          2 * (a₂₂ * a₁₂ * a₂₁) * Real.exp (X₁ + 2 * X₂) *
            (-(sr₁ + 2 * sr₂) * Real.cos θ₁ - si₁ * Real.sin θ₁)) +
        ε ^ 4 * (-2 * (sr₁ + sr₂) *
          (a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2) * Real.exp (2 * X₁ + 2 * X₂))) t := by
  set a₁ := k₁ * ((n : ℝ) - n₁); set a₂ := k₂ * ((n : ℝ) - n₂)
  set sr₁ := kmSigmaR ρ k₀ k₁; set sr₂ := kmSigmaR ρ k₀ k₂
  set si₁ := kmSigmaI ρ k₀ k₁; set si₂ := kmSigmaI ρ k₀ k₂
  have hd1 := ((hasDerivAt_exp_cos2 a₁ sr₁ si₁ t₁ 0 0 t).const_mul 2).add
    ((hasDerivAt_exp_cos2 a₂ sr₂ si₂ t₂ 0 0 t).const_mul 2)
  have hd2 :=
    (((hasDerivAt_exp_sub_mul_dkm (2 * a₁) (2 * sr₁) t).const_mul (doubleKMA11 ρ k₁)).add
      ((hasDerivAt_exp_sub_mul_dkm (2 * a₂) (2 * sr₂) t).const_mul (doubleKMA22 ρ k₂))).add
      (((hasDerivAt_exp_cos2 (a₁ + a₂) (sr₁ + sr₂) si₁ t₁ si₂ t₂ t).const_mul
          (2 * doubleKMA12 ρ k₁ k₂)).add
        ((hasDerivAt_exp_cos2 (a₁ + a₂) (sr₁ + sr₂) si₁ t₁ (-si₂) t₂ t).const_mul
          (2 * doubleKMA21 ρ k₁ k₂)))
  have hd3 :=
    ((hasDerivAt_exp_cos2 (2 * a₁ + a₂) (2 * sr₁ + sr₂) 0 0 si₂ t₂ t).const_mul
      (2 * (doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂))).add
      ((hasDerivAt_exp_cos2 (a₁ + 2 * a₂) (sr₁ + 2 * sr₂) si₁ t₁ 0 0 t).const_mul
        (2 * (doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂)))
  have hd4 := (hasDerivAt_exp_sub_mul_dkm (2 * a₁ + 2 * a₂) (2 * (sr₁ + sr₂)) t).const_mul
    (doubleKMA11 ρ k₁ * doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ ^ 2 * doubleKMA21 ρ k₁ k₂ ^ 2)
  have htot := ((((hasDerivAt_const t (1 : ℝ)).add (hd1.const_mul ε)).add
    (hd2.const_mul (ε ^ 2))).add (hd3.const_mul (ε ^ 3))).add (hd4.const_mul (ε ^ 4))
  refine (htot.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  · simp only [zero_mul, add_zero, zero_add]
    have hx₁ : a₁ - sr₁ * t = k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t := by ring
    have hx₂ : a₂ - sr₂ * t = k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t := by ring
    have hx₁₂ : 2 * a₁ - 2 * sr₁ * t = 2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) := by ring
    have hx₂₂ : 2 * a₂ - 2 * sr₂ * t = 2 * (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t) := by ring
    have hxs : a₁ + a₂ - (sr₁ + sr₂) * t =
        (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) +
          (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t) := by ring
    have hx21 : 2 * a₁ + a₂ - (2 * sr₁ + sr₂) * t =
        2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) +
          (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t) := by ring
    have hx12 : a₁ + 2 * a₂ - (sr₁ + 2 * sr₂) * t =
        (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) +
          2 * (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t) := by ring
    have hx22 : 2 * a₁ + 2 * a₂ - 2 * (sr₁ + sr₂) * t =
        2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) +
          2 * (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * t) := by ring
    have hc₁ : si₁ * (t - t₁) + -si₂ * (t - t₂) = si₁ * (t - t₁) - si₂ * (t - t₂) := by ring
    rw [hx₁, hx₂, hx₁₂, hx₂₂, hxs, hx21, hx12, hx22, hc₁]
    ring
  · simp only [Pi.add_apply, doubleKMF_apply, doubleKMF1_apply, doubleKMF2_apply,
      doubleKMF3_apply, doubleKMF4_apply, zero_mul, add_zero, zero_add]
    have hx₁ : a₁ - sr₁ * s = k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * s := by ring
    have hx₂ : a₂ - sr₂ * s = k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * s := by ring
    have hx₁₂ : 2 * a₁ - 2 * sr₁ * s = 2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * s) := by ring
    have hx₂₂ : 2 * a₂ - 2 * sr₂ * s = 2 * (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * s) := by ring
    have hxs : a₁ + a₂ - (sr₁ + sr₂) * s =
        (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * s) +
          (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * s) := by ring
    have hx21 : 2 * a₁ + a₂ - (2 * sr₁ + sr₂) * s =
        2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * s) +
          (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * s) := by ring
    have hx12 : a₁ + 2 * a₂ - (sr₁ + 2 * sr₂) * s =
        (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * s) +
          2 * (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * s) := by ring
    have hx22 : 2 * a₁ + 2 * a₂ - 2 * (sr₁ + sr₂) * s =
        2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * s) +
          2 * (k₂ * ((n : ℝ) - n₂) - kmSigmaR ρ k₀ k₂ * s) := by ring
    have hc₁ : si₁ * (s - t₁) + -si₂ * (s - t₂) = si₁ * (s - t₁) - si₂ * (s - t₂) := by ring
    rw [hx₁, hx₂, hx₁₂, hx₂₂, hxs, hx21, hx12, hx22, hc₁]
    dsimp only [si₁, si₂]
    ring

end Papers.arxiv_2606_05123

end
