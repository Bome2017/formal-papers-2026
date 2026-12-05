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

public import Papers.arxiv_2606_05123.KMDarkDecomp

/-!
# Dark Soliton and Kuznetsov–Ma Breather Bilinear Verification (`Sec. 2.3`)

This module establishes the time-differentiability and exact verification of both scalar Hirota
bilinear equations `scalarHirotaH1` and `scalarHirotaH2` for the third-order dark-soliton /
Kuznetsov–Ma breather interaction solution (`kmDarkG`, `kmDarkF`, `kmDarkSol`) of
`arXiv:2606.05123v1` (Section 2.3) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.hasDerivAt_kmDarkG`, `hasDerivAt_kmDarkFRaw`, `hasDerivAt_kmDarkF`:
  exact time derivatives of the third-order Hirota numerator and denominator.
* `Papers.arxiv_2606_05123.scalarHirotaH1_kmDarkHirota`,
  `scalarHirotaH2_kmDarkHirota`, `isDefocusingALAt_kmDarkSol`: exact verification of both scalar
  Hirota bilinear equations on `ℤ × ℝ` and pointwise `IsDefocusingALAt` away from denominator
  zeros.

## Source correspondence

* `paper.tex:691-744`: `hasDerivAt_kmDarkG`,
  `hasDerivAt_kmDarkF`, `scalarHirotaH1_kmDarkHirota`, `scalarHirotaH2_kmDarkHirota`,
  `isDefocusingALAt_kmDarkSol`.
-/

public section

namespace Papers.arxiv_2606_05123

open Complex

/-! ### Exact polynomial representation and time derivatives -/

private lemma kmDarkZ1_hasDerivAt (ρ k₀ k₁ n₁ t₁ : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n)
      (((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)) t := by
  have hre : HasDerivAt (fun s : ℝ ↦ k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * s)
      (-kmSigmaR ρ k₀ k₁) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul (kmSigmaR ρ k₀ k₁)).const_sub
      (k₁ * ((n : ℝ) - n₁))
  have him : HasDerivAt (fun s : ℝ ↦ kmSigmaI ρ k₀ k₁ * (s - t₁)) (kmSigmaI ρ k₀ k₁) t := by
    simpa [mul_one] using ((hasDerivAt_id t).sub_const t₁).const_mul (kmSigmaI ρ k₀ k₁)
  refine (hre.ofReal_comp.add (him.ofReal_comp.const_mul I)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp only [Pi.add_apply, kmDarkZ1_apply])

private lemma kmDarkZ2_hasDerivAt (ρ k₀ k₂ n₂ : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (kmDarkZ2 ρ k₀ k₂ n₂ n s : ℂ))
      ((-darkSigmaPos ρ k₀ k₂ : ℝ) : ℂ) t := by
  have hre : HasDerivAt (kmDarkZ2 ρ k₀ k₂ n₂ n) (-darkSigmaPos ρ k₀ k₂) t := by
    refine ((((hasDerivAt_id t).const_mul (darkSigmaPos ρ k₀ k₂)).const_sub
      (k₂ * ((n : ℝ) - n₂))).congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp only [kmDarkZ2_apply, id_eq])
  exact hre.ofReal_comp

/-- Polynomial expansion of `kmDarkG` in `(X₁, Y₁, X₂)`. -/
theorem kmDarkG_eq_poly (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    let X₁ := Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)
    let Y₁ := Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t))
    let X₂ := Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)
    let W₁ := (Real.exp (2 * kmPhi ρ k₁) : ℂ)
    let Z₂ := Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))
    let a₁₁ := (kmDarkA11 ρ k₁ : ℂ)
    let a₁₂ := kmDarkA12 ρ k₁ k₂
    let a₁₂c := starRingEnd ℂ (kmDarkA12 ρ k₁ k₂)
    let e := (ε : ℂ)
    kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t =
      1 - e * W₁ * X₁ - e * W₁⁻¹ * Y₁ - e * Z₂ * X₂ + e ^ 2 * a₁₁ * X₁ * Y₁ +
        e ^ 2 * a₁₂ * W₁ * Z₂ * X₁ * X₂ + e ^ 2 * a₁₂c * W₁⁻¹ * Z₂ * Y₁ * X₂ -
        e ^ 3 * a₁₁ * (a₁₂ * a₁₂c) * Z₂ * X₁ * Y₁ * X₂ := by
  dsimp only
  have hW : Complex.exp (2 * (kmPhi ρ k₁ : ℂ)) = (Real.exp (2 * kmPhi ρ k₁) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_exp]
  have hns : ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 : ℝ) : ℂ) =
      kmDarkA12 ρ k₁ k₂ * starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  simp only [kmDarkG_apply, kmDarkG1_apply, kmDarkG2_apply, kmDarkG3_apply, hns, Complex.exp_add,
    Complex.exp_sub, hW, div_eq_mul_inv]
  ring

private lemma kmDarkFRaw_eq_poly (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    let X₁ := Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)
    let Y₁ := Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t))
    let X₂ := Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ); let e := (ε : ℂ)
    let a₁₁ := (kmDarkA11 ρ k₁ : ℂ); let a₁₂ := kmDarkA12 ρ k₁ k₂
    let a₁₂c := starRingEnd ℂ (kmDarkA12 ρ k₁ k₂)
    kmDarkFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t =
      1 + e * X₁ + e * Y₁ + e * X₂ + e ^ 2 * a₁₁ * X₁ * Y₁ +
        e ^ 2 * a₁₂ * X₁ * X₂ + e ^ 2 * a₁₂c * Y₁ * X₂ +
        e ^ 3 * a₁₁ * (a₁₂ * a₁₂c) * X₁ * Y₁ * X₂ := by
  dsimp only
  have hns : ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 : ℝ) : ℂ) =
      kmDarkA12 ρ k₁ k₂ * starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  simp only [kmDarkFRaw_apply, hns, Complex.exp_add]
  ring

private lemma kmDark_monomials_hasDerivAt (ρ k₀ k₁ k₂ n₁ t₁ n₂ : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n s))
        ((((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)) *
          Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)) t ∧
      HasDerivAt (fun s ↦ Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n s)))
        ((((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ)) *
          Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t))) t ∧
      HasDerivAt (fun s ↦ Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n s : ℂ))
        (((-darkSigmaPos ρ k₀ k₂ : ℝ) : ℂ) * Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)) t := by
  have hz₁ := kmDarkZ1_hasDerivAt ρ k₀ k₁ n₁ t₁ n t
  have hz₁c : HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n s))
      (((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ)) t := by
    refine ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hz₁).congr_deriv ?_
    change starRingEnd ℂ (((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)) = _
    simp only [map_add, map_mul, conj_ofReal, conj_I]; ring
  have hz₂ := kmDarkZ2_hasDerivAt ρ k₀ k₂ n₂ n t
  exact ⟨hz₁.cexp.congr_deriv (mul_comm _ _), hz₁c.cexp.congr_deriv (mul_comm _ _),
    hz₂.cexp.congr_deriv (mul_comm _ _)⟩

/-- Exact time derivative of the third-order Hirota numerator `kmDarkG`. -/
theorem hasDerivAt_kmDarkG (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    let W₁ := (Real.exp (2 * kmPhi ρ k₁) : ℂ)
    let Z₂ := Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))
    let dz₁ : ℂ := ((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)
    let dz₁c : ℂ := ((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ)
    let dz₂ : ℂ := ((-darkSigmaPos ρ k₀ k₂ : ℝ) : ℂ)
    let X₁ := Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)
    let Y₁ := Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t))
    let X₂ := Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)
    let a₁₁ := (kmDarkA11 ρ k₁ : ℂ)
    let a₁₂ := kmDarkA12 ρ k₁ k₂
    let a₁₂c := starRingEnd ℂ (kmDarkA12 ρ k₁ k₂)
    let e := (ε : ℂ)
    HasDerivAt (kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n)
      (-e * W₁ * (dz₁ * X₁) - e * W₁⁻¹ * (dz₁c * Y₁) - e * Z₂ * (dz₂ * X₂) +
        e ^ 2 * a₁₁ * ((dz₁ + dz₁c) * (X₁ * Y₁)) +
        e ^ 2 * a₁₂ * W₁ * Z₂ * ((dz₁ + dz₂) * (X₁ * X₂)) +
        e ^ 2 * a₁₂c * W₁⁻¹ * Z₂ * ((dz₁c + dz₂) * (Y₁ * X₂)) -
        e ^ 3 * a₁₁ * (a₁₂ * a₁₂c) * Z₂ * ((dz₁ + dz₁c + dz₂) * (X₁ * Y₁ * X₂))) t := by
  dsimp only
  rcases kmDark_monomials_hasDerivAt ρ k₀ k₁ k₂ n₁ t₁ n₂ n t with ⟨hX₁, hY₁, hX₂⟩
  have hXY := hX₁.mul hY₁
  have hX₁₂ := hX₁.mul hX₂
  have hY₁₂ := hY₁.mul hX₂
  have hXY₂ := hXY.mul hX₂
  refine (((((((((hasDerivAt_const t (1 : ℂ)).sub
    (hX₁.const_mul ((ε : ℂ) * (Real.exp (2 * kmPhi ρ k₁) : ℂ)))).sub
    (hY₁.const_mul ((ε : ℂ) * (Real.exp (2 * kmPhi ρ k₁) : ℂ)⁻¹))).sub
    (hX₂.const_mul ((ε : ℂ) * Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))))).add
    (hXY.const_mul ((ε : ℂ) ^ 2 * (kmDarkA11 ρ k₁ : ℂ)))).add
    (hX₁₂.const_mul ((ε : ℂ) ^ 2 * kmDarkA12 ρ k₁ k₂ * (Real.exp (2 * kmPhi ρ k₁) : ℂ) *
      Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))))).add
    (hY₁₂.const_mul ((ε : ℂ) ^ 2 * starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) *
      (Real.exp (2 * kmPhi ρ k₁) : ℂ)⁻¹ * Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))))).sub
    (hXY₂.const_mul ((ε : ℂ) ^ 3 * (kmDarkA11 ρ k₁ : ℂ) *
      (kmDarkA12 ρ k₁ k₂ * starRingEnd ℂ (kmDarkA12 ρ k₁ k₂)) *
      Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
      rw [kmDarkG_eq_poly]
      ring)).congr_deriv (by simp only [Pi.mul_apply]; ring)

/-- Time derivative expression for `kmDarkFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t`. -/
noncomputable def kmDarkFRawDeriv (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  let dz₁ : ℂ := ((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)
  let dz₁c : ℂ := ((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ)
  let dz₂ : ℂ := ((-darkSigmaPos ρ k₀ k₂ : ℝ) : ℂ)
  let X₁ := Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)
  let Y₁ := Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t))
  let X₂ := Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)
  let a₁₁ := (kmDarkA11 ρ k₁ : ℂ)
  let a₁₂ := kmDarkA12 ρ k₁ k₂
  let a₁₂c := starRingEnd ℂ (kmDarkA12 ρ k₁ k₂)
  let e := (ε : ℂ)
  e * (dz₁ * X₁) + e * (dz₁c * Y₁) + e * (dz₂ * X₂) +
    e ^ 2 * a₁₁ * ((dz₁ + dz₁c) * (X₁ * Y₁)) +
    e ^ 2 * a₁₂ * ((dz₁ + dz₂) * (X₁ * X₂)) +
    e ^ 2 * a₁₂c * ((dz₁c + dz₂) * (Y₁ * X₂)) +
    e ^ 3 * a₁₁ * (a₁₂ * a₁₂c) * ((dz₁ + dz₁c + dz₂) * (X₁ * Y₁ * X₂))

@[simp] theorem kmDarkFRawDeriv_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkFRawDeriv ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t =
      (ε : ℂ) * ((((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)) *
          Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)) +
        (ε : ℂ) * ((((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ)) *
          Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t))) +
        (ε : ℂ) * (((-darkSigmaPos ρ k₀ k₂ : ℝ) : ℂ) *
          Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)) +
        (ε : ℂ) ^ 2 * (kmDarkA11 ρ k₁ : ℂ) *
          (((((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)) +
            (((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ))) *
            (Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) *
              Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)))) +
        (ε : ℂ) ^ 2 * kmDarkA12 ρ k₁ k₂ *
          (((((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)) +
            ((-darkSigmaPos ρ k₀ k₂ : ℝ) : ℂ)) *
            (Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) *
              Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ))) +
        (ε : ℂ) ^ 2 * starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) *
          (((((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ)) +
            ((-darkSigmaPos ρ k₀ k₂ : ℝ) : ℂ)) *
            (Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)) *
              Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ))) +
        (ε : ℂ) ^ 3 * (kmDarkA11 ρ k₁ : ℂ) *
          (kmDarkA12 ρ k₁ k₂ * starRingEnd ℂ (kmDarkA12 ρ k₁ k₂)) *
          (((((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)) +
            (((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ)) +
            ((-darkSigmaPos ρ k₀ k₂ : ℝ) : ℂ)) *
            (Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) *
              Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)) *
              Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ))) := by
  rfl

/-- Exact time derivative of the complex-exponential denominator `kmDarkFRaw`. -/
theorem hasDerivAt_kmDarkFRaw (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (kmDarkFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n)
      (kmDarkFRawDeriv ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t) t := by
  rw [kmDarkFRawDeriv_apply]
  rcases kmDark_monomials_hasDerivAt ρ k₀ k₁ k₂ n₁ t₁ n₂ n t with ⟨hX₁, hY₁, hX₂⟩
  have hXY := hX₁.mul hY₁
  have hX₁₂ := hX₁.mul hX₂
  have hY₁₂ := hY₁.mul hX₂
  have hXY₂ := hXY.mul hX₂
  refine (((((((((hasDerivAt_const t (1 : ℂ)).add (hX₁.const_mul (ε : ℂ))).add
    (hY₁.const_mul (ε : ℂ))).add (hX₂.const_mul (ε : ℂ))).add
    (hXY.const_mul ((ε : ℂ) ^ 2 * (kmDarkA11 ρ k₁ : ℂ)))).add
    (hX₁₂.const_mul ((ε : ℂ) ^ 2 * kmDarkA12 ρ k₁ k₂))).add
    (hY₁₂.const_mul ((ε : ℂ) ^ 2 * starRingEnd ℂ (kmDarkA12 ρ k₁ k₂)))).add
    (hXY₂.const_mul ((ε : ℂ) ^ 3 * (kmDarkA11 ρ k₁ : ℂ) *
      (kmDarkA12 ρ k₁ k₂ * starRingEnd ℂ (kmDarkA12 ρ k₁ k₂))))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]
      rw [kmDarkFRaw_eq_poly]
      ring)).congr_deriv (by simp only [Pi.mul_apply]; ring)

/-- Exact time derivative of the real denominator `kmDarkF`. -/
theorem hasDerivAt_kmDarkF (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    let dz₁ : ℂ := ((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)
    let dz₁c : ℂ := ((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ)
    let dz₂ : ℂ := ((-darkSigmaPos ρ k₀ k₂ : ℝ) : ℂ)
    let X₁ := Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)
    let Y₁ := Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t))
    let X₂ := Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)
    let a₁₁ := (kmDarkA11 ρ k₁ : ℂ)
    let a₁₂ := kmDarkA12 ρ k₁ k₂
    let a₁₂c := starRingEnd ℂ (kmDarkA12 ρ k₁ k₂)
    let e := (ε : ℂ)
    HasDerivAt (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n)
      (e * (dz₁ * X₁) + e * (dz₁c * Y₁) + e * (dz₂ * X₂) +
        e ^ 2 * a₁₁ * ((dz₁ + dz₁c) * (X₁ * Y₁)) +
        e ^ 2 * a₁₂ * ((dz₁ + dz₂) * (X₁ * X₂)) +
        e ^ 2 * a₁₂c * ((dz₁c + dz₂) * (Y₁ * X₂)) +
        e ^ 3 * a₁₁ * (a₁₂ * a₁₂c) * ((dz₁ + dz₁c + dz₂) * (X₁ * Y₁ * X₂))).re t := by
  have hraw := hasDerivAt_kmDarkFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t
  rw [kmDarkFRawDeriv_apply] at hraw
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hraw).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Function.comp_def, Complex.reCLM_apply, (kmDarkFRaw_eq_ofReal _ _ _ _ _ _ _ _ n s).1,
    Complex.ofReal_re]

private lemma deriv_ofReal_kmDarkF_eq_deriv_kmDarkFRaw (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ)
    (n : ℤ) (t : ℝ) :
    Complex.ofReal (deriv (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n) t) =
      deriv (kmDarkFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n) t := by
  have hF := (hasDerivAt_kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t).ofReal_comp
  have hRaw := hasDerivAt_kmDarkFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t
  have hF' : HasDerivAt (kmDarkFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n)
      (Complex.ofReal (deriv (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n) t)) t := by
    rw [(hasDerivAt_kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t).deriv]
    refine hF.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    exact (kmDarkFRaw_eq_ofReal ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n s).1
  rw [hRaw.deriv]
  exact hF'.unique hRaw

/-! ### Parameter specialization and verification of `H₁` and `H₂` -/

private lemma abs_sinh_lt_of_delta' {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) :
    k₁ + k₂ ≠ 0 := by
  have hr_pos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hrρ_pos : 0 < √(1 - ρ ^ 2) / ρ := div_pos hr_pos hρ0
  have hsh_lt : |Real.sinh (k₂ / 2)| < Real.sinh (|k₁| / 2) := by
    rw [hirotaDelta_apply, abs_mul, abs_of_pos hrρ_pos] at hδ₂
    rw [kmDelta_apply] at hδ₁
    nlinarith [div_mul_cancel₀ (1 : ℝ) hrρ_pos.ne']
  have habs_lt : |k₂| / 2 < |k₁| / 2 := by
    rw [Real.abs_sinh, show |k₂ / 2| = |k₂| / 2 by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]] at hsh_lt
    exact Real.sinh_strictMono.lt_iff_lt.mp hsh_lt
  intro hsum
  have hk2 : k₂ = -k₁ := by linarith
  rw [hk2, abs_neg] at habs_lt
  linarith

private lemma kmDarkA12_conj_eq_factored {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₂ : k₂ ≠ 0) :
    let U₁ : ℂ := (Real.exp k₁ : ℂ)
    let U₂ : ℂ := (Real.exp k₂ : ℂ)
    let W₁ : ℂ := (Real.exp (2 * kmPhi ρ k₁) : ℂ)
    let Z₂ : ℂ := Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))
    starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) * (U₁ * U₂ - 1) * (W₁ - Z₂) =
      -(U₁ - U₂) * (W₁ * Z₂ - 1) := by
  intro U₁ U₂ W₁ Z₂
  have hfac := kmDarkA12_eq_factored hρ0 hρ1 hδ₁ hδ₂ hk₂
  have hsum_ne : k₁ + k₂ ≠ 0 := abs_sinh_lt_of_delta' hρ0 hρ1 hδ₁ hδ₂
  have hU₁₂ : U₁ * U₂ - 1 ≠ 0 := by
    have h1 : Real.exp (k₁ + k₂) ≠ 1 := fun h ↦ hsum_ne (Real.exp_injective (by simpa using h))
    have h2 : U₁ * U₂ - 1 = ((Real.exp (k₁ + k₂) - 1 : ℝ) : ℂ) := by
      simp only [U₁, U₂]; rw [← Complex.ofReal_mul, ← Real.exp_add]; push_cast; rfl
    rw [h2]; exact_mod_cast sub_ne_zero.mpr h1
  have hZ₂_norm : ‖Z₂‖ = 1 := by
    rw [show Z₂ = Complex.exp (((2 * darkTheta ρ k₂ : ℝ) : ℂ) * I) by
      dsimp only [Z₂]; push_cast; ring_nf, Complex.norm_exp_ofReal_mul_I]
  have hZ₂_ne : Z₂ ≠ 0 := Complex.exp_ne_zero _
  have hZ₂_conj : starRingEnd ℂ Z₂ = Z₂⁻¹ := by
    have hns : Complex.normSq Z₂ = 1 := by rw [Complex.normSq_eq_norm_sq, hZ₂_norm, one_pow]
    have hmul : Z₂ * starRingEnd ℂ Z₂ = 1 := by rw [Complex.mul_conj, hns, Complex.ofReal_one]
    exact (inv_eq_of_mul_eq_one_right hmul).symm
  have hW₁_norm : ‖W₁‖ = Real.exp (2 * kmPhi ρ k₁) := by
    simp only [W₁, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hW₁_gt : 1 < ‖W₁‖ := by
    rw [hW₁_norm, Real.one_lt_exp_iff]; linarith [kmPhi_pos hδ₁]
  have hWZ_ne : W₁ - Z₂ ≠ 0 := by
    intro h0
    have hnm := congrArg norm (sub_eq_zero.mp h0)
    rw [hZ₂_norm] at hnm
    linarith
  have hW₁_exp : Complex.exp (2 * (kmPhi ρ k₁ : ℂ)) = W₁ := by
    simp only [W₁, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hden_eq : (((Real.exp (k₁ + k₂) - 1 : ℝ) : ℂ)) = U₁ * U₂ - 1 := by
    simp only [U₁, U₂]; rw [← Complex.ofReal_mul, ← Real.exp_add]; push_cast; rfl
  have hnum_eq : ((Real.exp k₁ - Real.exp k₂ : ℝ) : ℂ) = U₁ - U₂ := by
    simp only [U₁, U₂]; push_cast; rfl
  have hW₁c : starRingEnd ℂ W₁ = W₁ := conj_ofReal _
  have hU₁c : starRingEnd ℂ U₁ = U₁ := conj_ofReal _
  have hU₂c : starRingEnd ℂ U₂ = U₂ := conj_ofReal _
  rw [hfac, Complex.exp_add, hW₁_exp, hden_eq, hnum_eq]
  change starRingEnd ℂ (-(U₁ - U₂) * (W₁ - Z₂) / ((U₁ * U₂ - 1) * (W₁ * Z₂ - 1))) *
    (U₁ * U₂ - 1) * (W₁ - Z₂) = -(U₁ - U₂) * (W₁ * Z₂ - 1)
  simp only [map_div₀, map_mul, map_neg, map_sub, map_one, hU₁c, hU₂c, hW₁c, hZ₂_conj]
  have hWZ_inv : W₁ * Z₂⁻¹ - 1 ≠ 0 := by
    intro h0
    apply hWZ_ne
    have hzz : Z₂ * Z₂⁻¹ = 1 := mul_inv_cancel₀ hZ₂_ne
    linear_combination -W₁ * hzz + Z₂ * h0
  field_simp [hU₁₂, hWZ_inv, hZ₂_ne]

private lemma kmDark_params_poly {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₂ : k₂ ≠ 0) :
    let R : ℂ := (ρ : ℂ) ^ 2
    let U₁ : ℂ := (Real.exp k₁ : ℂ)
    let U₂ : ℂ := (Real.exp k₂ : ℂ)
    let W₁ : ℂ := (Real.exp (2 * kmPhi ρ k₁) : ℂ)
    let Z₂ : ℂ := Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))
    let a₁₁ : ℂ := (kmDarkA11 ρ k₁ : ℂ)
    let a₁₂ : ℂ := kmDarkA12 ρ k₁ k₂
    let a₁₂c : ℂ := starRingEnd ℂ (kmDarkA12 ρ k₁ k₂)
    U₁ ≠ 0 ∧ U₂ ≠ 0 ∧ W₁ ≠ 0 ∧ Z₂ ≠ 0 ∧ U₁ + 1 ≠ 0 ∧ U₁ * U₂ - 1 ≠ 0 ∧
      W₁ * Z₂ - 1 ≠ 0 ∧ W₁ - Z₂ ≠ 0 ∧ (U₂ + Z₂) * (U₂ * Z₂ + 1) ≠ 0 ∧
      R * ((U₁ + W₁) * (U₁ * W₁ + 1)) = W₁ * (U₁ - 1) ^ 2 ∧
      R * ((U₂ + Z₂) * (U₂ * Z₂ + 1)) = Z₂ * (U₂ - 1) ^ 2 ∧
      a₁₁ * W₁ * (U₁ + 1) ^ 2 = -U₁ * (W₁ - 1) ^ 2 ∧
      a₁₂ * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1) = -(U₁ - U₂) * (W₁ - Z₂) ∧
      a₁₂c * (U₁ * U₂ - 1) * (W₁ - Z₂) = -(U₁ - U₂) * (W₁ * Z₂ - 1) := by
  intro R U₁ U₂ W₁ Z₂ a₁₁ a₁₂ a₁₂c
  have hU₁ : U₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hU₂ : U₂ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hW₁ : W₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hZ₂ : Z₂ ≠ 0 := Complex.exp_ne_zero _
  have hU₁₁ : U₁ + 1 ≠ 0 := by
    have hp : (0 : ℝ) < Real.exp k₁ + 1 := by positivity
    rw [show U₁ + 1 = ((Real.exp k₁ + 1 : ℝ) : ℂ) by dsimp only [U₁]; push_cast; rfl]
    exact_mod_cast hp.ne'
  have hsum : k₁ + k₂ ≠ 0 := abs_sinh_lt_of_delta' hρ0 hρ1 hδ₁ hδ₂
  have hU₁₂ : U₁ * U₂ - 1 ≠ 0 := by
    have h1 : Real.exp (k₁ + k₂) ≠ 1 := fun h ↦ hsum (Real.exp_injective (by simpa using h))
    have h2 : U₁ * U₂ - 1 = ((Real.exp (k₁ + k₂) - 1 : ℝ) : ℂ) := by
      simp only [U₁, U₂]; rw [← Complex.ofReal_mul, ← Real.exp_add]; push_cast; rfl
    rw [h2]; exact_mod_cast sub_ne_zero.mpr h1
  have hZ₂_norm : ‖Z₂‖ = 1 := by
    rw [show Z₂ = Complex.exp (((2 * darkTheta ρ k₂ : ℝ) : ℂ) * I) by
      dsimp only [Z₂]; push_cast; ring_nf, Complex.norm_exp_ofReal_mul_I]
  have hW₁_gt : 1 < ‖W₁‖ := by
    rw [show ‖W₁‖ = Real.exp (2 * kmPhi ρ k₁) by
      simp only [W₁, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le],
      Real.one_lt_exp_iff]
    linarith [kmPhi_pos hδ₁]
  have hWZ_ne : W₁ * Z₂ - 1 ≠ 0 := by
    intro h0
    have hn := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_mul, hZ₂_norm, mul_one, norm_one] at hn
    linarith
  have hWmZ_ne : W₁ - Z₂ ≠ 0 := by
    intro h0
    have hn := congrArg norm (sub_eq_zero.mp h0)
    rw [hZ₂_norm] at hn
    linarith
  have hR₁ : R * ((U₁ + W₁) * (U₁ * W₁ + 1)) = W₁ * (U₁ - 1) ^ 2 := by
    have hdisp := km_dispersion_sq hρ0 hρ1 hδ₁
    set u₁ := Real.exp (k₁ / 2)
    set w₁ := Real.exp (kmPhi ρ k₁)
    have hu_ne : u₁ ≠ 0 := (Real.exp_pos _).ne'
    have hw_ne : w₁ ≠ 0 := (Real.exp_pos _).ne'
    have hu2 : u₁ ^ 2 = Real.exp k₁ := by rw [sq, ← Real.exp_add, add_halves]
    have hw2 : w₁ ^ 2 = Real.exp (2 * kmPhi ρ k₁) := by rw [sq, ← Real.exp_add, ← two_mul]
    rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg] at hdisp
    change (1 - ρ ^ 2) * ((u₁ - u₁⁻¹) / 2) ^ 2 = ρ ^ 2 * ((w₁ + w₁⁻¹) / 2) ^ 2 at hdisp
    have hmul := congrArg (· * (4 * u₁ ^ 2 * w₁ ^ 2)) hdisp
    have h1 : (1 - ρ ^ 2) * ((u₁ - u₁⁻¹) / 2) ^ 2 * (4 * u₁ ^ 2 * w₁ ^ 2) =
        (1 - ρ ^ 2) * w₁ ^ 2 * (u₁ ^ 2 - 1) ^ 2 := by
      field_simp [hu_ne, hw_ne]; ring
    have h2 : ρ ^ 2 * ((w₁ + w₁⁻¹) / 2) ^ 2 * (4 * u₁ ^ 2 * w₁ ^ 2) =
        ρ ^ 2 * u₁ ^ 2 * (w₁ ^ 2 + 1) ^ 2 := by
      field_simp [hu_ne, hw_ne]; ring
    rw [h1, h2, hu2, hw2] at hmul
    have hreal : ρ ^ 2 * ((Real.exp k₁ + Real.exp (2 * kmPhi ρ k₁)) *
        (Real.exp k₁ * Real.exp (2 * kmPhi ρ k₁) + 1)) =
        Real.exp (2 * kmPhi ρ k₁) * (Real.exp k₁ - 1) ^ 2 := by linear_combination -hmul
    have hC := congrArg Complex.ofReal hreal
    simpa only [R, U₁, W₁, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_one] using hC
  have hR₂ : R * ((U₂ + Z₂) * (U₂ * Z₂ + 1)) = Z₂ * (U₂ - 1) ^ 2 := by
    rcases abs_le.mp hδ₂.le with ⟨hlo, hhi⟩
    have hcos : Real.cos (darkTheta ρ k₂) = hirotaDelta ρ k₂ := by
      rw [darkTheta_apply]; exact Real.cos_arccos hlo hhi
    have hdisp : (1 - ρ ^ 2) * Real.sinh (k₂ / 2) ^ 2 =
        ρ ^ 2 * Real.cos (darkTheta ρ k₂) ^ 2 := by
      rw [hcos, hirotaDelta_apply]; field_simp [hρ0.ne']; rw [Real.sq_sqrt (by nlinarith)]
    set u₂ : ℂ := (Real.exp (k₂ / 2) : ℂ)
    set z₂ : ℂ := Complex.exp (I * (darkTheta ρ k₂ : ℂ))
    have hu_ne : u₂ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hz_ne : z₂ ≠ 0 := Complex.exp_ne_zero _
    have hu2 : u₂ ^ 2 = U₂ := by rw [← Complex.ofReal_pow, sq, ← Real.exp_add, add_halves]
    have hz2 : z₂ ^ 2 = Z₂ := by rw [sq, ← Complex.exp_add]; congr 1; ring
    have hsh : (Real.sinh (k₂ / 2) : ℂ) = (u₂ - u₂⁻¹) / 2 := by
      rw [Real.sinh_eq, Real.exp_neg]
      simp only [u₂, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_inv,
        Complex.ofReal_ofNat]
    have hch : (Real.cos (darkTheta ρ k₂) : ℂ) = (z₂ + z₂⁻¹) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, neg_mul, mul_comm (darkTheta ρ k₂ : ℂ) I,
        Complex.exp_neg]
    have hdispC : (1 - R) * (Real.sinh (k₂ / 2) : ℂ) ^ 2 =
        R * (Real.cos (darkTheta ρ k₂) : ℂ) ^ 2 := by
      rw [show 1 - R = ((1 - ρ ^ 2 : ℝ) : ℂ) by dsimp only [R]; push_cast; rfl]
      dsimp only [R]
      exact_mod_cast hdisp
    rw [hsh, hch] at hdispC
    have hmul := congrArg (· * (4 * u₂ ^ 2 * z₂ ^ 2)) hdispC
    have h1 : (1 - R) * ((u₂ - u₂⁻¹) / 2) ^ 2 * (4 * u₂ ^ 2 * z₂ ^ 2) =
        (1 - R) * z₂ ^ 2 * (u₂ ^ 2 - 1) ^ 2 := by field_simp [hu_ne, hz_ne]; ring
    have h2 : R * ((z₂ + z₂⁻¹) / 2) ^ 2 * (4 * u₂ ^ 2 * z₂ ^ 2) =
        R * u₂ ^ 2 * (z₂ ^ 2 + 1) ^ 2 := by field_simp [hu_ne, hz_ne]; ring
    rw [h1, h2, hu2, hz2] at hmul
    linear_combination -hmul
  have hA₂ : (U₂ + Z₂) * (U₂ * Z₂ + 1) ≠ 0 := by
    intro h0
    have hZ : Z₂ * (U₂ - 1) ^ 2 = 0 := by rw [← hR₂, h0, mul_zero]
    rcases mul_eq_zero.mp hZ with hz0 | hu0
    · exact hZ₂ hz0
    · have hU21 : Real.exp k₂ = 1 :=
        Complex.ofReal_injective (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hu0))
      exact hk₂ (Real.exp_injective (by simpa using hU21))
  have ha₁₁ : a₁₁ * W₁ * (U₁ + 1) ^ 2 = -U₁ * (W₁ - 1) ^ 2 := by
    set u₁ := Real.exp (k₁ / 2)
    set w₁ := Real.exp (kmPhi ρ k₁)
    have hu_ne : u₁ ≠ 0 := (Real.exp_pos _).ne'
    have hw_ne : w₁ ≠ 0 := (Real.exp_pos _).ne'
    have hu2 : u₁ ^ 2 = Real.exp k₁ := by rw [sq, ← Real.exp_add, add_halves]
    have hw2 : w₁ ^ 2 = Real.exp (2 * kmPhi ρ k₁) := by rw [sq, ← Real.exp_add, ← two_mul]
    have hreal : kmA11 ρ k₁ * Real.exp (2 * kmPhi ρ k₁) * (Real.exp k₁ + 1) ^ 2 =
        -Real.exp k₁ * (Real.exp (2 * kmPhi ρ k₁) - 1) ^ 2 := by
      rw [kmA11_apply, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg, ← hu2, ← hw2]
      field_simp [hu_ne, hw_ne, (show 0 < u₁ ^ 2 + 1 by positivity).ne']
      ring
    have hC := congrArg Complex.ofReal hreal
    simpa only [a₁₁, U₁, W₁, kmDarkA11_apply, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_neg] using hC
  have ha₁₂ : a₁₂ * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1) = -(U₁ - U₂) * (W₁ - Z₂) := by
    have hfac := kmDarkA12_eq_factored hρ0 hρ1 hδ₁ hδ₂ hk₂
    have hWexp : Complex.exp (2 * (kmPhi ρ k₁ : ℂ)) = W₁ := by
      dsimp only [W₁]; rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_exp]
    have hden : ((Real.exp (k₁ + k₂) - 1 : ℝ) : ℂ) = U₁ * U₂ - 1 := by
      simp only [U₁, U₂]; rw [← Complex.ofReal_mul, ← Real.exp_add]; push_cast; rfl
    have hnum : ((Real.exp k₁ - Real.exp k₂ : ℝ) : ℂ) = U₁ - U₂ := by
      simp only [U₁, U₂]; push_cast; rfl
    dsimp only [a₁₂]
    rw [hfac, Complex.exp_add, hWexp, hden, hnum]
    change -(U₁ - U₂) * (W₁ - Z₂) / ((U₁ * U₂ - 1) * (W₁ * Z₂ - 1)) * (U₁ * U₂ - 1) *
        (W₁ * Z₂ - 1) = -(U₁ - U₂) * (W₁ - Z₂)
    field_simp [hU₁₂, hWZ_ne]
  have ha₁₂c : a₁₂c * (U₁ * U₂ - 1) * (W₁ - Z₂) = -(U₁ - U₂) * (W₁ * Z₂ - 1) :=
    kmDarkA12_conj_eq_factored hρ0 hρ1 hδ₁ hδ₂ hk₂
  exact ⟨hU₁, hU₂, hW₁, hZ₂, hU₁₁, hU₁₂, hWZ_ne, hWmZ_ne, hA₂, hR₁, hR₂, ha₁₁, ha₁₂, ha₁₂c⟩

private lemma kmDark_exp_shift {ρ k₀ k₁ k₂ n₁ t₁ n₂ : ℝ} (n : ℤ) (t : ℝ) :
    let U₁ : ℂ := (Real.exp k₁ : ℂ)
    let U₂ : ℂ := (Real.exp k₂ : ℂ)
    let X₁ := Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)
    let Y₁ := Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t))
    let X₂ := Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)
    Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ (n + 1) t) = U₁ * X₁ ∧
      Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ (n + 1) t)) = U₁ * Y₁ ∧
      Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ (n + 1) t : ℂ) = U₂ * X₂ ∧
      Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ (n - 1) t) = U₁⁻¹ * X₁ ∧
      Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ (n - 1) t)) = U₁⁻¹ * Y₁ ∧
      Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ (n - 1) t : ℂ) = U₂⁻¹ * X₂ := by
  have hp₁ : kmDarkZ1 ρ k₀ k₁ n₁ t₁ (n + 1) t = (k₁ : ℂ) + kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t := by
    simp only [kmDarkZ1_apply, Int.cast_add, Int.cast_one]; push_cast; ring
  have hm₁ : kmDarkZ1 ρ k₀ k₁ n₁ t₁ (n - 1) t = -(k₁ : ℂ) + kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t := by
    simp only [kmDarkZ1_apply, Int.cast_sub, Int.cast_one]; push_cast; ring
  have hp₂ : (kmDarkZ2 ρ k₀ k₂ n₂ (n + 1) t : ℂ) =
      (k₂ : ℂ) + (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ) := by
    simp only [kmDarkZ2_apply, Int.cast_add, Int.cast_one]; push_cast; ring
  have hm₂ : (kmDarkZ2 ρ k₀ k₂ n₂ (n - 1) t : ℂ) =
      -(k₂ : ℂ) + (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ) := by
    simp only [kmDarkZ2_apply, Int.cast_sub, Int.cast_one]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp₁, Complex.exp_add, Complex.ofReal_exp]
  · rw [hp₁, map_add, conj_ofReal, Complex.exp_add, Complex.ofReal_exp]
  · rw [hp₂, Complex.exp_add, Complex.ofReal_exp]
  · rw [hm₁, Complex.exp_add, Complex.exp_neg, Complex.ofReal_exp]
  · rw [hm₁, map_add, map_neg, conj_ofReal, Complex.exp_add, Complex.exp_neg, Complex.ofReal_exp]
  · rw [hm₂, Complex.exp_add, Complex.exp_neg, Complex.ofReal_exp]

/-- Exact satisfaction of `scalarHirotaH1` by `(kmDarkG, kmDarkF)` on `0 < ρ < 1` with `δ₁ > 1`,
`|δ₂| < 1`, `k₂ ≠ 0`. -/
theorem scalarHirotaH1_kmDarkHirota {ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ} (n : ℤ) (t : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1)
    (hk₂ : k₂ ≠ 0) :
    scalarHirotaH1 ρ k₀ (kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε)
      (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε) n t = 0 := by
  rcases kmDark_params_poly hρ0 hρ1 hδ₁ hδ₂ hk₂ with
    ⟨hU₁, hU₂, hW₁, hZ₂, hU₁₁, hU₁₂, hWZ_ne, hWmZ_ne, hA₂, hR₁, hR₂, ha₁₁, ha₁₂, ha₁₂c⟩
  rcases kmDark_K_vanish hU₁₁ hU₁₂ hWZ_ne hWmZ_ne hR₁ hR₂ ha₁₁ ha₁₂ ha₁₂c with
    ⟨hD₁, hD₂, hK₁₁, _, _⟩
  rcases kmDark_L_vanish hU₁₁ hU₁₂ hWZ_ne hWmZ_ne hA₂ hR₁ hR₂ ha₁₁ ha₁₂ ha₁₂c with
    ⟨hL₁₂, hL₁₂c, _, hM₁⟩
  set R : ℂ := (ρ : ℂ) ^ 2
  set U₁ : ℂ := (Real.exp k₁ : ℂ)
  set U₂ : ℂ := (Real.exp k₂ : ℂ)
  set W₁ : ℂ := (Real.exp (2 * kmPhi ρ k₁) : ℂ)
  set Z₂ : ℂ := Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))
  set a₁₁ : ℂ := (kmDarkA11 ρ k₁ : ℂ)
  set a₁₂ : ℂ := kmDarkA12 ρ k₁ k₂
  set a₁₂c : ℂ := starRingEnd ℂ (kmDarkA12 ρ k₁ k₂)
  set X₁ := Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)
  set Y₁ := Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t))
  set X₂ := Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)
  set e : ℂ := (ε : ℂ)
  set c₀ : ℂ := (Real.cos k₀ : ℂ)
  set J : ℂ := I * (Real.sin k₀ : ℂ)
  have hdec := kmDark_H1_decomp (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (e := e) (c₀ := c₀) (J := J)
    hU₁ hU₂ hW₁ hZ₂ hD₁ hD₂ hK₁₁ hL₁₂ hL₁₂c hM₁ hWZ_ne hWmZ_ne ha₁₂ ha₁₂c
  have hsh := kmDark_exp_shift (ρ := ρ) (k₀ := k₀) (k₁ := k₁) (k₂ := k₂) (n₁ := n₁)
    (t₁ := t₁) (n₂ := n₂) n t
  have hsk₁ : (Real.sinh k₁ : ℂ) = (U₁ - U₁⁻¹) / 2 := by
    simp only [U₁, Real.sinh_eq, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_exp,
      Complex.ofReal_ofNat, Real.exp_neg, Complex.ofReal_inv]
  have hsp₁ : (Real.sinh (2 * kmPhi ρ k₁) : ℂ) = (W₁ - W₁⁻¹) / 2 := by
    simp only [W₁, Real.sinh_eq, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_exp,
      Complex.ofReal_ofNat, Real.exp_neg, Complex.ofReal_inv]
  have hdz₁ : I * (((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)) =
      -(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀ := by
    rw [kmSigmaR_apply, kmSigmaI_apply]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_ofNat, hsk₁, hsp₁]
    simp only [R, c₀, J]
    have hI2 : I * I = (-1 : ℂ) := I_mul_I
    linear_combination
      (2 * (ρ : ℂ) ^ 2 * ((W₁ - W₁⁻¹) / 2) * (Real.cos k₀ : ℂ)) * hI2
  have hdz₁c : I * (((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ)) =
      -(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀ := by
    rw [kmSigmaR_apply, kmSigmaI_apply]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_ofNat, hsk₁, hsp₁]
    simp only [R, c₀, J]
    have hI2 : I * I = (-1 : ℂ) := I_mul_I
    linear_combination
      -(2 * (ρ : ℂ) ^ 2 * ((W₁ - W₁⁻¹) / 2) * (Real.cos k₀ : ℂ)) * hI2
  have hdz₂ : I * ((-darkSigmaPos ρ k₀ k₂ : ℝ) : ℂ) =
      -R * (Z₂ - Z₂⁻¹) * c₀ - (1 - R) * (U₂ - U₂⁻¹) * J := by
    have hsk₂ : (Real.sinh k₂ : ℂ) = (U₂ - U₂⁻¹) / 2 := by
      simp only [U₂, Real.sinh_eq, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_exp,
        Complex.ofReal_ofNat, Real.exp_neg, Complex.ofReal_inv]
    have hsθ₂ : 2 * I * (Real.sin (2 * darkTheta ρ k₂) : ℂ) = Z₂ - Z₂⁻¹ := by
      have harg : 2 * I * (darkTheta ρ k₂ : ℂ) = ((2 * darkTheta ρ k₂ : ℝ) : ℂ) * I := by
        push_cast; ring
      have hargn : -(((2 * darkTheta ρ k₂ : ℝ) : ℂ) * I) =
          ((-(2 * darkTheta ρ k₂) : ℝ) : ℂ) * I := by push_cast; ring
      rw [show Z₂ = Complex.exp (((2 * darkTheta ρ k₂ : ℝ) : ℂ) * I) from congrArg Complex.exp harg,
        ← Complex.exp_neg, hargn, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [darkSigmaPos_apply]
    simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_ofNat, hsk₂]
    simp only [R, c₀, J]
    linear_combination (-(ρ : ℂ) ^ 2 * (Real.cos k₀ : ℂ)) * hsθ₂
  have hexpp : Complex.exp (I * (k₀ : ℂ)) = c₀ + J := by
    rw [mul_comm I (k₀ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [c₀, J]; ring
  have hexpm : Complex.exp (-I * (k₀ : ℂ)) = c₀ - J := by
    rw [show -I * (k₀ : ℂ) = ((-k₀ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp only [c₀, J, Complex.ofReal_neg]; ring
  have hI_Idg :
      I * deriv (kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n) t =
        kmDarkPolyDG W₁ Z₂ a₁₁ a₁₂ a₁₂c e
          (-(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀)
          (-(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀)
          (-R * (Z₂ - Z₂⁻¹) * c₀ - (1 - R) * (U₂ - U₂⁻¹) * J) X₁ Y₁ X₂ := by
    have hdr := (hasDerivAt_kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t).deriv
    rw [hdr]
    set dz₁ : ℂ := ((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)
    set dz₁c : ℂ := ((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ)
    set dz₂ : ℂ := ((-darkSigmaPos ρ k₀ k₂ : ℝ) : ℂ)
    calc I * (-e * W₁ * (dz₁ * X₁) - e * W₁⁻¹ * (dz₁c * Y₁) - e * Z₂ * (dz₂ * X₂) +
            e ^ 2 * a₁₁ * ((dz₁ + dz₁c) * (X₁ * Y₁)) +
            e ^ 2 * a₁₂ * W₁ * Z₂ * ((dz₁ + dz₂) * (X₁ * X₂)) +
            e ^ 2 * a₁₂c * W₁⁻¹ * Z₂ * ((dz₁c + dz₂) * (Y₁ * X₂)) -
            e ^ 3 * a₁₁ * (a₁₂ * a₁₂c) * Z₂ * ((dz₁ + dz₁c + dz₂) * (X₁ * Y₁ * X₂)))
        = -e * W₁ * ((I * dz₁) * X₁) - e * W₁⁻¹ * ((I * dz₁c) * Y₁) -
            e * Z₂ * ((I * dz₂) * X₂) +
            e ^ 2 * a₁₁ * ((I * dz₁ + I * dz₁c) * (X₁ * Y₁)) +
            e ^ 2 * a₁₂ * W₁ * Z₂ * ((I * dz₁ + I * dz₂) * (X₁ * X₂)) +
            e ^ 2 * a₁₂c * W₁⁻¹ * Z₂ * ((I * dz₁c + I * dz₂) * (Y₁ * X₂)) -
            e ^ 3 * a₁₁ * a₁₂ * a₁₂c * Z₂ * ((I * dz₁ + I * dz₁c + I * dz₂) * (X₁ * Y₁ * X₂)) :=
          by ring
      _ = _ := by rw [hdz₁, hdz₁c, hdz₂, kmDarkPolyDG_apply]
  have hI_Idf :
      I * (Complex.ofReal (deriv (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n) t)) =
        kmDarkPolyDF a₁₁ a₁₂ a₁₂c e
          (-(1 - R) * (U₁ - U₁⁻¹) * J - R * (W₁ - W₁⁻¹) * c₀)
          (-(1 - R) * (U₁ - U₁⁻¹) * J + R * (W₁ - W₁⁻¹) * c₀)
          (-R * (Z₂ - Z₂⁻¹) * c₀ - (1 - R) * (U₂ - U₂⁻¹) * J) X₁ Y₁ X₂ := by
    have hdr := (hasDerivAt_kmDarkFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t).deriv
    rw [kmDarkFRawDeriv_apply] at hdr
    rw [deriv_ofReal_kmDarkF_eq_deriv_kmDarkFRaw, hdr]
    set dz₁ : ℂ := ((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)
    set dz₁c : ℂ := ((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ)
    set dz₂ : ℂ := ((-darkSigmaPos ρ k₀ k₂ : ℝ) : ℂ)
    calc I * (e * (dz₁ * X₁) + e * (dz₁c * Y₁) + e * (dz₂ * X₂) +
            e ^ 2 * a₁₁ * ((dz₁ + dz₁c) * (X₁ * Y₁)) +
            e ^ 2 * a₁₂ * ((dz₁ + dz₂) * (X₁ * X₂)) +
            e ^ 2 * a₁₂c * ((dz₁c + dz₂) * (Y₁ * X₂)) +
            e ^ 3 * a₁₁ * (a₁₂ * a₁₂c) * ((dz₁ + dz₁c + dz₂) * (X₁ * Y₁ * X₂)))
        = e * ((I * dz₁) * X₁) + e * ((I * dz₁c) * Y₁) + e * ((I * dz₂) * X₂) +
            e ^ 2 * a₁₁ * ((I * dz₁ + I * dz₁c) * (X₁ * Y₁)) +
            e ^ 2 * a₁₂ * ((I * dz₁ + I * dz₂) * (X₁ * X₂)) +
            e ^ 2 * a₁₂c * ((I * dz₁c + I * dz₂) * (Y₁ * X₂)) +
            e ^ 3 * a₁₁ * a₁₂ * a₁₂c * ((I * dz₁ + I * dz₁c + I * dz₂) * (X₁ * Y₁ * X₂)) := by
          ring
      _ = _ := by rw [hdz₁, hdz₁c, hdz₂, kmDarkPolyDF_apply]
  rw [scalarHirotaH1_apply]
  have hf_n : (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t : ℂ) = kmDarkPolyF a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂ := by
    rw [← (kmDarkFRaw_eq_ofReal ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t).1, kmDarkFRaw_eq_poly,
      kmDarkPolyF_apply]
    ring
  have hf_p : (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n + 1) t : ℂ) =
      kmDarkPolyF a₁₁ a₁₂ a₁₂c e (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) := by
    rw [← (kmDarkFRaw_eq_ofReal ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n + 1) t).1, kmDarkFRaw_eq_poly,
      hsh.1, hsh.2.1, hsh.2.2.1, kmDarkPolyF_apply]
    ring
  have hf_m : (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n - 1) t : ℂ) =
      kmDarkPolyF a₁₁ a₁₂ a₁₂c e (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) := by
    rw [← (kmDarkFRaw_eq_ofReal ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n - 1) t).1, kmDarkFRaw_eq_poly,
      hsh.2.2.2.1, hsh.2.2.2.2.1, hsh.2.2.2.2.2, kmDarkPolyF_apply]
    ring
  have hg_n : kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t = kmDarkPolyG W₁ Z₂ a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂ := by
    rw [kmDarkG_eq_poly, kmDarkPolyG_apply]; ring
  have hg_p : kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n + 1) t =
      kmDarkPolyG W₁ Z₂ a₁₁ a₁₂ a₁₂c e (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) := by
    rw [kmDarkG_eq_poly, hsh.1, hsh.2.1, hsh.2.2.1, kmDarkPolyG_apply]; ring
  have hg_m : kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n - 1) t =
      kmDarkPolyG W₁ Z₂ a₁₁ a₁₂ a₁₂c e (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) := by
    rw [kmDarkG_eq_poly, hsh.2.2.2.1, hsh.2.2.2.2.1, hsh.2.2.2.2.2, kmDarkPolyG_apply]; ring
  rw [mul_sub, ← mul_assoc, ← mul_assoc, hI_Idg, hI_Idf, hf_n, hf_p, hf_m, hg_n, hg_p, hg_m,
    hexpp, hexpm, show ((1 - ρ ^ 2 : ℝ) : ℂ) = 1 - R by push_cast; rfl]
  exact hdec

/-- Exact satisfaction of `scalarHirotaH2` by `(kmDarkG, kmDarkF)` on `0 < ρ < 1` with `δ₁ > 1`,
`|δ₂| < 1`, `k₂ ≠ 0`. -/
theorem scalarHirotaH2_kmDarkHirota {ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ} (n : ℤ) (t : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1)
    (hk₂ : k₂ ≠ 0) :
    scalarHirotaH2 ρ (kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε)
      (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε) n t = 0 := by
  rcases kmDark_params_poly hρ0 hρ1 hδ₁ hδ₂ hk₂ with
    ⟨hU₁, hU₂, hW₁, hZ₂, hU₁₁, hU₁₂, hWZ_ne, hWmZ_ne, hA₂, hR₁, hR₂, ha₁₁, ha₁₂, ha₁₂c⟩
  rcases kmDark_K_vanish hU₁₁ hU₁₂ hWZ_ne hWmZ_ne hR₁ hR₂ ha₁₁ ha₁₂ ha₁₂c with
    ⟨hD₁, hD₂, hK₁₁, hK₁₂, hK₁₂c⟩
  rcases kmDark_L_vanish hU₁₁ hU₁₂ hWZ_ne hWmZ_ne hA₂ hR₁ hR₂ ha₁₁ ha₁₂ ha₁₂c with
    ⟨_, _, hM₂, _⟩
  set R : ℂ := (ρ : ℂ) ^ 2
  set U₁ : ℂ := (Real.exp k₁ : ℂ)
  set U₂ : ℂ := (Real.exp k₂ : ℂ)
  set W₁ : ℂ := (Real.exp (2 * kmPhi ρ k₁) : ℂ)
  set Z₂ : ℂ := Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))
  set a₁₁ : ℂ := (kmDarkA11 ρ k₁ : ℂ)
  set a₁₂ : ℂ := kmDarkA12 ρ k₁ k₂
  set a₁₂c : ℂ := starRingEnd ℂ (kmDarkA12 ρ k₁ k₂)
  set X₁ := Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)
  set Y₁ := Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t))
  set X₂ := Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)
  set e : ℂ := (ε : ℂ)
  have hdec := kmDark_H2_decomp (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (e := e)
    hU₁ hU₂ hW₁ hZ₂ hD₁ hD₂ hK₁₁ hK₁₂ hK₁₂c hM₂
  have hsh := kmDark_exp_shift (ρ := ρ) (k₀ := k₀) (k₁ := k₁) (k₂ := k₂) (n₁ := n₁)
    (t₁ := t₁) (n₂ := n₂) n t
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, scalarHirotaH2_apply]
  push_cast
  have hns : ((‖kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t‖ : ℂ) ^ 2) =
      kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t *
        starRingEnd ℂ (kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hf_n : (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t : ℂ) = kmDarkPolyF a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂ := by
    rw [← (kmDarkFRaw_eq_ofReal ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t).1, kmDarkFRaw_eq_poly,
      kmDarkPolyF_apply]
    ring
  have hf_p : (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n + 1) t : ℂ) =
      kmDarkPolyF a₁₁ a₁₂ a₁₂c e (U₁ * X₁) (U₁ * Y₁) (U₂ * X₂) := by
    rw [← (kmDarkFRaw_eq_ofReal ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n + 1) t).1, kmDarkFRaw_eq_poly,
      hsh.1, hsh.2.1, hsh.2.2.1, kmDarkPolyF_apply]
    ring
  have hf_m : (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n - 1) t : ℂ) =
      kmDarkPolyF a₁₁ a₁₂ a₁₂c e (U₁⁻¹ * X₁) (U₁⁻¹ * Y₁) (U₂⁻¹ * X₂) := by
    rw [← (kmDarkFRaw_eq_ofReal ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n - 1) t).1, kmDarkFRaw_eq_poly,
      hsh.2.2.2.1, hsh.2.2.2.2.1, hsh.2.2.2.2.2, kmDarkPolyF_apply]
    ring
  have hg_n : kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t = kmDarkPolyG W₁ Z₂ a₁₁ a₁₂ a₁₂c e X₁ Y₁ X₂ := by
    rw [kmDarkG_eq_poly, kmDarkPolyG_apply]; ring
  have hZ₂c : starRingEnd ℂ Z₂ = Z₂⁻¹ := by
    have hZ₂_norm : ‖Z₂‖ = 1 := by
      rw [show Z₂ = Complex.exp (((2 * darkTheta ρ k₂ : ℝ) : ℂ) * I) by
        dsimp only [Z₂]; push_cast; ring_nf, Complex.norm_exp_ofReal_mul_I]
    have hnsz : Complex.normSq Z₂ = 1 := by rw [Complex.normSq_eq_norm_sq, hZ₂_norm, one_pow]
    exact (inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj, hnsz, Complex.ofReal_one])).symm
  have hX₁c : starRingEnd ℂ X₁ = Y₁ := by rw [← Complex.exp_conj]
  have hY₁c : starRingEnd ℂ Y₁ = X₁ := by
    rw [← Complex.exp_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hX₂c : starRingEnd ℂ X₂ = X₂ := by rw [← Complex.exp_conj, conj_ofReal]
  have hW₁c : starRingEnd ℂ W₁ = W₁ := conj_ofReal _
  have ha₁₁c : starRingEnd ℂ a₁₁ = a₁₁ := conj_ofReal _
  have ha₁₂cc : starRingEnd ℂ a₁₂c = a₁₂ := by
    dsimp only [a₁₂c, a₁₂]; rw [RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hec : starRingEnd ℂ e = e := conj_ofReal _
  have hgb₀ : starRingEnd ℂ (kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t) =
      kmDarkPolyG W₁ Z₂⁻¹ a₁₁ a₁₂c a₁₂ e Y₁ X₁ X₂ := by
    rw [hg_n, kmDarkPolyG_apply, kmDarkPolyG_apply]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_inv₀, hec, hW₁c, hX₁c, hY₁c,
      hZ₂c, hX₂c, ha₁₁c, ha₁₂cc]
    ring
  rw [hns, hf_n, hf_p, hf_m, hgb₀, hg_n]
  dsimp only [R] at hdec
  exact hdec

/-- Pointwise solution theorem: `kmDarkSol` solves `IsDefocusingALAt` at `(n, t)` whenever
`kmDarkF` is nonzero at `n - 1, n, n + 1`. -/
theorem isDefocusingALAt_kmDarkSol {ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ} {n : ℤ} {t : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1)
    (hk₂ : k₂ ≠ 0)
    (hfm : kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n - 1) t ≠ 0)
    (hfn : kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t ≠ 0)
    (hfp : kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n + 1) t ≠ 0) :
    IsDefocusingALAt (kmDarkSol ρ k₀ k₁ k₂ n₁ t₁ n₂ ε) n t := by
  have hsol_eq : kmDarkSol ρ k₀ k₁ k₂ n₁ t₁ n₂ ε =
      scalarHirotaAnsatz ρ k₀ (kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε)
        (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε) :=
    funext₂ fun m s ↦ kmDarkSol_apply ρ k₀ k₁ k₂ n₁ t₁ n₂ ε m s
  rw [hsol_eq]
  exact isDefocusingALAt_scalarHirotaAnsatz
    (hasDerivAt_kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t).differentiableAt
    (hasDerivAt_kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t).differentiableAt hfm hfn hfp
    (scalarHirotaH1_kmDarkHirota n t hρ0 hρ1 hδ₁ hδ₂ hk₂)
    (scalarHirotaH2_kmDarkHirota n t hρ0 hρ1 hδ₁ hδ₂ hk₂)

end Papers.arxiv_2606_05123

end
