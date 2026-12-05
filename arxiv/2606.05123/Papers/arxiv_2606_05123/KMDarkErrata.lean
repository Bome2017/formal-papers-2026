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

public import Papers.arxiv_2606_05123.KMDarkBilinear

/-!
# Dark Soliton and Kuznetsov–Ma Breather Printed-Formula Counterexamples (`Sec. 2.3`)

This module formalizes and disproves the printed second- and third-order denominator formulas for
the dark-soliton / Kuznetsov–Ma breather interaction solution in `arXiv:2606.05123v1`
(Section 2.3, `paper.tex:723` and `paper.tex:737`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.kmDarkF2Printed723`, `kmDarkFPrinted723`, `kmDarkSolPrinted723`,
  `not_scalarHirotaH2_kmDarkFPrinted723`, `not_isDefocusingALAt_kmDarkSolPrinted723`:
  formalization and counterexamples for the printed `f^{(2)}` at `paper.tex:723`.
* `Papers.arxiv_2606_05123.kmDarkFRawPrinted737`, `kmDarkFPrinted737Re`,
  `kmDarkSolPrinted737Re`, `kmDarkFRawPrinted737_im_ne_zero`,
  `not_scalarHirotaH2_kmDarkFPrinted737Re`, `not_isDefocusingALAt_kmDarkSolPrinted737Re`:
  formalization and counterexamples for the printed `f^{(3)}` at `paper.tex:737`.

## Formalization Notes

* `paper.tex:723`: the printed `f^{(2)}_n` omits `a₁₁`, `a₁₂`, and `a₁₂*`, causing
  `scalarHirotaH2` and `IsDefocusingALAt` to fail (`not_scalarHirotaH2_kmDarkFPrinted723`,
  `not_isDefocusingALAt_kmDarkSolPrinted723`).
* `paper.tex:737`: the printed `f^{(3)}_n = -g^{(3)}_n` retains `e^{2 i θ₂}` and has nonzero
  imaginary part whenever `sin(2 θ₂) ≠ 0` (`kmDarkFRawPrinted737_im_ne_zero`), and its real part
  fails `scalarHirotaH2` and `IsDefocusingALAt` (`not_scalarHirotaH2_kmDarkFPrinted737Re`,
  `not_isDefocusingALAt_kmDarkSolPrinted737Re`).
-/

public section

namespace Papers.arxiv_2606_05123

open Complex

/-! ### Printed denominator formulas at `paper.tex:723` and `paper.tex:737` -/

/-- Literally printed second-order denominator `f^{(2)}_n = e^{z₁+z₁*} + e^{z₁+z₂} + e^{z₁*+z₂}`
from `paper.tex:723`, omitting `a₁₁`, `a₁₂`, and `a₁₂*`. -/
noncomputable def kmDarkF2Printed723 (ρ k₀ k₁ k₂ n₁ t₁ n₂ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t)) +
    2 * Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t + kmDarkZ2 ρ k₀ k₂ n₂ n t) *
      Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁))

@[simp] theorem kmDarkF2Printed723_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkF2Printed723 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t =
      Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t)) +
        2 * Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t + kmDarkZ2 ρ k₀ k₂ n₂ n t) *
          Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁)) := by rfl

/-- Total denominator using the literally printed second-order term `kmDarkF2Printed723`. -/
noncomputable def kmDarkFPrinted723 (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  1 + ε * kmDarkF1 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
    ε ^ 2 * kmDarkF2Printed723 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
    ε ^ 3 * kmDarkF3 ρ k₀ k₁ k₂ n₁ n₂ n t

@[simp] theorem kmDarkFPrinted723_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkFPrinted723 ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t =
      1 + ε * kmDarkF1 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
        ε ^ 2 * kmDarkF2Printed723 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
        ε ^ 3 * kmDarkF3 ρ k₀ k₁ k₂ n₁ n₂ n t := by rfl

/-- Rational solution formed with the literally printed denominator `kmDarkFPrinted723`. -/
noncomputable def kmDarkSolPrinted723 (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  scalarHirotaAnsatz ρ k₀ (kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε)
    (kmDarkFPrinted723 ρ k₀ k₁ k₂ n₁ t₁ n₂ ε) n t

/-- Literally printed third-order complex denominator at `paper.tex:737` with
`f^{(3)}_n = -g^{(3)}_n` retaining the complex phase `e^{2 i θ₂}`. -/
noncomputable def kmDarkFRawPrinted737 (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  1 + (ε : ℂ) * (kmDarkF1 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t : ℂ) +
    (ε : ℂ) ^ 2 * (kmDarkF2 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t : ℂ) -
    (ε : ℂ) ^ 3 * kmDarkG3 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t

@[simp] theorem kmDarkFRawPrinted737_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkFRawPrinted737 ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t =
      1 + (ε : ℂ) * (kmDarkF1 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t : ℂ) +
        (ε : ℂ) ^ 2 * (kmDarkF2 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t : ℂ) -
        (ε : ℂ) ^ 3 * kmDarkG3 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t := by rfl

/-- Real part of `kmDarkFRawPrinted737` (retaining `cos(2 θ₂)` on `f^{(3)}`). -/
noncomputable def kmDarkFPrinted737Re (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  1 + ε * kmDarkF1 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
    ε ^ 2 * kmDarkF2 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
    ε ^ 3 * (Real.cos (2 * darkTheta ρ k₂) * kmDarkF3 ρ k₀ k₁ k₂ n₁ n₂ n t)

@[simp] theorem kmDarkFPrinted737Re_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkFPrinted737Re ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t =
      1 + ε * kmDarkF1 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
        ε ^ 2 * kmDarkF2 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
        ε ^ 3 * (Real.cos (2 * darkTheta ρ k₂) * kmDarkF3 ρ k₀ k₁ k₂ n₁ n₂ n t) := by rfl

/-- Rational solution formed with the real-part denominator `kmDarkFPrinted737Re`. -/
noncomputable def kmDarkSolPrinted737Re (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  scalarHirotaAnsatz ρ k₀ (kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε)
    (kmDarkFPrinted737Re ρ k₀ k₁ k₂ n₁ t₁ n₂ ε) n t

/-- Whenever `ε ≠ 0`, `1 < kmDelta ρ k₁`, `|hirotaDelta ρ k₂| < 1`, `k₂ ≠ 0`, and
`Real.sin (2 * darkTheta ρ k₂) ≠ 0`, the printed denominator `kmDarkFRawPrinted737` at
`paper.tex:737` has nonzero imaginary part everywhere on `ℤ × ℝ`. -/
theorem kmDarkFRawPrinted737_im_ne_zero {ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₂ : k₂ ≠ 0) (hε : ε ≠ 0)
    (hsin : Real.sin (2 * darkTheta ρ k₂) ≠ 0) (n : ℤ) (t : ℝ) :
    (kmDarkFRawPrinted737 ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t).im ≠ 0 := by
  set z₁ := kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t
  set z₂ := kmDarkZ2 ρ k₀ k₂ n₂ n t
  have hre : z₁.re = k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t := by
    simp only [z₁, kmDarkZ1_apply, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; ring
  have h12 : Complex.exp (z₁ + starRingEnd ℂ z₁ + (z₂ : ℂ)) =
      (Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) + z₂) : ℂ) := by
    rw [Complex.exp_add, Complex.add_conj, hre, ← Complex.ofReal_exp, ← Complex.ofReal_exp z₂,
      ← Complex.ofReal_mul, ← Real.exp_add]
  have hexp : Complex.exp (z₁ + starRingEnd ℂ z₁ + (z₂ : ℂ) + 2 * I * (darkTheta ρ k₂ : ℂ)) =
      (Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) + z₂) : ℂ) *
        ((Real.cos (2 * darkTheta ρ k₂) : ℂ) + I * (Real.sin (2 * darkTheta ρ k₂) : ℂ)) := by
    rw [Complex.exp_add, h12, show 2 * I * (darkTheta ρ k₂ : ℂ) =
      ((2 * darkTheta ρ k₂ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have him : (kmDarkFRawPrinted737 ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t).im =
      ε ^ 3 * kmDarkA11 ρ k₁ * ‖kmDarkA12 ρ k₁ k₂‖ ^ 2 *
        Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) + z₂) *
        Real.sin (2 * darkTheta ρ k₂) := by
    rw [kmDarkFRawPrinted737_apply, kmDarkG3_apply]
    change (1 + (ε : ℂ) * (kmDarkF1 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t : ℂ) +
      (ε : ℂ) ^ 2 * (kmDarkF2 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t : ℂ) -
      (ε : ℂ) ^ 3 * (-(kmDarkA11 ρ k₁ : ℂ) * ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (z₁ + starRingEnd ℂ z₁ + (z₂ : ℂ) +
          2 * I * (darkTheta ρ k₂ : ℂ)))).im = _
    rw [hexp, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
    simp only [sub_im, add_im, one_im, mul_re, mul_im, ofReal_re, ofReal_im, neg_re, neg_im, I_re,
      I_im]
    ring
  rw [him]
  have ha11 : kmDarkA11 ρ k₁ ≠ 0 := by rw [kmDarkA11_apply]; exact (kmA11_neg hδ₁).ne
  have ha12 : ‖kmDarkA12 ρ k₁ k₂‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (kmDarkA12_ne_zero hρ0 hρ1 hδ₁ hδ₂ hk₂)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hε) ha11)
    (pow_ne_zero 2 ha12)) (Real.exp_pos _).ne') hsin

private lemma hasDerivAt_kmDarkF2Printed723 (ρ k₀ k₁ k₂ n₁ t₁ n₂ : ℝ) (n : ℤ) (t : ℝ) :
    let X := k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t
    let Z₂ := kmDarkZ2 ρ k₀ k₂ n₂ n t
    let θ := kmSigmaI ρ k₀ k₁ * (t - t₁)
    HasDerivAt (kmDarkF2Printed723 ρ k₀ k₁ k₂ n₁ t₁ n₂ n)
      (-2 * kmSigmaR ρ k₀ k₁ * Real.exp (2 * X) +
        2 * Real.exp (X + Z₂) *
          (-(kmSigmaR ρ k₀ k₁ + darkSigmaPos ρ k₀ k₂) * Real.cos θ -
            kmSigmaI ρ k₀ k₁ * Real.sin θ)) t := by
  have hx : HasDerivAt (fun s : ℝ ↦ 2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * s))
      (-2 * kmSigmaR ρ k₀ k₁) t :=
    ((((hasDerivAt_id t).const_mul (kmSigmaR ρ k₀ k₁)).const_sub
      (k₁ * ((n : ℝ) - n₁))).const_mul 2).congr_deriv (by ring)
  have hxz : HasDerivAt
      (fun s : ℝ ↦ k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * s + kmDarkZ2 ρ k₀ k₂ n₂ n s)
      (-(kmSigmaR ρ k₀ k₁ + darkSigmaPos ρ k₀ k₂)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * s)
        (-kmSigmaR ρ k₀ k₁) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul (kmSigmaR ρ k₀ k₁)).const_sub
        (k₁ * ((n : ℝ) - n₁))
    have h2 : HasDerivAt (kmDarkZ2 ρ k₀ k₂ n₂ n) (-darkSigmaPos ρ k₀ k₂) t := by
      refine ((((hasDerivAt_id t).const_mul (darkSigmaPos ρ k₀ k₂)).const_sub
        (k₂ * ((n : ℝ) - n₂))).congr_deriv (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp only [kmDarkZ2_apply, id_eq])
    exact (h1.add h2).congr_deriv (by ring)
  have hth : HasDerivAt (fun s : ℝ ↦ kmSigmaI ρ k₀ k₁ * (s - t₁)) (kmSigmaI ρ k₀ k₁) t := by
    simpa [mul_one] using ((hasDerivAt_id t).sub_const t₁).const_mul (kmSigmaI ρ k₀ k₁)
  have hsum := hx.exp.add ((hxz.exp.const_mul 2).mul hth.cos)
  refine (hsum.congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply, Pi.mul_apply, kmDarkF2Printed723_apply]

private lemma hasDerivAt_kmDarkF3 (ρ k₀ k₁ k₂ n₁ n₂ : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (kmDarkF3 ρ k₀ k₁ k₂ n₁ n₂ n)
      (-(2 * kmSigmaR ρ k₀ k₁ + darkSigmaPos ρ k₀ k₂) *
        kmDarkF3 ρ k₀ k₁ k₂ n₁ n₂ n t) t := by
  have hexp : HasDerivAt
      (fun s : ℝ ↦ 2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * s) + kmDarkZ2 ρ k₀ k₂ n₂ n s)
      (-(2 * kmSigmaR ρ k₀ k₁ + darkSigmaPos ρ k₀ k₂)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * s))
        (-2 * kmSigmaR ρ k₀ k₁) t :=
      ((((hasDerivAt_id t).const_mul (kmSigmaR ρ k₀ k₁)).const_sub
        (k₁ * ((n : ℝ) - n₁))).const_mul 2).congr_deriv (by ring)
    have h2 : HasDerivAt (kmDarkZ2 ρ k₀ k₂ n₂ n) (-darkSigmaPos ρ k₀ k₂) t := by
      refine ((((hasDerivAt_id t).const_mul (darkSigmaPos ρ k₀ k₂)).const_sub
        (k₂ * ((n : ℝ) - n₂))).congr_deriv (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp only [kmDarkZ2_apply, id_eq])
    exact (h1.add h2).congr_deriv (by ring)
  refine ((hexp.exp.const_mul (kmDarkA11 ρ k₁ * ‖kmDarkA12 ρ k₁ k₂‖ ^ 2)).congr_deriv
    (by simp only [kmDarkF3_apply]; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp only [kmDarkF3_apply])

private lemma hasDerivAt_kmDarkFPrinted723 (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    let X := k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t
    let Z₂ := kmDarkZ2 ρ k₀ k₂ n₂ n t
    let θ := kmSigmaI ρ k₀ k₁ * (t - t₁)
    let df2 := -2 * kmSigmaR ρ k₀ k₁ * Real.exp (2 * X) +
      2 * Real.exp (X + Z₂) *
        (-(kmSigmaR ρ k₀ k₁ + darkSigmaPos ρ k₀ k₂) * Real.cos θ -
          kmSigmaI ρ k₀ k₁ * Real.sin θ)
    let df2t := -2 * kmSigmaR ρ k₀ k₁ * kmDarkA11 ρ k₁ * Real.exp (2 * X) +
      2 * (kmDarkA12 ρ k₁ k₂ *
        ((((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ) +
            ((-darkSigmaPos ρ k₀ k₂ : ℝ) : ℂ)) *
          Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + (Z₂ : ℂ)))).re
    HasDerivAt (kmDarkFPrinted723 ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n)
      (deriv (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n) t + ε ^ 2 * (df2 - df2t)) t := by
  have hd_true := hasDerivAt_kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t
  have h1 : HasDerivAt (kmDarkF1 ρ k₀ k₁ k₂ n₁ t₁ n₂ n)
      (-2 * kmSigmaR ρ k₀ k₁ * Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) *
          Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁)) -
        2 * kmSigmaI ρ k₀ k₁ * Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) *
          Real.sin (kmSigmaI ρ k₀ k₁ * (t - t₁)) -
        darkSigmaPos ρ k₀ k₂ * Real.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * s)
        (-kmSigmaR ρ k₀ k₁) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul (kmSigmaR ρ k₀ k₁)).const_sub
        (k₁ * ((n : ℝ) - n₁))
    have hth : HasDerivAt (fun s : ℝ ↦ kmSigmaI ρ k₀ k₁ * (s - t₁)) (kmSigmaI ρ k₀ k₁) t := by
      simpa [mul_one] using ((hasDerivAt_id t).sub_const t₁).const_mul (kmSigmaI ρ k₀ k₁)
    have hz2 : HasDerivAt (kmDarkZ2 ρ k₀ k₂ n₂ n) (-darkSigmaPos ρ k₀ k₂) t := by
      refine ((((hasDerivAt_id t).const_mul (darkSigmaPos ρ k₀ k₂)).const_sub
        (k₂ * ((n : ℝ) - n₂))).congr_deriv (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp only [kmDarkZ2_apply, id_eq])
    refine (((hlin.exp.const_mul 2).mul hth.cos).add hz2.exp).congr_deriv (by ring)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp only [Pi.add_apply, Pi.mul_apply, kmDarkF1_apply])
  have h2 := hasDerivAt_kmDarkF2Printed723 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t
  have h3 := hasDerivAt_kmDarkF3 ρ k₀ k₁ k₂ n₁ n₂ n t
  have htot := (((hasDerivAt_const t (1 : ℝ)).add (h1.const_mul ε)).add
    (h2.const_mul (ε ^ 2))).add (h3.const_mul (ε ^ 3))
  have hd_kmf2 : deriv (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n) t =
      ε * (-2 * kmSigmaR ρ k₀ k₁ * Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) *
          Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁)) -
        2 * kmSigmaI ρ k₀ k₁ * Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) *
          Real.sin (kmSigmaI ρ k₀ k₁ * (t - t₁)) -
        darkSigmaPos ρ k₀ k₂ * Real.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t)) +
      ε ^ 2 * (-2 * kmSigmaR ρ k₀ k₁ * kmDarkA11 ρ k₁ *
          Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t)) +
        2 * (kmDarkA12 ρ k₁ k₂ *
          ((((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ) +
              ((-darkSigmaPos ρ k₀ k₂ : ℝ) : ℂ)) *
            Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)))).re) +
      ε ^ 3 * (-(2 * kmSigmaR ρ k₀ k₁ + darkSigmaPos ρ k₀ k₂) *
        kmDarkF3 ρ k₀ k₁ k₂ n₁ n₂ n t) := by
    rw [hd_true.deriv]
    set X₁ := Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)
    set Y₁ := Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t))
    set X₂ := Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)
    set dz₁ : ℂ := ((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)
    set dz₁c : ℂ := ((-kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ)
    set dz₂ : ℂ := ((-darkSigmaPos ρ k₀ k₂ : ℝ) : ℂ)
    have hre1 : X₁.re = Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) *
        Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁)) := by
      simp only [X₁, Complex.exp_re, kmDarkZ1_apply, add_re, ofReal_re, mul_re, I_re, I_im,
        ofReal_im, add_im, mul_im]; ring_nf
    have him1 : X₁.im = Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) *
        Real.sin (kmSigmaI ρ k₀ k₁ * (t - t₁)) := by
      simp only [X₁, Complex.exp_im, kmDarkZ1_apply, add_re, ofReal_re, mul_re, I_re, I_im,
        ofReal_im, add_im, mul_im]; ring_nf
    have hY1 : Y₁ = starRingEnd ℂ X₁ := by dsimp only [Y₁]; rw [Complex.exp_conj]
    have hX2 : X₂ = (Real.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t) : ℂ) := by
      dsimp only [X₂]; rw [← Complex.ofReal_exp]
    have hX1Y1 : X₁ * Y₁ = (Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t)) : ℂ) := by
      rw [hY1, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp]
      have hre : (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t).re =
          k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t := by
        simp only [kmDarkZ1_apply, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]; ring
      rw [hre, sq, ← Real.exp_add]; congr 2; ring
    have hX12 : X₁ * X₂ = Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t +
        (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)) := (Complex.exp_add _ _).symm
    have hY12 : Y₁ * X₂ = starRingEnd ℂ (X₁ * X₂) := by rw [map_mul, hY1, hX2, conj_ofReal]
    have hdz1c : dz₁c = starRingEnd ℂ dz₁ := by
      dsimp only [dz₁, dz₁c]; simp only [map_add, map_mul, conj_ofReal, conj_I]; ring
    have hdz2c : starRingEnd ℂ dz₂ = dz₂ := conj_ofReal _
    have ht1 : ((ε : ℂ) * (dz₁ * X₁) + (ε : ℂ) * (dz₁c * Y₁) + (ε : ℂ) * (dz₂ * X₂)).re =
        ε * (-2 * kmSigmaR ρ k₀ k₁ * Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) *
            Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁)) -
          2 * kmSigmaI ρ k₀ k₁ * Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) *
            Real.sin (kmSigmaI ρ k₀ k₁ * (t - t₁)) -
          darkSigmaPos ρ k₀ k₂ * Real.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t)) := by
      have hcj : dz₁c * Y₁ = starRingEnd ℂ (dz₁ * X₁) := by rw [map_mul, hdz1c, hY1]
      rw [hcj, ← mul_add ((ε : ℂ)) (dz₁ * X₁) (starRingEnd ℂ (dz₁ * X₁)), Complex.add_conj]
      simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hX2]
      simp only [dz₁, mul_re, add_re, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, hre1, him1,
        dz₂]
      ring
    have ht2 : ((ε : ℂ) ^ 2 * (kmDarkA11 ρ k₁ : ℂ) * ((dz₁ + dz₁c) * (X₁ * Y₁)) +
          (ε : ℂ) ^ 2 * kmDarkA12 ρ k₁ k₂ * ((dz₁ + dz₂) * (X₁ * X₂)) +
          (ε : ℂ) ^ 2 * starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) * ((dz₁c + dz₂) * (Y₁ * X₂))).re =
        ε ^ 2 * (-2 * kmSigmaR ρ k₀ k₁ * kmDarkA11 ρ k₁ *
            Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t)) +
          2 * (kmDarkA12 ρ k₁ k₂ * ((dz₁ + dz₂) * (X₁ * X₂))).re) := by
      have hcj : starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) * ((dz₁c + dz₂) * (Y₁ * X₂)) =
          starRingEnd ℂ (kmDarkA12 ρ k₁ k₂ * ((dz₁ + dz₂) * (X₁ * X₂))) := by
        simp only [map_mul, map_add, hdz1c, hdz2c, hY12]
      have hdzsum : dz₁ + dz₁c = ((-2 * kmSigmaR ρ k₀ k₁ : ℝ) : ℂ) := by
        dsimp only [dz₁, dz₁c]; push_cast; ring
      have hmid : (ε : ℂ) ^ 2 * kmDarkA12 ρ k₁ k₂ * ((dz₁ + dz₂) * (X₁ * X₂)) +
          (ε : ℂ) ^ 2 * starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) * ((dz₁c + dz₂) * (Y₁ * X₂)) =
          (ε : ℂ) ^ 2 * (kmDarkA12 ρ k₁ k₂ * ((dz₁ + dz₂) * (X₁ * X₂)) +
            starRingEnd ℂ (kmDarkA12 ρ k₁ k₂ * ((dz₁ + dz₂) * (X₁ * X₂)))) := by
        rw [← hcj]; ring
      rw [add_assoc ((ε : ℂ) ^ 2 * (kmDarkA11 ρ k₁ : ℂ) * _), hmid, Complex.add_conj, hX1Y1,
        hdzsum, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      simp only [add_re, mul_re, ofReal_re]
      ring
    have ht3 : ((ε : ℂ) ^ 3 * (kmDarkA11 ρ k₁ : ℂ) * ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 : ℝ) : ℂ) *
          ((dz₁ + dz₁c + dz₂) * (X₁ * Y₁ * X₂))).re =
        ε ^ 3 * (-(2 * kmSigmaR ρ k₀ k₁ + darkSigmaPos ρ k₀ k₂) *
          kmDarkF3 ρ k₀ k₁ k₂ n₁ n₂ n t) := by
      have hdzsum : dz₁ + dz₁c + dz₂ = ((-(2 * kmSigmaR ρ k₀ k₁ + darkSigmaPos ρ k₀ k₂) : ℝ) : ℂ)
          := by dsimp only [dz₁, dz₁c, dz₂]; push_cast; ring
      have hxy : X₁ * Y₁ * X₂ = ((Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) +
          kmDarkZ2 ρ k₀ k₂ n₂ n t) : ℝ) : ℂ) := by
        rw [hX1Y1, hX2, ← Complex.ofReal_mul, ← Real.exp_add]
      rw [hxy, hdzsum, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, kmDarkF3_apply]
      ring
    have hsplit_re :
        ((ε : ℂ) * (dz₁ * X₁) + (ε : ℂ) * (dz₁c * Y₁) + (ε : ℂ) * (dz₂ * X₂) +
          (ε : ℂ) ^ 2 * (kmDarkA11 ρ k₁ : ℂ) * ((dz₁ + dz₁c) * (X₁ * Y₁)) +
          (ε : ℂ) ^ 2 * kmDarkA12 ρ k₁ k₂ * ((dz₁ + dz₂) * (X₁ * X₂)) +
          (ε : ℂ) ^ 2 * starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) * ((dz₁c + dz₂) * (Y₁ * X₂)) +
          (ε : ℂ) ^ 3 * (kmDarkA11 ρ k₁ : ℂ) * ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 : ℝ) : ℂ) *
            ((dz₁ + dz₁c + dz₂) * (X₁ * Y₁ * X₂))).re =
        ((ε : ℂ) * (dz₁ * X₁) + (ε : ℂ) * (dz₁c * Y₁) + (ε : ℂ) * (dz₂ * X₂)).re +
          ((ε : ℂ) ^ 2 * (kmDarkA11 ρ k₁ : ℂ) * ((dz₁ + dz₁c) * (X₁ * Y₁)) +
            (ε : ℂ) ^ 2 * kmDarkA12 ρ k₁ k₂ * ((dz₁ + dz₂) * (X₁ * X₂)) +
            (ε : ℂ) ^ 2 * starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) * ((dz₁c + dz₂) * (Y₁ * X₂))).re +
          ((ε : ℂ) ^ 3 * (kmDarkA11 ρ k₁ : ℂ) * ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 : ℝ) : ℂ) *
            ((dz₁ + dz₁c + dz₂) * (X₁ * Y₁ * X₂))).re := by
      simp only [add_re]; ring
    have ha12_sq : kmDarkA12 ρ k₁ k₂ * starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) =
        ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [ha12_sq, hsplit_re, ht1, ht2, ht3, hX12]
  refine (htot.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  · simp only [hd_kmf2, zero_add]; ring
  · simp only [Pi.add_apply, kmDarkFPrinted723_apply]

private lemma hasDerivAt_kmDarkFPrinted737Re (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (kmDarkFPrinted737Re ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n)
      (deriv (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n) t +
        ε ^ 3 * (Real.cos (2 * darkTheta ρ k₂) - 1) *
          (-(2 * kmSigmaR ρ k₀ k₁ + darkSigmaPos ρ k₀ k₂) *
            kmDarkF3 ρ k₀ k₁ k₂ n₁ n₂ n t)) t := by
  have hF := (hasDerivAt_kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t).differentiableAt.hasDerivAt
  have h3 := hasDerivAt_kmDarkF3 ρ k₀ k₁ k₂ n₁ n₂ n t
  have hdiff := hF.add (h3.const_mul (ε ^ 3 * (Real.cos (2 * darkTheta ρ k₂) - 1)))
  refine hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply, kmDarkFPrinted737Re_apply, kmDarkF_apply]
  ring

private noncomputable def errRho : ℝ := 3 / 5

private noncomputable def errK1 : ℝ := 2 * Real.log 3

private noncomputable def errK2 : ℝ := 2 * Real.log (3 / 2)

private noncomputable def errEps : ℝ := 1 / 1000

private noncomputable def errFt : ℤ → ℝ → ℝ := kmDarkF errRho 0 errK1 errK2 0 0 0 errEps

private noncomputable def errG : ℤ → ℝ → ℂ := kmDarkG errRho 0 errK1 errK2 0 0 0 errEps

private lemma kmDark_errata_witness_params :
    (0 < errRho ∧ errRho < 1 ∧ 1 < kmDelta errRho errK1 ∧
        |hirotaDelta errRho errK2| < 1 ∧ errK2 ≠ 0) ∧
      Real.exp errK1 = 9 ∧ Real.exp (-errK1) = 1 / 9 ∧
      Real.exp errK2 = 9 / 4 ∧ Real.exp (-errK2) = 4 / 9 ∧
      kmDarkA11 errRho errK1 = -7 / 9 ∧ ‖kmDarkA12 errRho errK1 errK2‖ = 27 / 77 ∧
      Real.cos (2 * darkTheta errRho errK2) = -31 / 81 ∧
      Real.exp (2 * kmPhi errRho errK1) ≤ 12 ∧ 1 ≤ Real.exp (2 * kmPhi errRho errK1) ∧
      |kmSigmaI errRho 0 errK1| ≤ 5 ∧ |darkSigmaPos errRho 0 errK2| ≤ 1 := by
  have hρ_eq : errRho = 3 / 5 := rfl
  have hρ0 : 0 < errRho := by rw [hρ_eq]; norm_num
  have hρ1 : errRho < 1 := by rw [hρ_eq]; norm_num
  have hk₁_pos : 0 < errK1 := by
    rw [errK1]; positivity [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hk₂_pos : 0 < errK2 := by
    rw [errK2]; positivity [Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)]
  have hexp_k1h : Real.exp (errK1 / 2) = 3 := by
    rw [show errK1 / 2 = Real.log 3 by rw [errK1]; ring, Real.exp_log (by norm_num)]
  have hexp_k2h : Real.exp (errK2 / 2) = 3 / 2 := by
    rw [show errK2 / 2 = Real.log (3 / 2) by rw [errK2]; ring, Real.exp_log (by norm_num)]
  have hexp_k1 : Real.exp errK1 = 9 := by
    rw [show errK1 = errK1 / 2 + errK1 / 2 by ring, Real.exp_add, hexp_k1h]; norm_num
  have hexp_nk1 : Real.exp (-errK1) = 1 / 9 := by rw [Real.exp_neg, hexp_k1]; norm_num
  have hexp_k2 : Real.exp errK2 = 9 / 4 := by
    rw [show errK2 = errK2 / 2 + errK2 / 2 by ring, Real.exp_add, hexp_k2h]; norm_num
  have hexp_nk2 : Real.exp (-errK2) = 4 / 9 := by rw [Real.exp_neg, hexp_k2]; norm_num
  have hsh1 : Real.sinh (errK1 / 2) = 4 / 3 := by
    rw [Real.sinh_eq, Real.exp_neg, hexp_k1h]; norm_num
  have hch1 : Real.cosh (errK1 / 2) = 5 / 3 := by
    rw [Real.cosh_eq, Real.exp_neg, hexp_k1h]; norm_num
  have hsh2 : Real.sinh (errK2 / 2) = 5 / 12 := by
    rw [Real.sinh_eq, Real.exp_neg, hexp_k2h]; norm_num
  have hsqrt : √(1 - errRho ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) - errRho ^ 2 = (4 / 5) ^ 2 by rw [hρ_eq]; norm_num, Real.sqrt_sq (by norm_num)]
  have hδ₁_eq : kmDelta errRho errK1 = 16 / 9 := by
    rw [kmDelta_apply, abs_of_pos hk₁_pos, hsh1, hsqrt, hρ_eq]; norm_num
  have hδ₁ : 1 < kmDelta errRho errK1 := by rw [hδ₁_eq]; norm_num
  have hδ₂_eq : hirotaDelta errRho errK2 = 5 / 9 := by
    rw [hirotaDelta_apply, hsh2, hsqrt, hρ_eq]; norm_num
  have hδ₂ : |hirotaDelta errRho errK2| < 1 := by rw [hδ₂_eq]; norm_num
  have ha11 : kmDarkA11 errRho errK1 = -7 / 9 := by
    rw [kmDarkA11_apply, kmA11_apply, Real.sinh_sq, cosh_kmPhi hδ₁, hδ₁_eq, hch1]; norm_num
  have hnrm : ‖kmDarkA12 errRho errK1 errK2‖ = 27 / 77 := by
    rw [norm_kmDarkA12 hρ0 hρ1 hδ₁ hδ₂ hk₂_pos.ne']
    have hm : Real.sinh ((errK1 - errK2) / 2) = 3 / 4 := by
      have h1 : Real.exp ((errK1 - errK2) / 2) = 2 := by
        rw [sub_div, Real.exp_sub, hexp_k1h, hexp_k2h]; norm_num
      rw [Real.sinh_eq, Real.exp_neg, h1]; norm_num
    have hp : Real.sinh ((errK1 + errK2) / 2) = 77 / 36 := by
      have h1 : Real.exp ((errK1 + errK2) / 2) = 9 / 2 := by
        rw [add_div, Real.exp_add, hexp_k1h, hexp_k2h]; norm_num
      rw [Real.sinh_eq, Real.exp_neg, h1]; norm_num
    rw [hm, hp]; norm_num
  have hcos2 : Real.cos (2 * darkTheta errRho errK2) = -31 / 81 := by
    have hcos1 : Real.cos (darkTheta errRho errK2) = 5 / 9 := by
      rw [darkTheta_apply, Real.cos_arccos (by rw [hδ₂_eq]; norm_num) (by rw [hδ₂_eq]; norm_num),
        hδ₂_eq]
    rw [Real.cos_two_mul, hcos1]; norm_num
  have hs7 : √7 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hshφ : Real.sinh (kmPhi errRho errK1) = 5 * √7 / 9 := by
    rw [sinh_kmPhi, hδ₁_eq, show (16 / 9 : ℝ) ^ 2 - 1 = 25 * 7 / 81 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw_ge : 1 ≤ Real.exp (2 * kmPhi errRho errK1) :=
    Real.one_le_exp (by linarith [kmPhi_pos hδ₁])
  have hw_le : Real.exp (2 * kmPhi errRho errK1) ≤ 12 := by
    have he1 : Real.exp (kmPhi errRho errK1) = 16 / 9 + 5 * √7 / 9 := by
      rw [← Real.cosh_add_sinh, cosh_kmPhi hδ₁, hδ₁_eq, hshφ]
    rw [show 2 * kmPhi errRho errK1 = kmPhi errRho errK1 + kmPhi errRho errK1 by ring,
      Real.exp_add, he1]
    nlinarith [Real.sqrt_nonneg 7]
  have hsi : |kmSigmaI errRho 0 errK1| ≤ 5 := by
    rw [kmSigmaI_apply, Real.cos_zero, mul_one, Real.sinh_two_mul, cosh_kmPhi hδ₁, hδ₁_eq, hshφ,
      hρ_eq, abs_le]
    constructor <;> nlinarith [Real.sqrt_nonneg 7]
  have hs2 : |darkSigmaPos errRho 0 errK2| ≤ 1 := by
    rw [darkSigmaPos_apply, Real.cos_zero, Real.sin_zero, mul_zero, add_zero, mul_one,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (pow_pos hρ0 2), hρ_eq]
    nlinarith [Real.abs_sin_le_one (2 * darkTheta (3 / 5) errK2)]
  exact ⟨⟨hρ0, hρ1, hδ₁, hδ₂, hk₂_pos.ne'⟩, hexp_k1, hexp_nk1, hexp_k2, hexp_nk2, ha11, hnrm,
    hcos2, hw_le, hw_ge, hsi, hs2⟩

private lemma kmDark_errata_ft_bounds :
    (1 ≤ errFt (-1) 0 ∧ errFt (-1) 0 ≤ 101 / 100) ∧
      (1 ≤ errFt 0 0 ∧ errFt 0 0 ≤ 101 / 100) ∧
      (1 ≤ errFt 1 0 ∧ errFt 1 0 ≤ 103 / 100) := by
  rcases kmDark_errata_witness_params with
    ⟨_, he1, hen1, he2, hen2, ha11, hnrm, _, _, _, _, _⟩
  set a₁₂ := kmDarkA12 errRho errK1 errK2
  have ha12_re : |a₁₂.re| ≤ 27 / 77 := (Complex.abs_re_le_norm a₁₂).trans (le_of_eq hnrm)
  have ha12_sq : ‖a₁₂‖ ^ 2 = (27 / 77) ^ 2 := by rw [hnrm]
  rcases abs_le.mp ha12_re with ⟨hlo, hhi⟩
  have hε : errEps = 1 / 1000 := rfl
  have hz1_0 : ∀ n : ℤ, kmDarkZ1 errRho 0 errK1 0 0 n 0 = ((errK1 * (n : ℝ) : ℝ) : ℂ) :=
    fun n ↦ by simp [kmDarkZ1_apply]
  have hm : 1 ≤ errFt (-1) 0 ∧ errFt (-1) 0 ≤ 101 / 100 := by
    have he11 : Real.exp (2 * (-errK1)) = 1 / 81 := by
      rw [show 2 * (-errK1) = (-errK1) + (-errK1) by ring, Real.exp_add, hen1]; norm_num
    have he112 : Real.exp (2 * (-errK1) + -errK2) = 4 / 729 := by
      rw [Real.exp_add, he11, hen2]; norm_num
    have hcexp : Complex.exp (kmDarkZ1 errRho 0 errK1 0 0 (-1) 0 + (-errK2 : ℂ)) =
        ((4 / 81 : ℝ) : ℂ) := by
      rw [hz1_0 (-1), show ((errK1 * ((-1 : ℤ) : ℝ) : ℝ) : ℂ) + (-errK2 : ℂ) =
          ((-errK1 + -errK2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Real.exp_add,
        hen1, hen2]
      norm_num
    have hre : (a₁₂ * ((4 / 81 : ℝ) : ℂ)).re = a₁₂.re * (4 / 81) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hf : errFt (-1) 0 =
        1 + errEps * (2 * (1 / 9) + 4 / 9) +
          errEps ^ 2 * ((-7 / 9) * (1 / 81) + 2 * (a₁₂.re * (4 / 81))) +
          errEps ^ 3 * ((-7 / 9) * (27 / 77) ^ 2 * (4 / 729)) := by
      rw [errFt, kmDarkF_apply, kmDarkF1_apply, kmDarkF2_apply, kmDarkF3_apply, kmDarkZ2_apply]
      simp only [Int.cast_neg, Int.cast_one, sub_zero, mul_zero, Real.cos_zero, mul_one,
        mul_neg_one, kmSigmaR_apply, Real.sin_zero]
      rw [show ((-(errK2) : ℝ) : ℂ) = (-errK2 : ℂ) by push_cast; rfl, hen1, hen2, he11, he112,
        ha11, ha12_sq, hcexp, hre]
    rw [hf, hε]; constructor <;> linarith only [hlo, hhi]
  have h0 : 1 ≤ errFt 0 0 ∧ errFt 0 0 ≤ 101 / 100 := by
    have hf : errFt 0 0 =
        1 + errEps * (2 + 1) + errEps ^ 2 * (-7 / 9 + 2 * a₁₂.re) +
          errEps ^ 3 * (-7 / 9 * (27 / 77) ^ 2) := by
      rw [errFt, kmDarkF_apply, kmDarkF1_apply, kmDarkF2_apply, kmDarkF3_apply, kmDarkZ2_apply]
      simp only [Int.cast_zero, sub_zero, mul_zero, Real.cos_zero, mul_one, Real.exp_zero,
        kmSigmaR_apply, Real.sin_zero, add_zero, Complex.ofReal_zero]
      rw [hz1_0 0]
      simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, ha11]
      rw [show kmDarkA12 errRho errK1 errK2 = a₁₂ from rfl, hnrm]
    rw [hf, hε]; constructor <;> linarith only [hlo, hhi]
  have hp : 1 ≤ errFt 1 0 ∧ errFt 1 0 ≤ 103 / 100 := by
    have he11 : Real.exp (2 * errK1) = 81 := by
      rw [show 2 * errK1 = errK1 + errK1 by ring, Real.exp_add, he1]; norm_num
    have he112 : Real.exp (2 * errK1 + errK2) = 729 / 4 := by
      rw [Real.exp_add, he11, he2]; norm_num
    have hcexp : Complex.exp (kmDarkZ1 errRho 0 errK1 0 0 1 0 + (errK2 : ℂ)) =
        ((81 / 4 : ℝ) : ℂ) := by
      rw [hz1_0 1, show ((errK1 * ((1 : ℤ) : ℝ) : ℝ) : ℂ) + (errK2 : ℂ) =
          ((errK1 + errK2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Real.exp_add,
        he1, he2]
      norm_num
    have hre : (a₁₂ * ((81 / 4 : ℝ) : ℂ)).re = a₁₂.re * (81 / 4) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hf : errFt 1 0 =
        1 + errEps * (2 * 9 + 9 / 4) +
          errEps ^ 2 * ((-7 / 9) * 81 + 2 * (a₁₂.re * (81 / 4))) +
          errEps ^ 3 * ((-7 / 9) * (27 / 77) ^ 2 * (729 / 4)) := by
      rw [errFt, kmDarkF_apply, kmDarkF1_apply, kmDarkF2_apply, kmDarkF3_apply, kmDarkZ2_apply]
      simp only [Int.cast_one, sub_zero, mul_zero, Real.cos_zero, mul_one, kmSigmaR_apply,
        Real.sin_zero]
      rw [he1, he2, he11, he112, ha11, ha12_sq, hcexp, hre]
    rw [hf, hε]; constructor <;> linarith only [hlo, hhi]
  exact ⟨hm, h0, hp⟩

private lemma kmDark_errata_g_bounds :
    (99 / 100 ≤ (errG (-1) 0).re ∧ (errG (-1) 0).re ≤ 101 / 100) ∧
      (98 / 100 ≤ (errG 0 0).re ∧ (errG 0 0).re ≤ 102 / 100) ∧
      (85 / 100 ≤ (errG 1 0).re ∧ (errG 1 0).re ≤ 115 / 100) ∧
      (|(deriv (errG 0) 0).re| ≤ 1 / 10 ∧ |(deriv (errG 0) 0).im| ≤ 1 / 10) ∧
      |(errG 0 0).im| ≤ 2 / 100 := by
  rcases kmDark_errata_witness_params with
    ⟨_, he1, hen1, he2, hen2, ha11, hnrm, _, hw_le, hw_ge, hsi, hs2⟩
  set a₁₂ := kmDarkA12 errRho errK1 errK2
  have ha12_sq : ‖a₁₂‖ ^ 2 = (27 / 77) ^ 2 := by rw [hnrm]
  have hε : errEps = 1 / 1000 := rfl
  have hz1_0 : ∀ n : ℤ, kmDarkZ1 errRho 0 errK1 0 0 n 0 = ((errK1 * (n : ℝ) : ℝ) : ℂ) :=
    fun n ↦ by simp [kmDarkZ1_apply]
  have hcexp_k : ∀ n : ℤ,
      Complex.exp (kmDarkZ1 errRho 0 errK1 0 0 n 0) = (Real.exp (errK1 * n) : ℂ) ∧
        Complex.exp (starRingEnd ℂ (kmDarkZ1 errRho 0 errK1 0 0 n 0)) =
          (Real.exp (errK1 * n) : ℂ) := by
    intro n; rw [hz1_0, Complex.conj_ofReal, ← Complex.ofReal_exp]; exact ⟨rfl, rfl⟩
  have hWinv_n : ‖((Real.exp (2 * kmPhi errRho errK1) : ℂ))⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact inv_le_one_of_one_le₀ hw_ge
  have hW1_n : ‖(Real.exp (2 * kmPhi errRho errK1) : ℂ)‖ ≤ 12 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; exact hw_le
  have hZ2_norm : ‖Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ))‖ = 1 := by
    rw [show 2 * I * (darkTheta errRho errK2 : ℂ) =
      ((2 * darkTheta errRho errK2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hconj : a₁₂ * starRingEnd ℂ a₁₂ = ((27 / 77 : ℝ) ^ 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha12_sq]; push_cast; ring
  have hε_n : ‖(errEps : ℂ)‖ = errEps := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num [hε])]
  have ha12_n : ‖a₁₂‖ = 27 / 77 := hnrm
  have ha12c_n : ‖starRingEnd ℂ a₁₂‖ = 27 / 77 := by rw [RCLike.norm_conj, hnrm]
  have hg_bound : ∀ (n : ℤ) (E1 E2 : ℝ), Real.exp (errK1 * n) = E1 →
      Real.exp (kmDarkZ2 errRho 0 errK2 0 n 0) = E2 →
      ‖errG n 0 - 1‖ ≤ errEps * (12 * E1 + E1 + E2) +
        errEps ^ 2 * ((7 / 9) * E1 ^ 2 + (27 / 77) * 12 * E1 * E2 + (27 / 77) * E1 * E2) +
        errEps ^ 3 * ((7 / 9) * (27 / 77) ^ 2 * E1 ^ 2 * E2) := by
    intro n E1 E2 hE1 hE2
    have he1c : Complex.exp (kmDarkZ1 errRho 0 errK1 0 0 n 0) = (E1 : ℂ) := by
      rw [(hcexp_k n).1, hE1]
    have hy1c : Complex.exp (starRingEnd ℂ (kmDarkZ1 errRho 0 errK1 0 0 n 0)) = (E1 : ℂ) := by
      rw [(hcexp_k n).2, hE1]
    have hx2c : Complex.exp (kmDarkZ2 errRho 0 errK2 0 n 0 : ℂ) = (E2 : ℂ) := by
      rw [← Complex.ofReal_exp, hE2]
    have hE1_nn : 0 ≤ E1 := hE1 ▸ (Real.exp_pos _).le
    have hE2_nn : 0 ≤ E2 := hE2 ▸ (Real.exp_pos _).le
    have hg_eq := kmDarkG_eq_poly errRho 0 errK1 errK2 0 0 0 errEps n 0
    dsimp only at hg_eq
    rw [he1c, hy1c, hx2c, ha11] at hg_eq
    have hdiff : errG n 0 - 1 =
        (errEps : ℂ) * (-(Real.exp (2 * kmPhi errRho errK1) : ℂ) * (E1 : ℂ) -
            ((Real.exp (2 * kmPhi errRho errK1) : ℂ))⁻¹ * (E1 : ℂ) -
            Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) * (E2 : ℂ)) +
          (errEps : ℂ) ^ 2 * (((-7 / 9 : ℝ) : ℂ) * (E1 : ℂ) * (E1 : ℂ) +
            a₁₂ * (Real.exp (2 * kmPhi errRho errK1) : ℂ) *
              Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) * (E1 : ℂ) * (E2 : ℂ) +
            starRingEnd ℂ a₁₂ * ((Real.exp (2 * kmPhi errRho errK1) : ℂ))⁻¹ *
              Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) * (E1 : ℂ) * (E2 : ℂ)) -
          (errEps : ℂ) ^ 3 * (((-7 / 9 : ℝ) : ℂ) * ((27 / 77 : ℝ) ^ 2 : ℂ) *
            Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) *
            (E1 : ℂ) * (E1 : ℂ) * (E2 : ℂ)) := by
      rw [errG, hg_eq, show kmDarkA12 errRho errK1 errK2 *
        starRingEnd ℂ (kmDarkA12 errRho errK1 errK2) = ((27 / 77 : ℝ) ^ 2 : ℂ) from hconj]
      push_cast; ring
    rw [hdiff]
    have hE1_n : ‖(E1 : ℂ)‖ = E1 := by rw [Complex.norm_real, Real.norm_of_nonneg hE1_nn]
    have hE2_n : ‖(E2 : ℂ)‖ = E2 := by rw [Complex.norm_real, Real.norm_of_nonneg hE2_nn]
    have h1 : ‖(errEps : ℂ) * (-(Real.exp (2 * kmPhi errRho errK1) : ℂ) * (E1 : ℂ) -
          ((Real.exp (2 * kmPhi errRho errK1) : ℂ))⁻¹ * (E1 : ℂ) -
          Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) * (E2 : ℂ))‖ ≤
        errEps * (12 * E1 + E1 + E2) := by
      rw [norm_mul, hε_n]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num [hε])
      calc _ ≤ ‖-(Real.exp (2 * kmPhi errRho errK1) : ℂ) * (E1 : ℂ) -
              ((Real.exp (2 * kmPhi errRho errK1) : ℂ))⁻¹ * (E1 : ℂ)‖ +
              ‖Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) * (E2 : ℂ)‖ :=
            norm_sub_le _ _
        _ ≤ ‖-(Real.exp (2 * kmPhi errRho errK1) : ℂ) * (E1 : ℂ)‖ +
              ‖((Real.exp (2 * kmPhi errRho errK1) : ℂ))⁻¹ * (E1 : ℂ)‖ +
              ‖Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) * (E2 : ℂ)‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ 12 * E1 + 1 * E1 + 1 * E2 := by
            simp only [norm_mul, norm_neg, hE1_n, hE2_n, hZ2_norm]; gcongr
        _ = _ := by ring
    have h2 : ‖(errEps : ℂ) ^ 2 * (((-7 / 9 : ℝ) : ℂ) * (E1 : ℂ) * (E1 : ℂ) +
          a₁₂ * (Real.exp (2 * kmPhi errRho errK1) : ℂ) *
            Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) * (E1 : ℂ) * (E2 : ℂ) +
          starRingEnd ℂ a₁₂ * ((Real.exp (2 * kmPhi errRho errK1) : ℂ))⁻¹ *
            Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) * (E1 : ℂ) * (E2 : ℂ))‖ ≤
        errEps ^ 2 * ((7 / 9) * E1 ^ 2 + (27 / 77) * 12 * E1 * E2 + (27 / 77) * E1 * E2) := by
      rw [norm_mul, norm_pow, hε_n]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc _ ≤ ‖((-7 / 9 : ℝ) : ℂ) * (E1 : ℂ) * (E1 : ℂ) +
              a₁₂ * (Real.exp (2 * kmPhi errRho errK1) : ℂ) *
                Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) * (E1 : ℂ) * (E2 : ℂ)‖ +
              ‖starRingEnd ℂ a₁₂ * ((Real.exp (2 * kmPhi errRho errK1) : ℂ))⁻¹ *
                Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) * (E1 : ℂ) * (E2 : ℂ)‖ :=
            norm_add_le _ _
        _ ≤ ‖((-7 / 9 : ℝ) : ℂ) * (E1 : ℂ) * (E1 : ℂ)‖ +
              ‖a₁₂ * (Real.exp (2 * kmPhi errRho errK1) : ℂ) *
                Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) * (E1 : ℂ) * (E2 : ℂ)‖ +
              ‖starRingEnd ℂ a₁₂ * ((Real.exp (2 * kmPhi errRho errK1) : ℂ))⁻¹ *
                Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) * (E1 : ℂ) * (E2 : ℂ)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (7 / 9) * E1 ^ 2 + (27 / 77) * 12 * 1 * E1 * E2 + (27 / 77) * 1 * 1 * E1 * E2 := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE1_n, hE2_n,
              hZ2_norm, ha12_n, ha12c_n, norm_inv]
            rw [show |(-7 / 9 : ℝ)| = 7 / 9 by norm_num]
            have hm1 : |Real.exp (2 * kmPhi errRho errK1)| ≤ 12 := by
              rw [abs_of_pos (Real.exp_pos _)]; exact hw_le
            have hm2 : |Real.exp (2 * kmPhi errRho errK1)|⁻¹ ≤ 1 := by
              rw [abs_of_pos (Real.exp_pos _)]; exact inv_le_one_of_one_le₀ hw_ge
            nlinarith only [hm1, hm2, hE1_nn, hE2_nn, mul_nonneg hE1_nn hE2_nn]
        _ = _ := by ring
    have h3 : ‖(errEps : ℂ) ^ 3 * (((-7 / 9 : ℝ) : ℂ) * ((27 / 77 : ℝ) ^ 2 : ℂ) *
          Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) *
          (E1 : ℂ) * (E1 : ℂ) * (E2 : ℂ))‖ ≤
        errEps ^ 3 * ((7 / 9) * (27 / 77) ^ 2 * E1 ^ 2 * E2) := by
      simp only [norm_mul, norm_pow, hε_n, hZ2_norm, hE1_n, hE2_n, Complex.norm_real,
        Real.norm_eq_abs, show |(-7 / 9 : ℝ)| = 7 / 9 by norm_num]
      apply le_of_eq; ring
    exact (norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  have hgm := hg_bound (-1) (1 / 9) (4 / 9)
    (by rw [Int.cast_neg, Int.cast_one, mul_neg_one, hen1])
    (by rw [kmDarkZ2_apply, Int.cast_neg, Int.cast_one, sub_zero, mul_neg_one, mul_zero, sub_zero,
      hen2])
  have hg0 := hg_bound 0 1 1 (by simp) (by simp [kmDarkZ2_apply])
  have hgp := hg_bound 1 9 (9 / 4)
    (by rw [Int.cast_one, mul_one, he1])
    (by rw [kmDarkZ2_apply, Int.cast_one, sub_zero, mul_one, mul_zero, sub_zero, he2])
  rw [hε] at hgm hg0 hgp
  have hgm_n : ‖errG (-1) 0 - 1‖ ≤ 1 / 100 := hgm.trans (by norm_num)
  have hg0_n : ‖errG 0 0 - 1‖ ≤ 2 / 100 := hg0.trans (by norm_num)
  have hgp_n : ‖errG 1 0 - 1‖ ≤ 15 / 100 := hgp.trans (by norm_num)
  have hgm_re : 99 / 100 ≤ (errG (-1) 0).re ∧ (errG (-1) 0).re ≤ 101 / 100 := by
    have hr := (Complex.abs_re_le_norm (errG (-1) 0 - 1)).trans hgm_n
    rw [Complex.sub_re, Complex.one_re, abs_le] at hr; constructor <;> linarith only [hr.1, hr.2]
  have hg0_re : 98 / 100 ≤ (errG 0 0).re ∧ (errG 0 0).re ≤ 102 / 100 := by
    have hr := (Complex.abs_re_le_norm (errG 0 0 - 1)).trans hg0_n
    rw [Complex.sub_re, Complex.one_re, abs_le] at hr; constructor <;> linarith only [hr.1, hr.2]
  have hgp_re : 85 / 100 ≤ (errG 1 0).re ∧ (errG 1 0).re ≤ 115 / 100 := by
    have hr := (Complex.abs_re_le_norm (errG 1 0 - 1)).trans hgp_n
    rw [Complex.sub_re, Complex.one_re, abs_le] at hr; constructor <;> linarith only [hr.1, hr.2]
  have hg_im0 : |(errG 0 0).im| ≤ 2 / 100 := by
    have hr := (Complex.abs_im_le_norm (errG 0 0 - 1)).trans hg0_n
    simpa [Complex.sub_im, Complex.one_im] using hr
  have hdg0_re : |(deriv (errG 0) 0).re| ≤ 1 / 10 ∧ |(deriv (errG 0) 0).im| ≤ 1 / 10 := by
    have hd := (hasDerivAt_kmDarkG errRho 0 errK1 errK2 0 0 0 errEps 0 0).deriv
    rw [Complex.exp_conj, (hcexp_k 0).1, show kmDarkZ2 errRho 0 errK2 0 0 0 = 0
      by simp [kmDarkZ2_apply], Complex.ofReal_zero, Complex.exp_zero, kmSigmaR_apply,
      Real.sin_zero, mul_zero, ha11] at hd
    simp only [Int.cast_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, map_one] at hd
    have hnorm : ‖deriv (errG 0) 0‖ ≤ 1 / 10 := by
      rw [errG, hd]
      have hd_simp :
          -(errEps : ℂ) * (Real.exp (2 * kmPhi errRho errK1) : ℂ) *
                (((((-0 : ℝ) : ℂ) + I * (kmSigmaI errRho 0 errK1 : ℂ)) * 1)) -
              (errEps : ℂ) * (Real.exp (2 * kmPhi errRho errK1) : ℂ)⁻¹ *
                (((((-0 : ℝ) : ℂ) - I * (kmSigmaI errRho 0 errK1 : ℂ)) * 1)) -
              (errEps : ℂ) * Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) *
                ((((-darkSigmaPos errRho 0 errK2 : ℝ) : ℂ) * 1)) +
            (errEps : ℂ) ^ 2 * ((-7 / 9 : ℝ) : ℂ) *
                (((((-0 : ℝ) : ℂ) + I * (kmSigmaI errRho 0 errK1 : ℂ)) +
                    (((-0 : ℝ) : ℂ) - I * (kmSigmaI errRho 0 errK1 : ℂ))) * (1 * 1)) +
            (errEps : ℂ) ^ 2 * a₁₂ * (Real.exp (2 * kmPhi errRho errK1) : ℂ) *
                Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) *
                (((((-0 : ℝ) : ℂ) + I * (kmSigmaI errRho 0 errK1 : ℂ)) +
                    ((-darkSigmaPos errRho 0 errK2 : ℝ) : ℂ)) * (1 * 1)) +
            (errEps : ℂ) ^ 2 * starRingEnd ℂ a₁₂ *
                (Real.exp (2 * kmPhi errRho errK1) : ℂ)⁻¹ *
                Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) *
                (((((-0 : ℝ) : ℂ) - I * (kmSigmaI errRho 0 errK1 : ℂ)) +
                    ((-darkSigmaPos errRho 0 errK2 : ℝ) : ℂ)) * (1 * 1)) -
            (errEps : ℂ) ^ 3 * ((-7 / 9 : ℝ) : ℂ) * (a₁₂ * starRingEnd ℂ a₁₂) *
                Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) *
                (((((-0 : ℝ) : ℂ) + I * (kmSigmaI errRho 0 errK1 : ℂ)) +
                    (((-0 : ℝ) : ℂ) - I * (kmSigmaI errRho 0 errK1 : ℂ)) +
                    ((-darkSigmaPos errRho 0 errK2 : ℝ) : ℂ)) * (1 * 1 * 1)) =
          -(errEps : ℂ) * (Real.exp (2 * kmPhi errRho errK1) : ℂ) *
              (I * (kmSigmaI errRho 0 errK1 : ℂ)) -
            (errEps : ℂ) * (Real.exp (2 * kmPhi errRho errK1) : ℂ)⁻¹ *
              (-(I * (kmSigmaI errRho 0 errK1 : ℂ))) -
            (errEps : ℂ) * Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) *
              ((-darkSigmaPos errRho 0 errK2 : ℝ) : ℂ) +
            (errEps : ℂ) ^ 2 * a₁₂ * (Real.exp (2 * kmPhi errRho errK1) : ℂ) *
              Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) *
              (I * (kmSigmaI errRho 0 errK1 : ℂ) + ((-darkSigmaPos errRho 0 errK2 : ℝ) : ℂ)) +
            (errEps : ℂ) ^ 2 * starRingEnd ℂ a₁₂ * (Real.exp (2 * kmPhi errRho errK1) : ℂ)⁻¹ *
              Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) *
              (-(I * (kmSigmaI errRho 0 errK1 : ℂ)) + ((-darkSigmaPos errRho 0 errK2 : ℝ) : ℂ)) -
            (errEps : ℂ) ^ 3 * ((-7 / 9 : ℝ) : ℂ) * ((27 / 77 : ℝ) ^ 2 : ℂ) *
              Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) *
              ((-darkSigmaPos errRho 0 errK2 : ℝ) : ℂ) := by
        rw [hconj, Complex.ofReal_neg, Complex.ofReal_zero, neg_zero]; ring
      rw [hd_simp]
      have hsi_n : ‖I * (kmSigmaI errRho 0 errK1 : ℂ)‖ ≤ 5 := by
        rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hsi
      have hs2_n : ‖((-darkSigmaPos errRho 0 errK2 : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, norm_neg, Real.norm_eq_abs]; exact hs2
      have hb1 : ‖-(errEps : ℂ) * (Real.exp (2 * kmPhi errRho errK1) : ℂ) *
            (I * (kmSigmaI errRho 0 errK1 : ℂ))‖ ≤ errEps * 12 * 5 := by
        rw [norm_mul, norm_mul, norm_neg, hε_n]; gcongr
      have hb2 : ‖(errEps : ℂ) * (Real.exp (2 * kmPhi errRho errK1) : ℂ)⁻¹ *
            (-(I * (kmSigmaI errRho 0 errK1 : ℂ)))‖ ≤ errEps * 1 * 5 := by
        rw [norm_mul, norm_mul, norm_neg, hε_n]; gcongr
      have hb3 : ‖(errEps : ℂ) * Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) *
            ((-darkSigmaPos errRho 0 errK2 : ℝ) : ℂ)‖ ≤ errEps * 1 * 1 := by
        rw [norm_mul, norm_mul, hε_n, hZ2_norm]; gcongr
      have hb4 : ‖(errEps : ℂ) ^ 2 * a₁₂ * (Real.exp (2 * kmPhi errRho errK1) : ℂ) *
            Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) *
            (I * (kmSigmaI errRho 0 errK1 : ℂ) +
              ((-darkSigmaPos errRho 0 errK2 : ℝ) : ℂ))‖ ≤
          errEps ^ 2 * (27 / 77) * 12 * (5 + 1) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hε_n, ha12_n, hZ2_norm, mul_one]
        have hsum := (norm_add_le _ _).trans (add_le_add hsi_n hs2_n)
        gcongr
      have hb5 : ‖(errEps : ℂ) ^ 2 * starRingEnd ℂ a₁₂ *
            (Real.exp (2 * kmPhi errRho errK1) : ℂ)⁻¹ *
            Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) *
            (-(I * (kmSigmaI errRho 0 errK1 : ℂ)) +
              ((-darkSigmaPos errRho 0 errK2 : ℝ) : ℂ))‖ ≤
          errEps ^ 2 * (27 / 77) * 1 * (5 + 1) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hε_n, ha12c_n, hZ2_norm, mul_one]
        have hns : ‖-(I * (kmSigmaI errRho 0 errK1 : ℂ))‖ ≤ 5 := by rw [norm_neg]; exact hsi_n
        have hsum := (norm_add_le _ _).trans (add_le_add hns hs2_n)
        gcongr
      have hb6 : ‖(errEps : ℂ) ^ 3 * ((-7 / 9 : ℝ) : ℂ) * ((27 / 77 : ℝ) ^ 2 : ℂ) *
            Complex.exp (2 * I * (darkTheta errRho errK2 : ℂ)) *
            ((-darkSigmaPos errRho 0 errK2 : ℝ) : ℂ)‖ ≤
          errEps ^ 3 * (7 / 9) * (27 / 77) ^ 2 * 1 := by
        conv_lhs =>
          simp only [norm_mul, norm_pow, hε_n, hZ2_norm, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_neg,
            show |(-7 / 9 : ℝ)| = 7 / 9 by norm_num,
            show |(27 / 77 : ℝ)| = 27 / 77 by norm_num]
        gcongr
      have htot := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add hb1 hb2)) hb3)) hb4)) hb5)) hb6)
      rw [hε] at htot
      exact htot.trans (by norm_num)
    exact ⟨(Complex.abs_re_le_norm _).trans hnorm, (Complex.abs_im_le_norm _).trans hnorm⟩
  exact ⟨hgm_re, hg0_re, hgp_re, hdg0_re, hg_im0⟩

private lemma kmDark_errata_common_failure (f_err : ℤ → ℝ → ℝ) (d_m d_0 dd_0 d_p : ℝ)
    (hdm_nn : 0 ≤ d_m) (hdm_hi : d_m ≤ d_p / 100)
    (hd0_nn : 0 ≤ d_0) (hd0_hi : 100 * d_0 ≤ 3 * d_p)
    (hdd0_hi : |dd_0| ≤ d_p / 20) (hdp_pos : 0 < d_p) (hdp_hi : d_p ≤ 1 / 1000)
    (hdiff_f : DifferentiableAt ℝ (f_err 0) 0)
    (hf_m : f_err (-1) 0 = errFt (-1) 0 + d_m)
    (hf_0 : f_err 0 0 = errFt 0 0 + d_0)
    (hf_p : f_err 1 0 = errFt 1 0 + d_p)
    (hdf_0 : deriv (f_err 0) 0 = deriv (errFt 0) 0 + dd_0) :
    scalarHirotaH2 errRho errG f_err 0 0 ≠ 0 ∧
      f_err (-1) 0 ≠ 0 ∧ f_err 0 0 ≠ 0 ∧ f_err 1 0 ≠ 0 ∧
      ¬ IsDefocusingALAt (scalarHirotaAnsatz errRho 0 errG f_err) 0 0 := by
  have hρ_eq : errRho = 3 / 5 := rfl
  rcases kmDark_errata_witness_params with ⟨⟨hρ0, hρ1, hδ₁, hδ₂, hk₂⟩, _⟩
  rcases kmDark_errata_ft_bounds with ⟨⟨hft_m1, hft_m2⟩, ⟨hft_01, hft_02⟩, ⟨hft_p1, hft_p2⟩⟩
  rcases kmDark_errata_g_bounds with
    ⟨⟨hgm1, hgm2⟩, ⟨hg01, hg02⟩, ⟨hgp1, hgp2⟩, ⟨hdg0_re, hdg0_im⟩, hg_im0⟩
  have hH2_true : scalarHirotaH2 errRho errG errFt 0 0 = 0 :=
    scalarHirotaH2_kmDarkHirota 0 0 hρ0 hρ1 hδ₁ hδ₂ hk₂
  have hH1_true : scalarHirotaH1 errRho 0 errG errFt 0 0 = 0 :=
    scalarHirotaH1_kmDarkHirota 0 0 hρ0 hρ1 hδ₁ hδ₂ hk₂
  have hH2_eq : scalarHirotaH2 errRho errG f_err 0 0 =
      2 * errFt 0 0 * d_0 + d_0 ^ 2 -
        (16 / 25) * (errFt (-1) 0 * d_p + d_m * errFt 1 0 + d_m * d_p) := by
    have hsub : scalarHirotaH2 errRho errG f_err 0 0 =
        scalarHirotaH2 errRho errG f_err 0 0 - scalarHirotaH2 errRho errG errFt 0 0 := by
      rw [hH2_true, sub_zero]
    rw [hsub]
    simp only [scalarHirotaH2_apply, show (0 : ℤ) - 1 = -1 by decide,
      show (0 : ℤ) + 1 = 1 by decide, hf_m, hf_0, hf_p,
      show errRho ^ 2 = 9 / 25 by norm_num [hρ_eq]]
    ring
  have hH2_ub : scalarHirotaH2 errRho errG f_err 0 0 ≤
      (202 / 100) * d_0 + d_0 ^ 2 - (16 / 25) * d_p := by
    have hp1 : 0 ≤ d_p * (errFt (-1) 0 - 1) := mul_nonneg hdp_pos.le (by linarith only [hft_m1])
    have hp2 : 0 ≤ d_m * errFt 1 0 := mul_nonneg hdm_nn (by linarith only [hft_p1])
    have hp3 : 0 ≤ d_m * d_p := mul_nonneg hdm_nn hdp_pos.le
    have hp4 : 0 ≤ d_0 * (202 / 100 - 2 * errFt 0 0) :=
      mul_nonneg hd0_nn (by linarith only [hft_02])
    linarith only [hH2_eq, hp1, hp2, hp3, hp4]
  have hd0_le1 : d_0 ≤ 1 / 1000 := by linarith only [hd0_hi, hdp_hi]
  have hd0_sq_lt : d_0 ^ 2 ≤ d_p * (1 / 1000) := by nlinarith only [hd0_nn, hd0_hi, hd0_le1]
  have hH2_neg : scalarHirotaH2 errRho errG f_err 0 0 < 0 := by
    linarith only [hH2_ub, hd0_hi, hd0_sq_lt, hdp_pos]
  have hfm_ne : f_err (-1) 0 ≠ 0 := by linarith only [hf_m, hft_m1, hdm_nn]
  have hfn_ne : f_err 0 0 ≠ 0 := by linarith only [hf_0, hft_01, hd0_nn]
  have hfp_ne : f_err 1 0 ≠ 0 := by linarith only [hf_p, hft_p1, hdp_pos]
  refine ⟨hH2_neg.ne, hfm_ne, hfn_ne, hfp_ne, ?_⟩
  intro hsol
  rw [isDefocusingALAt_iff] at hsol
  have hdiff_g : DifferentiableAt ℝ (errG 0) 0 :=
    (hasDerivAt_kmDarkG errRho 0 errK1 errK2 0 0 0 errEps 0 0).differentiableAt
  have hdec := scalarHirota_residual_decomp errRho 0 errG f_err hdiff_g hdiff_f
    hfm_ne hfn_ne hfp_ne
  rw [hdec.2] at hsol
  have hpw_ne : planeWaveAL errRho 0 0 0 ≠ 0 := by
    simp [planeWaveAL_apply, hρ_eq]
  have hfnC : (f_err 0 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfn_ne
  have hm_ne : (f_err (-1) 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfm_ne
  have hp_ne : (f_err 1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfp_ne
  have hzero := (mul_eq_zero.mp hsol.2).resolve_left hpw_ne
  have hmul := congrArg
    (· * ((f_err 0 0 : ℂ) ^ 2 * ((f_err (-1) 0 : ℂ) * (f_err 1 0 : ℂ)))) hzero
  rw [zero_mul] at hmul
  have hre0 := congrArg Complex.re hmul
  rw [Complex.zero_re] at hre0
  have hsimp :
      (scalarHirotaH1 errRho 0 errG f_err 0 0 / (f_err 0 0 : ℂ) ^ 2 +
        (Complex.exp (I * ((0 : ℝ) : ℂ)) * errG (0 + 1) 0 * (f_err (0 - 1) 0 : ℂ) +
          Complex.exp (-I * ((0 : ℝ) : ℂ)) * errG (0 - 1) 0 * (f_err (0 + 1) 0 : ℂ)) /
          ((f_err (0 - 1) 0 : ℂ) * (f_err 0 0 : ℂ) ^ 2 * (f_err (0 + 1) 0 : ℂ)) *
          (scalarHirotaH2 errRho errG f_err 0 0 : ℂ)) *
        ((f_err 0 0 : ℂ) ^ 2 * ((f_err (-1) 0 : ℂ) * (f_err 1 0 : ℂ))) =
      (scalarHirotaH1 errRho 0 errG f_err 0 0 - scalarHirotaH1 errRho 0 errG errFt 0 0) *
          ((f_err (-1) 0 : ℂ) * (f_err 1 0 : ℂ)) +
        (errG 1 0 * (f_err (-1) 0 : ℂ) + errG (-1) 0 * (f_err 1 0 : ℂ)) *
          (scalarHirotaH2 errRho errG f_err 0 0 : ℂ) := by
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_add, zero_sub]
    rw [hH1_true, sub_zero]
    field_simp [hfnC, hm_ne, hp_ne]
  rw [hsimp] at hre0
  have hH1_diff : scalarHirotaH1 errRho 0 errG f_err 0 0 -
        scalarHirotaH1 errRho 0 errG errFt 0 0 =
      I * (deriv (errG 0) 0 * (d_0 : ℂ) - (dd_0 : ℂ) * errG 0 0) +
        ((16 / 25 : ℝ) : ℂ) * (errG 1 0 * (d_m : ℂ) + errG (-1) 0 * (d_p : ℂ) -
          2 * errG 0 0 * (d_0 : ℂ)) := by
    simp only [scalarHirotaH1_apply, zero_sub, zero_add, mul_zero, Complex.ofReal_zero,
      Complex.exp_zero, Real.cos_zero, Complex.ofReal_one, hf_m, hf_0, hf_p, hdf_0,
      show (1 - errRho ^ 2 : ℝ) = 16 / 25 by norm_num [hρ_eq]]
    push_cast; ring
  have hre_calc :
      ((scalarHirotaH1 errRho 0 errG f_err 0 0 - scalarHirotaH1 errRho 0 errG errFt 0 0) *
          ((f_err (-1) 0 : ℂ) * (f_err 1 0 : ℂ)) +
        (errG 1 0 * (f_err (-1) 0 : ℂ) + errG (-1) 0 * (f_err 1 0 : ℂ)) *
          (scalarHirotaH2 errRho errG f_err 0 0 : ℂ)).re =
      (-(deriv (errG 0) 0).im * d_0 + dd_0 * (errG 0 0).im +
          (16 / 25) *
            ((errG 1 0).re * d_m + (errG (-1) 0).re * d_p - 2 * (errG 0 0).re * d_0)) *
          (f_err (-1) 0 * f_err 1 0) +
        ((errG 1 0).re * f_err (-1) 0 + (errG (-1) 0).re * f_err 1 0) *
          scalarHirotaH2 errRho errG f_err 0 0 := by
    rw [hH1_diff]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hre_calc] at hre0
  have hf_m_lo : 1 ≤ f_err (-1) 0 := by linarith only [hf_m, hft_m1, hdm_nn]
  have hf_m_hi : f_err (-1) 0 ≤ 102 / 100 := by linarith only [hf_m, hft_m2, hdm_hi, hdp_hi]
  have hf_p_lo : 1 ≤ f_err 1 0 := by linarith only [hf_p, hft_p1, hdp_pos]
  have hf_p_hi : f_err 1 0 ≤ 104 / 100 := by linarith only [hf_p, hft_p2, hdp_hi]
  have hm_prod_lo : 1 ≤ f_err (-1) 0 * f_err 1 0 := by nlinarith only [hf_m_lo, hf_p_lo]
  have hm_prod_hi : f_err (-1) 0 * f_err 1 0 ≤ 107 / 100 := by
    nlinarith only [hf_m_lo, hf_m_hi, hf_p_lo, hf_p_hi]
  have hterm1 : -(deriv (errG 0) 0).im * d_0 + dd_0 * (errG 0 0).im +
      (16 / 25) * ((errG 1 0).re * d_m + (errG (-1) 0).re * d_p - 2 * (errG 0 0).re * d_0) ≤
      (1 / 10) * d_0 + (2 / 100) * (d_p / 20) +
        (16 / 25) * ((115 / 100) * d_m + (101 / 100) * d_p) := by
    have h1 := abs_le.mp hdg0_im
    have h2 := abs_le.mp hg_im0
    have h3 := abs_le.mp hdd0_hi
    nlinarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hdm_nn, hd0_nn, hdp_pos, hgp2, hgm2, hg01]
  have hterm2 : (184 / 100) ≤ (errG 1 0).re * f_err (-1) 0 + (errG (-1) 0).re * f_err 1 0 := by
    nlinarith only [hf_m_lo, hf_p_lo, hgp1, hgm1]
  have hp1 : ((errG 1 0).re * f_err (-1) 0 + (errG (-1) 0).re * f_err 1 0) *
      scalarHirotaH2 errRho errG f_err 0 0 ≤
      (184 / 100) * ((202 / 100) * d_0 + d_0 ^ 2 - (16 / 25) * d_p) := by
    calc _ ≤ (184 / 100) * scalarHirotaH2 errRho errG f_err 0 0 :=
          mul_le_mul_of_nonpos_right hterm2 hH2_neg.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hH2_ub (by norm_num)
  have hprod_t1 : (-(deriv (errG 0) 0).im * d_0 + dd_0 * (errG 0 0).im +
      (16 / 25) * ((errG 1 0).re * d_m + (errG (-1) 0).re * d_p - 2 * (errG 0 0).re * d_0)) *
      (f_err (-1) 0 * f_err 1 0) ≤
      ((1 / 10) * d_0 + (2 / 100) * (d_p / 20) +
        (16 / 25) * ((115 / 100) * d_m + (101 / 100) * d_p)) * (107 / 100) := by
    by_cases hneg : -(deriv (errG 0) 0).im * d_0 + dd_0 * (errG 0 0).im +
        (16 / 25) * ((errG 1 0).re * d_m + (errG (-1) 0).re * d_p -
          2 * (errG 0 0).re * d_0) ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg (by linarith only [hm_prod_lo])).trans
        (by positivity)
    · push Not at hneg
      exact mul_le_mul hterm1 hm_prod_hi (by linarith only [hm_prod_lo]) (by positivity)
  linarith only [hre0, hp1, hprod_t1, hd0_sq_lt, hdm_hi, hd0_hi, hdm_nn, hd0_nn, hdp_pos]

private lemma kmDark_errata_723_failure :
    (0 < errRho ∧ errRho < 1 ∧ 1 < kmDelta errRho errK1 ∧
        |hirotaDelta errRho errK2| < 1 ∧ errK2 ≠ 0 ∧ errEps ≠ 0) ∧
      scalarHirotaH2 errRho errG (kmDarkFPrinted723 errRho 0 errK1 errK2 0 0 0 errEps) 0 0 ≠ 0 ∧
      kmDarkFPrinted723 errRho 0 errK1 errK2 0 0 0 errEps (-1) 0 ≠ 0 ∧
      kmDarkFPrinted723 errRho 0 errK1 errK2 0 0 0 errEps 0 0 ≠ 0 ∧
      kmDarkFPrinted723 errRho 0 errK1 errK2 0 0 0 errEps 1 0 ≠ 0 ∧
      ¬ IsDefocusingALAt (kmDarkSolPrinted723 errRho 0 errK1 errK2 0 0 0 errEps) 0 0 := by
  have hε : errEps = 1 / 1000 := rfl
  rcases kmDark_errata_witness_params with
    ⟨⟨hρ0, hρ1, hδ₁, hδ₂, hk₂⟩, he1, hen1, he2, hen2, ha11, hnrm, _, _, _, hsi, hs2⟩
  set a₁₂ := kmDarkA12 errRho errK1 errK2
  have ha12_re : |a₁₂.re| ≤ 27 / 77 := (Complex.abs_re_le_norm a₁₂).trans (le_of_eq hnrm)
  have ha12_im : |a₁₂.im| ≤ 27 / 77 := (Complex.abs_im_le_norm a₁₂).trans (le_of_eq hnrm)
  rcases abs_le.mp ha12_re with ⟨ha12r_lo, ha12r_hi⟩
  have hz1_0 : ∀ n : ℤ, kmDarkZ1 errRho 0 errK1 0 0 n 0 = ((errK1 * (n : ℝ) : ℝ) : ℂ) :=
    fun n ↦ by simp [kmDarkZ1_apply]
  have hdiff_exp : ∀ n : ℤ,
      kmDarkFPrinted723 errRho 0 errK1 errK2 0 0 0 errEps n 0 - errFt n 0 =
        errEps ^ 2 * ((1 - kmDarkA11 errRho errK1) * Real.exp (2 * (errK1 * (n : ℝ))) +
          2 * (1 - a₁₂.re) * Real.exp (errK1 * (n : ℝ) + kmDarkZ2 errRho 0 errK2 0 n 0)) := by
    intro n
    rw [errFt, kmDarkFPrinted723_apply, kmDarkF_apply, kmDarkF2Printed723_apply, kmDarkF2_apply]
    simp only [sub_zero, mul_zero, Real.cos_zero, mul_one, kmSigmaR_apply, Real.sin_zero]
    have hre : (a₁₂ * Complex.exp (kmDarkZ1 errRho 0 errK1 0 0 n 0 +
          (kmDarkZ2 errRho 0 errK2 0 n 0 : ℂ))).re =
        a₁₂.re * Real.exp (errK1 * (n : ℝ) + kmDarkZ2 errRho 0 errK2 0 n 0) := by
      rw [hz1_0, ← Complex.ofReal_add, ← Complex.ofReal_exp, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre]; ring
  set d_m := kmDarkFPrinted723 errRho 0 errK1 errK2 0 0 0 errEps (-1) 0 - errFt (-1) 0
  set d_0 := kmDarkFPrinted723 errRho 0 errK1 errK2 0 0 0 errEps 0 0 - errFt 0 0
  set d_p := kmDarkFPrinted723 errRho 0 errK1 errK2 0 0 0 errEps 1 0 - errFt 1 0
  have hdm_eq : d_m = errEps ^ 2 * ((16 / 9) * (1 / 81) + 2 * (1 - a₁₂.re) * (4 / 81)) := by
    have h := hdiff_exp (-1)
    rw [kmDarkZ2_apply] at h
    simp only [Int.cast_neg, Int.cast_one, sub_zero, mul_neg_one, mul_zero] at h
    rw [show 2 * (-errK1) = (-errK1) + (-errK1) by ring, Real.exp_add, Real.exp_add, hen1, hen2,
      ha11] at h
    linarith only [h]
  have hd0_eq : d_0 = errEps ^ 2 * ((16 / 9) + 2 * (1 - a₁₂.re)) := by
    have h := hdiff_exp 0
    rw [kmDarkZ2_apply] at h
    simp only [Int.cast_zero, sub_zero, mul_zero, add_zero, Real.exp_zero] at h
    rw [ha11] at h
    linarith only [h]
  have hdp_eq : d_p = errEps ^ 2 * ((16 / 9) * 81 + 2 * (1 - a₁₂.re) * (81 / 4)) := by
    have h := hdiff_exp 1
    rw [kmDarkZ2_apply] at h
    simp only [Int.cast_one, sub_zero, mul_one, mul_zero] at h
    rw [show 2 * errK1 = errK1 + errK1 by ring, Real.exp_add, Real.exp_add, he1, he2, ha11] at h
    linarith only [h]
  have hdm_nn : 0 ≤ d_m := by rw [hdm_eq]; nlinarith only [ha12r_hi, sq_nonneg errEps]
  have hdm_le : d_m ≤ errEps ^ 2 * (1 / 5) := by
    rw [hdm_eq]; nlinarith only [ha12r_lo, sq_nonneg errEps]
  have hd0_nn : 0 ≤ d_0 := by rw [hd0_eq]; nlinarith only [ha12r_hi, sq_nonneg errEps]
  have hd0_le : d_0 ≤ errEps ^ 2 * (9 / 2) := by
    rw [hd0_eq]; nlinarith only [ha12r_lo, sq_nonneg errEps]
  have hdp_ge : errEps ^ 2 * 170 ≤ d_p := by
    rw [hdp_eq]; nlinarith only [ha12r_hi, sq_nonneg errEps]
  have hdp_le : d_p ≤ errEps ^ 2 * 200 := by
    rw [hdp_eq]; nlinarith only [ha12r_lo, sq_nonneg errEps]
  have hdp_pos : 0 < d_p := lt_of_lt_of_le (by norm_num [hε]) hdp_ge
  have hdp_hi : d_p ≤ 1 / 1000 := hdp_le.trans (by norm_num [hε])
  have hdm_hi : d_m ≤ d_p / 100 := by
    rw [hε] at hdm_le hdp_ge; linarith only [hdm_le, hdp_ge]
  have hd0_hi : 100 * d_0 ≤ 3 * d_p := by
    rw [hε] at hd0_le hdp_ge; linarith only [hd0_le, hdp_ge]
  have hd_true := hasDerivAt_kmDarkFPrinted723 errRho 0 errK1 errK2 0 0 0 errEps 0 0
  dsimp only at hd_true
  set dd_0 := deriv (kmDarkFPrinted723 errRho 0 errK1 errK2 0 0 0 errEps 0) 0 -
    deriv (errFt 0) 0
  have hdd_eq : dd_0 = errEps ^ 2 * (-2 * darkSigmaPos errRho 0 errK2 * (1 - a₁₂.re) +
      2 * kmSigmaI errRho 0 errK1 * a₁₂.im) := by
    have hdr := hd_true.deriv
    have hk0 : kmSigmaR errRho 0 errK1 = 0 := by rw [kmSigmaR_apply, Real.sin_zero, mul_zero]
    have hz2 : kmDarkZ2 errRho 0 errK2 0 0 0 = 0 := by simp [kmDarkZ2_apply]
    have hre : (kmDarkA12 errRho errK1 errK2 *
          (((((-kmSigmaR errRho 0 errK1 : ℝ) : ℂ) + I * (kmSigmaI errRho 0 errK1 : ℂ) +
            ((-darkSigmaPos errRho 0 errK2 : ℝ) : ℂ)) *
          Complex.exp (kmDarkZ1 errRho 0 errK1 0 0 0 0 +
            (kmDarkZ2 errRho 0 errK2 0 0 0 : ℂ))))).re =
        -darkSigmaPos errRho 0 errK2 * a₁₂.re - kmSigmaI errRho 0 errK1 * a₁₂.im := by
      rw [hz1_0 0, hz2]
      simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, add_zero, Complex.exp_zero,
        mul_one, hk0, neg_zero, zero_add]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      dsimp only [a₁₂]; ring
    dsimp only [dd_0]
    rw [errFt, hdr, hre, hz2, hk0]
    simp only [Int.cast_zero, mul_zero, sub_zero, zero_mul, Real.exp_zero, mul_one, Real.cos_zero,
      Real.sin_zero, zero_add]
    ring
  have hdd0_hi : |dd_0| ≤ d_p / 20 := by
    rw [hdd_eq, abs_mul, abs_of_nonneg (sq_nonneg errEps)]
    have h1_pos : 0 < 1 - a₁₂.re := by linarith only [ha12r_hi]
    have hb1 : |-2 * darkSigmaPos errRho 0 errK2 * (1 - a₁₂.re) +
          2 * kmSigmaI errRho 0 errK1 * a₁₂.im| ≤
        2 * 1 * (1 + 27 / 77) + 2 * 5 * (27 / 77) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos h1_pos]
        nlinarith only [hs2, h1_pos, ha12r_lo, ha12r_hi]
      · rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsi (by norm_num)) ha12_im
          (abs_nonneg _) (by norm_num)
    have hε_sq_pos : 0 ≤ errEps ^ 2 := sq_nonneg errEps
    have hb2 : errEps ^ 2 * (2 * 1 * (1 + 27 / 77) + 2 * 5 * (27 / 77)) ≤
        errEps ^ 2 * (170 / 20) := mul_le_mul_of_nonneg_left (by norm_num) hε_sq_pos
    have hb3 : errEps ^ 2 * |-2 * darkSigmaPos errRho 0 errK2 * (1 - a₁₂.re) +
          2 * kmSigmaI errRho 0 errK1 * a₁₂.im| ≤
        errEps ^ 2 * (2 * 1 * (1 + 27 / 77) + 2 * 5 * (27 / 77)) :=
      mul_le_mul_of_nonneg_left hb1 hε_sq_pos
    linarith only [hb2, hb3, hdp_ge]
  have hfail := kmDark_errata_common_failure (kmDarkFPrinted723 errRho 0 errK1 errK2 0 0 0 errEps)
    d_m d_0 dd_0 d_p hdm_nn hdm_hi hd0_nn hd0_hi hdd0_hi hdp_pos hdp_hi hd_true.differentiableAt
    (by dsimp only [d_m]; ring) (by dsimp only [d_0]; ring) (by dsimp only [d_p]; ring)
    (by dsimp only [dd_0]; ring)
  exact ⟨⟨hρ0, hρ1, hδ₁, hδ₂, hk₂, by norm_num [hε]⟩, hfail⟩

private lemma kmDark_errata_737Re_failure :
    (0 < errRho ∧ errRho < 1 ∧ 1 < kmDelta errRho errK1 ∧
        |hirotaDelta errRho errK2| < 1 ∧ errK2 ≠ 0 ∧ errEps ≠ 0) ∧
      scalarHirotaH2 errRho errG (kmDarkFPrinted737Re errRho 0 errK1 errK2 0 0 0 errEps) 0 0 ≠ 0 ∧
      kmDarkFPrinted737Re errRho 0 errK1 errK2 0 0 0 errEps (-1) 0 ≠ 0 ∧
      kmDarkFPrinted737Re errRho 0 errK1 errK2 0 0 0 errEps 0 0 ≠ 0 ∧
      kmDarkFPrinted737Re errRho 0 errK1 errK2 0 0 0 errEps 1 0 ≠ 0 ∧
      ¬ IsDefocusingALAt (kmDarkSolPrinted737Re errRho 0 errK1 errK2 0 0 0 errEps) 0 0 := by
  have hε : errEps = 1 / 1000 := rfl
  rcases kmDark_errata_witness_params with
    ⟨⟨hρ0, hρ1, hδ₁, hδ₂, hk₂⟩, he1, hen1, he2, hen2, ha11, hnrm, hcos2, _, _, _, hs2⟩
  have hdiff_exp : ∀ n : ℤ,
      kmDarkFPrinted737Re errRho 0 errK1 errK2 0 0 0 errEps n 0 - errFt n 0 =
        errEps ^ 3 * (Real.cos (2 * darkTheta errRho errK2) - 1) *
          kmDarkF3 errRho 0 errK1 errK2 0 0 n 0 := by
    intro n; rw [errFt, kmDarkFPrinted737Re_apply, kmDarkF_apply]; ring
  set c : ℝ := (Real.cos (2 * darkTheta errRho errK2) - 1) *
    (kmDarkA11 errRho errK1 * ‖kmDarkA12 errRho errK1 errK2‖ ^ 2)
  have hc_eq : c = 16 / 121 := by dsimp only [c]; rw [hcos2, ha11, hnrm]; norm_num
  have hexp_f3 : ∀ n : ℤ,
      kmDarkFPrinted737Re errRho 0 errK1 errK2 0 0 0 errEps n 0 - errFt n 0 =
        errEps ^ 3 * c * Real.exp (2 * (errK1 * (n : ℝ)) + errK2 * (n : ℝ)) := by
    intro n
    rw [hdiff_exp n, kmDarkF3_apply, kmDarkZ2_apply]
    simp only [sub_zero, mul_zero, kmSigmaR_apply, Real.sin_zero]
    dsimp only [c]; ring
  set d_m := kmDarkFPrinted737Re errRho 0 errK1 errK2 0 0 0 errEps (-1) 0 - errFt (-1) 0
  set d_0 := kmDarkFPrinted737Re errRho 0 errK1 errK2 0 0 0 errEps 0 0 - errFt 0 0
  set d_p := kmDarkFPrinted737Re errRho 0 errK1 errK2 0 0 0 errEps 1 0 - errFt 1 0
  have hdm_eq : d_m = errEps ^ 3 * c * (4 / 729) := by
    have h := hexp_f3 (-1)
    simp only [Int.cast_neg, Int.cast_one, mul_neg_one] at h
    rw [show 2 * (-errK1) + -errK2 = (-errK1) + ((-errK1) + (-errK2)) by ring,
      Real.exp_add, Real.exp_add, hen1, hen2] at h
    linarith only [h]
  have hd0_eq : d_0 = errEps ^ 3 * c := by
    have h := hexp_f3 0; simp only [Int.cast_zero, mul_zero, add_zero, Real.exp_zero, mul_one] at h
    exact h
  have hdp_eq : d_p = errEps ^ 3 * c * (729 / 4) := by
    have h := hexp_f3 1
    simp only [Int.cast_one, mul_one] at h
    rw [show 2 * errK1 + errK2 = errK1 + (errK1 + errK2) by ring,
      Real.exp_add, Real.exp_add, he1, he2] at h
    linarith only [h]
  have hc_pos : 0 < c := by rw [hc_eq]; norm_num
  have hdp_pos : 0 < d_p := by rw [hdp_eq, hc_eq, hε]; norm_num
  have hdm_nn : 0 ≤ d_m := by rw [hdm_eq, hc_eq, hε]; norm_num
  have hd0_nn : 0 ≤ d_0 := by rw [hd0_eq, hc_eq, hε]; norm_num
  have hdm_hi : d_m ≤ d_p / 100 := by rw [hdm_eq, hdp_eq, hc_eq, hε]; norm_num
  have hd0_hi : 100 * d_0 ≤ 3 * d_p := by rw [hd0_eq, hdp_eq, hc_eq, hε]; norm_num
  have hdp_hi : d_p ≤ 1 / 1000 := by rw [hdp_eq, hc_eq, hε]; norm_num
  have hd_true := hasDerivAt_kmDarkFPrinted737Re errRho 0 errK1 errK2 0 0 0 errEps 0 0
  set dd_0 := deriv (kmDarkFPrinted737Re errRho 0 errK1 errK2 0 0 0 errEps 0) 0 -
    deriv (errFt 0) 0
  have hdd_eq : dd_0 = -darkSigmaPos errRho 0 errK2 * d_0 := by
    have hdr := hd_true.deriv
    have hk0 : kmSigmaR errRho 0 errK1 = 0 := by rw [kmSigmaR_apply, Real.sin_zero, mul_zero]
    have hf3_0 : kmDarkF3 errRho 0 errK1 errK2 0 0 0 0 =
        kmDarkA11 errRho errK1 * ‖kmDarkA12 errRho errK1 errK2‖ ^ 2 := by
      simp [kmDarkF3_apply, kmDarkZ2_apply]
    dsimp only [dd_0]
    rw [errFt, hdr, hk0, hf3_0, hd0_eq]
    dsimp only [c]; ring
  have hdd0_hi : |dd_0| ≤ d_p / 20 := by
    rw [hdd_eq, abs_mul, abs_neg, abs_of_nonneg hd0_nn]
    have h1 : |darkSigmaPos errRho 0 errK2| * d_0 ≤ 1 * d_0 :=
      mul_le_mul_of_nonneg_right hs2 hd0_nn
    linarith only [h1, hd0_hi, hdp_pos]
  have hfail := kmDark_errata_common_failure
    (kmDarkFPrinted737Re errRho 0 errK1 errK2 0 0 0 errEps) d_m d_0 dd_0 d_p
    hdm_nn hdm_hi hd0_nn hd0_hi hdd0_hi hdp_pos hdp_hi hd_true.differentiableAt
    (by dsimp only [d_m]; ring) (by dsimp only [d_0]; ring) (by dsimp only [d_p]; ring)
    (by dsimp only [dd_0]; ring)
  exact ⟨⟨hρ0, hρ1, hδ₁, hδ₂, hk₂, by norm_num [hε]⟩, hfail⟩

/-- Counterexample showing the literally printed second-order denominator `kmDarkFPrinted723`
(`paper.tex:723`, omitting `a₁₁`, `a₁₂`, `a₁₂*`) fails `scalarHirotaH2 = 0` inside the valid
interaction parameter regime. -/
theorem not_scalarHirotaH2_kmDarkFPrinted723 :
    ∃ ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ,
      0 < ρ ∧ ρ < 1 ∧ 1 < kmDelta ρ k₁ ∧ |hirotaDelta ρ k₂| < 1 ∧ k₂ ≠ 0 ∧ ε ≠ 0 ∧
        ∃ n : ℤ, ∃ t : ℝ,
          scalarHirotaH2 ρ (kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε)
            (kmDarkFPrinted723 ρ k₀ k₁ k₂ n₁ t₁ n₂ ε) n t ≠ 0 := by
  rcases kmDark_errata_723_failure with ⟨hp, hH2, _⟩
  exact ⟨errRho, 0, errK1, errK2, 0, 0, 0, errEps,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, 0, 0, hH2⟩

/-- Counterexample showing `kmDarkSolPrinted723` (using the literally printed `f^{(2)}_n` at
`paper.tex:723`) fails `IsDefocusingALAt` even where the denominator is nonzero. -/
theorem not_isDefocusingALAt_kmDarkSolPrinted723 :
    ∃ ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ,
      0 < ρ ∧ ρ < 1 ∧ 1 < kmDelta ρ k₁ ∧ |hirotaDelta ρ k₂| < 1 ∧ k₂ ≠ 0 ∧ ε ≠ 0 ∧
        ∃ n : ℤ, ∃ t : ℝ,
          kmDarkFPrinted723 ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n - 1) t ≠ 0 ∧
          kmDarkFPrinted723 ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t ≠ 0 ∧
          kmDarkFPrinted723 ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n + 1) t ≠ 0 ∧
          ¬ IsDefocusingALAt (kmDarkSolPrinted723 ρ k₀ k₁ k₂ n₁ t₁ n₂ ε) n t := by
  rcases kmDark_errata_723_failure with ⟨hp, _, hm, h0, hp1, hnot⟩
  exact ⟨errRho, 0, errK1, errK2, 0, 0, 0, errEps,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, 0, 0, hm, h0, hp1, hnot⟩

/-- Counterexample showing the real part `kmDarkFPrinted737Re` of the literally printed
third-order denominator (`paper.tex:737`, retaining `cos(2 θ₂)`) fails `scalarHirotaH2 = 0` inside
the valid interaction parameter regime. -/
theorem not_scalarHirotaH2_kmDarkFPrinted737Re :
    ∃ ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ,
      0 < ρ ∧ ρ < 1 ∧ 1 < kmDelta ρ k₁ ∧ |hirotaDelta ρ k₂| < 1 ∧ k₂ ≠ 0 ∧ ε ≠ 0 ∧
        ∃ n : ℤ, ∃ t : ℝ,
          scalarHirotaH2 ρ (kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε)
            (kmDarkFPrinted737Re ρ k₀ k₁ k₂ n₁ t₁ n₂ ε) n t ≠ 0 := by
  rcases kmDark_errata_737Re_failure with ⟨hp, hH2, _⟩
  exact ⟨errRho, 0, errK1, errK2, 0, 0, 0, errEps,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, 0, 0, hH2⟩

/-- Counterexample showing `kmDarkSolPrinted737Re` (using the real part of the literally printed
`f^{(3)}_n` at `paper.tex:737`) fails `IsDefocusingALAt` even where the denominator is nonzero. -/
theorem not_isDefocusingALAt_kmDarkSolPrinted737Re :
    ∃ ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ,
      0 < ρ ∧ ρ < 1 ∧ 1 < kmDelta ρ k₁ ∧ |hirotaDelta ρ k₂| < 1 ∧ k₂ ≠ 0 ∧ ε ≠ 0 ∧
        ∃ n : ℤ, ∃ t : ℝ,
          kmDarkFPrinted737Re ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n - 1) t ≠ 0 ∧
          kmDarkFPrinted737Re ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t ≠ 0 ∧
          kmDarkFPrinted737Re ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n + 1) t ≠ 0 ∧
          ¬ IsDefocusingALAt (kmDarkSolPrinted737Re ρ k₀ k₁ k₂ n₁ t₁ n₂ ε) n t := by
  rcases kmDark_errata_737Re_failure with ⟨hp, _, hm, h0, hp1, hnot⟩
  exact ⟨errRho, 0, errK1, errK2, 0, 0, 0, errEps,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, 0, 0, hm, h0, hp1, hnot⟩

end Papers.arxiv_2606_05123

end
