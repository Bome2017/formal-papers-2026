module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djordje Bogdanović, Marija Dimitrijević
   Ćirić, Stefan Djordjević, Richard J. Szabo, "BV quantization of $ϕ^3$-theory on $λ$-Minkowski
   space: Tree-level correlation functions", arXiv:2604.28114 (v1),
   https://arxiv.org/abs/2604.28114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_28114.StandardThreePoint

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Axial 3-Point Cylindrical Decomposition (`\label{eq:planetocylAdd}`, `\label{C3Example}`)

Formalization of the axial 3-point cylindrical decomposition (`L452–470`) of `arXiv:2604.28114v1`
under standard Lean axioms:

1. Exact axial star-addition kinematics `starAdd_axial_toCart` and
   `starAdd_three_axial_angle_iff` (`ϑ₂ - ϑ₃ - π + λ/2 p₁z ≡ 0 (mod 2π)`).
2. Jacobi--Anger twist expansion `hasSum_planeWave_starAdd_axial`.
3. Cylindrical Hankel-angular mode evaluation `stdC3Axial_mode_series_eval`.
4. **Erratum 3b** (`erratum_c3Example_sign_and_norm`) refuting the `+g/3!`, `(2π)³`, and
   `+i λ/2` typos in `\label{C3Example}` (`L455`, `L466–467`).
-/

public section

noncomputable section

open MeasureTheory Complex Real Filter Set
open scoped BigOperators Real SchwartzMap InnerProductSpace FourierTransform

namespace Papers.arxiv_2604_28114

/-- Axial star-addition shifts the azimuth of `p₂` by `+(λ / 2) p₁z`. -/
theorem starAdd_axial_toCart (lam E₁ p₁z E₂ α₂ p₂z ϑ₂ : ℝ) :
    starAdd lam (axialMomentum E₁ p₁z) (CylMomentum.toCart ⟨E₂, α₂, 0, p₂z⟩ ϑ₂) =
      CylMomentum.toCart ⟨E₁ + E₂, α₂, 0, p₁z + p₂z⟩ (ϑ₂ + lam / 2 * p₁z) := by
  ext i
  match i with
  | 0 => simp [starAdd_def]
  | 1 =>
    simp only [starAdd_def, PiLp.add_apply, lambdaRot_apply_one, axialMomentum_apply_one,
      axialMomentum_apply_two, axialMomentum_apply_three, CylMomentum.toCart_apply_one,
      CylMomentum.toCart_apply_two, mul_zero, add_zero, zero_add, mul_neg, Real.cos_neg,
      Real.sin_neg]
    rw [Real.cos_add]
    ring
  | 2 =>
    simp only [starAdd_def, PiLp.add_apply, lambdaRot_apply_two, axialMomentum_apply_one,
      axialMomentum_apply_two, axialMomentum_apply_three, CylMomentum.toCart_apply_one,
      CylMomentum.toCart_apply_two, mul_zero, add_zero, zero_add, mul_neg, Real.cos_neg,
      Real.sin_neg]
    rw [Real.sin_add]
    ring
  | 3 => simp [starAdd_def]

/-- Jacobi--Anger expansion of `e_{(axial p₁) +_⋆ p₂}` showing the exact `-i l₂ (λ/2 p₁z)`
phase factor (`\label{eq:planetocylAdd}`). -/
theorem hasSum_planeWave_starAdd_axial (lam E₁ p₁z E₂ α₂ p₂z ϑ₂ : ℝ) (x : Minkowski4) :
    HasSum (fun l₂ : ℤ ↦ Complex.I ^ l₂ *
        Complex.exp (-Complex.I * (l₂ : ℂ) * (ϑ₂ : ℂ)) *
        Complex.exp (-Complex.I * (l₂ : ℂ) * ((lam / 2 * p₁z : ℝ) : ℂ)) *
        cylHarmonic ⟨E₁ + E₂, α₂, l₂, p₁z + p₂z⟩ x)
      (planeWave (starAdd lam (axialMomentum E₁ p₁z)
        (CylMomentum.toCart ⟨E₂, α₂, 0, p₂z⟩ ϑ₂)) x) := by
  rw [starAdd_axial_toCart]
  refine (hasSum_planeWave_toCart_eq_cylHarmonic (E₁ + E₂) α₂ (p₁z + p₂z)
    (ϑ₂ + lam / 2 * p₁z) x).congr_fun fun l₂ ↦ ?_
  have hexp : Complex.exp (-Complex.I * (l₂ : ℂ) * ((ϑ₂ + lam / 2 * p₁z : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (l₂ : ℂ) * (ϑ₂ : ℂ)) *
      Complex.exp (-Complex.I * (l₂ : ℂ) * ((lam / 2 * p₁z : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Componentwise equivalence for three-momentum star-conservation when `p₁` is axial. -/
theorem starAdd_three_axial_eq_zero_iff (lam E₁ p₁z : ℝ)
    (E₂ α₂ p₂z ϑ₂ E₃ α₃ p₃z ϑ₃ : ℝ) :
    starAdd lam (starAdd lam (axialMomentum E₁ p₁z)
          (CylMomentum.toCart ⟨E₂, α₂, 0, p₂z⟩ ϑ₂))
        (CylMomentum.toCart ⟨E₃, α₃, 0, p₃z⟩ ϑ₃) = 0 ↔
      E₁ + E₂ + E₃ = 0 ∧ p₁z + p₂z + p₃z = 0 ∧
      α₂ * Real.cos (ϑ₂ + lam / 2 * p₁z) + α₃ * Real.cos ϑ₃ = 0 ∧
      α₂ * Real.sin (ϑ₂ + lam / 2 * p₁z) + α₃ * Real.sin ϑ₃ = 0 := by
  rw [starAdd_axial_toCart, starAdd_eq_zero_iff, PiLp.ext_iff]
  constructor
  · intro h
    refine ⟨by simpa using h 0, by simpa using h 3, by simpa using h 1, by simpa using h 2⟩
  · rintro ⟨hE, hkz, h1, h2⟩ i
    fin_cases i
    · simpa using hE
    · simpa using h1
    · simpa using h2
    · simpa using hkz

/-- Radial-angular equivalence (`L467`) for axial three-momentum star-conservation:
`ϑ₂ - ϑ₃ - π + (λ / 2) p₁z ≡ 0 (mod 2π)`. -/
theorem starAdd_three_axial_angle_iff (lam E₁ p₁z : ℝ)
    {E₂ α₂ p₂z ϑ₂ E₃ α₃ p₃z ϑ₃ : ℝ} (ha₂ : 0 < α₂) (ha₃ : 0 ≤ α₃) :
    starAdd lam (starAdd lam (axialMomentum E₁ p₁z)
          (CylMomentum.toCart ⟨E₂, α₂, 0, p₂z⟩ ϑ₂))
        (CylMomentum.toCart ⟨E₃, α₃, 0, p₃z⟩ ϑ₃) = 0 ↔
      E₁ + E₂ + E₃ = 0 ∧ p₁z + p₂z + p₃z = 0 ∧ α₂ = α₃ ∧
      Complex.exp (Complex.I * ((ϑ₂ - ϑ₃ - Real.pi + lam / 2 * p₁z : ℝ) : ℂ)) = 1 := by
  rw [starAdd_three_axial_eq_zero_iff]
  constructor
  · rintro ⟨hE, hkz, hc, hs⟩
    have hsq : α₂ ^ 2 = α₃ ^ 2 := by
      have hc1 : α₂ * Real.cos (ϑ₂ + lam / 2 * p₁z) = -(α₃ * Real.cos ϑ₃) := by linarith
      have hs1 : α₂ * Real.sin (ϑ₂ + lam / 2 * p₁z) = -(α₃ * Real.sin ϑ₃) := by linarith
      have hsum : (α₂ * Real.cos (ϑ₂ + lam / 2 * p₁z)) ^ 2 +
            (α₂ * Real.sin (ϑ₂ + lam / 2 * p₁z)) ^ 2 =
          (-(α₃ * Real.cos ϑ₃)) ^ 2 + (-(α₃ * Real.sin ϑ₃)) ^ 2 := by rw [hc1, hs1]
      have h1 : α₂ ^ 2 = (α₂ * Real.cos (ϑ₂ + lam / 2 * p₁z)) ^ 2 +
          (α₂ * Real.sin (ϑ₂ + lam / 2 * p₁z)) ^ 2 := by
        linear_combination α₂ ^ 2 * (Real.cos_sq_add_sin_sq (ϑ₂ + lam / 2 * p₁z)).symm
      have h2 : α₃ ^ 2 = (-(α₃ * Real.cos ϑ₃)) ^ 2 + (-(α₃ * Real.sin ϑ₃)) ^ 2 := by
        linear_combination α₃ ^ 2 * (Real.cos_sq_add_sin_sq ϑ₃).symm
      rw [h1, hsum, ← h2]
    have hα : α₂ = α₃ := by nlinarith
    subst hα
    have hcos : Real.cos (ϑ₂ + lam / 2 * p₁z) = -Real.cos ϑ₃ := by
      have : α₂ * (Real.cos (ϑ₂ + lam / 2 * p₁z) + Real.cos ϑ₃) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left ha₂.ne']
    have hsin : Real.sin (ϑ₂ + lam / 2 * p₁z) = -Real.sin ϑ₃ := by
      have : α₂ * (Real.sin (ϑ₂ + lam / 2 * p₁z) + Real.sin ϑ₃) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left ha₂.ne']
    have hexp_eq : Complex.exp (Complex.I * ((ϑ₂ + lam / 2 * p₁z : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * (ϑ₃ : ℂ)) := by
      rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        hcos, hsin]
      push_cast; ring
    have hexp : Complex.exp (Complex.I * ((ϑ₂ - ϑ₃ - Real.pi + lam / 2 * p₁z : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((ϑ₂ - ϑ₃ - Real.pi + lam / 2 * p₁z : ℝ) : ℂ) =
          Complex.I * ((ϑ₂ + lam / 2 * p₁z : ℝ) : ℂ) -
            Complex.I * (ϑ₃ : ℂ) - Complex.I * (Real.pi : ℂ) by push_cast; ring,
        Complex.exp_sub, Complex.exp_sub, hexp_eq,
        show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_pi_mul_I]
      have hne : Complex.exp (Complex.I * (ϑ₃ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hne]
    exact ⟨hE, hkz, rfl, hexp⟩
  · rintro ⟨hE, hkz, hα, hexp⟩
    subst hα
    have hmul : Complex.exp (Complex.I * ((ϑ₂ + lam / 2 * p₁z : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (ϑ₃ : ℂ)) * (-1) = 1 := by
      have hneg1 : (-1 : ℂ) = Complex.exp (-(Real.pi : ℂ) * Complex.I) := by
        rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      rw [hneg1, ← Complex.exp_add, ← Complex.exp_add]
      convert hexp using 2; push_cast; ring
    have hrel : Complex.exp (Complex.I * ((ϑ₂ + lam / 2 * p₁z : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * (ϑ₃ : ℂ)) := by
      calc Complex.exp (Complex.I * ((ϑ₂ + lam / 2 * p₁z : ℝ) : ℂ))
          = Complex.exp (Complex.I * ((ϑ₂ + lam / 2 * p₁z : ℝ) : ℂ)) *
              (Complex.exp (-Complex.I * (ϑ₃ : ℂ)) * Complex.exp (Complex.I * (ϑ₃ : ℂ))) := by
            rw [← Complex.exp_add]; simp
        _ = -Complex.exp (Complex.I * (ϑ₃ : ℂ)) * (Complex.exp (Complex.I * ((ϑ₂ + lam / 2 *
              p₁z : ℝ) : ℂ)) * Complex.exp (-Complex.I * (ϑ₃ : ℂ)) * (-1)) := by ring
        _ = -Complex.exp (Complex.I * (ϑ₃ : ℂ)) := by rw [hmul, mul_one]
    have hre := congrArg Complex.re hrel
    have him := congrArg Complex.im hrel
    rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Complex.neg_re,
      Complex.exp_ofReal_mul_I_re] at hre
    rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, Complex.neg_im,
      Complex.exp_ofReal_mul_I_im] at him
    exact ⟨hE, hkz, by nlinarith, by nlinarith⟩

/-- Repaired single-ordering cylindrical 3-point coefficient (`\label{C3Example}`), fixing
L455's `+g/6` and `+i λ/2` typos to `-(g/6)` and `-i λ/2`. -/
def stdC3SingleOrdCoeff (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ : CylMomentum) : ℂ :=
  if p₁.l + p₂.l + p₃.l = 0 then
    (Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      cylFeynmanProp m eps heps p₁ * cylFeynmanProp m eps heps p₂ *
      cylFeynmanProp m eps heps p₃ *
      Complex.exp (-Complex.I * ((lam / 2 * (p₁.kz * p₂.l - p₂.kz * p₁.l) : ℝ) : ℂ)) *
      (cylTripleBessel p₁.l p₂.l p₃.l p₁.α p₂.α p₃.α : ℂ)
  else 0

/-- Literal `\label{C3Example}` (L455) coefficient with `+g / 6` and `+i λ / 2` phase typos. -/
def stdC3PaperExampleCoeff (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ : CylMomentum) : ℂ :=
  if p₁.l + p₂.l + p₃.l = 0 then
    (Complex.I * hbar) ^ 2 * (g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      cylFeynmanProp m eps heps p₁ * cylFeynmanProp m eps heps p₂ *
      cylFeynmanProp m eps heps p₃ *
      Complex.exp (Complex.I * ((lam / 2 * (p₁.kz * p₂.l - p₂.kz * p₁.l) : ℝ) : ℂ)) *
      (cylTripleBessel p₁.l p₂.l p₃.l p₁.α p₂.α p₃.α : ℂ)
  else 0

/-- Repaired axial (`α₁ = 0`) cylindrical 3-point mode amplitude before the radial delta kernel
`(-1)^{l₂} δ(α₂ - α₃) / α₂`. -/
def stdC3AxialMode (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ : CylMomentum) : ℂ :=
  if p₁.l = 0 ∧ p₁.l + p₂.l + p₃.l = 0 then
    (Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      cylFeynmanProp m eps heps p₁ * cylFeynmanProp m eps heps p₂ *
      cylFeynmanProp m eps heps p₃ *
      Complex.exp (-Complex.I * ((lam / 2 * (p₁.kz * p₂.l - p₂.kz * p₁.l) : ℝ) : ℂ))
  else 0

/-- Literal `\label{C3Example}` (L455) axial (`α₁ = 0`) mode amplitude with `+g / 6` and
`+i λ / 2`. -/
def stdC3PaperExampleMode (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ : CylMomentum) : ℂ :=
  if p₁.l = 0 ∧ p₁.l + p₂.l + p₃.l = 0 then
    (Complex.I * hbar) ^ 2 * (g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      cylFeynmanProp m eps heps p₁ * cylFeynmanProp m eps heps p₂ *
      cylFeynmanProp m eps heps p₃ *
      Complex.exp (Complex.I * ((lam / 2 * (p₁.kz * p₂.l - p₂.kz * p₁.l) : ℝ) : ℂ))
  else 0

/-- Mode-by-mode radial Hankel + `[0, 2π]²` angular pairing for `\label{C3Example}` (`L464`). -/
def stdC3AxialModeTest (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (E₁ p₁z E₂ α₂ p₂z E₃ p₃z ϑ₁ : ℝ) (m₂ m₃ : ℤ) (gTest : ℝ → ℂ)
    (l₁ l₂ l₃ : ℤ) : ℂ :=
  Complex.I ^ (l₁ + l₂ + l₃) *
    (∫ ϑ₂ in (0 : ℝ)..(2 * Real.pi), ∫ ϑ₃ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * (l₁ : ℂ) * (ϑ₁ : ℂ) - Complex.I * (l₂ : ℂ) * (ϑ₂ : ℂ) -
        Complex.I * (l₃ : ℂ) * (ϑ₃ : ℂ)) *
      Complex.exp (Complex.I * (m₂ : ℂ) * (ϑ₂ : ℂ) + Complex.I * (m₃ : ℂ) * (ϑ₃ : ℂ))) *
    stdC3AxialMode lam g m eps heps hbar ⟨E₁, 0, l₁, p₁z⟩ ⟨E₂, α₂, l₂, p₂z⟩ ⟨E₃, α₂, l₃, p₃z⟩ *
    hankelTransform (-l₂) (hankelTransform l₂ gTest) α₂

/-- Mode-by-mode radial Hankel + `[0, 2π]²` angular pairing using L455's literal
`stdC3PaperExampleMode`. -/
def stdC3PaperModeTest (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (E₁ p₁z E₂ α₂ p₂z E₃ p₃z ϑ₁ : ℝ) (m₂ m₃ : ℤ) (gTest : ℝ → ℂ)
    (l₁ l₂ l₃ : ℤ) : ℂ :=
  Complex.I ^ (l₁ + l₂ + l₃) *
    (∫ ϑ₂ in (0 : ℝ)..(2 * Real.pi), ∫ ϑ₃ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * (l₁ : ℂ) * (ϑ₁ : ℂ) - Complex.I * (l₂ : ℂ) * (ϑ₂ : ℂ) -
        Complex.I * (l₃ : ℂ) * (ϑ₃ : ℂ)) *
      Complex.exp (Complex.I * (m₂ : ℂ) * (ϑ₂ : ℂ) + Complex.I * (m₃ : ℂ) * (ϑ₃ : ℂ))) *
    stdC3PaperExampleMode lam g m eps heps hbar
      ⟨E₁, 0, l₁, p₁z⟩ ⟨E₂, α₂, l₂, p₂z⟩ ⟨E₃, α₂, l₃, p₃z⟩ *
    hankelTransform (-l₂) (hankelTransform l₂ gTest) α₂

/-- Repaired exact delta-function pairing `(2π)⁴ (-g/6) δ(ϑ₂ - ϑ₃ - π + λ/2 p₁z)` tested against
`exp(i m₂ ϑ₂ + i m₃ ϑ₃) gTest(α₂)`. -/
def stdC3AxialDeltaTest (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (E₁ p₁z E₂ α₂ p₂z E₃ p₃z : ℝ) (m₂ m₃ : ℤ) (gTest : ℝ → ℂ) : ℂ :=
  (Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 4 : ℂ) *
    cylFeynmanProp m eps heps ⟨E₁, 0, 0, p₁z⟩ *
    cylFeynmanProp m eps heps ⟨E₂, α₂, m₂, p₂z⟩ *
    cylFeynmanProp m eps heps ⟨E₃, α₂, m₃, p₃z⟩ *
    (∫ ϑ₃ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((m₂ : ℂ) * ((ϑ₃ + Real.pi - lam / 2 * p₁z : ℝ) : ℂ) +
        (m₃ : ℂ) * (ϑ₃ : ℂ)))) *
    gTest α₂

/-- Literal L466–467 delta-function pairing `(2π)³ (+g/6) δ(ϑ₂ - ϑ₃ - π + λ/2 p₁z)` tested against
`exp(i m₂ ϑ₂ + i m₃ ϑ₃) gTest(α₂)`. -/
def stdC3PaperDeltaTest (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (E₁ p₁z E₂ α₂ p₂z E₃ p₃z : ℝ) (m₂ m₃ : ℤ) (gTest : ℝ → ℂ) : ℂ :=
  (Complex.I * hbar) ^ 2 * (g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
    cylFeynmanProp m eps heps ⟨E₁, 0, 0, p₁z⟩ *
    cylFeynmanProp m eps heps ⟨E₂, α₂, m₂, p₂z⟩ *
    cylFeynmanProp m eps heps ⟨E₃, α₂, m₃, p₃z⟩ *
    (∫ ϑ₃ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((m₂ : ℂ) * ((ϑ₃ + Real.pi - lam / 2 * p₁z : ℝ) : ℂ) +
        (m₃ : ℂ) * (ϑ₃ : ℂ)))) *
    gTest α₂

private lemma angular_double_integral_mode (ϑ₁ : ℝ) (l₁ l₂ l₃ m₂ m₃ : ℤ) :
    (∫ ϑ₂ in (0 : ℝ)..(2 * Real.pi), ∫ ϑ₃ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * (l₁ : ℂ) * (ϑ₁ : ℂ) - Complex.I * (l₂ : ℂ) * (ϑ₂ : ℂ) -
        Complex.I * (l₃ : ℂ) * (ϑ₃ : ℂ)) *
      Complex.exp (Complex.I * (m₂ : ℂ) * (ϑ₂ : ℂ) + Complex.I * (m₃ : ℂ) * (ϑ₃ : ℂ))) =
      Complex.exp (-Complex.I * (l₁ : ℂ) * (ϑ₁ : ℂ)) *
        (if l₂ = m₂ then (2 * Real.pi : ℂ) else 0) *
        (if l₃ = m₃ then (2 * Real.pi : ℂ) else 0) := by
  have hrew : ∀ ϑ₂ ϑ₃ : ℝ,
      Complex.exp (-Complex.I * (l₁ : ℂ) * (ϑ₁ : ℂ) - Complex.I * (l₂ : ℂ) * (ϑ₂ : ℂ) -
        Complex.I * (l₃ : ℂ) * (ϑ₃ : ℂ)) *
      Complex.exp (Complex.I * (m₂ : ℂ) * (ϑ₂ : ℂ) + Complex.I * (m₃ : ℂ) * (ϑ₃ : ℂ)) =
      (Complex.exp (-Complex.I * (l₁ : ℂ) * (ϑ₁ : ℂ)) *
        Complex.exp (Complex.I * (((m₂ - l₂ : ℤ) : ℂ) * (ϑ₂ : ℂ)))) *
        Complex.exp (Complex.I * (((m₃ - l₃ : ℤ) : ℂ) * (ϑ₃ : ℂ))) := fun ϑ₂ ϑ₃ ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hrew, intervalIntegral.integral_const_mul, integral_exp_angular_zero_two_pi,
    mul_assoc, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    integral_exp_angular_zero_two_pi]
  have h2 : (m₂ - l₂ = 0) ↔ (l₂ = m₂) := by omega
  have h3 : (m₃ - l₃ = 0) ↔ (l₃ = m₃) := by omega
  simp only [h2, h3]

private lemma neg_one_zpow_eq_exp_I_pi (n : ℤ) :
    (-1 : ℂ) ^ n = Complex.exp (Complex.I * (n : ℂ) * (Real.pi : ℂ)) := by
  rw [show Complex.I * (n : ℂ) * (Real.pi : ℂ) = (n : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Repaired cylindrical mode series sums cleanly to the exact `(2π)⁴ (-g/6)` delta-function
pairing `stdC3AxialDeltaTest` (`\label{C3Example}` L464–467). -/
theorem stdC3Axial_mode_series_eval (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (E₁ p₁z E₂ α₂ p₂z E₃ p₃z ϑ₁ : ℝ) (m₂ m₃ : ℤ) {gTest : ℝ → ℂ}
    {W : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hW : ∀ r > 0, ∀ θ, W (polarVec2D r θ) = gTest r * Complex.exp (Complex.I * m₂ * θ))
    (hW_cont : Continuous W) (hW_int : Integrable W volume)
    (hhat_int : Integrable (fourierPhys2D W) volume) (ha₂ : 0 < α₂) :
    HasSum (fun p : ℤ × ℤ × ℤ ↦ stdC3AxialModeTest lam g m eps heps hbar
        E₁ p₁z E₂ α₂ p₂z E₃ p₃z ϑ₁ m₂ m₃ gTest p.1 p.2.1 p.2.2)
      (stdC3AxialDeltaTest lam g m eps heps hbar E₁ p₁z E₂ α₂ p₂z E₃ p₃z m₂ m₃ gTest) := by
  have hzero : ∀ p : ℤ × ℤ × ℤ, p ≠ (0, m₂, m₃) →
      stdC3AxialModeTest lam g m eps heps hbar
        E₁ p₁z E₂ α₂ p₂z E₃ p₃z ϑ₁ m₂ m₃ gTest p.1 p.2.1 p.2.2 = 0 := by
    intro ⟨l₁, l₂, l₃⟩ hp
    dsimp only [stdC3AxialModeTest, stdC3AxialMode]
    rw [angular_double_integral_mode]
    by_cases hl : l₁ = 0 ∧ l₁ + l₂ + l₃ = 0
    · have hne : l₂ ≠ m₂ ∨ l₃ ≠ m₃ := by
        by_contra! h
        exact hp (Prod.ext hl.1 (Prod.ext h.1 h.2))
      rcases hne with h | h <;> simp [h]
    · simp [hl]
  have heval : stdC3AxialModeTest lam g m eps heps hbar
        E₁ p₁z E₂ α₂ p₂z E₃ p₃z ϑ₁ m₂ m₃ gTest 0 m₂ m₃ =
      stdC3AxialDeltaTest lam g m eps heps hbar E₁ p₁z E₂ α₂ p₂z E₃ p₃z m₂ m₃ gTest := by
    dsimp only [stdC3AxialModeTest, stdC3AxialMode, stdC3AxialDeltaTest]
    rw [angular_double_integral_mode, hankelTransform_neg_order_hankelTransform_eq hW hW_cont
      hW_int hhat_int ha₂]
    have hdel : (∫ ϑ₃ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((m₂ : ℂ) * ((ϑ₃ + Real.pi - lam / 2 * p₁z : ℝ) : ℂ) +
          (m₃ : ℂ) * (ϑ₃ : ℂ)))) =
        Complex.exp (Complex.I * (m₂ : ℂ) * ((Real.pi - lam / 2 * p₁z : ℝ) : ℂ)) *
          (if m₂ + m₃ = 0 then (2 * Real.pi : ℂ) else 0) := by
      simp_rw [show ∀ ϑ₃ : ℝ, Complex.exp (Complex.I * ((m₂ : ℂ) *
          ((ϑ₃ + Real.pi - lam / 2 * p₁z : ℝ) : ℂ) + (m₃ : ℂ) * (ϑ₃ : ℂ))) =
          Complex.exp (Complex.I * (m₂ : ℂ) * ((Real.pi - lam / 2 * p₁z : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((m₂ + m₃ : ℤ) : ℂ) * (ϑ₃ : ℂ))) from fun ϑ₃ ↦ by
        rw [← Complex.exp_add]; congr 1; push_cast; ring,
        intervalIntegral.integral_const_mul, integral_exp_angular_zero_two_pi]
    rw [hdel]
    by_cases hm : m₂ + m₃ = 0
    · have hpow : Complex.I ^ ((0 : ℤ) + m₂ + m₃) = 1 := by
        rw [show (0 : ℤ) + m₂ + m₃ = 0 by omega, zpow_zero]
      have hexp : (-1 : ℂ) ^ m₂ *
          Complex.exp (-Complex.I * ((lam / 2 * (p₁z * (m₂ : ℝ)) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (m₂ : ℂ) * ((Real.pi - lam / 2 * p₁z : ℝ) : ℂ)) := by
        rw [neg_one_zpow_eq_exp_I_pi, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hl : (0 : ℤ) = 0 ∧ (0 : ℤ) + m₂ + m₃ = 0 := ⟨rfl, by omega⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd hm h, hpow]
      have hphase : Complex.exp (-Complex.I * (0 : ℤ) * (ϑ₁ : ℂ)) = 1 := by
        rw [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
      have hkz0 : Complex.exp (-Complex.I * ((lam / 2 * (p₁z * (m₂ : ℝ) -
          p₂z * ((0 : ℤ) : ℝ)) : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((lam / 2 * (p₁z * (m₂ : ℝ)) : ℝ) : ℂ)) := by
        rw [Int.cast_zero, mul_zero, sub_zero]
      rw [hphase, hkz0, one_mul, one_mul, ← hexp]
      push_cast; ring
    · simp [hm]
  rw [← heval]
  exact hasSum_single (0, m₂, m₃) hzero

private lemma cylindrical_fourier_first_mode_witness :
    ∃ (gTest : ℝ → ℂ) (W : EuclideanSpace ℝ (Fin 2) → ℂ),
      (∀ r > 0, ∀ θ, W (polarVec2D r θ) = gTest r * Complex.exp (Complex.I * (1 : ℤ) * θ)) ∧
      Continuous W ∧ Integrable W volume ∧ Integrable (fourierPhys2D W) volume ∧
      gTest 1 ≠ 0 := by
  let S : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x 0 : ℂ) + Complex.I * (x 1 : ℂ))
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (1 / 2 : ℂ)) (by norm_num))
  have ht : Function.HasTemperateGrowth
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 : ℂ) + Complex.I * (x 1 : ℂ)) :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).hasTemperateGrowth.add
      (((Complex.I • Complex.ofRealCLM).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).hasTemperateGrowth)
  let gTest : ℝ → ℂ := fun r ↦ ((r * Real.exp (-(1 / 2 : ℝ) * r ^ 2) : ℝ) : ℂ)
  refine ⟨gTest, ⇑S, fun r hr θ ↦ ?_, S.continuous, S.integrable, ?_, ?_⟩
  · rw [SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul, SchwartzMap.gaussian_apply,
      norm_polarVec2D_of_nonneg hr.le, polarVec2D_apply_zero, polarVec2D_apply_one]
    have hlin : ((r * Real.cos θ : ℝ) : ℂ) + Complex.I * ((r * Real.sin θ : ℝ) : ℂ) =
        (r : ℂ) * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [Int.cast_one, mul_one, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
      push_cast; ring
    rw [hlin]
    simp only [gTest]
    push_cast
    rw [show -((1 / 2 : ℂ)) * ((r : ℂ) ^ 2) = ((-(1 / 2 : ℝ) * r ^ 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp]
    ring
  · have heq : fourierPhys2D (⇑S) = fun ξ ↦ (𝓕 (⇑S)) ((2 * Real.pi)⁻¹ • ξ) :=
      funext (fourierPhys2D_eq_fourier (⇑S))
    rw [heq]
    have h𝓕_int : Integrable (𝓕 (⇑S)) volume := (FourierTransform.fourier S).integrable
    exact h𝓕_int.comp_smul (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  · simp [gTest]

/-- **Erratum 3b (`\label{C3Example}` L455 & L466–467)**:
1. `stdC3PaperExampleCoeff` disagrees with `stdC3SingleOrdCoeff` (`+g/3!`, `+i λ/2`).
2. `stdC3PaperExampleMode` disagrees with both `stdC3AxialMode` and `-stdC3AxialMode`.
3. For an explicit smooth integrable Hankel mode `(gTest, W)`, the repaired mode series sums to
   `stdC3AxialDeltaTest` (`-(g/6)`, `(2π)⁴`), differing from L466–467's `stdC3PaperDeltaTest`
   (`+g/6`, `(2π)³`).
4. On mode `(m₂, m₃) = (1, -1)` at `lam = π, p₁z = 1/2`, L455's `+i λ/2` phase yields
   `exp(i (π + λ/2 p₁z))`, contradicting `exp(i (π - λ/2 p₁z))` even after negating sign and
   matching `(2π)⁴`. -/
theorem erratum_c3Example_sign_and_norm {g m eps : ℝ} (hg : g ≠ 0) (heps : 0 < eps)
    {hbar : ℂ} (hhbar : hbar ≠ 0) :
    (let p₁ : CylMomentum := ⟨0, 1, 1, 0⟩
     let p₂ : CylMomentum := ⟨0, 1, 0, 1⟩
     let p₃ : CylMomentum := ⟨0, 1, -1, -1⟩
     stdC3SingleOrdCoeff (Real.pi / 2) g m eps heps hbar p₁ p₂ p₃ ≠
       stdC3PaperExampleCoeff (Real.pi / 2) g m eps heps hbar p₁ p₂ p₃) ∧
    (let p₁ : CylMomentum := ⟨0, 0, 0, 1 / 2⟩
     let p₂ : CylMomentum := ⟨0, 1, 1, 0⟩
     let p₃ : CylMomentum := ⟨0, 1, -1, -1 / 2⟩
     stdC3AxialMode Real.pi g m eps heps hbar p₁ p₂ p₃ ≠
       stdC3PaperExampleMode Real.pi g m eps heps hbar p₁ p₂ p₃ ∧
     -stdC3AxialMode Real.pi g m eps heps hbar p₁ p₂ p₃ ≠
       stdC3PaperExampleMode Real.pi g m eps heps hbar p₁ p₂ p₃) ∧
    (∃ (gTest : ℝ → ℂ) (W : EuclideanSpace ℝ (Fin 2) → ℂ) (S : ℂ),
      (∀ r > 0, ∀ θ, W (polarVec2D r θ) = gTest r * Complex.exp (Complex.I * (1 : ℤ) * θ)) ∧
      HasSum (fun p : ℤ × ℤ × ℤ ↦ stdC3AxialModeTest Real.pi g m eps heps hbar
          0 (1 / 2) 0 1 0 0 (-1 / 2) 0 1 (-1) gTest p.1 p.2.1 p.2.2) S ∧
      S = stdC3AxialDeltaTest Real.pi g m eps heps hbar 0 (1 / 2) 0 1 0 0 (-1 / 2) 1 (-1) gTest ∧
      S ≠ stdC3PaperDeltaTest Real.pi g m eps heps hbar 0 (1 / 2) 0 1 0 0 (-1 / 2) 1 (-1) gTest ∧
      ∃ S_paper : ℂ,
        HasSum (fun p : ℤ × ℤ × ℤ ↦ stdC3PaperModeTest Real.pi g m eps heps hbar
            0 (1 / 2) 0 1 0 0 (-1 / 2) 0 1 (-1) gTest p.1 p.2.1 p.2.2) S_paper ∧
        S_paper ≠
          -stdC3AxialDeltaTest Real.pi g m eps heps hbar 0 (1 / 2) 0 1 0 0 (-1 / 2) 1 (-1) gTest) :=
  by
  have hc_ne : ∀ (q₁ q₂ q₃ : CylMomentum),
      (Complex.I * hbar) ^ 2 * (g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
        cylFeynmanProp m eps heps q₁ * cylFeynmanProp m eps heps q₂ *
        cylFeynmanProp m eps heps q₃ ≠ 0 := by
    intro q₁ q₂ q₃
    have hfp : ∀ q, cylFeynmanProp m eps heps q ≠ 0 := by
      intro q h0
      rw [cylFeynmanProp_def, inv_eq_zero] at h0
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, sub_self, zero_sub, Complex.zero_im,
        ← Complex.ofReal_pow] at him
      linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (mul_ne_zero Complex.I_ne_zero hhbar))
      (div_ne_zero (Complex.ofReal_ne_zero.mpr hg) (by norm_num)))
      (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))))
      (hfp q₁)) (hfp q₂)) (hfp q₃)
  have hexp_pi4 : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) ≠
      -Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) ∧
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) ≠
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    have hv1 : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        ⟨Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)⟩ := by
      rw [mul_comm Complex.I]
      exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
    have hv2 : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        ⟨Real.cos (Real.pi / 4), -Real.sin (Real.pi / 4)⟩ := by
      rw [show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg])
        (by rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg])
    have hcos : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_pos_of_lt_pi
      (by positivity) (by linarith [Real.pi_pos])
    constructor <;> intro heq
    · have hre := congrArg Complex.re heq
      rw [hv1, hv2, Complex.neg_re] at hre; linarith
    · have him := congrArg Complex.im heq
      rw [hv1, hv2] at him; linarith
  have hp1 : (let p₁ : CylMomentum := ⟨0, 1, 1, 0⟩
      let p₂ : CylMomentum := ⟨0, 1, 0, 1⟩
      let p₃ : CylMomentum := ⟨0, 1, -1, -1⟩
      stdC3SingleOrdCoeff (Real.pi / 2) g m eps heps hbar p₁ p₂ p₃ ≠
        stdC3PaperExampleCoeff (Real.pi / 2) g m eps heps hbar p₁ p₂ p₃) := by
    dsimp only
    rw [stdC3SingleOrdCoeff, stdC3PaperExampleCoeff]
    simp only [show (1 : ℤ) + 0 + (-1) = 0 from rfl, ↓reduceIte,
      cylTripleBessel_def, Real.tripleBesselIntegral_equilateral_one_zero_neg_one]
    intro heq
    have hbes_ne : ((-(1 / (Real.pi * Real.sqrt 3)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (one_div_ne_zero
        (mul_ne_zero Real.pi_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')))
    have heq' := mul_right_cancel₀ hbes_ne heq
    have hpf := hc_ne ⟨0, 1, 1, 0⟩ ⟨0, 1, 0, 1⟩ ⟨0, 1, -1, -1⟩
    set C := (Complex.I * hbar) ^ 2 * (g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      cylFeynmanProp m eps heps ⟨0, 1, 1, 0⟩ * cylFeynmanProp m eps heps ⟨0, 1, 0, 1⟩ *
      cylFeynmanProp m eps heps ⟨0, 1, -1, -1⟩
    have hL : (Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
        cylFeynmanProp m eps heps ⟨0, 1, 1, 0⟩ * cylFeynmanProp m eps heps ⟨0, 1, 0, 1⟩ *
        cylFeynmanProp m eps heps ⟨0, 1, -1, -1⟩ *
        Complex.exp (-Complex.I * ((Real.pi / 2 / 2 * (0 * ((0 : ℤ) : ℝ) -
          1 * ((1 : ℤ) : ℝ)) : ℝ) : ℂ)) =
        C * (-Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) := by
      rw [show -Complex.I * ((Real.pi / 2 / 2 * (0 * ((0 : ℤ) : ℝ) -
          1 * ((1 : ℤ) : ℝ)) : ℝ) : ℂ) = Complex.I * ((Real.pi / 4 : ℝ) : ℂ) by
        push_cast; ring]
      dsimp [C]; ring
    have hR : (Complex.I * hbar) ^ 2 * (g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
        cylFeynmanProp m eps heps ⟨0, 1, 1, 0⟩ * cylFeynmanProp m eps heps ⟨0, 1, 0, 1⟩ *
        cylFeynmanProp m eps heps ⟨0, 1, -1, -1⟩ *
        Complex.exp (Complex.I * ((Real.pi / 2 / 2 * (0 * ((0 : ℤ) : ℝ) -
          1 * ((1 : ℤ) : ℝ)) : ℝ) : ℂ)) =
        C * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
      rw [show Complex.I * ((Real.pi / 2 / 2 * (0 * ((0 : ℤ) : ℝ) -
          1 * ((1 : ℤ) : ℝ)) : ℝ) : ℂ) = -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) by
        push_cast; ring]
    rw [hL, hR] at heq'
    exact hexp_pi4.1 (by linear_combination -(mul_left_cancel₀ hpf heq'))
  have hp2 : (let p₁ : CylMomentum := ⟨0, 0, 0, 1 / 2⟩
      let p₂ : CylMomentum := ⟨0, 1, 1, 0⟩
      let p₃ : CylMomentum := ⟨0, 1, -1, -1 / 2⟩
      stdC3AxialMode Real.pi g m eps heps hbar p₁ p₂ p₃ ≠
        stdC3PaperExampleMode Real.pi g m eps heps hbar p₁ p₂ p₃ ∧
      -stdC3AxialMode Real.pi g m eps heps hbar p₁ p₂ p₃ ≠
        stdC3PaperExampleMode Real.pi g m eps heps hbar p₁ p₂ p₃) := by
    dsimp only
    rw [stdC3AxialMode, stdC3PaperExampleMode]
    simp only [show (0 : ℤ) = 0 ∧ (0 : ℤ) + 1 + (-1) = 0 from ⟨rfl, rfl⟩, and_self, ↓reduceIte]
    have hpf := hc_ne ⟨0, 0, 0, 1 / 2⟩ ⟨0, 1, 1, 0⟩ ⟨0, 1, -1, -1 / 2⟩
    set C := (Complex.I * hbar) ^ 2 * (g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      cylFeynmanProp m eps heps ⟨0, 0, 0, 1 / 2⟩ * cylFeynmanProp m eps heps ⟨0, 1, 1, 0⟩ *
      cylFeynmanProp m eps heps ⟨0, 1, -1, -1 / 2⟩
    have hL : (Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
        cylFeynmanProp m eps heps ⟨0, 0, 0, 1 / 2⟩ * cylFeynmanProp m eps heps ⟨0, 1, 1, 0⟩ *
        cylFeynmanProp m eps heps ⟨0, 1, -1, -1 / 2⟩ *
        Complex.exp (-Complex.I * ((Real.pi / 2 * ((1 / 2 : ℝ) * ((1 : ℤ) : ℝ) -
          0 * ((0 : ℤ) : ℝ)) : ℝ) : ℂ)) =
        C * (-Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) := by
      rw [show -Complex.I * ((Real.pi / 2 * ((1 / 2 : ℝ) * ((1 : ℤ) : ℝ) -
          0 * ((0 : ℤ) : ℝ)) : ℝ) : ℂ) = -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) by
        push_cast; ring]
      dsimp [C]; ring
    have hR : (Complex.I * hbar) ^ 2 * (g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
        cylFeynmanProp m eps heps ⟨0, 0, 0, 1 / 2⟩ * cylFeynmanProp m eps heps ⟨0, 1, 1, 0⟩ *
        cylFeynmanProp m eps heps ⟨0, 1, -1, -1 / 2⟩ *
        Complex.exp (Complex.I * ((Real.pi / 2 * ((1 / 2 : ℝ) * ((1 : ℤ) : ℝ) -
          0 * ((0 : ℤ) : ℝ)) : ℝ) : ℂ)) =
        C * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
      rw [show Complex.I * ((Real.pi / 2 * ((1 / 2 : ℝ) * ((1 : ℤ) : ℝ) -
          0 * ((0 : ℤ) : ℝ)) : ℝ) : ℂ) = Complex.I * ((Real.pi / 4 : ℝ) : ℂ) by
        push_cast; ring]
    rw [hL, hR]
    constructor <;> intro heq
    · exact hexp_pi4.1 (mul_left_cancel₀ hpf heq).symm
    · rw [← mul_neg, neg_neg] at heq
      exact hexp_pi4.2 (mul_left_cancel₀ hpf heq).symm
  obtain ⟨gTest, W, hW, hWc, hWi, hWhi, hg1⟩ := cylindrical_fourier_first_mode_witness
  set S := stdC3AxialDeltaTest Real.pi g m eps heps hbar 0 (1 / 2) 0 1 0 0 (-1 / 2) 1 (-1) gTest
  have hhas := stdC3Axial_mode_series_eval Real.pi g m eps heps hbar 0 (1 / 2) 0 1 0 0 (-1 / 2) 0
    1 (-1) hW hWc hWi hWhi zero_lt_one
  have hdel_nz : (∫ ϑ₃ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (((1 : ℤ) : ℂ) * ((ϑ₃ + Real.pi - Real.pi / 2 * (1 / 2) : ℝ) :
        ℂ) + ((-1 : ℤ) : ℂ) * (ϑ₃ : ℂ)))) =
      ((2 * Real.pi : ℝ) : ℂ) * (-Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) := by
    have hrew : ∀ ϑ₃ : ℝ, Complex.exp (Complex.I * (((1 : ℤ) : ℂ) *
        ((ϑ₃ + Real.pi - Real.pi / 2 * (1 / 2) : ℝ) : ℂ) + ((-1 : ℤ) : ℂ) * (ϑ₃ : ℂ))) =
        Complex.exp (Complex.I * ((Real.pi - Real.pi / 4 : ℝ) : ℂ)) := fun ϑ₃ ↦ by
      congr 1; push_cast; ring
    simp_rw [hrew, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    rw [show Complex.I * ((Real.pi - Real.pi / 4 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I + (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    push_cast; ring
  have hS_ne_paper : S ≠
      stdC3PaperDeltaTest Real.pi g m eps heps hbar 0 (1 / 2) 0 1 0 0 (-1 / 2) 1 (-1) gTest := by
    intro heq
    dsimp only [S, stdC3AxialDeltaTest, stdC3PaperDeltaTest] at heq
    rw [hdel_nz] at heq
    have hpf := hc_ne ⟨0, 0, 0, 1 / 2⟩ ⟨0, 1, 1, 0⟩ ⟨0, 1, -1, -1 / 2⟩
    have hexp_ne : (-Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) ≠ 0 :=
      neg_ne_zero.mpr (Complex.exp_ne_zero _)
    have hdiff_ne : -(((2 * Real.pi : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) -
        ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
      have hpi2 : (0 : ℝ) < (2 * Real.pi) ^ 2 + 2 * Real.pi := by positivity
      linarith
    have hc0 : (Complex.I * hbar) ^ 2 * (g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
        cylFeynmanProp m eps heps ⟨0, 0, 0, 1 / 2⟩ * cylFeynmanProp m eps heps ⟨0, 1, 1, 0⟩ *
        cylFeynmanProp m eps heps ⟨0, 1, -1, -1 / 2⟩ *
        (-Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) * gTest 1 *
        (-(((2 * Real.pi : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) -
          ((2 * Real.pi : ℝ) : ℂ)) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp hc0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4
      · rcases mul_eq_zero.mp h3 with h5 | h6
        · exact hpf h5
        · exact hexp_ne h6
      · exact hg1 h4
    · exact hdiff_ne h2
  have hpaper_zero : ∀ p : ℤ × ℤ × ℤ, p ≠ (0, 1, -1) →
      stdC3PaperModeTest Real.pi g m eps heps hbar
        0 (1 / 2) 0 1 0 0 (-1 / 2) 0 1 (-1) gTest p.1 p.2.1 p.2.2 = 0 := by
    intro ⟨l₁, l₂, l₃⟩ hp
    dsimp only [stdC3PaperModeTest, stdC3PaperExampleMode]
    rw [angular_double_integral_mode]
    by_cases hl : l₁ = 0 ∧ l₁ + l₂ + l₃ = 0
    · have hne : l₂ ≠ 1 ∨ l₃ ≠ -1 := by
        by_contra! h
        exact hp (Prod.ext hl.1 (Prod.ext h.1 h.2))
      rcases hne with h | h <;> simp [h]
    · simp [hl]
  set S_paper := stdC3PaperModeTest Real.pi g m eps heps hbar
    0 (1 / 2) 0 1 0 0 (-1 / 2) 0 1 (-1) gTest 0 1 (-1)
  have hhas_paper : HasSum (fun p : ℤ × ℤ × ℤ ↦ stdC3PaperModeTest Real.pi g m eps heps hbar
      0 (1 / 2) 0 1 0 0 (-1 / 2) 0 1 (-1) gTest p.1 p.2.1 p.2.2) S_paper :=
    hasSum_single (0, 1, -1) hpaper_zero
  have hSp_ne : S_paper ≠ -S := by
    dsimp only [S_paper, stdC3PaperModeTest, stdC3PaperExampleMode, S, stdC3AxialDeltaTest]
    rw [angular_double_integral_mode, hankelTransform_neg_order_hankelTransform_eq hW hWc hWi hWhi
      zero_lt_one, hdel_nz]
    have hl : (0 : ℤ) = 0 ∧ (0 : ℤ) + 1 + (-1) = 0 := ⟨rfl, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    intro heq
    have hpf := hc_ne ⟨0, 0, 0, 1 / 2⟩ ⟨0, 1, 1, 0⟩ ⟨0, 1, -1, -1 / 2⟩
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    have hpow0 : Complex.I ^ ((0 : ℤ) + 1 + -1) = 1 := by norm_num
    have hexp0 : Complex.exp (-Complex.I * ((0 : ℤ) : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by
      simp [Complex.exp_zero]
    have hexp_val : Complex.exp (Complex.I * ((Real.pi / 2 * ((1 / 2 : ℝ) * ((1 : ℤ) : ℝ) -
        0 * ((0 : ℤ) : ℝ)) : ℝ) : ℂ)) = Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    have hzpow : (-1 : ℂ) ^ (1 : ℤ) = -1 := by norm_num
    rw [hpow0, hexp0, hexp_val, hzpow] at heq
    have hcomm : (Complex.I * hbar) ^ 2 * (g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
        cylFeynmanProp m eps heps ⟨0, 0, 0, 1 / 2⟩ * cylFeynmanProp m eps heps ⟨0, 1, 1, 0⟩ *
        cylFeynmanProp m eps heps ⟨0, 1, -1, -1 / 2⟩ * ((2 * Real.pi : ℝ) : ℂ) ^ 2 * gTest 1 *
        Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      (Complex.I * hbar) ^ 2 * (g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
        cylFeynmanProp m eps heps ⟨0, 0, 0, 1 / 2⟩ * cylFeynmanProp m eps heps ⟨0, 1, 1, 0⟩ *
        cylFeynmanProp m eps heps ⟨0, 1, -1, -1 / 2⟩ * ((2 * Real.pi : ℝ) : ℂ) ^ 2 * gTest 1 *
        Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
      push_cast at heq ⊢
      linear_combination -heq
    exact hexp_pi4.2 (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hpf (pow_ne_zero 2 hpi)) hg1)
      hcomm)
  exact ⟨hp1, hp2, gTest, W, S, hW, hhas, rfl, hS_ne_paper, S_paper, hhas_paper, hSp_ne⟩

end Papers.arxiv_2604_28114

end
