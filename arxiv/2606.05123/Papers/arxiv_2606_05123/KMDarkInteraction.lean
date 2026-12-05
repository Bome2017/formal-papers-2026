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

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2606_05123.DarkSolitonIST
public import Papers.arxiv_2606_05123.KMBreather
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dark Soliton and Kuznetsov–Ma Breather Interaction (`Sec. 2.3`)

This module formalizes the third-order Hirota interaction solution between a dark soliton and a
Kuznetsov–Ma (KM) breather for the scalar defocusing Ablowitz–Ladik equation on a small plane-wave
background `0 < ρ < 1` (`arXiv:2606.05123v1`, Section 2.3), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.kmDarkZ1`, `kmDarkZ2`, `kmDarkA11`, `kmDarkA12Num`,
  `kmDarkA12Den`, `kmDarkA12`: interaction phases and coupling coefficients (including denominator
  nonvanishing and factored representation).
* `Papers.arxiv_2606_05123.kmDarkG1`, `kmDarkF1`, `kmDarkG2`, `kmDarkF2`, `kmDarkG3`,
  `kmDarkF3`, `kmDarkG`, `kmDarkF`, `kmDarkSol`: repaired third-order Hirota numerator and real
  denominator polynomials and rational interaction solution, together with `kmDarkFRaw_eq_ofReal`,
  `kmDarkA12Den_ne_zero`, `kmDarkA12_eq_factored`, `kmDarkA12_ne_zero`, `norm_kmDarkA12`, and
  `norm_kmDarkA12_lt_one`.
* Continued in `Papers.arxiv_2606_05123.KMDarkBilinear` (`hasDerivAt_kmDarkG`,
  `hasDerivAt_kmDarkFRaw`, `hasDerivAt_kmDarkF`, `scalarHirotaH1_kmDarkHirota`,
  `scalarHirotaH2_kmDarkHirota`, `isDefocusingALAt_kmDarkSol`, and counterexamples for
  `paper.tex:723` and `paper.tex:737`) and `Papers.arxiv_2606_05123.KMDarkRegularity`
  (`kmDarkDeltaN1`, `kmDarkDeltaT1`, `kmDarkDeltaN2`, elastic co-moving asymptotic `Filter.Tendsto`
  limits, `isDefocusingAL_kmDarkSol_regular`, and Fig. 4 verification and errata for
  `paper.tex:750` and `paper.tex:763`).

## Source correspondence

* `paper.tex:691-744`: `kmDarkZ1`, `kmDarkZ2`,
  `kmDarkA11`, `kmDarkA12`, `kmDarkG`, `kmDarkF`, `kmDarkFRaw`, `kmDarkSol` (definitions and
  coupling-coefficient identities here; bilinear verification and errata in `KMDarkBilinear`).
* `paper.tex:750-764`: asymptotic shifts, elastic `Filter.Tendsto`
  limits, global regularity, Fig. 4 verification, and errata in `KMDarkRegularity`.
-/

public section

namespace Papers.arxiv_2606_05123

open Complex Filter

/-! ### Section 1: Interaction parameters and third-order Hirota functions -/

/-- Complex phase `z₁(n, t) = k₁ (n - n₁) - σᵣ⁽¹⁾ t + i σᵢ⁽¹⁾ (t - t₁)` of the KM breather
component. -/
noncomputable def kmDarkZ1 (ρ k₀ k₁ n₁ t₁ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  ((k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t : ℝ) : ℂ) +
    I * ((kmSigmaI ρ k₀ k₁ * (t - t₁) : ℝ) : ℂ)

@[simp] theorem kmDarkZ1_apply (ρ k₀ k₁ n₁ t₁ : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t =
      ((k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t : ℝ) : ℂ) +
        I * ((kmSigmaI ρ k₀ k₁ * (t - t₁) : ℝ) : ℂ) := by rfl

/-- Real phase `z₂(n, t) = k₂ (n - n₂) - σ⁽²⁾ t` of the dark-soliton component. -/
noncomputable def kmDarkZ2 (ρ k₀ k₂ n₂ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  k₂ * ((n : ℝ) - n₂) - darkSigmaPos ρ k₀ k₂ * t

@[simp] theorem kmDarkZ2_apply (ρ k₀ k₂ n₂ : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkZ2 ρ k₀ k₂ n₂ n t = k₂ * ((n : ℝ) - n₂) - darkSigmaPos ρ k₀ k₂ * t := by rfl

/-- KM self-interaction coefficient `a₁₁ = -sinh² φ₁ / cosh²(k₁ / 2)`. -/
noncomputable def kmDarkA11 (ρ k₁ : ℝ) : ℝ := kmA11 ρ k₁

@[simp] theorem kmDarkA11_apply (ρ k₁ : ℝ) : kmDarkA11 ρ k₁ = kmA11 ρ k₁ := by rfl

/-- Numerator `1 - ρ² cos(2(θ₂ + i φ₁)) - (1 - ρ²) cosh(k₁ - k₂)` of `-kmDarkA12`. -/
noncomputable def kmDarkA12Num (ρ k₁ k₂ : ℝ) : ℂ :=
  1 - (ρ : ℂ) ^ 2 * Complex.cos (2 * ((darkTheta ρ k₂ : ℂ) + I * (kmPhi ρ k₁ : ℂ))) -
    ((1 - ρ ^ 2 : ℝ) : ℂ) * Complex.cosh (((k₁ - k₂ : ℝ) : ℂ))

@[simp] theorem kmDarkA12Num_apply (ρ k₁ k₂ : ℝ) :
    kmDarkA12Num ρ k₁ k₂ =
      1 - (ρ : ℂ) ^ 2 * Complex.cos (2 * ((darkTheta ρ k₂ : ℂ) + I * (kmPhi ρ k₁ : ℂ))) -
        ((1 - ρ ^ 2 : ℝ) : ℂ) * Complex.cosh (((k₁ - k₂ : ℝ) : ℂ)) := by rfl

/-- Denominator `1 - ρ² cos(2(θ₂ - i φ₁)) - (1 - ρ²) cosh(k₁ + k₂)` of `kmDarkA12`. -/
noncomputable def kmDarkA12Den (ρ k₁ k₂ : ℝ) : ℂ :=
  1 - (ρ : ℂ) ^ 2 * Complex.cos (2 * ((darkTheta ρ k₂ : ℂ) - I * (kmPhi ρ k₁ : ℂ))) -
    ((1 - ρ ^ 2 : ℝ) : ℂ) * Complex.cosh (((k₁ + k₂ : ℝ) : ℂ))

@[simp] theorem kmDarkA12Den_apply (ρ k₁ k₂ : ℝ) :
    kmDarkA12Den ρ k₁ k₂ =
      1 - (ρ : ℂ) ^ 2 * Complex.cos (2 * ((darkTheta ρ k₂ : ℂ) - I * (kmPhi ρ k₁ : ℂ))) -
        ((1 - ρ ^ 2 : ℝ) : ℂ) * Complex.cosh (((k₁ + k₂ : ℝ) : ℂ)) := by rfl

/-- Complex interaction coefficient `a₁₂` between the KM breather and the dark soliton. -/
noncomputable def kmDarkA12 (ρ k₁ k₂ : ℝ) : ℂ :=
  -(kmDarkA12Num ρ k₁ k₂) / (kmDarkA12Den ρ k₁ k₂)

@[simp] theorem kmDarkA12_apply (ρ k₁ k₂ : ℝ) :
    kmDarkA12 ρ k₁ k₂ = -(kmDarkA12Num ρ k₁ k₂) / (kmDarkA12Den ρ k₁ k₂) := by rfl

private lemma cos_two_mul_add_I (θ φ : ℝ) :
    Complex.cos (2 * ((θ : ℂ) + I * (φ : ℂ))) =
      ((Real.cos (2 * θ) * Real.cosh (2 * φ) : ℝ) : ℂ) -
        I * ((Real.sin (2 * θ) * Real.sinh (2 * φ) : ℝ) : ℂ) := by
  have harg : 2 * ((θ : ℂ) + I * (φ : ℂ)) = ((2 * θ : ℝ) : ℂ) + ((2 * φ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  push_cast; ring

private lemma cos_two_mul_sub_I (θ φ : ℝ) :
    Complex.cos (2 * ((θ : ℂ) - I * (φ : ℂ))) =
      ((Real.cos (2 * θ) * Real.cosh (2 * φ) : ℝ) : ℂ) +
        I * ((Real.sin (2 * θ) * Real.sinh (2 * φ) : ℝ) : ℂ) := by
  have harg : 2 * ((θ : ℂ) - I * (φ : ℂ)) = ((2 * θ : ℝ) : ℂ) + ((-2 * φ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    show (-2 * φ : ℝ) = -(2 * φ) by ring, Real.cosh_neg, Real.sinh_neg]
  push_cast; ring

/-- Imaginary part of `kmDarkA12Den ρ k₁ k₂`. -/
theorem kmDarkA12Den_im (ρ k₁ k₂ : ℝ) :
    (kmDarkA12Den ρ k₁ k₂).im =
      -ρ ^ 2 * Real.sin (2 * darkTheta ρ k₂) * Real.sinh (2 * kmPhi ρ k₁) := by
  rw [kmDarkA12Den_apply, cos_two_mul_sub_I, ← Complex.ofReal_cosh, ← Complex.ofReal_pow]
  simp only [sub_im, one_im, mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

private lemma abs_sinh_lt_of_delta {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) :
    |Real.sinh (k₂ / 2)| < Real.sinh (|k₁| / 2) ∧ |k₂| < |k₁| ∧ k₁ ≠ k₂ ∧ k₁ + k₂ ≠ 0 := by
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
  have hk_lt : |k₂| < |k₁| := by linarith
  have hk_ne : k₁ ≠ k₂ := fun h ↦ by rw [h] at hk_lt; exact lt_irrefl _ hk_lt
  have hsum_ne : k₁ + k₂ ≠ 0 := fun h ↦ by
    have h2 : k₂ = -k₁ := by linarith
    rw [h2, abs_neg] at hk_lt; exact lt_irrefl _ hk_lt
  exact ⟨hsh_lt, hk_lt, hk_ne, hsum_ne⟩

/-- Nonvanishing of `kmDarkA12Den ρ k₁ k₂` on `0 < ρ < 1`, `1 < kmDelta ρ k₁`,
`|hirotaDelta ρ k₂| < 1`, `k₂ ≠ 0`. -/
theorem kmDarkA12Den_ne_zero {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₂ : k₂ ≠ 0) :
    kmDarkA12Den ρ k₁ k₂ ≠ 0 := by
  intro h0
  have him : (kmDarkA12Den ρ k₁ k₂).im = 0 := by rw [h0, zero_im]
  rw [kmDarkA12Den_im] at him
  have hsφ : 0 < Real.sinh (2 * kmPhi ρ k₁) :=
    Real.sinh_pos_iff.mpr (by linarith [kmPhi_pos hδ₁])
  have hr_pos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hcos_ne : Real.cos (darkTheta ρ k₂) ≠ 0 := by
    rcases abs_le.mp hδ₂.le with ⟨hlo, hhi⟩
    rw [darkTheta_apply, Real.cos_arccos hlo hhi, hirotaDelta_apply]
    refine mul_ne_zero (div_ne_zero hr_pos.ne' hρ0.ne') (fun hs0 ↦ ?_)
    rw [← Real.sinh_zero] at hs0
    exact div_ne_zero hk₂ two_ne_zero (Real.sinh_injective hs0)
  have hsin_pos : 0 < Real.sin (darkTheta ρ k₂) := by
    rcases abs_lt.mp hδ₂ with ⟨hlo, hhi⟩
    rw [darkTheta_apply, Real.sin_arccos]
    exact Real.sqrt_pos.mpr (by nlinarith)
  have hsin2 : Real.sin (2 * darkTheta ρ k₂) ≠ 0 := by
    rw [Real.sin_two_mul]; exact mul_ne_zero (mul_ne_zero two_ne_zero hsin_pos.ne') hcos_ne
  have hmul : -ρ ^ 2 * Real.sin (2 * darkTheta ρ k₂) * Real.sinh (2 * kmPhi ρ k₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hρ0.ne')) hsin2) hsφ.ne'
  exact hmul him

private lemma complex_cos_two_of_exp {θ : ℝ} {φ : ℝ} :
    let W₁ : ℂ := Complex.exp (2 * (φ : ℂ))
    let Z₂ : ℂ := Complex.exp (2 * I * (θ : ℂ))
    Complex.cos (2 * ((θ : ℂ) + I * (φ : ℂ))) = (Z₂ / W₁ + W₁ / Z₂) / 2 ∧
      Complex.cos (2 * ((θ : ℂ) - I * (φ : ℂ))) = (Z₂ * W₁ + (Z₂ * W₁)⁻¹) / 2 := by
  intro W₁ Z₂
  have hW_ne : W₁ ≠ 0 := Complex.exp_ne_zero _
  have hZ_ne : Z₂ ≠ 0 := Complex.exp_ne_zero _
  constructor
  · rw [Complex.cos]
    have h1 : (2 * ((θ : ℂ) + I * (φ : ℂ))) * I = 2 * I * (θ : ℂ) - 2 * (φ : ℂ) := by
      calc (2 * ((θ : ℂ) + I * (φ : ℂ))) * I = 2 * I * (θ : ℂ) + 2 * (I * I) * (φ : ℂ) := by ring
        _ = 2 * I * (θ : ℂ) - 2 * (φ : ℂ) := by rw [I_mul_I]; ring
    have h2 : -(2 * ((θ : ℂ) + I * (φ : ℂ))) * I = 2 * (φ : ℂ) - 2 * I * (θ : ℂ) := by
      rw [neg_mul, h1]; ring
    rw [h1, h2, Complex.exp_sub, Complex.exp_sub]
  · rw [Complex.cos]
    have h1 : (2 * ((θ : ℂ) - I * (φ : ℂ))) * I = 2 * I * (θ : ℂ) + 2 * (φ : ℂ) := by
      calc (2 * ((θ : ℂ) - I * (φ : ℂ))) * I = 2 * I * (θ : ℂ) - 2 * (I * I) * (φ : ℂ) := by ring
        _ = 2 * I * (θ : ℂ) + 2 * (φ : ℂ) := by rw [I_mul_I]; ring
    have h2 : -(2 * ((θ : ℂ) - I * (φ : ℂ))) * I = -(2 * I * (θ : ℂ) + 2 * (φ : ℂ)) := by
      rw [neg_mul, h1]
    rw [h1, h2, Complex.exp_neg, Complex.exp_add]

private lemma complex_cosh_diff_sum (k₁ k₂ : ℝ) :
    let U₁ : ℂ := Complex.exp (k₁ : ℂ)
    let U₂ : ℂ := Complex.exp (k₂ : ℂ)
    Complex.cosh (((k₁ - k₂ : ℝ) : ℂ)) = (U₁ / U₂ + U₂ / U₁) / 2 ∧
      Complex.cosh (((k₁ + k₂ : ℝ) : ℂ)) = (U₁ * U₂ + (U₁ * U₂)⁻¹) / 2 := by
  intro U₁ U₂
  constructor
  · rw [Complex.cosh, Complex.ofReal_sub, Complex.exp_sub, neg_sub, Complex.exp_sub]
  · rw [Complex.cosh, Complex.ofReal_add, Complex.exp_neg, Complex.exp_add]

private lemma disp1_poly {ρ k₁ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) :
    let U₁ : ℂ := (Real.exp k₁ : ℂ)
    let W₁ : ℂ := (Real.exp (2 * kmPhi ρ k₁) : ℂ)
    ((ρ : ℂ) ^ 2) * ((U₁ + W₁) * (U₁ * W₁ + 1)) = W₁ * (U₁ - 1) ^ 2 := by
  intro U₁ W₁
  have hdisp := km_dispersion_sq hρ0 hρ1 hδ₁
  set u₁ := Real.exp (k₁ / 2)
  set w₁ := Real.exp (kmPhi ρ k₁)
  have hu_pos : 0 < u₁ := Real.exp_pos _
  have hw_pos : 0 < w₁ := Real.exp_pos _
  have hu2 : u₁ ^ 2 = Real.exp k₁ := by rw [sq, ← Real.exp_add, add_halves]
  have hw2 : w₁ ^ 2 = Real.exp (2 * kmPhi ρ k₁) := by rw [sq, ← Real.exp_add, two_mul]
  have hsh : Real.sinh (k₁ / 2) = (u₁ - u₁⁻¹) / 2 := by rw [Real.sinh_eq, Real.exp_neg]
  have hch : Real.cosh (kmPhi ρ k₁) = (w₁ + w₁⁻¹) / 2 := by rw [Real.cosh_eq, Real.exp_neg]
  rw [hsh, hch] at hdisp
  have hreal : ρ ^ 2 * ((Real.exp k₁ + Real.exp (2 * kmPhi ρ k₁)) *
      (Real.exp k₁ * Real.exp (2 * kmPhi ρ k₁) + 1)) =
      Real.exp (2 * kmPhi ρ k₁) * (Real.exp k₁ - 1) ^ 2 := by
    rw [← hu2, ← hw2]
    have hmul := congrArg (· * (4 * u₁ ^ 2 * w₁ ^ 2)) hdisp
    have h1 : (1 - ρ ^ 2) * ((u₁ - u₁⁻¹) / 2) ^ 2 * (4 * u₁ ^ 2 * w₁ ^ 2) =
        (1 - ρ ^ 2) * w₁ ^ 2 * (u₁ ^ 2 - 1) ^ 2 := by
      field_simp [hu_pos.ne', hw_pos.ne']; ring
    have h2 : ρ ^ 2 * ((w₁ + w₁⁻¹) / 2) ^ 2 * (4 * u₁ ^ 2 * w₁ ^ 2) =
        ρ ^ 2 * u₁ ^ 2 * (w₁ ^ 2 + 1) ^ 2 := by
      field_simp [hu_pos.ne', hw_pos.ne']; ring
    rw [h1, h2] at hmul
    linear_combination -hmul
  dsimp only [U₁, W₁]
  have hC : ((ρ ^ 2 * ((Real.exp k₁ + Real.exp (2 * kmPhi ρ k₁)) *
      (Real.exp k₁ * Real.exp (2 * kmPhi ρ k₁) + 1)) : ℝ) : ℂ) =
      ((Real.exp (2 * kmPhi ρ k₁) * (Real.exp k₁ - 1) ^ 2 : ℝ) : ℂ) := congrArg Complex.ofReal hreal
  simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_one] using hC

private lemma disp2_poly {ρ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₂ : |hirotaDelta ρ k₂| ≤ 1) :
    let U₂ : ℂ := (Real.exp k₂ : ℂ)
    let Z₂ : ℂ := Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))
    ((ρ : ℂ) ^ 2) * ((U₂ + Z₂) * (U₂ * Z₂ + 1)) = Z₂ * (U₂ - 1) ^ 2 := by
  intro U₂ Z₂
  set θ₂ := darkTheta ρ k₂
  have hcos : Real.cos θ₂ = hirotaDelta ρ k₂ := by
    rcases abs_le.mp hδ₂ with ⟨h1, h2⟩
    dsimp only [θ₂]
    rw [darkTheta_apply]
    exact Real.cos_arccos h1 h2
  have hdisp : (1 - ρ ^ 2) * Real.sinh (k₂ / 2) ^ 2 = ρ ^ 2 * Real.cos θ₂ ^ 2 := by
    rw [hcos, hirotaDelta_apply]; field_simp [hρ0.ne']; rw [Real.sq_sqrt (by nlinarith)]; ring
  set u₂ : ℂ := (Real.exp (k₂ / 2) : ℂ)
  set z₂ : ℂ := Complex.exp (I * (θ₂ : ℂ))
  have hu_ne : u₂ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hz_ne : z₂ ≠ 0 := Complex.exp_ne_zero _
  have hu2 : u₂ ^ 2 = U₂ := by
    rw [← Complex.ofReal_pow, sq, ← Real.exp_add, add_halves]
  have hz2 : z₂ ^ 2 = Z₂ := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hsh : (Real.sinh (k₂ / 2) : ℂ) = (u₂ - u₂⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
    simp only [u₂, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hch : (Real.cos θ₂ : ℂ) = (z₂ + z₂⁻¹) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul, mul_comm (θ₂ : ℂ) I, Complex.exp_neg]
  have hdispC : ((1 - (ρ : ℂ) ^ 2) * (Real.sinh (k₂ / 2) : ℂ) ^ 2) =
      (ρ : ℂ) ^ 2 * (Real.cos θ₂ : ℂ) ^ 2 := by
    exact_mod_cast hdisp
  rw [hsh, hch] at hdispC
  have hmul := congrArg (· * (4 * u₂ ^ 2 * z₂ ^ 2)) hdispC
  have h1 : (1 - (ρ : ℂ) ^ 2) * ((u₂ - u₂⁻¹) / 2) ^ 2 * (4 * u₂ ^ 2 * z₂ ^ 2) =
      (1 - (ρ : ℂ) ^ 2) * z₂ ^ 2 * (u₂ ^ 2 - 1) ^ 2 := by
    field_simp [hu_ne, hz_ne]; ring
  have h2 : (ρ : ℂ) ^ 2 * ((z₂ + z₂⁻¹) / 2) ^ 2 * (4 * u₂ ^ 2 * z₂ ^ 2) =
      (ρ : ℂ) ^ 2 * u₂ ^ 2 * (z₂ ^ 2 + 1) ^ 2 := by
    field_simp [hu_ne, hz_ne]; ring
  rw [h1, h2, hu2, hz2] at hmul
  linear_combination -hmul

private lemma a11_poly (ρ k₁ : ℝ) :
    let U₁ : ℂ := (Real.exp k₁ : ℂ)
    let W₁ : ℂ := (Real.exp (2 * kmPhi ρ k₁) : ℂ)
    (kmDarkA11 ρ k₁ : ℂ) * W₁ * (U₁ + 1) ^ 2 = -U₁ * (W₁ - 1) ^ 2 := by
  intro U₁ W₁
  set u₁ := Real.exp (k₁ / 2)
  set w₁ := Real.exp (kmPhi ρ k₁)
  have hu_pos : 0 < u₁ := Real.exp_pos _
  have hw_pos : 0 < w₁ := Real.exp_pos _
  have hu2 : u₁ ^ 2 = Real.exp k₁ := by rw [sq, ← Real.exp_add, add_halves]
  have hw2 : w₁ ^ 2 = Real.exp (2 * kmPhi ρ k₁) := by rw [sq, ← Real.exp_add, two_mul]
  have hreal : kmA11 ρ k₁ * Real.exp (2 * kmPhi ρ k₁) * (Real.exp k₁ + 1) ^ 2 =
      -Real.exp k₁ * (Real.exp (2 * kmPhi ρ k₁) - 1) ^ 2 := by
    rw [kmA11_apply, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg, ← hu2, ← hw2]
    field_simp [hu_pos.ne', hw_pos.ne', (show 0 < u₁ ^ 2 + 1 by positivity).ne']; ring
  dsimp only [U₁, W₁]
  rw [kmDarkA11_apply]
  have hC : ((kmA11 ρ k₁ * Real.exp (2 * kmPhi ρ k₁) * (Real.exp k₁ + 1) ^ 2 : ℝ) : ℂ) =
      ((-Real.exp k₁ * (Real.exp (2 * kmPhi ρ k₁) - 1) ^ 2 : ℝ) : ℂ) :=
    congrArg Complex.ofReal hreal
  simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_neg] using hC

private lemma a12_alg_identity {R U₁ U₂ W₁ Z₂ : ℂ}
    (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (hA₁ : (U₁ + W₁) * (U₁ * W₁ + 1) ≠ 0)
    (hR₁ : R * ((U₁ + W₁) * (U₁ * W₁ + 1)) = W₁ * (U₁ - 1) ^ 2)
    (hR₂ : R * ((U₂ + Z₂) * (U₂ * Z₂ + 1)) = Z₂ * (U₂ - 1) ^ 2)
    (hRne : R ≠ 0) :
    let num12 := 1 - R * ((Z₂ / W₁ + W₁ / Z₂) / 2) - (1 - R) * ((U₁ / U₂ + U₂ / U₁) / 2)
    let den12 := 1 - R * ((Z₂ * W₁ + (Z₂ * W₁)⁻¹) / 2) -
      (1 - R) * ((U₁ * U₂ + (U₁ * U₂)⁻¹) / 2)
    den12 * (U₁ - U₂) * (W₁ - Z₂) = num12 * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1) := by
  intro num12 den12
  have helim : ((U₁ + W₁) * (U₁ * W₁ + 1)) * (Z₂ * (U₂ - 1) ^ 2) -
      ((U₂ + Z₂) * (U₂ * Z₂ + 1)) * (W₁ * (U₁ - 1) ^ 2) = 0 := by
    apply mul_left_cancel₀ hRne
    rw [mul_zero]
    linear_combination (Z₂ * (U₂ - 1) ^ 2) * hR₁ - (W₁ * (U₁ - 1) ^ 2) * hR₂
  dsimp only [num12, den12]
  have hZW : Z₂ * W₁ ≠ 0 := mul_ne_zero hZ₂ hW₁
  have hUU : U₁ * U₂ ≠ 0 := mul_ne_zero hU₁ hU₂
  have hD : 2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hU₁) hU₂)
      hW₁) hZ₂) hA₁
  have h1 : (Z₂ * W₁ + (Z₂ * W₁)⁻¹) * (Z₂ * W₁) = Z₂ ^ 2 * W₁ ^ 2 + 1 := by
    rw [add_mul, inv_mul_cancel₀ hZW]; ring
  have h2 : (U₁ * U₂ + (U₁ * U₂)⁻¹) * (U₁ * U₂) = U₁ ^ 2 * U₂ ^ 2 + 1 := by
    rw [add_mul, inv_mul_cancel₀ hUU]; ring
  have h3 : (Z₂ / W₁ + W₁ / Z₂) * (W₁ * Z₂) = Z₂ ^ 2 + W₁ ^ 2 := by
    calc (Z₂ / W₁ + W₁ / Z₂) * (W₁ * Z₂) = Z₂ * (Z₂ / W₁ * W₁) + W₁ * (W₁ / Z₂ * Z₂) := by ring
      _ = Z₂ ^ 2 + W₁ ^ 2 := by rw [div_mul_cancel₀ _ hW₁, div_mul_cancel₀ _ hZ₂]; ring
  have h4 : (U₁ / U₂ + U₂ / U₁) * (U₁ * U₂) = U₁ ^ 2 + U₂ ^ 2 := by
    calc (U₁ / U₂ + U₂ / U₁) * (U₁ * U₂) = U₁ * (U₁ / U₂ * U₂) + U₂ * (U₂ / U₁ * U₁) := by ring
      _ = U₁ ^ 2 + U₂ ^ 2 := by rw [div_mul_cancel₀ _ hU₂, div_mul_cancel₀ _ hU₁]; ring
  apply mul_right_cancel₀ hD
  have hL : (1 - R * ((Z₂ * W₁ + (Z₂ * W₁)⁻¹) / 2) -
        (1 - R) * ((U₁ * U₂ + (U₁ * U₂)⁻¹) / 2)) * (U₁ - U₂) * (W₁ - Z₂) *
      (2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1))) =
      ((2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1)) -
        W₁ * (U₁ - 1) ^ 2 * (Z₂ ^ 2 * W₁ ^ 2 + 1) * U₁ * U₂ -
        (((U₁ + W₁) * (U₁ * W₁ + 1) - W₁ * (U₁ - 1) ^ 2) *
          (U₁ ^ 2 * U₂ ^ 2 + 1) * W₁ * Z₂)) * (U₁ - U₂) * (W₁ - Z₂)) := by
    calc (1 - R * ((Z₂ * W₁ + (Z₂ * W₁)⁻¹) / 2) -
          (1 - R) * ((U₁ * U₂ + (U₁ * U₂)⁻¹) / 2)) * (U₁ - U₂) * (W₁ - Z₂) *
          (2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1)))
        = (2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1)) -
            (R * ((U₁ + W₁) * (U₁ * W₁ + 1))) * ((Z₂ * W₁ + (Z₂ * W₁)⁻¹) * (Z₂ * W₁)) * U₁ * U₂ -
            (((U₁ + W₁) * (U₁ * W₁ + 1) - R * ((U₁ + W₁) * (U₁ * W₁ + 1))) *
              ((U₁ * U₂ + (U₁ * U₂)⁻¹) * (U₁ * U₂)) * W₁ * Z₂)) * (U₁ - U₂) * (W₁ - Z₂) := by
          ring
      _ = _ := by rw [hR₁, h1, h2]
  have hRhs : (1 - R * ((Z₂ / W₁ + W₁ / Z₂) / 2) -
        (1 - R) * ((U₁ / U₂ + U₂ / U₁) / 2)) * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1) *
      (2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1))) =
      ((2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1)) -
        W₁ * (U₁ - 1) ^ 2 * (Z₂ ^ 2 + W₁ ^ 2) * U₁ * U₂ -
        (((U₁ + W₁) * (U₁ * W₁ + 1) - W₁ * (U₁ - 1) ^ 2) *
          (U₁ ^ 2 + U₂ ^ 2) * W₁ * Z₂)) * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1)) := by
    calc (1 - R * ((Z₂ / W₁ + W₁ / Z₂) / 2) -
          (1 - R) * ((U₁ / U₂ + U₂ / U₁) / 2)) * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1) *
          (2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1)))
        = (2 * U₁ * U₂ * W₁ * Z₂ * ((U₁ + W₁) * (U₁ * W₁ + 1)) -
            (R * ((U₁ + W₁) * (U₁ * W₁ + 1))) * ((Z₂ / W₁ + W₁ / Z₂) * (W₁ * Z₂)) * U₁ * U₂ -
            (((U₁ + W₁) * (U₁ * W₁ + 1) - R * ((U₁ + W₁) * (U₁ * W₁ + 1))) *
              ((U₁ / U₂ + U₂ / U₁) * (U₁ * U₂)) * W₁ * Z₂)) * (U₁ * U₂ - 1) * (W₁ * Z₂ - 1) := by
          ring
      _ = _ := by rw [hR₁, h3, h4]
  rw [hL, hRhs]
  linear_combination
    U₁ * W₁ * (U₁ * U₂ * W₁ - U₁ * U₂ * Z₂ - U₁ * W₁ * Z₂ + U₁ + U₂ * W₁ * Z₂ - U₂ - W₁ + Z₂) *
      helim

/-- Factored rational representation of `kmDarkA12 ρ k₁ k₂` in terms of `exp k₁`, `exp k₂`,
`exp (2 φ₁)`, and `exp (2 i θ₂)`. -/
theorem kmDarkA12_eq_factored {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₂ : k₂ ≠ 0) :
    kmDarkA12 ρ k₁ k₂ =
      -((Real.exp k₁ - Real.exp k₂ : ℝ) : ℂ) *
          (Complex.exp (2 * (kmPhi ρ k₁ : ℂ)) - Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))) /
        (((Real.exp (k₁ + k₂) - 1 : ℝ) : ℂ) *
          (Complex.exp (2 * (kmPhi ρ k₁ : ℂ) + 2 * I * (darkTheta ρ k₂ : ℂ)) - 1)) := by
  have hden_ne := kmDarkA12Den_ne_zero hρ0 hρ1 hδ₁ hδ₂ hk₂
  rcases abs_sinh_lt_of_delta hρ0 hρ1 hδ₁ hδ₂ with ⟨_, _, hk_ne, hsum_ne⟩
  set U₁ : ℂ := Complex.exp (k₁ : ℂ)
  set U₂ : ℂ := Complex.exp (k₂ : ℂ)
  set W₁ : ℂ := Complex.exp (2 * (kmPhi ρ k₁ : ℂ))
  set Z₂ : ℂ := Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))
  have hU₁ : U₁ ≠ 0 := Complex.exp_ne_zero _
  have hU₂ : U₂ ≠ 0 := Complex.exp_ne_zero _
  have hW₁ : W₁ ≠ 0 := Complex.exp_ne_zero _
  have hZ₂ : Z₂ ≠ 0 := Complex.exp_ne_zero _
  have hU₁R : U₁ = (Real.exp k₁ : ℂ) := by simp [U₁, Complex.ofReal_exp]
  have hU₂R : U₂ = (Real.exp k₂ : ℂ) := by simp [U₂, Complex.ofReal_exp]
  have hW₁R : W₁ = (Real.exp (2 * kmPhi ρ k₁) : ℂ) := by
    dsimp only [W₁]; rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_exp]
  have hA₁ : (U₁ + W₁) * (U₁ * W₁ + 1) ≠ 0 := by
    rw [hU₁R, hW₁R]
    have hpos : 0 < (Real.exp k₁ + Real.exp (2 * kmPhi ρ k₁)) *
        (Real.exp k₁ * Real.exp (2 * kmPhi ρ k₁) + 1) := by positivity
    exact_mod_cast hpos.ne'
  have hU₁₂_eq : U₁ * U₂ - 1 = ((Real.exp (k₁ + k₂) - 1 : ℝ) : ℂ) := by
    rw [hU₁R, hU₂R, ← Complex.ofReal_mul, ← Real.exp_add]; push_cast; rfl
  have hU₁₂ : U₁ * U₂ - 1 ≠ 0 := by
    have h1 : Real.exp (k₁ + k₂) ≠ 1 := fun h ↦ hsum_ne (Real.exp_injective (by simpa using h))
    rw [hU₁₂_eq]; exact_mod_cast sub_ne_zero.mpr h1
  have hZ₂_norm : ‖Z₂‖ = 1 := by
    rw [show Z₂ = Complex.exp (((2 * darkTheta ρ k₂ : ℝ) : ℂ) * I) by
      dsimp only [Z₂]; push_cast; ring_nf, Complex.norm_exp_ofReal_mul_I]
  have hWZ_ne : W₁ * Z₂ - 1 ≠ 0 := by
    have hnorm : ‖W₁ * Z₂‖ = Real.exp (2 * kmPhi ρ k₁) := by
      rw [norm_mul, hW₁R, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        hZ₂_norm, mul_one]
    have hgt : 1 < ‖W₁ * Z₂‖ := by
      rw [hnorm, Real.one_lt_exp_iff]; linarith [kmPhi_pos hδ₁]
    intro h0
    rw [sub_eq_zero.mp h0, norm_one] at hgt
    exact lt_irrefl _ hgt
  have hR₁ : ((ρ : ℂ) ^ 2) * ((U₁ + W₁) * (U₁ * W₁ + 1)) = W₁ * (U₁ - 1) ^ 2 := by
    rw [hU₁R, hW₁R]; exact disp1_poly hρ0 hρ1 hδ₁
  have hR₂ : ((ρ : ℂ) ^ 2) * ((U₂ + Z₂) * (U₂ * Z₂ + 1)) = Z₂ * (U₂ - 1) ^ 2 := by
    rw [hU₂R]; exact disp2_poly hρ0 hρ1 hδ₂.le
  have halg := a12_alg_identity hU₁ hU₂ hW₁ hZ₂ hA₁ hR₁ hR₂
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hρ0.ne'))
  have hcos := complex_cos_two_of_exp (θ := darkTheta ρ k₂) (φ := kmPhi ρ k₁)
  have hcosh := complex_cosh_diff_sum k₁ k₂
  have hnum_eq : kmDarkA12Num ρ k₁ k₂ =
      1 - (ρ : ℂ) ^ 2 * ((Z₂ / W₁ + W₁ / Z₂) / 2) -
        (1 - (ρ : ℂ) ^ 2) * ((U₁ / U₂ + U₂ / U₁) / 2) := by
    rw [kmDarkA12Num_apply, hcos.1, hcosh.1]
    simp only [U₁, U₂, W₁, Z₂, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have hden_eq : kmDarkA12Den ρ k₁ k₂ =
      1 - (ρ : ℂ) ^ 2 * ((Z₂ * W₁ + (Z₂ * W₁)⁻¹) / 2) -
        (1 - (ρ : ℂ) ^ 2) * ((U₁ * U₂ + (U₁ * U₂)⁻¹) / 2) := by
    rw [kmDarkA12Den_apply, hcos.2, hcosh.2]
    simp only [U₁, U₂, W₁, Z₂, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have hU₁₂R : ((Real.exp (k₁ + k₂) - 1 : ℝ) : ℂ) ≠ 0 := by rw [← hU₁₂_eq]; exact hU₁₂
  have hWZ_exp : Complex.exp (2 * (kmPhi ρ k₁ : ℂ) + 2 * I * (darkTheta ρ k₂ : ℂ)) - 1 ≠ 0 := by
    rw [Complex.exp_add]; exact hWZ_ne
  rw [kmDarkA12_apply, div_eq_div_iff hden_ne (mul_ne_zero hU₁₂R hWZ_exp), hnum_eq, hden_eq]
  rw [show ((Real.exp k₁ - Real.exp k₂ : ℝ) : ℂ) = U₁ - U₂ by push_cast; rfl,
    show ((Real.exp (k₁ + k₂) - 1 : ℝ) : ℂ) = U₁ * U₂ - 1 from hU₁₂_eq.symm,
    show Complex.exp (2 * (kmPhi ρ k₁ : ℂ) + 2 * I * (darkTheta ρ k₂ : ℂ)) = W₁ * Z₂ by
      rw [Complex.exp_add]]
  linear_combination halg

/-- Nonvanishing of `kmDarkA12 ρ k₁ k₂` under `0 < ρ < 1`, `1 < kmDelta ρ k₁`,
`|hirotaDelta ρ k₂| < 1`, `k₂ ≠ 0`. -/
theorem kmDarkA12_ne_zero {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₂ : k₂ ≠ 0) :
    kmDarkA12 ρ k₁ k₂ ≠ 0 := by
  rw [kmDarkA12_eq_factored hρ0 hρ1 hδ₁ hδ₂ hk₂]
  rcases abs_sinh_lt_of_delta hρ0 hρ1 hδ₁ hδ₂ with ⟨_, _, hk_ne, hsum_ne⟩
  have hn1 : ((Real.exp k₁ - Real.exp k₂ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (fun h ↦ hk_ne (Real.exp_injective h))
  have hzn : ‖Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))‖ = 1 := by
    rw [show 2 * I * (darkTheta ρ k₂ : ℂ) = ((2 * darkTheta ρ k₂ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hwn : ‖Complex.exp (2 * (kmPhi ρ k₁ : ℂ))‖ = Real.exp (2 * kmPhi ρ k₁) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hn2 :
      Complex.exp (2 * (kmPhi ρ k₁ : ℂ)) - Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ)) ≠ 0 := by
    intro h0
    have hnorm := congrArg norm (sub_eq_zero.mp h0)
    rw [hwn, hzn, Real.exp_eq_one_iff] at hnorm
    linarith [kmPhi_pos hδ₁]
  have hd1 : ((Real.exp (k₁ + k₂) - 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (fun h ↦ hsum_ne (Real.exp_injective (by simpa using h)))
  have hd2 : Complex.exp (2 * (kmPhi ρ k₁ : ℂ) + 2 * I * (darkTheta ρ k₂ : ℂ)) - 1 ≠ 0 := by
    intro h0
    have hnorm := congrArg norm (sub_eq_zero.mp h0)
    rw [Complex.exp_add, norm_mul, hwn, hzn, mul_one, norm_one, Real.exp_eq_one_iff] at hnorm
    linarith [kmPhi_pos hδ₁]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn1) hn2) (mul_ne_zero hd1 hd2)

/-- Exact modulus formula `‖kmDarkA12 ρ k₁ k₂‖ = |sinh((k₁ - k₂) / 2)| / |sinh((k₁ + k₂) / 2)|`. -/
theorem norm_kmDarkA12 {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₂ : k₂ ≠ 0) :
    ‖kmDarkA12 ρ k₁ k₂‖ = |Real.sinh ((k₁ - k₂) / 2)| / |Real.sinh ((k₁ + k₂) / 2)| := by
  rw [kmDarkA12_eq_factored hρ0 hρ1 hδ₁ hδ₂ hk₂, norm_div, norm_mul, norm_mul, norm_neg]
  set w : ℂ := Complex.exp (2 * (kmPhi ρ k₁ : ℂ))
  set z : ℂ := Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))
  have hw_conj : starRingEnd ℂ w = w := by
    dsimp only [w]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_exp, conj_ofReal]
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]
    rw [show 2 * I * (darkTheta ρ k₂ : ℂ) = ((2 * darkTheta ρ k₂ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hns_z : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz_norm, one_pow]
  have hnorm_wz :
      ‖w - z‖ = ‖Complex.exp (2 * (kmPhi ρ k₁ : ℂ) + 2 * I * (darkTheta ρ k₂ : ℂ)) - 1‖ := by
    rw [Complex.exp_add]
    change ‖w - z‖ = ‖w * z - 1‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_sub,
      Complex.normSq_one, Complex.normSq_mul, hns_z, mul_one,
      show Complex.re (w * starRingEnd ℂ z) = Complex.re (w * z * starRingEnd ℂ 1) by
        rw [map_one, mul_one,
          show (w * starRingEnd ℂ z).re = (starRingEnd ℂ (w * starRingEnd ℂ z)).re from
            (Complex.conj_re _).symm, map_mul, hw_conj, RingHomCompTriple.comp_apply,
          RingHom.id_apply]]
  have hwz_ne : ‖Complex.exp (2 * (kmPhi ρ k₁ : ℂ) + 2 * I * (darkTheta ρ k₂ : ℂ)) - 1‖ ≠ 0 := by
    rw [norm_ne_zero_iff, Complex.exp_add]
    intro h0
    have hn := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_mul, show ‖w‖ = Real.exp (2 * kmPhi ρ k₁) by
      dsimp only [w]; rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le], hz_norm, mul_one,
      norm_one, Real.exp_eq_one_iff] at hn
    linarith [kmPhi_pos hδ₁]
  rw [hnorm_wz, mul_div_mul_right _ _ hwz_ne, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  have hnum : |Real.exp k₁ - Real.exp k₂| =
      2 * Real.exp ((k₁ + k₂) / 2) * |Real.sinh ((k₁ - k₂) / 2)| := by
    have h1 : Real.exp k₁ = Real.exp ((k₁ + k₂) / 2) * Real.exp ((k₁ - k₂) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2e : Real.exp k₂ = Real.exp ((k₁ + k₂) / 2) * Real.exp (-((k₁ - k₂) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, h2e, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), Real.sinh_eq, abs_div, h2]
    ring
  have hden : |Real.exp (k₁ + k₂) - 1| =
      2 * Real.exp ((k₁ + k₂) / 2) * |Real.sinh ((k₁ + k₂) / 2)| := by
    have h1 : Real.exp (k₁ + k₂) = Real.exp ((k₁ + k₂) / 2) * Real.exp ((k₁ + k₂) / 2) := by
      rw [← Real.exp_add, add_halves]
    have h2e : (1 : ℝ) = Real.exp ((k₁ + k₂) / 2) * Real.exp (-((k₁ + k₂) / 2)) := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nth_rw 1 [h1, h2e]
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), Real.sinh_eq, abs_div, h2]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (by positivity)]

/-- Strict contraction `‖kmDarkA12 ρ k₁ k₂‖ < 1` when `0 < ρ < 1`, `1 < kmDelta ρ k₁`,
`|hirotaDelta ρ k₂| < 1`, `0 < k₁`, `0 < k₂`. -/
theorem norm_kmDarkA12_lt_one {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    ‖kmDarkA12 ρ k₁ k₂‖ < 1 := by
  rcases abs_sinh_lt_of_delta hρ0 hρ1 hδ₁ hδ₂ with ⟨_, hk_lt, _, _⟩
  rw [abs_of_pos hk₁, abs_of_pos hk₂] at hk_lt
  rw [norm_kmDarkA12 hρ0 hρ1 hδ₁ hδ₂ hk₂.ne']
  have hden_pos : 0 < Real.sinh ((k₁ + k₂) / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hnum_pos : 0 < Real.sinh ((k₁ - k₂) / 2) := Real.sinh_pos_iff.mpr (by linarith)
  rw [abs_of_pos hnum_pos, abs_of_pos hden_pos, div_lt_one hden_pos, Real.sinh_strictMono.lt_iff_lt]
  linarith

/-- First-order Hirota numerator `g_n^{(1)}(t)`. -/
noncomputable def kmDarkG1 (ρ k₀ k₁ k₂ n₁ t₁ n₂ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  -Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + 2 * (kmPhi ρ k₁ : ℂ)) -
    Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) - 2 * (kmPhi ρ k₁ : ℂ)) -
    Complex.exp ((kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ) + 2 * I * (darkTheta ρ k₂ : ℂ))

@[simp] theorem kmDarkG1_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkG1 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t =
      -Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + 2 * (kmPhi ρ k₁ : ℂ)) -
        Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) - 2 * (kmPhi ρ k₁ : ℂ)) -
        Complex.exp ((kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ) + 2 * I * (darkTheta ρ k₂ : ℂ)) := by rfl

/-- First-order real Hirota denominator `f_n^{(1)}(t) = 2 Re(e^{z₁}) + e^{z₂}`. -/
noncomputable def kmDarkF1 (ρ k₀ k₁ k₂ n₁ t₁ n₂ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  2 * Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) *
      Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁)) +
    Real.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t)

@[simp] theorem kmDarkF1_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkF1 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t =
      2 * Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) *
          Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁)) +
        Real.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t) := by rfl

/-- Second-order Hirota numerator `g_n^{(2)}(t)`. -/
noncomputable def kmDarkG2 (ρ k₀ k₁ k₂ n₁ t₁ n₂ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  (kmDarkA11 ρ k₁ : ℂ) *
      Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)) +
    kmDarkA12 ρ k₁ k₂ *
      Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ) +
        2 * (kmPhi ρ k₁ : ℂ) + 2 * I * (darkTheta ρ k₂ : ℂ)) +
    starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) *
      Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) + (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ) -
        2 * (kmPhi ρ k₁ : ℂ) + 2 * I * (darkTheta ρ k₂ : ℂ))

@[simp] theorem kmDarkG2_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkG2 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t =
      (kmDarkA11 ρ k₁ : ℂ) *
          Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)) +
        kmDarkA12 ρ k₁ k₂ *
          Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ) +
            2 * (kmPhi ρ k₁ : ℂ) + 2 * I * (darkTheta ρ k₂ : ℂ)) +
        starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) *
          Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) +
            (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ) - 2 * (kmPhi ρ k₁ : ℂ) +
            2 * I * (darkTheta ρ k₂ : ℂ)) := by rfl

/-- Repaired second-order real Hirota denominator
`f_n^{(2)}(t) = a₁₁ e^{z₁ + z₁*} + a₁₂ e^{z₁ + z₂} + a₁₂* e^{z₁* + z₂}`. -/
noncomputable def kmDarkF2 (ρ k₀ k₁ k₂ n₁ t₁ n₂ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  kmDarkA11 ρ k₁ * Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t)) +
    2 * (kmDarkA12 ρ k₁ k₂ *
      Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ))).re

@[simp] theorem kmDarkF2_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkF2 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t =
      kmDarkA11 ρ k₁ * Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t)) +
        2 * (kmDarkA12 ρ k₁ k₂ *
          Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ))).re := by rfl

/-- Third-order Hirota numerator `g_n^{(3)}(t) = -a₁₁ |a₁₂|² e^{z₁ + z₁* + z₂ + 2 i θ₂}`. -/
noncomputable def kmDarkG3 (ρ k₀ k₁ k₂ n₁ t₁ n₂ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  -(kmDarkA11 ρ k₁ : ℂ) * ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 : ℝ) : ℂ) *
    Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) +
      (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ) + 2 * I * (darkTheta ρ k₂ : ℂ))

@[simp] theorem kmDarkG3_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkG3 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t =
      -(kmDarkA11 ρ k₁ : ℂ) * ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) +
          (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ) + 2 * I * (darkTheta ρ k₂ : ℂ)) := by rfl

/-- Repaired third-order real Hirota denominator
`f_n^{(3)}(t) = a₁₁ |a₁₂|² e^{z₁ + z₁* + z₂}`. -/
noncomputable def kmDarkF3 (ρ k₀ k₁ k₂ n₁ n₂ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  kmDarkA11 ρ k₁ * ‖kmDarkA12 ρ k₁ k₂‖ ^ 2 *
    Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) + kmDarkZ2 ρ k₀ k₂ n₂ n t)

@[simp] theorem kmDarkF3_apply (ρ k₀ k₁ k₂ n₁ n₂ : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkF3 ρ k₀ k₁ k₂ n₁ n₂ n t =
      kmDarkA11 ρ k₁ * ‖kmDarkA12 ρ k₁ k₂‖ ^ 2 *
        Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) + kmDarkZ2 ρ k₀ k₂ n₂ n t) := by
  rfl

/-- Total third-order Hirota numerator `g_n(t) = 1 + ε g^{(1)} + ε² g^{(2)} + ε³ g^{(3)}`. -/
noncomputable def kmDarkG (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  1 + (ε : ℂ) * kmDarkG1 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
    (ε : ℂ) ^ 2 * kmDarkG2 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
    (ε : ℂ) ^ 3 * kmDarkG3 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t

@[simp] theorem kmDarkG_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t =
      1 + (ε : ℂ) * kmDarkG1 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
        (ε : ℂ) ^ 2 * kmDarkG2 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
        (ε : ℂ) ^ 3 * kmDarkG3 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t := by rfl

/-- Total third-order real Hirota denominator `f_n(t) = 1 + ε f^{(1)} + ε² f^{(2)} + ε³ f^{(3)}`.
-/
noncomputable def kmDarkF (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  1 + ε * kmDarkF1 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
    ε ^ 2 * kmDarkF2 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
    ε ^ 3 * kmDarkF3 ρ k₀ k₁ k₂ n₁ n₂ n t

@[simp] theorem kmDarkF_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t =
      1 + ε * kmDarkF1 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
        ε ^ 2 * kmDarkF2 ρ k₀ k₁ k₂ n₁ t₁ n₂ n t +
        ε ^ 3 * kmDarkF3 ρ k₀ k₁ k₂ n₁ n₂ n t := by rfl

/-- Complex-exponential form of the repaired denominator `f_n(t)` matching `kmDarkF`. -/
noncomputable def kmDarkFRaw (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  1 + (ε : ℂ) * (Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) +
        Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)) +
        Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)) +
    (ε : ℂ) ^ 2 * ((kmDarkA11 ρ k₁ : ℂ) *
          Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)) +
        kmDarkA12 ρ k₁ k₂ *
          Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)) +
        starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) *
          Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) +
            (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ))) +
    (ε : ℂ) ^ 3 * ((kmDarkA11 ρ k₁ : ℂ) * ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) +
        (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)))

@[simp] theorem kmDarkFRaw_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t =
      1 + (ε : ℂ) * (Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) +
            Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)) +
            Complex.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)) +
        (ε : ℂ) ^ 2 * ((kmDarkA11 ρ k₁ : ℂ) *
              Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t +
                starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)) +
            kmDarkA12 ρ k₁ k₂ *
              Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ)) +
            starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) *
              Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) +
                (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ))) +
        (ε : ℂ) ^ 3 * ((kmDarkA11 ρ k₁ : ℂ) * ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) +
            (kmDarkZ2 ρ k₀ k₂ n₂ n t : ℂ))) := by rfl

/-- Exact equality `kmDarkFRaw = (kmDarkF : ℂ)` and vanishing imaginary part. -/
theorem kmDarkFRaw_eq_ofReal (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t = (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t : ℂ) ∧
      (kmDarkFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t).im = 0 := by
  set z₁ := kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t
  set z₂ := kmDarkZ2 ρ k₀ k₂ n₂ n t
  set X := k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t
  set θ := kmSigmaI ρ k₀ k₁ * (t - t₁)
  have hz₁_re : z₁.re = X := by
    simp only [z₁, kmDarkZ1_apply, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]
    ring
  have hz₁_im : z₁.im = θ := by
    simp only [z₁, kmDarkZ1_apply, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    ring
  have hz₁_sum : z₁ + starRingEnd ℂ z₁ = ((2 * X : ℝ) : ℂ) := by
    rw [Complex.add_conj, hz₁_re]
  have he₁_sum : Complex.exp z₁ + Complex.exp (starRingEnd ℂ z₁) =
      ((2 * Real.exp X * Real.cos θ : ℝ) : ℂ) := by
    rw [Complex.exp_conj, Complex.add_conj, Complex.exp_re, hz₁_re, hz₁_im]
    push_cast; ring
  have he₁₂_sum : kmDarkA12 ρ k₁ k₂ * Complex.exp (z₁ + (z₂ : ℂ)) +
      starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) * Complex.exp (starRingEnd ℂ z₁ + (z₂ : ℂ)) =
      ((2 * (kmDarkA12 ρ k₁ k₂ * Complex.exp (z₁ + (z₂ : ℂ))).re : ℝ) : ℂ) := by
    have hcj : starRingEnd ℂ (kmDarkA12 ρ k₁ k₂ * Complex.exp (z₁ + (z₂ : ℂ))) =
        starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) * Complex.exp (starRingEnd ℂ z₁ + (z₂ : ℂ)) := by
      rw [map_mul, ← Complex.exp_conj, map_add, conj_ofReal]
    rw [← hcj, Complex.add_conj]
  have hraw : kmDarkFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t = (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t : ℂ) := by
    rw [kmDarkFRaw_apply, kmDarkF_apply, kmDarkF1_apply, kmDarkF2_apply, kmDarkF3_apply]
    have h12 : Complex.exp (z₁ + starRingEnd ℂ z₁) = (Real.exp (2 * X) : ℂ) := by
      rw [hz₁_sum, Complex.ofReal_exp]
    have h123 : Complex.exp (z₁ + starRingEnd ℂ z₁ + (z₂ : ℂ)) = (Real.exp (2 * X + z₂) : ℂ) := by
      rw [Complex.exp_add, h12, ← Complex.ofReal_exp z₂, ← Complex.ofReal_mul, ← Real.exp_add]
    change 1 + (ε : ℂ) * (Complex.exp z₁ + Complex.exp (starRingEnd ℂ z₁) + Complex.exp (z₂ : ℂ)) +
        (ε : ℂ) ^ 2 * ((kmDarkA11 ρ k₁ : ℂ) * Complex.exp (z₁ + starRingEnd ℂ z₁) +
          kmDarkA12 ρ k₁ k₂ * Complex.exp (z₁ + (z₂ : ℂ)) +
          starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) * Complex.exp (starRingEnd ℂ z₁ + (z₂ : ℂ))) +
        (ε : ℂ) ^ 3 * ((kmDarkA11 ρ k₁ : ℂ) * ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (z₁ + starRingEnd ℂ z₁ + (z₂ : ℂ))) = _
    rw [add_assoc ((kmDarkA11 ρ k₁ : ℂ) * _), he₁_sum, h12, h123, he₁₂_sum,
      ← Complex.ofReal_exp z₂]
    dsimp only [X, θ, z₁, z₂]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_ofNat]
  exact ⟨hraw, by rw [hraw, Complex.ofReal_im]⟩

/-- Third-order Hirota interaction solution between a dark soliton and a KM breather. -/
noncomputable def kmDarkSol (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  scalarHirotaAnsatz ρ k₀ (kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε) (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε) n t

@[simp] theorem kmDarkSol_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmDarkSol ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t =
      scalarHirotaAnsatz ρ k₀ (kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε)
        (kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε) n t := by rfl

end Papers.arxiv_2606_05123

end
