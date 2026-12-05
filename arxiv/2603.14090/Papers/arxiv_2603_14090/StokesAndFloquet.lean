module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Akers, Ryan P. Creedon, "Sheets of
   Spectral Data of Stokes Waves in Weakly Nonlinear Models", arXiv:2603.14090,
   https://arxiv.org/abs/2603.14090. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2603_14090.Models

/-!
# Small-Amplitude Stokes Wave Expansion and Flat-State Floquet–Bloch Spectrum

Formalizes Section 2 of Akers and Creedon (`arXiv:2603.14090`):
1. The normalized $L^2(0, 2\pi)$ inner product $\langle f, g \rangle = \frac{1}{2\pi}\int_0^{2\pi}
   \overline{f(x)} g(x)\,dx$, Fourier modes $e^{i k x}$, and their link to `AddCircle (2 * Real.pi)`
   (`fourierCoeffOn`).
2. Section 2.1: the second-order Stokes
   wave expansion $u(x;\varepsilon) = \varepsilon \cos x + \varepsilon^2 D \cos(2x) +
   \mathcal{O}(\varepsilon^3)$ and wave speed $c(\varepsilon) = c_0 + \varepsilon^2 D +
   \mathcal{O}(\varepsilon^3)$ with $D = \frac{1}{2(c_0 - c_p(2))}$, verified at orders
   $\mathcal{O}(\varepsilon)$, $\mathcal{O}(\varepsilon^2)$, and $\mathcal{O}(\varepsilon^3)$.
3. Section 2.2: the flat-state
   Floquet–Bloch eigenvalues $\lambda_0(k, p) = i(\omega(k+p) - c_0(k+p))$ and the
   repeated-eigenvalue resonance condition $m \omega(1) - \omega(k_1+p_0) + \omega(k_2+p_0) = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2603_14090

open Complex MeasureTheory intervalIntegral

/-- Standard Fourier mode $e^{i k x}$ on $\mathbb{R}$. -/
noncomputable def fourierMode (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

theorem fourierMode_def (k : ℤ) :
    fourierMode k = fun (x : ℝ) ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := rfl

@[simp]
theorem fourierMode_apply (k : ℤ) (x : ℝ) :
    fourierMode k x = Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := rfl

theorem fourierMode_zero (x : ℝ) : fourierMode 0 x = 1 := by
  simp [fourierMode]

theorem star_fourierMode (k : ℤ) (x : ℝ) :
    star (fourierMode k x) = fourierMode (-k) x := by
  simp only [fourierMode, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, map_intCast, Int.cast_neg]
  ring_nf

theorem fourierMode_mul (k₁ k₂ : ℤ) (x : ℝ) :
    fourierMode k₁ x * fourierMode k₂ x = fourierMode (k₁ + k₂) x := by
  simp only [fourierMode, ← Complex.exp_add, Int.cast_add]
  ring_nf

theorem fourierMode_hasDerivAt (k : ℤ) (x : ℝ) :
    HasDerivAt (fourierMode k) (Complex.I * (k : ℂ) * fourierMode k x) x := by
  unfold fourierMode
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (k : ℂ))
  convert h1.cexp using 1
  ring

@[simp]
theorem deriv_fourierMode (k : ℤ) (x : ℝ) :
    deriv (fourierMode k) x = Complex.I * (k : ℂ) * fourierMode k x :=
  (fourierMode_hasDerivAt k x).deriv

/-- Normalized $L^2(0, 2\pi)$ inner product (Section 3, Eq. (3.5)):
$\langle f, g \rangle = \frac{1}{2\pi} \int_0^{2\pi} \overline{f(x)} g(x)\,dx$. -/
noncomputable def periodicInner (f g : ℝ → ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ x in (0 : ℝ)..(2 * Real.pi), star (f x) * g x

theorem periodicInner_def (f g : ℝ → ℂ) :
    periodicInner f g =
      (1 / (2 * (Real.pi : ℂ))) * ∫ x in (0 : ℝ)..(2 * Real.pi), star (f x) * g x := rfl

/-- Connection between `periodicInner` against `fourierMode k` and Mathlib's `fourierCoeffOn` on
`(0, 2π)` (hence `fourierCoeff` on `AddCircle (2 * Real.pi)`). -/
theorem periodicInner_fourierMode_eq_fourierCoeffOn (g : ℝ → ℂ) (k : ℤ) :
    periodicInner (fourierMode k) g = fourierCoeffOn Real.two_pi_pos g k := by
  rw [fourierCoeffOn_eq_integral]
  simp only [periodicInner, fourier_coe_apply, fourierMode, RCLike.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, sub_zero]
  congr 1
  refine integral_congr fun x _ ↦ ?_
  congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  simp only [Int.cast_neg]
  field_simp [hpi]

/-- Orthonormality of Fourier modes under `periodicInner`:
$\langle e^{i k_1 x}, e^{i k_2 x} \rangle = \delta_{k_1, k_2}$. -/
theorem periodicInner_fourierMode (k₁ k₂ : ℤ) :
    periodicInner (fourierMode k₁) (fourierMode k₂) = if k₁ = k₂ then 1 else 0 := by
  simp only [periodicInner, star_fourierMode, fourierMode_mul]
  have hint : ∀ x : ℝ, fourierMode (-k₁ + k₂) x =
      Complex.exp ((Complex.I * ((-k₁ + k₂ : ℤ) : ℂ)) * x) := by
    intro x
    simp [fourierMode]
  simp_rw [hint]
  by_cases h : k₁ = k₂
  · subst h
    simp only [neg_add_cancel, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, mul_one, ↓reduceIte,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [Real.pi_ne_zero]
  · have hne : (-k₁ + k₂ : ℤ) ≠ 0 := by omega
    have hkne : Complex.I * ((-k₁ + k₂ : ℤ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hne)
    rw [integral_exp_mul_complex hkne]
    have hexp : Complex.exp (Complex.I * ((-k₁ + k₂ : ℤ) : ℂ) * (2 * Real.pi : ℝ)) = 1 := by
      rw [show Complex.I * ((-k₁ + k₂ : ℤ) : ℂ) * (2 * Real.pi : ℝ) =
        ((-k₁ + k₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-k₁ + k₂)
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero] at hexp ⊢
    rw [hexp]
    simp [h]

@[simp]
theorem periodicInner_fourierMode_self (k : ℤ) :
    periodicInner (fourierMode k) (fourierMode k) = 1 := by
  simp [periodicInner_fourierMode]

theorem periodicInner_fourierMode_of_ne {k₁ k₂ : ℤ} (h : k₁ ≠ k₂) :
    periodicInner (fourierMode k₁) (fourierMode k₂) = 0 := by
  simp [periodicInner_fourierMode, h]

theorem periodicInner_add_right (f g₁ g₂ : ℝ → ℂ)
    (hg₁ : IntervalIntegrable (fun x ↦ star (f x) * g₁ x) volume 0 (2 * Real.pi))
    (hg₂ : IntervalIntegrable (fun x ↦ star (f x) * g₂ x) volume 0 (2 * Real.pi)) :
    periodicInner f (fun x ↦ g₁ x + g₂ x) = periodicInner f g₁ + periodicInner f g₂ := by
  simp only [periodicInner]
  have hmul : (fun x ↦ star (f x) * (g₁ x + g₂ x)) =
      fun x ↦ star (f x) * g₁ x + star (f x) * g₂ x := by
    ext x; ring
  rw [hmul, integral_add hg₁ hg₂]
  ring

theorem periodicInner_smul_right (f g : ℝ → ℂ) (c : ℂ) :
    periodicInner f (fun x ↦ c * g x) = c * periodicInner f g := by
  simp only [periodicInner]
  have hmul : (fun x ↦ star (f x) * (c * g x)) = fun x ↦ c * (star (f x) * g x) := by
    ext x; ring
  rw [hmul, intervalIntegral.integral_const_mul]
  ring

/-! ### Section 2.1: Second-Order Stokes Wave Expansion -/

/-- Second-order Stokes wave coefficient $D = \frac{1}{2(c_0 - c_p(2))}$ (Eq. (2.6)). -/
noncomputable def stokesCoeffD (ω : ℝ → ℝ) : ℝ :=
  1 / (2 * (carrierVel ω - phaseVel ω 2))

theorem stokesCoeffD_def (ω : ℝ → ℝ) :
    stokesCoeffD ω = 1 / (2 * (carrierVel ω - phaseVel ω 2)) := rfl

theorem stokesCoeffD_eq_inv_two_mul_sub (ω : ℝ → ℝ) :
    stokesCoeffD ω = 1 / (2 * ω 1 - ω 2) := by
  simp only [stokesCoeffD, carrierVel_def, phaseVel_apply]
  ring

/-- First-order Stokes profile $u_1(x) = \cos x = \frac{1}{2}(e^{ix} + e^{-ix})$. -/
noncomputable def stokesWave1 (x : ℝ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * (fourierMode 1 x + fourierMode (-1) x)

theorem stokesWave1_eq_cos (x : ℝ) : stokesWave1 x = Complex.cos x := by
  simp only [stokesWave1, fourierMode, Complex.cos]
  push_cast
  ring_nf

/-- Second-order Stokes profile $u_2(x) = D \cos(2x) = \frac{D}{2}(e^{2ix} + e^{-2ix})$
(Eq. (2.6a)). -/
noncomputable def stokesWave2 (ω : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((stokesCoeffD ω / 2 : ℝ) : ℂ) * (fourierMode 2 x + fourierMode (-2) x)

theorem stokesWave2_eq_cos (ω : ℝ → ℝ) (x : ℝ) :
    stokesWave2 ω x = (stokesCoeffD ω : ℂ) * Complex.cos (2 * (x : ℂ)) := by
  simp only [stokesWave2, fourierMode, Complex.cos]
  push_cast
  ring_nf

/-- Second-order Stokes wave speed correction $c_2 = \frac{1}{2(c_0 - c_p(2))} = D$ (Eq. (2.6b)). -/
noncomputable def stokesSpeed2 (ω : ℝ → ℝ) : ℝ :=
  stokesCoeffD ω

@[simp]
theorem stokesSpeed2_eq_stokesCoeffD (ω : ℝ → ℝ) :
    stokesSpeed2 ω = stokesCoeffD ω := rfl

/-- Fourier symbol of the traveling-wave linear operator $-c_0 \partial_x + L$ at wavenumber $k$:
$-i c_0 k + i \omega(k) = i(\omega(k) - c_0 k)$. -/
def twLinearSymbol (ω : ℝ → ℝ) (k : ℤ) : ℂ :=
  Complex.I * ((ω k - carrierVel ω * (k : ℝ) : ℝ) : ℂ)

@[simp]
theorem twLinearSymbol_apply (ω : ℝ → ℝ) (k : ℤ) :
    twLinearSymbol ω k = Complex.I * ((ω k - carrierVel ω * (k : ℝ) : ℝ) : ℂ) := rfl

/-- At $\mathcal{O}(\varepsilon)$, $u_1(x) = \cos x$ lies in the kernel of $-c_0 \partial_x + L$ for
every odd dispersion relation $\omega$. -/
theorem stokes_order1_symbol_null (M : DispersionModel) :
    twLinearSymbol M.ω 1 = 0 ∧ twLinearSymbol M.ω (-1) = 0 := by
  constructor
  · simp [twLinearSymbol, carrierVel_def]
  · simp [twLinearSymbol, carrierVel_def, M.odd]

/-- At $\mathcal{O}(\varepsilon^2)$, $(-c_0 \partial_x + L) u_2 + (u_1^2)_x = 0$ holds mode-by-mode
for every odd dispersion relation with $c_0 \neq c_p(2)$ (deriving $c_1 = 0$ and $u_2$). -/
theorem stokes_order2_mode_balance (M : DispersionModel) (hne : carrierVel M.ω ≠ phaseVel M.ω 2) :
    twLinearSymbol M.ω 2 * ((stokesCoeffD M.ω / 2 : ℝ) : ℂ) + Complex.I / 2 = 0 ∧
    twLinearSymbol M.ω (-2) * ((stokesCoeffD M.ω / 2 : ℝ) : ℂ) - Complex.I / 2 = 0 := by
  have hdiff : M.ω 1 - M.ω 2 / 2 ≠ 0 := by
    simpa [carrierVel_def, phaseVel_apply] using sub_ne_zero.mpr hne
  have h2diff : 2 * M.ω 1 - M.ω 2 ≠ 0 := by
    intro h0; apply hdiff; linarith
  have hD_real : (stokesCoeffD M.ω / 2) * (2 * (2 * M.ω 1 - M.ω 2)) = 1 := by
    rw [stokesCoeffD_eq_inv_two_mul_sub]
    field_simp [h2diff]
  have hD : ((stokesCoeffD M.ω / 2 : ℝ) : ℂ) * (2 * (2 * (M.ω 1 : ℂ) - (M.ω 2 : ℂ))) = 1 := by
    exact_mod_cast hD_real
  constructor
  · simp only [twLinearSymbol, carrierVel_def, Int.cast_ofNat, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination -(Complex.I / 2) * hD
  · simp only [twLinearSymbol, carrierVel_def, Int.cast_neg, Int.cast_ofNat, M.odd,
      Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination (Complex.I / 2) * hD

/-- At $\mathcal{O}(\varepsilon^3)$, Fredholm solvability at modes $k = \pm 1$ for
$-c_0 \partial_x u_3 + L u_3 - c_2 \partial_x u_1 + 2(u_1 u_2)_x = 0$ uniquely fixes
$c_2 = D = \frac{1}{2(c_0 - c_p(2))}$ (Eq. (2.6b)). -/
theorem stokes_order3_solvability_iff (ω : ℝ → ℝ) (c₂ : ℝ) :
    (Complex.I * (c₂ : ℂ) / 2 - Complex.I * (stokesCoeffD ω : ℂ) / 2 = 0 ∧
     -Complex.I * (c₂ : ℂ) / 2 + Complex.I * (stokesCoeffD ω : ℂ) / 2 = 0) ↔
    c₂ = stokesSpeed2 ω := by
  rw [stokesSpeed2_eq_stokesCoeffD]
  constructor
  · rintro ⟨h1, _⟩
    have hsub : Complex.I * ((c₂ - stokesCoeffD ω : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination 2 * h1
    have hre : (c₂ - stokesCoeffD ω : ℝ) = 0 := by
      have := congr_arg Complex.im hsub
      simpa using this
    linarith
  · rintro rfl
    constructor <;> ring

/-! ### Section 2.2: Flat-State Floquet–Bloch Spectrum -/

/-- Flat-state ($\varepsilon = 0$) Floquet–Bloch eigenvalue $\lambda_0(k, p) = i(\omega(k+p) -
c_0(k+p))$ for wavenumber $k \in \mathbb{Z}$ and Floquet exponent $p \in \mathbb{R}$
(Eq. (2.11)). -/
def flatEigenvalue (ω : ℝ → ℝ) (k : ℤ) (p : ℝ) : ℂ :=
  Complex.I * ((ω ((k : ℝ) + p) - carrierVel ω * ((k : ℝ) + p) : ℝ) : ℂ)

theorem flatEigenvalue_def (ω : ℝ → ℝ) :
    flatEigenvalue ω = fun (k : ℤ) (p : ℝ) ↦
      Complex.I * ((ω ((k : ℝ) + p) - carrierVel ω * ((k : ℝ) + p) : ℝ) : ℂ) := rfl

@[simp]
theorem flatEigenvalue_apply (ω : ℝ → ℝ) (k : ℤ) (p : ℝ) :
    flatEigenvalue ω k p =
      Complex.I * ((ω ((k : ℝ) + p) - carrierVel ω * ((k : ℝ) + p) : ℝ) : ℂ) := rfl

theorem flatEigenvalue_re (ω : ℝ → ℝ) (k : ℤ) (p : ℝ) :
    (flatEigenvalue ω k p).re = 0 := by
  simp [flatEigenvalue]

theorem flatEigenvalue_im (ω : ℝ → ℝ) (k : ℤ) (p : ℝ) :
    (flatEigenvalue ω k p).im = ω ((k : ℝ) + p) - carrierVel ω * ((k : ℝ) + p) := by
  simp [flatEigenvalue]

/-- Resonance condition $m \omega(1) - \omega(k_1 + p) + \omega(k_2 + p) = 0$ with $m = k_1 - k_2$
for a flat-state eigenvalue collision (Section 3, Eq. (3.11)). -/
def resonanceCondition (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p : ℝ) : Prop :=
  ((k₁ - k₂ : ℤ) : ℝ) * ω 1 - ω ((k₁ : ℝ) + p) + ω ((k₂ : ℝ) + p) = 0

/-- Equivalence between a flat-state eigenvalue collision $\lambda_0(k_1, p_0) =
\lambda_0(k_2, p_0)$ and the $(|m|+2)$-wave resonance condition (Eq. (3.11)). -/
theorem flatEigenvalue_eq_iff_resonanceCondition (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) :
    flatEigenvalue ω k₁ p₀ = flatEigenvalue ω k₂ p₀ ↔ resonanceCondition ω k₁ k₂ p₀ := by
  simp only [flatEigenvalue, resonanceCondition, carrierVel_def, Int.cast_sub]
  constructor
  · intro h
    have him := congr_arg Complex.im h
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add] at him
    linarith
  · intro h
    congr 1
    exact_mod_cast (show ω ((k₁ : ℝ) + p₀) - ω 1 * ((k₁ : ℝ) + p₀) =
      ω ((k₂ : ℝ) + p₀) - ω 1 * ((k₂ : ℝ) + p₀) by linarith)

end Papers.arxiv_2603_14090
