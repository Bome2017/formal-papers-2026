module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Wu, Tomás Arias, "Vacuum Wannier
   Functions for First-Principles Scattering and Photoemission", arXiv:2603.14105 (v1),
   https://arxiv.org/abs/2603.14105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.LpSpace

/-!
# 1D Canonical Sinc Vacuum Wannier Functions

Formalizes the one-dimensional canonical (un-disentangled) vacuum Wannier function from Wu and Arias
(`arXiv:2603.14105v1`, End Matter):

- `canonicalSincWannier1D`: normalized 1D canonical vacuum Wannier function
  $W_a(x) = a^{-1/2} \mathrm{sinc}(\pi x / a) = \frac{\sqrt{a}}{\pi} \frac{\sin(\pi x / a)}{x}$.
- `canonicalSincWannier1D_eq_fourierIntegral`: representation as the reduced-zone Fourier
  integral $\frac{\sqrt{a}}{2\pi} \int_{-\pi/a}^{\pi/a} e^{i k x}\,dk$.
- `sincPi_translate_orthonormal` & `canonicalSincWannier1D_orthonormal`: $L^2(\mathbb{R})$
  orthonormality of lattice translates $W_a(x - m a)$ via Plancherel's theorem.
- `canonicalSincWannier1D_divergent_second_moment`: non-integrability of $x^2 W_a(x)^2$ on
  $\mathbb{R}$.
- `canonicalSincWannier1D_source_formula_erratum`: formal counterexample for the missing factor of
  $2$ in Eq. `eq:sinc` (`submission.tex:169-172`).
-/

public section

namespace Papers.arxiv_2603_14105

open scoped BigOperators FourierTransform
open MeasureTheory intervalIntegral

section OneDimSinc

private noncomputable def sincPi (x : ℝ) : ℝ :=
  Real.sinc (Real.pi * x)

private lemma sincPi_zero : sincPi 0 = 1 := by
  simp [sincPi]

private lemma sincPi_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    sincPi x = Real.sin (Real.pi * x) / (Real.pi * x) :=
  Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)

/-- Normalized 1D canonical vacuum Wannier function
$W_a(x) = a^{-1/2} \mathrm{sinc}(\pi x / a) = \frac{\sqrt{a}}{\pi} \frac{\sin(\pi x / a)}{x}$
associated with a 1D supercell of lattice constant $a > 0$. -/
noncomputable def canonicalSincWannier1D (a x : ℝ) : ℝ :=
  (1 / Real.sqrt a) * sincPi (x / a)

/-- Definitional unfolding for `canonicalSincWannier1D`. -/
theorem canonicalSincWannier1D_def (a x : ℝ) :
    canonicalSincWannier1D a x = (1 / Real.sqrt a) * Real.sinc (Real.pi * (x / a)) := by
  unfold canonicalSincWannier1D sincPi
  rfl

/-- Value of the 1D canonical vacuum Wannier function at the origin $x = 0$. -/
theorem canonicalSincWannier1D_zero (a : ℝ) :
    canonicalSincWannier1D a 0 = 1 / Real.sqrt a := by
  unfold canonicalSincWannier1D
  simp [sincPi_zero]

/-- Off-origin evaluation $W_a(x) = \frac{\sqrt{a}}{\pi} \frac{\sin(\pi x / a)}{x}$ for
$a > 0$ and $x \neq 0$. -/
theorem canonicalSincWannier1D_of_ne_zero {a x : ℝ} (ha : 0 < a) (hx : x ≠ 0) :
    canonicalSincWannier1D a x = (Real.sqrt a / Real.pi) * (Real.sin (Real.pi * x / a) / x) := by
  unfold canonicalSincWannier1D
  have hxa : x / a ≠ 0 := div_ne_zero hx ha.ne'
  rw [sincPi_of_ne_zero hxa]
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrt : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have harg : Real.pi * (x / a) = Real.pi * x / a := by ring
  rw [harg]
  field_simp [hpi, hrt, ha.ne', hx]
  rw [sq, hsq]

/-- Plane-wave Brillouin-zone integral representation of the 1D canonical vacuum Wannier
function:
$W_a(x) = \frac{\sqrt{a}}{2\pi} \int_{-\pi/a}^{\pi/a} e^{i k x}\,dk$ for $a > 0$. -/
theorem canonicalSincWannier1D_eq_fourierIntegral {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (canonicalSincWannier1D a x : ℂ) =
      (Real.sqrt a / (2 * Real.pi) : ℂ) *
        ∫ k in (-Real.pi / a)..(Real.pi / a), Complex.exp (Complex.I * k * x) := by
  have hint :
      ∫ k in (-Real.pi / a)..(Real.pi / a), Complex.exp (Complex.I * k * x) =
        (2 * Real.pi / a : ℂ) * (sincPi (x / a) : ℂ) := by
    by_cases hx : x = 0
    · subst hx
      simp [sincPi_zero]
      ring
    · have hix : Complex.I * (x : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx)
      have hfn : (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
          fun k : ℝ ↦ Complex.exp ((Complex.I * (x : ℂ)) * (k : ℂ)) := by
        ext k
        ring_nf
      rw [hfn, integral_exp_mul_complex hix]
      have hsin : Complex.exp (Complex.I * (x : ℂ) * ((Real.pi / a : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (x : ℂ) * ((-Real.pi / a : ℝ) : ℂ)) =
          2 * Complex.I * Complex.sin ((Real.pi * x / a : ℝ) : ℂ) := by
        rw [Complex.sin]
        have he1 : Complex.exp (Complex.I * (x : ℂ) * ((Real.pi / a : ℝ) : ℂ)) =
            Complex.exp (((Real.pi * x / a : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring_nf
        have he2 : Complex.exp (Complex.I * (x : ℂ) * ((-Real.pi / a : ℝ) : ℂ)) =
            Complex.exp (-(((Real.pi * x / a : ℝ) : ℂ) * Complex.I)) := by
          push_cast
          ring_nf
        rw [he1, he2]
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hI]
        simp only [Complex.I_sq]
        ring
      have harg : Real.pi * (x / a) = Real.pi * x / a := by ring
      rw [hsin, sincPi_of_ne_zero (div_ne_zero hx ha.ne'), harg]
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hpi, ha', hx', hI]
  rw [hint, canonicalSincWannier1D]
  push_cast
  have hsq : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ha.le
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hrt : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  calc
    (1 / (Real.sqrt a : ℂ)) * (sincPi (x / a) : ℂ)
      = ((Real.sqrt a : ℂ) / (a : ℂ)) * (sincPi (x / a) : ℂ) := by
        congr 1
        rw [← hsq]
        field_simp [hrt]
    _ = ((Real.sqrt a : ℂ) / (2 * (Real.pi : ℂ))) *
          ((2 * (Real.pi : ℂ) / (a : ℂ)) * (sincPi (x / a) : ℂ)) := by
        field_simp [hpi, ha']

/-- Plancherel $L^2(\mathbb{R})$ inner-product identity for Fourier transforms of functions in
$L^1(\mathbb{R}) \cap L^2(\mathbb{R})$:
$\int_{x : \mathbb{R}} \overline{(\mathcal{F} g_1)(x)} (\mathcal{F} g_2)(x)\,dx =
\int_{\xi : \mathbb{R}} \overline{g_1(\xi)} g_2(\xi)\,d\xi$. -/
private lemma integral_star_fourier_mul_fourier {g₁ g₂ : ℝ → ℂ}
    (hg₁_int : Integrable g₁ volume) (hg₁_lp : MemLp g₁ 2 volume)
    (hg₂_int : Integrable g₂ volume) (hg₂_lp : MemLp g₂ 2 volume) :
    ∫ x : ℝ, star ((𝓕 g₁) x) * (𝓕 g₂) x = ∫ ξ : ℝ, star (g₁ ξ) * g₂ ξ := by
  let F₁ : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hg₁_lp.toLp g₁)
  let F₂ : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hg₂_lp.toLp g₂)
  have hF₁_ae : (F₁ : ℝ → ℂ) =ᵐ[volume] 𝓕 g₁ :=
    hg₁_int.coeFn_fourier_toLp hg₁_lp
  have hF₂_ae : (F₂ : ℝ → ℂ) =ᵐ[volume] 𝓕 g₂ :=
    hg₂_int.coeFn_fourier_toLp hg₂_lp
  have hinner_lhs : inner ℂ F₁ F₂ = ∫ x : ℝ, star ((𝓕 g₁) x) * (𝓕 g₂) x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF₁_ae, hF₂_ae] with x hx1 hx2
    simp only [RCLike.inner_apply, Complex.star_def, hx1, hx2, mul_comm]
  have hfour_eq : inner ℂ F₁ F₂ = inner ℂ (hg₁_lp.toLp g₁) (hg₂_lp.toLp g₂) :=
    Lp.inner_fourier_eq (hg₁_lp.toLp g₁) (hg₂_lp.toLp g₂)
  have hinner_rhs : inner ℂ (hg₁_lp.toLp g₁) (hg₂_lp.toLp g₂) =
      ∫ ξ : ℝ, star (g₁ ξ) * g₂ ξ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg₁_lp.coeFn_toLp, hg₂_lp.coeFn_toLp] with ξ hξ1 hξ2
    simp only [RCLike.inner_apply, Complex.star_def, hξ1, hξ2, mul_comm]
  rw [← hinner_lhs, hfour_eq, hinner_rhs]

/-- Frequency-space window function
$\xi \mapsto e^{2\pi i m \xi} \mathbf{1}_{[-1/2, 1/2]}(\xi)$ whose Fourier transform is
$x \mapsto \mathrm{sincPi}(x - m)$. -/
private noncomputable def unitBandChar (m : ℤ) (ξ : ℝ) : ℂ :=
  (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator
    (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) ξ

private lemma integrable_unitBandChar (m : ℤ) : Integrable (unitBandChar m) volume := by
  unfold unitBandChar
  rw [integrable_indicator_iff measurableSet_Icc]
  refine Continuous.integrableOn_Icc ?_
  fun_prop

private lemma memLp_unitBandChar (m : ℤ) : MemLp (unitBandChar m) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (integrable_unitBandChar m).aestronglyMeasurable]
  have hfn : (fun ξ : ℝ ↦ ‖unitBandChar m ξ‖ ^ 2) =
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator
        (fun t : ℝ ↦ ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))‖ ^ 2) := by
    ext ξ
    unfold unitBandChar
    simp only [Set.indicator_apply]
    split_ifs <;> simp
  rw [hfn, integrable_indicator_iff measurableSet_Icc]
  exact Continuous.integrableOn_Icc (by fun_prop)

private lemma fourier_unitBandChar (m : ℤ) (x : ℝ) :
    (𝓕 (unitBandChar m)) x = (sincPi (x - m) : ℂ) := by
  rw [Real.fourier_eq]
  unfold unitBandChar
  have hsmul : (fun v : ℝ ↦ Real.fourierChar (-inner ℝ v x) •
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) v) =
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator
        (fun v : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (x - m) * (v : ℂ))) := by
    ext v
    by_cases hv : v ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
    · simp only [Set.indicator_of_mem hv, Circle.smul_def, Real.fourierChar_apply,
        RCLike.inner_apply, conj_trivial, smul_eq_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · simp only [Set.indicator_of_notMem hv, smul_zero]
  rw [hsmul, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2)]
  by_cases hxm : x - m = 0
  · have hxm' : (x : ℂ) - (m : ℂ) = 0 := by exact_mod_cast hxm
    rw [hxm]
    simp [hxm', sincPi_zero]
    norm_num
  · have hixm : -2 * Real.pi * Complex.I * ((x : ℂ) - (m : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) ?_)
        Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact_mod_cast hxm
    rw [integral_exp_mul_complex hixm, sincPi_of_ne_zero hxm]
    have hsin :
        Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) - (m : ℂ)) * ((1 / 2 : ℝ) : ℂ)) -
          Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) - (m : ℂ)) * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) =
          -2 * Complex.I * Complex.sin ((Real.pi * (x - m) : ℝ) : ℂ) := by
      rw [Complex.sin]
      have he1 :
          Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) - (m : ℂ)) * ((1 / 2 : ℝ) : ℂ)) =
            Complex.exp (-(((Real.pi * (x - m) : ℝ) : ℂ) * Complex.I)) := by
        push_cast
        ring_nf
      have he2 :
          Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) - (m : ℂ)) * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) =
            Complex.exp (((Real.pi * (x - m) : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring_nf
      rw [he1, he2]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
      simp only [Complex.I_sq]
      ring
    rw [hsin]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hxm' : ((x - m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxm
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hpi, hxm', hI]

/-- Integer-shift $L^2(\mathbb{R})$ orthonormality of `Real.sinc (Real.pi * ·)`:
$\int_{y : \mathbb{R}} \mathrm{sinc}(\pi(y - m)) \, \mathrm{sinc}(\pi(y - n))\,dy = \delta_{mn}$. -/
theorem sincPi_translate_orthonormal (m n : ℤ) :
    ∫ y : ℝ, Real.sinc (Real.pi * (y - m)) * Real.sinc (Real.pi * (y - n)) =
      if m = n then 1 else 0 := by
  change ∫ y : ℝ, sincPi (y - m) * sincPi (y - n) = if m = n then 1 else 0
  have hplanch := integral_star_fourier_mul_fourier
    (integrable_unitBandChar m) (memLp_unitBandChar m)
    (integrable_unitBandChar n) (memLp_unitBandChar n)
  have hlhs : ∫ x : ℝ, star ((𝓕 (unitBandChar m)) x) * (𝓕 (unitBandChar n)) x =
      ((∫ y : ℝ, sincPi (y - m) * sincPi (y - n) : ℝ) : ℂ) := by
    have hfun : (fun x : ℝ ↦ star ((𝓕 (unitBandChar m)) x) * (𝓕 (unitBandChar n)) x) =
        fun x : ℝ ↦ ((sincPi (x - m) * sincPi (x - n) : ℝ) : ℂ) := by
      ext x
      rw [fourier_unitBandChar m x, fourier_unitBandChar n x]
      simp
    rw [hfun]
    exact _root_.integral_ofReal (𝕜 := ℂ)
  have hrhs : ∫ ξ : ℝ, star (unitBandChar m ξ) * unitBandChar n ξ =
      if m = n then (1 : ℂ) else 0 := by
    have hprod : (fun ξ : ℝ ↦ star (unitBandChar m ξ) * unitBandChar n ξ) =
        (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator
          (fun ξ : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ((m - n : ℤ) : ℝ) * (ξ : ℂ))) := by
      ext ξ
      unfold unitBandChar
      by_cases hξ : ξ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
      · simp only [Set.indicator_of_mem hξ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_mul, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
      · simp only [Set.indicator_of_notMem hξ, star_zero, zero_mul]
    rw [hprod, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2)]
    by_cases hmn : m = n
    · subst hmn
      simp
      norm_num
    · simp only [hmn, ↓reduceIte]
      have hdiff : ((m - n : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmn)
      have hc : -2 * Real.pi * Complex.I * (((m - n : ℤ) : ℝ) : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) ?_)
          Complex.I_ne_zero) ?_
        · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        · exact Complex.ofReal_ne_zero.mpr hdiff
      rw [integral_exp_mul_complex hc]
      have heq :
          Complex.exp (-2 * Real.pi * Complex.I * (((m - n : ℤ) : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (((m - n : ℤ) : ℝ) : ℂ) *
            ((-(1 / 2 : ℝ) : ℝ) : ℂ)) := by
        have h1 : -2 * Real.pi * Complex.I * (((m - n : ℤ) : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) =
            (-2 * Real.pi * Complex.I * (((m - n : ℤ) : ℝ) : ℂ) *
              ((-(1 / 2 : ℝ) : ℝ) : ℂ)) +
            ((-(m - n) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [heq, sub_self, zero_div]
  rw [hlhs, hrhs] at hplanch
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte] at hplanch ⊢
    exact Complex.ofReal_inj.mp hplanch
  · simp only [hmn, ↓reduceIte] at hplanch ⊢
    exact Complex.ofReal_inj.mp hplanch

/-- $L^2(\mathbb{R})$ orthonormality of 1D canonical vacuum Wannier functions
$W_a(x - m a)$ on a lattice of constant $a > 0$:
$\int_{x : \mathbb{R}} W_a(x - m a) W_a(x - n a)\,dx = \delta_{mn}$. -/
theorem canonicalSincWannier1D_orthonormal {a : ℝ} (ha : 0 < a) (m n : ℤ) :
    ∫ x : ℝ, canonicalSincWannier1D a (x - m * a) * canonicalSincWannier1D a (x - n * a) =
      if m = n then 1 else 0 := by
  have hfn :
      (fun x : ℝ ↦ canonicalSincWannier1D a (x - m * a) * canonicalSincWannier1D a (x - n * a)) =
        fun x : ℝ ↦ (1 / a) * (sincPi (a⁻¹ * x - m) * sincPi (a⁻¹ * x - n)) := by
    ext x
    unfold canonicalSincWannier1D
    have hsq : (1 / Real.sqrt a) * (1 / Real.sqrt a) = 1 / a := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt ha.le]
    have hxm : (x - (m : ℝ) * a) / a = a⁻¹ * x - (m : ℝ) := by
      field_simp [ha.ne']
    have hxn : (x - (n : ℝ) * a) / a = a⁻¹ * x - (n : ℝ) := by
      field_simp [ha.ne']
    rw [hxm, hxn]
    calc
      (1 / Real.sqrt a) * sincPi (a⁻¹ * x - m) *
          ((1 / Real.sqrt a) * sincPi (a⁻¹ * x - n))
        = ((1 / Real.sqrt a) * (1 / Real.sqrt a)) *
            (sincPi (a⁻¹ * x - m) * sincPi (a⁻¹ * x - n)) := by ring
      _ = (1 / a) * (sincPi (a⁻¹ * x - m) * sincPi (a⁻¹ * x - n)) := by rw [hsq]
  rw [hfn, MeasureTheory.integral_const_mul]
  have hchange :
      ∫ x : ℝ, sincPi (a⁻¹ * x - m) * sincPi (a⁻¹ * x - n) =
        |a⁻¹⁻¹| • ∫ y : ℝ, sincPi (y - m) * sincPi (y - n) :=
    Measure.integral_comp_mul_left (fun y : ℝ ↦ sincPi (y - m) * sincPi (y - n)) a⁻¹
  rw [hchange, smul_eq_mul, inv_inv, abs_of_pos ha]
  have horth : ∫ y : ℝ, sincPi (y - m) * sincPi (y - n) = if m = n then 1 else 0 :=
    sincPi_translate_orthonormal m n
  rw [horth]
  split_ifs <;> field_simp [ha.ne']

/-- Divergent second moment of the 1D canonical sinc vacuum Wannier function: for every
$a > 0$, the second-moment integrand $x \mapsto x^2 W_a(x)^2$ is not Lebesgue integrable on
$\mathbb{R}$. -/
theorem canonicalSincWannier1D_divergent_second_moment {a : ℝ} (ha : 0 < a) :
    ¬ Integrable (fun x : ℝ ↦ x ^ 2 * (canonicalSincWannier1D a x) ^ 2) volume := by
  intro hint
  have hae : (fun x : ℝ ↦ x ^ 2 * (canonicalSincWannier1D a x) ^ 2) =ᵐ[volume]
      fun x : ℝ ↦ (a / Real.pi ^ 2) * Real.sin (Real.pi * x / a) ^ 2 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    have hx0 : x ≠ 0 := hx
    rw [canonicalSincWannier1D_of_ne_zero ha hx0]
    have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    calc
      x ^ 2 * ((Real.sqrt a / Real.pi) * (Real.sin (Real.pi * x / a) / x)) ^ 2
        = (Real.sqrt a ^ 2 / Real.pi ^ 2) * Real.sin (Real.pi * x / a) ^ 2 * (x ^ 2 / x ^ 2) := by
          ring
      _ = (a / Real.pi ^ 2) * Real.sin (Real.pi * x / a) ^ 2 * 1 := by
          rw [hsq, div_self (pow_ne_zero 2 hx0)]
      _ = (a / Real.pi ^ 2) * Real.sin (Real.pi * x / a) ^ 2 := mul_one _
  have hint_sin : Integrable (fun x : ℝ ↦ (a / Real.pi ^ 2) * Real.sin (Real.pi * x / a) ^ 2)
      volume :=
    hint.congr hae
  have hint_sq : Integrable (fun x : ℝ ↦ Real.sin (Real.pi * x / a) ^ 2) volume := by
    have hmul := hint_sin.const_mul (Real.pi ^ 2 / a)
    refine hmul.congr (ae_of_all _ fun x ↦ ?_)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [ha.ne', hpi]
  have hperiod : ∀ k : ℕ,
      ∫ x in ((k : ℝ) * a)..(((k + 1 : ℕ) : ℝ) * a), Real.sin (Real.pi * x / a) ^ 2 = a / 2 := by
    intro k
    have hpa : Real.pi / a ≠ 0 := div_ne_zero Real.pi_ne_zero ha.ne'
    have hsub :
        ∫ x in ((k : ℝ) * a)..(((k + 1 : ℕ) : ℝ) * a), Real.sin (Real.pi * x / a) ^ 2 =
          (Real.pi / a)⁻¹ *
            ∫ u in ((Real.pi / a) * ((k : ℝ) * a))..((Real.pi / a) * (((k + 1 : ℕ) : ℝ) * a)),
              Real.sin u ^ 2 := by
      have hfn : (fun x : ℝ ↦ Real.sin (Real.pi * x / a) ^ 2) =
          fun x : ℝ ↦ Real.sin ((Real.pi / a) * x) ^ 2 := by
        ext x
        ring_nf
      rw [hfn]
      exact intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.sin u ^ 2) hpa
    rw [hsub]
    have hl : (Real.pi / a) * ((k : ℝ) * a) = (k : ℝ) * Real.pi := by
      field_simp [ha.ne']
    have hr : (Real.pi / a) * (((k + 1 : ℕ) : ℝ) * a) = ((k : ℝ) + 1) * Real.pi := by
      push_cast
      field_simp [ha.ne']
    rw [hl, hr, integral_sin_sq]
    have hsin1 : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi k
    have hsin2 : Real.sin (((k : ℝ) + 1) * Real.pi) = 0 := by
      have hk1 : ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
      rw [hk1]
      exact Real.sin_nat_mul_pi (k + 1)
    rw [hsin1, hsin2]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, ha.ne']
    ring
  have hsum_n : ∀ n : ℕ,
      ∫ x in (0 : ℝ)..((n : ℝ) * a), Real.sin (Real.pi * x / a) ^ 2 = (n : ℝ) * (a / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_sq.intervalIntegrable (a := 0) (b := (n : ℝ) * a))
        (hint_sq.intervalIntegrable (a := (n : ℝ) * a) (b := ((n + 1 : ℕ) : ℝ) * a))
      rw [← hsplit, ih, hperiod n]
      push_cast
      ring
  have hbound : ∀ n : ℕ, (n : ℝ) * (a / 2) ≤ ∫ x : ℝ, Real.sin (Real.pi * x / a) ^ 2 := by
    intro n
    rw [← hsum_n n, intervalIntegral.integral_of_le (by positivity)]
    exact setIntegral_le_integral hint_sq
      (ae_of_all _ fun x ↦ sq_nonneg (Real.sin (Real.pi * x / a)))
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x : ℝ, Real.sin (Real.pi * x / a) ^ 2) / (a / 2))
  have ha2 : 0 < a / 2 := half_pos ha
  have hlt : ∫ x : ℝ, Real.sin (Real.pi * x / a) ^ 2 < (N : ℝ) * (a / 2) :=
    (div_lt_iff₀ ha2).mp hN
  linarith [hbound N]

/-- Genuine-carrier counterexample showing the source discrepancy in Eq. `eq:sinc`
(`submission.tex:169-172`, `arXiv:2603.14105v1`): the displayed right-hand side
$W_{\mathrm{src}}(x) = \sqrt{a / (2\pi)} \frac{\sin(\pi x / a)}{x}$ equals $\sqrt{\pi / 2}\,W_a(x)$,
so for every $a > 0$ its $L^2(\mathbb{R})$ norm squared is $\pi / 2 \ne 1$, and it fails both unit
normalization and equality with $\sqrt{a / (2\pi)} \int_{-\pi/a}^{\pi/a} e^{i k x}\,dk$ (whose
value at $x = 0$ is $\sqrt{2\pi / a} \ne \sqrt{\pi / (2a)}$). -/
theorem canonicalSincWannier1D_source_formula_erratum {a : ℝ} (ha : 0 < a) :
    let wSrc : ℝ → ℝ := fun x ↦
      if x = 0 then Real.sqrt (Real.pi / (2 * a))
      else Real.sqrt (a / (2 * Real.pi)) * (Real.sin (Real.pi * x / a) / x)
    (∀ x : ℝ, wSrc x = Real.sqrt (Real.pi / 2) * canonicalSincWannier1D a x) ∧
      (∫ x : ℝ, wSrc x * wSrc x = Real.pi / 2 ∧
        ∫ x : ℝ, wSrc x * wSrc x ≠ 1) ∧
      (((Real.sqrt (a / (2 * Real.pi)) : ℂ) *
          ∫ k in (-Real.pi / a)..(Real.pi / a), Complex.exp (Complex.I * k * (0 : ℝ))) ≠
        (wSrc 0 : ℂ)) := by
  intro wSrc
  have hpi : 0 < Real.pi := Real.pi_pos
  have hEq : ∀ x : ℝ, wSrc x = Real.sqrt (Real.pi / 2) * canonicalSincWannier1D a x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp only [wSrc, ↓reduceIte, canonicalSincWannier1D_zero]
      rw [mul_one_div, ← Real.sqrt_div (by positivity)]
      congr 1
      field_simp [ha.ne']
    · simp only [wSrc, hx, ↓reduceIte]
      rw [canonicalSincWannier1D_of_ne_zero ha hx]
      have hrt : Real.sqrt (Real.pi / 2) * (Real.sqrt a / Real.pi) =
          Real.sqrt (a / (2 * Real.pi)) := by
        have h1 : Real.sqrt (Real.pi / 2) * Real.sqrt a = Real.sqrt (Real.pi / 2 * a) := by
          rw [← Real.sqrt_mul (by positivity)]
        have h2 : Real.sqrt (Real.pi ^ 2) = Real.pi := Real.sqrt_sq hpi.le
        rw [mul_div_assoc', h1, ← h2, ← Real.sqrt_div (by positivity)]
        congr 1
        rw [h2]
        field_simp [hpi.ne']
      calc
        Real.sqrt (a / (2 * Real.pi)) * (Real.sin (Real.pi * x / a) / x)
          = (Real.sqrt (Real.pi / 2) * (Real.sqrt a / Real.pi)) *
              (Real.sin (Real.pi * x / a) / x) := by rw [hrt]
        _ = Real.sqrt (Real.pi / 2) *
              ((Real.sqrt a / Real.pi) * (Real.sin (Real.pi * x / a) / x)) := by ring
  have hfn : (fun x : ℝ ↦ wSrc x * wSrc x) =
      fun x : ℝ ↦ (Real.pi / 2) * (canonicalSincWannier1D a x * canonicalSincWannier1D a x) := by
    ext x
    rw [hEq x]
    have hsq : Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2) = Real.pi / 2 :=
      Real.mul_self_sqrt (by positivity)
    calc
      Real.sqrt (Real.pi / 2) * canonicalSincWannier1D a x *
          (Real.sqrt (Real.pi / 2) * canonicalSincWannier1D a x)
        = (Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2)) *
            (canonicalSincWannier1D a x * canonicalSincWannier1D a x) := by ring
      _ = (Real.pi / 2) * (canonicalSincWannier1D a x * canonicalSincWannier1D a x) := by
          rw [hsq]
  have hnorm : ∫ x : ℝ, wSrc x * wSrc x = Real.pi / 2 := by
    rw [hfn, MeasureTheory.integral_const_mul]
    have h1 : ∫ x : ℝ, canonicalSincWannier1D a x * canonicalSincWannier1D a x = 1 := by
      simpa using canonicalSincWannier1D_orthonormal ha 0 0
    rw [h1, mul_one]
  have hne1 : Real.pi / 2 ≠ 1 := by linarith [Real.pi_gt_three]
  refine ⟨hEq, ⟨hnorm, by rw [hnorm]; exact hne1⟩, ?_⟩
  have hint0 :
      ((Real.sqrt (a / (2 * Real.pi)) : ℂ) *
          ∫ k in (-Real.pi / a)..(Real.pi / a), Complex.exp (Complex.I * k * (0 : ℝ))) =
        (Real.sqrt (2 * Real.pi / a) : ℂ) := by
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one]
    have hrt : Real.sqrt (a / (2 * Real.pi)) * (Real.pi / a - (-Real.pi / a)) =
        Real.sqrt (2 * Real.pi / a) := by
      have hdiff : Real.pi / a - (-Real.pi / a) = Real.sqrt ((2 * Real.pi / a) ^ 2) := by
        rw [Real.sqrt_sq (by positivity)]
        ring
      rw [hdiff, ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [ha.ne', hpi.ne']
    exact_mod_cast hrt
  rw [hint0]
  intro heq0
  have hreal : Real.sqrt (2 * Real.pi / a) = wSrc 0 := Complex.ofReal_injective heq0
  simp only [wSrc, ↓reduceIte] at hreal
  have hsq_eq : Real.sqrt (2 * Real.pi / a) ^ 2 = Real.sqrt (Real.pi / (2 * a)) ^ 2 := by
    rw [hreal]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq_eq
  have hpi0 : Real.pi / a = 0 := by
    have : (2 * Real.pi / a) - Real.pi / (2 * a) = 0 := sub_eq_zero.mpr hsq_eq
    linarith [show (2 * Real.pi / a) - Real.pi / (2 * a) = (3 / 2) * (Real.pi / a) by ring]
  exact (div_pos hpi ha).ne' hpi0

end OneDimSinc

end Papers.arxiv_2603_14105
