module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, Bum Jun
   Kim, "Radial Müntz-Szász Networks: Neural Architectures with Learnable Power Bases for
   Multidimensional Singularities", arXiv:2602.08419 (v2), https://arxiv.org/abs/2602.08419v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2602_08419.LogPrimitive
public import Papers.arxiv_2602_08419.PuncturedCubePoisson

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2602_08419.RadialCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# RMN Architectural Variants, Crack-Tip Basis, and Multi-Center RMN-MC

This module formalizes the angular and multi-center architectural extensions of Radial
Müntz-Szász Networks (RMN-Angular, RMN-Crack, RMN-MC), their parameter counts, closed-form
derivatives, and exact representation properties from N'guessan and Kim, *Radial Müntz-Szász
Networks: Neural Architectures with Learnable Power Bases for Multidimensional Singularities*
(`arXiv:2602.08419v2`). It publicly re-exports `Papers.arxiv_2602_08419.PuncturedCubePoisson`.

## Main declarations

* **Mode counting**: `Papers.arxiv_2602_08419.fourier2DTotalModes`,
  `Papers.arxiv_2602_08419.fourier2DAngularModes`,
  `Papers.arxiv_2602_08419.spherical3DTotalModes`,
  `Papers.arxiv_2602_08419.spherical3DTotalModes_eq`,
  `Papers.arxiv_2602_08419.spherical3DAngularModes`,
  `Papers.arxiv_2602_08419.spherical3DAngularModes_eq_sum`,
  `Papers.arxiv_2602_08419.spherical3DAngularModes_two`.
* **RMN-Angular (3D and 2D)**: `Papers.arxiv_2602_08419.unitSphereTesseral`,
  `Papers.arxiv_2602_08419.unitSphereTesseral_one_zero_unitVec`,
  `Papers.arxiv_2602_08419.RMNAngular3DParams`,
  `Papers.arxiv_2602_08419.RMNAngular3DParams.paramCount`,
  `Papers.arxiv_2602_08419.RMNAngular3DParams.eval`,
  `Papers.arxiv_2602_08419.exists_rmnAngular3D_dipole`,
  `Papers.arxiv_2602_08419.RMNAngular2DParams`,
  `Papers.arxiv_2602_08419.RMNAngular2DComplexParams`,
  `Papers.arxiv_2602_08419.rmnAngular2D_complex_real_equiv`.
* **Half-integer crack-tip basis (RMN-Crack)**: `Papers.arxiv_2602_08419.polarAngle2D`,
  `Papers.arxiv_2602_08419.polar_coords_2d`, `Papers.arxiv_2602_08419.RMNCrackParams`,
  `Papers.arxiv_2602_08419.exists_rmnCrack_modeI`,
  `Papers.arxiv_2602_08419.not_exists_int_fourier_eq_half_int_cos`,
  `Papers.arxiv_2602_08419.not_exists_int_fourier_eq_half_int_cos_Ioo`,
  `Papers.arxiv_2602_08419.not_exists_int_fourier_eq_half_int_sin`,
  `Papers.arxiv_2602_08419.not_exists_int_fourier_eq_half_int_sin_Ioo`.
* **Multi-center RMN-MC**: `Papers.arxiv_2602_08419.RMNMCParams`,
  `Papers.arxiv_2602_08419.RMNMCSharedParams`,
  `Papers.arxiv_2602_08419.RMNMCParams.gradient_eval`,
  `Papers.arxiv_2602_08419.RMNMCParams.laplacian_eval`,
  `Papers.arxiv_2602_08419.RMNMCSharedParams.gradient_eval`,
  `Papers.arxiv_2602_08419.RMNMCSharedParams.laplacian_eval`,
  `Papers.arxiv_2602_08419.RMNMCParams.exists_multi_source_log`,
  `Papers.arxiv_2602_08419.RMNMCParams.exists_multi_coulomb`,
  `Papers.arxiv_2602_08419.RMNMCParams.overparameterize`.

## Source correspondence

* Section 3.4 (`subsec:spherical_harmonics`, Eq. (11)) & Section 4.4 Table 3 (`tab:param_counts`):
  `fourier2DTotalModes`, `fourier2DAngularModes`, `spherical3DTotalModes`,
  `spherical3DTotalModes_eq`, `spherical3DAngularModes`, `spherical3DAngularModes_eq_sum`,
  `spherical3DAngularModes_two`.
* Section 4.5 (`subsec:rmn_angular`, Definition 25, Eq. (30)) & Section 5.2 (Eq. (42)):
  `unitSphereTesseral`, `unitSphereTesseral_one_zero_unitVec`, `RMNAngular3DParams`,
  `RMNAngular3DParams.paramCount`, `RMNAngular3DParams.paramCount_default`,
  `RMNAngular3DParams.eval`, `exists_rmnAngular3D_dipole`, `RMNAngular2DParams`,
  `RMNAngular2DComplexParams`, `rmnAngular2D_complex_real_equiv`.
* Section 4.5.1 (`subsubsec:half_integer`, Definition 26, Eqs. (31)–(32)) & Section 5.2 (Eq. (38)):
  `polarAngle2D`, `polar_coords_2d`, `RMNCrackParams`, `RMNCrackParams.paramCount`,
  `RMNCrackParams.paramCount_default`, `RMNCrackParams.eval`, `exists_rmnCrack_modeI`,
  `not_exists_int_fourier_eq_half_int_cos`, `not_exists_int_fourier_eq_half_int_cos_Ioo`,
  `not_exists_int_fourier_eq_half_int_sin`, `not_exists_int_fourier_eq_half_int_sin_Ioo`.
* Section 4.6 (`subsec:rmn_multicenter`, Definition 27, Eq. (33)) & Section 5.2 (Eqs. (39)–(40)):
  `RMNMCParams`, `RMNMCParams.paramCount`, `RMNMCParams.eval`, `RMNMCParams.hasGradientAt_eval`,
  `RMNMCParams.gradient_eval`, `RMNMCParams.laplacian_eval`, `RMNMCParams.exists_multi_source_log`,
  `RMNMCParams.exists_multi_coulomb`, `RMNMCParams.overparameterize`.
* Appendix D.2 (Eqs. (64)–(65), Table 9):
  `RMNMCSharedParams`, `RMNMCSharedParams.paramCountFixedCenters`,
  `RMNMCSharedParams.paramCountLearnableCenters`, `RMNMCSharedParams.gradient_eval`,
  `RMNMCSharedParams.laplacian_eval`, `coulomb3DPINNBenchmarkParams`.

## Formalization notes

- Table 3 (`rmn_jmlr.tex:916-919`): reported RMN-MC counts `41, 47, 61, 70` are unattainable for
  any $K \in \mathbb{N}$ under $Jd + JK + J(K+1) + 1$; see `rmnMC_paramCount_ne_table3`.
- Section 4.5 (`rmn_jmlr.tex:999`): for $L^2(S^2)$-orthonormal real spherical harmonics,
  $r^{-2} Y_1^0(\hat{x}) = \sqrt{3/(4\pi)}\, z/r^3 \neq z/r^3$; see
  `unitSphereTesseral_dipole_ne_unnormalized`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_08419

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### 1. Spherical Harmonic and Fourier Mode Counting -/

section ModeCounting

/-- Total number of 2D Fourier angular modes in the symmetric truncation
$-M_{\max}, \dots, M_{\max}$, equal to $2 M_{\max} + 1$. -/
def fourier2DTotalModes (M_max : ℕ) : ℕ := 2 * M_max + 1

/-- Definitional expansion of `fourier2DTotalModes`. -/
theorem fourier2DTotalModes_def (M_max : ℕ) :
    fourier2DTotalModes M_max = 2 * M_max + 1 := rfl

/-- Number of non-constant 2D Fourier angular modes $m = \pm 1, \dots, \pm M_{\max}$
(excluding the purely radial $m = 0$ mode), equal to $2 M_{\max}$. -/
def fourier2DAngularModes (M_max : ℕ) : ℕ := 2 * M_max

/-- Definitional expansion of `fourier2DAngularModes`. -/
theorem fourier2DAngularModes_def (M_max : ℕ) :
    fourier2DAngularModes M_max = 2 * M_max := rfl

/-- Adding the constant $m = 0$ mode to the non-constant 2D Fourier modes gives all
$2 M_{\max} + 1$ modes. -/
theorem fourier2DAngularModes_add_one (M_max : ℕ) :
    fourier2DAngularModes M_max + 1 = fourier2DTotalModes M_max := rfl

/-- At the default 2D cutoff $M_{\max} = 4$, there are $8$ non-constant angular modes. -/
theorem fourier2DAngularModes_four : fourier2DAngularModes 4 = 8 := rfl

/-- Total number of 3D spherical harmonic modes up to degree $L_{\max}$:
$\sum_{\ell = 0}^{L_{\max}} (2\ell + 1)$. -/
def spherical3DTotalModes (L_max : ℕ) : ℕ :=
  ∑ l ∈ Finset.range (L_max + 1), (2 * l + 1)

/-- Definitional expansion of `spherical3DTotalModes`. -/
theorem spherical3DTotalModes_def (L_max : ℕ) :
    spherical3DTotalModes L_max = ∑ l ∈ Finset.range (L_max + 1), (2 * l + 1) := rfl

/-- Closed-form total 3D spherical harmonic mode count:
$\sum_{\ell = 0}^{L_{\max}} (2\ell + 1) = (L_{\max} + 1)^2$. -/
theorem spherical3DTotalModes_eq (L_max : ℕ) :
    spherical3DTotalModes L_max = (L_max + 1) ^ 2 :=
  SphericalHarmonic.sum_two_mul_add_one_eq_sq L_max

/-- Number of non-constant 3D spherical harmonic modes ($1 \le \ell \le L_{\max}$, excluding the
constant $\ell = 0$ mode): $(L_{\max} + 1)^2 - 1$. -/
def spherical3DAngularModes (L_max : ℕ) : ℕ := (L_max + 1) ^ 2 - 1

/-- Definitional expansion of `spherical3DAngularModes`. -/
theorem spherical3DAngularModes_def (L_max : ℕ) :
    spherical3DAngularModes L_max = (L_max + 1) ^ 2 - 1 := rfl

/-- Non-constant 3D spherical harmonic mode count as the degree sum over
$1 \le \ell \le L_{\max}$. -/
theorem spherical3DAngularModes_eq_sum (L_max : ℕ) :
    spherical3DAngularModes L_max = ∑ l ∈ Finset.Icc 1 L_max, (2 * l + 1) := by
  have hrange : Finset.range (L_max + 1) = insert 0 (Finset.Icc 1 L_max) := by
    ext l
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotMem : (0 : ℕ) ∉ Finset.Icc 1 L_max := by simp
  have htot := spherical3DTotalModes_eq L_max
  rw [spherical3DTotalModes_def, hrange, Finset.sum_insert hnotMem] at htot
  rw [spherical3DAngularModes_def]
  omega

/-- Non-constant 3D spherical harmonic mode count indexed by `l : Fin L_max` (representing
degrees $\ell = l + 1 \in \{1, \dots, L_{\max}\}$). -/
theorem spherical3DAngularModes_eq_fin_sum (L_max : ℕ) :
    spherical3DAngularModes L_max = ∑ l : Fin L_max, (2 * (l.1 + 1) + 1) := by
  rw [spherical3DAngularModes_eq_sum]
  refine (Finset.sum_bij (fun (l : Fin L_max) _ ↦ l.1 + 1) ?_ ?_ ?_ ?_).symm
  · intro l _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro l₁ _ l₂ _ h
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hk.1⟩
  · intro l _
    rfl

/-- At the default 3D degree cutoff $L_{\max} = 2$, there are $8$ non-constant angular modes. -/
theorem spherical3DAngularModes_two : spherical3DAngularModes 2 = 8 := rfl

end ModeCounting

/-! ### 2. Planar Polar Coordinates and Half-Integer Trigonometric Non-Representability -/

section PolarAndHalfInteger

/-- Polar angle $\theta = \mathrm{atan2}(x_1, x_0) \in (-\pi, \pi]$ of a planar vector
$x \in \mathbb{R}^2$. -/
def polarAngle2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)

/-- Definitional expansion of `polarAngle2D`. -/
theorem polarAngle2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    polarAngle2D x = Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) := rfl

private lemma norm_toComplex_finTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(x 0 : ℂ) + (x 1 : ℂ) * Complex.I‖ = ‖x‖ := by
  have hsq : ‖(x 0 : ℂ) + (x 1 : ℂ) * Complex.I‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Polar coordinate representation for any nonzero planar vector
$x \in \mathbb{R}^2 \setminus \{0\}$: $x_0 = \|x\| \cos\theta$ and $x_1 = \|x\| \sin\theta$
where $\theta = \mathrm{polarAngle2D}(x)$. -/
theorem polar_coords_2d {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    x 0 = ‖x‖ * Real.cos (polarAngle2D x) ∧ x 1 = ‖x‖ * Real.sin (polarAngle2D x) := by
  let z : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  have hnorm : ‖z‖ = ‖x‖ := norm_toComplex_finTwo x
  have hnorm_ne : ‖z‖ ≠ 0 := by rw [hnorm]; exact norm_ne_zero_iff.mpr hx
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hnorm_ne
  have hz_re : z.re = x 0 := by simp [z]
  have hz_im : z.im = x 1 := by simp [z]
  refine ⟨?_, ?_⟩
  · rw [polarAngle2D_def]
    change x 0 = ‖x‖ * Real.cos (Complex.arg z)
    rw [← hnorm, Complex.cos_arg hz_ne, mul_div_cancel₀ _ hnorm_ne, hz_re]
  · rw [polarAngle2D_def]
    change x 1 = ‖x‖ * Real.sin (Complex.arg z)
    rw [← hnorm, Complex.sin_arg, mul_div_cancel₀ _ hnorm_ne, hz_im]

/-- On the open interval $(-\pi, \pi)$, `polarAngle2D` recovers the parameter $\theta$ along the
unit circle parametrization `SphericalHarmonic.circleParam θ`. -/
theorem polarAngle2D_circleParam {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    polarAngle2D (SphericalHarmonic.circleParam θ) = θ := by
  rw [polarAngle2D_def, SphericalHarmonic.circleParam_zero, SphericalHarmonic.circleParam_one]
  simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
    Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩

/-- Finite real trigonometric polynomial with integer frequencies $m \in S \subset \mathbb{Z}$:
$$\sum_{m \in S} \left(a_m \cos(m\theta) + b_m \sin(m\theta)\right).$$ -/
def trigPoly (S : Finset ℤ) (a b : ℤ → ℝ) (θ : ℝ) : ℝ :=
  ∑ m ∈ S, (a m * Real.cos ((m : ℝ) * θ) + b m * Real.sin ((m : ℝ) * θ))

/-- Definitional expansion of `trigPoly`. -/
theorem trigPoly_def (S : Finset ℤ) (a b : ℤ → ℝ) (θ : ℝ) :
    trigPoly S a b θ =
      ∑ m ∈ S, (a m * Real.cos ((m : ℝ) * θ) + b m * Real.sin ((m : ℝ) * θ)) := rfl

private lemma cos_add_int_mul_two_pi (m : ℤ) (θ : ℝ) :
    Real.cos ((m : ℝ) * (θ + 2 * Real.pi)) = Real.cos ((m : ℝ) * θ) := by
  have h : (m : ℝ) * (θ + 2 * Real.pi) = (m : ℝ) * θ + (m : ℝ) * (2 * Real.pi) := by ring
  rw [h]
  exact (Real.cos_periodic.int_mul m) ((m : ℝ) * θ)

private lemma sin_add_int_mul_two_pi (m : ℤ) (θ : ℝ) :
    Real.sin ((m : ℝ) * (θ + 2 * Real.pi)) = Real.sin ((m : ℝ) * θ) := by
  have h : (m : ℝ) * (θ + 2 * Real.pi) = (m : ℝ) * θ + (m : ℝ) * (2 * Real.pi) := by ring
  rw [h]
  exact (Real.sin_periodic.int_mul m) ((m : ℝ) * θ)

/-- Every integer-frequency trigonometric polynomial is $2\pi$-periodic on $\mathbb{R}$. -/
theorem trigPoly_periodic (S : Finset ℤ) (a b : ℤ → ℝ) (θ : ℝ) :
    trigPoly S a b (θ + 2 * Real.pi) = trigPoly S a b θ := by
  simp only [trigPoly_def, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- Every integer-frequency trigonometric polynomial is continuous on $\mathbb{R}$. -/
theorem continuous_trigPoly (S : Finset ℤ) (a b : ℤ → ℝ) :
    Continuous (trigPoly S a b) := by
  have hfun : trigPoly S a b = fun θ ↦
      ∑ m ∈ S, (a m * Real.cos ((m : ℝ) * θ) + b m * Real.sin ((m : ℝ) * θ)) :=
    funext (trigPoly_def S a b)
  rw [hfun]
  fun_prop

/-- Exact derivative of an integer-frequency trigonometric polynomial on $\mathbb{R}$. -/
theorem hasDerivAt_trigPoly (S : Finset ℤ) (a b : ℤ → ℝ) (θ : ℝ) :
    HasDerivAt (trigPoly S a b)
      (trigPoly S (fun m ↦ (m : ℝ) * b m) (fun m ↦ -(m : ℝ) * a m) θ) θ := by
  have hfun : trigPoly S a b = fun t ↦
      ∑ m ∈ S, (a m * Real.cos ((m : ℝ) * t) + b m * Real.sin ((m : ℝ) * t)) :=
    funext (trigPoly_def S a b)
  rw [hfun, trigPoly_def]
  have hsum := HasDerivAt.fun_sum fun m (_ : m ∈ S) ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
    have hcos := (Real.hasDerivAt_cos ((m : ℝ) * θ)).comp θ hlin
    have hsin := (Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ hlin
    exact (hcos.const_mul (a m)).add (hsin.const_mul (b m))
  refine hsum.congr_deriv ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- The derivative `deriv (trigPoly S a b)` is again an integer-frequency trigonometric
polynomial. -/
theorem deriv_trigPoly (S : Finset ℤ) (a b : ℤ → ℝ) :
    deriv (trigPoly S a b) = trigPoly S (fun m ↦ (m : ℝ) * b m) (fun m ↦ -(m : ℝ) * a m) :=
  funext fun θ ↦ (hasDerivAt_trigPoly S a b θ).deriv

private lemma half_int_pi_mul_eq (n : ℕ) :
    ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2 = (n : ℝ) * Real.pi + Real.pi / 2 := by
  push_cast
  ring

private lemma sin_half_int_pi (n : ℕ) :
    Real.sin (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) = (-1 : ℝ) ^ n := by
  rw [half_int_pi_mul_eq, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_nat_mul_pi]
  ring

private lemma sin_half_int_neg_pi (n : ℕ) :
    Real.sin (((2 * n + 1 : ℕ) : ℝ) * (-Real.pi) / 2) = -((-1 : ℝ) ^ n) := by
  rw [show ((2 * n + 1 : ℕ) : ℝ) * (-Real.pi) / 2 =
    -(((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) by ring, Real.sin_neg, sin_half_int_pi]

private lemma eq_at_pi_and_neg_pi_of_eqOn_Ioo {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, f θ = g θ) :
    f Real.pi = g Real.pi ∧ f (-Real.pi) = g (-Real.pi) := by
  have hcl : Set.Icc (-Real.pi) Real.pi ⊆ closure (Set.Ioo (-Real.pi) Real.pi) := by
    rw [closure_Ioo (by linarith [Real.pi_pos])]
  have hon : Set.EqOn f g (Set.Icc (-Real.pi) Real.pi) :=
    Set.EqOn.of_subset_closure heq hf.continuousOn hg.continuousOn Set.Ioo_subset_Icc_self hcl
  exact ⟨hon ⟨by linarith [Real.pi_pos], le_rfl⟩, hon ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩

/-- No finite integer-frequency trigonometric polynomial can equal the half-integer sine mode
$\sin((2n + 1)\theta / 2)$ on $(-\pi, \pi)$. -/
theorem not_exists_trigPoly_eq_half_int_sin_Ioo (n : ℕ) :
    ¬ ∃ (S : Finset ℤ) (a b : ℤ → ℝ),
      ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        trigPoly S a b θ = Real.sin (((2 * n + 1 : ℕ) : ℝ) * θ / 2) := by
  rintro ⟨S, a, b, heq⟩
  let g : ℝ → ℝ := fun θ ↦ Real.sin (((2 * n + 1 : ℕ) : ℝ) * θ / 2)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  obtain ⟨hpi, hnpi⟩ := eq_at_pi_and_neg_pi_of_eqOn_Ioo (continuous_trigPoly S a b) hg_cont heq
  have hper : trigPoly S a b Real.pi = trigPoly S a b (-Real.pi) := by
    have h := trigPoly_periodic S a b (-Real.pi)
    rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  have hcontra : g Real.pi = g (-Real.pi) := hpi.symm.trans (hper.trans hnpi)
  dsimp only [g] at hcontra
  rw [sin_half_int_pi, sin_half_int_neg_pi] at hcontra
  have h2 : (2 : ℝ) * (-1 : ℝ) ^ n = 0 := by linear_combination hcontra
  exact pow_ne_zero n (by norm_num) ((mul_eq_zero.mp h2).resolve_left (by norm_num))

/-- No finite integer-frequency trigonometric polynomial can equal the half-integer cosine mode
$\cos((2n + 1)\theta / 2)$ on $(-\pi, \pi)$. -/
theorem not_exists_trigPoly_eq_half_int_cos_Ioo (n : ℕ) :
    ¬ ∃ (S : Finset ℤ) (a b : ℤ → ℝ),
      ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        trigPoly S a b θ = Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ / 2) := by
  rintro ⟨S, a, b, heq⟩
  let g : ℝ → ℝ := fun θ ↦ Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ / 2)
  let c : ℝ := ((2 * n + 1 : ℕ) : ℝ) / 2
  have hg_deriv : ∀ θ : ℝ, HasDerivAt g (-c * Real.sin (((2 * n + 1 : ℕ) : ℝ) * θ / 2)) θ := by
    intro θ
    have hlin : HasDerivAt (fun t : ℝ ↦ ((2 * n + 1 : ℕ) : ℝ) * t / 2) c θ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ((2 * n + 1 : ℕ) : ℝ) * t)
          (((2 * n + 1 : ℕ) : ℝ) * 1) θ :=
        (hasDerivAt_id θ).const_mul ((2 * n + 1 : ℕ) : ℝ)
      rw [mul_one] at h1
      exact h1.div_const 2
    have hcomp := (Real.hasDerivAt_cos (((2 * n + 1 : ℕ) : ℝ) * θ / 2)).comp θ hlin
    exact hcomp.congr_deriv (by ring)
  have hderiv_eq : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
      deriv (trigPoly S a b) θ = -c * Real.sin (((2 * n + 1 : ℕ) : ℝ) * θ / 2) := by
    intro θ hθ
    have hev : trigPoly S a b =ᶠ[nhds θ] g := by
      filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
      exact heq t ht
    rw [hev.deriv_eq, (hg_deriv θ).deriv]
  rw [deriv_trigPoly] at hderiv_eq
  let g' : ℝ → ℝ := fun θ ↦ -c * Real.sin (((2 * n + 1 : ℕ) : ℝ) * θ / 2)
  have hg'_cont : Continuous g' := by dsimp only [g']; fun_prop
  obtain ⟨hpi, hnpi⟩ :=
    eq_at_pi_and_neg_pi_of_eqOn_Ioo (continuous_trigPoly S _ _) hg'_cont hderiv_eq
  have hper : trigPoly S (fun m ↦ (m : ℝ) * b m) (fun m ↦ -(m : ℝ) * a m) Real.pi =
      trigPoly S (fun m ↦ (m : ℝ) * b m) (fun m ↦ -(m : ℝ) * a m) (-Real.pi) := by
    have h := trigPoly_periodic S (fun m ↦ (m : ℝ) * b m) (fun m ↦ -(m : ℝ) * a m) (-Real.pi)
    rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  have hcontra : g' Real.pi = g' (-Real.pi) := hpi.symm.trans (hper.trans hnpi)
  dsimp only [g', c] at hcontra
  rw [sin_half_int_pi, sin_half_int_neg_pi] at hcontra
  have hc_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) / 2 := by positivity
  have hpow_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hprod : (((2 * n + 1 : ℕ) : ℝ) / 2) * (-1 : ℝ) ^ n = 0 := by linarith
  exact (mul_eq_zero.mp hprod).elim hc_pos.ne' hpow_ne

/-- Standard $M$-harmonic real integer Fourier expansion
$a_0 + \sum_{m=1}^M (a_m \cos(m\theta) + b_m \sin(m\theta))$. -/
def intFourierSum (M : ℕ) (a₀ : ℝ) (a b : Fin M → ℝ) (θ : ℝ) : ℝ :=
  a₀ + ∑ m : Fin M,
    (a m * Real.cos (((m.1 + 1 : ℕ) : ℝ) * θ) + b m * Real.sin (((m.1 + 1 : ℕ) : ℝ) * θ))

/-- Definitional expansion of `intFourierSum`. -/
theorem intFourierSum_def (M : ℕ) (a₀ : ℝ) (a b : Fin M → ℝ) (θ : ℝ) :
    intFourierSum M a₀ a b θ =
      a₀ + ∑ m : Fin M,
        (a m * Real.cos (((m.1 + 1 : ℕ) : ℝ) * θ) + b m * Real.sin (((m.1 + 1 : ℕ) : ℝ) * θ)) :=
  rfl

/-- Every `intFourierSum` is a `trigPoly` over nonnegative integer frequencies. -/
theorem intFourierSum_eq_trigPoly (M : ℕ) (a₀ : ℝ) (a b : Fin M → ℝ) :
    ∃ (S : Finset ℤ) (a' b' : ℤ → ℝ), ∀ θ : ℝ, intFourierSum M a₀ a b θ = trigPoly S a' b' θ := by
  classical
  let posSet : Finset ℤ := Finset.univ.image (fun m : Fin M ↦ ((m.1 + 1 : ℕ) : ℤ))
  let a' : ℤ → ℝ := fun k ↦
    if k = 0 then a₀ else ∑ m : Fin M, if ((m.1 + 1 : ℕ) : ℤ) = k then a m else 0
  let b' : ℤ → ℝ := fun k ↦
    ∑ m : Fin M, if ((m.1 + 1 : ℕ) : ℤ) = k then b m else 0
  refine ⟨insert 0 posSet, a', b', fun θ ↦ ?_⟩
  have h0_notMem : (0 : ℤ) ∉ posSet := by
    simp only [posSet, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro m hm
    omega
  have ha0 : a' 0 = a₀ := rfl
  have hb0 : b' 0 = 0 := by
    dsimp only [b']
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    split_ifs with h
    · omega
    · rfl
  rw [intFourierSum_def, trigPoly_def, Finset.sum_insert h0_notMem, ha0, hb0]
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one, Real.sin_zero, add_zero]
  congr 1
  dsimp only [posSet]
  rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ Fin.ext (by omega))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hne : ((m.1 + 1 : ℕ) : ℤ) ≠ 0 := by omega
  have ha_m : a' ((m.1 + 1 : ℕ) : ℤ) = a m := by
    dsimp only [a']
    split_ifs with h
    · exact (hne h).elim
    · rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hm'
        split_ifs with h'
        · exact (hm' (Fin.ext (by omega))).elim
        · rfl
      · intro habs
        exact (habs (Finset.mem_univ m)).elim
  have hb_m : b' ((m.1 + 1 : ℕ) : ℤ) = b m := by
    dsimp only [b']
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'
      split_ifs with h'
      · exact (hm' (Fin.ext (by omega))).elim
      · rfl
    · intro habs
      exact (habs (Finset.mem_univ m)).elim
  rw [ha_m, hb_m, Int.cast_natCast]

/-- No finite integer Fourier expansion can equal $\cos((2n + 1)\theta / 2)$ on $(-\pi, \pi)$. -/
theorem not_exists_int_fourier_eq_half_int_cos_Ioo (n : ℕ) :
    ¬ ∃ (M : ℕ) (a₀ : ℝ) (a b : Fin M → ℝ),
      ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        intFourierSum M a₀ a b θ = Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ / 2) := by
  rintro ⟨M, a₀, a, b, heq⟩
  obtain ⟨S, a', b', htrig⟩ := intFourierSum_eq_trigPoly M a₀ a b
  exact not_exists_trigPoly_eq_half_int_cos_Ioo n
    ⟨S, a', b', fun θ hθ ↦ (htrig θ).symm.trans (heq θ hθ)⟩

/-- No finite integer Fourier expansion can equal $\cos((2n + 1)\theta / 2)$ on $\mathbb{R}$. -/
theorem not_exists_int_fourier_eq_half_int_cos (n : ℕ) :
    ¬ ∃ (M : ℕ) (a₀ : ℝ) (a b : Fin M → ℝ),
      ∀ θ : ℝ, intFourierSum M a₀ a b θ = Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ / 2) := by
  rintro ⟨M, a₀, a, b, heq⟩
  exact not_exists_int_fourier_eq_half_int_cos_Ioo n ⟨M, a₀, a, b, fun θ _ ↦ heq θ⟩

/-- No finite integer Fourier expansion can equal $\sin((2n + 1)\theta / 2)$ on $(-\pi, \pi)$. -/
theorem not_exists_int_fourier_eq_half_int_sin_Ioo (n : ℕ) :
    ¬ ∃ (M : ℕ) (a₀ : ℝ) (a b : Fin M → ℝ),
      ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        intFourierSum M a₀ a b θ = Real.sin (((2 * n + 1 : ℕ) : ℝ) * θ / 2) := by
  rintro ⟨M, a₀, a, b, heq⟩
  obtain ⟨S, a', b', htrig⟩ := intFourierSum_eq_trigPoly M a₀ a b
  exact not_exists_trigPoly_eq_half_int_sin_Ioo n
    ⟨S, a', b', fun θ hθ ↦ (htrig θ).symm.trans (heq θ hθ)⟩

/-- No finite integer Fourier expansion can equal $\sin((2n + 1)\theta / 2)$ on $\mathbb{R}$. -/
theorem not_exists_int_fourier_eq_half_int_sin (n : ℕ) :
    ¬ ∃ (M : ℕ) (a₀ : ℝ) (a b : Fin M → ℝ),
      ∀ θ : ℝ, intFourierSum M a₀ a b θ = Real.sin (((2 * n + 1 : ℕ) : ℝ) * θ / 2) := by
  rintro ⟨M, a₀, a, b, heq⟩
  exact not_exists_int_fourier_eq_half_int_sin_Ioo n ⟨M, a₀, a, b, fun θ _ ↦ heq θ⟩

end PolarAndHalfInteger

/-! ### 3. RMN-Angular (3D & 2D) and RMN-Crack Architectures -/

section RMNAngularAndCrack

/-- Real tesseral spherical harmonic $Y_\ell^m(\hat{x})$ evaluated on a direction vector
$u \in \mathbb{R}^3$ via azimuth $\mathrm{atan2}(u_1, u_0)$ and colatitude $\arccos(u_2)$. -/
def unitSphereTesseral (l : ℕ) (m : ℤ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  SphericalHarmonic.realTesseralHarmonic l m
    (Complex.arg ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I)) (Real.arccos (u 2))

/-- Definitional expansion of `unitSphereTesseral`. -/
theorem unitSphereTesseral_def (l : ℕ) (m : ℤ) (u : EuclideanSpace ℝ (Fin 3)) :
    unitSphereTesseral l m u =
      SphericalHarmonic.realTesseralHarmonic l m
        (Complex.arg ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I)) (Real.arccos (u 2)) := rfl

/-- Evaluation of the axial dipole spherical harmonic $Y_1^0$ on the unit direction
$\hat{x} = \|x\|^{-1} x$ for any $x \in \mathbb{R}^3 \setminus \{0\}$:
$$Y_1^0(\hat{x}) = \sqrt{\frac{3}{4\pi}} \frac{x_2}{\|x\|}.$$ -/
theorem unitSphereTesseral_one_zero_unitVec {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    unitSphereTesseral 1 0 (‖x‖⁻¹ • x) = Real.sqrt (3 / (4 * Real.pi)) * (x 2 / ‖x‖) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have hu2_abs : |u 2| ≤ 1 := by
    rw [← Real.norm_eq_abs, ← hu_norm]
    exact PiLp.norm_apply_le u (2 : Fin 3)
  have hu2_bounds := abs_le.mp hu2_abs
  have hu2_eq : u 2 = x 2 / ‖x‖ := by
    simp only [u, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
  change unitSphereTesseral 1 0 u = _
  rw [unitSphereTesseral_def, SphericalHarmonic.realTesseralHarmonic_zero_right,
    SphericalHarmonic.sphericalHarmonicRe_zero_right, Polynomial.legendre_one,
    Polynomial.eval_X, Real.cos_arccos hu2_bounds.1 hu2_bounds.2, hu2_eq]
  norm_num

/-- Learnable parameters for the 3D RMN-Angular architecture with $K_r$ radial exponents,
$K_a$ angular exponents, and maximum spherical harmonic degree $L_{\max}$. -/
@[ext]
structure RMNAngular3DParams (K_r K_a L_max : ℕ) where
  /-- Linear combination weights $\{a_k\}_{k=1}^{K_r}$ for the radial power branch. -/
  radialCoeffs : Fin K_r → ℝ
  /-- Learnable exponents $\{\mu_k\}_{k=1}^{K_r}$ for the radial power branch. -/
  radialExps : Fin K_r → ℝ
  /-- Learnable radial exponents $\{\lambda_j\}_{j=1}^{K_a}$ shared across angular modes. -/
  angularExps : Fin K_a → ℝ
  /-- Angular harmonic coefficients $c_{\ell m j}$ for $\ell \in \{1, \dots, L_{\max}\}$ and
  $m \in \{-\ell, \dots, \ell\}$. -/
  angularCoeffs : (l : Fin L_max) → Fin (2 * (l.1 + 1) + 1) → Fin K_a → ℝ
  /-- Coefficient $c_0$ multiplying the log-primitive term. -/
  logCoeff : ℝ
  /-- Learnable exponent $\mu_{\log}$ inside the log-primitive term. -/
  logExp : ℝ
  /-- Scalar bias $b_0$. -/
  bias : ℝ

namespace RMNAngular3DParams

/-- Total scalar parameter count for 3D RMN-Angular:
$2 K_r + K_a + ((L_{\max} + 1)^2 - 1) K_a + 3$. -/
def paramCount (K_r K_a L_max : ℕ) : ℕ :=
  2 * K_r + K_a + ((L_max + 1) ^ 2 - 1) * K_a + 3

/-- At the default 3D hyperparameters $(K_r, K_a, L_{\max}) = (6, 4, 2)$, RMN-Angular has
$51$ parameters. -/
theorem paramCount_default : paramCount 6 4 2 = 51 := rfl

/-- Forward evaluation of 3D RMN-Angular on $\mathbb{R}^3$. -/
def eval {K_r K_a L_max : ℕ} (p : RMNAngular3DParams K_r K_a L_max)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ k : Fin K_r, p.radialCoeffs k * ‖x‖ ^ p.radialExps k) +
    (∑ l : Fin L_max, ∑ idx : Fin (2 * (l.1 + 1) + 1), ∑ j : Fin K_a,
      p.angularCoeffs l idx j * ‖x‖ ^ p.angularExps j *
        unitSphereTesseral (l.1 + 1) ((idx : ℤ) - ((l.1 + 1 : ℕ) : ℤ)) (‖x‖⁻¹ • x)) +
    p.logCoeff * logPrimitive ‖x‖ p.logExp + p.bias

/-- Definitional expansion of `RMNAngular3DParams.eval`. -/
theorem eval_def {K_r K_a L_max : ℕ} (p : RMNAngular3DParams K_r K_a L_max)
    (x : EuclideanSpace ℝ (Fin 3)) :
    p.eval x =
      (∑ k : Fin K_r, p.radialCoeffs k * ‖x‖ ^ p.radialExps k) +
        (∑ l : Fin L_max, ∑ idx : Fin (2 * (l.1 + 1) + 1), ∑ j : Fin K_a,
          p.angularCoeffs l idx j * ‖x‖ ^ p.angularExps j *
            unitSphereTesseral (l.1 + 1) ((idx : ℤ) - ((l.1 + 1 : ℕ) : ℤ)) (‖x‖⁻¹ • x)) +
        p.logCoeff * logPrimitive ‖x‖ p.logExp + p.bias := rfl

end RMNAngular3DParams

/-- Parameter constructor realizing the 3D axial dipole potential $x \mapsto x_2 / \|x\|^3$
for arbitrary hyperparameter sizes $(K_r, k_a + 1, \ell_0 + 1)$. -/
def dipole3DParams (K_r ka₀ l₀ : ℕ) : RMNAngular3DParams K_r (ka₀ + 1) (l₀ + 1) where
  radialCoeffs := fun _ ↦ 0
  radialExps := fun _ ↦ 0
  angularExps := fun _ ↦ -2
  angularCoeffs := fun l idx j ↦
    if l.1 = 0 ∧ idx.1 = 1 ∧ j.1 = 0 then (Real.sqrt (3 / (4 * Real.pi)))⁻¹ else 0
  logCoeff := 0
  logExp := 0
  bias := 0

private lemma dipole3DParams_eval (K_r ka₀ l₀ : ℕ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    (dipole3DParams K_r ka₀ l₀).eval x = x 2 / ‖x‖ ^ 3 := by
  rw [dipole3DParams, RMNAngular3DParams.eval_def]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single (0 : Fin (l₀ + 1))]
  · rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (2 * ((0 : Fin (l₀ + 1)).1 + 1) + 1))]
    · rw [Finset.sum_eq_single (0 : Fin (ka₀ + 1))]
      · simp only [Fin.val_zero, true_and, ↓reduceIte, zero_add]
        have hm0 : ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = 0 := sub_self 1
        rw [hm0, unitSphereTesseral_one_zero_unitVec hx]
        have hsqrt_ne : Real.sqrt (3 / (4 * Real.pi)) ≠ 0 :=
          (Real.sqrt_pos.mpr (by positivity)).ne'
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rw [mul_assoc, mul_left_comm (‖x‖ ^ (-2 : ℝ)), ← mul_assoc,
          inv_mul_cancel₀ hsqrt_ne, one_mul, div_eq_mul_inv, mul_comm (x 2), ← mul_assoc,
          ← Real.rpow_neg_one, ← Real.rpow_add hx_pos]
        norm_num [div_eq_mul_inv, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
        ring
      · intro j _ hj; simp [hj]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · intro idx _ hidx
      have hidx1 : idx.1 ≠ 1 := fun h ↦ hidx (Fin.ext h)
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hidx1]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  · intro l _ hl
    exact Finset.sum_eq_zero fun idx _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hl]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- **Exact representation of the 3D dipole potential**: for $K_a \ge 1$ and $L_{\max} \ge 1$, 3D
RMN-Angular represents $x \mapsto x_2 / \|x\|^3$ identically on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem exists_rmnAngular3D_dipole {K_r K_a L_max : ℕ}
    (hKa : 1 ≤ K_a) (hL : 1 ≤ L_max) :
    ∃ p : RMNAngular3DParams K_r K_a L_max,
      ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → p.eval x = x 2 / ‖x‖ ^ 3 := by
  obtain ⟨ka₀, rfl⟩ : ∃ m, K_a = m + 1 := ⟨K_a - 1, by omega⟩
  obtain ⟨l₀, rfl⟩ : ∃ m, L_max = m + 1 := ⟨L_max - 1, by omega⟩
  exact ⟨dipole3DParams K_r ka₀ l₀, fun x hx ↦ dipole3DParams_eval K_r ka₀ l₀ hx⟩

/-- Default 3D dipole benchmark parameter configuration ($K_r = 6, K_a = 4, L_{\max} = 2$,
$51$ parameters) realizing $x \mapsto x_2 / \|x\|^3$ on $\mathbb{R}^3 \setminus \{0\}$. -/
def dipole3DBenchmarkParams : RMNAngular3DParams 6 4 2 := dipole3DParams 6 3 1

/-- Verification of the default 3D dipole RMN-Angular configuration ($51$ parameters and exact
dipole potential evaluation on $\mathbb{R}^3 \setminus \{0\}$). -/
theorem dipole3DBenchmarkParams_spec :
    RMNAngular3DParams.paramCount 6 4 2 = 51 ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
        dipole3DBenchmarkParams.eval x = x 2 / ‖x‖ ^ 3 :=
  ⟨rfl, fun _ hx ↦ dipole3DParams_eval 6 3 1 hx⟩

/-- Learnable parameters for the real-valued 2D RMN-Angular architecture with $K_r$ radial
exponents, $K_a$ angular exponents, and Fourier cutoff $M_{\max}$ ($m = 1, \dots, M_{\max}$). -/
@[ext]
structure RMNAngular2DParams (K_r K_a M_max : ℕ) where
  /-- Linear combination weights $\{a_k\}_{k=1}^{K_r}$ for the radial power branch. -/
  radialCoeffs : Fin K_r → ℝ
  /-- Learnable exponents $\{\mu_k\}_{k=1}^{K_r}$ for the radial power branch. -/
  radialExps : Fin K_r → ℝ
  /-- Learnable radial exponents $\{\lambda_j\}_{j=1}^{K_a}$ shared across Fourier modes. -/
  angularExps : Fin K_a → ℝ
  /-- Real cosine Fourier coefficients $a^c_{m, j}$ for $m \in \{1, \dots, M_{\max}\}$. -/
  cosCoeffs : Fin M_max → Fin K_a → ℝ
  /-- Real sine Fourier coefficients $a^s_{m, j}$ for $m \in \{1, \dots, M_{\max}\}$. -/
  sinCoeffs : Fin M_max → Fin K_a → ℝ
  /-- Coefficient $c_0$ multiplying the log-primitive term. -/
  logCoeff : ℝ
  /-- Learnable exponent $\mu_{\log}$ inside the log-primitive term. -/
  logExp : ℝ
  /-- Scalar bias $b_0$. -/
  bias : ℝ

namespace RMNAngular2DParams

/-- Total scalar parameter count for 2D RMN-Angular:
$2 K_r + K_a + (2 M_{\max}) K_a + 3$. -/
def paramCount (K_r K_a M_max : ℕ) : ℕ :=
  2 * K_r + K_a + (2 * M_max) * K_a + 3

/-- At the default 2D hyperparameters $(K_r, K_a, M_{\max}) = (6, 4, 4)$, RMN-Angular has
$51$ parameters. -/
theorem paramCount_default : paramCount 6 4 4 = 51 := rfl

/-- Forward evaluation of real-valued 2D RMN-Angular on $\mathbb{R}^2$. -/
def eval {K_r K_a M_max : ℕ} (p : RMNAngular2DParams K_r K_a M_max)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let θ := polarAngle2D x
  (∑ k : Fin K_r, p.radialCoeffs k * ‖x‖ ^ p.radialExps k) +
    (∑ m : Fin M_max, ∑ j : Fin K_a,
      (p.cosCoeffs m j * Real.cos (((m.1 + 1 : ℕ) : ℝ) * θ) +
        p.sinCoeffs m j * Real.sin (((m.1 + 1 : ℕ) : ℝ) * θ)) *
        ‖x‖ ^ p.angularExps j) +
    p.logCoeff * logPrimitive ‖x‖ p.logExp + p.bias

/-- Definitional expansion of `RMNAngular2DParams.eval`. -/
theorem eval_def {K_r K_a M_max : ℕ} (p : RMNAngular2DParams K_r K_a M_max)
    (x : EuclideanSpace ℝ (Fin 2)) :
    p.eval x =
      (∑ k : Fin K_r, p.radialCoeffs k * ‖x‖ ^ p.radialExps k) +
        (∑ m : Fin M_max, ∑ j : Fin K_a,
          (p.cosCoeffs m j * Real.cos (((m.1 + 1 : ℕ) : ℝ) * polarAngle2D x) +
            p.sinCoeffs m j * Real.sin (((m.1 + 1 : ℕ) : ℝ) * polarAngle2D x)) *
            ‖x‖ ^ p.angularExps j) +
        p.logCoeff * logPrimitive ‖x‖ p.logExp + p.bias := rfl

end RMNAngular2DParams

/-- No integer-frequency 2D RMN-Angular model can represent the Mode I crack-tip field
$x \mapsto \|x\|^{1/2} \cos(\theta / 2)$ identically on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem not_exists_rmnAngular2D_eq_modeI (K_r K_a M_max : ℕ) :
    ¬ ∃ p : RMNAngular2DParams K_r K_a M_max,
      ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
        p.eval x = ‖x‖ ^ (1 / 2 : ℝ) * Real.cos (polarAngle2D x / 2) := by
  rintro ⟨p, hp⟩
  refine not_exists_int_fourier_eq_half_int_cos_Ioo 0
    ⟨M_max,
      (∑ k : Fin K_r, p.radialCoeffs k) + p.logCoeff * logPrimitive 1 p.logExp + p.bias,
      fun m ↦ ∑ j : Fin K_a, p.cosCoeffs m j,
      fun m ↦ ∑ j : Fin K_a, p.sinCoeffs m j,
      fun θ hθ ↦ ?_⟩
  have h := hp (SphericalHarmonic.circleParam θ)
    (norm_ne_zero_iff.mp (by rw [SphericalHarmonic.norm_circleParam]; exact one_ne_zero))
  rw [RMNAngular2DParams.eval_def, SphericalHarmonic.norm_circleParam,
    polarAngle2D_circleParam hθ] at h
  simp only [Real.one_rpow, mul_one, one_mul] at h
  rw [intFourierSum_def, show ((2 * 0 + 1 : ℕ) : ℝ) * θ / 2 = θ / 2 by norm_num]
  have hswap : (∑ m : Fin M_max,
      ((∑ j : Fin K_a, p.cosCoeffs m j) * Real.cos (((m.1 + 1 : ℕ) : ℝ) * θ) +
        (∑ j : Fin K_a, p.sinCoeffs m j) * Real.sin (((m.1 + 1 : ℕ) : ℝ) * θ))) =
      ∑ m : Fin M_max, ∑ j : Fin K_a,
        (p.cosCoeffs m j * Real.cos (((m.1 + 1 : ℕ) : ℝ) * θ) +
          p.sinCoeffs m j * Real.sin (((m.1 + 1 : ℕ) : ℝ) * θ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  linarith

/-- Learnable parameters for the complex-exponential 2D RMN-Angular representation with
positive frequencies $m = 1, \dots, M_{\max}$ and negative frequencies
$-m = -1, \dots, -M_{\max}$. -/
@[ext]
structure RMNAngular2DComplexParams (K_r K_a M_max : ℕ) where
  /-- Linear combination weights $\{a_k\}_{k=1}^{K_r}$ for the radial power branch. -/
  radialCoeffs : Fin K_r → ℝ
  /-- Learnable exponents $\{\mu_k\}_{k=1}^{K_r}$ for the radial power branch. -/
  radialExps : Fin K_r → ℝ
  /-- Learnable radial exponents $\{\lambda_j\}_{j=1}^{K_a}$ shared across Fourier modes. -/
  angularExps : Fin K_a → ℝ
  /-- Complex Fourier coefficients $c_{m, j}$ for positive frequencies
  $m \in \{1, \dots, M_{\max}\}$. -/
  posCoeffs : Fin M_max → Fin K_a → ℂ
  /-- Complex Fourier coefficients $c_{-m, j}$ for negative frequencies $-m$. -/
  negCoeffs : Fin M_max → Fin K_a → ℂ
  /-- Coefficient $c_0$ multiplying the log-primitive term. -/
  logCoeff : ℝ
  /-- Learnable exponent $\mu_{\log}$ inside the log-primitive term. -/
  logExp : ℝ
  /-- Scalar bias $b_0$. -/
  bias : ℝ

namespace RMNAngular2DComplexParams

/-- Conjugate symmetry condition $c_{-m, j} = \overline{c_{m, j}}$ for real-valued 2D Fourier
expansions. -/
def IsConjugateSymmetric {K_r K_a M_max : ℕ}
    (p : RMNAngular2DComplexParams K_r K_a M_max) : Prop :=
  ∀ (m : Fin M_max) (j : Fin K_a), p.negCoeffs m j = star (p.posCoeffs m j)

/-- Definitional expansion of `IsConjugateSymmetric`. -/
theorem isConjugateSymmetric_def {K_r K_a M_max : ℕ}
    (p : RMNAngular2DComplexParams K_r K_a M_max) :
    p.IsConjugateSymmetric =
      (∀ (m : Fin M_max) (j : Fin K_a), p.negCoeffs m j = star (p.posCoeffs m j)) := rfl

/-- Unfolding equivalence for `IsConjugateSymmetric`. -/
@[simp, grind =]
theorem isConjugateSymmetric_iff {K_r K_a M_max : ℕ}
    (p : RMNAngular2DComplexParams K_r K_a M_max) :
    p.IsConjugateSymmetric ↔
      ∀ (m : Fin M_max) (j : Fin K_a), p.negCoeffs m j = star (p.posCoeffs m j) := Iff.rfl

/-- Complex-valued forward evaluation of 2D RMN-Angular on $\mathbb{R}^2$. -/
def eval {K_r K_a M_max : ℕ} (p : RMNAngular2DComplexParams K_r K_a M_max)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let θ : ℂ := (polarAngle2D x : ℂ)
  ((∑ k : Fin K_r, p.radialCoeffs k * ‖x‖ ^ p.radialExps k : ℝ) : ℂ) +
    (∑ m : Fin M_max, ∑ j : Fin K_a,
      (p.posCoeffs m j * Complex.exp (Complex.I * (((m.1 + 1 : ℕ) : ℝ) : ℂ) * θ) +
        p.negCoeffs m j * Complex.exp (-Complex.I * (((m.1 + 1 : ℕ) : ℝ) : ℂ) * θ)) *
        ((‖x‖ ^ p.angularExps j : ℝ) : ℂ)) +
    ((p.logCoeff * logPrimitive ‖x‖ p.logExp + p.bias : ℝ) : ℂ)

/-- Definitional expansion of `RMNAngular2DComplexParams.eval`. -/
theorem eval_def {K_r K_a M_max : ℕ} (p : RMNAngular2DComplexParams K_r K_a M_max)
    (x : EuclideanSpace ℝ (Fin 2)) :
    p.eval x =
      ((∑ k : Fin K_r, p.radialCoeffs k * ‖x‖ ^ p.radialExps k : ℝ) : ℂ) +
        (∑ m : Fin M_max, ∑ j : Fin K_a,
          (p.posCoeffs m j *
              Complex.exp (Complex.I * (((m.1 + 1 : ℕ) : ℝ) : ℂ) * (polarAngle2D x : ℂ)) +
            p.negCoeffs m j *
              Complex.exp (-Complex.I * (((m.1 + 1 : ℕ) : ℝ) : ℂ) * (polarAngle2D x : ℂ))) *
            ((‖x‖ ^ p.angularExps j : ℝ) : ℂ)) +
        ((p.logCoeff * logPrimitive ‖x‖ p.logExp + p.bias : ℝ) : ℂ) := rfl

/-- Conversion from complex 2D RMN-Angular parameters to real cosine-sine parameters via
$a^c_{m, j} = 2\,\mathrm{Re}(c_{m, j})$ and $a^s_{m, j} = -2\,\mathrm{Im}(c_{m, j})$. -/
def toReal {K_r K_a M_max : ℕ} (p : RMNAngular2DComplexParams K_r K_a M_max) :
    RMNAngular2DParams K_r K_a M_max where
  radialCoeffs := p.radialCoeffs
  radialExps := p.radialExps
  angularExps := p.angularExps
  cosCoeffs := fun m j ↦ 2 * (p.posCoeffs m j).re
  sinCoeffs := fun m j ↦ -2 * (p.posCoeffs m j).im
  logCoeff := p.logCoeff
  logExp := p.logExp
  bias := p.bias

end RMNAngular2DComplexParams

namespace RMNAngular2DParams

/-- Conversion from real cosine-sine 2D RMN-Angular parameters to conjugate-symmetric complex
Fourier parameters via $c_{m, j} = \frac{1}{2}(a^c_{m, j} - i a^s_{m, j})$ and
$c_{-m, j} = \overline{c_{m, j}}$. -/
def toComplex {K_r K_a M_max : ℕ} (q : RMNAngular2DParams K_r K_a M_max) :
    RMNAngular2DComplexParams K_r K_a M_max where
  radialCoeffs := q.radialCoeffs
  radialExps := q.radialExps
  angularExps := q.angularExps
  posCoeffs := fun m j ↦ ⟨q.cosCoeffs m j / 2, -q.sinCoeffs m j / 2⟩
  negCoeffs := fun m j ↦ star ⟨q.cosCoeffs m j / 2, -q.sinCoeffs m j / 2⟩
  logCoeff := q.logCoeff
  logExp := q.logExp
  bias := q.bias

end RMNAngular2DParams

private lemma conj_symmetric_fourier_pair (c : ℂ) (φ : ℝ) :
    c * Complex.exp (Complex.I * (φ : ℂ)) + star c * Complex.exp (-Complex.I * (φ : ℂ)) =
      ((2 * c.re * Real.cos φ + (-2 * c.im) * Real.sin φ : ℝ) : ℂ) := by
  have hexp_pos : Complex.exp (Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp_pos, hexp_neg]
  apply Complex.ext
  · simp [Complex.conj_re, Complex.conj_im]
    ring
  · simp [Complex.conj_re, Complex.conj_im]
    ring

/-- **Bijective equivalence between conjugate-symmetric complex 2D RMN-Angular parameters and
real cosine-sine 2D RMN-Angular parameters** ($c_{-m, j} = \overline{c_{m, j}}$,
$a^c_{m, j} = 2\,\mathrm{Re}(c_{m, j})$, $a^s_{m, j} = -2\,\mathrm{Im}(c_{m, j})$). -/
def rmnAngular2D_complex_real_equiv {K_r K_a M_max : ℕ} :
    {p : RMNAngular2DComplexParams K_r K_a M_max // p.IsConjugateSymmetric} ≃
      RMNAngular2DParams K_r K_a M_max where
  toFun p := p.1.toReal
  invFun q := ⟨q.toComplex, fun _ _ ↦ rfl⟩
  left_inv p := by
    rcases p with ⟨p, hp⟩
    refine Subtype.ext (RMNAngular2DComplexParams.ext rfl rfl rfl
      (funext fun m ↦ funext fun j ↦ ?_)
      (funext fun m ↦ funext fun j ↦ ?_)
      rfl rfl rfl)
    · refine Complex.ext ?_ ?_ <;>
        simp [RMNAngular2DComplexParams.toReal, RMNAngular2DParams.toComplex]
    · dsimp only [RMNAngular2DComplexParams.toReal, RMNAngular2DParams.toComplex]
      have hpos :
          (⟨2 * (p.posCoeffs m j).re / 2, -(-2 * (p.posCoeffs m j).im) / 2⟩ : ℂ) =
            p.posCoeffs m j := by
        refine Complex.ext ?_ ?_ <;> simp
      rw [hpos, ← hp m j]
  right_inv q := by
    ext
    · rfl
    · rfl
    · rfl
    · simp only [RMNAngular2DComplexParams.toReal, RMNAngular2DParams.toComplex]
      ring
    · simp only [RMNAngular2DComplexParams.toReal, RMNAngular2DParams.toComplex]
      ring
    · rfl
    · rfl
    · rfl

/-- Under conjugate symmetry $c_{-m, j} = \overline{c_{m, j}}$, complex 2D RMN-Angular evaluation
is real-valued and coincides identically with the corresponding real cosine-sine evaluation. -/
theorem rmnAngular2D_complex_real_eval {K_r K_a M_max : ℕ}
    (p : {p : RMNAngular2DComplexParams K_r K_a M_max // p.IsConjugateSymmetric})
    (x : EuclideanSpace ℝ (Fin 2)) :
    p.1.eval x = (((rmnAngular2D_complex_real_equiv p).eval x : ℝ) : ℂ) := by
  rw [RMNAngular2DComplexParams.eval_def, rmnAngular2D_complex_real_equiv]
  dsimp only [Equiv.coe_fn_mk]
  rw [RMNAngular2DParams.eval_def, RMNAngular2DComplexParams.toReal]
  have hsum :
      (∑ m : Fin M_max, ∑ j : Fin K_a,
        (p.1.posCoeffs m j *
            Complex.exp (Complex.I * (((m.1 + 1 : ℕ) : ℝ) : ℂ) * (polarAngle2D x : ℂ)) +
          p.1.negCoeffs m j *
            Complex.exp (-Complex.I * (((m.1 + 1 : ℕ) : ℝ) : ℂ) * (polarAngle2D x : ℂ))) *
          ((‖x‖ ^ p.1.angularExps j : ℝ) : ℂ)) =
      ∑ m : Fin M_max, ∑ j : Fin K_a,
        (((2 * (p.1.posCoeffs m j).re * Real.cos (((m.1 + 1 : ℕ) : ℝ) * polarAngle2D x) +
          (-2 * (p.1.posCoeffs m j).im) * Real.sin (((m.1 + 1 : ℕ) : ℝ) * polarAngle2D x)) *
          ‖x‖ ^ p.1.angularExps j : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [p.2 m j, mul_assoc Complex.I, mul_assoc (-Complex.I)]
    have hcast : (((m.1 + 1 : ℕ) : ℝ) : ℂ) * (polarAngle2D x : ℂ) =
        ((((m.1 + 1 : ℕ) : ℝ) * polarAngle2D x : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, conj_symmetric_fourier_pair, ← Complex.ofReal_mul]
  rw [hsum]
  simp only [← Complex.ofReal_sum, ← Complex.ofReal_add, add_assoc]

/-- Default 2D multipole benchmark configuration ($K_r = 6, K_a = 4, M_{\max} = 4$,
$51$ parameters) realizing $x \mapsto x_0 / \|x\|^2 = \|x\|^{-1} \cos\theta$ on
$\mathbb{R}^2 \setminus \{0\}$. -/
def multipole2DBenchmarkParams : RMNAngular2DParams 6 4 4 where
  radialCoeffs := fun _ ↦ 0
  radialExps := fun _ ↦ 0
  angularExps := fun _ ↦ -1
  cosCoeffs := fun m j ↦ if m = 0 ∧ j = 0 then 1 else 0
  sinCoeffs := fun _ _ ↦ 0
  logCoeff := 0
  logExp := 0
  bias := 0

/-- Verification of the default 2D multipole RMN-Angular configuration ($51$ parameters and exact
evaluation $x_0 / \|x\|^2$ on $\mathbb{R}^2 \setminus \{0\}$). -/
theorem multipole2DBenchmarkParams_spec :
    RMNAngular2DParams.paramCount 6 4 4 = 51 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
        multipole2DBenchmarkParams.eval x = x 0 / ‖x‖ ^ 2 := by
  refine ⟨rfl, fun x hx ↦ ?_⟩
  rw [multipole2DBenchmarkParams, RMNAngular2DParams.eval_def]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp only [true_and, ↓reduceIte, Fin.val_zero, zero_add, Nat.cast_one, one_mul]
      obtain ⟨hx0, _⟩ := polar_coords_2d hx
      have hx_ne : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
      rw [hx0, Real.rpow_neg_one]
      field_simp [hx_ne]
    · intro j _ hj; simp [hj]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  · intro m _ hm; exact Finset.sum_eq_zero fun j _ ↦ by simp [hm]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- Learnable parameters for the 2D RMN-Crack architecture with half-integer angular basis
$\cos((2n + 1)\theta / 2)$ and $\sin((2n + 1)\theta / 2)$ for $n = 0, \dots, N_{\max}$. -/
@[ext]
structure RMNCrackParams (K_r K_a N_max : ℕ) where
  /-- Linear combination weights $\{a_k\}_{k=1}^{K_r}$ for the radial power branch. -/
  radialCoeffs : Fin K_r → ℝ
  /-- Learnable exponents $\{\mu_k\}_{k=1}^{K_r}$ for the radial power branch. -/
  radialExps : Fin K_r → ℝ
  /-- Learnable radial exponents $\{\lambda_j\}_{j=1}^{K_a}$ shared across half-integer modes. -/
  angularExps : Fin K_a → ℝ
  /-- Cosine half-integer mode coefficients $c^c_{n, j}$ for $n \in \{0, \dots, N_{\max}\}$. -/
  cosCoeffs : Fin (N_max + 1) → Fin K_a → ℝ
  /-- Sine half-integer mode coefficients $c^s_{n, j}$ for $n \in \{0, \dots, N_{\max}\}$. -/
  sinCoeffs : Fin (N_max + 1) → Fin K_a → ℝ
  /-- Coefficient $c_0$ multiplying the log-primitive term. -/
  logCoeff : ℝ
  /-- Learnable exponent $\mu_{\log}$ inside the log-primitive term. -/
  logExp : ℝ
  /-- Scalar bias $b_0$. -/
  bias : ℝ

namespace RMNCrackParams

/-- Total scalar parameter count for RMN-Crack:
$2 K_r + K_a + 2 (N_{\max} + 1) K_a + 3$. -/
def paramCount (K_r K_a N_max : ℕ) : ℕ :=
  2 * K_r + K_a + 2 * (N_max + 1) * K_a + 3

/-- At the default crack-tip hyperparameters $(K_r, K_a, N_{\max}) = (6, 4, 4)$, RMN-Crack has
$59$ parameters. -/
theorem paramCount_default : paramCount 6 4 4 = 59 := rfl

/-- Forward evaluation of RMN-Crack on $\mathbb{R}^2$. -/
def eval {K_r K_a N_max : ℕ} (p : RMNCrackParams K_r K_a N_max)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let θ := polarAngle2D x
  (∑ k : Fin K_r, p.radialCoeffs k * ‖x‖ ^ p.radialExps k) +
    (∑ n : Fin (N_max + 1), ∑ j : Fin K_a,
      (p.cosCoeffs n j * Real.cos (((2 * n.1 + 1 : ℕ) : ℝ) * θ / 2) +
        p.sinCoeffs n j * Real.sin (((2 * n.1 + 1 : ℕ) : ℝ) * θ / 2)) *
        ‖x‖ ^ p.angularExps j) +
    p.logCoeff * logPrimitive ‖x‖ p.logExp + p.bias

/-- Definitional expansion of `RMNCrackParams.eval`. -/
theorem eval_def {K_r K_a N_max : ℕ} (p : RMNCrackParams K_r K_a N_max)
    (x : EuclideanSpace ℝ (Fin 2)) :
    p.eval x =
      (∑ k : Fin K_r, p.radialCoeffs k * ‖x‖ ^ p.radialExps k) +
        (∑ n : Fin (N_max + 1), ∑ j : Fin K_a,
          (p.cosCoeffs n j * Real.cos (((2 * n.1 + 1 : ℕ) : ℝ) * polarAngle2D x / 2) +
            p.sinCoeffs n j * Real.sin (((2 * n.1 + 1 : ℕ) : ℝ) * polarAngle2D x / 2)) *
            ‖x‖ ^ p.angularExps j) +
        p.logCoeff * logPrimitive ‖x‖ p.logExp + p.bias := rfl

end RMNCrackParams

/-- **Exact representation of the Mode I crack-tip field**: for any $K_a \ge 1$ (and any
$K_r, N_{\max} \in \mathbb{N}$), RMN-Crack represents
$x \mapsto \|x\|^{1/2} \cos(\theta / 2)$ identically on $\mathbb{R}^2$. -/
theorem exists_rmnCrack_modeI {K_r K_a N_max : ℕ} (hKa : 1 ≤ K_a) :
    ∃ p : RMNCrackParams K_r K_a N_max,
      ∀ x : EuclideanSpace ℝ (Fin 2),
        p.eval x = ‖x‖ ^ (1 / 2 : ℝ) * Real.cos (polarAngle2D x / 2) := by
  obtain ⟨ka₀, rfl⟩ : ∃ m, K_a = m + 1 := ⟨K_a - 1, by omega⟩
  refine ⟨{
    radialCoeffs := fun _ ↦ 0
    radialExps := fun _ ↦ 0
    angularExps := fun _ ↦ 1 / 2
    cosCoeffs := fun n j ↦ if n = 0 ∧ j = 0 then 1 else 0
    sinCoeffs := fun _ _ ↦ 0
    logCoeff := 0
    logExp := 0
    bias := 0
  }, fun x ↦ ?_⟩
  rw [RMNCrackParams.eval_def]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single (0 : Fin (N_max + 1))]
  · rw [Finset.sum_eq_single (0 : Fin (ka₀ + 1))]
    · simp only [true_and, ↓reduceIte, Fin.val_zero, one_mul]
      norm_num [mul_comm]
    · intro j _ hj; simp [hj]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  · intro n _ hn; exact Finset.sum_eq_zero fun j _ ↦ by simp [hn]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- Default Mode I crack-tip benchmark configuration ($K_r = 6, K_a = 4, N_{\max} = 4$,
$59$ parameters) realizing $x \mapsto \|x\|^{1/2} \cos(\theta / 2)$ on $\mathbb{R}^2$. -/
def crackModeIBenchmarkParams : RMNCrackParams 6 4 4 where
  radialCoeffs := fun _ ↦ 0
  radialExps := fun _ ↦ 0
  angularExps := fun _ ↦ 1 / 2
  cosCoeffs := fun n j ↦ if n = 0 ∧ j = 0 then 1 else 0
  sinCoeffs := fun _ _ ↦ 0
  logCoeff := 0
  logExp := 0
  bias := 0

/-- Verification of the default Mode I crack-tip RMN-Crack configuration ($59$ parameters and
exact evaluation $x \mapsto \|x\|^{1/2} \cos(\theta / 2)$ on $\mathbb{R}^2$). -/
theorem crackModeIBenchmarkParams_spec :
    RMNCrackParams.paramCount 6 4 4 = 59 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        crackModeIBenchmarkParams.eval x = ‖x‖ ^ (1 / 2 : ℝ) * Real.cos (polarAngle2D x / 2) := by
  refine ⟨rfl, fun x ↦ ?_⟩
  rw [crackModeIBenchmarkParams, RMNCrackParams.eval_def]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single (0 : Fin 5)]
  · rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp only [true_and, ↓reduceIte, Fin.val_zero, one_mul]
      norm_num [mul_comm]
    · intro j _ hj; simp [hj]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  · intro n _ hn; exact Finset.sum_eq_zero fun j _ ↦ by simp [hn]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

end RMNAngularAndCrack

/-! ### 4. RMN-MC Multi-Center Architecture and Closed-Form Calculus -/

section RMNMultiCenter

/-- Learnable parameters for the RMN-MC multi-center architecture on $\mathbb{R}^d$ with
$J$ centers and $K$ radial power exponents per center. -/
@[ext]
structure RMNMCParams (d J K : ℕ) where
  /-- Learnable singularity center positions $\{c_j\}_{j=1}^J \subset \mathbb{R}^d$. -/
  centers : Fin J → EuclideanSpace ℝ (Fin d)
  /-- Per-center radial power weights $\{a_{jk}\}$. -/
  coeffs : Fin J → Fin K → ℝ
  /-- Per-center radial power exponents $\{\mu_{jk}\}$. -/
  exponents : Fin J → Fin K → ℝ
  /-- Per-center log-primitive weights $\{c_{j0}\}_{j=1}^J$. -/
  logCoeffs : Fin J → ℝ
  /-- Scalar bias $b_0$. -/
  bias : ℝ

namespace RMNMCParams

/-- Total scalar parameter count for RMN-MC with $J$ centers in $\mathbb{R}^d$ and $K$ exponents
per center: $J d + J K + J (K + 1) + 1$. -/
def paramCount (d J K : ℕ) : ℕ :=
  J * d + J * K + J * (K + 1) + 1

/-- Definitional expansion of `RMNMCParams.paramCount`. -/
theorem paramCount_def (d J K : ℕ) :
    paramCount d J K = J * d + J * K + J * (K + 1) + 1 := rfl

/-- Forward evaluation of RMN-MC on $\mathbb{R}^d$:
$$\phi_{\mathrm{RMN-mc}}(x) = \sum_{j=1}^J \left[ \sum_{k=1}^K a_{jk} \|x - c_j\|^{\mu_{jk}}
  + c_{j0} \psi_{\log}(\|x - c_j\|; 0) \right] + b_0.$$ -/
def eval {d J K : ℕ} (p : RMNMCParams d J K) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ j : Fin J,
    ((∑ k : Fin K, p.coeffs j k * ‖x - p.centers j‖ ^ p.exponents j k) +
      p.logCoeffs j * logPrimitive ‖x - p.centers j‖ 0)) + p.bias

/-- Definitional expansion of `RMNMCParams.eval`. -/
theorem eval_def {d J K : ℕ} (p : RMNMCParams d J K) (x : EuclideanSpace ℝ (Fin d)) :
    p.eval x =
      (∑ j : Fin J,
        ((∑ k : Fin K, p.coeffs j k * ‖x - p.centers j‖ ^ p.exponents j k) +
          p.logCoeffs j * logPrimitive ‖x - p.centers j‖ 0)) + p.bias := rfl

/-- Evaluation of `RMNMCParams.eval` with `logPrimitive r 0` expanded to `Real.log r`. -/
theorem eval_eq_log {d J K : ℕ} (p : RMNMCParams d J K) (x : EuclideanSpace ℝ (Fin d)) :
    p.eval x =
      (∑ j : Fin J,
        ((∑ k : Fin K, p.coeffs j k * ‖x - p.centers j‖ ^ p.exponents j k) +
          p.logCoeffs j * Real.log ‖x - p.centers j‖)) + p.bias := by
  simp only [eval_def, logPrimitive_zero]

private def singleCenterDirect {d J K : ℕ} (p : RMNMCParams d J K) (j : Fin J) :
    RMNDirectParams K where
  coeffs := p.coeffs j
  exponents := p.exponents j
  logCoeff := p.logCoeffs j
  logExp := 0
  bias := 0

private lemma singleCenter_eval_eq {d J K : ℕ} (p : RMNMCParams d J K) (j : Fin J)
    (x : EuclideanSpace ℝ (Fin d)) :
    (singleCenterDirect p j).eval (x - p.centers j) =
      (∑ k : Fin K, p.coeffs j k * ‖x - p.centers j‖ ^ p.exponents j k) +
        p.logCoeffs j * logPrimitive ‖x - p.centers j‖ 0 := by
  simp [singleCenterDirect, RMNDirectParams.eval_def]

private lemma contDiffAt_finset_sum_mc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x : E} {n : WithTop ℕ∞}
    (hf : ∀ i ∈ s, ContDiffAt ℝ n (f i) x) :
    ContDiffAt ℝ n (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma laplacian_finset_sum_mc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Δ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, Δ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [congrFun (laplacian_const (E := E) (c := (0 : ℝ))) x]
  | insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    have ha_cd := hf a (Finset.mem_insert_self a s)
    have hs_cd := contDiffAt_finset_sum_mc s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [ha_cd.laplacian_add hs_cd, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma hasGradientAt_finset_sum_mc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ι : Type*} (s : Finset ι)
    {f : ι → E → ℝ} {f' : ι → E} {x : E} (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa using hasFDerivAt_const (0 : ℝ) x
  | insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hasGradientAt_iff_hasFDerivAt] at h1 h2 ⊢
    rw [map_add]
    exact h1.add h2

/-- Smoothness of `RMNMCParams.eval` at any point $x \notin \mathrm{range}\,c$. -/
theorem contDiffAt_eval {d J K : ℕ} (p : RMNMCParams d J K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Set.range p.centers) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n p.eval x := by
  have hfun : (p.eval (d := d)) = fun y ↦
      (∑ j : Fin J, (singleCenterDirect p j).eval (y - p.centers j)) + p.bias := by
    ext y
    rw [p.eval_def]
    simp_rw [singleCenter_eval_eq]
  rw [hfun]
  refine (contDiffAt_finset_sum_mc Finset.univ fun j _ ↦ ?_).add contDiffAt_const
  have hxj : x - p.centers j ≠ 0 := sub_ne_zero.mpr fun h ↦ hx ⟨j, h.symm⟩
  exact ((singleCenterDirect p j).contDiffAt_eval hxj).comp x (contDiffAt_id.sub contDiffAt_const)

/-- Exact spatial gradient of `RMNMCParams.eval` at any point $x \notin \mathrm{range}\,c$
(as a `HasGradientAt` certificate). -/
theorem hasGradientAt_eval {d J K : ℕ} (p : RMNMCParams d J K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Set.range p.centers) :
    HasGradientAt p.eval
      (∑ j : Fin J,
        ((∑ k : Fin K, p.coeffs j k * p.exponents j k * ‖x - p.centers j‖ ^ (p.exponents j k - 2)) +
          p.logCoeffs j * ‖x - p.centers j‖ ^ (-2 : ℝ)) • (x - p.centers j)) x := by
  have hfun : (p.eval (d := d)) = fun y ↦
      (∑ j : Fin J, (singleCenterDirect p j).eval (y - p.centers j)) + p.bias := by
    ext y
    rw [p.eval_def]
    simp_rw [singleCenter_eval_eq]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hsum : HasGradientAt (fun y ↦ ∑ j : Fin J, (singleCenterDirect p j).eval (y - p.centers j))
      (∑ j : Fin J,
        ((∑ k : Fin K, p.coeffs j k * p.exponents j k * ‖x - p.centers j‖ ^ (p.exponents j k - 2)) +
          p.logCoeffs j * ‖x - p.centers j‖ ^ (-2 : ℝ)) • (x - p.centers j)) x := by
    refine hasGradientAt_finset_sum_mc Finset.univ fun j _ ↦ ?_
    have hxj : x - p.centers j ≠ 0 := sub_ne_zero.mpr fun h ↦ hx ⟨j, h.symm⟩
    have hg := (singleCenterDirect p j).hasGradientAt_eval hxj
    dsimp only [singleCenterDirect] at hg
    rw [zero_sub] at hg
    rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
    have hcomp := hg.comp x ((hasFDerivAt_id x).sub_const (p.centers j))
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  rw [hasGradientAt_iff_hasFDerivAt] at hsum
  exact hsum.add_const p.bias

/-- **Closed-form spatial gradient of RMN-MC** at any point $x \notin \mathrm{range}\,c$:
$$\nabla \phi_{\mathrm{RMN-mc}}(x) = \sum_{j=1}^J \left(
  \sum_{k=1}^K a_{jk} \mu_{jk} \|x - c_j\|^{\mu_{jk} - 2}
  + c_{j0} \|x - c_j\|^{-2} \right) (x - c_j).$$ -/
theorem gradient_eval {d J K : ℕ} (p : RMNMCParams d J K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Set.range p.centers) :
    ∇ p.eval x =
      ∑ j : Fin J,
        ((∑ k : Fin K, p.coeffs j k * p.exponents j k * ‖x - p.centers j‖ ^ (p.exponents j k - 2)) +
          p.logCoeffs j * ‖x - p.centers j‖ ^ (-2 : ℝ)) • (x - p.centers j) :=
  (p.hasGradientAt_eval hx).gradient

/-- **Closed-form spatial Laplacian of RMN-MC** at any point $x \notin \mathrm{range}\,c$:
$$\Delta \phi_{\mathrm{RMN-mc}}(x) = \sum_{j=1}^J \left(
  \sum_{k=1}^K a_{jk} \mu_{jk} (\mu_{jk} + d - 2) \|x - c_j\|^{\mu_{jk} - 2}
  + c_{j0} (d - 2) \|x - c_j\|^{-2} \right).$$ -/
theorem laplacian_eval {d J K : ℕ} (p : RMNMCParams d J K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Set.range p.centers) :
    Δ p.eval x =
      ∑ j : Fin J,
        ((∑ k : Fin K, p.coeffs j k * p.exponents j k * (p.exponents j k + (d : ℝ) - 2) *
          ‖x - p.centers j‖ ^ (p.exponents j k - 2)) +
          p.logCoeffs j * ((d : ℝ) - 2) * ‖x - p.centers j‖ ^ (-2 : ℝ)) := by
  have hterm_cd : ∀ j : Fin J,
      ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦
        (singleCenterDirect p j).eval (y - p.centers j)) x := fun j ↦ by
    have hxj : x - p.centers j ≠ 0 := sub_ne_zero.mpr fun h ↦ hx ⟨j, h.symm⟩
    exact ((singleCenterDirect p j).contDiffAt_eval hxj).comp x (contDiffAt_id.sub contDiffAt_const)
  have hsum_cd : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        ∑ j : Fin J, (singleCenterDirect p j).eval (y - p.centers j)) x :=
    contDiffAt_finset_sum_mc Finset.univ fun j _ ↦ hterm_cd j
  have hfun : (p.eval (d := d)) =
      (fun y ↦ ∑ j : Fin J, (singleCenterDirect p j).eval (y - p.centers j)) +
        fun _ ↦ p.bias := by
    ext y
    rw [p.eval_def]
    simp_rw [singleCenter_eval_eq]
    rfl
  rw [hfun, hsum_cd.laplacian_add contDiffAt_const,
    laplacian_finset_sum_mc Finset.univ fun j _ ↦ hterm_cd j,
    congrFun (laplacian_const (E := EuclideanSpace ℝ (Fin d)) (c := p.bias)) x,
    Pi.zero_apply, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hxj : x - p.centers j ≠ 0 := sub_ne_zero.mpr fun h ↦ hx ⟨j, h.symm⟩
  have htrans : (fun y : EuclideanSpace ℝ (Fin d) ↦
      (singleCenterDirect p j).eval (y - p.centers j)) =
      fun y ↦ (singleCenterDirect p j).eval (y + -p.centers j) := by
    ext y; rw [sub_eq_add_neg]
  rw [htrans, congrFun (TauCeti.laplacian_comp_add_right _ (-p.centers j)) x, ← sub_eq_add_neg,
    (singleCenterDirect p j).laplacian_eval hxj]
  simp [singleCenterDirect]

/-- **Exact multi-source logarithmic representability**: for any $J$ centers
$\{c_j\}_{j=1}^J \subset \mathbb{R}^d$ and weights $\{w_j\}_{j=1}^J \subset \mathbb{R}$,
RMN-MC represents $\sum_{j=1}^J w_j \log\|x - c_j\|$ on
$\mathbb{R}^d \setminus \mathrm{range}\,c$. -/
theorem exists_multi_source_log {d J K : ℕ}
    (c : Fin J → EuclideanSpace ℝ (Fin d)) (w : Fin J → ℝ) :
    ∃ p : RMNMCParams d J K, p.centers = c ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        (∀ j : Fin J, x ≠ c j) → p.eval x = ∑ j : Fin J, w j * Real.log ‖x - c j‖ := by
  refine ⟨{
    centers := c
    coeffs := fun _ _ ↦ 0
    exponents := fun _ _ ↦ 0
    logCoeffs := w
    bias := 0
  }, rfl, fun x _ ↦ ?_⟩
  rw [eval_eq_log]
  simp

/-- **Exact multi-charge 3D Coulomb representability**: for $K \ge 1$, any $J$ centers
$\{c_j\}_{j=1}^J \subset \mathbb{R}^3$, and charges $\{q_j\}_{j=1}^J \subset \mathbb{R}$,
RMN-MC represents $\sum_{j=1}^J \frac{q_j}{4\pi \|x - c_j\|}$ identically on $\mathbb{R}^3$. -/
theorem exists_multi_coulomb {J K : ℕ} (hK : 1 ≤ K)
    (c : Fin J → EuclideanSpace ℝ (Fin 3)) (q : Fin J → ℝ) :
    ∃ p : RMNMCParams 3 J K, p.centers = c ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        p.eval x = ∑ j : Fin J, q j / (4 * Real.pi * ‖x - c j‖) := by
  obtain ⟨k₀, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  refine ⟨{
    centers := c
    coeffs := fun j k ↦ if k = 0 then q j / (4 * Real.pi) else 0
    exponents := fun _ _ ↦ -1
    logCoeffs := fun _ ↦ 0
    bias := 0
  }, rfl, fun x ↦ ?_⟩
  rw [eval_def]
  simp only [zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (0 : Fin (k₀ + 1))]
  · simp only [↓reduceIte, Real.rpow_neg_one, div_eq_mul_inv]
    ring
  · intro k _ hk; simp [hk]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- **Over-parameterization embedding**: any $J$-center RMN-MC model embeds into a $J'$-center
RMN-MC model ($J \le J'$) with identical forward evaluation by assigning zero weights to the
$J' - J$ excess centers. -/
def overparameterize {d J J' K : ℕ} (p : RMNMCParams d J K) :
    RMNMCParams d J' K where
  centers := fun j ↦ if hj : j.1 < J then p.centers ⟨j.1, hj⟩ else 0
  coeffs := fun j k ↦ if hj : j.1 < J then p.coeffs ⟨j.1, hj⟩ k else 0
  exponents := fun j k ↦ if hj : j.1 < J then p.exponents ⟨j.1, hj⟩ k else 0
  logCoeffs := fun j ↦ if hj : j.1 < J then p.logCoeffs ⟨j.1, hj⟩ else 0
  bias := p.bias

/-- Over-parameterized RMN-MC networks preserve forward evaluation identically on $\mathbb{R}^d$. -/
theorem overparameterize_eval {d J J' K : ℕ} (hJJ' : J ≤ J') (p : RMNMCParams d J K)
    (x : EuclideanSpace ℝ (Fin d)) :
    (p.overparameterize (J' := J')).eval x = p.eval x := by
  rw [eval_def, eval_def, overparameterize]
  dsimp only
  congr 1
  rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image (Fin.castLE hJJ')))]
  have hzero :
      (∑ j ∈ Finset.univ \ Finset.univ.image (Fin.castLE hJJ'),
        ((∑ k : Fin K,
            (if hj : j.1 < J then p.coeffs ⟨j.1, hj⟩ k else 0) *
              ‖x - if hj : j.1 < J then p.centers ⟨j.1, hj⟩ else 0‖ ^
                (if hj : j.1 < J then p.exponents ⟨j.1, hj⟩ k else 0)) +
          (if hj : j.1 < J then p.logCoeffs ⟨j.1, hj⟩ else 0) *
            logPrimitive ‖x - if hj : j.1 < J then p.centers ⟨j.1, hj⟩ else 0‖ 0)) = 0 := by
    refine Finset.sum_eq_zero fun j hj_mem ↦ ?_
    have hj_notMem : j ∉ Finset.univ.image (Fin.castLE hJJ') :=
      (Finset.mem_sdiff.mp hj_mem).2
    have hnot : ¬ j.1 < J := fun hlt ↦
      hj_notMem (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]
  rw [hzero, zero_add]
  refine (Finset.sum_bij (fun (j : Fin J) _ ↦ Fin.castLE hJJ' j)
    (fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j' hj' ↦ ?_)
    (fun j _ ↦ ?_)).symm
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj'
    exact ⟨j, Finset.mem_univ j, rfl⟩
  · simp

end RMNMCParams

/-- Shared-exponent multi-center RMN-MC parameters ($u_\theta(x) = \sum_{j=1}^J \sum_{k=1}^K
a_{jk} \|x - c_j\|^{\mu_k} + b_0$) used in the 3D bounded-domain Poisson study. -/
@[ext]
structure RMNMCSharedParams (d J K : ℕ) where
  /-- Singularity center positions $\{c_j\}_{j=1}^J \subset \mathbb{R}^d$. -/
  centers : Fin J → EuclideanSpace ℝ (Fin d)
  /-- Per-center radial power weights $\{a_{jk}\}$. -/
  coeffs : Fin J → Fin K → ℝ
  /-- Shared radial power exponents $\{\mu_k\}_{k=1}^K$ across all centers. -/
  exponents : Fin K → ℝ
  /-- Scalar bias $b_0$. -/
  bias : ℝ

namespace RMNMCSharedParams

/-- Parameter count when the $J$ center locations are fixed: $K + J K + 1$. -/
def paramCountFixedCenters (J K : ℕ) : ℕ := K + J * K + 1

/-- For a single fixed center ($J = 1$) with $K = 6$ shared exponents, the model has
$13$ parameters. -/
theorem paramCountFixedCenters_default : paramCountFixedCenters 1 6 = 13 := rfl

/-- Parameter count when the $J$ center locations in $\mathbb{R}^d$ are learnable:
$J d + K + J K + 1$. -/
def paramCountLearnableCenters (d J K : ℕ) : ℕ := J * d + K + J * K + 1

/-- Forward evaluation of shared-exponent RMN-MC on $\mathbb{R}^d$:
$$u_\theta(x) = \sum_{j=1}^J \sum_{k=1}^K a_{jk} \|x - c_j\|^{\mu_k} + b_0.$$ -/
def eval {d J K : ℕ} (p : RMNMCSharedParams d J K) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ j : Fin J, ∑ k : Fin K, p.coeffs j k * ‖x - p.centers j‖ ^ p.exponents k) + p.bias

/-- Definitional expansion of `RMNMCSharedParams.eval`. -/
theorem eval_def {d J K : ℕ} (p : RMNMCSharedParams d J K) (x : EuclideanSpace ℝ (Fin d)) :
    p.eval x =
      (∑ j : Fin J, ∑ k : Fin K, p.coeffs j k * ‖x - p.centers j‖ ^ p.exponents k) + p.bias := rfl

/-- Embedding of `RMNMCSharedParams` into `RMNMCParams` with zero logarithmic weights. -/
def toRMNMCParams {d J K : ℕ} (p : RMNMCSharedParams d J K) : RMNMCParams d J K where
  centers := p.centers
  coeffs := p.coeffs
  exponents := fun _ k ↦ p.exponents k
  logCoeffs := fun _ ↦ 0
  bias := p.bias

/-- `toRMNMCParams` preserves forward evaluation identically on $\mathbb{R}^d$. -/
theorem toRMNMCParams_eval {d J K : ℕ} (p : RMNMCSharedParams d J K) :
    (p.toRMNMCParams (d := d)).eval = p.eval := by
  ext x
  simp [toRMNMCParams, RMNMCParams.eval_def, eval_def]

/-- Smoothness of `RMNMCSharedParams.eval` at any point $x \notin \mathrm{range}\,c$. -/
theorem contDiffAt_eval {d J K : ℕ} (p : RMNMCSharedParams d J K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Set.range p.centers) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n p.eval x :=
  p.toRMNMCParams_eval ▸ p.toRMNMCParams.contDiffAt_eval hx

/-- **Closed-form spatial gradient of shared-exponent RMN-MC** at any point
$x \notin \mathrm{range}\,c$:
$$\nabla u_\theta(x) = \sum_{j=1}^J \sum_{k=1}^K
  a_{jk} \mu_k \|x - c_j\|^{\mu_k - 2} (x - c_j).$$ -/
theorem gradient_eval {d J K : ℕ} (p : RMNMCSharedParams d J K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Set.range p.centers) :
    ∇ p.eval x =
      ∑ j : Fin J, ∑ k : Fin K,
        (p.coeffs j k * p.exponents k * ‖x - p.centers j‖ ^ (p.exponents k - 2)) •
          (x - p.centers j) := by
  rw [← p.toRMNMCParams_eval, p.toRMNMCParams.gradient_eval hx]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [toRMNMCParams, zero_mul, add_zero, Finset.sum_smul]

/-- **Closed-form spatial Laplacian of shared-exponent RMN-MC** at any point
$x \notin \mathrm{range}\,c$:
$$\Delta u_\theta(x) = \sum_{j=1}^J \sum_{k=1}^K
  a_{jk} \mu_k (\mu_k + d - 2) \|x - c_j\|^{\mu_k - 2}.$$ -/
theorem laplacian_eval {d J K : ℕ} (p : RMNMCSharedParams d J K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Set.range p.centers) :
    Δ p.eval x =
      ∑ j : Fin J, ∑ k : Fin K,
        p.coeffs j k * p.exponents k * (p.exponents k + (d : ℝ) - 2) *
          ‖x - p.centers j‖ ^ (p.exponents k - 2) := by
  rw [← p.toRMNMCParams_eval, p.toRMNMCParams.laplacian_eval hx]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [toRMNMCParams]

end RMNMCSharedParams

/-- Default 3D single-charge Coulomb PINN benchmark configuration ($d = 3, J = 1, K = 6$,
$13$ parameters, charge $q = 1$ at the origin, $\mu_0 = -1$) matching the 3D punctured-cube
Poisson study. -/
def coulomb3DPINNBenchmarkParams : RMNMCSharedParams 3 1 6 where
  centers := fun _ ↦ 0
  coeffs := fun _ k ↦ if k = 0 then (4 * Real.pi)⁻¹ else 0
  exponents := fun _ ↦ -1
  bias := 0

/-- Verification of the default 3D single-charge Coulomb PINN benchmark configuration ($13$
parameters, exact Coulomb evaluation, and exact outward Gauss flux $-1$ across every sphere
$\partial B_\varepsilon(0)$ for $\varepsilon > 0$). -/
theorem coulomb3DPINNBenchmarkParams_spec :
    RMNMCSharedParams.paramCountFixedCenters 1 6 = 13 ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        coulomb3DPINNBenchmarkParams.eval x = coulombPotential3D 1 0 x) ∧
      (∀ ε : ℝ, 0 < ε → sphereOutwardFlux 3 coulomb3DPINNBenchmarkParams.eval 0 ε = -1) := by
  have hev : coulomb3DPINNBenchmarkParams.eval = coulombPotential3D 1 0 := by
    ext x
    rw [coulomb3DPINNBenchmarkParams, RMNMCSharedParams.eval_def, coulombPotential3D_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sub_zero, add_zero]
    rw [Finset.sum_eq_single (0 : Fin 6)]
    · simp [Real.rpow_neg_one, div_eq_mul_inv, mul_comm]
    · intro k _ hk; simp [hk]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  exact ⟨rfl, fun x ↦ congrFun hev x, fun ε hε ↦ by
    rw [hev, sphereOutwardFlux_coulombPotential3D 1 0 hε]⟩

end RMNMultiCenter

end Papers.arxiv_2602_08419
end
