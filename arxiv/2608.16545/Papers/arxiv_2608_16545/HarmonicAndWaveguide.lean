module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva-Maria Graefe, "Imaginary Barrier, Real
   Transfer: Non-Hermitian Dynamical Tunnelling", arXiv:2608.16545 (v1),
   https://arxiv.org/abs/2608.16545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

/-!
# Harmonic Trap with Gaussian Absorbing Barrier and Paraxial Waveguide Model

Formalization of the harmonic-trap and paraxial optical-waveguide models (`arXiv:2608.16545v1`),
under standard Lean axioms.

## Main declarations

* `harmonicGaussianPotential`, `harmonicTrapOp`, `IsRegularTrapState`,
  `isRegularTrapState_hermite`: Eq. (48) non-Hermitian harmonic-Gaussian trap and regular `C²`
  domain containing all Hermite eigenstates.
* `im_inner_harmonicTrapOp`, `im_inner_harmonicTrapOp_neg`, `im_eigenvalue_harmonicTrapOp_neg`,
  `norm_sq_deriv_schrodinger_harmonic`, `norm_sq_deriv_schrodinger_harmonic_neg`: strict
  dissipativity (`Im(E) < 0`) and norm decay (`d/dt ∫ |ψ|² < 0`) for `Γ_G > 0`.
* `harmonicTrapOp_zero_hermite`, `gaussBarrierOverlap`, `gaussBarrierOverlap_zero`,
  `gaussBarrierOverlap_one`, `gaussBarrierOverlap_two`, `gaussBarrierOverlap_one_lt_zero`,
  `gaussBarrierOverlap_two_lt_zero`, `gaussBarrierOverlap_one_lt_two_iff`,
  `tendsto_gaussBarrierOverlap_div_sigma`, `tendsto_gaussBarrierOverlap_div_sigma_odd`: Hermite
  eigenstates at `Γ_G = 0`, exact Gaussian barrier overlaps, crossover at `σ = 1 / 2`, and
  `σ → 0+` asymptotics (`o(σ)` for odd states).
* `doubletState`, `doubletRightPop`, `doubletLeftPop`, `doubletTotalNorm`, `doubletTotalNorm_eq`,
  `doubletTotalNorm_tendsto_zero`, `doubletRightPop_eq`, `doubletLeftPop_eq`,
  `doubletRightPop_add_leftPop`, `abs_doubletRightPop_div_sub_half_le`,
  `abs_doubletLeftPop_div_sub_half_le`, `tendsto_doubletRightPop_div_totalNorm`,
  `tendsto_doubletLeftPop_div_totalNorm`, `tendsto_hermiteDoublet_rightPop_div_totalNorm`: parity
  doublet relaxation `P_R(t) / N(t), P_L(t) / N(t) → 1 / 2` when `Im(E_S) ≠ Im(E_A)`.
* `waveguideEffectivePotential`, `waveguideOp`, `waveguideRefractiveIndex`,
  `waveguideOp_eq_schrodinger`, `im_waveguideEffectivePotential`,
  `im_waveguideEffectivePotential_profile_nonpos`, `im_waveguideEffectivePotential_profile_neg`,
  `waveguide_physicalProfile_lossy`: Eq. (169) paraxial waveguide operator and Fig. 5 LiNbO₃/SiN
  loss profile (`n_s = 1.75`, `n_wg = 1.85`, `γ_abs = 0.0178`).

## Source correspondence

* `dynamical_tunneling_absorbing_barrier.tex:34, 46-66, 167-186` (Eqs. 48, 169, Figs. 1, 2, 5).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16545

open Filter MeasureTheory Set
open scoped SchwartzMap Topology

/-! ## Harmonic Trap with Central Gaussian Imaginary Barrier -/

/-- Complex potential `x² / 2 - i Γ_G exp(-x² / (2σ²))` for the harmonic-Gaussian trap. -/
noncomputable def harmonicGaussianPotential (Γ_G σ x : ℝ) : ℂ :=
  ((1 / 2 * x ^ 2 : ℝ) : ℂ) - Complex.I * (Γ_G : ℂ) * (Real.exp (-(x ^ 2 / (2 * σ ^ 2))) : ℂ)

theorem harmonicGaussianPotential_def : harmonicGaussianPotential = fun Γ_G σ x : ℝ ↦
    ((1 / 2 * x ^ 2 : ℝ) : ℂ) - Complex.I * (Γ_G : ℂ) *
      (Real.exp (-(x ^ 2 / (2 * σ ^ 2))) : ℂ) := by funext Γ_G σ x; rw [harmonicGaussianPotential]

@[simp] theorem harmonicGaussianPotential_apply (Γ_G σ x : ℝ) :
    harmonicGaussianPotential Γ_G σ x = ((1 / 2 * x ^ 2 : ℝ) : ℂ) -
      Complex.I * (Γ_G : ℂ) * (Real.exp (-(x ^ 2 / (2 * σ ^ 2))) : ℂ) := by
  rw [harmonicGaussianPotential]

/-- Real part of `harmonicGaussianPotential` is `x² / 2`. -/
theorem re_harmonicGaussianPotential (Γ_G σ x : ℝ) :
    (harmonicGaussianPotential Γ_G σ x).re = 1 / 2 * x ^ 2 := by
  simp only [harmonicGaussianPotential_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring

/-- Imaginary part of `harmonicGaussianPotential` is `-Γ_G exp(-x² / (2σ²))`. -/
theorem im_harmonicGaussianPotential (Γ_G σ x : ℝ) :
    (harmonicGaussianPotential Γ_G σ x).im = -Γ_G * Real.exp (-(x ^ 2 / (2 * σ ^ 2))) := by
  simp only [harmonicGaussianPotential_apply, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring

/-- The harmonic-Gaussian potential is even in `x`. -/
theorem harmonicGaussianPotential_neg (Γ_G σ x : ℝ) :
    harmonicGaussianPotential Γ_G σ (-x) = harmonicGaussianPotential Γ_G σ x := by
  simp only [harmonicGaussianPotential_apply, neg_sq]

/-- Non-Hermitian Hamiltonian operator `-(1/2) ∂ₓ² + V(x)` for the harmonic-Gaussian trap. -/
noncomputable def harmonicTrapOp (Γ_G σ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(1 / 2 : ℂ) * deriv (deriv ψ) x + harmonicGaussianPotential Γ_G σ x * ψ x

theorem harmonicTrapOp_def : harmonicTrapOp = fun (Γ_G σ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) ↦
    -(1 / 2 : ℂ) * deriv (deriv ψ) x + harmonicGaussianPotential Γ_G σ x * ψ x := by
  funext Γ_G σ ψ x; rw [harmonicTrapOp]

@[simp] theorem harmonicTrapOp_apply (Γ_G σ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : harmonicTrapOp Γ_G σ ψ x =
    -(1 / 2 : ℂ) * deriv (deriv ψ) x + harmonicGaussianPotential Γ_G σ x * ψ x := by
  rw [harmonicTrapOp]

private lemma deriv_deriv_comp_neg (ψ : ℝ → ℂ) (x : ℝ) :
    deriv (deriv fun y ↦ ψ (-y)) x = deriv (deriv ψ) (-x) := by
  rw [show (deriv fun y ↦ ψ (-y)) = fun y ↦ -deriv ψ (-y) from funext fun y ↦ deriv_comp_neg ψ y,
    deriv.fun_neg, deriv_comp_neg (fun y ↦ deriv ψ y) x, neg_neg]

/-- Parity invariance of `harmonicTrapOp` under spatial reflection `x ↦ -x`. -/
theorem harmonicTrapOp_reflect (Γ_G σ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    harmonicTrapOp Γ_G σ (fun y ↦ ψ (-y)) x = harmonicTrapOp Γ_G σ ψ (-x) := by
  simp only [harmonicTrapOp_apply, deriv_deriv_comp_neg, harmonicGaussianPotential_neg]

/-- Spatial-reflection invariance of `harmonicTrapOp` on complex Schwartz functions. -/
theorem harmonicTrapOp_reflect_schwartz (Γ_G σ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    harmonicTrapOp Γ_G σ (fun y ↦ ψ (-y)) x = harmonicTrapOp Γ_G σ ψ (-x) :=
  harmonicTrapOp_reflect Γ_G σ ψ x

/-- Regular domain predicate: `C²` states with `ψ`, `ψ'`, `ψ''`, and `x² |ψ|²` integrable. -/
def IsRegularTrapState (ψ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 ψ ∧ Integrable (fun x : ℝ ↦ ‖ψ x‖ ^ 2) volume ∧
    Integrable (fun x : ℝ ↦ ‖deriv ψ x‖ ^ 2) volume ∧
    Integrable (fun x : ℝ ↦ ‖deriv (deriv ψ) x‖ ^ 2) volume ∧
    Integrable (fun x : ℝ ↦ x ^ 2 * ‖ψ x‖ ^ 2) volume

theorem isRegularTrapState_def : IsRegularTrapState = fun ψ : ℝ → ℂ ↦
    ContDiff ℝ 2 ψ ∧ Integrable (fun x : ℝ ↦ ‖ψ x‖ ^ 2) volume ∧
      Integrable (fun x : ℝ ↦ ‖deriv ψ x‖ ^ 2) volume ∧
      Integrable (fun x : ℝ ↦ ‖deriv (deriv ψ) x‖ ^ 2) volume ∧
      Integrable (fun x : ℝ ↦ x ^ 2 * ‖ψ x‖ ^ 2) volume := by funext ψ; rw [IsRegularTrapState]

theorem isRegularTrapState_iff (ψ : ℝ → ℂ) : IsRegularTrapState ψ ↔
    ContDiff ℝ 2 ψ ∧ Integrable (fun x : ℝ ↦ ‖ψ x‖ ^ 2) volume ∧
      Integrable (fun x : ℝ ↦ ‖deriv ψ x‖ ^ 2) volume ∧
      Integrable (fun x : ℝ ↦ ‖deriv (deriv ψ) x‖ ^ 2) volume ∧
      Integrable (fun x : ℝ ↦ x ^ 2 * ‖ψ x‖ ^ 2) volume := Iff.rfl

private lemma integrable_star_mul_of_sq {f g : ℝ → ℂ} (hfm : AEStronglyMeasurable f volume)
    (hgm : AEStronglyMeasurable g volume) (hf : Integrable (fun x ↦ ‖f x‖ ^ 2) volume)
    (hg : Integrable (fun x ↦ ‖g x‖ ^ 2) volume) :
    Integrable (fun x ↦ starRingEnd ℂ (f x) * g x) volume := by
  refine ((hf.add hg).div_const 2).mono'
    ((Complex.conjCLE.continuous.comp_aestronglyMeasurable hfm).mul hgm) (.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_conj]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

private lemma deriv_ofReal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    deriv (fun x : ℝ ↦ (f x : ℂ)) = fun x ↦ ((deriv f x : ℝ) : ℂ) :=
  funext fun x ↦ (hf x).hasDerivAt.ofReal_comp.deriv

/-- Every real Hermite function lifted to `ℂ` satisfies `IsRegularTrapState`. -/
theorem isRegularTrapState_hermite (n : ℕ) :
    IsRegularTrapState (fun x ↦ (TauCeti.hermiteFunction n x : ℂ)) := by
  set S0 := TauCeti.hermiteSchwartzMap n
  set S1 := SchwartzMap.derivCLM ℝ ℝ S0
  have hS1 : ∀ x, S1 x = deriv (TauCeti.hermiteFunction n) x := fun x ↦ by simp [S1, S0]
  have hS2 : ∀ x, SchwartzMap.derivCLM ℝ ℝ S1 x = deriv (deriv (TauCeti.hermiteFunction n)) x :=
    fun x ↦ by rw [SchwartzMap.derivCLM_apply]; congr 1; exact funext hS1
  have hint_sq : ∀ S : 𝓢(ℝ, ℝ), Integrable (fun x ↦ ‖(S x : ℂ)‖ ^ 2) volume := fun S ↦ by
    simpa only [Complex.norm_real, pow_zero, one_mul] using
      S.integrable_norm_pow_mul_norm_sq (μ := volume) 0
  have h0c : ContDiff ℝ 2 (TauCeti.hermiteFunction n) :=
    (TauCeti.contDiff_hermiteFunction n).of_le le_top
  refine ⟨(Complex.ofRealCLM.contDiff.of_le le_top).comp h0c,
    by simpa only [S0, TauCeti.hermiteSchwartzMap_apply] using hint_sq S0, ?_, ?_,
    by simpa only [S0, TauCeti.hermiteSchwartzMap_apply, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] using S0.integrable_norm_pow_mul_norm_sq (μ := volume) 2⟩
  · rw [deriv_ofReal_comp (h0c.differentiable (by norm_num))]; simpa only [hS1] using hint_sq S1
  · rw [deriv_ofReal_comp (h0c.differentiable (by norm_num)),
      deriv_ofReal_comp h0c.differentiable_deriv_two]
    simpa only [hS2] using hint_sq (SchwartzMap.derivCLM ℝ ℝ S1)

private lemma integrable_exp_barrier_mul_norm_sq (σ : ℝ) {ψ : ℝ → ℂ} (hψ : IsRegularTrapState ψ) :
    Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * ‖ψ x‖ ^ 2) volume := by
  refine hψ.2.1.mono' (((Real.continuous_exp.comp (((continuous_id.pow 2).div_const _).neg)).mul
    (hψ.1.continuous.norm.pow 2)).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

private lemma star_mul_harmonicTrapOp_eq (Γ_G σ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    starRingEnd ℂ (ψ x) * harmonicTrapOp Γ_G σ ψ x =
      -(1 / 2 : ℂ) * (starRingEnd ℂ (ψ x) * deriv (deriv ψ) x) +
        (((1 / 2 * (x ^ 2 * ‖ψ x‖ ^ 2) : ℝ) : ℂ) + -Complex.I * (Γ_G : ℂ) *
          ((Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * ‖ψ x‖ ^ 2 : ℝ) : ℂ)) := by
  simp only [harmonicTrapOp_apply, harmonicGaussianPotential_apply]
  have hsq : starRingEnd ℂ (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  calc
    starRingEnd ℂ (ψ x) * (-(1 / 2 : ℂ) * deriv (deriv ψ) x +
        (((1 / 2 * x ^ 2 : ℝ) : ℂ) -
          Complex.I * (Γ_G : ℂ) * (Real.exp (-(x ^ 2 / (2 * σ ^ 2))) : ℂ)) * ψ x)
        = -(1 / 2 : ℂ) * (starRingEnd ℂ (ψ x) * deriv (deriv ψ) x) +
          ((1 / 2 * x ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (ψ x) * ψ x) -
          Complex.I * (Γ_G : ℂ) * (Real.exp (-(x ^ 2 / (2 * σ ^ 2))) : ℂ) *
            (starRingEnd ℂ (ψ x) * ψ x) := by ring
    _ = _ := by rw [hsq]; push_cast; ring

/-- Imaginary part of `⟨ψ, K̂ ψ⟩` for regular `ψ` equals `-Γ_G ∫ exp(-x²/(2σ²)) |ψ(x)|² dx`. -/
theorem im_inner_harmonicTrapOp (Γ_G σ : ℝ) {ψ : ℝ → ℂ} (hψ : IsRegularTrapState ψ) :
    (∫ x : ℝ, starRingEnd ℂ (ψ x) * harmonicTrapOp Γ_G σ ψ x).im =
      -Γ_G * ∫ x : ℝ, Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * ‖ψ x‖ ^ 2 := by
  have hd1 : ContDiff ℝ 1 (deriv ψ) := (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) ψ from hψ.1).deriv'
  have hint_kin := integrable_star_mul_of_sq hψ.1.continuous.aestronglyMeasurable
    (hd1.continuous_deriv le_rfl).aestronglyMeasurable hψ.2.1 hψ.2.2.2.1
  have hibp : ∫ x : ℝ, starRingEnd ℂ (ψ x) * deriv (deriv ψ) x =
      -∫ x : ℝ, starRingEnd ℂ (deriv ψ x) * deriv ψ x :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ ((hψ.1.differentiable (by norm_num) x).hasDerivAt).star)
      (fun x _ ↦ (hd1.differentiable one_ne_zero x).hasDerivAt) hint_kin
      (integrable_star_mul_of_sq hd1.continuous.aestronglyMeasurable
        hd1.continuous.aestronglyMeasurable hψ.2.2.1 hψ.2.2.1)
      (integrable_star_mul_of_sq hψ.1.continuous.aestronglyMeasurable
        hd1.continuous.aestronglyMeasurable hψ.2.1 hψ.2.2.1)
  have hkin_re : ∫ x : ℝ, -(1 / 2 : ℂ) * (starRingEnd ℂ (ψ x) * deriv (deriv ψ) x) =
      (((1 / 2 : ℝ) * ∫ x : ℝ, ‖deriv ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [integral_const_mul, hibp, show (fun x ↦ starRingEnd ℂ (deriv ψ x) * deriv ψ x) =
      fun x ↦ ((‖deriv ψ x‖ ^ 2 : ℝ) : ℂ) from
        funext fun x ↦ by rw [Complex.conj_mul', Complex.ofReal_pow], integral_complex_ofReal]
    push_cast; ring
  have hharm : Integrable (fun x : ℝ ↦ ((1 / 2 * (x ^ 2 * ‖ψ x‖ ^ 2) : ℝ) : ℂ)) volume :=
    (hψ.2.2.2.2.const_mul (1 / 2 : ℝ)).ofReal
  have hbar : Integrable (fun x : ℝ ↦ -Complex.I * (Γ_G : ℂ) *
      ((Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * ‖ψ x‖ ^ 2 : ℝ) : ℂ)) volume :=
    (integrable_exp_barrier_mul_norm_sq σ hψ).ofReal.const_mul (-Complex.I * (Γ_G : ℂ))
  have hsum : Integrable (fun x : ℝ ↦ ((1 / 2 * (x ^ 2 * ‖ψ x‖ ^ 2) : ℝ) : ℂ) +
      -Complex.I * (Γ_G : ℂ) * ((Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * ‖ψ x‖ ^ 2 : ℝ) : ℂ))
      volume := hharm.add hbar
  rw [funext (star_mul_harmonicTrapOp_eq Γ_G σ ψ), integral_add (hint_kin.const_mul _) hsum,
    integral_add hharm hbar, hkin_re, integral_complex_ofReal, integral_const_mul,
    integral_const_mul, integral_complex_ofReal]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.neg_im, Complex.I_im,
    Complex.ofReal_re, Complex.neg_re, Complex.I_re]; ring

private lemma integral_pos_of_cont_nonneg {f : ℝ → ℝ} (hc : Continuous f) (hnn : ∀ x, 0 ≤ f x)
    (hint : Integrable f volume) {x₀ : ℝ} (hx₀ : 0 < f x₀) : 0 < ∫ x : ℝ, f x :=
  lt_of_le_of_ne (integral_nonneg hnn) fun hz ↦ hx₀.ne' <| congrFun
    ((hc.ae_eq_iff_eq volume continuous_zero).mp ((integral_eq_zero_iff_of_nonneg hnn hint).mp
      hz.symm)) x₀

private lemma integral_exp_barrier_mul_norm_sq_pos (σ : ℝ) {ψ : ℝ → ℂ}
    (hψ : IsRegularTrapState ψ) (hne : ψ ≠ 0) :
    0 < ∫ x : ℝ, Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * ‖ψ x‖ ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  exact integral_pos_of_cont_nonneg ((Real.continuous_exp.comp (((continuous_id.pow 2).div_const
    _).neg)).mul (hψ.1.continuous.norm.pow 2)) (fun _ ↦ by positivity)
    (integrable_exp_barrier_mul_norm_sq σ hψ)
    (mul_pos (Real.exp_pos _) (sq_pos_of_pos (norm_pos_iff.mpr hx₀)))

/-- Strict dissipativity of `⟨ψ, K̂ ψ⟩` for `Γ_G > 0` and nonzero regular states `ψ`. -/
theorem im_inner_harmonicTrapOp_neg {Γ_G σ : ℝ} (hΓ : 0 < Γ_G) {ψ : ℝ → ℂ}
    (hψ : IsRegularTrapState ψ) (hne : ψ ≠ 0) :
    (∫ x : ℝ, starRingEnd ℂ (ψ x) * harmonicTrapOp Γ_G σ ψ x).im < 0 := by
  rw [im_inner_harmonicTrapOp Γ_G σ hψ]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hΓ) (integral_exp_barrier_mul_norm_sq_pos σ hψ hne)

/-- Every eigenvalue `E` of `harmonicTrapOp` for a nonzero regular eigenstate has `Im(E) < 0`. -/
theorem im_eigenvalue_harmonicTrapOp_neg {Γ_G σ : ℝ} (hΓ : 0 < Γ_G) {ψ : ℝ → ℂ}
    (hψ : IsRegularTrapState ψ) (hne : ψ ≠ 0) {E : ℂ}
    (heig : harmonicTrapOp Γ_G σ ψ = fun x ↦ E * ψ x) : E.im < 0 := by
  have him := im_inner_harmonicTrapOp_neg (σ := σ) hΓ hψ hne
  have hcongr : (∫ x : ℝ, starRingEnd ℂ (ψ x) * harmonicTrapOp Γ_G σ ψ x) =
      E * ((∫ x : ℝ, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [heig, ← integral_complex_ofReal, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [mul_left_comm, Complex.conj_mul', Complex.ofReal_pow])
  rw [hcongr] at him
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  have hc : Continuous (fun x ↦ ‖ψ x‖ ^ 2) := hψ.1.continuous.norm.pow 2
  have hpos := integral_pos_of_cont_nonneg hc (fun _ ↦ sq_nonneg _) hψ.2.1
    (sq_pos_of_pos (norm_pos_iff.mpr hx₀))
  exact (mul_neg_iff.mp him).elim (fun h ↦ absurd h.2 hpos.not_gt) (fun h ↦ h.1)

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (starRingEnd ℂ (f t) * f').re) t := by
  have hprod : HasDerivAt (fun s ↦ starRingEnd ℂ (f s) * f s)
      (starRingEnd ℂ f' * f t + starRingEnd ℂ (f t) * f') t := hf.star.mul hf
  rw [show (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (starRingEnd ℂ (f s) * f s).re from
    funext fun s ↦ by rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]]
  have hre : HasDerivAt (fun s ↦ (starRingEnd ℂ (f s) * f s).re)
      (starRingEnd ℂ f' * f t + starRingEnd ℂ (f t) * f').re t := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
  refine hre.congr_deriv ?_
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- Time derivative of `∫ ‖ψ(t, x)‖² dx` along a solution to `i ∂_t ψ = K̂ ψ`. -/
theorem norm_sq_deriv_schrodinger_harmonic {Γ_G σ t₀ : ℝ} {s : Set ℝ} {ψ ψ_t : ℝ → ℝ → ℂ}
    {bound : ℝ → ℝ} (hs : s ∈ 𝓝 t₀) (hreg : IsRegularTrapState (ψ t₀))
    (hcont : ∀ t ∈ s, Continuous (ψ t)) (hbound_int : Integrable bound volume)
    (hdiff : ∀ x, ∀ t ∈ s, HasDerivAt (fun r ↦ ψ r x) (ψ_t t x) t)
    (hbound : ∀ x, ∀ t ∈ s, 2 * ‖ψ t x‖ * ‖ψ_t t x‖ ≤ bound x)
    (hpde : ∀ x, Complex.I * ψ_t t₀ x = harmonicTrapOp Γ_G σ (ψ t₀) x) :
    HasDerivAt (fun t ↦ ∫ x : ℝ, ‖ψ t x‖ ^ 2)
      (-2 * Γ_G * ∫ x : ℝ, Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * ‖ψ t₀ x‖ ^ 2) t₀ := by
  let F' : ℝ → ℝ → ℝ := fun t x ↦ 2 * (starRingEnd ℂ (ψ t x) * ψ_t t x).re
  have hd1 : ContDiff ℝ 1 (deriv (ψ t₀)) :=
    (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (ψ t₀) from hreg.1).deriv'
  have hF'_t0 : ∀ x, F' t₀ x =
      2 * (starRingEnd ℂ (ψ t₀ x) * harmonicTrapOp Γ_G σ (ψ t₀) x).im := fun x ↦ by
    have hpt : ψ_t t₀ x = -Complex.I * harmonicTrapOp Γ_G σ (ψ t₀) x := by
      simpa [← mul_assoc] using congrArg (fun z : ℂ ↦ -Complex.I * z) (hpde x)
    simp only [F', hpt, show starRingEnd ℂ (ψ t₀ x) * (-Complex.I * harmonicTrapOp Γ_G σ (ψ t₀) x) =
      -Complex.I * (starRingEnd ℂ (ψ t₀ x) * harmonicTrapOp Γ_G σ (ψ t₀) x) from by ring]
    simp [Complex.mul_re]
  have hVc : Continuous (harmonicGaussianPotential Γ_G σ) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow 2))).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (((continuous_id.pow 2).div_const _).neg))))
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume := by
    rw [show F' t₀ = fun x ↦ 2 * (starRingEnd ℂ (ψ t₀ x) * harmonicTrapOp Γ_G σ (ψ t₀) x).im
      from funext hF'_t0]
    exact (continuous_const.mul (Complex.continuous_im.comp ((Complex.conjCLE.continuous.comp
      hreg.1.continuous).mul ((continuous_const.mul (hd1.continuous_deriv le_rfl)).add
        (hVc.mul hreg.1.continuous))))).aestronglyMeasurable
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.Eventually.mono hs fun t ht ↦ ((hcont t ht).norm.pow 2).aestronglyMeasurable)
    hreg.2.1 hF'_meas (.of_forall fun x t ht ↦ by
      calc ‖F' t x‖ = |2 * (starRingEnd ℂ (ψ t x) * ψ_t t x).re| := Real.norm_eq_abs _
        _ ≤ 2 * ‖starRingEnd ℂ (ψ t x) * ψ_t t x‖ := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
        _ = 2 * ‖ψ t x‖ * ‖ψ_t t x‖ := by rw [norm_mul, Complex.norm_conj]; ring
        _ ≤ bound x := hbound x t ht)
    hbound_int (.of_forall fun x t ht ↦ hasDerivAt_norm_sq_complex (hdiff x t ht))
  have hint_star : Integrable (fun x ↦ starRingEnd ℂ (ψ t₀ x) *
      harmonicTrapOp Γ_G σ (ψ t₀) x) volume := by
    rw [funext (star_mul_harmonicTrapOp_eq Γ_G σ (ψ t₀))]
    exact ((integrable_star_mul_of_sq hreg.1.continuous.aestronglyMeasurable
      (hd1.continuous_deriv le_rfl).aestronglyMeasurable hreg.2.1 hreg.2.2.2.1).const_mul _).add
        ((hreg.2.2.2.2.const_mul (1 / 2 : ℝ)).ofReal.add
          ((integrable_exp_barrier_mul_norm_sq σ hreg).ofReal.const_mul (-Complex.I * (Γ_G : ℂ))))
  have h_int_eq : ∫ x : ℝ, F' t₀ x =
      -2 * Γ_G * ∫ x : ℝ, Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * ‖ψ t₀ x‖ ^ 2 := by
    simp_rw [hF'_t0, integral_const_mul]
    have him := integral_im (𝕜 := ℂ) hint_star
    change ∫ x : ℝ, (starRingEnd ℂ (ψ t₀ x) * harmonicTrapOp Γ_G σ (ψ t₀) x).im =
      (∫ x : ℝ, starRingEnd ℂ (ψ t₀ x) * harmonicTrapOp Γ_G σ (ψ t₀) x).im at him
    rw [him, im_inner_harmonicTrapOp Γ_G σ hreg]; ring
  rwa [h_int_eq] at hderiv

/-- When `Γ_G > 0` and `ψ ≠ 0`, the time derivative of the total `L²` norm is strictly negative. -/
theorem norm_sq_deriv_schrodinger_harmonic_neg {Γ_G σ : ℝ} (hΓ : 0 < Γ_G)
    {ψ : ℝ → ℂ} (hψ : IsRegularTrapState ψ) (hne : ψ ≠ 0) :
    -2 * Γ_G * ∫ x : ℝ, Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * ‖ψ x‖ ^ 2 < 0 :=
  mul_neg_of_neg_of_pos (by linarith) (integral_exp_barrier_mul_norm_sq_pos σ hψ hne)

/-! ## Hermite Eigenstates and First-Order Barrier Overlaps -/

/-- At `Γ_G = 0`, the `n`th Hermite function is an eigenstate with eigenvalue `n + 1 / 2`. -/
theorem harmonicTrapOp_zero_hermite (σ : ℝ) (n : ℕ) (x : ℝ) :
    harmonicTrapOp 0 σ (fun y ↦ (TauCeti.hermiteFunction n y : ℂ)) x =
      ((n : ℂ) + 1 / 2) * (TauCeti.hermiteFunction n x : ℂ) := by
  have h0c : ContDiff ℝ 2 (TauCeti.hermiteFunction n) :=
    (TauCeti.contDiff_hermiteFunction n).of_le le_top
  rw [harmonicTrapOp_apply, harmonicGaussianPotential_apply,
    deriv_ofReal_comp (h0c.differentiable (by norm_num)),
    deriv_ofReal_comp h0c.differentiable_deriv_two]
  dsimp only; rw [TauCeti.deriv_deriv_hermiteFunction]; push_cast; ring

/-- First-order perturbative decay-rate overlap `∫ exp(-x² / (2σ²)) ψ_n(x)² dx`. -/
noncomputable def gaussBarrierOverlap (σ : ℝ) (n : ℕ) : ℝ :=
  ∫ x : ℝ, Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * TauCeti.hermiteFunction n x ^ 2

theorem gaussBarrierOverlap_def : gaussBarrierOverlap = fun (σ : ℝ) (n : ℕ) ↦
    ∫ x : ℝ, Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * TauCeti.hermiteFunction n x ^ 2 := by
  funext σ n; rw [gaussBarrierOverlap]

@[simp] theorem gaussBarrierOverlap_apply (σ : ℝ) (n : ℕ) : gaussBarrierOverlap σ n =
    ∫ x : ℝ, Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * TauCeti.hermiteFunction n x ^ 2 := by
  rw [gaussBarrierOverlap]

private lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m * Real.exp (-b * x ^ 2)) volume := by
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb (s := (m : ℝ))
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m))

private lemma integral_pow_add_two_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ x : ℝ, x ^ (k + 2) * Real.exp (-b * x ^ 2) =
      (((k : ℝ) + 1) / (2 * b)) * ∫ x : ℝ, x ^ k * Real.exp (-b * x ^ 2) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ ↦ x ^ (k + 1)) (u' := fun x : ℝ ↦ ((k + 1 : ℝ) * x ^ k))
    (v := fun x ↦ -(2 * b)⁻¹ * Real.exp (-b * x ^ 2)) (v' := fun x ↦ x * Real.exp (-b * x ^ 2))
    (fun x _ ↦ by simpa using hasDerivAt_pow (k + 1) x)
    (fun x _ ↦ by convert ((hasDerivAt_pow 2 x).const_mul (-b)).exp.const_mul (-(2 * b)⁻¹)
                    using 1; field_simp; ring)
    (by convert integrable_pow_mul_exp_neg_mul_sq hb (k + 2) using 1; ext x; dsimp; ring)
    (by convert (integrable_pow_mul_exp_neg_mul_sq hb k).const_mul ((k + 1 : ℝ) * -(2 * b)⁻¹)
          using 1; ext x; dsimp; ring)
    (by convert (integrable_pow_mul_exp_neg_mul_sq hb (k + 1)).const_mul (-(2 * b)⁻¹)
          using 1; ext x; dsimp; ring)
  rw [show (∫ x : ℝ, x ^ (k + 2) * Real.exp (-b * x ^ 2)) =
      ∫ x : ℝ, x ^ (k + 1) * (x * Real.exp (-b * x ^ 2)) from by congr 1; ext x; ring, hibp,
    show (∫ x : ℝ, (k + 1 : ℝ) * x ^ k * (-(2 * b)⁻¹ * Real.exp (-b * x ^ 2))) =
      -((k + 1 : ℝ) * (2 * b)⁻¹) * ∫ x : ℝ, x ^ k * Real.exp (-b * x ^ 2) from by
      rw [← integral_const_mul]; congr 1; ext x; ring]; ring

private lemma exp_barrier_mul_gaussian {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * Real.exp (-(x ^ 2 / 2)) ^ 2 =
      Real.exp (-(1 + 1 / (2 * σ ^ 2)) * x ^ 2) := by
  rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring

private lemma sqrt_pi_div_barrier_rate {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt (Real.pi / (1 + 1 / (2 * σ ^ 2))) / Real.sqrt Real.pi =
      Real.sqrt (2 * σ ^ 2) / Real.sqrt (2 * σ ^ 2 + 1) := by
  have hσ0 := hσ.ne'; have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hden : Real.sqrt (2 * σ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show Real.pi / (1 + 1 / (2 * σ ^ 2)) = Real.pi * (2 * σ ^ 2 / (2 * σ ^ 2 + 1)) by
    field_simp, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div (by positivity)]; field_simp

/-- Exact closed form for the ground-state Gaussian barrier overlap (`n = 0`). -/
theorem gaussBarrierOverlap_zero {σ : ℝ} (hσ : 0 < σ) :
    gaussBarrierOverlap σ 0 = Real.sqrt (2 * σ ^ 2) / Real.sqrt (2 * σ ^ 2 + 1) := by
  set b : ℝ := 1 + 1 / (2 * σ ^ 2)
  have hpt : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * TauCeti.hermiteFunction 0 x ^ 2) =
      fun x ↦ (1 / Real.sqrt Real.pi) * Real.exp (-b * x ^ 2) := funext fun x ↦ by
    rw [TauCeti.hermiteFunction_zero, div_pow, Real.sq_sqrt (Real.sqrt_nonneg _), mul_div_assoc',
      exp_barrier_mul_gaussian hσ.ne']; ring
  rw [gaussBarrierOverlap_apply, hpt, integral_const_mul, integral_gaussian, one_div_mul_eq_div]
  exact sqrt_pi_div_barrier_rate hσ

/-- Exact closed form for the first-excited-state Gaussian barrier overlap (`n = 1`). -/
theorem gaussBarrierOverlap_one {σ : ℝ} (hσ : 0 < σ) :
    gaussBarrierOverlap σ 1 = (Real.sqrt (2 * σ ^ 2) / Real.sqrt (2 * σ ^ 2 + 1)) ^ 3 := by
  set b : ℝ := 1 + 1 / (2 * σ ^ 2); have hb : 0 < b := by positivity
  have hpt : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * TauCeti.hermiteFunction 1 x ^ 2) =
      fun x ↦ (2 / Real.sqrt Real.pi) * (x ^ 2 * Real.exp (-b * x ^ 2)) := funext fun x ↦ by
    rw [TauCeti.hermiteFunction_one_eq, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (Real.sqrt_nonneg _), show Real.exp (-(x ^ 2 / (2 * σ ^ 2))) *
        (2 * x ^ 2 * Real.exp (-(x ^ 2 / 2)) ^ 2 / Real.sqrt Real.pi) = (2 / Real.sqrt Real.pi) *
          (x ^ 2 * (Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * Real.exp (-(x ^ 2 / 2)) ^ 2)) by ring,
      exp_barrier_mul_gaussian hσ.ne']
  have hm2 := integral_pow_add_two_mul_exp_neg_mul_sq hb 0
  simp only [Nat.cast_zero, zero_add, pow_zero, one_mul, integral_gaussian] at hm2
  rw [gaussBarrierOverlap_apply, hpt, integral_const_mul, hm2, pow_succ, div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← sqrt_pi_div_barrier_rate hσ]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hσ0 := hσ.ne'; have hb0 := hb.ne'
  have hrate : b = (2 * σ ^ 2 + 1) / (2 * σ ^ 2) := by simp only [b]; field_simp
  rw [show 2 / Real.sqrt Real.pi * (1 / (2 * b) * Real.sqrt (Real.pi / b)) =
    b⁻¹ * (Real.sqrt (Real.pi / b) / Real.sqrt Real.pi) by field_simp, hrate]; field_simp

/-- Exact closed form for the second-excited-state Gaussian barrier overlap (`n = 2`). -/
theorem gaussBarrierOverlap_two {σ : ℝ} (hσ : 0 < σ) :
    gaussBarrierOverlap σ 2 = Real.sqrt (2 * σ ^ 2) * (8 * σ ^ 4 + 1) /
      (2 * (2 * σ ^ 2 + 1) ^ 2 * Real.sqrt (2 * σ ^ 2 + 1)) := by
  set b : ℝ := 1 + 1 / (2 * σ ^ 2); have hb : 0 < b := by positivity
  have hpt : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * TauCeti.hermiteFunction 2 x ^ 2) =
      fun x ↦ (1 / (2 * Real.sqrt Real.pi)) * ((4 * (x ^ 4 * Real.exp (-b * x ^ 2)) -
        4 * (x ^ 2 * Real.exp (-b * x ^ 2))) + Real.exp (-b * x ^ 2)) := funext fun x ↦ by
    rw [TauCeti.hermiteFunction_two, div_pow, mul_pow, Real.sq_sqrt (by positivity),
      show ((x * Real.sqrt 2) ^ 2 - 1) ^ 2 = 4 * x ^ 4 - 4 * x ^ 2 + 1 by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring,
      show Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * ((4 * x ^ 4 - 4 * x ^ 2 + 1) *
        Real.exp (-(x ^ 2 / 2)) ^ 2 / (2 * Real.sqrt Real.pi)) = (1 / (2 * Real.sqrt Real.pi)) *
          ((4 * x ^ 4 - 4 * x ^ 2 + 1) * (Real.exp (-(x ^ 2 / (2 * σ ^ 2))) *
            Real.exp (-(x ^ 2 / 2)) ^ 2)) by ring, exp_barrier_mul_gaussian hσ.ne']; ring
  have hm2 := integral_pow_add_two_mul_exp_neg_mul_sq hb 0
  have hm4 := integral_pow_add_two_mul_exp_neg_mul_sq hb 2
  simp only [Nat.cast_zero, zero_add, pow_zero, one_mul, integral_gaussian, Nat.cast_ofNat]
    at hm2 hm4
  have hi4 : Integrable (fun x : ℝ ↦ 4 * (x ^ 4 * Real.exp (-b * x ^ 2))) volume :=
    (integrable_pow_mul_exp_neg_mul_sq hb 4).const_mul 4
  have hi2 : Integrable (fun x : ℝ ↦ 4 * (x ^ 2 * Real.exp (-b * x ^ 2))) volume :=
    (integrable_pow_mul_exp_neg_mul_sq hb 2).const_mul 4
  have hi42 : Integrable (fun x : ℝ ↦
      4 * (x ^ 4 * Real.exp (-b * x ^ 2)) - 4 * (x ^ 2 * Real.exp (-b * x ^ 2))) volume :=
    hi4.sub hi2
  rw [gaussBarrierOverlap_apply, hpt, integral_const_mul,
    integral_add hi42 (integrable_exp_neg_mul_sq hb), integral_sub hi4 hi2,
    integral_const_mul, integral_const_mul, hm4, hm2, integral_gaussian]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hb0 := hb.ne'; have hσ0 := hσ.ne'
  have hrate : b = (2 * σ ^ 2 + 1) / (2 * σ ^ 2) := by simp only [b]; field_simp
  rw [show 1 / (2 * Real.sqrt Real.pi) * (4 * ((2 + 1) / (2 * b) *
      (1 / (2 * b) * Real.sqrt (Real.pi / b))) - 4 * (1 / (2 * b) * Real.sqrt (Real.pi / b)) +
        Real.sqrt (Real.pi / b)) = ((3 / b ^ 2 - 2 / b + 1) / 2) *
          (Real.sqrt (Real.pi / b) / Real.sqrt Real.pi) by field_simp; ring,
    sqrt_pi_div_barrier_rate hσ, hrate]; field_simp; ring

private lemma barrier_ratio_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < Real.sqrt (2 * σ ^ 2) / Real.sqrt (2 * σ ^ 2 + 1) :=
  div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))

private lemma gaussBarrierOverlap_two_factor {σ : ℝ} (hσ : 0 < σ) :
    gaussBarrierOverlap σ 2 = ((8 * σ ^ 4 + 1) / (2 * (2 * σ ^ 2 + 1) ^ 2)) *
      (Real.sqrt (2 * σ ^ 2) / Real.sqrt (2 * σ ^ 2 + 1)) := by
  rw [gaussBarrierOverlap_two hσ]; field_simp

/-- For every `σ > 0`, `γ₁ < γ₀`. -/
theorem gaussBarrierOverlap_one_lt_zero {σ : ℝ} (hσ : 0 < σ) :
    gaussBarrierOverlap σ 1 < gaussBarrierOverlap σ 0 := by
  rw [gaussBarrierOverlap_one hσ, gaussBarrierOverlap_zero hσ]
  have hr_lt : Real.sqrt (2 * σ ^ 2) / Real.sqrt (2 * σ ^ 2 + 1) < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr (by positivity))).mpr
      (Real.sqrt_lt_sqrt (by positivity) (by linarith))
  exact pow_lt_self_of_lt_one₀ (barrier_ratio_pos hσ) hr_lt (by norm_num)

/-- For every `σ > 0`, `γ₂ < γ₀`. -/
theorem gaussBarrierOverlap_two_lt_zero {σ : ℝ} (hσ : 0 < σ) :
    gaussBarrierOverlap σ 2 < gaussBarrierOverlap σ 0 := by
  rw [gaussBarrierOverlap_two_factor hσ, gaussBarrierOverlap_zero hσ]
  have hfrac_lt : (8 * σ ^ 4 + 1) / (2 * (2 * σ ^ 2 + 1) ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos hσ]
  simpa using mul_lt_mul_of_pos_right hfrac_lt (barrier_ratio_pos hσ)

/-- Crossover between the first and second excited states: `γ₁ < γ₂` iff `σ < 1 / 2`. -/
theorem gaussBarrierOverlap_one_lt_two_iff {σ : ℝ} (hσ : 0 < σ) :
    gaussBarrierOverlap σ 1 < gaussBarrierOverlap σ 2 ↔ σ < 1 / 2 := by
  rw [gaussBarrierOverlap_one hσ, gaussBarrierOverlap_two_factor hσ]
  set r := Real.sqrt (2 * σ ^ 2) / Real.sqrt (2 * σ ^ 2 + 1)
  have h1 : r ^ 3 = (2 * σ ^ 2 / (2 * σ ^ 2 + 1)) * r := by
    simp only [r]
    rw [pow_succ, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [h1, mul_lt_mul_iff_left₀ (barrier_ratio_pos hσ), ← sub_pos,
    show (8 * σ ^ 4 + 1) / (2 * (2 * σ ^ 2 + 1) ^ 2) - 2 * σ ^ 2 / (2 * σ ^ 2 + 1) =
      (1 - 4 * σ ^ 2) / (2 * (2 * σ ^ 2 + 1) ^ 2) by field_simp; ring,
    div_pos_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- Narrow-barrier asymptotic `gaussBarrierOverlap σ n / (√(2π) σ) → ψ_n(0)²` as `σ → 0+`. -/
theorem tendsto_gaussBarrierOverlap_div_sigma (n : ℕ) :
    Tendsto (fun σ ↦ gaussBarrierOverlap σ n / (Real.sqrt (2 * Real.pi) * σ))
      (𝓝[>] 0) (𝓝 (TauCeti.hermiteFunction n 0 ^ 2)) := by
  set C := SchwartzMap.seminorm ℝ 0 0 (TauCeti.hermiteSchwartzMap n)
  let F : ℝ → ℝ → ℝ := fun σ y ↦
    Real.exp (-(y ^ 2 / 2)) * TauCeti.hermiteFunction n (σ * y) ^ 2
  have hF_meas : ∀ σ, AEStronglyMeasurable (F σ) volume := fun σ ↦
    ((Real.continuous_exp.comp (((continuous_id.pow 2).div_const 2).neg)).mul
      (((TauCeti.continuous_hermiteFunction n).comp
        (continuous_const.mul continuous_id)).pow 2)).aestronglyMeasurable
  have hF_lim : ∀ y, Tendsto (fun σ ↦ F σ y) (𝓝[>] 0)
      (𝓝 (Real.exp (-(y ^ 2 / 2)) * TauCeti.hermiteFunction n 0 ^ 2)) := fun y ↦ by
    have hlin : Tendsto (fun σ : ℝ ↦ σ * y) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.mul_const y).tendsto 0).mono_left nhdsWithin_le_nhds
    exact Tendsto.const_mul _ (((TauCeti.continuous_hermiteFunction n).continuousAt.tendsto.comp
      hlin).pow 2)
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ C ^ 2 * Real.exp (-(y ^ 2 / 2))) (.of_forall hF_meas)
    (.of_forall fun σ ↦ .of_forall fun y ↦ by
      dsimp only [F]
      rw [Real.norm_of_nonneg (by positivity), mul_comm (C ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hy : |TauCeti.hermiteFunction n (σ * y)| ≤ C := by
        simpa [Real.norm_eq_abs, TauCeti.hermiteSchwartzMap_apply] using
          SchwartzMap.norm_le_seminorm ℝ (TauCeti.hermiteSchwartzMap n) (σ * y)
      have ⟨h1, h2⟩ := abs_le.mp hy
      exact sq_le_sq' h1 h2)
    (by convert (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (C ^ 2)
          using 1; ext y; ring_nf)
    (.of_forall hF_lim)
  have hgauss : ∫ y : ℝ, Real.exp (-(y ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
    rw [show (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) =
        fun y : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * y ^ 2) from
      funext fun y ↦ congrArg Real.exp (by ring)]
    rw [integral_gaussian (1 / 2 : ℝ)]
    congr 1
    ring
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [integral_mul_const, hgauss] at hdom
  have hdiv := hdom.div_const (Real.sqrt (2 * Real.pi))
  rw [mul_div_cancel_left₀ _ hpi] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  have hσ0 := hσ.ne'
  have hcov : ∫ y : ℝ, F σ y = σ⁻¹ * gaussBarrierOverlap σ n := by
    have h := Measure.integral_comp_mul_left (fun x : ℝ ↦
      Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * TauCeti.hermiteFunction n x ^ 2) σ
    rw [show (fun y : ℝ ↦ Real.exp (-((σ * y) ^ 2 / (2 * σ ^ 2))) *
        TauCeti.hermiteFunction n (σ * y) ^ 2) = F σ from funext fun y ↦ by
      simp only [F]; congr 2; field_simp] at h
    rw [h, smul_eq_mul, abs_of_pos (inv_pos.mpr hσ), gaussBarrierOverlap_apply]
  rw [hcov]; field_simp

/-- For every odd Hermite eigenstate `n = 2k + 1`, the barrier overlap is `o(σ)` as `σ → 0+`. -/
theorem tendsto_gaussBarrierOverlap_div_sigma_odd (k : ℕ) :
    Tendsto (fun σ ↦ gaussBarrierOverlap σ (2 * k + 1) / σ) (𝓝[>] 0) (𝓝 0) := by
  have h0 : TauCeti.hermiteFunction (2 * k + 1) 0 = 0 := by
    have h := TauCeti.hermiteFunction_neg (2 * k + 1) 0; simp [pow_add, pow_mul] at h; linarith
  have ht := (tendsto_gaussBarrierOverlap_div_sigma (2 * k + 1)).const_mul (Real.sqrt (2 * Real.pi))
  rw [h0, zero_pow two_ne_zero, mul_zero] at ht
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  exact ht.congr fun σ ↦ by field_simp

/-! ## General Parity-Doublet Non-Hermitian Tunnelling Dynamics -/

/-- Equal superposition of a symmetric/antisymmetric eigenstate doublet `(ψ_S, ψ_A)`. -/
noncomputable def doubletState (ψ_S ψ_A : ℝ → ℂ) (E_S E_A : ℂ) (t x : ℝ) : ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) * (Complex.exp (-Complex.I * E_S * (t : ℂ)) * ψ_S x +
    Complex.exp (-Complex.I * E_A * (t : ℂ)) * ψ_A x)

theorem doubletState_def : doubletState = fun (ψ_S ψ_A : ℝ → ℂ) (E_S E_A : ℂ) (t x : ℝ) ↦
    ((Real.sqrt 2)⁻¹ : ℂ) * (Complex.exp (-Complex.I * E_S * (t : ℂ)) * ψ_S x +
      Complex.exp (-Complex.I * E_A * (t : ℂ)) * ψ_A x) := by
  funext ψ_S ψ_A E_S E_A t x; rw [doubletState]

@[simp] theorem doubletState_apply (ψ_S ψ_A : ℝ → ℂ) (E_S E_A : ℂ) (t x : ℝ) :
    doubletState ψ_S ψ_A E_S E_A t x = ((Real.sqrt 2)⁻¹ : ℂ) *
      (Complex.exp (-Complex.I * E_S * (t : ℂ)) * ψ_S x +
        Complex.exp (-Complex.I * E_A * (t : ℂ)) * ψ_A x) := by rw [doubletState]

/-- Right-half population `P_R(t) = ∫_{0..∞} ‖ψ(t, x)‖² dx` of the parity doublet. -/
noncomputable def doubletRightPop (ψ_S ψ_A : ℝ → ℂ) (E_S E_A : ℂ) (t : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), ‖doubletState ψ_S ψ_A E_S E_A t x‖ ^ 2

theorem doubletRightPop_def : doubletRightPop = fun ψ_S ψ_A E_S E_A t ↦
    ∫ x in Ioi (0 : ℝ), ‖doubletState ψ_S ψ_A E_S E_A t x‖ ^ 2 := by
  funext ψ_S ψ_A E_S E_A t; rw [doubletRightPop]

@[simp] theorem doubletRightPop_apply (ψ_S ψ_A : ℝ → ℂ) (E_S E_A : ℂ) (t : ℝ) :
    doubletRightPop ψ_S ψ_A E_S E_A t =
      ∫ x in Ioi (0 : ℝ), ‖doubletState ψ_S ψ_A E_S E_A t x‖ ^ 2 := by rw [doubletRightPop]

/-- Left-half population `P_L(t) = ∫_{-∞..0} ‖ψ(t, x)‖² dx` of the parity doublet. -/
noncomputable def doubletLeftPop (ψ_S ψ_A : ℝ → ℂ) (E_S E_A : ℂ) (t : ℝ) : ℝ :=
  ∫ x in Iio (0 : ℝ), ‖doubletState ψ_S ψ_A E_S E_A t x‖ ^ 2

theorem doubletLeftPop_def : doubletLeftPop = fun ψ_S ψ_A E_S E_A t ↦
    ∫ x in Iio (0 : ℝ), ‖doubletState ψ_S ψ_A E_S E_A t x‖ ^ 2 := by
  funext ψ_S ψ_A E_S E_A t; rw [doubletLeftPop]

@[simp] theorem doubletLeftPop_apply (ψ_S ψ_A : ℝ → ℂ) (E_S E_A : ℂ) (t : ℝ) :
    doubletLeftPop ψ_S ψ_A E_S E_A t =
      ∫ x in Iio (0 : ℝ), ‖doubletState ψ_S ψ_A E_S E_A t x‖ ^ 2 := by rw [doubletLeftPop]

/-- Total `L²` norm squared `N(t) = ∫_{-∞}^∞ ‖ψ(t, x)‖² dx` of the parity doublet. -/
noncomputable def doubletTotalNorm (ψ_S ψ_A : ℝ → ℂ) (E_S E_A : ℂ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, ‖doubletState ψ_S ψ_A E_S E_A t x‖ ^ 2

theorem doubletTotalNorm_def : doubletTotalNorm = fun ψ_S ψ_A E_S E_A t ↦
    ∫ x : ℝ, ‖doubletState ψ_S ψ_A E_S E_A t x‖ ^ 2 := by
  funext ψ_S ψ_A E_S E_A t; rw [doubletTotalNorm]

@[simp] theorem doubletTotalNorm_apply (ψ_S ψ_A : ℝ → ℂ) (E_S E_A : ℂ) (t : ℝ) :
    doubletTotalNorm ψ_S ψ_A E_S E_A t =
      ∫ x : ℝ, ‖doubletState ψ_S ψ_A E_S E_A t x‖ ^ 2 := by rw [doubletTotalNorm]

private lemma integral_Iio_eq_Ioi_of_even_norm {ψ : ℝ → ℂ} (hpar : ∀ x, ‖ψ (-x)‖ = ‖ψ x‖) :
    ∫ x in Iio (0 : ℝ), ‖ψ x‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ‖ψ x‖ ^ 2 := by
  rw [← integral_Iic_eq_integral_Iio,
    show ∫ x in Iic (0 : ℝ), ‖ψ x‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ‖ψ (-x)‖ ^ 2 from by
      simpa only [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) (fun x ↦ ‖ψ x‖ ^ 2)).symm]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [hpar]

private lemma integral_Ioi_norm_sq_eq_half {ψ : ℝ → ℂ}
    (h_int : Integrable (fun x ↦ ‖ψ x‖ ^ 2) volume) (h_one : ∫ x : ℝ, ‖ψ x‖ ^ 2 = 1)
    (hpar : ∀ x, ‖ψ (-x)‖ = ‖ψ x‖) : ∫ x in Ioi (0 : ℝ), ‖ψ x‖ ^ 2 = 1 / 2 := by
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi h_int
  rw [compl_Ioi, integral_Iic_eq_integral_Iio, integral_Iio_eq_Ioi_of_even_norm hpar,
    h_one] at hsplit; linarith

private lemma integral_Iio_cross_eq_neg_Ioi {ψ_S ψ_A : ℝ → ℂ}
    (heven : ∀ x, ψ_S (-x) = ψ_S x) (hodd : ∀ x, ψ_A (-x) = -ψ_A x) :
    ∫ x in Iio (0 : ℝ), starRingEnd ℂ (ψ_S x) * ψ_A x =
      -∫ x in Ioi (0 : ℝ), starRingEnd ℂ (ψ_S x) * ψ_A x := by
  rw [← integral_Iic_eq_integral_Iio, show ∫ x in Iic (0 : ℝ), starRingEnd ℂ (ψ_S x) * ψ_A x =
      ∫ x in Ioi (0 : ℝ), starRingEnd ℂ (ψ_S (-x)) * ψ_A (-x) from by
      simpa only [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ)
        (fun x ↦ starRingEnd ℂ (ψ_S x) * ψ_A x)).symm, ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [heven, hodd]; ring

private lemma norm_sq_cexp_neg_I_mul (E : ℂ) (t : ℝ) :
    ‖Complex.exp (-Complex.I * E * (t : ℂ))‖ ^ 2 = Real.exp (2 * E.im * t) := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul]; congr 1; simp [Complex.mul_re]; ring

private lemma conj_cexp_neg_I_mul_mul (E_S E_A : ℂ) (t : ℝ) :
    starRingEnd ℂ (Complex.exp (-Complex.I * E_S * (t : ℂ))) *
        Complex.exp (-Complex.I * E_A * (t : ℂ)) =
      ((Real.exp ((E_S.im + E_A.im) * t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((E_S - E_A).re * t : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; apply Complex.ext <;> [simp [Complex.mul_re]; simp [Complex.mul_im]] <;> ring

private lemma norm_sq_doublet_pointwise (ψ_S ψ_A : ℝ → ℂ) (E_S E_A : ℂ) (t x : ℝ) :
    ‖doubletState ψ_S ψ_A E_S E_A t x‖ ^ 2 =
      (1 / 2 : ℝ) * (Real.exp (2 * E_S.im * t) * ‖ψ_S x‖ ^ 2 +
        Real.exp (2 * E_A.im * t) * ‖ψ_A x‖ ^ 2) +
        (starRingEnd ℂ (Complex.exp (-Complex.I * E_S * (t : ℂ))) *
          Complex.exp (-Complex.I * E_A * (t : ℂ)) *
          (starRingEnd ℂ (ψ_S x) * ψ_A x)).re := by
  set a := Complex.exp (-Complex.I * E_S * (t : ℂ))
  set b := Complex.exp (-Complex.I * E_A * (t : ℂ))
  have hsqrt2 : ‖((Real.sqrt 2)⁻¹ : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num), one_div]
  have hre : ‖a * ψ_S x + b * ψ_A x‖ ^ 2 =
      (starRingEnd ℂ (a * ψ_S x + b * ψ_A x) * (a * ψ_S x + b * ψ_A x)).re := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hcross : (starRingEnd ℂ (b * ψ_A x) * (a * ψ_S x) +
      starRingEnd ℂ (a * ψ_S x) * (b * ψ_A x)).re =
      2 * (starRingEnd ℂ a * b * (starRingEnd ℂ (ψ_S x) * ψ_A x)).re := by
    rw [show starRingEnd ℂ (b * ψ_A x) * (a * ψ_S x) =
        starRingEnd ℂ (starRingEnd ℂ a * b * (starRingEnd ℂ (ψ_S x) * ψ_A x)) by
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring,
      show starRingEnd ℂ (a * ψ_S x) * (b * ψ_A x) =
        starRingEnd ℂ a * b * (starRingEnd ℂ (ψ_S x) * ψ_A x) by simp only [map_mul]; ring,
      Complex.add_re, Complex.conj_re, two_mul]
  rw [doubletState_apply, norm_mul, mul_pow, hsqrt2, hre, show starRingEnd ℂ (a * ψ_S x +
      b * ψ_A x) * (a * ψ_S x + b * ψ_A x) = starRingEnd ℂ (a * ψ_S x) * (a * ψ_S x) +
        starRingEnd ℂ (b * ψ_A x) * (b * ψ_A x) + (starRingEnd ℂ (b * ψ_A x) * (a * ψ_S x) +
        starRingEnd ℂ (a * ψ_S x) * (b * ψ_A x)) by simp only [map_add]; ring,
    Complex.add_re, Complex.add_re, Complex.conj_mul', Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re, norm_mul, mul_pow,
    norm_sq_cexp_neg_I_mul, norm_mul, mul_pow, norm_sq_cexp_neg_I_mul, hcross]; ring

private lemma doublet_relax_ratio_bound (E_S E_A c : ℂ) (t : ℝ) :
    |Real.exp ((E_S.im + E_A.im) * t) *
        (Complex.exp (Complex.I * (((E_S - E_A).re * t : ℝ) : ℂ)) * c).re /
          ((Real.exp (2 * E_S.im * t) + Real.exp (2 * E_A.im * t)) / 2)| ≤
      2 * ‖c‖ * Real.exp (-|E_S.im - E_A.im| * t) := by
  have hNpos : 0 < (Real.exp (2 * E_S.im * t) + Real.exp (2 * E_A.im * t)) / 2 := by positivity
  have hcre : |(Complex.exp (Complex.I * (((E_S - E_A).re * t : ℝ) : ℂ)) * c).re| ≤ ‖c‖ := by
    calc |(Complex.exp (Complex.I * (((E_S - E_A).re * t : ℝ) : ℂ)) * c).re|
        ≤ ‖Complex.exp (Complex.I * (((E_S - E_A).re * t : ℝ) : ℂ)) * c‖ :=
          Complex.abs_re_le_norm _
      _ = ‖c‖ := by rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hexp_ge : Real.exp (2 * max E_S.im E_A.im * t) / 2 ≤
      (Real.exp (2 * E_S.im * t) + Real.exp (2 * E_A.im * t)) / 2 := by
    rcases le_total E_S.im E_A.im with h | h
    · rw [max_eq_right h]; linarith [Real.exp_pos (2 * E_S.im * t)]
    · rw [max_eq_left h]; linarith [Real.exp_pos (2 * E_A.im * t)]
  have hexp_id : (E_S.im + E_A.im) * t - 2 * max E_S.im E_A.im * t = -|E_S.im - E_A.im| * t := by
    rcases le_total E_S.im E_A.im with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hdiv : Real.exp ((E_S.im + E_A.im) * t) /
      ((Real.exp (2 * E_S.im * t) + Real.exp (2 * E_A.im * t)) / 2) ≤
      2 * Real.exp (-|E_S.im - E_A.im| * t) :=
    (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hexp_ge).trans_eq
      (by rw [← hexp_id, Real.exp_sub]; ring)
  rw [abs_div, abs_of_pos hNpos, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp ((E_S.im + E_A.im) * t) *
        |(Complex.exp (Complex.I * (((E_S - E_A).re * t : ℝ) : ℂ)) * c).re| /
          ((Real.exp (2 * E_S.im * t) + Real.exp (2 * E_A.im * t)) / 2)
      ≤ ‖c‖ * (Real.exp ((E_S.im + E_A.im) * t) /
          ((Real.exp (2 * E_S.im * t) + Real.exp (2 * E_A.im * t)) / 2)) := by
        rw [← mul_div_assoc, mul_comm (Real.exp _)]; gcongr
    _ ≤ 2 * ‖c‖ * Real.exp (-|E_S.im - E_A.im| * t) := by
        calc ‖c‖ * _ ≤ ‖c‖ * (2 * Real.exp (-|E_S.im - E_A.im| * t)) := by gcongr
          _ = _ := by ring

private lemma abs_doubletPop_div_sub_half_aux (s : ℝ) {P N : ℝ} (hN : 0 < N)
    (E_S E_A c : ℂ) (t : ℝ)
    (hP : P = N / 2 + s * (Real.exp ((E_S.im + E_A.im) * t) *
      (Complex.exp (Complex.I * (((E_S - E_A).re * t : ℝ) : ℂ)) * c).re))
    (hNeq : N = (Real.exp (2 * E_S.im * t) + Real.exp (2 * E_A.im * t)) / 2) (hs : |s| = 1) :
    |P / N - 1 / 2| ≤ 2 * ‖c‖ * Real.exp (-|E_S.im - E_A.im| * t) := by
  have hNne : N ≠ 0 := hN.ne'
  rw [hP, show (N / 2 + s * (Real.exp ((E_S.im + E_A.im) * t) *
      (Complex.exp (Complex.I * (((E_S - E_A).re * t : ℝ) : ℂ)) * c).re)) / N - 1 / 2 =
    s * (Real.exp ((E_S.im + E_A.im) * t) * (Complex.exp (Complex.I *
      (((E_S - E_A).re * t : ℝ) : ℂ)) * c).re / N) by field_simp; ring,
    abs_mul, hs, one_mul, hNeq]
  exact doublet_relax_ratio_bound E_S E_A c t

private lemma tendsto_doublet_div_aux {E_S E_A c : ℂ} (hne : E_S.im ≠ E_A.im) {f : ℝ → ℝ}
    (hb : ∀ t, |f t - 1 / 2| ≤ 2 * ‖c‖ * Real.exp (-|E_S.im - E_A.im| * t)) :
    Tendsto f atTop (𝓝 (1 / 2)) := by
  have hneg : -|E_S.im - E_A.im| < 0 := neg_lt_zero.mpr (abs_pos.mpr (sub_ne_zero.mpr hne))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hb t) ?_
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)).const_mul _

section ParityDoublet

variable {ψ_S ψ_A : ℝ → ℂ}
  (hSm : AEStronglyMeasurable ψ_S volume) (hAm : AEStronglyMeasurable ψ_A volume)
  (hS_int : Integrable (fun x ↦ ‖ψ_S x‖ ^ 2) volume)
  (hA_int : Integrable (fun x ↦ ‖ψ_A x‖ ^ 2) volume)
  (hS_one : ∫ x : ℝ, ‖ψ_S x‖ ^ 2 = 1) (hA_one : ∫ x : ℝ, ‖ψ_A x‖ ^ 2 = 1)
  (heven : ∀ x, ψ_S (-x) = ψ_S x) (hodd : ∀ x, ψ_A (-x) = -ψ_A x)

include hSm hAm hS_int hA_int

private lemma doublet_setIntegral_eq (E_S E_A : ℂ) (t : ℝ) (s : Set ℝ) :
    ∫ x in s, ‖doubletState ψ_S ψ_A E_S E_A t x‖ ^ 2 =
      (1 / 2 : ℝ) * (Real.exp (2 * E_S.im * t) * (∫ x in s, ‖ψ_S x‖ ^ 2) +
        Real.exp (2 * E_A.im * t) * (∫ x in s, ‖ψ_A x‖ ^ 2)) +
      Real.exp ((E_S.im + E_A.im) * t) *
        (Complex.exp (Complex.I * (((E_S - E_A).re * t : ℝ) : ℂ)) *
          ∫ x in s, starRingEnd ℂ (ψ_S x) * ψ_A x).re := by
  have hc_int := integrable_star_mul_of_sq hSm hAm hS_int hA_int
  set α := starRingEnd ℂ (Complex.exp (-Complex.I * E_S * (t : ℂ))) *
    Complex.exp (-Complex.I * E_A * (t : ℂ))
  have h1 : Integrable (fun x ↦ (1 / 2 : ℝ) * (Real.exp (2 * E_S.im * t) * ‖ψ_S x‖ ^ 2 +
      Real.exp (2 * E_A.im * t) * ‖ψ_A x‖ ^ 2)) volume :=
    ((hS_int.const_mul _).add (hA_int.const_mul _)).const_mul _
  have h2 : Integrable (fun x ↦ (α * (starRingEnd ℂ (ψ_S x) * ψ_A x)).re) volume := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.integrable_comp (hc_int.const_mul α)
  have him := integral_re (𝕜 := ℂ) ((hc_int.const_mul α).integrableOn (s := s))
  change ∫ x in s, (α * (starRingEnd ℂ (ψ_S x) * ψ_A x)).re =
    (∫ x in s, α * (starRingEnd ℂ (ψ_S x) * ψ_A x)).re at him
  rw [funext (norm_sq_doublet_pointwise ψ_S ψ_A E_S E_A t),
    integral_add h1.integrableOn h2.integrableOn,
    integral_const_mul, integral_add (hS_int.integrableOn.const_mul _)
      (hA_int.integrableOn.const_mul _),
    integral_const_mul, integral_const_mul, him, integral_const_mul]
  dsimp only [α]; rw [conj_cexp_neg_I_mul_mul, mul_assoc (Real.exp ((E_S.im + E_A.im) * t) : ℂ),
    Complex.re_ofReal_mul]

include hS_one hA_one heven hodd

/-- Exact total norm squared `N(t) = (exp(2 Im(E_S) t) + exp(2 Im(E_A) t)) / 2`. -/
theorem doubletTotalNorm_eq (E_S E_A : ℂ) (t : ℝ) :
    doubletTotalNorm ψ_S ψ_A E_S E_A t =
      (Real.exp (2 * E_S.im * t) + Real.exp (2 * E_A.im * t)) / 2 := by
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (integrable_star_mul_of_sq hSm hAm hS_int hA_int)
  rw [compl_Ioi, integral_Iic_eq_integral_Iio, integral_Iio_cross_eq_neg_Ioi heven hodd,
    add_neg_cancel] at hsplit
  rw [doubletTotalNorm_apply, ← setIntegral_univ,
    doublet_setIntegral_eq hSm hAm hS_int hA_int E_S E_A t univ, setIntegral_univ,
    setIntegral_univ, setIntegral_univ, hS_one, hA_one, ← hsplit, mul_zero, Complex.zero_re,
    mul_zero, add_zero]; ring

/-- When `Im(E_S) < 0` and `Im(E_A) < 0`, the total probability norm decays to `0` as `t → ∞`. -/
theorem doubletTotalNorm_tendsto_zero {E_S E_A : ℂ} (hES : E_S.im < 0) (hEA : E_A.im < 0) :
    Tendsto (doubletTotalNorm ψ_S ψ_A E_S E_A) atTop (𝓝 0) := by
  rw [show doubletTotalNorm ψ_S ψ_A E_S E_A =
      fun t ↦ (Real.exp (2 * E_S.im * t) + Real.exp (2 * E_A.im * t)) / 2 from
    funext (doubletTotalNorm_eq hSm hAm hS_int hA_int hS_one hA_one heven hodd E_S E_A)]
  have h1 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (by linarith : 2 * E_S.im < 0))
  have h2 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (by linarith : 2 * E_A.im < 0))
  simpa using (h1.add h2).div_const 2

/-- Exact formula for the right-half population `P_R(t)`. -/
theorem doubletRightPop_eq (E_S E_A : ℂ) (t : ℝ) :
    doubletRightPop ψ_S ψ_A E_S E_A t = doubletTotalNorm ψ_S ψ_A E_S E_A t / 2 +
      Real.exp ((E_S.im + E_A.im) * t) *
        (Complex.exp (Complex.I * (((E_S - E_A).re * t : ℝ) : ℂ)) *
          ∫ x in Ioi (0 : ℝ), starRingEnd ℂ (ψ_S x) * ψ_A x).re := by
  rw [doubletRightPop_apply, doublet_setIntegral_eq hSm hAm hS_int hA_int E_S E_A t (Ioi 0),
    integral_Ioi_norm_sq_eq_half hS_int hS_one (fun x ↦ by rw [heven]),
    integral_Ioi_norm_sq_eq_half hA_int hA_one (fun x ↦ by rw [hodd, norm_neg]),
    doubletTotalNorm_eq hSm hAm hS_int hA_int hS_one hA_one heven hodd]; ring

/-- Exact formula for the left-half population `P_L(t)`. -/
theorem doubletLeftPop_eq (E_S E_A : ℂ) (t : ℝ) :
    doubletLeftPop ψ_S ψ_A E_S E_A t = doubletTotalNorm ψ_S ψ_A E_S E_A t / 2 -
      Real.exp ((E_S.im + E_A.im) * t) *
        (Complex.exp (Complex.I * (((E_S - E_A).re * t : ℝ) : ℂ)) *
          ∫ x in Ioi (0 : ℝ), starRingEnd ℂ (ψ_S x) * ψ_A x).re := by
  rw [doubletLeftPop_apply, doublet_setIntegral_eq hSm hAm hS_int hA_int E_S E_A t (Iio 0),
    integral_Iio_eq_Ioi_of_even_norm (fun x ↦ by rw [heven]),
    integral_Iio_eq_Ioi_of_even_norm (fun x ↦ by rw [hodd, norm_neg]),
    integral_Ioi_norm_sq_eq_half hS_int hS_one (fun x ↦ by rw [heven]),
    integral_Ioi_norm_sq_eq_half hA_int hA_one (fun x ↦ by rw [hodd, norm_neg]),
    integral_Iio_cross_eq_neg_Ioi heven hodd, mul_neg, Complex.neg_re,
    doubletTotalNorm_eq hSm hAm hS_int hA_int hS_one hA_one heven hodd]; ring

/-- Conservation identity `P_R(t) + P_L(t) = N(t)`. -/
theorem doubletRightPop_add_leftPop (E_S E_A : ℂ) (t : ℝ) :
    doubletRightPop ψ_S ψ_A E_S E_A t + doubletLeftPop ψ_S ψ_A E_S E_A t =
      doubletTotalNorm ψ_S ψ_A E_S E_A t := by
  rw [doubletRightPop_eq hSm hAm hS_int hA_int hS_one hA_one heven hodd,
    doubletLeftPop_eq hSm hAm hS_int hA_int hS_one hA_one heven hodd]; ring

/-- Exponential relaxation bound on `|P_R(t)/N(t) - 1/2|` with rate `|Im(E_S) - Im(E_A)|`. -/
theorem abs_doubletRightPop_div_sub_half_le (E_S E_A : ℂ) (t : ℝ) :
    |doubletRightPop ψ_S ψ_A E_S E_A t / doubletTotalNorm ψ_S ψ_A E_S E_A t - 1 / 2| ≤
      2 * ‖∫ x in Ioi (0 : ℝ), starRingEnd ℂ (ψ_S x) * ψ_A x‖ *
        Real.exp (-|E_S.im - E_A.im| * t) := by
  have hN := doubletTotalNorm_eq hSm hAm hS_int hA_int hS_one hA_one heven hodd E_S E_A t
  refine abs_doubletPop_div_sub_half_aux 1 (by rw [hN]; positivity) E_S E_A _ t ?_ hN (by norm_num)
  rw [doubletRightPop_eq hSm hAm hS_int hA_int hS_one hA_one heven hodd E_S E_A t, one_mul]

/-- Exponential relaxation bound on `|P_L(t)/N(t) - 1/2|` with rate `|Im(E_S) - Im(E_A)|`. -/
theorem abs_doubletLeftPop_div_sub_half_le (E_S E_A : ℂ) (t : ℝ) :
    |doubletLeftPop ψ_S ψ_A E_S E_A t / doubletTotalNorm ψ_S ψ_A E_S E_A t - 1 / 2| ≤
      2 * ‖∫ x in Ioi (0 : ℝ), starRingEnd ℂ (ψ_S x) * ψ_A x‖ *
        Real.exp (-|E_S.im - E_A.im| * t) := by
  have hN := doubletTotalNorm_eq hSm hAm hS_int hA_int hS_one hA_one heven hodd E_S E_A t
  refine abs_doubletPop_div_sub_half_aux (-1) (by rw [hN]; positivity) E_S E_A _ t ?_ hN
    (by norm_num)
  rw [doubletLeftPop_eq hSm hAm hS_int hA_int hS_one hA_one heven hodd E_S E_A t]; ring

/-- Equilibration `P_R(t) / N(t) → 1 / 2` as `t → ∞` when `Im(E_S) ≠ Im(E_A)`. -/
theorem tendsto_doubletRightPop_div_totalNorm {E_S E_A : ℂ} (hne : E_S.im ≠ E_A.im) :
    Tendsto (fun t ↦ doubletRightPop ψ_S ψ_A E_S E_A t / doubletTotalNorm ψ_S ψ_A E_S E_A t)
      atTop (𝓝 (1 / 2)) :=
  tendsto_doublet_div_aux hne (abs_doubletRightPop_div_sub_half_le hSm hAm hS_int hA_int
    hS_one hA_one heven hodd E_S E_A)

/-- Equilibration `P_L(t) / N(t) → 1 / 2` as `t → ∞` when `Im(E_S) ≠ Im(E_A)`. -/
theorem tendsto_doubletLeftPop_div_totalNorm {E_S E_A : ℂ} (hne : E_S.im ≠ E_A.im) :
    Tendsto (fun t ↦ doubletLeftPop ψ_S ψ_A E_S E_A t / doubletTotalNorm ψ_S ψ_A E_S E_A t)
      atTop (𝓝 (1 / 2)) :=
  tendsto_doublet_div_aux hne (abs_doubletLeftPop_div_sub_half_le hSm hAm hS_int hA_int
    hS_one hA_one heven hodd E_S E_A)

end ParityDoublet

/-- Non-vacuity witness: normalized ground and first-excited Hermite eigenstates relax to `1/2`. -/
theorem tendsto_hermiteDoublet_rightPop_div_totalNorm {E_S E_A : ℂ} (hne : E_S.im ≠ E_A.im) :
    Tendsto (fun t ↦
      doubletRightPop (fun x ↦ (TauCeti.hermiteFunction 0 x : ℂ))
        (fun x ↦ (TauCeti.hermiteFunction 1 x : ℂ)) E_S E_A t /
      doubletTotalNorm (fun x ↦ (TauCeti.hermiteFunction 0 x : ℂ))
        (fun x ↦ (TauCeti.hermiteFunction 1 x : ℂ)) E_S E_A t) atTop (𝓝 (1 / 2)) := by
  have h0reg := isRegularTrapState_hermite 0; have h1reg := isRegularTrapState_hermite 1
  have hint : ∀ k, ∫ x : ℝ, ‖(TauCeti.hermiteFunction k x : ℂ)‖ ^ 2 = 1 := fun k ↦
    (integral_congr_ae (.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq])).trans
        (by simpa using TauCeti.integral_hermiteFunction_mul_hermiteFunction k k)
  exact tendsto_doubletRightPop_div_totalNorm h0reg.1.continuous.aestronglyMeasurable
    h1reg.1.continuous.aestronglyMeasurable h0reg.2.1 h1reg.2.1 (hint 0) (hint 1)
    (fun x ↦ by simp [TauCeti.hermiteFunction_neg])
    (fun x ↦ by simp [TauCeti.hermiteFunction_neg]) hne

/-! ## Paraxial Multimode Waveguide Model -/

/-- Effective complex potential `V_eff(x) = -(n_s² - n(x)²) / (2 n_s)` in the paraxial regime. -/
noncomputable def waveguideEffectivePotential (ns : ℝ) (n : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ns : ℂ) ^ 2 - n x ^ 2) / (2 * (ns : ℂ))

theorem waveguideEffectivePotential_def : waveguideEffectivePotential =
    fun (ns : ℝ) (n : ℝ → ℂ) (x : ℝ) ↦ -((ns : ℂ) ^ 2 - n x ^ 2) / (2 * (ns : ℂ)) := by
  funext ns n x; rw [waveguideEffectivePotential]

@[simp] theorem waveguideEffectivePotential_apply (ns : ℝ) (n : ℝ → ℂ) (x : ℝ) :
    waveguideEffectivePotential ns n x = -((ns : ℂ) ^ 2 - n x ^ 2) / (2 * (ns : ℂ)) := by
  rw [waveguideEffectivePotential]

/-- Paraxial waveguide differential operator on transverse field envelopes `ψ(x)`. -/
noncomputable def waveguideOp (lambdabar ns : ℝ) (n : ℝ → ℂ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((lambdabar : ℂ) ^ 2 / (2 * (ns : ℂ))) * deriv (deriv ψ) x -
    ((ns : ℂ) ^ 2 - n x ^ 2) / (2 * (ns : ℂ)) * ψ x

theorem waveguideOp_def : waveguideOp = fun (lambdabar ns : ℝ) (n : ℝ → ℂ) (ψ : ℝ → ℂ) (x : ℝ) ↦
    -((lambdabar : ℂ) ^ 2 / (2 * (ns : ℂ))) * deriv (deriv ψ) x -
      ((ns : ℂ) ^ 2 - n x ^ 2) / (2 * (ns : ℂ)) * ψ x := by
  funext lambdabar ns n ψ x; rw [waveguideOp]

@[simp] theorem waveguideOp_apply (lambdabar ns : ℝ) (n : ℝ → ℂ) (ψ : ℝ → ℂ) (x : ℝ) :
    waveguideOp lambdabar ns n ψ x = -((lambdabar : ℂ) ^ 2 / (2 * (ns : ℂ))) *
      deriv (deriv ψ) x - ((ns : ℂ) ^ 2 - n x ^ 2) / (2 * (ns : ℂ)) * ψ x := by rw [waveguideOp]

/-- Equivalence between `waveguideOp` and a 1D Schrödinger operator with `V_eff`. -/
theorem waveguideOp_eq_schrodinger (lambdabar ns : ℝ) (n : ℝ → ℂ) (ψ : ℝ → ℂ) (x : ℝ) :
    waveguideOp lambdabar ns n ψ x = -((lambdabar : ℂ) ^ 2 / (2 * (ns : ℂ))) *
      deriv (deriv ψ) x + waveguideEffectivePotential ns n x * ψ x := by
  simp only [waveguideOp_apply, waveguideEffectivePotential_apply]; ring

/-- Imaginary part of the effective waveguide potential equals `Re(n(x)) Im(n(x)) / n_s`. -/
theorem im_waveguideEffectivePotential (ns : ℝ) (n : ℝ → ℂ) (x : ℝ) :
    (waveguideEffectivePotential ns n x).im = (n x).re * (n x).im / ns := by
  rw [waveguideEffectivePotential_apply, div_eq_mul_inv,
    show (2 * (ns : ℂ))⁻¹ = (((2 * ns)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  simp only [Complex.neg_im, Complex.sub_im, pow_two, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re]; ring

/-- Non-positivity of `Im(V_eff)` for `Re(n) ≥ 0`, `Im(n) ≤ 0`, and `n_s > 0`. -/
theorem im_waveguideEffectivePotential_nonpos {ns : ℝ} (hns : 0 < ns) {n : ℝ → ℂ} {x : ℝ}
    (hre : 0 ≤ (n x).re) (him : (n x).im ≤ 0) : (waveguideEffectivePotential ns n x).im ≤ 0 := by
  rw [im_waveguideEffectivePotential]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hre him) hns.le

/-- Strict negativity of `Im(V_eff)` where `Re(n) > 0`, `Im(n) < 0`, and `n_s > 0`. -/
theorem im_waveguideEffectivePotential_neg {ns : ℝ} (hns : 0 < ns) {n : ℝ → ℂ} {x : ℝ}
    (hre : 0 < (n x).re) (him : (n x).im < 0) : (waveguideEffectivePotential ns n x).im < 0 := by
  rw [im_waveguideEffectivePotential]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hre him) hns

/-- Symmetric three-region waveguide refractive index profile (width `2 * halfWidth`, absorbing
core `2 * halfAbs`). -/
noncomputable def waveguideRefractiveIndex (ns nwg γ_abs halfWidth halfAbs x : ℝ) : ℂ :=
  ((if |x| ≤ halfWidth then nwg else ns : ℝ) : ℂ) -
    Complex.I * ((if |x| < halfAbs then γ_abs else 0 : ℝ) : ℂ)

theorem waveguideRefractiveIndex_def : waveguideRefractiveIndex =
    fun (ns nwg γ_abs halfWidth halfAbs x : ℝ) ↦ ((if |x| ≤ halfWidth then nwg else ns : ℝ) : ℂ) -
      Complex.I * ((if |x| < halfAbs then γ_abs else 0 : ℝ) : ℂ) := by
  funext ns nwg γ_abs halfWidth halfAbs x; rw [waveguideRefractiveIndex]

@[simp] theorem waveguideRefractiveIndex_apply (ns nwg γ_abs halfWidth halfAbs x : ℝ) :
    waveguideRefractiveIndex ns nwg γ_abs halfWidth halfAbs x =
      ((if |x| ≤ halfWidth then nwg else ns : ℝ) : ℂ) -
        Complex.I * ((if |x| < halfAbs then γ_abs else 0 : ℝ) : ℂ) := by
  rw [waveguideRefractiveIndex]

/-- The three-region waveguide refractive index profile is symmetric under `x ↦ -x`. -/
theorem waveguideRefractiveIndex_neg (ns nwg γ_abs halfWidth halfAbs x : ℝ) :
    waveguideRefractiveIndex ns nwg γ_abs halfWidth halfAbs (-x) =
      waveguideRefractiveIndex ns nwg γ_abs halfWidth halfAbs x := by
  simp only [waveguideRefractiveIndex_apply, abs_neg]

/-- Any symmetric refractive index profile `n(-x) = n(x)` yields a parity-invariant operator. -/
theorem waveguideOp_reflect_symmetric (lambdabar ns : ℝ) {n : ℝ → ℂ} (hn : ∀ y, n (-y) = n y)
    (ψ : ℝ → ℂ) (x : ℝ) :
    waveguideOp lambdabar ns n (fun y ↦ ψ (-y)) x = waveguideOp lambdabar ns n ψ (-x) := by
  simp only [waveguideOp_apply, deriv_deriv_comp_neg, hn]

/-- Everywhere non-positive imaginary potential for the three-region waveguide profile. -/
theorem im_waveguideEffectivePotential_profile_nonpos {ns nwg γ_abs halfWidth halfAbs : ℝ}
    (hns : 0 < ns) (hnwg : 0 ≤ nwg) (hγ : 0 ≤ γ_abs) (x : ℝ) :
    (waveguideEffectivePotential ns
      (waveguideRefractiveIndex ns nwg γ_abs halfWidth halfAbs) x).im ≤ 0 := by
  refine im_waveguideEffectivePotential_nonpos hns ?_ ?_
  · simp only [waveguideRefractiveIndex_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]; split_ifs <;> linarith
  · simp only [waveguideRefractiveIndex_apply, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re]; split_ifs <;> linarith

/-- Strictly negative imaginary potential in `(-halfAbs, halfAbs)` when `halfAbs ≤ halfWidth`. -/
theorem im_waveguideEffectivePotential_profile_neg {ns nwg γ_abs halfWidth halfAbs x : ℝ}
    (hns : 0 < ns) (hnwg : 0 < nwg) (hγ : 0 < γ_abs) (hle : halfAbs ≤ halfWidth)
    (hx : x ∈ Ioo (-halfAbs) halfAbs) :
    (waveguideEffectivePotential ns
      (waveguideRefractiveIndex ns nwg γ_abs halfWidth halfAbs) x).im = -(nwg * γ_abs / ns) ∧
      (waveguideEffectivePotential ns
        (waveguideRefractiveIndex ns nwg γ_abs halfWidth halfAbs) x).im < 0 := by
  have habs : |x| < halfAbs := abs_lt.mpr hx
  have hw : |x| ≤ halfWidth := (habs.trans_le hle).le
  have hre : (waveguideRefractiveIndex ns nwg γ_abs halfWidth halfAbs x).re = nwg := by
    simp [waveguideRefractiveIndex_apply, hw]
  have him : (waveguideRefractiveIndex ns nwg γ_abs halfWidth halfAbs x).im = -γ_abs := by
    simp [waveguideRefractiveIndex_apply, habs]
  refine ⟨by rw [im_waveguideEffectivePotential, hre, him]; ring,
    im_waveguideEffectivePotential_neg hns (by rw [hre]; exact hnwg)
      (by rw [him]; exact neg_lt_zero.mpr hγ)⟩

/-- Experimental LiNbO₃/SiN parameters (`n_s = 1.75`, `n_wg = 1.85`, `γ_abs = 0.0178`). -/
theorem waveguide_physicalProfile_lossy {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (waveguideEffectivePotential (7 / 4)
      (waveguideRefractiveIndex (7 / 4) (37 / 20) (89 / 5000) 6 1) x).im < 0 :=
  (im_waveguideEffectivePotential_profile_neg
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx).2

end Papers.arxiv_2608_16545
