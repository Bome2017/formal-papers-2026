module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Marta Reboiro, "Bounded
   Dyson maps and cavity-driven transitions in a time-dependent non-Hermitian spin-boson model",
   arXiv:2605.20019 (v2), https://arxiv.org/abs/2605.20019v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20019.Defs
public import Papers.arxiv_2605_20019.NonSqueezeSpectrum
public import Papers.arxiv_2605_20019.DysonMap
public import Papers.arxiv_2605_20019.PerturbationTheory
public import Papers.arxiv_2605_20019.TransitionDefs
import Papers.arxiv_2605_20019.EnergySpectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Perturbative Validity and Metric-Asymmetry Transition Control (§6.5–§6.6)

Formalizes Sections 6.5 and 6.6 of `MovingBoundRev.tex` under standard Lean axioms:
* §6.5 (`ExactPert.pdf`): linear amplitude and quadratic probability scaling in `χ₀`,
  Schrödinger norm conservation and unitarity bound `P ≤ 1`, breakdown of the first-order
  prediction for large `χ₀`, exact closed-form evaluation of the smooth-pulse resonance
  integral, and quantitative bounds at `A_b = 1, A_f = 0.4, α = 0.25, T_p = 50`.
* §6.6 (`Transdelta.pdf`, Table `gappeaks`): coupling norm `norm_coupling_delta` (`|g| = |α| e^δ`),
  representation invariance at fixed physical `g`, `Q`-sector conservation forbidding
  transitions from `δ(t)` alone when `χ = 0`, closed-form gap `Δ_0^{++}(δ)` and its strict
  monotonicity, exact derivative and strict anti-monotonicity of `B_0^{++}(δ)` and
  `B_0^{++}(δ)^2`, and quantitative bounds matching Table `gappeaks` and eq. (1075).
-/

public section
namespace Papers.arxiv_2605_20019

open MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ## 1. Validity of the First-Order Approximation (§6.5, Fig. `ExactPert.pdf`) -/
section FirstOrderValidity

/-- Linear scaling of the first-order smooth-pulse amplitude with drive strength `χ₀`. -/
theorem constBgFirstOrderAmp_smoothPulse_linear (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ)
    (χ₀ Ω T : ℝ) : constBgFirstOrderAmp n τ σ af ab g (smoothPulse χ₀ Ω T) T =
      (χ₀ : ℂ) * constBgFirstOrderAmp n τ σ af ab g (smoothPulse 1 Ω T) T := by
  simp only [constBgFirstOrderAmp_apply, smoothPulse_apply, one_mul, Complex.ofReal_mul,
    mul_assoc]
  rw [intervalIntegral.integral_const_mul]; ring

/-- Quadratic scaling `P^{(1)}(χ₀) = χ₀² P^{(1)}(1)` of the first-order transition probability
for the smooth pulse (`MovingBoundRev.tex:916-918`). -/
theorem constBgFirstOrderProb_smoothPulse_quadratic (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ)
    (χ₀ Ω T : ℝ) : constBgFirstOrderProb n τ σ af ab g (smoothPulse χ₀ Ω T) T =
      χ₀ ^ 2 * constBgFirstOrderProb n τ σ af ab g (smoothPulse 1 Ω T) T := by
  rw [constBgFirstOrderProb_apply, constBgFirstOrderAmp_smoothPulse_linear, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, constBgFirstOrderProb_apply]

/-- Every dressed eigenstate `|ψ_n^σ⟩` has unit norm in `SpinHalfBoson`. -/
@[simp] theorem norm_dressedKet (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    ‖dressedKet n σ af ab g‖ = 1 := by
  simpa using (dressedOrthonormal af ab g).norm_eq_one (some (n, σ))

/-- Unitarity bound: any state `ψ` with `‖ψ‖ ≤ 1` has transition overlap `|⟨ψ_m^τ | ψ⟩|² ≤ 1`. -/
theorem exact_transitionProb_le_one_of_norm_le (m : ℕ) (τ : Bool) (af ab : ℝ) (g : ℂ)
    {ψ : SpinHalfBoson} (hψ : ‖ψ‖ ≤ 1) :
    ‖⟪dressedKet m τ af ab g, ψ⟫_ℂ‖ ^ 2 ≤ 1 := by
  have hle : ‖⟪dressedKet m τ af ab g, ψ⟫_ℂ‖ ≤ 1 :=
    (norm_inner_le_norm _ _).trans (by rw [norm_dressedKet, one_mul]; exact hψ)
  nlinarith [norm_nonneg ⟪dressedKet m τ af ab g, ψ⟫_ℂ]

/-- Exact Schrödinger evolution under the formally symmetric cavity Hamiltonian `cavityHamHalf`
preserves norm and satisfies the unitarity bound `P(T) ≤ 1` (`ExactPert.pdf`). -/
theorem exact_transitionProb_le_one (m : ℕ) (τ : Bool) (af ab χ : ℝ → ℝ) (g : ℝ → ℂ) {T : ℝ}
    (hT : 0 ≤ T) (ψ : ℝ → SpinBosonSchwartz SpinHalf)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (fun s ↦ sbToSpinHalfBoson (ψ s))
      (-Complex.I • sbToSpinHalfBoson (cavityHamHalf (af t) (ab t) (g t) (χ t) (ψ t))) t)
    (h0 : ‖sbToSpinHalfBoson (ψ 0)‖ ≤ 1) :
    ‖sbToSpinHalfBoson (ψ T)‖ = ‖sbToSpinHalfBoson (ψ 0)‖ ∧
      ‖⟪dressedKet m τ (af T) (ab T) (g T), sbToSpinHalfBoson (ψ T)⟫_ℂ‖ ^ 2 ≤ 1 := by
  let f : ℝ → SpinHalfBoson := fun t ↦ sbToSpinHalfBoson (ψ t)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (fun s ↦ ‖f s‖ ^ 2) 0 t := by
    intro t ht
    have hinner : HasDerivAt (fun s ↦ ⟪f s, f s⟫_ℂ) 0 t := by
      refine ((hψ t ht).inner ℂ (hψ t ht)).congr_deriv ?_
      rw [inner_smul_left, inner_smul_right,
        inner_sbToSpinHalfBoson_cavityHamHalf (af t) (ab t) (g t) (χ t) (ψ t) (ψ t)]; simp
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner).congr_of_eventuallyEq
      (.of_forall fun s ↦ by
        simp only [Function.comp_apply, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
        norm_cast) |>.congr_deriv (by simp)
  have hconst := (Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hderiv t ht).differentiableAt)
    (fun t ht ↦ by rw [(hderiv t ht).deriv, norm_zero])
    (convex_Icc 0 T) (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)).trans_eq (zero_mul _)
  rw [norm_le_zero_iff, sub_eq_zero] at hconst
  have hnorm : ‖f T‖ = ‖f 0‖ := sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hconst
  exact ⟨hnorm, exact_transitionProb_le_one_of_norm_le m τ (af T) (ab T) (g T)
    (hnorm.le.trans h0)⟩

/-- Non-vacuity witness for `exact_transitionProb_le_one`: a unit-norm stationary dressed
eigenstate trajectory at `χ = 0` solves the cavity Schrödinger equation and satisfies `P ≤ 1`. -/
theorem exact_transitionProb_le_one_witness :
    let E := instEnergy 0 true 0.4 1 0.25
    let ψ : ℝ → SpinBosonSchwartz SpinHalf := fun t ↦
      Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ)) • dressedKetSchwartz 0 true 0.4 1 0.25
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ sbToSpinHalfBoson (ψ s))
      (-Complex.I • sbToSpinHalfBoson (cavityHamHalf 0.4 1 0.25 0 (ψ t))) t) ∧
      ‖sbToSpinHalfBoson (ψ 0)‖ = 1 := by
  intro E ψ
  refine ⟨fun t _ ↦ ?_, by simp [ψ, ← dressedKet_def, norm_dressedKet]⟩
  have hham : sbToSpinHalfBoson (cavityHamHalf 0.4 1 0.25 0 (ψ t)) =
      (E : ℂ) • sbToSpinHalfBoson (ψ t) := by
    have hV0 : perturbationVchi 0 (ψ t) = 0 := by
      rw [perturbationVchi_eq_smul_sbOp, LinearMap.smul_apply]; simp
    rw [cavityHamHalf_apply, hV0, add_zero]
    simp only [ψ, E, map_smul, nonSqueezeHamHalf_dressedKetSchwartz, smul_smul,
      mul_comm (instEnergy 0 true 0.4 1 0.25 : ℂ)]
  rw [hham, smul_smul]
  have h1 : HasDerivAt (fun s : ℝ ↦ -Complex.I * ((E * s : ℝ) : ℂ))
      (-Complex.I * (E : ℂ)) t := by
    simpa [Complex.ofReal_mul] using
      ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_mul (E : ℂ)).const_mul (-Complex.I))
  have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ((E * s : ℝ) : ℂ)))
      ((-Complex.I * (E : ℂ)) * Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ))) t := by
    simpa [mul_comm] using h1.cexp
  have hfun : (fun s : ℝ ↦ sbToSpinHalfBoson (ψ s)) = fun s : ℝ ↦
      Complex.exp (-Complex.I * ((E * s : ℝ) : ℂ)) • dressedKet 0 true 0.4 1 0.25 := by
    ext s; simp [ψ, map_smul, ← dressedKet_def]
  rw [hfun]
  exact (hd.smul_const (dressedKet 0 true 0.4 1 0.25)).congr_deriv (by
    simp [ψ, map_smul, ← dressedKet_def, smul_smul])

private lemma trig_integrand_re (Ω T t : ℝ) :
    Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t) ^ 2 =
      (1 / 4 : ℝ) * (1 - Real.cos ((2 * Real.pi / T) * t) + Real.cos ((2 * Ω) * t) -
        (Real.cos ((2 * Ω + 2 * Real.pi / T) * t) +
          Real.cos ((2 * Ω - 2 * Real.pi / T) * t)) / 2) := by
  have hs : Real.sin (Real.pi * t / T) ^ 2 = (1 - Real.cos ((2 * Real.pi / T) * t)) / 2 := by
    have h1 := Real.cos_two_mul' (Real.pi * t / T)
    have h2 := Real.cos_sq_add_sin_sq (Real.pi * t / T)
    rw [show 2 * (Real.pi * t / T) = (2 * Real.pi / T) * t by ring] at h1; linarith
  have hc : Real.cos (Ω * t) ^ 2 = (1 + Real.cos ((2 * Ω) * t)) / 2 := by
    have h1 := Real.cos_two_mul (Ω * t)
    rw [show 2 * (Ω * t) = (2 * Ω) * t by ring] at h1; linarith
  have hprod : Real.cos ((2 * Real.pi / T) * t) * Real.cos ((2 * Ω) * t) =
      (Real.cos ((2 * Ω + 2 * Real.pi / T) * t) +
        Real.cos ((2 * Ω - 2 * Real.pi / T) * t)) / 2 := by
    rw [show (2 * Ω + 2 * Real.pi / T) * t = (2 * Ω) * t + (2 * Real.pi / T) * t by ring,
      show (2 * Ω - 2 * Real.pi / T) * t = (2 * Ω) * t - (2 * Real.pi / T) * t by ring,
      Real.cos_add, Real.cos_sub]; ring
  rw [hs, hc]; linarith [hprod]

private lemma trig_integrand_im (Ω T t : ℝ) :
    Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t) * Real.sin (Ω * t) =
      (1 / 4 : ℝ) * (Real.sin ((2 * Ω) * t) - (Real.sin ((2 * Ω + 2 * Real.pi / T) * t) +
        Real.sin ((2 * Ω - 2 * Real.pi / T) * t)) / 2) := by
  have hs : Real.sin (Real.pi * t / T) ^ 2 = (1 - Real.cos ((2 * Real.pi / T) * t)) / 2 := by
    have h1 := Real.cos_two_mul' (Real.pi * t / T)
    have h2 := Real.cos_sq_add_sin_sq (Real.pi * t / T)
    rw [show 2 * (Real.pi * t / T) = (2 * Real.pi / T) * t by ring] at h1; linarith
  have hsc : Real.cos (Ω * t) * Real.sin (Ω * t) = Real.sin ((2 * Ω) * t) / 2 := by
    rw [show (2 * Ω) * t = 2 * (Ω * t) by ring, Real.sin_two_mul]; ring
  have hprod : Real.cos ((2 * Real.pi / T) * t) * Real.sin ((2 * Ω) * t) =
      (Real.sin ((2 * Ω + 2 * Real.pi / T) * t) +
        Real.sin ((2 * Ω - 2 * Real.pi / T) * t)) / 2 := by
    rw [show (2 * Ω + 2 * Real.pi / T) * t = (2 * Ω) * t + (2 * Real.pi / T) * t by ring,
      show (2 * Ω - 2 * Real.pi / T) * t = (2 * Ω) * t - (2 * Real.pi / T) * t by ring,
      Real.sin_add, Real.sin_sub]; ring
  rw [mul_assoc, hs, hsc]; linarith [hprod]

private lemma hasDerivAt_sin_div {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (c * s) / c) (Real.cos (c * t)) t :=
  (((Real.hasDerivAt_sin (c * t)).comp t
    ((hasDerivAt_id t).const_mul c)).div_const c).congr_deriv (by simp [hc])

private lemma hasDerivAt_neg_cos_div {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -Real.cos (c * s) / c) (Real.sin (c * t)) t :=
  ((((Real.hasDerivAt_cos (c * t)).comp t
    ((hasDerivAt_id t).const_mul c)).neg).div_const c).congr_deriv (by simp [hc])

private lemma freq_shift_ne_zero {Ω T : ℝ} (hT : T ≠ 0) (hres : (Ω * T) ^ 2 ≠ Real.pi ^ 2) :
    (Ω * T + Real.pi ≠ 0 ∧ Ω * T - Real.pi ≠ 0) ∧
      (2 * Ω + 2 * Real.pi / T ≠ 0 ∧ 2 * Ω - 2 * Real.pi / T ≠ 0) := by
  have hp : Ω * T + Real.pi ≠ 0 := fun h ↦ hres (by
    have : Ω * T = -Real.pi := by linarith
    rw [this, neg_sq])
  have hm : Ω * T - Real.pi ≠ 0 := fun h ↦ hres (by
    have : Ω * T = Real.pi := by linarith
    rw [this])
  exact ⟨⟨hp, hm⟩,
    ⟨by rw [show 2 * Ω + 2 * Real.pi / T = 2 * (Ω * T + Real.pi) / T by field_simp [hT]]
        exact div_ne_zero (mul_ne_zero two_ne_zero hp) hT,
     by rw [show 2 * Ω - 2 * Real.pi / T = 2 * (Ω * T - Real.pi) / T by field_simp [hT]]
        exact div_ne_zero (mul_ne_zero two_ne_zero hm) hT⟩⟩

/-- Closed-form real part of the smooth-pulse resonance integral for `T ≠ 0, Ω ≠ 0, |Ω T| ≠ π`. -/
theorem smoothPulse_resonance_integral_re {Ω T : ℝ} (hT : T ≠ 0) (hΩ : Ω ≠ 0)
    (hres : (Ω * T) ^ 2 ≠ Real.pi ^ 2) :
    ∫ t in (0 : ℝ)..T, Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t) ^ 2 =
      T / 4 - Real.pi ^ 2 * Real.sin (2 * Ω * T) / (8 * Ω * ((Ω * T) ^ 2 - Real.pi ^ 2)) := by
  let a := 2 * Real.pi / T; let w := 2 * Ω
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hT
  have hw : w ≠ 0 := mul_ne_zero two_ne_zero hΩ
  obtain ⟨⟨hp, hm⟩, hwa1, hwa2⟩ := freq_shift_ne_zero hT hres
  let F : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * (t - Real.sin (a * t) / a + Real.sin (w * t) / w -
    (Real.sin ((w + a) * t) / (w + a) + Real.sin ((w - a) * t) / (w - a)) / 2)
  have hF : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt F (Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t) ^ 2) t := fun t _ ↦
    ((((hasDerivAt_id t).sub (hasDerivAt_sin_div ha t)).add (hasDerivAt_sin_div hw t)).sub
      (((hasDerivAt_sin_div hwa1 t).add (hasDerivAt_sin_div hwa2 t)).div_const 2)).const_mul
      (1 / 4 : ℝ) |>.congr_deriv (trig_integrand_re Ω T t).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
  have haT : a * T = 2 * Real.pi := by dsimp only [a]; field_simp [hT]
  have hsin_a : Real.sin (a * T) = 0 := by rw [haT, Real.sin_two_pi]
  have hsin_p : Real.sin ((w + a) * T) = Real.sin (2 * Ω * T) := by
    rw [show (w + a) * T = 2 * Ω * T + 2 * Real.pi by rw [add_mul, haT], Real.sin_add_two_pi]
  have hsin_m : Real.sin ((w - a) * T) = Real.sin (2 * Ω * T) := by
    rw [show (w - a) * T = 2 * Ω * T - 2 * Real.pi by rw [sub_mul, haT], Real.sin_sub_two_pi]
  have hden : Ω ^ 2 * T ^ 2 - Real.pi ^ 2 ≠ 0 := by rw [← mul_pow]; exact sub_ne_zero.mpr hres
  have hp' : T * Ω + Real.pi ≠ 0 := by rw [mul_comm]; exact hp
  have hm' : T * Ω - Real.pi ≠ 0 := by rw [mul_comm]; exact hm
  have hden' : T ^ 2 * Ω ^ 2 - Real.pi ^ 2 ≠ 0 := by
    rw [mul_comm (T ^ 2), ← mul_pow]; exact sub_ne_zero.mpr hres
  dsimp only [F]; rw [hsin_a, hsin_p, hsin_m]
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero, add_zero]
  dsimp only [a, w]; field_simp [hT, hΩ, hp, hp', hm, hm', hwa1, hwa2, hden, hden']; ring

/-- Closed-form imaginary part of the smooth-pulse resonance integral for
`T ≠ 0, Ω ≠ 0, |Ω T| ≠ π`. -/
theorem smoothPulse_resonance_integral_im {Ω T : ℝ} (hT : T ≠ 0) (hΩ : Ω ≠ 0)
    (hres : (Ω * T) ^ 2 ≠ Real.pi ^ 2) :
    ∫ t in (0 : ℝ)..T, Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t) * Real.sin (Ω * t) =
      -(Real.pi ^ 2 * (1 - Real.cos (2 * Ω * T))) /
        (8 * Ω * ((Ω * T) ^ 2 - Real.pi ^ 2)) := by
  let a := 2 * Real.pi / T; let w := 2 * Ω
  have hw : w ≠ 0 := mul_ne_zero two_ne_zero hΩ
  obtain ⟨⟨hp, hm⟩, hwa1, hwa2⟩ := freq_shift_ne_zero hT hres
  let F : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * (-Real.cos (w * t) / w -
    (-Real.cos ((w + a) * t) / (w + a) + -Real.cos ((w - a) * t) / (w - a)) / 2)
  have hF : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt F (Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t) * Real.sin (Ω * t)) t :=
    fun t _ ↦ ((hasDerivAt_neg_cos_div hw t).sub (((hasDerivAt_neg_cos_div hwa1 t).add
      (hasDerivAt_neg_cos_div hwa2 t)).div_const 2)).const_mul (1 / 4 : ℝ) |>.congr_deriv
      (trig_integrand_im Ω T t).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
  have haT : a * T = 2 * Real.pi := by dsimp only [a]; field_simp [hT]
  have hcos_p : Real.cos ((w + a) * T) = Real.cos (2 * Ω * T) := by
    rw [show (w + a) * T = 2 * Ω * T + 2 * Real.pi by rw [add_mul, haT], Real.cos_add_two_pi]
  have hcos_m : Real.cos ((w - a) * T) = Real.cos (2 * Ω * T) := by
    rw [show (w - a) * T = 2 * Ω * T - 2 * Real.pi by rw [sub_mul, haT], Real.cos_sub_two_pi]
  have hden : Ω ^ 2 * T ^ 2 - Real.pi ^ 2 ≠ 0 := by rw [← mul_pow]; exact sub_ne_zero.mpr hres
  dsimp only [F]; rw [hcos_p, hcos_m]; simp only [mul_zero, Real.cos_zero]
  dsimp only [a, w]; field_simp [hT, hΩ, hp, hm, hwa1, hwa2, hden]; ring

/-- Complex closed form of the smooth-pulse Fourier integral at frequency `Ω`. -/
theorem smoothPulse_resonance_integral_eq {Ω T : ℝ} (hT : T ≠ 0) (hΩ : Ω ≠ 0)
    (hres : (Ω * T) ^ 2 ≠ Real.pi ^ 2) :
    ∫ t in (0 : ℝ)..T, (smoothPulse 1 Ω T t : ℂ) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) =
      ((T / 4 - Real.pi ^ 2 * Real.sin (2 * Ω * T) /
          (8 * Ω * ((Ω * T) ^ 2 - Real.pi ^ 2)) : ℝ) : ℂ) +
        Complex.I * ((-(Real.pi ^ 2 * (1 - Real.cos (2 * Ω * T))) /
          (8 * Ω * ((Ω * T) ^ 2 - Real.pi ^ 2)) : ℝ) : ℂ) := by
  have hsplit : (fun t : ℝ ↦ (smoothPulse 1 Ω T t : ℂ) *
      Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))) =
      fun t : ℝ ↦ ((Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t) ^ 2 : ℝ) : ℂ) +
        Complex.I * ((Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t) *
          Real.sin (Ω * t) : ℝ) : ℂ) := by
    ext t; rw [smoothPulse_apply, one_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    push_cast; ring
  rw [hsplit, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 T)
    ((by fun_prop : Continuous _).intervalIntegrable 0 T), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    smoothPulse_resonance_integral_re hT hΩ hres, smoothPulse_resonance_integral_im hT hΩ hres]

/-- Unconditional positivity of the real part of the smooth-pulse Fourier integral for all
`T > 0` and all `Ω : ℝ` (including `Ω = 0` and `|Ω T| = π`). -/
theorem smoothPulse_resonance_integral_re_pos {T : ℝ} (hT : 0 < T) (Ω : ℝ) :
    0 < ∫ t in (0 : ℝ)..T, Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Ω * t) ^ 2
  have hf_cont : Continuous f := by fun_prop
  have hcos_half : Real.cos (Ω * (T / 2)) ≠ 0 ∨ Real.cos (Ω * (T / 4)) ≠ 0 := by
    by_contra h; push Not at h
    have hc : Real.cos (Ω * (T / 4)) ^ 2 = (1 + Real.cos (Ω * (T / 2))) / 2 := by
      rw [show Ω * (T / 2) = 2 * (Ω * (T / 4)) by ring, Real.cos_two_mul]; ring
    rw [h.1, h.2] at hc; norm_num at hc
  obtain ⟨t₀, ht₀_mem, ht₀_pos⟩ : ∃ t₀ ∈ Set.Ioo (0 : ℝ) T, 0 < f t₀ := by
    rcases hcos_half with hc2 | hc4
    · refine ⟨T / 2, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp only [f]
      rw [show Real.pi * (T / 2) / T = Real.pi / 2 by field_simp [hT.ne'], Real.sin_pi_div_two]
      positivity
    · refine ⟨T / 4, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp only [f]
      have hsin : Real.sin (Real.pi * (T / 4) / T) ≠ 0 := by
        rw [show Real.pi * (T / 4) / T = Real.pi / 4 by field_simp [hT.ne'], Real.sin_pi_div_four]
        positivity
      exact mul_pos (sq_pos_of_ne_zero hsin) (sq_pos_of_ne_zero hc4)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp
    (isOpen_Ioo.inter (isOpen_Ioi.preimage hf_cont)) t₀ ⟨ht₀_mem, ht₀_pos⟩
  let a := t₀ - r / 2; let b := t₀ + r / 2
  have ha0 : 0 ≤ a := (hsub (Metric.mem_ball.mpr (by
    dsimp only [a]; rw [Real.dist_eq, abs_lt]; constructor <;> linarith))).1.1.le
  have hbT : b ≤ T := (hsub (Metric.mem_ball.mpr (by
    dsimp only [b]; rw [Real.dist_eq, abs_lt]; constructor <;> linarith))).1.2.le
  have hpos_mid : 0 < ∫ t in a..b, f t := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hf_cont.intervalIntegrable a b) (fun t ht ↦ (hsub (Metric.mem_ball.mpr (by
      dsimp only [a, b] at ht; rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1,
        ht.2]))).2)
    (by dsimp only [a, b]; linarith)
  have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..a, f t :=
    intervalIntegral.integral_nonneg ha0 (fun t _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hnn2 : 0 ≤ ∫ t in b..T, f t :=
    intervalIntegral.integral_nonneg hbT (fun t _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hadj : ∫ t in (0 : ℝ)..T, f t =
      (∫ t in (0 : ℝ)..a, f t) + (∫ t in a..b, f t) + (∫ t in b..T, f t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 a) (hf_cont.intervalIntegrable a b),
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 b) (hf_cont.intervalIntegrable b T)]
  linarith

/-- Strict positivity of the resonant smooth-pulse first-order transition probability `P^{(1)}`
whenever `T > 0` and `χ₀ ≠ 0`. -/
theorem constBgFirstOrderProb_smoothPulse_pos (n : ℕ) (af ab : ℝ) (g : ℂ) {T : ℝ}
    (hT : 0 < T) {χ₀ : ℝ} (hχ : χ₀ ≠ 0) :
    0 < constBgFirstOrderProb n true true af ab g
      (smoothPulse χ₀ (energyGapPlusPlus n af ab g) T) T := by
  rw [constBgFirstOrderProb_smoothPulse_quadratic, constBgFirstOrderProb_apply,
    constBgFirstOrderAmp_apply, energyGapTwo_true_true]
  set Δ := energyGapPlusPlus n af ab g
  have hcont : Continuous (fun t : ℝ ↦
      ((Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Δ * t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Δ * t : ℝ) : ℂ))) := by fun_prop
  have hre : 0 < (∫ t in (0 : ℝ)..T, (smoothPulse 1 Δ T t : ℂ) *
      Complex.exp (Complex.I * ((Δ * t : ℝ) : ℂ))).re := by
    simp_rw [smoothPulse_apply, one_mul]
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm
      (hcont.intervalIntegrable 0 T)]
    have hfun : (fun t : ℝ ↦ Complex.reCLM (((Real.sin (Real.pi * t / T) ^ 2 *
        Real.cos (Δ * t) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Δ * t : ℝ) : ℂ)))) =
        fun t : ℝ ↦ Real.sin (Real.pi * t / T) ^ 2 * Real.cos (Δ * t) ^ 2 := by
      ext t
      simp only [Complex.reCLM_apply, mul_comm Complex.I, Complex.exp_ofReal_mul_I,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
      ring
    rw [hfun]; exact smoothPulse_resonance_integral_re_pos hT Δ
  have hnz : ∫ t in (0 : ℝ)..T, (smoothPulse 1 Δ T t : ℂ) *
      Complex.exp (Complex.I * ((Δ * t : ℝ) : ℂ)) ≠ 0 :=
    fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact hre.false
  have hB : ((coeffB n true true af ab g / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (coeffB_pos n af ab g).ne' two_ne_zero)
  exact mul_pos (sq_pos_of_ne_zero hχ) (sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hB hnz)))

/-- Breakdown of the first-order approximation (`ExactPert.pdf`): for every `T > 0` and model
parameters `(af, ab, g)`, `P^{(1)}(χ₀)` eventually exceeds `1` as `χ₀` grows, violating the
exact unitarity bound `P ≤ 1`. -/
theorem constBgFirstOrderProb_smoothPulse_exceeds_one_large_chi0 (af ab : ℝ) (g : ℂ) {T : ℝ}
    (hT : 0 < T) : ∃ χ₀_min : ℝ, 0 < χ₀_min ∧ ∀ χ₀ : ℝ, χ₀_min < χ₀ →
      1 < constBgFirstOrderProb 0 true true af ab g
        (smoothPulse χ₀ (energyGapPlusPlus 0 af ab g) T) T := by
  let p₁ := constBgFirstOrderProb 0 true true af ab g
    (smoothPulse 1 (energyGapPlusPlus 0 af ab g) T) T
  have hp₁ : 0 < p₁ := constBgFirstOrderProb_smoothPulse_pos 0 af ab g hT one_ne_zero
  refine ⟨1 + 1 / p₁, by positivity, fun χ₀ hχ ↦ ?_⟩
  rw [constBgFirstOrderProb_smoothPulse_quadratic]
  have h1 : 1 < χ₀ := by linarith [show (0 : ℝ) < 1 / p₁ by positivity]
  have h3 : 1 < χ₀ * p₁ := by
    have := mul_lt_mul_of_pos_right (show 1 / p₁ < χ₀ by linarith) hp₁
    rwa [one_div_mul_cancel hp₁.ne'] at this
  exact h3.trans (by rw [sq, mul_assoc]; exact lt_mul_of_one_lt_left (mul_pos (by linarith) hp₁) h1)

private lemma smoothPulse_resonance_norm_sq_T50 {Ω : ℝ} (hΩ : 2 ≤ Ω) :
    let J := ∫ t in (0 : ℝ)..(50 : ℝ),
      (smoothPulse 1 Ω 50 t : ℂ) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))
    156.247 < ‖J‖ ^ 2 ∧ ‖J‖ ^ 2 < 156.253 := by
  intro J
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
  have hΩ_pos : 0 < Ω := by linarith
  have hden_ge : (9990 : ℝ) < (Ω * 50) ^ 2 - Real.pi ^ 2 := by nlinarith
  have hden8 : (159840 : ℝ) < 8 * Ω * ((Ω * 50) ^ 2 - Real.pi ^ 2) := by nlinarith
  have hJ := smoothPulse_resonance_integral_eq (Ω := Ω) (T := 50) (by norm_num)
    hΩ_pos.ne' (by linarith)
  change J = _ at hJ
  have hre_eq : J.re = 50 / 4 - Real.pi ^ 2 * Real.sin (2 * Ω * 50) /
      (8 * Ω * ((Ω * 50) ^ 2 - Real.pi ^ 2)) := by
    rw [hJ]; simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have him_eq : J.im = -(Real.pi ^ 2 * (1 - Real.cos (2 * Ω * 50))) /
      (8 * Ω * ((Ω * 50) ^ 2 - Real.pi ^ 2)) := by
    rw [hJ]; simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have herr_re : |Real.pi ^ 2 * Real.sin (2 * Ω * 50) /
      (8 * Ω * ((Ω * 50) ^ 2 - Real.pi ^ 2))| < 0.0001 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 8 * Ω * ((Ω * 50) ^ 2 - Real.pi ^ 2)),
      div_lt_iff₀ (by linarith)]
    have hnum : |Real.pi ^ 2 * Real.sin (2 * Ω * 50)| ≤ 10 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.abs_sin_le_one (2 * Ω * 50), sq_nonneg Real.pi]
    linarith
  have herr_im : |J.im| < 0.0002 := by
    have hcos : |1 - Real.cos (2 * Ω * 50)| ≤ 2 := by
      have := Real.abs_cos_le_one (2 * Ω * 50)
      rw [abs_le] at this ⊢; constructor <;> linarith
    rw [him_eq, abs_div, abs_neg,
      abs_of_pos (by linarith : 0 < 8 * Ω * ((Ω * 50) ^ 2 - Real.pi ^ 2)),
      div_lt_iff₀ (by linarith)]
    have hnum : |Real.pi ^ 2 * (1 - Real.cos (2 * Ω * 50))| ≤ 20 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg Real.pi]
    linarith
  rw [abs_lt] at herr_re herr_im
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  constructor <;> nlinarith [sq_nonneg J.im]

end FirstOrderValidity

/-! ## 2. Metric-Asymmetry Control (§6.6, Fig. `Transdelta.pdf`, Table `gappeaks`) -/
section MetricAsymmetryControl

/-- Effective Hermitian coupling norm `|g(δ)| = |α| e^δ` (`MovingBoundRev.tex:954`). -/
theorem norm_coupling_delta (α : ℂ) (δ : ℝ) : ‖α * (Real.exp δ : ℂ)‖ = ‖α‖ * Real.exp δ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos δ).le]

/-- Quasi-Hermiticity condition `IsHermCond` for the cavity model with coupling
`β(δ) = α^* e^{2δ}` (`MovingBoundRev.tex:987`). -/
theorem isHermCond_cavity_delta {ωf ωb α : ℂ} {af ab χ δ δ' : ℝ}
    (haf : ωf + Complex.I * (δ' : ℂ) = (af : ℂ)) (hab : ωb = (ab : ℂ)) :
    IsHermCond ωf ωb α (star α * Complex.exp (2 * (δ : ℂ))) χ 0 (δ : ℂ) 0 (δ' : ℂ) :=
  (isHermCond_iff _ _ _ _ _ _ _ _ _).mpr ⟨by simp [haf], by simp [hab], by simp⟩

/-- Representation invariance (`MovingBoundRev.tex:965-971`): varying `δ` while adjusting `α` to
keep `g = α e^δ` fixed leaves the Hermitian cavity Hamiltonian `h_cav` unchanged. -/
theorem fixed_coupling_same_cavityHermHam {Hs : Type*} [NormedAddCommGroup Hs]
    [InnerProductSpace ℂ Hs] [CompleteSpace Hs] (R : Su2SpinOp Hs)
    {ωf₁ ωf₂ ωb₁ ωb₂ α₁ α₂ β₁ β₂ : ℂ} {af ab χ δ₁ δ₂ δ₁' δ₂' : ℝ}
    (haf₁ : ωf₁ + Complex.I * (δ₁' : ℂ) = (af : ℂ))
    (haf₂ : ωf₂ + Complex.I * (δ₂' : ℂ) = (af : ℂ))
    (hab₁ : ωb₁ = (ab : ℂ)) (hab₂ : ωb₂ = (ab : ℂ))
    (hg : α₁ * Complex.exp (δ₁ : ℂ) = α₂ * Complex.exp (δ₂ : ℂ))
    (hβ₁ : β₁ = star α₁ * Complex.exp (2 * (δ₁ : ℂ)))
    (hβ₂ : β₂ = star α₂ * Complex.exp (2 * (δ₂ : ℂ))) :
    let η₁ := sbOp (spinScale R (δ₁ : ℂ)) (.id ℂ BosonSchwartz)
    let η₁Inv := sbOp (spinScale R (-(δ₁ : ℂ))) (.id ℂ BosonSchwartz)
    let η₂ := sbOp (spinScale R (δ₂ : ℂ)) (.id ℂ BosonSchwartz)
    let η₂Inv := sbOp (spinScale R (-(δ₂ : ℂ))) (.id ℂ BosonSchwartz)
    cavityHermHam R af ab χ (α₁ * Complex.exp (δ₁ : ℂ)) =
        cavityHermHam R af ab χ (α₂ * Complex.exp (δ₂ : ℂ)) ∧
      η₁.comp ((cavityNonHermHam R ωf₁ ωb₁ α₁ β₁ χ).comp η₁Inv) +
          (Complex.I * (δ₁' : ℂ)) • sbOp R.s0 (.id ℂ BosonSchwartz) =
        η₂.comp ((cavityNonHermHam R ωf₂ ωb₂ α₂ β₂ χ).comp η₂Inv) +
          (Complex.I * (δ₂' : ℂ)) • sbOp R.s0 (.id ℂ BosonSchwartz) := by
  have h1 := cavityDyson_conj_nonHermHam R haf₁ hab₁ rfl hβ₁ (χ := χ)
  have h2 := cavityDyson_conj_nonHermHam R haf₂ hab₂ rfl hβ₂ (χ := χ)
  exact ⟨by rw [hg], by rw [h1, h2, hg]⟩

/-- When `χ = 0`, `cavityHermHam` reduces identically to `nonSqueezeHam`. -/
theorem cavityHermHam_zero_drive {Hs : Type*} [NormedAddCommGroup Hs]
    [InnerProductSpace ℂ Hs] (R : Su2SpinOp Hs) (af ab : ℝ) (g : ℂ) :
    cavityHermHam R af ab 0 g = nonSqueezeHam R af ab g := by
  have h0 : cavityDriveBoson 0 = 0 := by ext f x; simp [cavityDriveBoson_apply]
  rw [cavityHermHam_def, h0]; ext s f; simp

/-- When `χ = 0`, `cavityHermHam` commutes with the conserved charge `Q = N - S₀`. -/
theorem chargeOp_comm_cavityHermHam_zero {Hs : Type*} [NormedAddCommGroup Hs]
    [InnerProductSpace ℂ Hs] (R : Su2SpinOp Hs) (af ab : ℝ) (g : ℂ) :
    (chargeOp R).comp (cavityHermHam R af ab 0 g) =
      (cavityHermHam R af ab 0 g).comp (chargeOp R) := by
  have h := chargeOp_comm_cavityHermHam R af ab 0 g
  rw [Complex.ofReal_zero, mul_zero, zero_smul, sub_eq_zero] at h; exact h

private lemma hasDerivAt_norm_sq_inner {ψ : ℝ → SpinHalfBoson} {ψ' : SpinHalfBoson} {t : ℝ}
    (x : SpinHalfBoson) (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun s ↦ ‖⟪x, ψ s⟫_ℂ‖ ^ 2) (2 * (star ⟪x, ψ t⟫_ℂ * ⟪x, ψ'⟫_ℂ).re) t := by
  have hi : HasDerivAt (fun s ↦ ⟪x, ψ s⟫_ℂ) ⟪x, ψ'⟫_ℂ t := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      InnerProductSpace.toDual_apply_apply] using
      (((InnerProductSpace.toDual ℂ SpinHalfBoson x).restrictScalars ℝ).hasFDerivAt
        (x := ψ t)).comp_hasDerivAt t hψ
  let hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hi
  let hj := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hi
  exact ((hr.fun_mul hr).fun_add (hj.fun_mul hj)).congr_of_eventuallyEq (.of_forall fun s ↦ by
    simp [Complex.sq_norm, Complex.normSq_apply]) |>.congr_deriv (by
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring)

private lemma nonSqueeze_sector_inv (af ab : ℝ → ℝ) (g : ℝ → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (ψ : ℝ → SpinHalfBoson) (hψ : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∃ hdom : ψ t ∈ (nonSqueezeHamiltonianOp (af t) (ab t) (g t)).domain, HasDerivAt ψ
        (-Complex.I • nonSqueezeHamiltonianOp (af t) (ab t) (g t) ⟨ψ t, hdom⟩) t)
    (m : ℕ) (h0 : ⟪ketDown m, ψ 0⟫_ℂ = 0 ∧ ⟪ketUp (m + 1), ψ 0⟫_ℂ = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ⟪ketDown m, ψ t⟫_ℂ = 0 ∧ ⟪ketUp (m + 1), ψ t⟫_ℂ = 0 := by
  let u s := ⟪ketDown m, ψ s⟫_ℂ; let v s := ⟪ketUp (m + 1), ψ s⟫_ℂ
  have hderiv s (hs : s ∈ Icc (0 : ℝ) T) : HasDerivAt (fun r ↦ ‖u r‖ ^ 2 + ‖v r‖ ^ 2) 0 s := by
    obtain ⟨hdom, hder⟩ := hψ s hs; set c2 : ℂ := g s * (Real.sqrt ((m : ℝ) + 1) : ℂ)
    have hD' : ⟪ketDown m, nonSqueezeHamiltonianOp (af s) (ab s) (g s) ⟨ψ s, hdom⟩⟫_ℂ =
        ((ab s * m - af s / 2 : ℝ) : ℂ) * u s + star c2 * v s := by
      rw [← (isSelfAdjoint_nonSqueezeHamiltonianOp _ _ _).isFormalAdjoint
        ⟨_, ketDown_mem_nonSqueezeHamiltonianOp_domain _ _ _ m⟩ ⟨_, hdom⟩,
        nonSqueezeHamiltonianOp_ketDown, nonSqueezeHamHalf_ketDownSchwartz]
      simp only [c2, u, v, map_add, map_sub, map_smul, map_mul, map_div₀, Complex.conj_ofReal,
        sbToSpinHalfBoson_ketDownSchwartz, sbToSpinHalfBoson_ketUpSchwartz, inner_add_left,
        inner_smul_left, Complex.conj_natCast, Complex.conj_ofNat, Complex.star_def]
      push_cast; ring
    have hU' : ⟪ketUp (m + 1), nonSqueezeHamiltonianOp (af s) (ab s) (g s) ⟨ψ s, hdom⟩⟫_ℂ =
        c2 * u s + ((ab s * ((m : ℝ) + 1) + af s / 2 : ℝ) : ℂ) * v s := by
      rw [← (isSelfAdjoint_nonSqueezeHamiltonianOp _ _ _).isFormalAdjoint
        ⟨_, ketUp_mem_nonSqueezeHamiltonianOp_domain _ _ _ (m + 1)⟩ ⟨_, hdom⟩,
        nonSqueezeHamiltonianOp_ketUp, nonSqueezeHamHalf_ketUpSchwartz_succ]
      simp only [c2, u, v, map_add, map_smul, map_mul, map_div₀, map_one, Complex.conj_ofReal,
        sbToSpinHalfBoson_ketDownSchwartz, sbToSpinHalfBoson_ketUpSchwartz, inner_add_left,
        inner_smul_left, Complex.conj_natCast, Complex.conj_ofNat, Complex.star_def,
        starRingEnd_self_apply]
      push_cast; ring
    refine ((hasDerivAt_norm_sq_inner (ketDown m) hder).fun_add
      (hasDerivAt_norm_sq_inner (ketUp (m + 1)) hder)).congr_deriv ?_
    change 2 * (star (u s) * _).re + 2 * (star (v s) * _).re = 0
    simp [inner_smul_right, hD', hU', Complex.mul_re]; ring
  intro t ht
  have hle := (Convex.norm_image_sub_le_of_norm_deriv_le (fun s hs ↦
    (hderiv s hs).differentiableAt) (fun s hs ↦ by rw [(hderiv s hs).deriv, norm_zero])
    (convex_Icc 0 T) (left_mem_Icc.mpr hT) ht).trans_eq (zero_mul _)
  rw [norm_le_zero_iff, sub_eq_zero] at hle
  simpa [u, v] using (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
    (hle.trans (by simp [u, v, h0.1, h0.2]))

/-- Absence of `Q`-sector transitions from `δ(t)` alone (`MovingBoundRev.tex:973-975`): when
`χ = 0`, arbitrary time-dependent `δ(t)` drives evolution within the initial sector `H_n` and
induces zero overlap with all sectors `m ≠ n`. -/
theorem delta_alone_forbids_transitions (af ab : ℝ → ℝ) (α : ℝ → ℂ) (δ : ℝ → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (ψ : ℝ → SpinHalfBoson)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∃ hdom : ψ t ∈ (nonSqueezeHamiltonianOp (af t) (ab t) (α t * (Real.exp (δ t) : ℂ))).domain,
        HasDerivAt ψ (-Complex.I • nonSqueezeHamiltonianOp (af t) (ab t)
          (α t * (Real.exp (δ t) : ℂ)) ⟨ψ t, hdom⟩) t)
    (n : ℕ) (a b : ℂ) (hinit : ψ 0 = a • ketDown n + b • ketUp (n + 1)) :
    ∀ m : ℕ, m ≠ n → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ⟪ketDown m, ψ t⟫_ℂ = 0 ∧ ⟪ketUp (m + 1), ψ t⟫_ℂ = 0 ∧
        ∀ (τ : Bool) (af' ab' : ℝ) (g' : ℂ), ⟪dressedKet m τ af' ab' g', ψ t⟫_ℂ = 0 := by
  intro m hmn t ht
  have huv := nonSqueeze_sector_inv af ab (fun s ↦ α s * (Real.exp (δ s) : ℂ)) hT ψ hψ m
    (by rw [hinit]; simp [inner_add_right, inner_smul_right, hmn]) t ht
  refine ⟨huv.1, huv.2, fun τ af' ab' g' ↦ ?_⟩
  cases τ <;> simp [dressedKet_true, dressedKet_false, inner_add_left, inner_smul_left, huv.1,
    huv.2]

private lemma omegaGap_delta_radicand_eq (m : ℕ) (af ab δ : ℝ) (α : ℂ) :
    omegaGap m af ab (α * (Real.exp δ : ℂ)) =
      Real.sqrt ((ab + af) ^ 2 + 4 * ‖α‖ ^ 2 * Real.exp (2 * δ) * ((m : ℝ) + 1)) := by
  rw [omegaGap_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos δ).le, mul_pow,
    show Real.exp δ ^ 2 = Real.exp (2 * δ) by rw [sq, ← Real.exp_add, two_mul]]; ring_nf

private lemma omegaGap_delta_pos_and_abs_lt (m : ℕ) (af ab δ : ℝ) {α : ℂ} (hα : α ≠ 0) :
    let g := α * (Real.exp δ : ℂ)
    0 < omegaGap m af ab g ∧ -(ab + af) / omegaGap m af ab g ∈ Set.Ioo (-1 : ℝ) 1 := by
  intro g
  have hg : g ≠ 0 := mul_ne_zero hα (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero δ))
  have hΩ : 0 < omegaGap m af ab g := lt_of_le_of_ne (omegaGap_nonneg m af ab g)
    ((omegaGap_ne_zero_iff m af ab g).mpr (.inr hg)).symm
  have hlt : |ab + af| < omegaGap m af ab g := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hΩ.le]; refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [omegaGap_sq]; have : 0 < ‖g‖ := norm_pos_iff.mpr hg; nlinarith [sq_nonneg ‖g‖]
  exact ⟨hΩ, abs_lt.mp (by rw [abs_div, abs_neg, abs_of_pos hΩ, div_lt_one hΩ]; exact hlt)⟩

private lemma hasDerivAt_omegaGap_delta (m : ℕ) (af ab : ℝ) {α : ℂ} (hα : α ≠ 0) (δ : ℝ) :
    HasDerivAt (fun d ↦ omegaGap m af ab (α * (Real.exp d : ℂ)))
      (4 * ‖α‖ ^ 2 * Real.exp (2 * δ) * ((m : ℝ) + 1) /
        omegaGap m af ab (α * (Real.exp δ : ℂ))) δ := by
  have hαp : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hrad := ((((((hasDerivAt_id' δ).const_mul 2).exp.const_mul (4 * ‖α‖ ^ 2)).mul_const
    ((m : ℝ) + 1)).const_add ((ab + af) ^ 2)).sqrt (by positivity)).congr_of_eventuallyEq
    (.of_forall fun d ↦ omegaGap_delta_radicand_eq m af ab d α)
  refine hrad.congr_deriv ?_
  rw [← omegaGap_delta_radicand_eq]
  field_simp [(omegaGap_delta_pos_and_abs_lt m af ab δ hα).1.ne']

/-- Analytical formula for `Δ_0^{++}(δ)` (`MovingBoundRev.tex:1009-1015`). -/
theorem energyGapPlusPlus_delta_eq (af ab δ : ℝ) (α : ℂ) :
    energyGapPlusPlus 0 af ab (α * (Real.exp δ : ℂ)) = 2 * ab + (1 / 2 : ℝ) *
      (Real.sqrt ((ab + af) ^ 2 + 12 * ‖α‖ ^ 2 * Real.exp (2 * δ)) -
        Real.sqrt ((ab + af) ^ 2 + 4 * ‖α‖ ^ 2 * Real.exp (2 * δ))) := by
  rw [energyGapPlusPlus_apply, instEnergy_true, instEnergy_true, omegaGap_delta_radicand_eq,
    omegaGap_delta_radicand_eq]
  norm_num; ring_nf

/-- Exact `δ`-derivative of `Δ_0^{++}(α e^δ)` for `α ≠ 0`. -/
theorem hasDerivAt_energyGapPlusPlus_delta (af ab : ℝ) {α : ℂ} (hα : α ≠ 0) (δ : ℝ) :
    HasDerivAt (fun d : ℝ ↦ energyGapPlusPlus 0 af ab (α * (Real.exp d : ℂ)))
      (2 * ‖α‖ ^ 2 * Real.exp (2 * δ) * (3 / omegaGap 2 af ab (α * (Real.exp δ : ℂ)) -
        1 / omegaGap 0 af ab (α * (Real.exp δ : ℂ)))) δ := by
  have hd := ((hasDerivAt_const δ (ab * ((2 : ℕ) + 1 / 2 : ℝ))).add
    ((hasDerivAt_omegaGap_delta 2 af ab hα δ).const_mul (1 / 2 : ℝ))).sub
    ((hasDerivAt_const δ (ab * ((0 : ℕ) + 1 / 2 : ℝ))).add
      ((hasDerivAt_omegaGap_delta 0 af ab hα δ).const_mul (1 / 2 : ℝ)))
  refine (hd.congr_of_eventuallyEq (.of_forall fun d ↦ by
    rw [energyGapPlusPlus_apply, instEnergy_true, instEnergy_true]; norm_num)).congr_deriv ?_
  norm_num; ring

/-- Strict monotonicity of the resonance gap `δ ↦ Δ_0^{++}(α e^δ)` for all `af, ab : ℝ` and
`α ≠ 0` (`MovingBoundRev.tex:1045-1047`). -/
theorem strictMono_energyGapPlusPlus_delta (af ab : ℝ) {α : ℂ} (hα : α ≠ 0) :
    StrictMono (fun δ : ℝ ↦ energyGapPlusPlus 0 af ab (α * (Real.exp δ : ℂ))) := by
  refine strictMono_of_deriv_pos fun δ ↦ ?_
  rw [(hasDerivAt_energyGapPlusPlus_delta af ab hα δ).deriv]
  set g := α * (Real.exp δ : ℂ)
  have hΩ0 : 0 < omegaGap 0 af ab g := (omegaGap_delta_pos_and_abs_lt 0 af ab δ hα).1
  have hΩ2 : 0 < omegaGap 2 af ab g := (omegaGap_delta_pos_and_abs_lt 2 af ab δ hα).1
  have h3gt : omegaGap 2 af ab g < 3 * omegaGap 0 af ab g := by
    rw [← Real.sqrt_sq hΩ2.le, show 3 * omegaGap 0 af ab g =
      Real.sqrt (9 * omegaGap 0 af ab g ^ 2) by
      rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        Real.sqrt_sq hΩ0.le]]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [omegaGap_sq, omegaGap_sq]; norm_num
    have hgp : 0 < ‖g‖ := norm_pos_iff.mpr (mul_ne_zero hα (Complex.ofReal_ne_zero.mpr
      (Real.exp_ne_zero δ)))
    nlinarith [sq_nonneg (ab + af), sq_pos_of_pos hgp]
  have hfac : 0 < 3 / omegaGap 2 af ab g - 1 / omegaGap 0 af ab g := by
    rw [sub_pos, div_lt_div_iff₀ hΩ0 hΩ2]; linarith
  have hαp : 0 < ‖α‖ := norm_pos_iff.mpr hα
  exact mul_pos (by positivity) hfac

/-- Explicit derivative of the mixing angle `δ ↦ θ_m(α e^δ)` for `α ≠ 0`. -/
theorem hasDerivAt_mixingAngle_delta (m : ℕ) (af ab : ℝ) {α : ℂ} (hα : α ≠ 0) (δ : ℝ) :
    HasDerivAt (fun d ↦ mixingAngle m af ab (α * (Real.exp d : ℂ)))
      (-(ab + af) * ‖α‖ * Real.exp δ * Real.sqrt ((m : ℝ) + 1) /
        omegaGap m af ab (α * (Real.exp δ : ℂ)) ^ 2) δ := by
  obtain ⟨hΩ, hIoo⟩ := omegaGap_delta_pos_and_abs_lt m af ab δ hα
  set Ω := omegaGap m af ab (α * (Real.exp δ : ℂ)); set r := Real.sqrt ((m : ℝ) + 1)
  have hαp : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hΩ_der := hasDerivAt_omegaGap_delta m af ab hα δ
  have harg : HasDerivAt (fun d ↦ -(ab + af) / omegaGap m af ab (α * (Real.exp d : ℂ)))
      ((ab + af) * (4 * ‖α‖ ^ 2 * Real.exp (2 * δ) * ((m : ℝ) + 1) / Ω) / Ω ^ 2) δ :=
    ((hasDerivAt_const δ (-(ab + af))).div hΩ_der hΩ.ne').congr_deriv (by
      dsimp only [Ω]; field_simp [hΩ.ne']; ring)
  refine (((Real.hasDerivAt_arccos hIoo.1.ne' hIoo.2.ne).comp δ harg).const_mul
    (1 / 2 : ℝ)).congr_of_eventuallyEq
    (.of_forall fun d ↦ mixingAngle_def m af ab (α * (Real.exp d : ℂ))) |>.congr_deriv ?_
  have hrt : r ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hsq := omegaGap_sq m af ab (α * (Real.exp δ : ℂ))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos δ).le] at hsq
  have h1sub : Real.sqrt (1 - (-(ab + af) / Ω) ^ 2) = 2 * ‖α‖ * Real.exp δ * r / Ω := by
    rw [show 1 - (-(ab + af) / Ω) ^ 2 = (2 * ‖α‖ * Real.exp δ * r / Ω) ^ 2 by
      field_simp [hΩ.ne']; nlinarith [hsq, hrt], Real.sqrt_sq (by positivity)]
  rw [h1sub, show Real.exp (2 * δ) = Real.exp δ ^ 2 by rw [sq, ← Real.exp_add, two_mul]]
  dsimp only [Ω, r]
  field_simp [hΩ.ne', hαp.ne', (Real.exp_pos δ).ne', (Real.sqrt_pos.mpr (by
    positivity : (0 : ℝ) < (m : ℝ) + 1)).ne']
  rw [Real.sq_sqrt (by positivity)]; ring

/-- Exact `δ`-derivative of the upward transition coefficient `B_0^{++}(α e^δ)`. -/
theorem hasDerivAt_coeffB_zero_delta (af ab : ℝ) {α : ℂ} (hα : α ≠ 0) (δ : ℝ) :
    let g := α * (Real.exp δ : ℂ)
    let θ₀ := mixingAngle 0 af ab g; let θ₂ := mixingAngle 2 af ab g
    let θ₀' := -(ab + af) * ‖α‖ * Real.exp δ * Real.sqrt 1 / omegaGap 0 af ab g ^ 2
    let θ₂' := -(ab + af) * ‖α‖ * Real.exp δ * Real.sqrt 3 / omegaGap 2 af ab g ^ 2
    HasDerivAt (fun d : ℝ ↦ coeffB 0 true true af ab (α * (Real.exp d : ℂ)))
      (θ₂' * (Real.cos θ₂ * Real.sin θ₀ * Real.sqrt 6 -
          Real.sin θ₂ * Real.cos θ₀ * Real.sqrt 2) +
        θ₀' * (Real.sin θ₂ * Real.cos θ₀ * Real.sqrt 6 -
          Real.cos θ₂ * Real.sin θ₀ * Real.sqrt 2)) δ := by
  have h0 := hasDerivAt_mixingAngle_delta 0 af ab hα δ
  have h2 := hasDerivAt_mixingAngle_delta 2 af ab hα δ
  refine ((((h2.cos.mul h0.cos).mul_const (Real.sqrt 2)).add
    ((h2.sin.mul h0.sin).mul_const (Real.sqrt 6))).congr_of_eventuallyEq
    (.of_forall fun d ↦ by rw [coeffB_true_true]; norm_num)).congr_deriv ?_
  simp only [Nat.cast_zero, Nat.cast_ofNat, zero_add]; norm_num; ring

private lemma mixingAngle_tan_cross (m : ℕ) (af ab : ℝ) {g : ℂ} (hg : g ≠ 0) :
    (omegaGap m af ab g + (ab + af)) * Real.cos (mixingAngle m af ab g) =
      2 * ‖g‖ * Real.sqrt ((m : ℝ) + 1) * Real.sin (mixingAngle m af ab g) := by
  set θ := mixingAngle m af ab g; set Ω := omegaGap m af ab g
  have hΩ : Ω ≠ 0 := (omegaGap_ne_zero_iff m af ab g).mpr (.inr hg)
  have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
    (mixingAngle_pos_of_ne_zero m af ab hg)
    (by linarith [Real.pi_pos, mixingAngle_lt_pi_div_two_of_ne_zero m af ab hg])
  have h1 : 2 * Real.sin θ ^ 2 = (Ω + (ab + af)) / Ω := by
    have hcos := cos_two_mul_mixingAngle m af ab g hΩ
    have hs : 2 * Real.sin θ ^ 2 = 1 - Real.cos (2 * θ) := by
      rw [Real.cos_two_mul']; have := Real.cos_sq_add_sin_sq θ; linarith
    rw [hs, hcos]; dsimp only [Ω] at hΩ ⊢; field_simp [hΩ]; ring
  have h2 : 2 * Real.sin θ * Real.cos θ = 2 * ‖g‖ * Real.sqrt ((m : ℝ) + 1) / Ω := by
    simpa [Real.sin_two_mul] using sin_two_mul_mixingAngle m af ab g hΩ
  apply mul_left_cancel₀ hs_pos.ne'
  calc Real.sin θ * ((Ω + (ab + af)) * Real.cos θ)
      = Ω * ((Ω + (ab + af)) / Ω) * (Real.sin θ * Real.cos θ) := by field_simp [hΩ]
    _ = Ω * (2 * Real.sin θ ^ 2) * (Real.sin θ * Real.cos θ) := by rw [h1]
    _ = Ω * (2 * Real.sin θ * Real.cos θ) * Real.sin θ ^ 2 := by ring
    _ = Ω * (2 * ‖g‖ * Real.sqrt ((m : ℝ) + 1) / Ω) * Real.sin θ ^ 2 := by rw [h2]
    _ = Real.sin θ * (2 * ‖g‖ * Real.sqrt ((m : ℝ) + 1) * Real.sin θ) := by field_simp [hΩ]

/-- Key mixing-angle cross-inequalities between sectors `0` and `2` when `A_b + A_f > 0`
and `g ≠ 0` (`MovingBoundRev.tex:1072-1076`). -/
theorem mixingAngle_zero_two_cross_ineq (af ab : ℝ) (hab : 0 < ab + af) {g : ℂ} (hg : g ≠ 0) :
    let θ₀ := mixingAngle 0 af ab g; let θ₂ := mixingAngle 2 af ab g
    Real.cos θ₂ * Real.sin θ₀ < Real.sqrt 3 * Real.sin θ₂ * Real.cos θ₀ ∧
      Real.sin θ₂ * Real.cos θ₀ * Real.sqrt 2 < Real.cos θ₂ * Real.sin θ₀ * Real.sqrt 6 := by
  intro θ₀ θ₂
  have h0 := mixingAngle_tan_cross 0 af ab hg; have h2 := mixingAngle_tan_cross 2 af ab hg
  norm_num at h0 h2
  have hc0 : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, mixingAngle_pos_of_ne_zero 0 af ab hg],
      mixingAngle_lt_pi_div_two_of_ne_zero 0 af ab hg⟩
  have hc2 : 0 < Real.cos θ₂ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, mixingAngle_pos_of_ne_zero 2 af ab hg],
      mixingAngle_lt_pi_div_two_of_ne_zero 2 af ab hg⟩
  have hΩ0 : 0 < omegaGap 0 af ab g := by rw [omegaGap_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hΩ2 : 0 < omegaGap 2 af ab g := by rw [omegaGap_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hgp : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hΩ_lt : omegaGap 0 af ab g < omegaGap 2 af ab g := by
    rw [omegaGap_def, omegaGap_def]; refine Real.sqrt_lt_sqrt (by positivity) ?_
    norm_num; nlinarith [sq_pos_of_pos hgp]
  have h3Ω_gt : omegaGap 2 af ab g < 3 * omegaGap 0 af ab g := by
    rw [← Real.sqrt_sq hΩ2.le, show 3 * omegaGap 0 af ab g =
      Real.sqrt (9 * omegaGap 0 af ab g ^ 2) by
      rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), Real.sqrt_sq hΩ0.le]]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [omegaGap_sq, omegaGap_sq]; norm_num; nlinarith [sq_pos_of_pos hgp]
  have h_first : Real.cos θ₂ * Real.sin θ₀ < Real.sqrt 3 * Real.sin θ₂ * Real.cos θ₀ := by
    have hmul : 2 * ‖g‖ * (Real.cos θ₂ * Real.sin θ₀) <
        2 * ‖g‖ * (Real.sqrt 3 * Real.sin θ₂ * Real.cos θ₀) := by
      calc 2 * ‖g‖ * (Real.cos θ₂ * Real.sin θ₀)
          = Real.cos θ₂ * (2 * ‖g‖ * Real.sin θ₀) := by ring
        _ = Real.cos θ₂ * ((omegaGap 0 af ab g + (ab + af)) * Real.cos θ₀) := by rw [← h0]
        _ < Real.cos θ₂ * ((omegaGap 2 af ab g + (ab + af)) * Real.cos θ₀) := by
            nlinarith [mul_pos hc2 hc0]
        _ = Real.cos θ₀ * (2 * ‖g‖ * Real.sqrt 3 * Real.sin θ₂) := by rw [← h2]; ring
        _ = 2 * ‖g‖ * (Real.sqrt 3 * Real.sin θ₂ * Real.cos θ₀) := by ring
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  have hsqrt6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h_mid : Real.sin θ₂ * Real.cos θ₀ < Real.sqrt 3 * Real.cos θ₂ * Real.sin θ₀ := by
    have hr3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hr3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hmul : 2 * ‖g‖ * Real.sqrt 3 * (Real.sin θ₂ * Real.cos θ₀) <
        2 * ‖g‖ * Real.sqrt 3 * (Real.sqrt 3 * Real.cos θ₂ * Real.sin θ₀) := by
      calc 2 * ‖g‖ * Real.sqrt 3 * (Real.sin θ₂ * Real.cos θ₀)
          = (2 * ‖g‖ * Real.sqrt 3 * Real.sin θ₂) * Real.cos θ₀ := by ring
        _ = (omegaGap 2 af ab g + (ab + af)) * Real.cos θ₂ * Real.cos θ₀ := by rw [← h2]
        _ < (3 * (omegaGap 0 af ab g + (ab + af))) * Real.cos θ₂ * Real.cos θ₀ := by
            nlinarith [mul_pos hc2 hc0]
        _ = Real.sqrt 3 * Real.sqrt 3 * Real.cos θ₂ *
              ((omegaGap 0 af ab g + (ab + af)) * Real.cos θ₀) := by rw [hr3sq]; ring
        _ = Real.sqrt 3 * Real.sqrt 3 * Real.cos θ₂ * (2 * ‖g‖ * Real.sin θ₀) := by rw [h0]
        _ = 2 * ‖g‖ * Real.sqrt 3 * (Real.sqrt 3 * Real.cos θ₂ * Real.sin θ₀) := by ring
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  refine ⟨h_first, ?_⟩
  rw [hsqrt6]; have hr2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); nlinarith

/-- Strict anti-monotonicity of `δ ↦ B_0^{++}(α e^δ)` whenever `A_b + A_f > 0` and `α ≠ 0`. -/
theorem strictAnti_coeffB_zero_delta (af ab : ℝ) (hab : 0 < ab + af) {α : ℂ} (hα : α ≠ 0) :
    StrictAnti (fun δ : ℝ ↦ coeffB 0 true true af ab (α * (Real.exp δ : ℂ))) := by
  refine strictAnti_of_deriv_neg fun δ ↦ ?_
  rw [(hasDerivAt_coeffB_zero_delta af ab hα δ).deriv]
  set g := α * (Real.exp δ : ℂ)
  have hg : g ≠ 0 := mul_ne_zero hα (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero δ))
  obtain ⟨h1, h2⟩ := mixingAngle_zero_two_cross_ineq af ab hab hg
  have hsqrt6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hfac1 : 0 < Real.cos (mixingAngle 2 af ab g) * Real.sin (mixingAngle 0 af ab g) *
      Real.sqrt 6 - Real.sin (mixingAngle 2 af ab g) * Real.cos (mixingAngle 0 af ab g) *
      Real.sqrt 2 := by linarith
  have hfac2 : 0 < Real.sin (mixingAngle 2 af ab g) * Real.cos (mixingAngle 0 af ab g) *
      Real.sqrt 6 - Real.cos (mixingAngle 2 af ab g) * Real.sin (mixingAngle 0 af ab g) *
      Real.sqrt 2 := by
    have hr2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); rw [hsqrt6]; nlinarith
  have hαp : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hΩ0 := (omegaGap_delta_pos_and_abs_lt 0 af ab δ hα).1
  have hΩ2 := (omegaGap_delta_pos_and_abs_lt 2 af ab δ hα).1
  have hθ0' : -(ab + af) * ‖α‖ * Real.exp δ * Real.sqrt 1 / omegaGap 0 af ab g ^ 2 < 0 := by
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hΩ0)
    have hpos : 0 < (ab + af) * ‖α‖ * Real.exp δ * Real.sqrt 1 := by positivity
    linarith
  have hθ2' : -(ab + af) * ‖α‖ * Real.exp δ * Real.sqrt 3 / omegaGap 2 af ab g ^ 2 < 0 := by
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hΩ2)
    have hr3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hpos : 0 < (ab + af) * ‖α‖ * Real.exp δ * Real.sqrt 3 := by positivity
    linarith
  nlinarith [mul_neg_of_neg_of_pos hθ2' hfac1, mul_neg_of_neg_of_pos hθ0' hfac2]

/-- Strict anti-monotonicity of `δ ↦ (B_0^{++}(α e^δ))²` whenever `A_b + A_f > 0` and
`α ≠ 0` (`MovingBoundRev.tex:1072-1076`, `Transdelta.pdf`). -/
theorem strictAnti_coeffB_zero_sq_delta (af ab : ℝ) (hab : 0 < ab + af) {α : ℂ} (hα : α ≠ 0) :
    StrictAnti (fun δ : ℝ ↦ coeffB 0 true true af ab (α * (Real.exp δ : ℂ)) ^ 2) := by
  intro δ₁ δ₂ hδ
  have hlt := strictAnti_coeffB_zero_delta af ab hab hα hδ
  have hpos := coeffB_pos 0 af ab (α * (Real.exp δ₂ : ℂ))
  nlinarith

/-- Purely algebraic expression for `B_0^{++}(g)²` in terms of `Ω₀, Ω₂, A_b + A_f, |g|`. -/
theorem coeffB_zero_sq_eq (af ab : ℝ) {g : ℂ} (hΩ0 : omegaGap 0 af ab g ≠ 0)
    (hΩ2 : omegaGap 2 af ab g ≠ 0) : coeffB 0 true true af ab g ^ 2 =
      2 + ((ab + af) * (omegaGap 0 af ab g + omegaGap 2 af ab g) +
        2 * (ab + af) ^ 2 + 12 * ‖g‖ ^ 2) / (omegaGap 0 af ab g * omegaGap 2 af ab g) := by
  set c := ab + af; set Ω₀ := omegaGap 0 af ab g; set Ω₂ := omegaGap 2 af ab g
  set θ₀ := mixingAngle 0 af ab g; set θ₂ := mixingAngle 2 af ab g
  have hcs0 : Real.cos θ₀ ^ 2 = (Ω₀ - c) / (2 * Ω₀) ∧ Real.sin θ₀ ^ 2 = (Ω₀ + c) / (2 * Ω₀) := by
    have hcos := cos_two_mul_mixingAngle 0 af ab g hΩ0
    have hc2 : Real.cos θ₀ ^ 2 = (1 + Real.cos (2 * θ₀)) / 2 := by rw [Real.cos_two_mul]; ring
    have hs2 : Real.sin θ₀ ^ 2 = (1 - Real.cos (2 * θ₀)) / 2 := by
      rw [Real.cos_two_mul']; have := Real.cos_sq_add_sin_sq θ₀; linarith
    refine ⟨?_, ?_⟩ <;> [rw [hc2, hcos]; rw [hs2, hcos]] <;>
      · dsimp only [Ω₀] at hΩ0 ⊢; field_simp [hΩ0]; ring
  have hcs2 : Real.cos θ₂ ^ 2 = (Ω₂ - c) / (2 * Ω₂) ∧ Real.sin θ₂ ^ 2 = (Ω₂ + c) / (2 * Ω₂) := by
    have hcos := cos_two_mul_mixingAngle 2 af ab g hΩ2
    have hc2 : Real.cos θ₂ ^ 2 = (1 + Real.cos (2 * θ₂)) / 2 := by rw [Real.cos_two_mul]; ring
    have hs2 : Real.sin θ₂ ^ 2 = (1 - Real.cos (2 * θ₂)) / 2 := by
      rw [Real.cos_two_mul']; have := Real.cos_sq_add_sin_sq θ₂; linarith
    refine ⟨?_, ?_⟩ <;> [rw [hc2, hcos]; rw [hs2, hcos]] <;>
      · dsimp only [Ω₂] at hΩ2 ⊢; field_simp [hΩ2]; ring
  have hs0 : 2 * Real.sin θ₀ * Real.cos θ₀ = 2 * ‖g‖ / Ω₀ := by
    simpa [Real.sin_two_mul] using sin_two_mul_mixingAngle 0 af ab g hΩ0
  have hs2 : 2 * Real.sin θ₂ * Real.cos θ₂ = 2 * ‖g‖ * Real.sqrt 3 / Ω₂ := by
    have h := sin_two_mul_mixingAngle 2 af ab g hΩ2
    rw [Real.sin_two_mul] at h; norm_num at h; exact h
  have hrt : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hcross : 2 * (Real.cos θ₂ * Real.cos θ₀ * Real.sqrt 2) *
      (Real.sin θ₂ * Real.sin θ₀ * Real.sqrt 6) = 12 * ‖g‖ ^ 2 / (Ω₀ * Ω₂) := by
    calc 2 * (Real.cos θ₂ * Real.cos θ₀ * Real.sqrt 2) *
          (Real.sin θ₂ * Real.sin θ₀ * Real.sqrt 6)
        = (2 * Real.sin θ₂ * Real.cos θ₂) * (2 * Real.sin θ₀ * Real.cos θ₀) *
            ((Real.sqrt 2 * Real.sqrt 6) / 2) := by ring
      _ = (2 * ‖g‖ * Real.sqrt 3 / Ω₂) * (2 * ‖g‖ / Ω₀) * Real.sqrt 3 := by rw [hs2, hs0, hrt]; ring
      _ = 4 * ‖g‖ ^ 2 * (Real.sqrt 3 * Real.sqrt 3) / (Ω₀ * Ω₂) := by ring
      _ = 12 * ‖g‖ ^ 2 / (Ω₀ * Ω₂) := by rw [Real.mul_self_sqrt (by norm_num)]; ring
  rw [coeffB_true_true]; norm_num
  calc (Real.cos θ₂ * Real.cos θ₀ * Real.sqrt 2 + Real.sin θ₂ * Real.sin θ₀ * Real.sqrt 6) ^ 2
      = Real.cos θ₂ ^ 2 * Real.cos θ₀ ^ 2 * Real.sqrt 2 ^ 2 + Real.sin θ₂ ^ 2 * Real.sin θ₀ ^ 2 *
          Real.sqrt 6 ^ 2 + 2 * (Real.cos θ₂ * Real.cos θ₀ * Real.sqrt 2) *
            (Real.sin θ₂ * Real.sin θ₀ * Real.sqrt 6) := by ring
    _ = ((Ω₂ - c) / (2 * Ω₂)) * ((Ω₀ - c) / (2 * Ω₀)) * 2 +
          ((Ω₂ + c) / (2 * Ω₂)) * ((Ω₀ + c) / (2 * Ω₀)) * 6 + 12 * ‖g‖ ^ 2 / (Ω₀ * Ω₂) := by
        rw [hcs0.1, hcs0.2, hcs2.1, hcs2.2, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (by norm_num), hcross]
    _ = 2 + (c * (Ω₀ + Ω₂) + 2 * c ^ 2 + 12 * ‖g‖ ^ 2) / (Ω₀ * Ω₂) := by
        field_simp [hΩ0, hΩ2]; ring

private lemma transdelta_g_tight :
    (0.137202 : ℝ) < 0.25 * Real.exp (-0.6) ∧ 0.25 * Real.exp (-0.6) < 0.137204 ∧
      (0.556384 : ℝ) < 0.25 * Real.exp 0.8 ∧ 0.25 * Real.exp 0.8 < 0.556386 := by
  have h06l := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.6 by norm_num) 7
  have h06h := Real.exp_bound' (show (0 : ℝ) ≤ 0.6 by norm_num) (show (0.6 : ℝ) ≤ 1 by norm_num)
    (by decide : 0 < 7)
  have h08l := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.8 by norm_num) 8
  have h08h := Real.exp_bound' (show (0 : ℝ) ≤ 0.8 by norm_num) (show (0.8 : ℝ) ≤ 1 by norm_num)
    (by decide : 0 < 8)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    at h06l h06h h08l h08h
  norm_num at h06l h06h h08l h08h
  rw [show (-0.6 : ℝ) = -(0.6 : ℝ) by norm_num, Real.exp_neg]
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · rw [← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]; linarith
  · rw [← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]; linarith

/-- Quantitative coupling bounds matching Table `gappeaks` (`MovingBoundRev.tex:1056-1058`). -/
theorem transdelta_g_bounds :
    (0.1371 : ℝ) < 0.25 * Real.exp (-0.6) ∧ 0.25 * Real.exp (-0.6) < 0.1373 ∧
      (0.25 : ℝ) * Real.exp 0 = 0.25 ∧
      0.5562 < 0.25 * Real.exp 0.8 ∧ 0.25 * Real.exp 0.8 < 0.5565 := by
  obtain ⟨h1, h2, h3, h4⟩ := transdelta_g_tight
  exact ⟨by linarith, by linarith, by simp, by linarith, by linarith⟩

private lemma omegaGap_box (n : ℕ) (g : ℂ) (lo hi : ℝ) (hhi : 0 < hi)
    (h1 : lo ^ 2 < (1 + 0.4) ^ 2 + 4 * ‖g‖ ^ 2 * ((n : ℝ) + 1))
    (h2 : (1 + 0.4) ^ 2 + 4 * ‖g‖ ^ 2 * ((n : ℝ) + 1) < hi ^ 2) :
    lo < omegaGap n 0.4 1 g ∧ omegaGap n 0.4 1 g < hi := by
  rw [omegaGap_def]; exact ⟨Real.lt_sqrt_of_sq_lt h1, (Real.sqrt_lt' hhi).mpr h2⟩

private lemma transdelta_omegaGap_bounds :
    let g₁ : ℂ := 0.25 * (Real.exp (-0.6) : ℂ)
    let g₂ : ℂ := 0.25 * (Real.exp 0 : ℂ)
    let g₃ : ℂ := 0.25 * (Real.exp 0.8 : ℂ)
    (1.4266 < omegaGap 0 0.4 1 g₁ ∧ omegaGap 0 0.4 1 g₁ < 1.4267 ∧
      1.4784 < omegaGap 2 0.4 1 g₁ ∧ omegaGap 2 0.4 1 g₁ < 1.4785) ∧
    (1.4866 < omegaGap 0 0.4 1 g₂ ∧ omegaGap 0 0.4 1 g₂ < 1.4867 ∧
      1.6462 < omegaGap 2 0.4 1 g₂ ∧ omegaGap 2 0.4 1 g₂ < 1.6463) ∧
    (1.7883 < omegaGap 0 0.4 1 g₃ ∧ omegaGap 0 0.4 1 g₃ < 1.7884 ∧
      2.3821 < omegaGap 2 0.4 1 g₃ ∧ omegaGap 2 0.4 1 g₃ < 2.3822) := by
  intro g₁ g₂ g₃; obtain ⟨hg1l, hg1h, hg3l, hg3h⟩ := transdelta_g_tight
  have hn1 : ‖g₁‖ = 0.25 * Real.exp (-0.6) := by
    dsimp only [g₁]; rw [norm_coupling_delta]; norm_num
  have hn2 : ‖g₂‖ = 0.25 := by
    dsimp only [g₂]; rw [norm_coupling_delta]; norm_num
  have hn3 : ‖g₃‖ = 0.25 * Real.exp 0.8 := by
    dsimp only [g₃]; rw [norm_coupling_delta]; norm_num
  have h10 := omegaGap_box 0 g₁ 1.4266 1.4267 (by norm_num) (by rw [hn1]; norm_num; nlinarith)
    (by rw [hn1]; norm_num; nlinarith)
  have h12 := omegaGap_box 2 g₁ 1.4784 1.4785 (by norm_num) (by rw [hn1]; norm_num; nlinarith)
    (by rw [hn1]; norm_num; nlinarith)
  have h20 := omegaGap_box 0 g₂ 1.4866 1.4867 (by norm_num) (by rw [hn2]; norm_num)
    (by rw [hn2]; norm_num)
  have h22 := omegaGap_box 2 g₂ 1.6462 1.6463 (by norm_num) (by rw [hn2]; norm_num)
    (by rw [hn2]; norm_num)
  have h30 := omegaGap_box 0 g₃ 1.7883 1.7884 (by norm_num) (by rw [hn3]; norm_num; nlinarith)
    (by rw [hn3]; norm_num; nlinarith)
  have h32 := omegaGap_box 2 g₃ 2.3821 2.3822 (by norm_num) (by rw [hn3]; norm_num; nlinarith)
    (by rw [hn3]; norm_num; nlinarith)
  exact ⟨⟨h10.1, h10.2, h12.1, h12.2⟩, ⟨h20.1, h20.2, h22.1, h22.2⟩,
    ⟨h30.1, h30.2, h32.1, h32.2⟩⟩

/-- Quantitative verification of the analytical resonance gaps `Δ_0^{++}(δ)` in Table `gappeaks`
(`MovingBoundRev.tex:1056-1058`, `Transdelta.pdf`). -/
theorem transdelta_gap_table_bounds :
    let Δ (δ : ℝ) := energyGapPlusPlus 0 0.4 1 (0.25 * (Real.exp δ : ℂ))
    2.0258 < Δ (-0.6) ∧ Δ (-0.6) < 2.0261 ∧ 2.0797 < Δ 0 ∧ Δ 0 < 2.0799 ∧
      2.2968 < Δ 0.8 ∧ Δ 0.8 < 2.2970 ∧ Δ (-0.6) < Δ 0 ∧ Δ 0 < Δ 0.8 := by
  intro Δ
  obtain ⟨⟨h10l, h10h, h12l, h12h⟩, ⟨h20l, h20h, h22l, h22h⟩, ⟨h30l, h30h, h32l, h32h⟩⟩ :=
    transdelta_omegaGap_bounds
  have heq (δ : ℝ) : Δ δ = 2 + (omegaGap 2 0.4 1 (0.25 * (Real.exp δ : ℂ)) -
      omegaGap 0 0.4 1 (0.25 * (Real.exp δ : ℂ))) / 2 := by
    simp only [Δ, energyGapPlusPlus_apply, instEnergy_true]; ring
  rw [heq (-0.6), heq 0, heq 0.8]
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private lemma coeffB_zero_sq_box (g : ℂ) (gl gh o0l o0h o2l o2h blo bhi : ℝ)
    (ho0l : 0 < o0l) (ho2l : 0 < o2l) (hgl0 : 0 ≤ gl) (hgl : gl ≤ ‖g‖) (hgh : ‖g‖ ≤ gh)
    (ho0a : o0l ≤ omegaGap 0 0.4 1 g) (ho0b : omegaGap 0 0.4 1 g ≤ o0h)
    (ho2a : o2l ≤ omegaGap 2 0.4 1 g) (ho2b : omegaGap 2 0.4 1 g ≤ o2h)
    (hblo : blo < 2 + ((1 + 0.4) * (o0l + o2l) + 2 * (1 + 0.4) ^ 2 + 12 * gl ^ 2) / (o0h * o2h))
    (hbhi : 2 + ((1 + 0.4) * (o0h + o2h) + 2 * (1 + 0.4) ^ 2 + 12 * gh ^ 2) / (o0l * o2l) < bhi) :
    blo < coeffB 0 true true 0.4 1 g ^ 2 ∧ coeffB 0 true true 0.4 1 g ^ 2 < bhi := by
  have hΩ0 : 0 < omegaGap 0 0.4 1 g := lt_of_lt_of_le ho0l ho0a
  have hΩ2 : 0 < omegaGap 2 0.4 1 g := lt_of_lt_of_le ho2l ho2a
  have hprod_pos : 0 < omegaGap 0 0.4 1 g * omegaGap 2 0.4 1 g := mul_pos hΩ0 hΩ2
  have ho0h : 0 < o0h := lt_of_lt_of_le hΩ0 ho0b
  have ho2h : 0 < o2h := lt_of_lt_of_le hΩ2 ho2b
  have hgh0 : 0 ≤ gh := le_trans hgl0 (le_trans hgl hgh)
  have hgl_sq : gl ^ 2 ≤ ‖g‖ ^ 2 := sq_le_sq' (by linarith) hgl
  have hgh_sq : ‖g‖ ^ 2 ≤ gh ^ 2 := sq_le_sq' (by linarith [norm_nonneg g]) hgh
  have hnum_lo : (1 + 0.4) * (o0l + o2l) + 2 * (1 + 0.4) ^ 2 + 12 * gl ^ 2 ≤
      (1 + 0.4) * (omegaGap 0 0.4 1 g + omegaGap 2 0.4 1 g) +
        2 * (1 + 0.4) ^ 2 + 12 * ‖g‖ ^ 2 := by linarith
  have hnum_hi : (1 + 0.4) * (omegaGap 0 0.4 1 g + omegaGap 2 0.4 1 g) +
        2 * (1 + 0.4) ^ 2 + 12 * ‖g‖ ^ 2 ≤
      (1 + 0.4) * (o0h + o2h) + 2 * (1 + 0.4) ^ 2 + 12 * gh ^ 2 := by linarith
  have hden_le : omegaGap 0 0.4 1 g * omegaGap 2 0.4 1 g ≤ o0h * o2h :=
    mul_le_mul ho0b ho2b hΩ2.le ho0h.le
  have hden_ge : o0l * o2l ≤ omegaGap 0 0.4 1 g * omegaGap 2 0.4 1 g :=
    mul_le_mul ho0a ho2a ho2l.le hΩ0.le
  have hnum0 : 0 ≤ (1 + 0.4) * (o0l + o2l) + 2 * (1 + 0.4) ^ 2 + 12 * gl ^ 2 := by nlinarith
  have hnum1 : 0 ≤ (1 + 0.4) * (omegaGap 0 0.4 1 g + omegaGap 2 0.4 1 g) +
      2 * (1 + 0.4) ^ 2 + 12 * ‖g‖ ^ 2 := by positivity
  have hfrac_lo : ((1 + 0.4) * (o0l + o2l) + 2 * (1 + 0.4) ^ 2 + 12 * gl ^ 2) / (o0h * o2h) ≤
      ((1 + 0.4) * (omegaGap 0 0.4 1 g + omegaGap 2 0.4 1 g) +
        2 * (1 + 0.4) ^ 2 + 12 * ‖g‖ ^ 2) / (omegaGap 0 0.4 1 g * omegaGap 2 0.4 1 g) := by
    rw [div_le_div_iff₀ (mul_pos ho0h ho2h) hprod_pos]
    exact mul_le_mul hnum_lo hden_le hprod_pos.le (by positivity)
  have hfrac_hi : ((1 + 0.4) * (omegaGap 0 0.4 1 g + omegaGap 2 0.4 1 g) +
        2 * (1 + 0.4) ^ 2 + 12 * ‖g‖ ^ 2) / (omegaGap 0 0.4 1 g * omegaGap 2 0.4 1 g) ≤
      ((1 + 0.4) * (o0h + o2h) + 2 * (1 + 0.4) ^ 2 + 12 * gh ^ 2) / (o0l * o2l) := by
    rw [div_le_div_iff₀ hprod_pos (mul_pos ho0l ho2l)]
    exact mul_le_mul hnum_hi hden_ge (mul_pos ho0l ho2l).le (by positivity)
  rw [coeffB_zero_sq_eq 0.4 1 hΩ0.ne' hΩ2.ne']; exact ⟨by linarith, by linarith⟩

/-- Quantitative verification of eq. (1075): `|B_0^{++}(-0.6)|² ∈ (5.89, 5.90)`,
`|B_0^{++}(0)|² ∈ (5.69, 5.71)`, `|B_0^{++}(0.8)|² ∈ (5.15, 5.17)`, and strict ordering. -/
theorem transdelta_B_sq_bounds :
    let Bsq (δ : ℝ) := coeffB 0 true true 0.4 1 (0.25 * (Real.exp δ : ℂ)) ^ 2
    5.89 < Bsq (-0.6) ∧ Bsq (-0.6) < 5.90 ∧ 5.69 < Bsq 0 ∧ Bsq 0 < 5.71 ∧
      5.15 < Bsq 0.8 ∧ Bsq 0.8 < 5.17 ∧ Bsq 0.8 < Bsq 0 ∧ Bsq 0 < Bsq (-0.6) := by
  intro Bsq
  obtain ⟨⟨h10l, h10h, h12l, h12h⟩, ⟨h20l, h20h, h22l, h22h⟩, ⟨h30l, h30h, h32l, h32h⟩⟩ :=
    transdelta_omegaGap_bounds
  obtain ⟨hg1l, hg1h, hg3l, hg3h⟩ := transdelta_g_tight
  have hn1 : ‖(0.25 : ℂ) * (Real.exp (-0.6) : ℂ)‖ = 0.25 * Real.exp (-0.6) := by
    rw [norm_coupling_delta]; norm_num
  have hn2 : ‖(0.25 : ℂ) * (Real.exp 0 : ℂ)‖ = 0.25 := by
    rw [norm_coupling_delta]; norm_num
  have hn3 : ‖(0.25 : ℂ) * (Real.exp 0.8 : ℂ)‖ = 0.25 * Real.exp 0.8 := by
    rw [norm_coupling_delta]; norm_num
  have hb1 := coeffB_zero_sq_box (0.25 * (Real.exp (-0.6) : ℂ))
    0.137202 0.137204 1.4266 1.4267 1.4784 1.4785 5.89 5.90
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [hn1]; exact hg1l.le) (by rw [hn1]; exact hg1h.le) h10l.le h10h.le h12l.le h12h.le
    (by norm_num) (by norm_num)
  have hb2 := coeffB_zero_sq_box (0.25 * (Real.exp 0 : ℂ))
    0.25 0.25 1.4866 1.4867 1.6462 1.6463 5.69 5.71
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [hn2]) (by rw [hn2]) h20l.le h20h.le h22l.le h22h.le
    (by norm_num) (by norm_num)
  have hb3 := coeffB_zero_sq_box (0.25 * (Real.exp 0.8 : ℂ))
    0.556384 0.556386 1.7883 1.7884 2.3821 2.3822 5.15 5.17
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [hn3]; exact hg3l.le) (by rw [hn3]; exact hg3h.le) h30l.le h30h.le h32l.le h32h.le
    (by norm_num) (by norm_num)
  exact ⟨hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, by dsimp only [Bsq]; linarith,
    by dsimp only [Bsq]; linarith⟩

private lemma constBgFirstOrderProb_res_T50_eq (af ab χ₀ : ℝ) (g : ℂ) :
    let Ω := energyGapPlusPlus 0 af ab g
    constBgFirstOrderProb 0 true true af ab g (smoothPulse χ₀ Ω 50) 50 =
      (χ₀ ^ 2 / 4) * coeffB 0 true true af ab g ^ 2 * ‖∫ t in (0 : ℝ)..(50 : ℝ),
        (smoothPulse 1 Ω 50 t : ℂ) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))‖ ^ 2 := by
  intro Ω
  rw [constBgFirstOrderProb_smoothPulse_quadratic, constBgFirstOrderProb_apply,
    constBgFirstOrderAmp_apply, energyGapTwo_true_true, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring

/-- Quantitative verification of `ExactPert.pdf`: at `A_b = 1, A_f = 0.4, α = 0.25, δ = 0,
T_p = 50, Ω = Δ_0^{++}`, the first-order probability at `χ₀ = 0.04` satisfies `0.35 < P^{(1)}
< 0.38`, scales quadratically with `χ₀`, and remains `< 1` for `|χ₀| ≤ 0.04`. -/
theorem constBgFirstOrderProb_smoothPulse_exact_bound :
    let Ω := energyGapPlusPlus 0 0.4 1 0.25
    let P (χ₀ : ℝ) := constBgFirstOrderProb 0 true true 0.4 1 0.25 (smoothPulse χ₀ Ω 50) 50
    (0.35 < P 0.04 ∧ P 0.04 < 0.38) ∧ (∀ χ₀ : ℝ, |χ₀| ≤ 0.04 → P χ₀ < 1) ∧
      (∀ χ₀ : ℝ, P χ₀ = (χ₀ / 0.04) ^ 2 * P 0.04) := by
  intro Ω P
  have hΩ_ge : 2 ≤ Ω := by
    have h := transdelta_gap_table_bounds.2.2.1
    dsimp only [Ω]
    simpa using (show (2 : ℝ) < energyGapPlusPlus 0 0.4 1 (0.25 * (Real.exp 0 : ℂ)) by
      linarith).le
  have hJ := smoothPulse_resonance_norm_sq_T50 hΩ_ge
  have hB : 5.69 < coeffB 0 true true 0.4 1 0.25 ^ 2 := by
    simpa using transdelta_B_sq_bounds.2.2.1
  have hB' : coeffB 0 true true 0.4 1 0.25 ^ 2 < 5.71 := by
    simpa using transdelta_B_sq_bounds.2.2.2.1
  have hP004 : P 0.04 = (0.04 ^ 2 / 4) * coeffB 0 true true 0.4 1 0.25 ^ 2 *
      ‖∫ t in (0 : ℝ)..(50 : ℝ), (smoothPulse 1 Ω 50 t : ℂ) *
        Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))‖ ^ 2 :=
    constBgFirstOrderProb_res_T50_eq 0.4 1 0.04 0.25
  have hP_lo : 0.35 < P 0.04 := by rw [hP004]; nlinarith [hJ.1]
  have hP_hi : P 0.04 < 0.38 := by rw [hP004]; nlinarith [hJ.2]
  have hscale : ∀ χ₀ : ℝ, P χ₀ = (χ₀ / 0.04) ^ 2 * P 0.04 := fun χ₀ ↦ by
    dsimp only [P]
    rw [constBgFirstOrderProb_smoothPulse_quadratic,
      constBgFirstOrderProb_smoothPulse_quadratic 0 true true 0.4 1 0.25 0.04 Ω 50]; field_simp
  refine ⟨⟨hP_lo, hP_hi⟩, fun χ₀ hχ ↦ ?_, hscale⟩
  rw [hscale χ₀]
  have hsq : (χ₀ / 0.04) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by norm_num)]; nlinarith [sq_abs χ₀, abs_nonneg χ₀]
  nlinarith [sq_nonneg (χ₀ / 0.04)]

/-- Quantitative verification of the `Transdelta.pdf` resonant peak ordering at `A_b = 1, A_f = 0.4,
α = 0.25, χ₀ = 0.015, T_p = 50`: `P^{(1)}(-0.6) > P^{(1)}(0) > P^{(1)}(0.8) > 0`, closely
above the exact numerical peak heights `0.0479562 > 0.0465646 > 0.0427003` of Table `gappeaks`. -/
theorem transdelta_firstOrder_peak_bounds :
    let P (δ : ℝ) := let g : ℂ := 0.25 * (Real.exp δ : ℂ)
      constBgFirstOrderProb 0 true true 0.4 1 g
        (smoothPulse 0.015 (energyGapPlusPlus 0 0.4 1 g) 50) 50
    0 < P 0.8 ∧ P 0.8 < P 0 ∧ P 0 < P (-0.6) ∧ 0.051 < P (-0.6) ∧ P (-0.6) < 0.053 ∧
      0.049 < P 0 ∧ P 0 < 0.051 ∧ 0.044 < P 0.8 ∧ P 0.8 < 0.0465 := by
  intro P
  have hG := transdelta_gap_table_bounds; have hB := transdelta_B_sq_bounds
  have hJ1 := smoothPulse_resonance_norm_sq_T50
    (Ω := energyGapPlusPlus 0 0.4 1 (0.25 * (Real.exp (-0.6) : ℂ))) (by linarith [hG.1])
  have hJ2 := smoothPulse_resonance_norm_sq_T50
    (Ω := energyGapPlusPlus 0 0.4 1 (0.25 * (Real.exp 0 : ℂ))) (by linarith [hG.2.2.1])
  have hJ3 := smoothPulse_resonance_norm_sq_T50
    (Ω := energyGapPlusPlus 0 0.4 1 (0.25 * (Real.exp 0.8 : ℂ))) (by linarith [hG.2.2.2.2.1])
  have heq (δ : ℝ) : P δ = (0.015 ^ 2 / 4) * coeffB 0 true true 0.4 1
      (0.25 * (Real.exp δ : ℂ)) ^ 2 * ‖∫ t in (0 : ℝ)..(50 : ℝ),
        (smoothPulse 1 (energyGapPlusPlus 0 0.4 1 (0.25 * (Real.exp δ : ℂ))) 50 t : ℂ) *
          Complex.exp (Complex.I * ((energyGapPlusPlus 0 0.4 1
            (0.25 * (Real.exp δ : ℂ)) * t : ℝ) : ℂ))‖ ^ 2 :=
    constBgFirstOrderProb_res_T50_eq 0.4 1 0.015 (0.25 * (Real.exp δ : ℂ))
  have h1_lo : 0.051 < P (-0.6) := by rw [heq (-0.6)]; nlinarith [hB.1, hJ1.1]
  have h1_hi : P (-0.6) < 0.053 := by rw [heq (-0.6)]; nlinarith [hB.2.1, hJ1.2]
  have h2_lo : 0.049 < P 0 := by rw [heq 0]; nlinarith [hB.2.2.1, hJ2.1]
  have h2_hi : P 0 < 0.051 := by rw [heq 0]; nlinarith [hB.2.2.2.1, hJ2.2]
  have h3_lo : 0.044 < P 0.8 := by rw [heq 0.8]; nlinarith [hB.2.2.2.2.1, hJ3.1]
  have h3_hi : P 0.8 < 0.0465 := by rw [heq 0.8]; nlinarith [hB.2.2.2.2.2.1, hJ3.2]
  exact ⟨by linarith, by linarith, by linarith, h1_lo, h1_hi, h2_lo, h2_hi, h3_lo, h3_hi⟩

end MetricAsymmetryControl

end Papers.arxiv_2605_20019
