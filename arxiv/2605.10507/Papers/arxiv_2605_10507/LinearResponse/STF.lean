module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.LinearResponse.Core
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Sinusoidal Transverse Force (STF) Shear Viscosity Formalism (§3.3.2)

This module formalizes the sinusoidal transverse force (STF) shear viscosity section (§3.3,
L840–875) of `arXiv:2605.10507`:
1. Transverse forcing field `stfForceField`, flattened variant `stfForceFieldFlat`, and zero
   divergence (`stfForceField_div_free`).
2. Conjugate flux `stfConjugateFlux`, integration by parts (`integral_stfForcePert_eq`), and
   `L^2(\mu)` / centering results for `empiricalFourierFlux` and `stfConjugateFlux`.
3. Linear-response and Green–Kubo representation of `empiricalFourierFlux`
   (`stf_empiricalFourierFlux_linearResponse_and_greenKubo`), smoothed $y$-localized velocity
   observable `stfLocalVelocityObs`, Fubini Fourier-mode correspondence
   (`fourierCoeffOn_stfMollifiedResponse`), and the STF shear viscosity formula
   `stfViscosity_eq_of_empiricalFourierFlux`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff NNReal ENNReal InnerProductSpace Topology Interval

namespace Papers.arxiv_2605_10507


section ShearViscositySTF

/-- Sinusoidal transverse force field $F(q)_{j, x} = f(q_{j, y})$, $F(q)_{j, y} = F(q)_{j, z}
= 0$ (L848). -/
def stfForceField {N : ℕ} (f : ℝ → ℝ) (q : Fin N → Fin 3 → ℝ) (j : Fin N) (k : Fin 3) : ℝ :=
  if k = 0 then f (q j 1) else 0

@[simp, grind =] lemma stfForceField_apply {N : ℕ} (f : ℝ → ℝ) (q : Fin N → Fin 3 → ℝ)
    (j : Fin N) (k : Fin 3) :
    stfForceField f q j k = if k = 0 then f (q j 1) else 0 := rfl

theorem stfForceField_div_free {N : ℕ} (f : ℝ → ℝ) (q : Fin N → Fin 3 → ℝ) :
    ∑ j : Fin N, ∑ k : Fin 3,
      deriv (fun t : ℝ ↦ stfForceField f (Function.update q j (Function.update (q j) k t)) j k)
        (q j k) = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k = 0
  · subst hk
    have hconst : (fun t : ℝ ↦ stfForceField f
        (Function.update q j (Function.update (q j) 0 t)) j 0) = fun _ ↦ f (q j 1) :=
      funext fun t ↦ by simp [stfForceField_apply]
    rw [hconst, deriv_const]
  · have hconst : (fun t : ℝ ↦ stfForceField f
        (Function.update q j (Function.update (q j) k t)) j k) = fun _ ↦ 0 :=
      funext fun t ↦ by simp [stfForceField_apply, hk]
    rw [hconst, deriv_const]

theorem sum_coordPartial_stfForceField_eq_zero {N : ℕ} (f : ℝ → ℝ) (y : Fin N × Fin 3 → ℝ) :
    ∑ p : Fin N × Fin 3,
      coordPartial p (fun z : Fin N × Fin 3 → ℝ ↦ stfForceField f (Function.curry z) p.1 p.2) y =
      0 := by
  refine Finset.sum_eq_zero fun ⟨j, k⟩ _ ↦ ?_
  rw [coordPartial_eq_deriv_update]
  by_cases hk : k = 0
  · subst hk
    have hconst : (fun t : ℝ ↦
        stfForceField f (Function.curry (Function.update y (j, 0) t)) j 0) =
        fun _ ↦ f (y (j, 1)) := funext fun t ↦ by
      simp [stfForceField_apply, Function.curry_apply]
    rw [hconst, deriv_const]
  · have hconst : (fun t : ℝ ↦
        stfForceField f (Function.curry (Function.update y (j, k) t)) j k) =
        fun _ ↦ 0 := funext fun t ↦ by simp [stfForceField_apply, hk]
    rw [hconst, deriv_const]

private lemma fourierCoeffOn_one_eq_inv_mul_integral {L : ℝ} (hL : 0 < L) (g : ℝ → ℂ) :
    fourierCoeffOn hL g 1 =
      (L : ℂ)⁻¹ * ∫ y in (0 : ℝ)..L,
        g y * Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ) / L)) := by
  rw [fourierCoeffOn_eq_integral, Complex.real_smul]
  simp only [sub_zero, one_div, Complex.ofReal_inv]
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply, mul_comm]
  congr 2
  push_cast
  ring

/-- Reduction of $\sigma_{xy} = -\xi u_x'$ and $\rho^{-1} \sigma'_{xy} + \gamma u_x = f$ to
$-(\xi / \rho) u_x'' + \gamma u_x = f$ (L854–860). -/
theorem stf_constitutive_ode_eq {σ_xy u_x f : ℝ → ℝ} {ξ ρ γ y : ℝ}
    (hconstit : ∀ z, σ_xy z = -ξ * deriv u_x z)
    (hbal : ρ⁻¹ * deriv σ_xy y + γ * u_x y = f y)
    (hdu : DifferentiableAt ℝ (deriv u_x) y) :
    -(ξ / ρ) * deriv (deriv u_x) y + γ * u_x y = f y := by
  have heq : σ_xy = fun z ↦ -ξ * deriv u_x z := funext hconstit
  rw [heq, deriv_const_mul (-ξ) hdu] at hbal
  rw [← hbal]; ring

/-- Twice-integrated periodic Fourier-mode identity
$\widehat{u_x''}_1 = -(2\pi / L)^2 \widehat{u_x}_1$. -/
theorem stf_fourierCoeffOn_second_deriv {L : ℝ} (hL : 0 < L) {u_x : ℝ → ℝ}
    (huc : ContDiff ℝ 2 u_x) (hu0 : u_x L = u_x 0) (hdu0 : deriv u_x L = deriv u_x 0) :
    fourierCoeffOn hL (fun y ↦ ((deriv (deriv u_x) y : ℝ) : ℂ)) 1 =
      -((2 * Real.pi / L : ℂ) ^ 2) * fourierCoeffOn hL (fun y ↦ (u_x y : ℂ)) 1 := by
  let k : ℂ := 2 * Real.pi / L
  let e : ℝ → ℂ := fun y ↦ Complex.exp (-(k * (y : ℂ) * Complex.I))
  have he_eq : ∀ y : ℝ, e y = Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ) / L)) := fun y ↦ by
    dsimp only [e, k]; congr 1; ring
  have he_deriv : ∀ y : ℝ, HasDerivAt e (-k * Complex.I * e y) y := fun y ↦ by
    have hy : HasDerivAt (fun t : ℝ ↦ -(k * (t : ℂ) * Complex.I)) (-k * Complex.I) y := by
      have hid := Complex.ofRealCLM.hasDerivAt (x := y)
      simpa using (((hid.const_mul k).mul_const Complex.I).fun_neg)
    simpa [e] using (hy.cexp).congr_deriv (by ring)
  have heL : e L = 1 := by
    dsimp only [e, k]
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have harg : -(2 * (Real.pi : ℂ) / (L : ℂ) * (L : ℂ) * Complex.I) =
        -(2 * (Real.pi : ℂ) * Complex.I) := by rw [div_mul_cancel₀ _ hLc]
    rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have he0 : e 0 = 1 := by simp [e]
  have h1c : ContDiff ℝ 1 (deriv u_x) := (contDiff_succ_iff_deriv.mp huc).2.2
  have hu_d : Differentiable ℝ u_x := huc.differentiable (by norm_num)
  have hdu_d : Differentiable ℝ (deriv u_x) := h1c.differentiable (by norm_num)
  have hd2_cont : Continuous (deriv (deriv u_x)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp h1c).2.2.continuous
  have he_int : IntervalIntegrable (fun y ↦ -k * Complex.I * e y) volume 0 L :=
    (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const).neg)).intervalIntegrable 0 L
  have ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ ↦ he_deriv y)
    (fun y _ ↦ by simpa using (Complex.ofRealCLM.hasDerivAt.scomp y (hdu_d y).hasDerivAt))
    he_int ((Complex.continuous_ofReal.comp hd2_cont).intervalIntegrable 0 L)
  have ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ ↦ he_deriv y)
    (fun y _ ↦ by simpa using (Complex.ofRealCLM.hasDerivAt.scomp y (hu_d y).hasDerivAt))
    he_int ((Complex.continuous_ofReal.comp hdu_d.continuous).intervalIntegrable 0 L)
  simp only [Function.comp_apply, Complex.ofRealCLM_apply] at ibp1 ibp2
  have hbd1 : e L * ((deriv u_x L : ℝ) : ℂ) - e 0 * ((deriv u_x 0 : ℝ) : ℂ) = 0 := by
    rw [heL, he0, hdu0, sub_self]
  have hbd2 : e L * (u_x L : ℂ) - e 0 * (u_x 0 : ℂ) = 0 := by
    rw [heL, he0, hu0, sub_self]
  have hmul1 : ∫ y in (0 : ℝ)..L, ((deriv (deriv u_x) y : ℝ) : ℂ) * e y =
      k * Complex.I * ∫ y in (0 : ℝ)..L, ((deriv u_x y : ℝ) : ℂ) * e y := by
    have hL' : ∫ y in (0 : ℝ)..L, ((deriv (deriv u_x) y : ℝ) : ℂ) * e y =
        ∫ y in (0 : ℝ)..L, e y * ((deriv (deriv u_x) y : ℝ) : ℂ) :=
      intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    have hR' : ∫ y in (0 : ℝ)..L, (-k * Complex.I * e y) * ((deriv u_x y : ℝ) : ℂ) =
        (-k * Complex.I) * ∫ y in (0 : ℝ)..L, ((deriv u_x y : ℝ) : ℂ) * e y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [hL', ibp1, hbd1, zero_sub, hR']; ring
  have hmul2 : ∫ y in (0 : ℝ)..L, ((deriv u_x y : ℝ) : ℂ) * e y =
      k * Complex.I * ∫ y in (0 : ℝ)..L, (u_x y : ℂ) * e y := by
    have hL' : ∫ y in (0 : ℝ)..L, ((deriv u_x y : ℝ) : ℂ) * e y =
        ∫ y in (0 : ℝ)..L, e y * ((deriv u_x y : ℝ) : ℂ) :=
      intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    have hR' : ∫ y in (0 : ℝ)..L, (-k * Complex.I * e y) * (u_x y : ℂ) =
        (-k * Complex.I) * ∫ y in (0 : ℝ)..L, (u_x y : ℂ) * e y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [hL', ibp2, hbd2, zero_sub, hR']; ring
  simp only [fourierCoeffOn_one_eq_inv_mul_integral hL, ← he_eq]; rw [hmul1, hmul2]
  have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc (L : ℂ)⁻¹ * (k * Complex.I * (k * Complex.I * ∫ y in (0 : ℝ)..L, (u_x y : ℂ) * e y))
      = (k * k * (Complex.I * Complex.I)) * ((L : ℂ)⁻¹ * ∫ y in (0 : ℝ)..L, (u_x y : ℂ) * e y) :=
        by ring
    _ = -(k ^ 2) * ((L : ℂ)⁻¹ * ∫ y in (0 : ℝ)..L, (u_x y : ℂ) * e y) := by rw [hi2, sq]; ring

/-- **STF shear viscosity Fourier-mode formula** (L864). -/
theorem stfViscosity_eq_of_constitutive_ode {L ξ ρ γ : ℝ} (hL : 0 < L) (hρ : ρ ≠ 0)
    {u_x f : ℝ → ℝ} (huc : ContDiff ℝ 2 u_x)
    (hu0 : u_x L = u_x 0) (hdu0 : deriv u_x L = deriv u_x 0)
    (hode : ∀ y ∈ [[(0 : ℝ), L]], -(ξ / ρ) * deriv (deriv u_x) y + γ * u_x y = f y)
    (hu1_ne : fourierCoeffOn hL (fun y ↦ (u_x y : ℂ)) 1 ≠ 0) :
    (ξ : ℂ) = (ρ : ℂ) * (fourierCoeffOn hL (fun y ↦ (f y : ℂ)) 1 /
      fourierCoeffOn hL (fun y ↦ (u_x y : ℂ)) 1 - (γ : ℂ)) *
        ((L : ℂ) / (2 * Real.pi)) ^ 2 := by
  let e : ℝ → ℂ := fun y ↦ Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ) / L))
  have he_cont : Continuous e := Complex.continuous_exp.comp
    (((continuous_const.mul Complex.continuous_ofReal).div_const (L : ℂ)).neg)
  have h1c : ContDiff ℝ 1 (deriv u_x) := (contDiff_succ_iff_deriv.mp huc).2.2
  have hd2_cont : Continuous (deriv (deriv u_x)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp h1c).2.2.continuous
  have hd2_int : IntervalIntegrable (fun y ↦ ((deriv (deriv u_x) y : ℝ) : ℂ) * e y) volume 0 L :=
    ((Complex.continuous_ofReal.comp hd2_cont).mul he_cont).intervalIntegrable 0 L
  have hu_int : IntervalIntegrable (fun y ↦ (u_x y : ℂ) * e y) volume 0 L :=
    ((Complex.continuous_ofReal.comp (huc.differentiable (by norm_num)).continuous).mul
      he_cont).intervalIntegrable 0 L
  have hmode_ode : (-(ξ / ρ : ℂ)) *
        fourierCoeffOn hL (fun y ↦ ((deriv (deriv u_x) y : ℝ) : ℂ)) 1 +
      (γ : ℂ) * fourierCoeffOn hL (fun y ↦ (u_x y : ℂ)) 1 =
      fourierCoeffOn hL (fun y ↦ (f y : ℂ)) 1 := by
    simp only [fourierCoeffOn_one_eq_inv_mul_integral hL]
    have hcongr : ∫ y in (0 : ℝ)..L, (f y : ℂ) * e y =
        ∫ y in (0 : ℝ)..L, (-(ξ / ρ : ℂ) * (((deriv (deriv u_x) y : ℝ) : ℂ) * e y) +
          (γ : ℂ) * ((u_x y : ℂ) * e y)) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      have hy' := congrArg Complex.ofReal (hode y hy)
      push_cast at hy'; rw [← hy']; ring
    rw [hcongr, intervalIntegral.integral_add (hd2_int.const_mul _) (hu_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
  rw [stf_fourierCoeffOn_second_deriv hL huc hu0 hdu0] at hmode_ode
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hLc, hρc, hpic, hu1_ne]
  have hcomb : (ξ : ℂ) * (2 * Real.pi) ^ 2 * fourierCoeffOn hL (fun y ↦ (u_x y : ℂ)) 1 =
      (ρ : ℂ) * (fourierCoeffOn hL (fun y ↦ (f y : ℂ)) 1 -
        (γ : ℂ) * fourierCoeffOn hL (fun y ↦ (u_x y : ℂ)) 1) * (L : ℂ) ^ 2 := by
    rw [← hmode_ode]; field_simp [hLc, hρc]; ring
  calc ((ξ : ℂ) * fourierCoeffOn hL (fun y ↦ (u_x y : ℂ)) 1) * 2 ^ 2 * (Real.pi : ℂ) ^ 2
      = (ξ : ℂ) * (2 * Real.pi) ^ 2 * fourierCoeffOn hL (fun y ↦ (u_x y : ℂ)) 1 := by ring
    _ = (ρ : ℂ) * (fourierCoeffOn hL (fun y ↦ (f y : ℂ)) 1 -
          (γ : ℂ) * fourierCoeffOn hL (fun y ↦ (u_x y : ℂ)) 1) * (L : ℂ) ^ 2 := hcomb
    _ = (ρ : ℂ) * (fourierCoeffOn hL (fun y ↦ (f y : ℂ)) 1 -
          fourierCoeffOn hL (fun y ↦ (u_x y : ℂ)) 1 * (γ : ℂ)) * (L : ℂ) ^ 2 := by ring

/-- Empirical Fourier momentum flux (L868). -/
noncomputable def empiricalFourierFlux (N : ℕ) (L m : ℝ) (q p : Fin N → Fin 3 → ℝ) : ℂ :=
  ((N : ℂ) * m)⁻¹ *
    ∑ j : Fin N, (p j 0 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (q j 1 : ℂ) / L)

/-- Conjugate flux $S(q, p) = \frac{\beta}{m} \sum_{j=1}^N f(q_{j, y}) p_{j, x}$ (L872). -/
noncomputable def stfConjugateFlux {N : ℕ} (β m : ℝ) (f : ℝ → ℝ)
    (q p : Fin N → Fin 3 → ℝ) : ℝ :=
  (β / m) * ∑ j : Fin N, f (q j 1) * p j 0

theorem underdampedForceConj_stfForceField {N : ℕ} (β m : ℝ) (f : ℝ → ℝ)
    (q p : Fin N → Fin 3 → ℝ) :
    underdampedForceConj β (fun _ : Fin (N * 3) ↦ m)
        (fun y k ↦
          let pr := finProdFinEquiv.symm k
          stfForceField f (fun j l ↦ y (finProdFinEquiv (j, l))) pr.1 pr.2)
        (fun k ↦ let pr := finProdFinEquiv.symm k; q pr.1 pr.2)
        (fun k ↦ let pr := finProdFinEquiv.symm k; p pr.1 pr.2) =
      stfConjugateFlux β m f q p := by
  rw [underdampedForceConj_apply, stfConjugateFlux,
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hinner : ∀ j : Fin N,
      ∑ k : Fin 3, stfForceField f q j k * (p j k / m) = f (q j 1) * p j 0 / m := fun j ↦ by
    rw [Fin.sum_univ_three]; simp [stfForceField_apply]; ring
  have heq : ∑ j : Fin N, ∑ k : Fin 3,
      (let pr := finProdFinEquiv.symm (finProdFinEquiv (j, k))
       stfForceField f (fun j' l' ↦
         let pr' := finProdFinEquiv.symm (finProdFinEquiv (j', l')); q pr'.1 pr'.2) pr.1 pr.2 *
         ((let pr' := finProdFinEquiv.symm (finProdFinEquiv (j, k)); p pr'.1 pr'.2) / m)) =
      ∑ j : Fin N, f (q j 1) * p j 0 / m :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp only
      simpa only [Equiv.symm_apply_apply] using hinner j
  rw [heq, ← Finset.sum_div]; ring

/-- Unflatten `Fin (N * 3) → ℝ` into $N$ 3D particle vectors `Fin N → Fin 3 → ℝ`. -/
def stfUnflatten {N : ℕ} (y : Fin (N * 3) → ℝ) : Fin N → Fin 3 → ℝ :=
  fun j l ↦ y (finProdFinEquiv (j, l))

lemma stfUnflatten_def {N : ℕ} (y : Fin (N * 3) → ℝ) :
    stfUnflatten y = fun j l ↦ y (finProdFinEquiv (j, l)) := rfl

@[simp, grind =]
lemma stfUnflatten_apply {N : ℕ} (y : Fin (N * 3) → ℝ) (j : Fin N) (l : Fin 3) :
    stfUnflatten y j l = y (finProdFinEquiv (j, l)) := rfl

/-- Flatten $N$ 3D particle vectors `Fin N → Fin 3 → ℝ` to `Fin (N * 3) → ℝ`. -/
def stfFlatten {N : ℕ} (q : Fin N → Fin 3 → ℝ) : Fin (N * 3) → ℝ :=
  fun k ↦ let pr := finProdFinEquiv.symm k; q pr.1 pr.2

lemma stfFlatten_def {N : ℕ} (q : Fin N → Fin 3 → ℝ) :
    stfFlatten q = fun k ↦ let pr := finProdFinEquiv.symm k; q pr.1 pr.2 := rfl

@[simp, grind =]
lemma stfFlatten_apply {N : ℕ} (q : Fin N → Fin 3 → ℝ) (k : Fin (N * 3)) :
    stfFlatten q k = let pr := finProdFinEquiv.symm k; q pr.1 pr.2 := rfl

@[simp]
lemma stfUnflatten_stfFlatten {N : ℕ} (q : Fin N → Fin 3 → ℝ) :
    stfUnflatten (stfFlatten q) = q := by
  ext j l; simp

@[simp]
lemma stfFlatten_stfUnflatten {N : ℕ} (y : Fin (N * 3) → ℝ) :
    stfFlatten (stfUnflatten y) = y := by
  ext k; exact congrArg y (finProdFinEquiv.apply_symm_apply k)

/-- Flattened STF transverse forcing field on `Fin (N * 3) → ℝ` corresponding to
`stfForceField f`. -/
def stfForceFieldFlat {N : ℕ} (f : ℝ → ℝ) (y : Fin (N * 3) → ℝ) : Fin (N * 3) → ℝ :=
  fun k ↦ let pr := finProdFinEquiv.symm k; stfForceField f (stfUnflatten y) pr.1 pr.2

@[simp, grind =]
lemma stfForceFieldFlat_apply {N : ℕ} (f : ℝ → ℝ) (y : Fin (N * 3) → ℝ) (k : Fin (N * 3)) :
    stfForceFieldFlat f y k =
      let pr := finProdFinEquiv.symm k; stfForceField f (stfUnflatten y) pr.1 pr.2 := rfl

theorem underdampedForceConj_stfForceFieldFlat {N : ℕ} (β m : ℝ) (f : ℝ → ℝ)
    (q p : Fin (N * 3) → ℝ) :
    underdampedForceConj β (fun _ : Fin (N * 3) ↦ m) (stfForceFieldFlat f) q p =
      stfConjugateFlux β m f (stfUnflatten q) (stfUnflatten p) := by
  rw [underdampedForceConj_apply, stfConjugateFlux,
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hinner : ∀ j : Fin N, ∑ k : Fin 3,
      stfForceFieldFlat f q (finProdFinEquiv (j, k)) * (p (finProdFinEquiv (j, k)) / m) =
      f (stfUnflatten q j 1) * stfUnflatten p j 0 / m := fun j ↦ by
    rw [Fin.sum_univ_three]
    simp [stfForceFieldFlat_apply, stfForceField_apply, stfUnflatten_apply]
    ring
  simp_rw [hinner, ← Finset.sum_div]; ring

/-- Real part of `empiricalFourierFlux`:
$\mathrm{Re}\,R(q, p) = \frac{1}{N m} \sum_{j=1}^N p_{j, x} \cos(2\pi q_{j, y} / L)$. -/
theorem empiricalFourierFlux_re (N : ℕ) (L m : ℝ) (q p : Fin N → Fin 3 → ℝ) :
    (empiricalFourierFlux N L m q p).re =
      ((N : ℝ) * m)⁻¹ * ∑ j : Fin N, p j 0 * Real.cos (2 * Real.pi * q j 1 / L) := by
  rw [empiricalFourierFlux]
  have hinv : ((N : ℂ) * (m : ℂ))⁻¹ = ((((N : ℝ) * m)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (q j 1 : ℂ) / (L : ℂ) =
      (((2 * Real.pi * q j 1 / L : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `empiricalFourierFlux`:
$\mathrm{Im}\,R(q, p) = \frac{1}{N m} \sum_{j=1}^N p_{j, x} \sin(2\pi q_{j, y} / L)$. -/
theorem empiricalFourierFlux_im (N : ℕ) (L m : ℝ) (q p : Fin N → Fin 3 → ℝ) :
    (empiricalFourierFlux N L m q p).im =
      ((N : ℝ) * m)⁻¹ * ∑ j : Fin N, p j 0 * Real.sin (2 * Real.pi * q j 1 / L) := by
  rw [empiricalFourierFlux]
  have hinv : ((N : ℂ) * (m : ℂ))⁻¹ = ((((N : ℝ) * m)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv, Complex.im_ofReal_mul, Complex.im_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (q j 1 : ℂ) / (L : ℂ) =
      (((2 * Real.pi * q j 1 / L : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [hexp, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

private lemma memLp_eval_momentum_canonicalPhase {d : ℕ} {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    {V : (Fin d → ℝ) → ℝ} {refPos : Measure (Fin d → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    (k : Fin d) :
    MemLp (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ x.2 k) 2
      (canonicalPhaseMeasure β (fun _ : Fin d ↦ m) V refPos) := by
  obtain ⟨hprob_ν, hprod⟩ :=
    canonicalPhaseMeasure_eq_prod_canonicalPosition hβ (fun _ ↦ hm) href hV_int
  have : IsProbabilityMeasure (canonicalPositionMeasure β V refPos) := hprob_ν
  rw [hprod]
  have hmp_eval : MeasurePreserving (fun p : Fin d → ℝ ↦ p k)
      (momentumGaussianMeasure β (fun _ : Fin d ↦ m))
      (gaussianReal 0 (Real.toNNReal (m / β))) :=
    MeasureTheory.measurePreserving_eval _ k
  have hmp : MeasurePreserving (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ x.2 k)
      ((canonicalPositionMeasure β V refPos).prod
        (momentumGaussianMeasure β (fun _ : Fin d ↦ m)))
      (gaussianReal 0 (Real.toNNReal (m / β))) :=
    hmp_eval.comp MeasureTheory.measurePreserving_snd
  exact (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving hmp

private lemma integral_eval_momentumGaussian_eq_zero {d : ℕ} (β m : ℝ) (k : Fin d) :
    ∫ p : Fin d → ℝ, p k ∂(momentumGaussianMeasure β (fun _ : Fin d ↦ m)) = 0 := by
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (m / β))) k
  change ∫ p : Fin d → ℝ, p k
    ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (m / β))) = 0
  calc ∫ p : Fin d → ℝ, p k
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (m / β)))
      = ∫ y : ℝ, y ∂((Measure.pi fun _ : Fin d ↦
          gaussianReal 0 (Real.toNNReal (m / β))).map (Function.eval k)) :=
        (integral_map hmp.measurable.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ y : ℝ, y ∂gaussianReal 0 (Real.toNNReal (m / β)) := by rw [hmp.map_eq]
    _ = 0 := integral_id_gaussianReal

/-- A continuous $L$-periodic real function (`0 < L`) is globally bounded. -/
theorem stf_periodic_continuous_bounded {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : Continuous f) (hper : Function.Periodic f L) :
    ∃ C : ℝ, ∀ y : ℝ, |f y| ≤ C := by
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hL.le) hf.abs.continuousOn
  refine ⟨|f x₀|, fun y ↦ ?_⟩
  let z := Int.fract (y / L) * L
  have hz_mem : z ∈ Set.Icc 0 L := by
    have h0 := Int.fract_nonneg (y / L)
    have h1 := (Int.fract_lt_one (y / L)).le
    exact ⟨mul_nonneg h0 hL.le, by simpa using mul_le_mul_of_nonneg_right h1 hL.le⟩
  have hzy : z + ⌊y / L⌋ • L = y := Int.fract_div_mul_self_add_zsmul_eq L y hL.ne'
  have hfz : f y = f z := by rw [← hzy]; exact (hper.zsmul ⌊y / L⌋) z
  rw [hfz]; exact hx₀ hz_mem

/-- Square-integrability of `Re(empiricalFourierFlux)` under `canonicalPhaseMeasure`. -/
theorem memLp_empiricalFourierFlux_re (N : ℕ) (L m : ℝ) {β : ℝ} (hβ : 0 < β) (hm : 0 < m)
    {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos) :
    MemLp (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
        (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).re) 2
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) := by
  simp_rw [empiricalFourierFlux_re, stfUnflatten_apply]
  have hterm : ∀ j : Fin N, MemLp (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      x.2 (finProdFinEquiv (j, 0)) *
        Real.cos (2 * Real.pi * x.1 (finProdFinEquiv (j, 1)) / L)) 2
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) := fun j ↦ by
    have hcont : Continuous (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
        x.2 (finProdFinEquiv (j, 0)) *
          Real.cos (2 * Real.pi * x.1 (finProdFinEquiv (j, 1)) / L)) :=
      ((continuous_apply (finProdFinEquiv (j, 0))).comp continuous_snd).mul
        (Real.continuous_cos.comp
          (((continuous_const (y := (2 * Real.pi : ℝ))).mul
            ((continuous_apply (finProdFinEquiv (j, 1))).comp continuous_fst)).div_const L))
    refine (memLp_eval_momentum_canonicalPhase hβ hm href hV_int
      (finProdFinEquiv (j, 0))).mono hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  simpa only [Finset.sum_apply] using
    (memLp_finsetSum' Finset.univ fun j _ ↦ hterm j).const_mul ((N : ℝ) * m)⁻¹

/-- Square-integrability of `Im(empiricalFourierFlux)` under `canonicalPhaseMeasure`. -/
theorem memLp_empiricalFourierFlux_im (N : ℕ) (L m : ℝ) {β : ℝ} (hβ : 0 < β) (hm : 0 < m)
    {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos) :
    MemLp (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
        (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).im) 2
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) := by
  simp_rw [empiricalFourierFlux_im, stfUnflatten_apply]
  have hterm : ∀ j : Fin N, MemLp (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      x.2 (finProdFinEquiv (j, 0)) *
        Real.sin (2 * Real.pi * x.1 (finProdFinEquiv (j, 1)) / L)) 2
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) := fun j ↦ by
    have hcont : Continuous (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
        x.2 (finProdFinEquiv (j, 0)) *
          Real.sin (2 * Real.pi * x.1 (finProdFinEquiv (j, 1)) / L)) :=
      ((continuous_apply (finProdFinEquiv (j, 0))).comp continuous_snd).mul
        (Real.continuous_sin.comp
          (((continuous_const (y := (2 * Real.pi : ℝ))).mul
            ((continuous_apply (finProdFinEquiv (j, 1))).comp continuous_fst)).div_const L))
    refine (memLp_eval_momentum_canonicalPhase hβ hm href hV_int
      (finProdFinEquiv (j, 0))).mono hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  simpa only [Finset.sum_apply] using
    (memLp_finsetSum' Finset.univ fun j _ ↦ hterm j).const_mul ((N : ℝ) * m)⁻¹

theorem integrable_empiricalFourierFlux_re (N : ℕ) (L m : ℝ) {β : ℝ} (hβ : 0 < β) (hm : 0 < m)
    {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos) :
    Integrable (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
        (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).re)
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) := by
  have : IsProbabilityMeasure (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) :=
    isProbabilityMeasure_canonicalPhaseMeasure hβ (fun _ ↦ hm) href hV_int
  exact (memLp_empiricalFourierFlux_re N L m hβ hm href hV_int).integrable one_le_two

theorem integrable_empiricalFourierFlux_im (N : ℕ) (L m : ℝ) {β : ℝ} (hβ : 0 < β) (hm : 0 < m)
    {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos) :
    Integrable (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
        (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).im)
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) := by
  have : IsProbabilityMeasure (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) :=
    isProbabilityMeasure_canonicalPhaseMeasure hβ (fun _ ↦ hm) href hV_int
  exact (memLp_empiricalFourierFlux_im N L m hβ hm href hV_int).integrable one_le_two

/-- Equilibrium mean of `Re(empiricalFourierFlux)` is zero by momentum reversal symmetry. -/
theorem integral_empiricalFourierFlux_re_eq_zero (N : ℕ) (L m : ℝ) {β : ℝ} (hβ : 0 < β)
    (hm : 0 < m) {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos) :
    ∫ x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ),
        (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).re
      ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) = 0 := by
  obtain ⟨hprob_ν, hprod⟩ :=
    canonicalPhaseMeasure_eq_prod_canonicalPosition hβ (fun _ ↦ hm) href hV_int
  have hint := integrable_empiricalFourierFlux_re N L m hβ hm href hV_int
  rw [hprod] at hint ⊢
  rw [integral_prod _ hint]
  refine integral_eq_zero_of_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only [Pi.zero_apply]
  simp_rw [empiricalFourierFlux_re, stfUnflatten_apply]
  have hint_p : ∀ j : Fin N, Integrable (fun p : Fin (N * 3) → ℝ ↦
      p (finProdFinEquiv (j, 0)) * Real.cos (2 * Real.pi * q (finProdFinEquiv (j, 1)) / L))
      (momentumGaussianMeasure β (fun _ : Fin (N * 3) ↦ m)) := fun j ↦
    (((memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (MeasureTheory.measurePreserving_eval _ (finProdFinEquiv (j, 0)))).integrable
      one_le_two).mul_const _
  rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_p j]
  simp_rw [integral_mul_const, integral_eval_momentumGaussian_eq_zero, zero_mul,
    Finset.sum_const_zero, mul_zero]

/-- Equilibrium mean of `Im(empiricalFourierFlux)` is zero by momentum reversal symmetry. -/
theorem integral_empiricalFourierFlux_im_eq_zero (N : ℕ) (L m : ℝ) {β : ℝ} (hβ : 0 < β)
    (hm : 0 < m) {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos) :
    ∫ x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ),
        (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).im
      ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) = 0 := by
  obtain ⟨hprob_ν, hprod⟩ :=
    canonicalPhaseMeasure_eq_prod_canonicalPosition hβ (fun _ ↦ hm) href hV_int
  have hint := integrable_empiricalFourierFlux_im N L m hβ hm href hV_int
  rw [hprod] at hint ⊢
  rw [integral_prod _ hint]
  refine integral_eq_zero_of_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only [Pi.zero_apply]
  simp_rw [empiricalFourierFlux_im, stfUnflatten_apply]
  have hint_p : ∀ j : Fin N, Integrable (fun p : Fin (N * 3) → ℝ ↦
      p (finProdFinEquiv (j, 0)) * Real.sin (2 * Real.pi * q (finProdFinEquiv (j, 1)) / L))
      (momentumGaussianMeasure β (fun _ : Fin (N * 3) ↦ m)) := fun j ↦
    (((memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (MeasureTheory.measurePreserving_eval _ (finProdFinEquiv (j, 0)))).integrable
      one_le_two).mul_const _
  rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_p j]
  simp_rw [integral_mul_const, integral_eval_momentumGaussian_eq_zero, zero_mul,
    Finset.sum_const_zero, mul_zero]

/-- Square-integrability of `stfConjugateFlux β m f` for bounded measurable forcing `f`. -/
theorem memLp_stfConjugateFlux (N : ℕ) (β m : ℝ) (hβ : 0 < β) (hm : 0 < m)
    {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bd : ∃ C_f : ℝ, ∀ y, |f y| ≤ C_f) :
    MemLp (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
        stfConjugateFlux β m f (stfUnflatten x.1) (stfUnflatten x.2)) 2
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) := by
  obtain ⟨C_f, hCf⟩ := hf_bd
  simp_rw [stfConjugateFlux, stfUnflatten_apply]
  have hterm : ∀ j : Fin N, MemLp (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      f (x.1 (finProdFinEquiv (j, 1))) * x.2 (finProdFinEquiv (j, 0))) 2
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) := fun j ↦ by
    have hm_meas : Measurable (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
        f (x.1 (finProdFinEquiv (j, 1))) * x.2 (finProdFinEquiv (j, 0))) :=
      (hf_meas.comp ((measurable_pi_apply _).comp measurable_fst)).mul
        ((measurable_pi_apply _).comp measurable_snd)
    refine ((memLp_eval_momentum_canonicalPhase hβ hm href hV_int
      (finProdFinEquiv (j, 0))).const_mul (max C_f 0)).mono hm_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (le_max_right C_f 0)]
    exact mul_le_mul_of_nonneg_right ((hCf _).trans (le_max_left C_f 0)) (abs_nonneg _)
  simpa only [Finset.sum_apply] using
    (memLp_finsetSum' Finset.univ fun j _ ↦ hterm j).const_mul (β / m)

/-- Equilibrium mean of `stfConjugateFlux β m f` is zero. -/
theorem integral_stfConjugateFlux_eq_zero (N : ℕ) (β m : ℝ) (hβ : 0 < β) (hm : 0 < m)
    {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bd : ∃ C_f : ℝ, ∀ y, |f y| ≤ C_f) :
    ∫ x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ),
        stfConjugateFlux β m f (stfUnflatten x.1) (stfUnflatten x.2)
      ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) = 0 := by
  obtain ⟨C_f, hCf⟩ := hf_bd
  have hprob_ν : IsProbabilityMeasure (canonicalPositionMeasure β V refPos) :=
    isProbabilityMeasure_canonicalPositionMeasure β href hV_int
  have hint_pos : ∀ k : Fin (N * 3), Integrable (fun q ↦ stfForceFieldFlat f q k)
      (canonicalPositionMeasure β V refPos) := fun k ↦ by
    rcases hp : finProdFinEquiv.symm k with ⟨j, l⟩
    by_cases h0 : l = 0
    · subst h0
      have hmeas : Measurable (fun q : Fin (N * 3) → ℝ ↦ stfForceFieldFlat f q k) := by
        simp only [stfForceFieldFlat, hp, stfForceField, ↓reduceIte, stfUnflatten_apply]
        exact hf_meas.comp (measurable_pi_apply _)
      refine Integrable.of_bound hmeas.aestronglyMeasurable (max C_f 0) (ae_of_all _ fun q ↦ ?_)
      simp only [stfForceFieldFlat, hp, stfForceField, ↓reduceIte, stfUnflatten_apply,
        Real.norm_eq_abs]
      exact (hCf _).trans (le_max_left C_f 0)
    · have hz : (fun q : Fin (N * 3) → ℝ ↦ stfForceFieldFlat f q k) = 0 := funext fun q ↦ by
        simp [stfForceFieldFlat, hp, stfForceField, h0]
      rw [hz]; exact integrable_zero _ _ _
  have hzero := integral_underdampedForceConj_eq_zero hβ (fun _ : Fin (N * 3) ↦ hm)
    href hV_int (stfForceFieldFlat f) hint_pos
  simpa only [underdampedForceConj_stfForceFieldFlat] using hzero

/-- Integration by parts for the STF force perturbation `underdampedForcePert (stfForceFieldFlat f)`
yielding `stfConjugateFlux β m f` against `canonicalPhaseMeasure`. -/
theorem integral_stfForcePert_eq (N : ℕ) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bd : ∃ C_f : ℝ, ∀ y, |f y| ≤ C_f)
    {φ : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) → ℝ}
    (hφ_diff : ∀ q, Differentiable ℝ (fun p ↦ φ (q, p)))
    (hφ_mem : MemLp φ 2 (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos))
    (hFdφ : ∀ j : Fin N, Integrable (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      f (stfUnflatten x.1 j 1) *
        coordPartial (finProdFinEquiv (j, 0)) (fun p' ↦ φ (x.1, p')) x.2)
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos)) :
    ∫ x, underdampedForcePert (stfForceFieldFlat f) φ x.1 x.2
        ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) =
      ∫ x, φ x * stfConjugateFlux β m f (stfUnflatten x.1) (stfUnflatten x.2)
        ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) := by
  obtain ⟨C_f, hCf⟩ := hf_bd
  have : IsProbabilityMeasure (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) :=
    isProbabilityMeasure_canonicalPhaseMeasure hβ (fun _ ↦ hm) href hV_int
  have hFdφ_all : ∀ k : Fin (N * 3), Integrable (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      stfForceFieldFlat f x.1 k * coordPartial k (fun p' ↦ φ (x.1, p')) x.2)
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) := fun k ↦ by
    rcases hp : finProdFinEquiv.symm k with ⟨j, l⟩
    by_cases hl : l = 0
    · subst hl
      have hk : finProdFinEquiv (j, (0 : Fin 3)) = k := by
        simpa [hp] using finProdFinEquiv.apply_symm_apply k
      simpa only [stfForceFieldFlat_apply, hp, stfForceField_apply, ↓reduceIte, hk] using hFdφ j
    · have hz : (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
          stfForceFieldFlat f x.1 k * coordPartial k (fun p' ↦ φ (x.1, p')) x.2) = 0 :=
        funext fun x ↦ by simp [stfForceFieldFlat_apply, hp, stfForceField_apply, hl]
      rw [hz]; exact integrable_zero _ _ _
  have hφFp_all : ∀ k : Fin (N * 3), Integrable (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      φ x * (stfForceFieldFlat f x.1 k * (x.2 k / m)))
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) := fun k ↦ by
    rcases hp : finProdFinEquiv.symm k with ⟨j, l⟩
    by_cases hl : l = 0
    · subst hl
      have hmeas_g : Measurable (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
          stfForceFieldFlat f x.1 k * (x.2 k / m)) := by
        simp only [stfForceFieldFlat_apply, hp, stfForceField_apply, ↓reduceIte,
          stfUnflatten_apply]
        have h1 : Measurable (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
            f (x.1 (finProdFinEquiv (j, 1)))) :=
          hf_meas.comp ((measurable_pi_apply _).comp measurable_fst)
        have h2c : Continuous
            (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦ x.2 k) :=
          (continuous_apply k).comp continuous_snd
        exact h1.mul (h2c.measurable.div_const m)
      have hmem_g : MemLp (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
          stfForceFieldFlat f x.1 k * (x.2 k / m)) 2
          (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) := by
        refine ((memLp_eval_momentum_canonicalPhase hβ hm href hV_int k).const_mul
          (max C_f 0 / m)).mono hmeas_g.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        simp only [stfForceFieldFlat_apply, hp, stfForceField_apply, ↓reduceIte,
          stfUnflatten_apply, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hm]
        rw [abs_of_nonneg (le_max_right C_f 0)]
        calc |f (x.1 (finProdFinEquiv (j, 1)))| * (|x.2 k| / m)
            ≤ max C_f 0 * (|x.2 k| / m) :=
              mul_le_mul_of_nonneg_right ((hCf _).trans (le_max_left C_f 0))
                (div_nonneg (abs_nonneg _) hm.le)
          _ = max C_f 0 / m * |x.2 k| := by ring
      exact (hφ_mem.fun_mul hmem_g).integrable le_rfl
    · have hz : (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
          φ x * (stfForceFieldFlat f x.1 k * (x.2 k / m))) = 0 :=
        funext fun x ↦ by simp [stfForceFieldFlat_apply, hp, stfForceField_apply, hl]
      rw [hz]; exact integrable_zero _ _ _
  have hibp := integral_underdampedForcePert_eq hβ (fun _ : Fin (N * 3) ↦ hm)
    href hV_int (stfForceFieldFlat f) hφ_diff hFdφ_all hφFp_all
  simpa only [underdampedForceConj_stfForceFieldFlat] using hibp

/-- Centered $L_0^2(\mu)$ element representing the real part of `empiricalFourierFlux`. -/
noncomputable def stfEmpiricalFourierReLp (N : ℕ) (L m β : ℝ) (hβ : 0 < β) (hm : 0 < m)
    {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos) :
    @MeasureTheory.zeroMeanL2 _ _
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos)
      (have := isProbabilityMeasure_canonicalPhaseMeasure hβ (fun _ ↦ hm) href hV_int;
        inferInstance) :=
  have : IsProbabilityMeasure (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) :=
    isProbabilityMeasure_canonicalPhaseMeasure hβ (fun _ ↦ hm) href hV_int
  ⟨(memLp_empiricalFourierFlux_re N L m hβ hm href hV_int).toLp _,
    MeasureTheory.mem_zeroMeanL2_iff.mpr <| by
      rw [integral_congr_ae (memLp_empiricalFourierFlux_re N L m hβ hm href hV_int).coeFn_toLp]
      exact integral_empiricalFourierFlux_re_eq_zero N L m hβ hm href hV_int⟩

/-- Centered $L_0^2(\mu)$ element representing the imaginary part of `empiricalFourierFlux`. -/
noncomputable def stfEmpiricalFourierImLp (N : ℕ) (L m β : ℝ) (hβ : 0 < β) (hm : 0 < m)
    {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos) :
    @MeasureTheory.zeroMeanL2 _ _
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos)
      (have := isProbabilityMeasure_canonicalPhaseMeasure hβ (fun _ ↦ hm) href hV_int;
        inferInstance) :=
  have : IsProbabilityMeasure (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) :=
    isProbabilityMeasure_canonicalPhaseMeasure hβ (fun _ ↦ hm) href hV_int
  ⟨(memLp_empiricalFourierFlux_im N L m hβ hm href hV_int).toLp _,
    MeasureTheory.mem_zeroMeanL2_iff.mpr <| by
      rw [integral_congr_ae (memLp_empiricalFourierFlux_im N L m hβ hm href hV_int).coeFn_toLp]
      exact integral_empiricalFourierFlux_im_eq_zero N L m hβ hm href hV_int⟩

/-- $L^2(\mu)$ element representing `stfConjugateFlux β m f`. -/
noncomputable def stfConjugateFluxLp (N : ℕ) (β m : ℝ) (hβ : 0 < β) (hm : 0 < m)
    {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bd : ∃ C_f : ℝ, ∀ y, |f y| ≤ C_f) :
    Lp ℝ 2 (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) :=
  (memLp_stfConjugateFlux N β m hβ hm href hV_int hf_meas hf_bd).toLp _

/-- **STF linear response and Green–Kubo formula for `empiricalFourierFlux`** (L866–873):
the linear responses of the real and imaginary parts of `empiricalFourierFlux` under the
`stfForceField` perturbation equal both $\langle S, -\mathcal{L}_0^{-1} R_{\mathrm{re/im}}\rangle$
and the semigroup Green–Kubo time integrals with conjugate flux `stfConjugateFlux β m f`. -/
theorem stf_empiricalFourierFlux_linearResponse_and_greenKubo
    (N : ℕ) {L m β κ C : ℝ} (hβ : 0 < β) (hm : 0 < m) (hκ : 0 < κ)
    {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bd : ∃ C_f : ℝ, ∀ y, |f y| ≤ C_f)
    {πFam : ℝ → Measure ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ))}
    (hπ0 : πFam 0 = canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos)
    (L₀ : (((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℝ) →
      (((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℝ))
    (ψ₁ : ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℝ)
    (hψ₁_mem : MemLp ψ₁ 2 (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos))
    (rem : ℝ → ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℝ)
    (hexp : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      πFam η = (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos).withDensity
        fun x ↦ ENNReal.ofReal (1 + η * ψ₁ x + η ^ 2 * rem η x))
    (hdens_meas : ∀ᶠ η in 𝓝[≠] (0 : ℝ), Measurable fun x ↦ 1 + η * ψ₁ x + η ^ 2 * rem η x)
    (hdens_nn : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      ∀ᵐ x ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos),
        0 ≤ 1 + η * ψ₁ x + η ^ 2 * rem η x)
    (hrem_re : ∃ C_re : ℝ, ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      Integrable (fun x ↦
        (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).re * rem η x)
        (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) ∧
      |∫ x, (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).re * rem η x
        ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos)| ≤ C_re)
    (hrem_im : ∃ C_im : ℝ, ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      Integrable (fun x ↦
        (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).im * rem η x)
        (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) ∧
      |∫ x, (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).im * rem η x
        ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos)| ≤ C_im)
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup
      (@MeasureTheory.zeroMeanL2 _ _
        (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos)
        (have := isProbabilityMeasure_canonicalPhaseMeasure hβ (fun _ ↦ hm) href hV_int;
          inferInstance)))
    (hb : T₀.HasGrowthBound (-κ) C)
    {R_sol_re R_sol_im : ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℝ}
    (hpoisson_re : ∀ x, -L₀ R_sol_re x =
      (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).re)
    (hpoisson_im : ∀ x, -L₀ R_sol_im x =
      (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).im)
    (hR_sol_re_diff : ∀ q, Differentiable ℝ (fun p ↦ R_sol_re (q, p)))
    (hR_sol_im_diff : ∀ q, Differentiable ℝ (fun p ↦ R_sol_im (q, p)))
    (hR_sol_re_int : ∀ j : Fin N, Integrable (fun x ↦
      f (stfUnflatten x.1 j 1) *
        coordPartial (finProdFinEquiv (j, 0)) (fun p' ↦ R_sol_re (x.1, p')) x.2)
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos))
    (hR_sol_im_int : ∀ j : Fin N, Integrable (fun x ↦
      f (stfUnflatten x.1 j 1) *
        coordPartial (finProdFinEquiv (j, 0)) (fun p' ↦ R_sol_im (x.1, p')) x.2)
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos))
    (hfp_re : ∫ x, L₀ R_sol_re x * ψ₁ x
        ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) =
      -∫ x, underdampedForcePert (stfForceFieldFlat f) R_sol_re x.1 x.2
        ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos))
    (hfp_im : ∫ x, L₀ R_sol_im x * ψ₁ x
        ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) =
      -∫ x, underdampedForcePert (stfForceFieldFlat f) R_sol_im x.1 x.2
        ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos))
    (hsol_re_ae : R_sol_re =ᵐ[canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos]
      ((T₀.resolvent hb 0 (neg_lt_zero.mpr hκ)
        (stfEmpiricalFourierReLp N L m β hβ hm href hV_int)).1 :
        Lp ℝ 2 (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos)))
    (hsol_im_ae : R_sol_im =ᵐ[canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos]
      ((T₀.resolvent hb 0 (neg_lt_zero.mpr hκ)
        (stfEmpiricalFourierImLp N L m β hβ hm href hV_int)).1 :
        Lp ℝ 2 (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos))) :
    let μ := canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos
    let R_re := fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).re
    let R_im := fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).im
    let S_stf := fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      stfConjugateFlux β m f (stfUnflatten x.1) (stfUnflatten x.2)
    let s_lp := stfConjugateFluxLp N β m hβ hm href hV_int hf_meas hf_bd
    let r_re := stfEmpiricalFourierReLp N L m β hβ hm href hV_int
    let r_im := stfEmpiricalFourierImLp N L m β hβ hm href hV_int
    let h0 : -κ < (0 : ℝ) := neg_lt_zero.mpr hκ
    (linearResponse πFam R_re = ∫ x, S_stf x * R_sol_re x ∂μ ∧
      linearResponse πFam R_re =
        ⟪s_lp, ((T₀.resolvent hb 0 h0 r_re).1 : Lp ℝ 2 μ)⟫_ℝ ∧
      linearResponse πFam R_re = ∫ t in Set.Ioi (0 : ℝ),
        ⟪s_lp, ((T₀.realOperator t r_re).1 : Lp ℝ 2 μ)⟫_ℝ) ∧
    (linearResponse πFam R_im = ∫ x, S_stf x * R_sol_im x ∂μ ∧
      linearResponse πFam R_im =
        ⟪s_lp, ((T₀.resolvent hb 0 h0 r_im).1 : Lp ℝ 2 μ)⟫_ℝ ∧
      linearResponse πFam R_im = ∫ t in Set.Ioi (0 : ℝ),
        ⟪s_lp, ((T₀.realOperator t r_im).1 : Lp ℝ 2 μ)⟫_ℝ) := by
  intro μ R_re R_im S_stf s_lp r_re r_im h0
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_canonicalPhaseMeasure hβ (fun _ ↦ hm) href hV_int
  have hmem_re := memLp_empiricalFourierFlux_re N L m hβ hm href hV_int
  have hmem_im := memLp_empiricalFourierFlux_im N L m hβ hm href hV_int
  have hint_re := integrable_empiricalFourierFlux_re N L m hβ hm href hV_int
  have hint_im := integrable_empiricalFourierFlux_im N L m hβ hm href hV_int
  have hzero_re := integral_empiricalFourierFlux_re_eq_zero N L m hβ hm href hV_int
  have hzero_im := integral_empiricalFourierFlux_im_eq_zero N L m hβ hm href hV_int
  have hR_sol_re_mem : MemLp R_sol_re 2 μ := (Lp.memLp _).ae_eq hsol_re_ae.symm
  have hR_sol_im_mem : MemLp R_sol_im 2 μ := (Lp.memLp _).ae_eq hsol_im_ae.symm
  have hibp_re := integral_stfForcePert_eq N hβ hm href hV_int hf_meas hf_bd
    hR_sol_re_diff hR_sol_re_mem hR_sol_re_int
  have hibp_im := integral_stfForcePert_eq N hβ hm href hV_int hf_meas hf_bd
    hR_sol_im_diff hR_sol_im_mem hR_sol_im_int
  have hdual_re : ∫ x, L₀ R_sol_re x * ψ₁ x ∂μ = -∫ x, S_stf x * R_sol_re x ∂μ := by
    rw [hfp_re, hibp_re]; congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hdual_im : ∫ x, L₀ R_sol_im x * ψ₁ x ∂μ = -∫ x, S_stf x * R_sol_im x ∂μ := by
    rw [hfp_im, hibp_im]; congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hlr_re := (linearResponse_of_density_expansion hπ0 L₀ ψ₁ rem hzero_re hint_re
    ((hmem_re.fun_mul hψ₁_mem).integrable le_rfl) hexp hdens_meas hdens_nn hrem_re
    hpoisson_re hdual_re).2
  have hlr_im := (linearResponse_of_density_expansion hπ0 L₀ ψ₁ rem hzero_im hint_im
    ((hmem_im.fun_mul hψ₁_mem).integrable le_rfl) hexp hdens_meas hdens_nn hrem_im
    hpoisson_im hdual_im).2
  have hgk_re := greenKubo_semigroup_eq_resolvent μ T₀ hκ hb s_lp r_re
  have hgk_im := greenKubo_semigroup_eq_resolvent μ T₀ hκ hb s_lp r_im
  have hae_s : (s_lp : ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℝ) =ᵐ[μ] S_stf :=
    (memLp_stfConjugateFlux N β m hβ hm href hV_int hf_meas hf_bd).coeFn_toLp
  have hint_prod_re : ∫ x, S_stf x * R_sol_re x ∂μ =
      ∫ x, (s_lp : ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℝ) x *
        ((T₀.resolvent hb 0 h0 r_re).1 : Lp ℝ 2 μ) x ∂μ :=
    integral_congr_ae (hae_s.symm.mul hsol_re_ae)
  have hint_prod_im : ∫ x, S_stf x * R_sol_im x ∂μ =
      ∫ x, (s_lp : ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℝ) x *
        ((T₀.resolvent hb 0 h0 r_im).1 : Lp ℝ 2 μ) x ∂μ :=
    integral_congr_ae (hae_s.symm.mul hsol_im_ae)
  refine ⟨⟨hlr_re, ?_, ?_⟩, ⟨hlr_im, ?_, ?_⟩⟩
  · rw [hlr_re, hint_prod_re, ← hgk_re.2.2.2]
  · rw [hlr_re, hint_prod_re, ← hgk_re.2.2.2, ← hgk_re.2.2.1]
  · rw [hlr_im, hint_prod_im, ← hgk_im.2.2.2]
  · rw [hlr_im, hint_prod_im, ← hgk_im.2.2.2, ← hgk_im.2.2.1]

/-- Smoothed $y$-localized empirical velocity observable
$U_\chi(y)(q, p) = \frac{L}{N m} \sum_{j=1}^N p_{j, x} \chi(y - q_{j, y})$ (L852). -/
noncomputable def stfLocalVelocityObs (N : ℕ) (L m : ℝ) (χ : ℝ → ℝ) (y : ℝ)
    (q p : Fin N → Fin 3 → ℝ) : ℝ :=
  (L / ((N : ℝ) * m)) * ∑ j : Fin N, p j 0 * χ (y - q j 1)

lemma stfLocalVelocityObs_def (N : ℕ) (L m : ℝ) (χ : ℝ → ℝ) (y : ℝ) :
    stfLocalVelocityObs N L m χ y =
      fun q p ↦ (L / ((N : ℝ) * m)) * ∑ j : Fin N, p j 0 * χ (y - q j 1) := rfl

@[simp, grind =]
lemma stfLocalVelocityObs_apply (N : ℕ) (L m : ℝ) (χ : ℝ → ℝ) (y : ℝ)
    (q p : Fin N → Fin 3 → ℝ) :
    stfLocalVelocityObs N L m χ y q p =
      (L / ((N : ℝ) * m)) * ∑ j : Fin N, p j 0 * χ (y - q j 1) := rfl

/-- Square-integrability of `stfLocalVelocityObs` for bounded measurable $\chi$. -/
theorem memLp_stfLocalVelocityObs (N : ℕ) (L m : ℝ) {β : ℝ} (hβ : 0 < β) (hm : 0 < m)
    {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    {χ : ℝ → ℝ} (hχ_meas : Measurable χ) (hχ_bd : ∃ C_χ : ℝ, ∀ z, |χ z| ≤ C_χ)
    (y : ℝ) :
    MemLp (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
        stfLocalVelocityObs N L m χ y (stfUnflatten x.1) (stfUnflatten x.2)) 2
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) := by
  obtain ⟨C_χ, hCχ⟩ := hχ_bd
  simp_rw [stfLocalVelocityObs_apply, stfUnflatten_apply]
  have hterm : ∀ j : Fin N, MemLp (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      x.2 (finProdFinEquiv (j, 0)) * χ (y - x.1 (finProdFinEquiv (j, 1)))) 2
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) := fun j ↦ by
    have hm_meas : Measurable (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
        x.2 (finProdFinEquiv (j, 0)) * χ (y - x.1 (finProdFinEquiv (j, 1)))) :=
      ((measurable_pi_apply _).comp measurable_snd).mul
        (hχ_meas.comp (measurable_const.sub ((measurable_pi_apply _).comp measurable_fst)))
    refine ((memLp_eval_momentum_canonicalPhase hβ hm href hV_int
      (finProdFinEquiv (j, 0))).const_mul (max C_χ 0)).mono hm_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (le_max_right C_χ 0), mul_comm (max C_χ 0)]
    exact mul_le_mul_of_nonneg_left ((hCχ _).trans (le_max_left C_χ 0)) (abs_nonneg _)
  simpa only [Finset.sum_apply] using
    (memLp_finsetSum' Finset.univ fun j _ ↦ hterm j).const_mul (L / ((N : ℝ) * m))

private lemma norm_stfLocalVelocityObs_mul_le (N : ℕ) (L m : ℝ) {χ : ℝ → ℝ} {C_χ : ℝ}
    (hCχ : ∀ z, |χ z| ≤ C_χ) (ψ₁ : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) → ℝ)
    (y : ℝ) (x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) :
    ‖stfLocalVelocityObs N L m χ y (stfUnflatten x.1) (stfUnflatten x.2) * ψ₁ x‖ ≤
      (max C_χ 0 * |L / ((N : ℝ) * m)|) *
        ∑ j : Fin N, |x.2 (finProdFinEquiv (j, 0)) * ψ₁ x| := by
  rw [Real.norm_eq_abs, stfLocalVelocityObs_apply, abs_mul, abs_mul]
  calc |L / ((N : ℝ) * m)| *
        |∑ j : Fin N, stfUnflatten x.2 j 0 * χ (y - stfUnflatten x.1 j 1)| * |ψ₁ x|
      ≤ |L / ((N : ℝ) * m)| *
          (∑ j : Fin N, |stfUnflatten x.2 j 0 * χ (y - stfUnflatten x.1 j 1)|) * |ψ₁ x| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)) (abs_nonneg _)
    _ = ∑ j : Fin N, |L / ((N : ℝ) * m)| * |χ (y - stfUnflatten x.1 j 1)| *
          |x.2 (finProdFinEquiv (j, 0)) * ψ₁ x| := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [stfUnflatten_apply, abs_mul]; ring
    _ ≤ ∑ j : Fin N, (max C_χ 0 * |L / ((N : ℝ) * m)|) *
          |x.2 (finProdFinEquiv (j, 0)) * ψ₁ x| := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [mul_comm (max C_χ 0)]
        exact mul_le_mul_of_nonneg_left ((hCχ _).trans (le_max_left C_χ 0)) (abs_nonneg _)
    _ = (max C_χ 0 * |L / ((N : ℝ) * m)|) *
          ∑ j : Fin N, |x.2 (finProdFinEquiv (j, 0)) * ψ₁ x| := by
        rw [← Finset.mul_sum]

private lemma continuous_stfMollifiedResponse (N : ℕ) {L m β : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hm : 0 < m) {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)}
    [SFinite refPos] (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    {ψ₁ : ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℝ}
    (hψ₁_mem : MemLp ψ₁ 2 (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos))
    {χ : ℝ → ℝ} (hχc : Continuous χ) (hχp : Function.Periodic χ L) :
    Continuous (fun y : ℝ ↦ ∫ x, stfLocalVelocityObs N L m χ y
      (stfUnflatten x.1) (stfUnflatten x.2) * ψ₁ x
      ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos)) := by
  let μ := canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos
  obtain ⟨C_χ, hCχ⟩ := stf_periodic_continuous_bounded hL hχc hχp
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_canonicalPhaseMeasure hβ (fun _ ↦ hm) href hV_int
  have hdom : ∀ y : ℝ, ∀ᵐ x ∂μ,
      ‖stfLocalVelocityObs N L m χ y (stfUnflatten x.1) (stfUnflatten x.2) * ψ₁ x‖ ≤
        (max C_χ 0 * |L / ((N : ℝ) * m)|) *
          ∑ j : Fin N, |x.2 (finProdFinEquiv (j, 0)) * ψ₁ x| := fun y ↦
    ae_of_all _ fun x ↦ norm_stfLocalVelocityObs_mul_le N L m hCχ ψ₁ y x
  have hint_dom : Integrable (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      (max C_χ 0 * |L / ((N : ℝ) * m)|) *
        ∑ j : Fin N, |x.2 (finProdFinEquiv (j, 0)) * ψ₁ x|) μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      (((memLp_eval_momentum_canonicalPhase hβ hm href hV_int
        (finProdFinEquiv (j, 0))).fun_mul hψ₁_mem).integrable le_rfl).abs).const_mul _
  refine continuous_of_dominated (fun y ↦ ?_) hdom hint_dom (ae_of_all _ fun x ↦ ?_)
  · exact ((memLp_stfLocalVelocityObs N L m hβ hm href hV_int hχc.measurable
      ⟨C_χ, hCχ⟩ y).fun_mul hψ₁_mem).integrable le_rfl |>.aestronglyMeasurable
  · exact ((continuous_const (y := L / ((N : ℝ) * m))).mul
      (continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_const (y := stfUnflatten x.2 j 0)).mul
          (hχc.comp (continuous_id.sub continuous_const)))).mul continuous_const

/-- Exact pointwise Fourier-mode correspondence between the $y$-localized velocity observable
`stfLocalVelocityObs` and `empiricalFourierFlux` for any continuous $L$-periodic kernel $\chi$. -/
theorem fourierCoeffOn_stfLocalVelocityObs (N : ℕ) {L : ℝ} (hL : 0 < L) (m : ℝ)
    {χ : ℝ → ℝ} (hχc : Continuous χ) (hχp : Function.Periodic χ L)
    (q p : Fin N → Fin 3 → ℝ) :
    fourierCoeffOn hL (fun y ↦ (stfLocalVelocityObs N L m χ y q p : ℂ)) 1 =
      (∫ z in (0 : ℝ)..L,
        (χ z : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (z : ℂ) / L))) *
        star (empiricalFourierFlux N L m q p) := by
  let e : ℝ → ℂ := fun z ↦ Complex.exp (-(2 * Real.pi * Complex.I * (z : ℂ) / L))
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have he_per : Function.Periodic e L := fun z ↦ by
    dsimp only [e]
    have harg : -(2 * (Real.pi : ℂ) * Complex.I * ((z + L : ℝ) : ℂ) / (L : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / (L : ℂ)) +
          -(2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; field_simp [hLc]; ring
    rw [harg, Complex.exp_add, Complex.exp_neg (2 * Real.pi * Complex.I),
      Complex.exp_two_pi_mul_I, inv_one, mul_one]
  let g : ℝ → ℂ := fun z ↦ (χ z : ℂ) * e z
  have hg_per : Function.Periodic g L := (hχp.comp Complex.ofReal).mul he_per
  have hshift : ∀ j : Fin N, ∫ y in (0 : ℝ)..L, (χ (y - q j 1) : ℂ) * e y =
      Complex.exp (-(2 * Real.pi * Complex.I * (q j 1 : ℂ) / L)) * ∫ z in (0 : ℝ)..L, g z := by
    intro j
    have hcongr : (fun y : ℝ ↦ (χ (y - q j 1) : ℂ) * e y) = fun y ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (q j 1 : ℂ) / L)) * g (y - q j 1) := by
      ext y; dsimp only [g, e]
      have harg : -(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) / (L : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I * (q j 1 : ℂ) / (L : ℂ)) +
            -(2 * (Real.pi : ℂ) * Complex.I * ((y - q j 1 : ℝ) : ℂ) / (L : ℂ)) := by
        push_cast; ring
      rw [harg, Complex.exp_add]; ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (f := g) (q j 1)]
    have hL' : L - q j 1 = -q j 1 + L := by ring
    rw [zero_sub, hL', hg_per.intervalIntegral_add_eq (-q j 1) 0, zero_add]
  have hterm_int : ∀ j : Fin N, IntervalIntegrable (fun y : ℝ ↦
      ((L : ℂ) / ((N : ℂ) * m)) * (p j 0 : ℂ) * ((χ (y - q j 1) : ℂ) * e y)) volume 0 L :=
    fun j ↦ ((continuous_const.mul (Continuous.mul (Complex.continuous_ofReal.comp
      (hχc.comp (continuous_id.sub continuous_const)))
      (Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).div_const
        (L : ℂ)).neg))))).intervalIntegrable 0 L
  have hrewrite : ∫ y in (0 : ℝ)..L, (stfLocalVelocityObs N L m χ y q p : ℂ) * e y =
      ∑ j : Fin N, ((L : ℂ) / ((N : ℂ) * m)) * (p j 0 : ℂ) *
        (Complex.exp (-(2 * Real.pi * Complex.I * (q j 1 : ℂ) / L)) *
          ∫ z in (0 : ℝ)..L, g z) := by
    have heq : (fun y : ℝ ↦ (stfLocalVelocityObs N L m χ y q p : ℂ) * e y) = fun y ↦
        ∑ j : Fin N, ((L : ℂ) / ((N : ℂ) * m)) * (p j 0 : ℂ) * ((χ (y - q j 1) : ℂ) * e y) := by
      ext y; simp only [stfLocalVelocityObs_apply]; push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq, intervalIntegral.integral_finsetSum fun j _ ↦ hterm_int j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, hshift j]
  have hstar : star (empiricalFourierFlux N L m q p) = ((N : ℂ) * m)⁻¹ *
      ∑ j : Fin N, (p j 0 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (q j 1 : ℂ) / L)) := by
    rw [empiricalFourierFlux, Complex.star_def, map_mul, map_inv₀, map_mul, map_natCast,
      Complex.conj_ofReal, map_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    congr 1; congr 1; ring
  have hsum_fac : (∑ j : Fin N, ((L : ℂ) / ((N : ℂ) * m)) * (p j 0 : ℂ) *
      (Complex.exp (-(2 * Real.pi * Complex.I * (q j 1 : ℂ) / L)) * ∫ z in (0 : ℝ)..L, g z)) =
      (L : ℂ) * (∫ z in (0 : ℝ)..L, g z) * (((N : ℂ) * m)⁻¹ *
        ∑ j : Fin N, (p j 0 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (q j 1 : ℂ) / L))) :=
    by rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [fourierCoeffOn_one_eq_inv_mul_integral hL]
  change (L : ℂ)⁻¹ * ∫ y in (0 : ℝ)..L, (stfLocalVelocityObs N L m χ y q p : ℂ) * e y =
    (∫ z in (0 : ℝ)..L, g z) * star (empiricalFourierFlux N L m q p)
  rw [hrewrite, hstar, hsum_fac]
  field_simp [hLc]

/-- Fubini Fourier-mode identity for the mollified linear-response velocity profile
$u_\chi(y) = \int U_\chi(y) \psi_1\,\mathrm{d}\mu$ (L852 & L866–869). -/
theorem fourierCoeffOn_stfMollifiedResponse (N : ℕ) {L m β : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hm : 0 < m) {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)}
    [SFinite refPos] (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    {ψ₁ : ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℝ}
    (hψ₁_mem : MemLp ψ₁ 2 (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos))
    {χ : ℝ → ℝ} (hχc : Continuous χ) (hχp : Function.Periodic χ L) :
    let μ := canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos
    let u_χ : ℝ → ℝ := fun y ↦
      ∫ x, stfLocalVelocityObs N L m χ y (stfUnflatten x.1) (stfUnflatten x.2) * ψ₁ x ∂μ
    fourierCoeffOn hL (fun y ↦ (u_χ y : ℂ)) 1 =
      (∫ z in (0 : ℝ)..L,
        (χ z : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (z : ℂ) / L))) *
        star (Complex.mk
          (∫ x, (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).re * ψ₁ x ∂μ)
          (∫ x, (empiricalFourierFlux N L m
            (stfUnflatten x.1) (stfUnflatten x.2)).im * ψ₁ x ∂μ)) := by
  intro μ u_χ
  obtain ⟨C_χ, hCχ⟩ := stf_periodic_continuous_bounded hL hχc hχp
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_canonicalPhaseMeasure hβ (fun _ ↦ hm) href hV_int
  let e : ℝ → ℂ := fun y ↦ Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ) / L))
  let F : ℝ → ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℂ := fun y x ↦
    ((stfLocalVelocityObs N L m χ y (stfUnflatten x.1) (stfUnflatten x.2) * ψ₁ x : ℝ) : ℂ) * e y
  have he_norm : ∀ y : ℝ, ‖e y‖ = 1 := fun y ↦ by
    dsimp only [e]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) / (L : ℂ)) =
        ((-(2 * Real.pi * y / L) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hint_prod_j : ∀ j : Fin N, Integrable (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      |x.2 (finProdFinEquiv (j, 0)) * ψ₁ x|) μ := fun j ↦
    (((memLp_eval_momentum_canonicalPhase hβ hm href hV_int
      (finProdFinEquiv (j, 0))).fun_mul hψ₁_mem).integrable le_rfl).abs
  have hint_sum : Integrable (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      (max C_χ 0 * |L / ((N : ℝ) * m)|) *
        ∑ j : Fin N, |x.2 (finProdFinEquiv (j, 0)) * ψ₁ x|) μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hint_prod_j j).const_mul _
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.uIoc 0 L)).prod μ) := by
    have h1 : Continuous (fun p : ℝ × ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) ↦
        (stfLocalVelocityObs N L m χ p.1
          (stfUnflatten p.2.1) (stfUnflatten p.2.2) : ℂ) * e p.1) := by
      refine Continuous.mul (Complex.continuous_ofReal.comp ?_) ?_
      · refine (continuous_const (y := L / ((N : ℝ) * m))).mul
          (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
        exact ((continuous_apply (finProdFinEquiv (j, 0))).comp
          (continuous_snd.comp continuous_snd)).mul
          (hχc.comp (continuous_fst.sub ((continuous_apply (finProdFinEquiv (j, 1))).comp
            (continuous_fst.comp continuous_snd))))
      · exact Complex.continuous_exp.comp (((continuous_const (y := (2 * Real.pi : ℂ) *
          Complex.I)).mul (Complex.continuous_ofReal.comp continuous_fst)).div_const (L : ℂ)).neg
    have h2 : AEStronglyMeasurable
        (fun p : ℝ × ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) ↦ (ψ₁ p.2 : ℂ))
        ((volume.restrict (Set.uIoc 0 L)).prod μ) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hψ₁_mem.aestronglyMeasurable).comp_snd
    have heq : Function.uncurry F = fun p ↦
        ((stfLocalVelocityObs N L m χ p.1
          (stfUnflatten p.2.1) (stfUnflatten p.2.2) : ℂ) * e p.1) * (ψ₁ p.2 : ℂ) := by
      ext ⟨y, x⟩; dsimp only [Function.uncurry, F]; push_cast; ring
    rw [heq]; exact h1.aestronglyMeasurable.mul h2
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Set.uIoc 0 L)).prod μ) := by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 L)) :=
      ⟨by simp [Set.uIoc, Real.volume_Ioc]⟩
    refine Integrable.mono' (hint_sum.comp_snd (μ := volume.restrict (Set.uIoc 0 L))) hF_meas
      (ae_of_all _ fun ⟨y, x⟩ ↦ ?_)
    dsimp only [Function.uncurry, F, Function.comp_apply]
    rw [norm_mul, he_norm y, mul_one, Complex.norm_real]
    exact norm_stfLocalVelocityObs_mul_le N L m hCχ ψ₁ y x
  have hy_int : ∀ y : ℝ, Integrable (fun x ↦
      stfLocalVelocityObs N L m χ y (stfUnflatten x.1) (stfUnflatten x.2) * ψ₁ x) μ := fun y ↦
    ((memLp_stfLocalVelocityObs N L m hβ hm href hV_int hχc.measurable
      ⟨C_χ, hCχ⟩ y).fun_mul hψ₁_mem).integrable le_rfl
  have houter : ∀ y : ℝ, (u_χ y : ℂ) * e y = ∫ x, F y x ∂μ := fun y ↦ by
    dsimp only [u_χ, F]
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm (hy_int y),
      ← integral_mul_const]
    rfl
  have hswap := intervalIntegral_integral_swap hF_int
  have hinner : ∀ x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ),
      (L : ℂ)⁻¹ * ∫ y in (0 : ℝ)..L, F y x =
        (∫ z in (0 : ℝ)..L, (χ z : ℂ) * e z) *
          (star (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)) * (ψ₁ x : ℂ)) :=
    fun x ↦ by
      have heq_y : (fun y : ℝ ↦ F y x) = fun y ↦
          ((stfLocalVelocityObs N L m χ y (stfUnflatten x.1) (stfUnflatten x.2) : ℂ) * e y) *
            (ψ₁ x : ℂ) := by
        ext y; dsimp only [F]; push_cast; ring
      rw [heq_y, intervalIntegral.integral_mul_const]
      have hfm := fourierCoeffOn_stfLocalVelocityObs N hL m hχc hχp
        (stfUnflatten x.1) (stfUnflatten x.2)
      rw [fourierCoeffOn_one_eq_inv_mul_integral hL] at hfm
      change (L : ℂ)⁻¹ *
          ((∫ y in (0 : ℝ)..L,
            (stfLocalVelocityObs N L m χ y (stfUnflatten x.1) (stfUnflatten x.2) : ℂ) * e y) *
            (ψ₁ x : ℂ)) = _
      calc (L : ℂ)⁻¹ *
            ((∫ y in (0 : ℝ)..L,
              (stfLocalVelocityObs N L m χ y (stfUnflatten x.1) (stfUnflatten x.2) : ℂ) * e y) *
              (ψ₁ x : ℂ))
          = ((L : ℂ)⁻¹ * ∫ y in (0 : ℝ)..L,
              (stfLocalVelocityObs N L m χ y (stfUnflatten x.1) (stfUnflatten x.2) : ℂ) * e y) *
              (ψ₁ x : ℂ) := by ring
        _ = (∫ z in (0 : ℝ)..L, (χ z : ℂ) * e z) *
              star (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)) *
              (ψ₁ x : ℂ) := by rw [hfm]
        _ = (∫ z in (0 : ℝ)..L, (χ z : ℂ) * e z) *
              (star (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)) *
                (ψ₁ x : ℂ)) := by ring
  rw [fourierCoeffOn_one_eq_inv_mul_integral hL]
  change (L : ℂ)⁻¹ * ∫ y in (0 : ℝ)..L, (u_χ y : ℂ) * e y = _
  simp_rw [houter]; rw [hswap, ← integral_const_mul]; simp_rw [hinner]
  rw [integral_const_mul]
  congr 1
  have hmem_re := memLp_empiricalFourierFlux_re N L m hβ hm href hV_int
  have hmem_im := memLp_empiricalFourierFlux_im N L m hβ hm href hV_int
  have hint_c : Integrable (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      star (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)) * (ψ₁ x : ℂ)) μ := by
    have hre_int := (hmem_re.fun_mul hψ₁_mem).integrable le_rfl
    have him_int := (hmem_im.fun_mul hψ₁_mem).integrable le_rfl
    have hdecomp : (fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
        star (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)) * (ψ₁ x : ℂ)) =
        fun x ↦ (((empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).re * ψ₁ x :
          ℝ) : ℂ) -
          (((empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).im * ψ₁ x :
          ℝ) : ℂ) * Complex.I := by
      ext x; apply Complex.ext <;> simp
    rw [hdecomp]
    exact (Complex.ofRealCLM.integrable_comp hre_int).sub
      ((Complex.ofRealCLM.integrable_comp him_int).mul_const Complex.I)
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    simp only [Complex.reCLM_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.ofReal_re, Complex.conj_im, Complex.ofReal_im, mul_zero, sub_zero]
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_c]
    simp only [Complex.imCLM_apply, Complex.star_def, Complex.mul_im, Complex.conj_re,
      Complex.ofReal_re, Complex.conj_im, Complex.ofReal_im, mul_zero, zero_add, ← integral_neg]
    simp_rw [neg_mul]

/-- **STF shear viscosity from empirical Fourier flux and Green–Kubo** (L862–873):
when the periodic $C^2$ velocity linear-response profile $u_x$ solving
$-(\xi / \rho) u_x'' + \gamma u_x = f$ is approximated uniformly on $[0, L]$ by mollified
empirical velocity linear responses $u_{\chi_n}(y) = \int U_{\chi_n}(y) \psi_1\,\mathrm{d}\mu$
with unit-limit Fourier weights, its conjugate first Fourier mode equals the complex linear
response $\mathfrak{u}_1$ of `empiricalFourierFlux` (determined by the resolvent pairings
$\langle S_{\mathrm{STF}}, -\mathcal{L}_0^{-1} R_{\mathrm{re/im}}\rangle$ and Green–Kubo integrals),
and the STF viscosity formula holds in terms of $\mathfrak{u}_1$. -/
theorem stfViscosity_eq_of_empiricalFourierFlux
    (N : ℕ) {L ξ ρ γ m β κ C : ℝ} (hL : 0 < L) (hρ : ρ ≠ 0) (hβ : 0 < β) (hm : 0 < m)
    (hκ : 0 < κ) {V : (Fin (N * 3) → ℝ) → ℝ} {refPos : Measure (Fin (N * 3) → ℝ)}
    [SFinite refPos] (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : Function.Periodic f L)
    {πFam : ℝ → Measure ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ))}
    (hπ0 : πFam 0 = canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos)
    (L₀ : (((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℝ) →
      (((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℝ))
    (ψ₁ : ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℝ)
    (hψ₁_mem : MemLp ψ₁ 2 (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos))
    (rem : ℝ → ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℝ)
    (hexp : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      πFam η = (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos).withDensity
        fun x ↦ ENNReal.ofReal (1 + η * ψ₁ x + η ^ 2 * rem η x))
    (hdens_meas : ∀ᶠ η in 𝓝[≠] (0 : ℝ), Measurable fun x ↦ 1 + η * ψ₁ x + η ^ 2 * rem η x)
    (hdens_nn : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      ∀ᵐ x ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos),
        0 ≤ 1 + η * ψ₁ x + η ^ 2 * rem η x)
    (hrem_re : ∃ C_re : ℝ, ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      Integrable (fun x ↦
        (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).re * rem η x)
        (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) ∧
      |∫ x, (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).re * rem η x
        ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos)| ≤ C_re)
    (hrem_im : ∃ C_im : ℝ, ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      Integrable (fun x ↦
        (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).im * rem η x)
        (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) ∧
      |∫ x, (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).im * rem η x
        ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos)| ≤ C_im)
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup
      (@MeasureTheory.zeroMeanL2 _ _
        (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos)
        (have := isProbabilityMeasure_canonicalPhaseMeasure hβ (fun _ ↦ hm) href hV_int;
          inferInstance)))
    (hb : T₀.HasGrowthBound (-κ) C)
    {R_sol_re R_sol_im : ((Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) → ℝ}
    (hpoisson_re : ∀ x, -L₀ R_sol_re x =
      (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).re)
    (hpoisson_im : ∀ x, -L₀ R_sol_im x =
      (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).im)
    (hR_sol_re_diff : ∀ q, Differentiable ℝ (fun p ↦ R_sol_re (q, p)))
    (hR_sol_im_diff : ∀ q, Differentiable ℝ (fun p ↦ R_sol_im (q, p)))
    (hR_sol_re_int : ∀ j : Fin N, Integrable (fun x ↦
      f (stfUnflatten x.1 j 1) *
        coordPartial (finProdFinEquiv (j, 0)) (fun p' ↦ R_sol_re (x.1, p')) x.2)
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos))
    (hR_sol_im_int : ∀ j : Fin N, Integrable (fun x ↦
      f (stfUnflatten x.1 j 1) *
        coordPartial (finProdFinEquiv (j, 0)) (fun p' ↦ R_sol_im (x.1, p')) x.2)
      (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos))
    (hfp_re : ∫ x, L₀ R_sol_re x * ψ₁ x
        ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) =
      -∫ x, underdampedForcePert (stfForceFieldFlat f) R_sol_re x.1 x.2
        ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos))
    (hfp_im : ∫ x, L₀ R_sol_im x * ψ₁ x
        ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos) =
      -∫ x, underdampedForcePert (stfForceFieldFlat f) R_sol_im x.1 x.2
        ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos))
    (hsol_re_ae : R_sol_re =ᵐ[canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos]
      ((T₀.resolvent hb 0 (neg_lt_zero.mpr hκ)
        (stfEmpiricalFourierReLp N L m β hβ hm href hV_int)).1 :
        Lp ℝ 2 (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos)))
    (hsol_im_ae : R_sol_im =ᵐ[canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos]
      ((T₀.resolvent hb 0 (neg_lt_zero.mpr hκ)
        (stfEmpiricalFourierImLp N L m β hβ hm href hV_int)).1 :
        Lp ℝ 2 (canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos)))
    {u_x : ℝ → ℝ} (huc : ContDiff ℝ 2 u_x) (hu0 : u_x L = u_x 0)
    (hdu0 : deriv u_x L = deriv u_x 0)
    (hode : ∀ y ∈ [[(0 : ℝ), L]], -(ξ / ρ) * deriv (deriv u_x) y + γ * u_x y = f y)
    {χ : ℕ → ℝ → ℝ} (hχc : ∀ n, Continuous (χ n)) (hχp : ∀ n, Function.Periodic (χ n) L)
    (hχ_lim : Tendsto (fun n ↦ ∫ z in (0 : ℝ)..L,
      (χ n z : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (z : ℂ) / L))) atTop (𝓝 1))
    (hu_lim : TendstoUniformlyOn (fun n y ↦
      ∫ x, stfLocalVelocityObs N L m (χ n) y (stfUnflatten x.1) (stfUnflatten x.2) * ψ₁ x
        ∂(canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos))
      u_x atTop (Set.Icc 0 L))
    (hu1_ne : Complex.mk
      (linearResponse πFam fun x ↦
        (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).re)
      (linearResponse πFam fun x ↦
        (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).im) ≠ 0) :
    let μ := canonicalPhaseMeasure β (fun _ : Fin (N * 3) ↦ m) V refPos
    let R_re := fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).re
    let R_im := fun x : (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) ↦
      (empiricalFourierFlux N L m (stfUnflatten x.1) (stfUnflatten x.2)).im
    let u₁ : ℂ := ⟨linearResponse πFam R_re, linearResponse πFam R_im⟩
    let s_lp := stfConjugateFluxLp N β m hβ hm href hV_int hf_cont.measurable
      (stf_periodic_continuous_bounded hL hf_cont hf_per)
    let r_re := stfEmpiricalFourierReLp N L m β hβ hm href hV_int
    let r_im := stfEmpiricalFourierImLp N L m β hβ hm href hV_int
    let h0 : -κ < (0 : ℝ) := neg_lt_zero.mpr hκ
    (u₁.re = ⟪s_lp, ((T₀.resolvent hb 0 h0 r_re).1 : Lp ℝ 2 μ)⟫_ℝ ∧
      u₁.re = ∫ t in Set.Ioi (0 : ℝ),
        ⟪s_lp, ((T₀.realOperator t r_re).1 : Lp ℝ 2 μ)⟫_ℝ) ∧
    (u₁.im = ⟪s_lp, ((T₀.resolvent hb 0 h0 r_im).1 : Lp ℝ 2 μ)⟫_ℝ ∧
      u₁.im = ∫ t in Set.Ioi (0 : ℝ),
        ⟪s_lp, ((T₀.realOperator t r_im).1 : Lp ℝ 2 μ)⟫_ℝ) ∧
    star (fourierCoeffOn hL (fun y ↦ (u_x y : ℂ)) 1) = u₁ ∧
    (ξ : ℂ) = (ρ : ℂ) * (star (fourierCoeffOn hL (fun y ↦ (f y : ℂ)) 1) / u₁ - (γ : ℂ)) *
      ((L : ℂ) / (2 * Real.pi)) ^ 2 := by
  intro μ R_re R_im u₁ s_lp r_re r_im h0
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_canonicalPhaseMeasure hβ (fun _ ↦ hm) href hV_int
  have hf_meas := hf_cont.measurable
  have hf_bd := stf_periodic_continuous_bounded hL hf_cont hf_per
  have hgk := stf_empiricalFourierFlux_linearResponse_and_greenKubo N hβ hm hκ href hV_int
    hf_meas hf_bd hπ0 L₀ ψ₁ hψ₁_mem rem hexp hdens_meas hdens_nn hrem_re hrem_im
    T₀ hb hpoisson_re hpoisson_im hR_sol_re_diff hR_sol_im_diff hR_sol_re_int hR_sol_im_int
    hfp_re hfp_im hsol_re_ae hsol_im_ae
  have hmem_re := memLp_empiricalFourierFlux_re N L m hβ hm href hV_int
  have hmem_im := memLp_empiricalFourierFlux_im N L m hβ hm href hV_int
  have hint_re := integrable_empiricalFourierFlux_re N L m hβ hm href hV_int
  have hint_im := integrable_empiricalFourierFlux_im N L m hβ hm href hV_int
  have hzero_re := integral_empiricalFourierFlux_re_eq_zero N L m hβ hm href hV_int
  have hzero_im := integral_empiricalFourierFlux_im_eq_zero N L m hβ hm href hV_int
  have hpsi_re : linearResponse πFam R_re = ∫ x, R_re x * ψ₁ x ∂μ := by
    have hdual_re : ∫ x, L₀ R_sol_re x * ψ₁ x ∂μ =
        -∫ x, stfConjugateFlux β m f (stfUnflatten x.1) (stfUnflatten x.2) * R_sol_re x ∂μ := by
      rw [hfp_re, integral_stfForcePert_eq N hβ hm href hV_int hf_meas hf_bd
        hR_sol_re_diff ((Lp.memLp _).ae_eq hsol_re_ae.symm) hR_sol_re_int]
      congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    have hlim := (linearResponse_of_density_expansion hπ0 L₀ ψ₁ rem hzero_re hint_re
      ((hmem_re.fun_mul hψ₁_mem).integrable le_rfl) hexp hdens_meas hdens_nn hrem_re
      hpoisson_re hdual_re).2
    have hrew : (fun x ↦ R_re x * ψ₁ x) = fun x ↦ -(L₀ R_sol_re x * ψ₁ x) :=
      funext fun x ↦ by dsimp only [R_re]; rw [← hpoisson_re x]; ring
    rw [hlim, ← neg_neg (∫ x, stfConjugateFlux β m f _ _ * R_sol_re x ∂μ), ← hdual_re,
      ← integral_neg, ← hrew]
  have hpsi_im : linearResponse πFam R_im = ∫ x, R_im x * ψ₁ x ∂μ := by
    have hdual_im : ∫ x, L₀ R_sol_im x * ψ₁ x ∂μ =
        -∫ x, stfConjugateFlux β m f (stfUnflatten x.1) (stfUnflatten x.2) * R_sol_im x ∂μ := by
      rw [hfp_im, integral_stfForcePert_eq N hβ hm href hV_int hf_meas hf_bd
        hR_sol_im_diff ((Lp.memLp _).ae_eq hsol_im_ae.symm) hR_sol_im_int]
      congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    have hlim := (linearResponse_of_density_expansion hπ0 L₀ ψ₁ rem hzero_im hint_im
      ((hmem_im.fun_mul hψ₁_mem).integrable le_rfl) hexp hdens_meas hdens_nn hrem_im
      hpoisson_im hdual_im).2
    have hrew : (fun x ↦ R_im x * ψ₁ x) = fun x ↦ -(L₀ R_sol_im x * ψ₁ x) :=
      funext fun x ↦ by dsimp only [R_im]; rw [← hpoisson_im x]; ring
    rw [hlim, ← neg_neg (∫ x, stfConjugateFlux β m f _ _ * R_sol_im x ∂μ), ← hdual_im,
      ← integral_neg, ← hrew]
  let u_n : ℕ → ℝ → ℝ := fun n y ↦
    ∫ x, stfLocalVelocityObs N L m (χ n) y (stfUnflatten x.1) (stfUnflatten x.2) * ψ₁ x ∂μ
  let e : ℝ → ℂ := fun y ↦ Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ) / L))
  have he_norm : ∀ y : ℝ, ‖e y‖ = 1 := fun y ↦ by
    dsimp only [e]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) / (L : ℂ)) =
        ((-(2 * Real.pi * y / L) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hmode_n : ∀ n : ℕ, fourierCoeffOn hL (fun y ↦ (u_n n y : ℂ)) 1 =
      (∫ z in (0 : ℝ)..L, (χ n z : ℂ) * e z) * star u₁ := fun n ↦ by
    have hfub :=
      fourierCoeffOn_stfMollifiedResponse N hL hβ hm href hV_int hψ₁_mem (hχc n) (hχp n)
    dsimp only [u_n, u₁]; rw [hpsi_re, hpsi_im]; exact hfub
  have hlim_rhs : Tendsto (fun n ↦ fourierCoeffOn hL (fun y ↦ (u_n n y : ℂ)) 1)
      atTop (𝓝 (star u₁)) := by
    simp_rw [hmode_n]
    simpa only [one_mul] using hχ_lim.mul_const (star u₁)
  have hu_n_int : ∀ n : ℕ, IntervalIntegrable (fun y ↦ (u_n n y : ℂ) * e y) volume 0 L :=
    fun n ↦ ((Complex.continuous_ofReal.comp (continuous_stfMollifiedResponse N hL hβ hm href hV_int
      hψ₁_mem (hχc n) (hχp n))).mul (Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).div_const
          (L : ℂ)).neg))).intervalIntegrable 0 L
  have hu_int : IntervalIntegrable (fun y ↦ (u_x y : ℂ) * e y) volume 0 L :=
    ((Complex.continuous_ofReal.comp (huc.differentiable (by norm_num)).continuous).mul
      (Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).div_const
        (L : ℂ)).neg))).intervalIntegrable 0 L
  have hlim_lhs : Tendsto (fun n ↦ fourierCoeffOn hL (fun y ↦ (u_n n y : ℂ)) 1)
      atTop (𝓝 (fourierCoeffOn hL (fun y ↦ (u_x y : ℂ)) 1)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hL1 : 0 < L + 1 := by linarith
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hu_lim) (ε / (L + 1)) (div_pos hε hL1))
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, fourierCoeffOn_one_eq_inv_mul_integral hL,
      fourierCoeffOn_one_eq_inv_mul_integral hL, ← mul_sub,
      ← intervalIntegral.integral_sub (hu_n_int n) hu_int, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hL.le]
    have hbd : ‖∫ y in (0 : ℝ)..L, ((u_n n y : ℂ) * e y - (u_x y : ℂ) * e y)‖ ≤
        (ε / (L + 1)) * |L - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      have hy_icc : y ∈ Set.Icc 0 L := by
        rw [Set.uIoc_of_le hL.le] at hy
        exact ⟨hy.1.le, hy.2⟩
      have hdist := hN₀ n hn y hy_icc
      rw [dist_comm, Real.dist_eq] at hdist
      calc ‖(u_n n y : ℂ) * e y - (u_x y : ℂ) * e y‖
          = ‖((u_n n y - u_x y : ℝ) : ℂ) * e y‖ := by congr 1; push_cast; ring
        _ = |u_n n y - u_x y| * ‖e y‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ε / (L + 1) := by rw [he_norm y, mul_one]; exact hdist.le
    rw [sub_zero, abs_of_pos hL] at hbd
    calc L⁻¹ * ‖∫ y in (0 : ℝ)..L, ((u_n n y : ℂ) * e y - (u_x y : ℂ) * e y)‖
        ≤ L⁻¹ * (ε / (L + 1) * L) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hL.le)
      _ = ε * (L / (L + 1)) * L⁻¹ := by ring
      _ = ε / (L + 1) := by field_simp [hL.ne']
      _ < ε := div_lt_self hε (by linarith)
  have hfm_eq : fourierCoeffOn hL (fun y ↦ (u_x y : ℂ)) 1 = star u₁ :=
    tendsto_nhds_unique hlim_lhs hlim_rhs
  have hstar_fm : star (fourierCoeffOn hL (fun y ↦ (u_x y : ℂ)) 1) = u₁ := by
    rw [hfm_eq, star_star]
  have hfm_ne : fourierCoeffOn hL (fun y ↦ (u_x y : ℂ)) 1 ≠ 0 := by
    rw [hfm_eq]; exact star_ne_zero.mpr hu1_ne
  have hvisc := stfViscosity_eq_of_constitutive_ode hL hρ huc hu0 hdu0 hode hfm_ne
  have hvisc_star := congrArg star hvisc
  simp only [Complex.star_def, map_mul, map_sub, map_div₀, map_pow, Complex.conj_ofReal,
    map_ofNat] at hvisc_star
  rw [← Complex.star_def, hstar_fm] at hvisc_star
  exact ⟨⟨hgk.1.2.1, hgk.1.2.2⟩, ⟨hgk.2.2.1, hgk.2.2.2⟩, hstar_fm, hvisc_star⟩

end ShearViscositySTF

end Papers.arxiv_2605_10507
