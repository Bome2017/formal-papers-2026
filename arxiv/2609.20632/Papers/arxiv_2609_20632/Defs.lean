module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Muolo, Hiroya Nakao, Christian
   Bick, "Physical and emergent nonpairwise interactions in oscillator networks: from
   higher-order phase reduction to coupling design", arXiv:2609.20632,
   https://arxiv.org/abs/2609.20632. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Supercritical Stuart–Landau Oscillators, Floquet Frames, and Torus Projections

Foundational carrier definitions, limit-cycle invariants, Fréchet derivatives, phase-dependent
tangential/Floquet-normal frames, oblique projections, pseudo-inverses, and exact polar isochron
laws for coupled supercritical Stuart–Landau oscillator networks, formalizing the isolated and
diagonal network running-example infrastructure of Riccardo Muolo, Hiroya Nakao, and Christian Bick,
*Physical and emergent nonpairwise interactions in oscillator networks: from higher-order phase
reduction to coupling design* (`arXiv:2609.20632`).

## Main declarations

- `StuartLandauOscillator`, `unitStuartLandau`, `shearedStuartLandau`,
  `radiusSqrtTwoStuartLandau`: supercritical parameter carrier (`0 < a`, `c < 0`) and
  straight-isochron, sheared, and radius-`√2` benchmarks.
- `StuartLandauOscillator.limitCycleRadius`, `StuartLandauOscillator.limitCycleFreq`,
  `StuartLandauOscillator.floquetExp`, `StuartLandauOscillator.phaseGain`,
  `StuartLandauOscillator.phaseShift`, `sin_sub_div_mul_cos_eq_phaseGain_mul_sin`:
  limit-cycle invariants `R`, `ω`, `λ`, `K`, `C` and the Kuramoto–Sakaguchi harmonic-combination
  identity.
- `stuartLandauField`, `stuartLandauNetworkField`, `stuartLandauCircle`,
  `stuartLandauOrbit`, `stuartLandauTorus`, `stuartLandauFDeriv`,
  `hasFDerivAt_stuartLandauField`, `fderiv_fderiv_stuartLandauField_diag`: vector fields, `U(1)`
  equivariance, limit-cycle orbit, smoothness (`C^∞` over `ℝ`), and exact first and second Fréchet
  derivatives.
- `slTangent`, `slNormal`, `slProjZero`, `slNormProjZero`, `slProj`, `slNormProj`,
  `slTangentInv`, `slNormalInv`, `slNetworkTangent`, `slNetworkNormal`, `slNetworkFloquet`,
  `slNetworkProj`, `slNetworkNormProj`, `slNetworkTangentInv`, `slNetworkNormalInv`:
  single-oscillator and diagonal `n`-oscillator frame operators, projections, pseudo-inverses,
  direct-sum decomposition, and Floquet variational identities.
- `stuartLandau_polar_radial_deriv`, `stuartLandau_polar_angular_deriv`,
  `hasDerivAt_stuartLandau_polar_isochron`: polar ODE reduction and logarithmic isochron
  constant-speed phase law.

## Source correspondence

- `main.tex` `\label{eq:SL}` and Methods running example
  (lines 209–220, 575–583): `StuartLandauOscillator`, `unitStuartLandau`, `shearedStuartLandau`,
  `radiusSqrtTwoStuartLandau`, `StuartLandauOscillator.limitCycleRadius`,
  `StuartLandauOscillator.limitCycleFreq`, `StuartLandauOscillator.floquetExp`,
  `stuartLandauField`, `stuartLandauNetworkField`, `stuartLandauCircle`, `stuartLandauOrbit`,
  `stuartLandauTorus`, `hasDerivAt_stuartLandauOrbit`, `stuartLandau_polar_radial_deriv`,
  `stuartLandau_polar_angular_deriv`, `hasDerivAt_stuartLandau_polar_isochron`.
- `main.tex` `\label{eq:f1_comp_AppA}` (Methods lines 888–895):
  `StuartLandauOscillator.phaseGain`, `StuartLandauOscillator.phaseShift`,
  `sin_sub_div_mul_cos_eq_phaseGain_mul_sin`.
- `main.tex` Methods Hessian computation (lines 1059–1091):
  `stuartLandauFDeriv`, `hasFDerivAt_stuartLandauField`, `fderiv_stuartLandauField`,
  `fderiv_fderiv_stuartLandauField_diag`, `fderiv_stuartLandauNetworkField_apply`,
  `fderiv_fderiv_stuartLandauNetworkField_diag_apply`.
- `main.tex` `\label{eq:Pi0}`,
  `\label{eq:SLInverses}` and Methods frame examples (lines 638–660, 677–696, 714–721):
  `slTangent`, `slNormal`, `slProjZero`, `slNormProjZero`, `slProj`, `slNormProj`,
  `slTangentInv`, `slNormalInv`, `slNetworkTangent`, `slNetworkNormal`, `slNetworkFloquet`,
  `slNetworkProj`, `slNetworkNormProj`, `slNetworkTangentInv`, `slNetworkNormalInv`,
  `slTangent_slNormal_decomp`, `slNetworkTangent_slNetworkNormal_decomp`,
  `hasFDerivAt_stuartLandauCircle`, `slTangent_omega`, `fderiv_slTangent_omega`,
  `fderiv_slNormal_omega`, `hasFDerivAt_stuartLandauTorus`, `slNetworkTangent_omega`,
  `fderiv_slNetworkTangent_omega`, `fderiv_slNetworkNormal_omega`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2609_20632

/-! ### 1. Supercritical Stuart–Landau Oscillator & Limit-Cycle Invariants -/

/-- Parameters `(a, b, c, d)` of an isolated supercritical Stuart–Landau oscillator
`ż = (a + i b) z + (c + i d) |z|² z` on `ℂ`, with `0 < a` and `c < 0`. -/
@[ext]
structure StuartLandauOscillator where
  /-- Linear growth rate `a`. -/
  a : ℝ
  /-- Linear angular frequency `b`. -/
  b : ℝ
  /-- Cubic amplitude saturation coefficient `c`. -/
  c : ℝ
  /-- Cubic shear (non-isochronicity) coefficient `d`. -/
  d : ℝ
  /-- Supercritical linear instability `0 < a`. -/
  a_pos : 0 < a
  /-- Cubic saturation `c < 0` ensuring an attracting limit cycle. -/
  c_neg : c < 0

/-- The cubic saturation parameter `c` of a supercritical Stuart–Landau oscillator is nonzero. -/
theorem StuartLandauOscillator.c_ne_zero (p : StuartLandauOscillator) : p.c ≠ 0 := p.c_neg.ne

/-- Canonical unit-radius, straight-isochron benchmark (`a = 1, b = 1, c = -1, d = 0`). -/
@[simps] def unitStuartLandau : StuartLandauOscillator where
  a := 1; b := 1; c := -1; d := 0
  a_pos := zero_lt_one; c_neg := neg_lt_zero.mpr zero_lt_one

/-- Default inhabited instance via `unitStuartLandau`. -/
instance instInhabitedStuartLandauOscillator : Inhabited StuartLandauOscillator :=
  ⟨unitStuartLandau⟩

/-- Sheared (`d = 1 ≠ 0`) supercritical Stuart–Landau benchmark (`a = 1, b = 1, c = -1, d = 1`). -/
@[simps] def shearedStuartLandau : StuartLandauOscillator where
  a := 1; b := 1; c := -1; d := 1
  a_pos := zero_lt_one; c_neg := neg_lt_zero.mpr zero_lt_one

/-- Non-unit radius (`R = √2`) straight-isochron benchmark (`a = 2, b = 1, c = -1, d = 0`). -/
@[simps] def radiusSqrtTwoStuartLandau : StuartLandauOscillator where
  a := 2; b := 1; c := -1; d := 0
  a_pos := zero_lt_two; c_neg := neg_lt_zero.mpr zero_lt_one

section Invariants
variable (p : StuartLandauOscillator)

/-- Hyperbolic limit-cycle radius `R = √(-a / c)` of a supercritical Stuart–Landau oscillator. -/
noncomputable def StuartLandauOscillator.limitCycleRadius : ℝ := Real.sqrt (-p.a / p.c)
theorem limitCycleRadius_def : p.limitCycleRadius = Real.sqrt (-p.a / p.c) := rfl

/-- The limit-cycle radius `R = √(-a / c)` is strictly positive. -/
theorem limitCycleRadius_pos : 0 < p.limitCycleRadius :=
  Real.sqrt_pos.mpr (div_pos_of_neg_of_neg (neg_lt_zero.mpr p.a_pos) p.c_neg)

/-- The limit-cycle radius `R` is nonzero. -/
theorem limitCycleRadius_ne_zero : p.limitCycleRadius ≠ 0 := (limitCycleRadius_pos p).ne'

@[simp, grind =] theorem sq_limitCycleRadius : p.limitCycleRadius ^ 2 = -p.a / p.c :=
  Real.sq_sqrt (div_pos_of_neg_of_neg (neg_lt_zero.mpr p.a_pos) p.c_neg).le

/-- The limit-cycle radius equals `1` if and only if `a = -c`. -/
theorem limitCycleRadius_eq_one_iff : p.limitCycleRadius = 1 ↔ p.a = -p.c := by
  rw [limitCycleRadius_def, Real.sqrt_eq_one, div_eq_one_iff_eq p.c_ne_zero]
  constructor <;> intro h <;> linarith

/-- Asymptotic angular frequency `ω = b - a d / c` on the Stuart–Landau limit cycle. -/
noncomputable def StuartLandauOscillator.limitCycleFreq : ℝ := p.b - p.a * p.d / p.c
theorem limitCycleFreq_def : p.limitCycleFreq = p.b - p.a * p.d / p.c := rfl

/-- Transverse Floquet exponent `λ = -2 a` governing amplitude relaxation toward the limit cycle. -/
def StuartLandauOscillator.floquetExp : ℝ := -2 * p.a
theorem floquetExp_def : p.floquetExp = -2 * p.a := rfl

/-- The transverse Floquet exponent `λ = -2 a` is strictly negative. -/
theorem floquetExp_neg : p.floquetExp < 0 := by linarith [p.a_pos, floquetExp_def p]

/-- Isochron-shear coupling gain `K = √(1 + d² / c²)` in first-order phase reduction. -/
noncomputable def StuartLandauOscillator.phaseGain : ℝ := Real.sqrt (1 + p.d ^ 2 / p.c ^ 2)
theorem phaseGain_def : p.phaseGain = Real.sqrt (1 + p.d ^ 2 / p.c ^ 2) := rfl

/-- The shear coupling gain `K = √(1 + d² / c²)` is strictly positive. -/
theorem phaseGain_pos : 0 < p.phaseGain := Real.sqrt_pos.mpr (by positivity)
@[simp] theorem sq_phaseGain : p.phaseGain ^ 2 = 1 + p.d ^ 2 / p.c ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The shear coupling gain equals `1` if and only if the isochrons are straight (`d = 0`). -/
theorem phaseGain_eq_one_iff : p.phaseGain = 1 ↔ p.d = 0 := by
  have hc2 : 0 < p.c ^ 2 := sq_pos_of_ne_zero p.c_ne_zero
  rw [phaseGain_def, Real.sqrt_eq_one]
  refine ⟨fun h ↦ ?_, fun hd ↦ by simp [hd]⟩
  have hdiv : p.d ^ 2 / p.c ^ 2 = 0 := by linarith
  exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiv).resolve_right hc2.ne')

/-- Effective Sakaguchi phase lag `C = ρ + arctan(-d / c)`. -/
noncomputable def StuartLandauOscillator.phaseShift (ρ : ℝ) : ℝ := ρ + Real.arctan (-p.d / p.c)
theorem phaseShift_def (ρ : ℝ) : p.phaseShift ρ = ρ + Real.arctan (-p.d / p.c) := rfl

/-- Harmonic-combination identity rewriting `sin(ρ + δ) - (d / c) cos(ρ + δ)` in normal-form
Kuramoto–Sakaguchi amplitude-phase form `K sin(δ + C)`. -/
theorem sin_sub_div_mul_cos_eq_phaseGain_mul_sin (ρ δ : ℝ) :
    Real.sin (ρ + δ) - (p.d / p.c) * Real.cos (ρ + δ) =
      p.phaseGain * Real.sin (δ + p.phaseShift ρ) := by
  have hsq : √(1 + (-p.d / p.c) ^ 2) = p.phaseGain := by
    rw [phaseGain_def, neg_div, neg_sq, div_pow]
  have hpg : p.phaseGain ≠ 0 := (phaseGain_pos p).ne'
  have hangle : δ + p.phaseShift ρ = (ρ + δ) + Real.arctan (-p.d / p.c) := by
    rw [phaseShift_def]; ring
  rw [hangle, Real.sin_add (ρ + δ), Real.cos_arctan, Real.sin_arctan, hsq]
  field_simp [hpg]; ring

end Invariants

@[simp] theorem limitCycleRadius_unitStuartLandau : unitStuartLandau.limitCycleRadius = 1 := by
  rw [limitCycleRadius_eq_one_iff]; norm_num
@[simp] theorem limitCycleRadius_shearedStuartLandau :
    shearedStuartLandau.limitCycleRadius = 1 := by rw [limitCycleRadius_eq_one_iff]; norm_num
/-- The `a = 2, c = -1` benchmark has squared limit-cycle radius `R² = 2`. -/
theorem sq_limitCycleRadius_radiusSqrtTwoStuartLandau :
    radiusSqrtTwoStuartLandau.limitCycleRadius ^ 2 = 2 := by rw [sq_limitCycleRadius]; norm_num
@[simp] theorem limitCycleFreq_of_d_eq_zero {p : StuartLandauOscillator} (hd : p.d = 0) :
    p.limitCycleFreq = p.b := by simp [limitCycleFreq_def, hd]
/-- The unit straight-isochrone Stuart–Landau benchmark has natural frequency `1`. -/
theorem limitCycleFreq_unitStuartLandau : unitStuartLandau.limitCycleFreq = 1 := by simp
@[simp] theorem limitCycleFreq_shearedStuartLandau : shearedStuartLandau.limitCycleFreq = 2 := by
  norm_num [limitCycleFreq_def]
@[simp] theorem phaseGain_of_d_eq_zero {p : StuartLandauOscillator} (hd : p.d = 0) :
    p.phaseGain = 1 := by simp [phaseGain_def, hd]
@[simp] theorem phaseShift_of_d_eq_zero {p : StuartLandauOscillator} (hd : p.d = 0) (ρ : ℝ) :
    p.phaseShift ρ = ρ := by simp [phaseShift_def, hd]

/-! ### 2. Stuart–Landau Vector Field, Limit Cycle Orbit & Fréchet Derivatives -/

private lemma complex_norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
private lemma norm_cexp_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
private lemma cexp_neg_mul_cexp (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
  rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
private lemma cexp_mul_cexp_neg (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
  rw [mul_comm]; exact cexp_neg_mul_cexp θ
private lemma conj_cexp_I_mul (θ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
private lemma hasDerivAt_cexp_I_mul (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I θ := by
    simpa only [Complex.ofReal_one, mul_one] using
      ((hasDerivAt_id' θ).ofReal_comp).const_mul Complex.I
  simpa only [mul_comm] using hlin.cexp

section DiagCLMHelper
variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]

private lemma hasFDerivAt_diagCLM {n : ℕ} (M : A → B →L[ℝ] C)
    {M' : Fin n → A →L[ℝ] B →L[ℝ] C} {x : Fin n → A} (hM : ∀ k, HasFDerivAt M (M' k) (x k)) :
    HasFDerivAt
      (fun y : Fin n → A ↦
        ContinuousLinearMap.pi fun k ↦ (M (y k)).comp (ContinuousLinearMap.proj k))
      (∑ k : Fin n,
        ((ContinuousLinearMap.compL ℝ (Fin n → B) C (Fin n → C)
            (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ C) k)).comp
          ((ContinuousLinearMap.compL ℝ (Fin n → B) B C).flip (ContinuousLinearMap.proj k))).comp
          ((M' k).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ A) k))) x := by
  have hsum : (fun y : Fin n → A ↦
      ContinuousLinearMap.pi fun k ↦ (M (y k)).comp (ContinuousLinearMap.proj k)) =
      ∑ k : Fin n, fun y : Fin n → A ↦
        (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ C) k).comp
          ((M (y k)).comp (ContinuousLinearMap.proj k)) := by
    ext y w j; simp [sum_apply, Pi.single_apply, Finset.sum_ite_eq]
  rw [hsum]; refine HasFDerivAt.sum fun k _ ↦ ?_
  let Φk : (B →L[ℝ] C) →L[ℝ] ((Fin n → B) →L[ℝ] (Fin n → C)) :=
    (ContinuousLinearMap.compL ℝ (Fin n → B) C (Fin n → C)
        (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ C) k)).comp
      ((ContinuousLinearMap.compL ℝ (Fin n → B) B C).flip (ContinuousLinearMap.proj k))
  exact Φk.hasFDerivAt.comp x
    ((hM k).comp x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ A) k).hasFDerivAt)

private lemma fderiv_diagCLM_apply {n : ℕ} (M : A → B →L[ℝ] C)
    {M' : Fin n → A →L[ℝ] B →L[ℝ] C} {x : Fin n → A} (hM : ∀ k, HasFDerivAt M (M' k) (x k))
    (v : Fin n → A) (w : Fin n → B) (j : Fin n) :
    (fderiv ℝ (fun y : Fin n → A ↦
        ContinuousLinearMap.pi fun k ↦ (M (y k)).comp (ContinuousLinearMap.proj k)) x v w) j =
      M' j (v j) (w j) := by
  rw [(hasFDerivAt_diagCLM M hM).fderiv]; simp [sum_apply, Pi.single_apply, Finset.sum_ite_eq]
end DiagCLMHelper

section IsolatedVectorField
variable (p : StuartLandauOscillator)

/-- Isolated Stuart–Landau vector field `F(z) = (a + i b) z + (c + i d) |z|² z` on `ℂ`. -/
noncomputable def stuartLandauField (z : ℂ) : ℂ :=
  ((p.a : ℂ) + (p.b : ℂ) * Complex.I) * z +
    ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * ((‖z‖ ^ 2 : ℝ) : ℂ) * z
theorem stuartLandauField_def (z : ℂ) : stuartLandauField p z =
    ((p.a : ℂ) + (p.b : ℂ) * Complex.I) * z +
      ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * ((‖z‖ ^ 2 : ℝ) : ℂ) * z := rfl
@[simp] theorem stuartLandauField_zero : stuartLandauField p 0 = 0 := by
  simp [stuartLandauField_def]

/-- Global `U(1)` phase-rotation equivariance `F(e^{i α} z) = e^{i α} F(z)`. -/
theorem stuartLandauField_exp_mul (α : ℝ) (z : ℂ) :
    stuartLandauField p (Complex.exp (Complex.I * (α : ℂ)) * z) =
      Complex.exp (Complex.I * (α : ℂ)) * stuartLandauField p z := by
  simp only [stuartLandauField_def, norm_mul, norm_cexp_I_mul_ofReal, one_mul]; ring

/-- Phase parameterization `θ ↦ R e^{i θ}` of the Stuart–Landau limit cycle `Γ ⊂ ℂ`. -/
noncomputable def stuartLandauCircle (θ : ℝ) : ℂ :=
  (p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
theorem stuartLandauCircle_def (θ : ℝ) :
    stuartLandauCircle p θ = (p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := rfl

/-- Periodic limit-cycle trajectory `z₀(t) = R e^{i ω t}` of an isolated oscillator. -/
noncomputable def stuartLandauOrbit (t : ℝ) : ℂ := stuartLandauCircle p (p.limitCycleFreq * t)
theorem stuartLandauOrbit_def (t : ℝ) :
    stuartLandauOrbit p t = stuartLandauCircle p (p.limitCycleFreq * t) := rfl

@[simp] theorem norm_stuartLandauCircle (θ : ℝ) :
    ‖stuartLandauCircle p θ‖ = p.limitCycleRadius := by
  rw [stuartLandauCircle_def, norm_mul, norm_cexp_I_mul_ofReal, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (limitCycleRadius_pos p).le]
@[simp] theorem norm_stuartLandauOrbit (t : ℝ) : ‖stuartLandauOrbit p t‖ = p.limitCycleRadius :=
  norm_stuartLandauCircle p (p.limitCycleFreq * t)

/-- The limit-cycle phase parameterization `θ ↦ R e^{i θ}` is `2π`-periodic. -/
theorem periodic_stuartLandauCircle : Function.Periodic (stuartLandauCircle p) (2 * Real.pi) := by
  intro θ; simp only [stuartLandauCircle_def]; congr 1
  have h : Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Phase derivative `d/dθ (R e^{i θ}) = i R e^{i θ}` of `stuartLandauCircle`. -/
theorem hasDerivAt_stuartLandauCircle (θ : ℝ) :
    HasDerivAt (stuartLandauCircle p)
      (Complex.I * (p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) θ :=
  ((hasDerivAt_cexp_I_mul θ).const_mul (p.limitCycleRadius : ℂ)).congr_deriv (by ring)

/-- Evaluating `stuartLandauField` on `stuartLandauCircle` gives `ω • (i R e^{i θ})`. -/
theorem stuartLandauField_stuartLandauCircle (θ : ℝ) :
    stuartLandauField p (stuartLandauCircle p θ) =
      p.limitCycleFreq •
        (Complex.I * (p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
  have hc : (p.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.c_ne_zero
  rw [stuartLandauField_def, norm_stuartLandauCircle, sq_limitCycleRadius, stuartLandauCircle_def,
    Complex.real_smul, limitCycleFreq_def]
  push_cast; field_simp [hc]; ring

/-- The limit-cycle trajectory `z₀(t) = R e^{i ω t}` solves `ż₀(t) = F(z₀(t))`. -/
theorem hasDerivAt_stuartLandauOrbit (t : ℝ) :
    HasDerivAt (stuartLandauOrbit p) (stuartLandauField p (stuartLandauOrbit p t)) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ p.limitCycleFreq * s) p.limitCycleFreq t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul p.limitCycleFreq
  rw [stuartLandauOrbit_def, stuartLandauField_stuartLandauCircle]
  exact (hasDerivAt_stuartLandauCircle p (p.limitCycleFreq * t)).scomp t hinner

private lemma stuartLandauField_eq_star : stuartLandauField p = fun z : ℂ ↦
    ((p.a : ℂ) + (p.b : ℂ) * Complex.I) * z +
      ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * (z * Complex.conjCLE z) * z := by
  ext z; simp only [stuartLandauField_def, complex_norm_sq_eq_mul_star, Complex.conjCLE_apply]; rfl

/-- The isolated Stuart–Landau vector field is smooth (`C^∞`) over `ℝ`. -/
theorem contDiff_stuartLandauField : ContDiff ℝ ⊤ (stuartLandauField p) := by
  rw [stuartLandauField_eq_star]
  have hid : ContDiff ℝ ⊤ (fun z : ℂ ↦ z) := contDiff_id
  have hconj : ContDiff ℝ ⊤ (fun z : ℂ ↦ (Complex.conjCLE z : ℂ)) := Complex.conjCLE.contDiff
  exact (contDiff_const.mul hid).add ((contDiff_const.mul (hid.mul hconj)).mul hid)

/-- First Fréchet derivative `DF(z) : ℂ →L[ℝ] ℂ` of `stuartLandauField p` at `z : ℂ`. -/
noncomputable def stuartLandauFDeriv (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ
      (((p.a : ℂ) + (p.b : ℂ) * Complex.I) +
        2 * ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * ((‖z‖ ^ 2 : ℝ) : ℂ)) +
    (ContinuousLinearMap.mul ℝ ℂ (((p.c : ℂ) + (p.d : ℂ) * Complex.I) * z ^ 2)).comp
      Complex.conjCLE.toContinuousLinearMap

/-- Explicit Wirtinger evaluation formula for `stuartLandauFDeriv p z v`. -/
theorem stuartLandauFDeriv_apply (z v : ℂ) : stuartLandauFDeriv p z v =
    (((p.a : ℂ) + (p.b : ℂ) * Complex.I) +
        2 * ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * ((‖z‖ ^ 2 : ℝ) : ℂ)) * v +
      ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * z ^ 2 * star v := rfl

/-- Exact Fréchet derivative of `stuartLandauField p` at `z : ℂ`. -/
theorem hasFDerivAt_stuartLandauField (z : ℂ) :
    HasFDerivAt (stuartLandauField p) (stuartLandauFDeriv p z) z := by
  rw [stuartLandauField_eq_star]
  have hid : HasFDerivAt (fun w : ℂ ↦ w) (ContinuousLinearMap.id ℝ ℂ) z := hasFDerivAt_id z
  have hconj : HasFDerivAt (fun w : ℂ ↦ (Complex.conjCLE w : ℂ))
      Complex.conjCLE.toContinuousLinearMap z := Complex.conjCLE.hasFDerivAt
  have h1 := hid.const_mul ((p.a : ℂ) + (p.b : ℂ) * Complex.I)
  have h2 := ((hid.mul hconj).const_mul ((p.c : ℂ) + (p.d : ℂ) * Complex.I)).mul hid
  refine (h1.add h2).congr_fderiv ?_; ext v
  simp only [stuartLandauFDeriv_apply, complex_norm_sq_eq_mul_star, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Pi.mul_apply, Complex.star_def, smul_eq_mul]
  ring

@[simp] theorem fderiv_stuartLandauField (z : ℂ) :
    fderiv ℝ (stuartLandauField p) z = stuartLandauFDeriv p z :=
  (hasFDerivAt_stuartLandauField p z).fderiv

private lemma hasFDerivAt_stuartLandauFDeriv (z : ℂ) :
    HasFDerivAt (stuartLandauFDeriv p)
      ((ContinuousLinearMap.mul ℝ ℂ).comp
          ((2 * ((p.c : ℂ) + (p.d : ℂ) * Complex.I)) •
            (z • Complex.conjCLE.toContinuousLinearMap +
              Complex.conjCLE z • ContinuousLinearMap.id ℝ ℂ)) +
        (((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip Complex.conjCLE.toContinuousLinearMap).comp
          (ContinuousLinearMap.mul ℝ ℂ)).comp
          (((p.c : ℂ) + (p.d : ℂ) * Complex.I) •
            (z • ContinuousLinearMap.id ℝ ℂ + z • ContinuousLinearMap.id ℝ ℂ))) z := by
  let α : ℂ := (p.a : ℂ) + (p.b : ℂ) * Complex.I
  let β : ℂ := (p.c : ℂ) + (p.d : ℂ) * Complex.I
  have hid : HasFDerivAt (fun w : ℂ ↦ w) (ContinuousLinearMap.id ℝ ℂ) z := hasFDerivAt_id z
  have hconj : HasFDerivAt (fun w : ℂ ↦ (Complex.conjCLE w : ℂ))
      Complex.conjCLE.toContinuousLinearMap z := Complex.conjCLE.hasFDerivAt
  have hc1 : HasFDerivAt (fun w : ℂ ↦ α + 2 * β * ((‖w‖ ^ 2 : ℝ) : ℂ))
      ((2 * β) • (z • Complex.conjCLE.toContinuousLinearMap +
        Complex.conjCLE z • ContinuousLinearMap.id ℝ ℂ)) z := by
    have heq : (fun w : ℂ ↦ α + 2 * β * ((‖w‖ ^ 2 : ℝ) : ℂ)) =
        fun w : ℂ ↦ α + (2 * β) * (w * Complex.conjCLE w) := by
      ext w; simp only [complex_norm_sq_eq_mul_star, Complex.conjCLE_apply, Complex.star_def]
    rw [heq]; exact ((hid.mul hconj).const_mul (2 * β)).const_add α
  have hc2 : HasFDerivAt (fun w : ℂ ↦ β * w ^ 2)
      (β • (z • ContinuousLinearMap.id ℝ ℂ + z • ContinuousLinearMap.id ℝ ℂ)) z := by
    have heq : (fun w : ℂ ↦ β * w ^ 2) = fun w : ℂ ↦ β * (w * w) := by ext w; ring
    rw [heq]; exact (hid.mul hid).const_mul β
  let L₁ : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) := ContinuousLinearMap.mul ℝ ℂ
  let L₂ : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) :=
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip Complex.conjCLE.toContinuousLinearMap).comp L₁
  exact (L₁.hasFDerivAt.comp z hc1).add (L₂.hasFDerivAt.comp z hc2)

/-- Exact diagonal quadratic form `D²F(z)[v, v] = 2(c + i d) z̄ v² + 4(c + i d) z |v|²` of the
second Fréchet derivative of the Stuart–Landau vector field. -/
theorem fderiv_fderiv_stuartLandauField_diag (z v : ℂ) :
    fderiv ℝ (fderiv ℝ (stuartLandauField p)) z v v =
      2 * ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * star z * v ^ 2 +
        4 * ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * z * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [funext (fderiv_stuartLandauField p), (hasFDerivAt_stuartLandauFDeriv p z).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    complex_norm_sq_eq_mul_star, Complex.star_def, smul_eq_mul]
  ring

end IsolatedVectorField

section NetworkVectorField
variable (n : ℕ) (p : StuartLandauOscillator)

/-- Uncoupled `n`-oscillator Stuart–Landau vector field acting coordinatewise on `Fin n → ℂ`. -/
noncomputable def stuartLandauNetworkField (z : Fin n → ℂ) : Fin n → ℂ :=
  fun k ↦ stuartLandauField p (z k)
theorem stuartLandauNetworkField_def (z : Fin n → ℂ) :
    stuartLandauNetworkField n p z = fun k ↦ stuartLandauField p (z k) := rfl
@[simp, grind =] theorem stuartLandauNetworkField_apply (z : Fin n → ℂ) (k : Fin n) :
    stuartLandauNetworkField n p z k = stuartLandauField p (z k) := rfl

/-- Unperturbed invariant `n`-torus embedding `e⁽⁰⁾(θ)_k = R e^{i θ_k}`. -/
noncomputable def stuartLandauTorus (θ : Fin n → ℝ) : Fin n → ℂ :=
  fun k ↦ stuartLandauCircle p (θ k)
theorem stuartLandauTorus_def (θ : Fin n → ℝ) :
    stuartLandauTorus n p θ = fun k ↦ stuartLandauCircle p (θ k) := rfl
@[simp, grind =] theorem stuartLandauTorus_apply (θ : Fin n → ℝ) (k : Fin n) :
    stuartLandauTorus n p θ k = stuartLandauCircle p (θ k) := rfl

/-- The `n`-oscillator uncoupled Stuart–Landau vector field is smooth (`C^∞`) over `ℝ`. -/
theorem contDiff_stuartLandauNetworkField : ContDiff ℝ ⊤ (stuartLandauNetworkField n p) :=
  contDiff_pi.mpr fun k ↦ (contDiff_stuartLandauField p).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k).contDiff

private lemma hasFDerivAt_stuartLandauNetworkField (z : Fin n → ℂ) :
    HasFDerivAt (stuartLandauNetworkField n p)
      (ContinuousLinearMap.pi fun k ↦
        (stuartLandauFDeriv p (z k)).comp (ContinuousLinearMap.proj k)) z :=
  hasFDerivAt_pi.mpr fun k ↦ (hasFDerivAt_stuartLandauField p (z k)).comp z
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k).hasFDerivAt

@[simp] theorem fderiv_stuartLandauNetworkField_apply (z v : Fin n → ℂ) (k : Fin n) :
    (fderiv ℝ (stuartLandauNetworkField n p) z v) k = stuartLandauFDeriv p (z k) (v k) := by
  rw [(hasFDerivAt_stuartLandauNetworkField n p z).fderiv]; rfl

/-- Coordinatewise diagonal second Fréchet derivative of `stuartLandauNetworkField`. -/
theorem fderiv_fderiv_stuartLandauNetworkField_diag_apply (z v : Fin n → ℂ) (k : Fin n) :
    (fderiv ℝ (fderiv ℝ (stuartLandauNetworkField n p)) z v v) k =
      fderiv ℝ (fderiv ℝ (stuartLandauField p)) (z k) (v k) (v k) := by
  have hfn : fderiv ℝ (stuartLandauNetworkField n p) = fun w : Fin n → ℂ ↦
      ContinuousLinearMap.pi fun j ↦
        (stuartLandauFDeriv p (w j)).comp (ContinuousLinearMap.proj j) :=
    funext fun w ↦ (hasFDerivAt_stuartLandauNetworkField n p w).fderiv
  rw [hfn, fderiv_diagCLM_apply (stuartLandauFDeriv p)
    (fun j ↦ hasFDerivAt_stuartLandauFDeriv p (z j)), funext (fderiv_stuartLandauField p),
    (hasFDerivAt_stuartLandauFDeriv p (z k)).fderiv]

end NetworkVectorField

/-! ### 3. Tangential & Floquet-Normal Frame, Projections, Pseudo-Inverses & Isochrons -/

section SingleOperators
variable (p : StuartLandauOscillator) (θ : ℝ)

/-- Single-oscillator tangent frame operator `T_k(θ) : ℝ →L[ℝ] ℂ`, `s ↦ s • (i R e^{i θ})`. -/
noncomputable def slTangent : ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight
    (Complex.I * (p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
theorem slTangent_apply (s : ℝ) : slTangent p θ s =
    s • (Complex.I * (p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := rfl

/-- Single-oscillator Floquet-normal frame operator `N_k(θ) : ℝ →L[ℝ] ℂ`. -/
noncomputable def slNormal : ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight
    (((p.c : ℂ) + (p.d : ℂ) * Complex.I) * Complex.exp (Complex.I * (θ : ℂ)))
theorem slNormal_apply (s : ℝ) : slNormal p θ s =
    s • (((p.c : ℂ) + (p.d : ℂ) * Complex.I) * Complex.exp (Complex.I * (θ : ℂ))) := rfl

/-- Zero-phase oblique tangential projection `Π(0)(u + i v) = i (v - (d / c) u)`. -/
noncomputable def slProjZero : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
    (Complex.ofRealCLM.comp (Complex.imCLM - (p.d / p.c) • Complex.reCLM))
theorem slProjZero_apply (w : ℂ) :
    slProjZero p w = Complex.I * ((w.im - (p.d / p.c) * w.re : ℝ) : ℂ) := rfl

/-- Zero-phase oblique Floquet-normal projection `(1 - Π(0))(u + i v) = u (1 + (d / c) i)`. -/
noncomputable def slNormProjZero : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (1 + ((p.d / p.c : ℝ) : ℂ) * Complex.I)
theorem slNormProjZero_apply (w : ℂ) :
    slNormProjZero p w = (w.re : ℂ) * (1 + ((p.d / p.c : ℝ) : ℂ) * Complex.I) := rfl

/-- Phase-rotated oblique tangential projection `Π(θ)(w) = e^{i θ} Π(0)(e^{-i θ} w)`. -/
noncomputable def slProj : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (Complex.I * (θ : ℂ)))).comp
    ((slProjZero p).comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-Complex.I * (θ : ℂ)))))
theorem slProj_apply (w : ℂ) : slProj p θ w =
    Complex.exp (Complex.I * (θ : ℂ)) * slProjZero p (Complex.exp (-Complex.I * (θ : ℂ)) * w) :=
  rfl

/-- Phase-rotated oblique Floquet-normal projection `(1 - Π(θ))`. -/
noncomputable def slNormProj : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (Complex.I * (θ : ℂ)))).comp
    ((slNormProjZero p).comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-Complex.I * (θ : ℂ)))))
theorem slNormProj_apply (w : ℂ) : slNormProj p θ w =
    Complex.exp (Complex.I * (θ : ℂ)) * slNormProjZero p (Complex.exp (-Complex.I * (θ : ℂ)) * w) :=
  rfl

/-- Tangential left pseudo-inverse `T_k⁺(θ) : ℂ →L[ℝ] ℝ`, `w ↦ Re((i R)⁻¹ e^{-i θ} w)`. -/
noncomputable def slTangentInv : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ
    ((Complex.I * (p.limitCycleRadius : ℂ))⁻¹ * Complex.exp (-Complex.I * (θ : ℂ))))
theorem slTangentInv_apply (w : ℂ) : slTangentInv p θ w =
    ((Complex.I * (p.limitCycleRadius : ℂ))⁻¹ * Complex.exp (-Complex.I * (θ : ℂ)) * w).re := rfl

/-- Floquet-normal left pseudo-inverse `N_k⁺(θ) : ℂ →L[ℝ] ℝ`, `w ↦ Re((c + i d)⁻¹ e^{-i θ} w)`. -/
noncomputable def slNormalInv : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ
    (((p.c : ℂ) + (p.d : ℂ) * Complex.I)⁻¹ * Complex.exp (-Complex.I * (θ : ℂ))))
theorem slNormalInv_apply (w : ℂ) : slNormalInv p θ w =
    (((p.c : ℂ) + (p.d : ℂ) * Complex.I)⁻¹ * Complex.exp (-Complex.I * (θ : ℂ)) * w).re := rfl

end SingleOperators

section NetworkOperators
variable (n : ℕ) (p : StuartLandauOscillator) (θ : Fin n → ℝ)

/-- Diagonal `n`-oscillator tangent operator `T(θ) = diag(i R e^{i θ_k})`. -/
noncomputable def slNetworkTangent : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun k ↦ (slTangent p (θ k)).comp (ContinuousLinearMap.proj k)
@[simp, grind =] theorem slNetworkTangent_apply (g : Fin n → ℝ) (k : Fin n) :
    slNetworkTangent n p θ g k = slTangent p (θ k) (g k) := rfl

/-- Diagonal `n`-oscillator Floquet-normal operator `N(θ) = diag((c + i d) e^{i θ_k})`. -/
noncomputable def slNetworkNormal : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun k ↦ (slNormal p (θ k)).comp (ContinuousLinearMap.proj k)
@[simp, grind =] theorem slNetworkNormal_apply (h : Fin n → ℝ) (k : Fin n) :
    slNetworkNormal n p θ h k = slNormal p (θ k) (h k) := rfl

/-- Diagonal `n`-oscillator Floquet matrix `L(θ) = diag(-2 a)`. -/
noncomputable def slNetworkFloquet : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  Function.const (Fin n → ℝ) (p.floquetExp • ContinuousLinearMap.id ℝ (Fin n → ℝ))
@[simp, grind =] theorem slNetworkFloquet_apply (h : Fin n → ℝ) (k : Fin n) :
    slNetworkFloquet n p θ h k = p.floquetExp * h k := rfl

/-- Diagonal `n`-oscillator tangential projection `Π(θ) = diag(Π_k(θ_k))`. -/
noncomputable def slNetworkProj : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun k ↦ (slProj p (θ k)).comp (ContinuousLinearMap.proj k)
@[simp, grind =] theorem slNetworkProj_apply (w : Fin n → ℂ) (k : Fin n) :
    slNetworkProj n p θ w k = slProj p (θ k) (w k) := rfl

/-- Diagonal `n`-oscillator Floquet-normal projection `(1 - Π(θ)) = diag(1 - Π_k(θ_k))`. -/
noncomputable def slNetworkNormProj : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun k ↦ (slNormProj p (θ k)).comp (ContinuousLinearMap.proj k)
@[simp, grind =] theorem slNetworkNormProj_apply (w : Fin n → ℂ) (k : Fin n) :
    slNetworkNormProj n p θ w k = slNormProj p (θ k) (w k) := rfl

/-- Diagonal `n`-oscillator tangential pseudo-inverse `T⁺(θ) = diag(T_k⁺(θ_k))`. -/
noncomputable def slNetworkTangentInv : (Fin n → ℂ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun k ↦ (slTangentInv p (θ k)).comp (ContinuousLinearMap.proj k)
@[simp, grind =] theorem slNetworkTangentInv_apply (w : Fin n → ℂ) (k : Fin n) :
    slNetworkTangentInv n p θ w k = slTangentInv p (θ k) (w k) := rfl

/-- Diagonal `n`-oscillator Floquet-normal pseudo-inverse `N⁺(θ) = diag(N_k⁺(θ_k))`. -/
noncomputable def slNetworkNormalInv : (Fin n → ℂ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun k ↦ (slNormalInv p (θ k)).comp (ContinuousLinearMap.proj k)
@[simp, grind =] theorem slNetworkNormalInv_apply (w : Fin n → ℂ) (k : Fin n) :
    slNetworkNormalInv n p θ w k = slNormalInv p (θ k) (w k) := rfl

end NetworkOperators

section FrameIdentities
variable (p : StuartLandauOscillator) (θ : ℝ)

private lemma slProjZero_add_slNormProjZero (w : ℂ) :
    slProjZero p w + slNormProjZero p w = w := by
  rw [slProjZero_apply, slNormProjZero_apply]; apply Complex.ext <;> simp; ring

/-- Phase-rotated tangential and Floquet-normal projections sum to the identity on `ℂ`. -/
theorem slProj_add_slNormProj (w : ℂ) : slProj p θ w + slNormProj p θ w = w := by
  rw [slProj_apply, slNormProj_apply, ← mul_add, slProjZero_add_slNormProjZero, ← mul_assoc,
    cexp_mul_cexp_neg, one_mul]

/-- The Floquet-normal projection equals `w - slProj p θ w`. -/
theorem slNormProj_eq_sub (w : ℂ) : slNormProj p θ w = w - slProj p θ w :=
  eq_sub_of_add_eq' (slProj_add_slNormProj p θ w)

@[simp, grind =] theorem slProj_slProj (w : ℂ) : slProj p θ (slProj p θ w) = slProj p θ w := by
  rw [slProj_apply, slProj_apply, ← mul_assoc, cexp_neg_mul_cexp, one_mul, slProjZero_apply,
    slProjZero_apply]
  congr 1; apply Complex.ext <;> simp

@[simp, grind =] theorem slProj_slTangent (s : ℝ) :
    slProj p θ (slTangent p θ s) = slTangent p θ s := by
  rw [slProj_apply, slTangent_apply, Complex.real_smul]
  have hrot : Complex.exp (-Complex.I * (θ : ℂ)) *
      ((s : ℂ) * (Complex.I * (p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      Complex.I * ((s * p.limitCycleRadius : ℝ) : ℂ) := by
    push_cast
    linear_combination Complex.I * (s : ℂ) * (p.limitCycleRadius : ℂ) * cexp_neg_mul_cexp θ
  rw [hrot, slProjZero_apply]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, sub_zero, Complex.mul_im, mul_zero]
  push_cast; ring

@[simp, grind =] theorem slProj_slNormal (s : ℝ) : slProj p θ (slNormal p θ s) = 0 := by
  rw [slProj_apply, slNormal_apply, Complex.real_smul]
  have hrot : Complex.exp (-Complex.I * (θ : ℂ)) *
      ((s : ℂ) * (((p.c : ℂ) + (p.d : ℂ) * Complex.I) * Complex.exp (Complex.I * (θ : ℂ)))) =
      ((s * p.c : ℝ) : ℂ) + ((s * p.d : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (s : ℂ) * ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * cexp_neg_mul_cexp θ
  rw [hrot, slProjZero_apply]
  have hzero : s * p.d - p.d / p.c * (s * p.c) = 0 := by field_simp [p.c_ne_zero]; ring
  simp [hzero]

private lemma re_inv_cexp_mul {u : ℂ} (hu : u ≠ 0) (r : ℝ) :
    (u⁻¹ * Complex.exp (-Complex.I * (θ : ℂ)) *
      (Complex.exp (Complex.I * (θ : ℂ)) * ((r : ℂ) * u))).re = r := by
  have h : u⁻¹ * Complex.exp (-Complex.I * (θ : ℂ)) *
      (Complex.exp (Complex.I * (θ : ℂ)) * ((r : ℂ) * u)) = (r : ℂ) := by
    linear_combination (r : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ)) *
      Complex.exp (Complex.I * (θ : ℂ))) * inv_mul_cancel₀ hu + (r : ℂ) * cexp_neg_mul_cexp θ
  rw [h, Complex.ofReal_re]

private lemma sl_c_add_d_I_ne_zero : (p.c : ℂ) + (p.d : ℂ) * Complex.I ≠ 0 := by
  intro h; have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    mul_zero, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at hre
  exact p.c_ne_zero hre

@[simp, grind =] theorem slTangentInv_slTangent (s : ℝ) :
    slTangentInv p θ (slTangent p θ s) = s := by
  have hq : Complex.I * (p.limitCycleRadius : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (limitCycleRadius_ne_zero p))
  rw [slTangentInv_apply, slTangent_apply, Complex.real_smul,
    show (s : ℂ) * (Complex.I * (p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (Complex.I * (θ : ℂ)) * ((s : ℂ) * (Complex.I * (p.limitCycleRadius : ℂ))) by
      ring]
  exact re_inv_cexp_mul θ hq s

@[simp, grind =] theorem slNormalInv_slNormal (s : ℝ) : slNormalInv p θ (slNormal p θ s) = s := by
  rw [slNormalInv_apply, slNormal_apply, Complex.real_smul,
    show (s : ℂ) * (((p.c : ℂ) + (p.d : ℂ) * Complex.I) * Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (Complex.I * (θ : ℂ)) * ((s : ℂ) * ((p.c : ℂ) + (p.d : ℂ) * Complex.I)) by ring]
  exact re_inv_cexp_mul θ (sl_c_add_d_I_ne_zero p) s

/-- Exact scalar coordinate formula for `T_k⁺(θ) (Π_k(θ) w)`. -/
theorem slTangentInv_slProj_apply (w : ℂ) : slTangentInv p θ (slProj p θ w) =
    (1 / p.limitCycleRadius) * ((Complex.exp (-Complex.I * (θ : ℂ)) * w).im -
      (p.d / p.c) * (Complex.exp (-Complex.I * (θ : ℂ)) * w).re) := by
  have hR : (p.limitCycleRadius : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (limitCycleRadius_ne_zero p)
  set z₀ : ℂ := Complex.exp (-Complex.I * (θ : ℂ)) * w
  rw [slTangentInv_apply, slProj_apply, slProjZero_apply,
    show Complex.I * ((z₀.im - p.d / p.c * z₀.re : ℝ) : ℂ) =
      (((1 / p.limitCycleRadius) * (z₀.im - p.d / p.c * z₀.re) : ℝ) : ℂ) *
        (Complex.I * (p.limitCycleRadius : ℂ)) by push_cast; field_simp [hR]]
  exact re_inv_cexp_mul θ (mul_ne_zero Complex.I_ne_zero hR) _

/-- Exact scalar coordinate formula for `N_k⁺(θ) ((1 - Π_k(θ)) w)`. -/
theorem slNormalInv_slNormProj_apply (w : ℂ) : slNormalInv p θ (slNormProj p θ w) =
    (1 / p.c) * (Complex.exp (-Complex.I * (θ : ℂ)) * w).re := by
  have hc : (p.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.c_ne_zero
  set z₀ : ℂ := Complex.exp (-Complex.I * (θ : ℂ)) * w
  rw [slNormalInv_apply, slNormProj_apply, slNormProjZero_apply,
    show (z₀.re : ℂ) * (1 + ((p.d / p.c : ℝ) : ℂ) * Complex.I) =
      (((1 / p.c) * z₀.re : ℝ) : ℂ) * ((p.c : ℂ) + (p.d : ℂ) * Complex.I) by
      push_cast; field_simp [hc]]
  exact re_inv_cexp_mul θ (sl_c_add_d_I_ne_zero p) _

/-- Exact scalar coordinate formula for `N_k⁺(θ) (w - Π_k(θ) w)`. -/
theorem slNormalInv_sub_slProj_apply (w : ℂ) : slNormalInv p θ (w - slProj p θ w) =
    (1 / p.c) * (Complex.exp (-Complex.I * (θ : ℂ)) * w).re := by
  rw [← slNormProj_eq_sub, slNormalInv_slNormProj_apply]

/-- Frame decomposition `T_k(T_k⁺(Π_k w)) + N_k(N_k⁺(w - Π_k w)) = w` on `ℂ`. -/
theorem slTangent_slNormal_decomp (w : ℂ) :
    slTangent p θ (slTangentInv p θ (slProj p θ w)) +
      slNormal p θ (slNormalInv p θ (w - slProj p θ w)) = w := by
  have hR : (p.limitCycleRadius : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (limitCycleRadius_ne_zero p)
  have hc : (p.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.c_ne_zero
  have ht : slTangent p θ (slTangentInv p θ (slProj p θ w)) = slProj p θ w := by
    rw [slTangentInv_slProj_apply, slTangent_apply, Complex.real_smul, slProj_apply,
      slProjZero_apply]; push_cast; field_simp [hR]
  have hn : slNormal p θ (slNormalInv p θ (w - slProj p θ w)) = w - slProj p θ w := by
    rw [slNormalInv_sub_slProj_apply, ← slNormProj_eq_sub, slNormal_apply, Complex.real_smul,
      slNormProj_apply, slNormProjZero_apply]; push_cast; field_simp [hc]
  rw [ht, hn, add_sub_cancel]

end FrameIdentities

section NetworkIdentities
variable (n : ℕ) (p : StuartLandauOscillator) (θ : Fin n → ℝ)

/-- Network tangential and Floquet-normal projections sum to the identity on `Fin n → ℂ`. -/
theorem slNetworkProj_add_slNetworkNormProj (w : Fin n → ℂ) :
    slNetworkProj n p θ w + slNetworkNormProj n p θ w = w := by
  ext k; exact slProj_add_slNormProj p (θ k) (w k)

/-- Network Floquet-normal projection equals `w - slNetworkProj n p θ w`. -/
theorem slNetworkNormProj_eq_sub (w : Fin n → ℂ) :
    slNetworkNormProj n p θ w = w - slNetworkProj n p θ w :=
  eq_sub_of_add_eq' (slNetworkProj_add_slNetworkNormProj n p θ w)

@[simp, grind =] theorem slNetworkProj_slNetworkProj (w : Fin n → ℂ) :
    slNetworkProj n p θ (slNetworkProj n p θ w) = slNetworkProj n p θ w := by ext k; simp
@[simp, grind =] theorem slNetworkProj_slNetworkTangent (g : Fin n → ℝ) :
    slNetworkProj n p θ (slNetworkTangent n p θ g) = slNetworkTangent n p θ g := by ext k; simp
@[simp, grind =] theorem slNetworkProj_slNetworkNormal (h : Fin n → ℝ) :
    slNetworkProj n p θ (slNetworkNormal n p θ h) = 0 := by ext k; simp
@[simp, grind =] theorem slNetworkTangentInv_slNetworkTangent (g : Fin n → ℝ) :
    slNetworkTangentInv n p θ (slNetworkTangent n p θ g) = g := by ext k; simp
@[simp, grind =] theorem slNetworkNormalInv_slNetworkNormal (h : Fin n → ℝ) :
    slNetworkNormalInv n p θ (slNetworkNormal n p θ h) = h := by ext k; simp

/-- Network frame decomposition `T(T⁺(Π w)) + N(N⁺(w - Π w)) = w` on `Fin n → ℂ`. -/
theorem slNetworkTangent_slNetworkNormal_decomp (w : Fin n → ℂ) :
    slNetworkTangent n p θ (slNetworkTangentInv n p θ (slNetworkProj n p θ w)) +
      slNetworkNormal n p θ (slNetworkNormalInv n p θ (w - slNetworkProj n p θ w)) = w := by
  ext k; exact slTangent_slNormal_decomp p (θ k) (w k)

end NetworkIdentities

section VariationalIdentities

/-- Fréchet derivative of `stuartLandauCircle p` at `θ` equals `slTangent p θ`. -/
theorem hasFDerivAt_stuartLandauCircle (p : StuartLandauOscillator) (θ : ℝ) :
    HasFDerivAt (stuartLandauCircle p) (slTangent p θ) θ :=
  (hasDerivAt_stuartLandauCircle p θ).hasFDerivAt

/-- Single-oscillator zeroth-order conjugacy `T_k(θ) ω = F(e_k⁽⁰⁾(θ))`. -/
theorem slTangent_omega (p : StuartLandauOscillator) (θ : ℝ) :
    slTangent p θ p.limitCycleFreq = stuartLandauField p (stuartLandauCircle p θ) :=
  (stuartLandauField_stuartLandauCircle p θ).symm

/-- Fréchet derivative of `stuartLandauTorus n p` at `θ` equals `slNetworkTangent n p θ`. -/
theorem hasFDerivAt_stuartLandauTorus (n : ℕ) (p : StuartLandauOscillator) (θ : Fin n → ℝ) :
    HasFDerivAt (stuartLandauTorus n p) (slNetworkTangent n p θ) θ :=
  hasFDerivAt_pi.mpr fun k ↦ (hasFDerivAt_stuartLandauCircle p (θ k)).comp θ
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt

/-- Zeroth-order network conjugacy `T(θ) · (ω, …, ω) = F(e⁽⁰⁾(θ))`. -/
theorem slNetworkTangent_omega (n : ℕ) (p : StuartLandauOscillator) (θ : Fin n → ℝ) :
    slNetworkTangent n p θ (fun _ ↦ p.limitCycleFreq) =
      stuartLandauNetworkField n p (stuartLandauTorus n p θ) := by
  ext k; exact slTangent_omega p (θ k)

private lemma hasFDerivAt_smulRight_cexp (u : ℂ) (θ : ℝ) :
    HasFDerivAt (fun s : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight
        (u * Complex.exp (Complex.I * (s : ℂ))))
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (Complex.I * u * Complex.exp (Complex.I * (θ : ℂ))))) θ :=
  (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt.comp θ
    (((hasDerivAt_cexp_I_mul θ).const_mul u).congr_deriv (by ring)).hasFDerivAt

private lemma hasFDerivAt_slTangent (p : StuartLandauOscillator) (θ : ℝ) :
    HasFDerivAt (slTangent p)
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (-(p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) θ := by
  refine (hasFDerivAt_smulRight_cexp (Complex.I * (p.limitCycleRadius : ℂ)) θ).congr_fderiv ?_
  congr 2; linear_combination (p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
    Complex.I_sq

private lemma hasFDerivAt_slNormal (p : StuartLandauOscillator) (θ : ℝ) :
    HasFDerivAt (slNormal p)
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (Complex.I * ((p.c : ℂ) + (p.d : ℂ) * Complex.I) *
            Complex.exp (Complex.I * (θ : ℂ))))) θ :=
  hasFDerivAt_smulRight_cexp ((p.c : ℂ) + (p.d : ℂ) * Complex.I) θ

/-- Single-oscillator tangent frame differentiability over `ℝ`. -/
theorem differentiableAt_slTangent (p : StuartLandauOscillator) (θ : ℝ) :
    DifferentiableAt ℝ (slTangent p) θ := (hasFDerivAt_slTangent p θ).differentiableAt

/-- Single-oscillator Floquet-normal frame differentiability over `ℝ`. -/
theorem differentiableAt_slNormal (p : StuartLandauOscillator) (θ : ℝ) :
    DifferentiableAt ℝ (slNormal p) θ := (hasFDerivAt_slNormal p θ).differentiableAt

/-- Single-oscillator tangential variational identity `(∂_θ T_k · ω) s = DF(e_k⁽⁰⁾(θ))[T_k s]`. -/
theorem fderiv_slTangent_omega (p : StuartLandauOscillator) (θ s : ℝ) :
    (fderiv ℝ (slTangent p) θ p.limitCycleFreq) s =
      fderiv ℝ (stuartLandauField p) (stuartLandauCircle p θ) (slTangent p θ s) := by
  have hc : (p.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.c_ne_zero
  have hR2 : (p.limitCycleRadius : ℂ) ^ 2 = ((-p.a / p.c : ℝ) : ℂ) := by
    norm_cast; exact sq_limitCycleRadius p
  rw [(hasFDerivAt_slTangent p θ).fderiv, fderiv_stuartLandauField, stuartLandauFDeriv_apply,
    norm_stuartLandauCircle, sq_limitCycleRadius, stuartLandauCircle_def, slTangent_apply]
  change s • (p.limitCycleFreq • (-(p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
    (((p.a : ℂ) + (p.b : ℂ) * Complex.I) +
        2 * ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * ((-p.a / p.c : ℝ) : ℂ)) *
        (s • (Complex.I * (p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) +
      ((p.c : ℂ) + (p.d : ℂ) * Complex.I) *
        ((p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 *
        star (s • (Complex.I * (p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
  simp only [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    conj_cexp_I_mul, limitCycleFreq_def]
  have hkey : ((p.b - p.a * p.d / p.c : ℝ) : ℂ) * (-1 : ℂ) =
      (((p.a : ℂ) + (p.b : ℂ) * Complex.I) +
        2 * ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * ((-p.a / p.c : ℝ) : ℂ) +
        ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * (p.limitCycleRadius : ℂ) ^ 2 * (-1) *
          (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)))) * Complex.I :=
    by rw [hR2, cexp_mul_cexp_neg]; push_cast; field_simp [hc]; ring_nf; rw [Complex.I_sq]; ring
  linear_combination (s : ℂ) * (p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * hkey

/-- Single-oscillator Floquet-normal variational identity
`(∂_θ N_k · ω) s - DF(e_k⁽⁰⁾(θ))[N_k s] = - N_k (λ s)` with `λ = -2 a`. -/
theorem fderiv_slNormal_omega (p : StuartLandauOscillator) (θ s : ℝ) :
    (fderiv ℝ (slNormal p) θ p.limitCycleFreq) s -
        fderiv ℝ (stuartLandauField p) (stuartLandauCircle p θ) (slNormal p θ s) =
      -(slNormal p θ (p.floquetExp * s)) := by
  have hc : (p.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.c_ne_zero
  let β : ℂ := (p.c : ℂ) + (p.d : ℂ) * Complex.I
  let βbar : ℂ := (p.c : ℂ) + -Complex.I * (p.d : ℂ)
  have hR2 : (p.limitCycleRadius : ℂ) ^ 2 = ((-p.a / p.c : ℝ) : ℂ) := by
    norm_cast; exact sq_limitCycleRadius p
  have hβbar : (starRingEnd ℂ) β = βbar := by
    simp only [β, βbar, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [(hasFDerivAt_slNormal p θ).fderiv, fderiv_stuartLandauField, stuartLandauFDeriv_apply,
    norm_stuartLandauCircle, sq_limitCycleRadius, stuartLandauCircle_def, slNormal_apply,
    slNormal_apply]
  change s • (p.limitCycleFreq • (Complex.I * β * Complex.exp (Complex.I * (θ : ℂ)))) -
      ((((p.a : ℂ) + (p.b : ℂ) * Complex.I) + 2 * β * ((-p.a / p.c : ℝ) : ℂ)) *
          (s • (β * Complex.exp (Complex.I * (θ : ℂ)))) +
        β * ((p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 *
          star (s • (β * Complex.exp (Complex.I * (θ : ℂ))))) =
      -((p.floquetExp * s) • (β * Complex.exp (Complex.I * (θ : ℂ))))
  simp only [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal, conj_cexp_I_mul,
    hβbar, limitCycleFreq_def, floquetExp_def, Complex.ofReal_mul (-2 * p.a) s]
  have hkey : ((p.b - p.a * p.d / p.c : ℝ) : ℂ) * Complex.I -
      (((p.a : ℂ) + (p.b : ℂ) * Complex.I) + 2 * β * ((-p.a / p.c : ℝ) : ℂ)) -
      (p.limitCycleRadius : ℂ) ^ 2 *
        (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) * βbar =
      -((-2 * p.a : ℝ) : ℂ) := by
    rw [hR2, cexp_mul_cexp_neg]; simp only [β, βbar]; push_cast; field_simp [hc]; ring
  linear_combination (s : ℂ) * β * Complex.exp (Complex.I * (θ : ℂ)) * hkey

/-- The `n`-oscillator tangent operator `θ ↦ slNetworkTangent n p θ` is differentiable over `ℝ`. -/
theorem differentiableAt_slNetworkTangent
    (n : ℕ) (p : StuartLandauOscillator) (θ : Fin n → ℝ) :
    DifferentiableAt ℝ (slNetworkTangent n p) θ :=
  (hasFDerivAt_diagCLM (slTangent p) (fun k ↦ hasFDerivAt_slTangent p (θ k))).differentiableAt

/-- Network tangential variational identity `(∂_θ T(θ) · (ω, …, ω)) g = DF(e⁽⁰⁾(θ))[T(θ) g]`. -/
theorem fderiv_slNetworkTangent_omega (n : ℕ) (p : StuartLandauOscillator) (θ g : Fin n → ℝ) :
    (fderiv ℝ (slNetworkTangent n p) θ (fun _ ↦ p.limitCycleFreq)) g =
      fderiv ℝ (stuartLandauNetworkField n p) (stuartLandauTorus n p θ)
        (slNetworkTangent n p θ g) := by
  have hdef : slNetworkTangent n p = fun y ↦
      ContinuousLinearMap.pi fun k ↦ (slTangent p (y k)).comp (ContinuousLinearMap.proj k) := rfl
  nth_rw 1 [hdef]; ext j
  have hj := fderiv_slTangent_omega p (θ j) (g j)
  rw [(hasFDerivAt_slTangent p (θ j)).fderiv, fderiv_stuartLandauField] at hj
  simpa only [fderiv_stuartLandauNetworkField_apply, stuartLandauTorus_apply,
    slNetworkTangent_apply] using
    (fderiv_diagCLM_apply (slTangent p) (fun k ↦ hasFDerivAt_slTangent p (θ k))
      (fun _ ↦ p.limitCycleFreq) g j).trans hj

/-- The `n`-oscillator Floquet-normal operator `θ ↦ slNetworkNormal n p θ` is differentiable over
`ℝ`. -/
theorem differentiableAt_slNetworkNormal
    (n : ℕ) (p : StuartLandauOscillator) (θ : Fin n → ℝ) :
    DifferentiableAt ℝ (slNetworkNormal n p) θ :=
  (hasFDerivAt_diagCLM (slNormal p) (fun k ↦ hasFDerivAt_slNormal p (θ k))).differentiableAt

/-- Network Floquet-normal variational identity
`(∂_θ N(θ) · (ω, …, ω)) h - DF(e⁽⁰⁾(θ))[N(θ) h] = - N(θ) (L(θ) h)`. -/
theorem fderiv_slNetworkNormal_omega (n : ℕ) (p : StuartLandauOscillator) (θ h : Fin n → ℝ) :
    (fderiv ℝ (slNetworkNormal n p) θ (fun _ ↦ p.limitCycleFreq)) h -
        fderiv ℝ (stuartLandauNetworkField n p) (stuartLandauTorus n p θ)
          (slNetworkNormal n p θ h) =
      -(slNetworkNormal n p θ (slNetworkFloquet n p θ h)) := by
  have hdef : slNetworkNormal n p = fun y ↦
      ContinuousLinearMap.pi fun k ↦ (slNormal p (y k)).comp (ContinuousLinearMap.proj k) := rfl
  nth_rw 1 [hdef]; ext j
  have hdiag := fderiv_diagCLM_apply (slNormal p) (fun k ↦ hasFDerivAt_slNormal p (θ k))
    (fun _ ↦ p.limitCycleFreq) h j
  have hj := fderiv_slNormal_omega p (θ j) (h j)
  rw [(hasFDerivAt_slNormal p (θ j)).fderiv, fderiv_stuartLandauField] at hj
  simpa only [Pi.sub_apply, Pi.neg_apply, fderiv_stuartLandauNetworkField_apply,
    stuartLandauTorus_apply, slNetworkNormal_apply, slNetworkFloquet_apply, ← hdiag] using hj

end VariationalIdentities

/-! ### Exact Polar ODE Reduction & Logarithmic Isochron Law -/

section PolarIsochron
variable {p : StuartLandauOscillator} {r φ : ℝ → ℝ} {r' φ' t : ℝ}

private lemma stuartLandau_polar_eq
    (hr_pos : 0 < r t) (hr : HasDerivAt r r' t) (hφ : HasDerivAt φ φ' t)
    (hz : HasDerivAt (fun s ↦ (r s : ℂ) * Complex.exp (Complex.I * (φ s : ℂ)))
      (stuartLandauField p ((r t : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)))) t) :
    (r' : ℂ) + (r t : ℂ) * Complex.I * (φ' : ℂ) =
      (((p.a * r t + p.c * r t ^ 3 : ℝ) : ℂ) +
        ((p.b * r t + p.d * r t ^ 3 : ℝ) : ℂ) * Complex.I) := by
  have hφC : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (φ s : ℂ)))
      (Complex.exp (Complex.I * (φ t : ℂ)) * (Complex.I * (φ' : ℂ))) t :=
    ((hφ.ofReal_comp).const_mul Complex.I).cexp
  have hprod : HasDerivAt (fun s : ℝ ↦ (r s : ℂ) * Complex.exp (Complex.I * (φ s : ℂ)))
      (((r' : ℂ) + (r t : ℂ) * Complex.I * (φ' : ℂ)) *
        Complex.exp (Complex.I * (φ t : ℂ))) t := (hr.ofReal_comp.mul hφC).congr_deriv (by ring)
  have heq := hprod.unique hz
  have hnorm : ‖(r t : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))‖ = r t := by
    rw [norm_mul, norm_cexp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  rw [stuartLandauField_def, hnorm] at heq
  have hrhs : (((p.a : ℂ) + (p.b : ℂ) * Complex.I) *
        ((r t : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))) +
      ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * ((r t ^ 2 : ℝ) : ℂ) *
        ((r t : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)))) =
      ((((p.a * r t + p.c * r t ^ 3 : ℝ) : ℂ) +
        ((p.b * r t + p.d * r t ^ 3 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * (φ t : ℂ))) := by push_cast; ring
  rw [hrhs] at heq
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) heq

/-- Radial ODE `ṙ(t) = a r(t) + c r(t)³` for any positive polar solution `z(s) = r(s) e^{i φ(s)}`
of the isolated Stuart–Landau equation at time `t`. -/
theorem stuartLandau_polar_radial_deriv
    (hr_pos : 0 < r t) (hr : HasDerivAt r r' t) (hφ : HasDerivAt φ φ' t)
    (hz : HasDerivAt (fun s ↦ (r s : ℂ) * Complex.exp (Complex.I * (φ s : ℂ)))
      (stuartLandauField p ((r t : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)))) t) :
    r' = p.a * r t + p.c * r t ^ 3 := by
  have hre := congrArg Complex.re (stuartLandau_polar_eq hr_pos hr hφ hz)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, zero_mul, add_zero] at hre
  exact hre

/-- Angular ODE `φ̇(t) = b + d r(t)²` for any positive polar solution `z(s) = r(s) e^{i φ(s)}`
of the isolated Stuart–Landau equation at time `t`. -/
theorem stuartLandau_polar_angular_deriv
    (hr_pos : 0 < r t) (hr : HasDerivAt r r' t) (hφ : HasDerivAt φ φ' t)
    (hz : HasDerivAt (fun s ↦ (r s : ℂ) * Complex.exp (Complex.I * (φ s : ℂ)))
      (stuartLandauField p ((r t : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)))) t) :
    φ' = p.b + p.d * r t ^ 2 := by
  have him := congrArg Complex.im (stuartLandau_polar_eq hr_pos hr hφ hz)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add] at him
  apply mul_left_cancel₀ hr_pos.ne'; linarith

/-- Exact logarithmic isochron evolution law: along any positive polar solution
`z(s) = r(s) e^{i φ(s)}` of the isolated Stuart–Landau oscillator, the asymptotic phase
`Θ(r, φ) = φ - (d / c) log(r / R)` advances at constant speed `ω = b - a d / c`. -/
theorem hasDerivAt_stuartLandau_polar_isochron
    (hr_pos : 0 < r t) (hr : HasDerivAt r r' t) (hφ : HasDerivAt φ φ' t)
    (hz : HasDerivAt (fun s ↦ (r s : ℂ) * Complex.exp (Complex.I * (φ s : ℂ)))
      (stuartLandauField p ((r t : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)))) t) :
    HasDerivAt (fun s ↦ φ s - (p.d / p.c) * Real.log (r s / p.limitCycleRadius))
      p.limitCycleFreq t := by
  have hr' : r' = p.a * r t + p.c * r t ^ 3 := stuartLandau_polar_radial_deriv hr_pos hr hφ hz
  have hφ' : φ' = p.b + p.d * r t ^ 2 := stuartLandau_polar_angular_deriv hr_pos hr hφ hz
  have hR_ne : p.limitCycleRadius ≠ 0 := limitCycleRadius_ne_zero p
  have hquot_ne : r t / p.limitCycleRadius ≠ 0 := (div_pos hr_pos (limitCycleRadius_pos p)).ne'
  have hlog : HasDerivAt (fun s ↦ Real.log (r s / p.limitCycleRadius))
      ((r' / p.limitCycleRadius) / (r t / p.limitCycleRadius)) t :=
    (hr.div_const p.limitCycleRadius).log hquot_ne
  refine (hφ.sub (hlog.const_mul (p.d / p.c))).congr_deriv ?_
  rw [hr', hφ', limitCycleFreq_def]; field_simp [p.c_ne_zero, hr_pos.ne', hR_ne]; ring

end PolarIsochron

end Papers.arxiv_2609_20632
