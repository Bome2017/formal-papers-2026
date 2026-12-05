module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. I. Jafarov, S. M. Nagiyev, J. Van der
   Jeugt, "Impact of the non-canonical approach to the exact solution of the ideal
   one-dimensional electron gas confined with an anisotropic quantum wire of oscillator-shaped
   profile", arXiv:2605.08986 (v1), https://arxiv.org/abs/2605.08986v1, DOI:
   https://doi.org/10.1140/epjp/s13360-026-07764-9. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08986.CylindricalOperators
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Cylindrical Separation and Hermiticity of the Symmetric von Roos Operator

Formalizes Section 2 of `arXiv:2605.08986v1`:
1. Canonical position-momentum commutation relations.
2. Non-Hermiticity of the naive position-dependent-mass kinetic ordering on `[1, 2]` versus
   Hermiticity (via integration by parts) and positivity of the symmetric von Roos kinetic
   energy operator.
3. Full 3D cylindrical Schrödinger reduction, transverse/axial separation, and radial/angular
separation.
4. Axial plane-wave ODE and canonical angular eigenfunction ODE,
   `2\pi`-periodicity, and `L^2([0, 2\pi])` / `L^2((-\pi, \pi))` orthonormality.
-/

public section

namespace Papers.arxiv_2605_08986

open Real Complex Set Filter MeasureTheory
open scoped Topology Interval

section CanonicalMomentumCommutators

private lemma coord_comm_deriv {ℏ : ℝ} {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    -(Complex.I * (ℏ : ℂ)) * deriv (fun t : ℝ ↦ (t : ℂ) * f t) x -
      (x : ℂ) * (-(Complex.I * (ℏ : ℂ)) * deriv f x) = -(Complex.I * (ℏ : ℂ)) * f x := by
  rw [((hasDerivAt_id' x).ofReal_comp.fun_mul hf.hasDerivAt).deriv]
  simp only [Complex.ofReal_one, one_mul]; ring

/-- Canonical position-momentum commutator `[\hat{p}_x, \hat{x}] u = -i\hbar u` in 2D. -/
theorem momCanX2D_comm_x {ℏ : ℝ} {u : ℝ × ℝ → ℂ} {x y : ℝ}
    (hu : DifferentiableAt ℝ (fun t : ℝ ↦ u (t, y)) x) :
    momCanX2D ℏ (fun p ↦ (p.1 : ℂ) * u p) x y - (x : ℂ) * momCanX2D ℏ u x y =
      -(Complex.I * (ℏ : ℂ)) * u (x, y) := by
  rw [momCanX2D_def, momCanX2D_def, partialX2D_def, partialX2D_def]; exact coord_comm_deriv hu

/-- Canonical position-momentum commutator `[\hat{p}_y, \hat{y}] u = -i\hbar u` in 2D. -/
theorem momCanY2D_comm_y {ℏ : ℝ} {u : ℝ × ℝ → ℂ} {x y : ℝ}
    (hu : DifferentiableAt ℝ (fun t : ℝ ↦ u (x, t)) y) :
    momCanY2D ℏ (fun p ↦ (p.2 : ℂ) * u p) x y - (y : ℂ) * momCanY2D ℏ u x y =
      -(Complex.I * (ℏ : ℂ)) * u (x, y) := by
  rw [momCanY2D_def, momCanY2D_def, partialY2D_def, partialY2D_def]; exact coord_comm_deriv hu

/-- Canonical position-momentum commutator `[\hat{p}_x, \hat{x}] \psi = -i\hbar \psi` in 3D. -/
theorem momCanX_comm_x {ℏ : ℝ} {ψ : ℝ × ℝ × ℝ → ℂ} {x y z : ℝ}
    (hψ : DifferentiableAt ℝ (fun t : ℝ ↦ ψ (t, y, z)) x) :
    momCanX ℏ (fun p ↦ (p.1 : ℂ) * ψ p) x y z - (x : ℂ) * momCanX ℏ ψ x y z =
      -(Complex.I * (ℏ : ℂ)) * ψ (x, y, z) := by
  rw [momCanX_def, momCanX_def, partialX_def, partialX_def]; exact coord_comm_deriv hψ

/-- Canonical position-momentum commutator `[\hat{p}_y, \hat{y}] \psi = -i\hbar \psi` in 3D. -/
theorem momCanY_comm_y {ℏ : ℝ} {ψ : ℝ × ℝ × ℝ → ℂ} {x y z : ℝ}
    (hψ : DifferentiableAt ℝ (fun t : ℝ ↦ ψ (x, t, z)) y) :
    momCanY ℏ (fun p ↦ (p.2.1 : ℂ) * ψ p) x y z - (y : ℂ) * momCanY ℏ ψ x y z =
      -(Complex.I * (ℏ : ℂ)) * ψ (x, y, z) := by
  rw [momCanY_def, momCanY_def, partialY_def, partialY_def]; exact coord_comm_deriv hψ

/-- Canonical position-momentum commutator `[\hat{p}_z, \hat{z}] \psi = -i\hbar \psi` in 3D. -/
theorem momCanZ_comm_z {ℏ : ℝ} {ψ : ℝ × ℝ × ℝ → ℂ} {x y z : ℝ}
    (hψ : DifferentiableAt ℝ (fun t : ℝ ↦ ψ (x, y, t)) z) :
    momCanZ ℏ (fun p ↦ (p.2.2 : ℂ) * ψ p) x y z - (z : ℂ) * momCanZ ℏ ψ x y z =
      -(Complex.I * (ℏ : ℂ)) * ψ (x, y, z) := by
  rw [momCanZ_def, momCanZ_def, partialZ_def, partialZ_def]; exact coord_comm_deriv hψ

end CanonicalMomentumCommutators

section KineticOrderingAndHermiticity

/-- Naive non-Hermitian 1D kinetic energy ordering `-(\hbar^2 / (2 M(x))) u''(x)` obtained by
direct substitution `m_0 \to M(x)` in the constant-mass kinetic term. -/
noncomputable def naivePDMKinetic1D (M : ℝ → ℝ) (ℏ : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ℏ : ℂ) ^ 2 / (2 * (M x : ℂ))) * deriv (deriv u) x

/-- Definitional expansion of `naivePDMKinetic1D`. -/
theorem naivePDMKinetic1D_def (M : ℝ → ℝ) (ℏ : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    naivePDMKinetic1D M ℏ u x = -((ℏ : ℂ) ^ 2 / (2 * (M x : ℂ))) * deriv (deriv u) x := by rfl

/-- Symmetric 1D von Roos kinetic energy operator
`\frac{1}{2} M^{-1/4} \hat{p}_x M^{-1/2} \hat{p}_x (M^{-1/4} u)`. -/
noncomputable def vonRoosCanKinetic1D (M : ℝ → ℝ) (ℏ : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  let mNegQuarter (t : ℝ) : ℂ := (M t ^ (-(1 / 4 : ℝ)) : ℝ)
  let mNegHalf (t : ℝ) : ℂ := (M t ^ (-(1 / 2 : ℝ)) : ℝ)
  (1 / 2 : ℂ) * mNegQuarter x *
    (-(Complex.I * (ℏ : ℂ)) *
      deriv (fun t ↦ mNegHalf t *
        (-(Complex.I * (ℏ : ℂ)) * deriv (fun s ↦ mNegQuarter s * u s) t)) x)

/-- Definitional expansion of `vonRoosCanKinetic1D`. -/
theorem vonRoosCanKinetic1D_def (M : ℝ → ℝ) (ℏ : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    vonRoosCanKinetic1D M ℏ u x =
      let mNegQuarter (t : ℝ) : ℂ := (M t ^ (-(1 / 4 : ℝ)) : ℝ)
      let mNegHalf (t : ℝ) : ℂ := (M t ^ (-(1 / 2 : ℝ)) : ℝ)
      (1 / 2 : ℂ) * mNegQuarter x *
        (-(Complex.I * (ℏ : ℂ)) *
          deriv (fun t ↦ mNegHalf t *
            (-(Complex.I * (ℏ : ℂ)) * deriv (fun s ↦ mNegQuarter s * u s) t)) x) := by rfl

private noncomputable def counterPhiReal (x : ℝ) : ℝ :=
  13 * x ^ 5 - 66 * x ^ 4 + 97 * x ^ 3 - 92 * x + 48

private noncomputable def counterPsiReal (x : ℝ) : ℝ :=
  x ^ 6 - 10 * x ^ 5 + 33 * x ^ 4 - 40 * x ^ 3 + 32 * x - 16

private lemma hasDerivAt_counterPhiReal (x : ℝ) :
    HasDerivAt counterPhiReal (65 * x ^ 4 - 264 * x ^ 3 + 291 * x ^ 2 - 92) x :=
  (((((hasDerivAt_pow 5 x).const_mul 13).sub ((hasDerivAt_pow 4 x).const_mul 66)).add
    ((hasDerivAt_pow 3 x).const_mul 97)).sub ((hasDerivAt_id' x).const_mul 92)).add_const 48
    |>.congr_deriv (by norm_num; ring)

private lemma hasDerivAt_counterPsiReal (x : ℝ) :
    HasDerivAt counterPsiReal (6 * x ^ 5 - 50 * x ^ 4 + 132 * x ^ 3 - 120 * x ^ 2 + 32) x :=
  ((((((hasDerivAt_pow 6 x).sub ((hasDerivAt_pow 5 x).const_mul 10)).add
    ((hasDerivAt_pow 4 x).const_mul 33)).sub ((hasDerivAt_pow 3 x).const_mul 40)).add
    ((hasDerivAt_id' x).const_mul 32)).sub_const 16).congr_deriv (by norm_num; ring)

private lemma contDiff_counterPhiReal : ContDiff ℝ ⊤ counterPhiReal :=
  ((((contDiff_const.mul (contDiff_id.pow 5)).sub (contDiff_const.mul (contDiff_id.pow 4))).add
    (contDiff_const.mul (contDiff_id.pow 3))).sub (contDiff_const.mul contDiff_id)).add
    contDiff_const

private lemma contDiff_counterPsiReal : ContDiff ℝ ⊤ counterPsiReal :=
  (((((contDiff_id.pow 6).sub (contDiff_const.mul (contDiff_id.pow 5))).add
    (contDiff_const.mul (contDiff_id.pow 4))).sub (contDiff_const.mul (contDiff_id.pow 3))).add
    (contDiff_const.mul contDiff_id)).sub contDiff_const

private lemma counter_linear_mass_not_hermitian {M : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (ℏ : ℝ) (hℏ : ℏ ≠ 0) (hM : ∀ x ∈ Icc (1 : ℝ) 2, M x = c * x) :
    ∃ (φ : ℝ → ℂ) (ψ : ℝ → ℂ),
      ContDiff ℝ ⊤ φ ∧ ContDiff ℝ ⊤ ψ ∧
      (φ 1 = 0 ∧ deriv φ 1 = 0 ∧ φ 2 = 0 ∧ deriv φ 2 = 0) ∧
      (ψ 1 = 0 ∧ deriv ψ 1 = 0 ∧ ψ 2 = 0 ∧ deriv ψ 2 = 0) ∧
      ∫ x in (1 : ℝ)..2, star (φ x) * naivePDMKinetic1D M ℏ ψ x ≠
        ∫ x in (1 : ℝ)..2, star (naivePDMKinetic1D M ℏ φ x) * ψ x := by
  let φ : ℝ → ℂ := fun x ↦ (counterPhiReal x : ℂ)
  let ψ : ℝ → ℂ := fun x ↦ (counterPsiReal x : ℂ)
  refine ⟨φ, ψ, Complex.ofRealCLM.contDiff.comp contDiff_counterPhiReal,
    Complex.ofRealCLM.contDiff.comp contDiff_counterPsiReal, ?_, ?_, ?_⟩
  · have hd : ∀ x : ℝ, deriv φ x = ((65 * x ^ 4 - 264 * x ^ 3 + 291 * x ^ 2 - 92 : ℝ) : ℂ) :=
      fun x ↦ (hasDerivAt_counterPhiReal x).ofReal_comp.deriv
    rw [hd 1, hd 2]; simp only [φ, counterPhiReal]; norm_num
  · have hd : ∀ x : ℝ, deriv ψ x =
        ((6 * x ^ 5 - 50 * x ^ 4 + 132 * x ^ 3 - 120 * x ^ 2 + 32 : ℝ) : ℂ) :=
      fun x ↦ (hasDerivAt_counterPsiReal x).ofReal_comp.deriv
    rw [hd 1, hd 2]; simp only [ψ, counterPsiReal]; norm_num
  · let qPhi : ℝ → ℝ := fun x ↦ 260 * x ^ 2 - 792 * x + 582
    let qPsi : ℝ → ℝ := fun x ↦ 30 * x ^ 3 - 200 * x ^ 2 + 396 * x - 240
    have hddPhi : ∀ x : ℝ, deriv (deriv φ) x = ((x * qPhi x : ℝ) : ℂ) := fun x ↦ by
      have h1 : deriv φ = fun t : ℝ ↦ ((65 * t ^ 4 - 264 * t ^ 3 + 291 * t ^ 2 - 92 : ℝ) : ℂ) :=
        funext fun t ↦ (hasDerivAt_counterPhiReal t).ofReal_comp.deriv
      have h2 : HasDerivAt (fun t : ℝ ↦ 65 * t ^ 4 - 264 * t ^ 3 + 291 * t ^ 2 - 92)
          (x * qPhi x) x := by
        refine (((((hasDerivAt_pow 4 x).const_mul 65).fun_sub
          ((hasDerivAt_pow 3 x).const_mul 264)).fun_add
          ((hasDerivAt_pow 2 x).const_mul 291)).sub_const 92).congr_deriv ?_
        dsimp [qPhi]; norm_num; ring
      rw [h1, h2.ofReal_comp.deriv]
    have hddPsi : ∀ x : ℝ, deriv (deriv ψ) x = ((x * qPsi x : ℝ) : ℂ) := fun x ↦ by
      have h1 : deriv ψ = fun t : ℝ ↦
          ((6 * t ^ 5 - 50 * t ^ 4 + 132 * t ^ 3 - 120 * t ^ 2 + 32 : ℝ) : ℂ) :=
        funext fun t ↦ (hasDerivAt_counterPsiReal t).ofReal_comp.deriv
      have h2 : HasDerivAt (fun t : ℝ ↦ 6 * t ^ 5 - 50 * t ^ 4 + 132 * t ^ 3 - 120 * t ^ 2 + 32)
          (x * qPsi x) x := by
        refine ((((((hasDerivAt_pow 5 x).const_mul 6).fun_sub
          ((hasDerivAt_pow 4 x).const_mul 50)).fun_add
          ((hasDerivAt_pow 3 x).const_mul 132)).fun_sub
          ((hasDerivAt_pow 2 x).const_mul 120)).add_const 32).congr_deriv ?_
        dsimp [qPsi]; norm_num; ring
      rw [h1, h2.ofReal_comp.deriv]
    set α : ℂ := -((ℏ : ℂ) ^ 2 / (2 * (c : ℂ)))
    have hα : α ≠ 0 := neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hℏ))
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hc)))
    have h_pair : ∀ (u v q : ℝ → ℝ),
        (∀ x : ℝ, deriv (deriv (fun t ↦ (v t : ℂ))) x = ((x * q x : ℝ) : ℂ)) →
        ∫ x in (1 : ℝ)..2, star ((u x : ℝ) : ℂ) * naivePDMKinetic1D M ℏ (fun t ↦ (v t : ℂ)) x =
          α * ((∫ x in (1 : ℝ)..2, u x * q x : ℝ) : ℂ) := fun u v q hdd ↦ by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hx.1])
      rw [naivePDMKinetic1D_def, hdd x, hM x hx]
      simp only [Complex.star_def, Complex.conj_ofReal, α]; push_cast; field_simp [hx_ne]
    have hL := h_pair counterPhiReal counterPsiReal qPsi hddPsi
    have hR : ∫ x in (1 : ℝ)..2, star (naivePDMKinetic1D M ℏ φ x) * ψ x =
        α * ((∫ x in (1 : ℝ)..2, counterPsiReal x * qPhi x : ℝ) : ℂ) := by
      rw [← h_pair counterPsiReal counterPhiReal qPhi hddPhi]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [naivePDMKinetic1D_def, hddPhi x, hM x hx]
      simp only [ψ, Complex.star_def, map_mul, map_neg, map_div₀, map_pow, map_ofNat,
        Complex.conj_ofReal]; ring
    rw [hL, hR]; intro heq
    have h_real := Complex.ofReal_inj.mp (mul_left_cancel₀ hα heq)
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ counterPhiReal x * qPsi x) volume 1 2 :=
      (contDiff_counterPhiReal.continuous.mul (by dsimp [qPsi]; fun_prop)).intervalIntegrable 1 2
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ counterPsiReal x * qPhi x) volume 1 2 :=
      (contDiff_counterPsiReal.continuous.mul (by dsimp [qPhi]; fun_prop)).intervalIntegrable 1 2
    let Q : ℝ → ℝ := fun x ↦ (130 / 9 : ℝ) * x ^ 9 - (297 / 2 : ℝ) * x ^ 8 +
      (4176 / 7 : ℝ) * x ^ 7 - 1050 * x ^ 6 + (606 / 5 : ℝ) * x ^ 5 + 2880 * x ^ 4 -
      (16528 / 3 : ℝ) * x ^ 3 + 4896 * x ^ 2 - 2208 * x
    have hQ : ∀ x ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt Q (counterPhiReal x * qPsi x - counterPsiReal x * qPhi x) x := by
      intro x _
      have h9 := (hasDerivAt_pow 9 x).const_mul (130 / 9 : ℝ)
      have h8 := (hasDerivAt_pow 8 x).const_mul (297 / 2 : ℝ)
      have h7 := (hasDerivAt_pow 7 x).const_mul (4176 / 7 : ℝ)
      have h6 := (hasDerivAt_pow 6 x).const_mul (1050 : ℝ)
      have h5 := (hasDerivAt_pow 5 x).const_mul (606 / 5 : ℝ)
      have h4 := (hasDerivAt_pow 4 x).const_mul (2880 : ℝ)
      have h3 := (hasDerivAt_pow 3 x).const_mul (16528 / 3 : ℝ)
      have h2 := (hasDerivAt_pow 2 x).const_mul (4896 : ℝ)
      have h1 := (hasDerivAt_id' x).const_mul (2208 : ℝ)
      refine ((((((((h9.fun_sub h8).fun_add h7).fun_sub h6).fun_add h5).fun_add
        h4).fun_sub h3).fun_add h2).fun_sub h1).congr_deriv ?_
      dsimp [counterPhiReal, counterPsiReal, qPhi, qPsi]; norm_num; ring
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hQ (hi1.sub hi2)
    rw [intervalIntegral.integral_sub hi1 hi2, h_real, sub_self] at hsub
    dsimp [Q] at hsub; norm_num at hsub

/-- Non-Hermiticity of `naivePDMKinetic1D` for non-constant mass `M(x) = x` (`id`) on `[1, 2]`. -/
theorem naivePDMKinetic1D_not_hermitian :
    ∃ (φ : ℝ → ℂ) (ψ : ℝ → ℂ),
      ContDiff ℝ ⊤ φ ∧ ContDiff ℝ ⊤ ψ ∧
      (φ 1 = 0 ∧ deriv φ 1 = 0 ∧ φ 2 = 0 ∧ deriv φ 2 = 0) ∧
      (ψ 1 = 0 ∧ deriv ψ 1 = 0 ∧ ψ 2 = 0 ∧ deriv ψ 2 = 0) ∧
      ∫ x in (1 : ℝ)..2, star (φ x) * naivePDMKinetic1D id 1 ψ x ≠
        ∫ x in (1 : ℝ)..2, star (naivePDMKinetic1D id 1 φ x) * ψ x :=
  counter_linear_mass_not_hermitian one_ne_zero 1 one_ne_zero (fun x _ ↦ by simp)

/-- Non-Hermiticity of `naivePDMKinetic1D` for `pdmMass m_0 \omega \hbar (1/2)` on `[1, 2]`. -/
theorem naivePDMKinetic1D_pdmMass_not_hermitian {m₀ ω ℏ : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) :
    ∃ (φ : ℝ → ℂ) (ψ : ℝ → ℂ),
      ContDiff ℝ ⊤ φ ∧ ContDiff ℝ ⊤ ψ ∧
      (φ 1 = 0 ∧ deriv φ 1 = 0 ∧ φ 2 = 0 ∧ deriv φ 2 = 0) ∧
      (ψ 1 = 0 ∧ deriv ψ 1 = 0 ∧ ψ 2 = 0 ∧ deriv ψ 2 = 0) ∧
      ∫ x in (1 : ℝ)..2, star (φ x) * naivePDMKinetic1D (pdmMass m₀ ω ℏ (1 / 2)) ℏ ψ x ≠
        ∫ x in (1 : ℝ)..2, star (naivePDMKinetic1D (pdmMass m₀ ω ℏ (1 / 2)) ℏ φ x) * ψ x := by
  refine counter_linear_mass_not_hermitian (mul_ne_zero hm₀.ne' (lambda0_ne_zero hm₀ hω hℏ))
    ℏ hℏ.ne' fun x hx ↦ ?_
  rw [pdmMass_eq_rpow_of_pos (1 / 2) (by linarith [hx.1])]; norm_num

private lemma contDiffAt_deriv_of_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 1 (deriv f) x := by
  have h2 : deriv f = fun t ↦ fderiv ℝ f t 1 := funext fun t ↦ (fderiv_apply_one_eq_deriv).symm
  rw [h2]; exact (hf.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const

private lemma contDiffAt_rpow_c {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} (p : ℝ) (n : WithTop ℕ∞) (hg : ContDiffAt ℝ n g x) (hg_pos : 0 < g x) :
    ContDiffAt ℝ n (fun t ↦ ((g t ^ p : ℝ) : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x (ContDiffAt.rpow hg contDiffAt_const hg_pos.ne')

private lemma vonRoosCanKinetic1D_eq {M : ℝ → ℝ} {ℏ : ℝ} {u : ℝ → ℂ} {x : ℝ} :
    vonRoosCanKinetic1D M ℏ u x = -((ℏ : ℂ) ^ 2 / 2) * (((M x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      deriv (fun t ↦ ((M t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        deriv (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u s) t) x) := by
  rw [vonRoosCanKinetic1D_def]; dsimp only
  have hfun : (fun t ↦ ((M t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(Complex.I * (ℏ : ℂ)) *
        deriv (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u s) t)) =
      fun t ↦ -(Complex.I * (ℏ : ℂ)) * (((M t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        deriv (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u s) t) := funext fun t ↦ by ring
  rw [hfun, deriv_const_mul_field]
  have hi2 : -(Complex.I * (ℏ : ℂ)) * -(Complex.I * (ℏ : ℂ)) = -((ℏ : ℂ) ^ 2) := by
    calc -(Complex.I * (ℏ : ℂ)) * -(Complex.I * (ℏ : ℂ))
        = (Complex.I ^ 2) * (ℏ : ℂ) ^ 2 := by ring
      _ = -((ℏ : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  set D : ℂ := deriv (fun t ↦ ((M t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    deriv (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u s) t) x
  linear_combination (1 / 2 : ℂ) * ((M x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * D * hi2

private noncomputable def radialCart (M : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))

private lemma contDiffAt_radialCart {M : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (h0 : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, (x, y) ≠ (0, 0))
    (hM : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ContDiffAt ℝ 2 M (Real.sqrt (x ^ 2 + y ^ 2))) :
    ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 (radialCart M) p := fun p hp ↦
  (hM p.1 hp.1 p.2 hp.2).comp p (contDiffAt_sqrt_sq_add_sq (h0 p.1 hp.1 p.2 hp.2) 2)

private lemma slice_x_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {a₁ b₁ a₂ b₂ y : ℝ} (hy : y ∈ Icc a₂ b₂)
    (hf : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 f p) :
    ∀ x ∈ Icc a₁ b₁, ContDiffAt ℝ 2 (fun t : ℝ ↦ f (t, y)) x := fun x hx ↦
  ContDiffAt.comp (g := f) (f := fun t : ℝ ↦ (t, y)) x (hf (x, y) ⟨hx, hy⟩)
    (contDiffAt_id.prodMk contDiffAt_const)

private lemma slice_y_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {a₁ b₁ a₂ b₂ x : ℝ} (hx : x ∈ Icc a₁ b₁)
    (hf : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 f p) :
    ∀ y ∈ Icc a₂ b₂, ContDiffAt ℝ 2 (fun t : ℝ ↦ f (x, t)) y := fun y hy ↦
  ContDiffAt.comp (g := f) (f := fun t : ℝ ↦ (x, t)) y (hf (x, y) ⟨hx, hy⟩)
    (contDiffAt_const.prodMk contDiffAt_id)

private noncomputable def vonRoosTx (mCart : ℝ × ℝ → ℝ) (ℏ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  vonRoosCanKinetic1D (fun t ↦ mCart (t, y)) ℏ (fun t ↦ u (t, y)) x

private noncomputable def vonRoosTy (mCart : ℝ × ℝ → ℝ) (ℏ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  vonRoosCanKinetic1D (fun t ↦ mCart (x, t)) ℏ (fun t ↦ u (x, t)) y

private lemma continuousOn_vonRoosTx {mCart : ℝ × ℝ → ℝ} {ℏ : ℝ} {u : ℝ × ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (hm : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 mCart p)
    (hm_pos : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, 0 < mCart p)
    (hu : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 u p) :
    ContinuousOn (fun p : ℝ × ℝ ↦ vonRoosTx mCart ℏ u p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
  let F : ℝ × ℝ → ℂ := fun p ↦ ((mCart p ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u p
  let H : ℝ × ℝ → ℂ := fun p ↦ ((mCart p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * fderiv ℝ F p (1, 0)
  have hF_cd : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 F p := fun p hp ↦
    (contDiffAt_rpow_c (-(1 / 4 : ℝ)) 2 (hm p hp) (hm_pos p hp)).mul (hu p hp)
  have hH_cd : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 H p := fun p hp ↦
    ((contDiffAt_rpow_c (-(1 / 2 : ℝ)) 2 (hm p hp) (hm_pos p hp)).of_le (by norm_num)).mul
      ((hF_cd p hp).fderiv_right (m := 1) le_rfl |>.clm_apply
        (contDiffAt_const (c := ((1 : ℝ), (0 : ℝ)))))
  have h_eq : EqOn (fun p : ℝ × ℝ ↦ vonRoosTx mCart ℏ u p.1 p.2)
      (fun p : ℝ × ℝ ↦ -((ℏ : ℂ) ^ 2 / 2) *
        (((mCart p ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * fderiv ℝ H p (1, 0)))
      (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
    rintro ⟨x, y⟩ hp; dsimp [vonRoosTx]; rw [vonRoosCanKinetic1D_eq]
    have hev : (fun t : ℝ ↦ ((mCart (t, y) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        deriv (fun s ↦ ((mCart (s, y) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u (s, y)) t) =ᶠ[𝓝 x]
        fun t : ℝ ↦ H (t, y) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        ((hF_cd (x, y) hp).eventually (by norm_num))] with t ht
      exact congrArg (((mCart (t, y) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ·)
        (TauCeti.hasDerivAt_slice_left (ht.differentiableAt (by norm_num))).deriv
    rw [hev.deriv_eq, (TauCeti.hasDerivAt_slice_left
      ((hH_cd (x, y) hp).differentiableAt one_ne_zero)).deriv]
  refine ContinuousOn.congr (fun p hp ↦ ?_) h_eq
  have hw1 := (contDiffAt_rpow_c (-(1 / 4 : ℝ)) 2 (hm p hp) (hm_pos p hp)).continuousAt
  have hdH : ContinuousAt (fun q : ℝ × ℝ ↦ fderiv ℝ H q (1, 0)) p :=
    ((hH_cd p hp).fderiv_right (m := 0) le_rfl |>.clm_apply contDiffAt_const).continuousAt
  exact (continuousAt_const.mul (hw1.mul hdH)).continuousWithinAt

private lemma continuousOn_vonRoosTy {mCart : ℝ × ℝ → ℝ} {ℏ : ℝ} {u : ℝ × ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (hm : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 mCart p)
    (hm_pos : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, 0 < mCart p)
    (hu : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 u p) :
    ContinuousOn (fun p : ℝ × ℝ ↦ vonRoosTy mCart ℏ u p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
  let sw : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  refine ContinuousOn.comp (continuousOn_vonRoosTx
    (fun q hq ↦ (hm (sw q) ⟨hq.2, hq.1⟩).comp q sw.contDiff.contDiffAt)
    (fun q hq ↦ hm_pos (sw q) ⟨hq.2, hq.1⟩)
    (fun q hq ↦ (hu (sw q) ⟨hq.2, hq.1⟩).comp q sw.contDiff.contDiffAt))
    sw.continuous.continuousOn (fun p hp ↦ show sw p ∈ Icc a₂ b₂ ×ˢ Icc a₁ b₁ from ⟨hp.2, hp.1⟩)

private lemma vonRoosCanKinetic1D_bilinear_form {M : ℝ → ℝ} {φ ψ : ℝ → ℂ} (ℏ : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hM : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 M x)
    (hM_pos : ∀ x ∈ Icc a b, 0 < M x) (hφ : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 φ x)
    (hψ : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 ψ x) (hφ_bdry : φ a = 0 ∧ φ b = 0) :
    ∫ x in a..b, star (φ x) * vonRoosCanKinetic1D M ℏ ψ x = ((ℏ ^ 2 / 2 : ℝ) : ℂ) *
      ∫ x in a..b, ((M x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        star (deriv (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * φ s) x) *
        deriv (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ s) x := by
  let w1 : ℝ → ℂ := fun t ↦ ((M t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)
  let w2 : ℝ → ℂ := fun t ↦ ((M t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  let F : ℝ → ℂ := fun t ↦ w1 t * φ t
  let G : ℝ → ℂ := fun t ↦ w1 t * ψ t
  let H : ℝ → ℂ := fun t ↦ w2 t * deriv G t
  have hF_cd : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 F x := fun x hx ↦
    (contDiffAt_rpow_c (-(1 / 4 : ℝ)) 2 (hM x hx) (hM_pos x hx)).mul (hφ x hx)
  have hG_cd : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 G x := fun x hx ↦
    (contDiffAt_rpow_c (-(1 / 4 : ℝ)) 2 (hM x hx) (hM_pos x hx)).mul (hψ x hx)
  have hH_cd : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 H x := fun x hx ↦
    ((contDiffAt_rpow_c (-(1 / 2 : ℝ)) 2 (hM x hx) (hM_pos x hx)).of_le (by norm_num)).mul
      (contDiffAt_deriv_of_two (hG_cd x hx))
  have hu_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t ↦ star (F t)) (star (deriv F x)) x :=
    fun x hx ↦ ((hF_cd x (Set.uIcc_of_le hab ▸ hx)).differentiableAt (by norm_num)).hasDerivAt.star
  have hv_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt H (deriv H x) x :=
    fun x hx ↦ ((hH_cd x (Set.uIcc_of_le hab ▸ hx)).differentiableAt one_ne_zero).hasDerivAt
  have hu'_int : IntervalIntegrable (fun x ↦ star (deriv F x)) volume a b :=
    ContinuousOn.intervalIntegrable fun x hx ↦
      (contDiffAt_deriv_of_two (hF_cd x
        (Set.uIcc_of_le hab ▸ hx))).continuousAt.star.continuousWithinAt
  have hv'_int : IntervalIntegrable (deriv H) volume a b :=
    ContinuousOn.intervalIntegrable fun x hx ↦ by
      have h2 : deriv H = fun t ↦ fderiv ℝ H t 1 := funext fun t ↦ (fderiv_apply_one_eq_deriv).symm
      rw [h2]; exact ((hH_cd x (Set.uIcc_of_le hab ▸ hx)).fderiv_right (m := 0) le_rfl |>.clm_apply
        contDiffAt_const).continuousAt.continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have hFa : F a = 0 := by simp [F, hφ_bdry.1]
  have hFb : F b = 0 := by simp [F, hφ_bdry.2]
  have h_integrand : (fun x : ℝ ↦ star (φ x) * vonRoosCanKinetic1D M ℏ ψ x) =
      fun x : ℝ ↦ -((ℏ : ℂ) ^ 2 / 2) * (star (F x) * deriv H x) := by
    ext x; rw [vonRoosCanKinetic1D_eq]
    have hstar : star (w1 x) = w1 x := Complex.conj_ofReal _
    dsimp [F, G, H, w1, w2]
    calc star (φ x) * (-((ℏ : ℂ) ^ 2 / 2) * (w1 x * deriv H x))
        = -((ℏ : ℂ) ^ 2 / 2) * ((star (w1 x) * star (φ x)) * deriv H x) := by rw [hstar]; ring
      _ = -((ℏ : ℂ) ^ 2 / 2) * (star (w1 x * φ x) * deriv H x) := by
          rw [star_mul, mul_comm (star (φ x)) (star (w1 x))]
  rw [h_integrand, intervalIntegral.integral_const_mul, hibp, hFa, hFb]
  have h_rhs : (fun x : ℝ ↦ star (deriv F x) * H x) =
      fun x : ℝ ↦ w2 x * star (deriv F x) * deriv G x := funext fun x ↦ by dsimp [H]; ring
  rw [h_rhs]; simp only [star_zero, zero_mul, sub_self, zero_sub, mul_neg, neg_mul, neg_neg]
  push_cast; rfl

/-- Hermiticity of the symmetric 1D von Roos kinetic energy operator on `[a, b]` for `C^2`
functions vanishing at the endpoints `a` and `b`. -/
theorem vonRoosCanKinetic1D_hermitian {M : ℝ → ℝ} {φ ψ : ℝ → ℂ} {ℏ a b : ℝ}
    (hab : a ≤ b) (hM : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 M x)
    (hM_pos : ∀ x ∈ Icc a b, 0 < M x) (hφ : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 φ x)
    (hψ : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 ψ x)
    (hφ_bdry : φ a = 0 ∧ φ b = 0) (hψ_bdry : ψ a = 0 ∧ ψ b = 0) :
    ∫ x in a..b, star (φ x) * vonRoosCanKinetic1D M ℏ ψ x =
      ∫ x in a..b, star (vonRoosCanKinetic1D M ℏ φ x) * ψ x := by
  rw [vonRoosCanKinetic1D_bilinear_form ℏ hab hM hM_pos hφ hψ hφ_bdry]
  have hswap := vonRoosCanKinetic1D_bilinear_form ℏ hab hM hM_pos hψ hφ hψ_bdry
  have h_tx : ContinuousOn (fun x : ℝ ↦ vonRoosCanKinetic1D M ℏ φ x) (Icc a b) :=
    (continuousOn_vonRoosTx (a₂ := 0) (b₂ := 0)
      (fun p hp ↦ (hM p.1 hp.1).comp p contDiffAt_fst)
      (fun p hp ↦ hM_pos p.1 hp.1) (fun p hp ↦ (hφ p.1 hp.1).comp p contDiffAt_fst)).comp
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousOn
      (fun x hx ↦ ⟨hx, left_mem_Icc.mpr (le_refl (0 : ℝ))⟩)
  have h_cont_tx : ContinuousOn (fun x : ℝ ↦ star (ψ x) * vonRoosCanKinetic1D M ℏ φ x)
      (Icc a b) :=
    ContinuousOn.mul (fun x hx ↦ (hψ x hx).continuousAt.star.continuousWithinAt) h_tx
  have hconj_int : star (∫ x in a..b, star (ψ x) * vonRoosCanKinetic1D M ℏ φ x) =
      ∫ x in a..b, star (vonRoosCanKinetic1D M ℏ φ x) * ψ x := by
    have hcle := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
      (h_cont_tx.intervalIntegrable_of_Icc (μ := volume) hab)
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← Complex.star_def] at hcle
    rw [← hcle]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [mul_comm]
  have h_int2 : IntervalIntegrable (fun x : ℝ ↦ ((M x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      star (deriv (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ s) x) *
      deriv (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * φ s) x) volume a b := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_; rw [Set.uIcc_of_le hab] at hx
    have hw1 := contDiffAt_rpow_c (-(1 / 4 : ℝ)) 2 (hM x hx) (hM_pos x hx)
    have hw2 := (contDiffAt_rpow_c (-(1 / 2 : ℝ)) 2 (hM x hx) (hM_pos x hx)).continuousAt
    exact ((hw2.mul (contDiffAt_deriv_of_two (hw1.mul (hψ x hx))).continuousAt.star).mul
      (contDiffAt_deriv_of_two (hw1.mul (hφ x hx))).continuousAt).continuousWithinAt
  have hcle2 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm h_int2
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← Complex.star_def] at hcle2
  have hstar_c : star ((ℏ ^ 2 / 2 : ℝ) : ℂ) = ((ℏ ^ 2 / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [← hconj_int, hswap, star_mul, mul_comm, hstar_c, ← hcle2]
  congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by
    have hmw : star ((M x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = ((M x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    rw [star_mul, star_mul, star_star, hmw]; ring

/-- Positivity (nonnegative real expectation value) of the symmetric 1D von Roos kinetic energy
operator on `[a, b]` for `C^2` functions vanishing at the endpoints. -/
theorem vonRoosCanKinetic1D_nonneg {M : ℝ → ℝ} {ψ : ℝ → ℂ} {ℏ a b : ℝ}
    (hab : a ≤ b) (hM : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 M x)
    (hM_pos : ∀ x ∈ Icc a b, 0 < M x) (hψ : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 ψ x)
    (hψ_bdry : ψ a = 0 ∧ ψ b = 0) :
    0 ≤ (∫ x in a..b, star (ψ x) * vonRoosCanKinetic1D M ℏ ψ x).re ∧
      (∫ x in a..b, star (ψ x) * vonRoosCanKinetic1D M ℏ ψ x).im = 0 := by
  rw [vonRoosCanKinetic1D_bilinear_form ℏ hab hM hM_pos hψ hψ hψ_bdry]
  have h_real_eq :
      (fun x : ℝ ↦ ((M x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        star (deriv (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ s) x) *
        deriv (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ s) x) =
      fun x : ℝ ↦ ((M x ^ (-(1 / 2 : ℝ)) *
        ‖deriv (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ s) x‖ ^ 2 : ℝ) : ℂ) := by
    ext x; set z : ℂ := deriv (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ s) x
    have hmul : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_assoc, hmul]; push_cast; rfl
  rw [h_real_eq, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul]
  refine ⟨mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab fun x hx ↦ ?_),
    Complex.ofReal_im _⟩
  exact mul_nonneg (Real.rpow_nonneg (hM_pos x hx).le _) (sq_nonneg _)

private lemma vonRoosCanKinetic2D_eq_tx_ty (M : ℝ → ℝ) (ℏ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) :
    vonRoosCanKinetic2D M ℏ u x y =
      vonRoosTx (radialCart M) ℏ u x y + vonRoosTy (radialCart M) ℏ u x y := by
  rw [vonRoosCanKinetic2D_def, vonRoosTx, vonRoosTy]; dsimp only [radialCart]
  rw [vonRoosCanKinetic1D_def, vonRoosCanKinetic1D_def]
  simp only [momCanX2D_def, momCanY2D_def, partialX2D_def, partialY2D_def]; ring

private lemma box_integrableOn {f : ℝ × ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (hf : ContinuousOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) :
    Integrable f ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))) := by
  rw [Measure.prod_restrict]
  have hf' : ContinuousOn f (Icc (a₁, a₂) (b₁, b₂)) := by rwa [← Set.Icc_prod_Icc]
  have hIcc : IntegrableOn f (Icc (a₁, a₂) (b₁, b₂)) volume := hf'.integrableOn_Icc
  rw [← Set.Icc_prod_Icc] at hIcc
  exact hIcc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma box_intervalIntegrable_left {f : ℝ × ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) (hf : ContinuousOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) :
    IntervalIntegrable (fun x ↦ ∫ y in a₂..b₂, f (x, y)) volume a₁ b₁ := by
  have h := (box_integrableOn hf).integral_prod_left
  simp_rw [← intervalIntegral.integral_of_le ha₂] at h
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha₁).mpr h

private lemma box_split_swap {f g : ℝ × ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hf : ContinuousOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hg : ContinuousOn g (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) :
    ∫ x in a₁..b₁, ∫ y in a₂..b₂, (f (x, y) + g (x, y)) =
      (∫ y in a₂..b₂, ∫ x in a₁..b₁, f (x, y)) +
        (∫ x in a₁..b₁, ∫ y in a₂..b₂, g (x, y)) := by
  have h_inner : EqOn (fun x ↦ ∫ y in a₂..b₂, (f (x, y) + g (x, y)))
      (fun x ↦ (∫ y in a₂..b₂, f (x, y)) + (∫ y in a₂..b₂, g (x, y))) (Set.uIcc a₁ b₁) := by
    intro x hx; rw [Set.uIcc_of_le ha₁] at hx
    have hfx : ContinuousOn (fun y ↦ f (x, y)) (Icc a₂ b₂) :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy ↦ ⟨hx, hy⟩)
    have hgx : ContinuousOn (fun y ↦ g (x, y)) (Icc a₂ b₂) :=
      hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy ↦ ⟨hx, hy⟩)
    dsimp only
    exact intervalIntegral.integral_add (hfx.intervalIntegrable_of_Icc ha₂)
      (hgx.intervalIntegrable_of_Icc ha₂)
  rw [intervalIntegral.integral_congr (μ := volume) h_inner,
    intervalIntegral.integral_add (box_intervalIntegrable_left ha₁ ha₂ hf)
      (box_intervalIntegrable_left ha₁ ha₂ hg)]
  congr 1; simp only [intervalIntegral.integral_of_le ha₁, intervalIntegral.integral_of_le ha₂]
  exact MeasureTheory.integral_integral_swap (box_integrableOn hf)

private lemma continuousOn_star_mul_vonRoos2D {M : ℝ → ℝ} {φ ψ : ℝ × ℝ → ℂ}
    (ℏ : ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    (h0 : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, (x, y) ≠ (0, 0))
    (hM : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ContDiffAt ℝ 2 M (Real.sqrt (x ^ 2 + y ^ 2)))
    (hM_pos : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, 0 < M (Real.sqrt (x ^ 2 + y ^ 2)))
    (hφ : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ContDiffAt ℝ 2 φ (x, y))
    (hψ : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ContDiffAt ℝ 2 ψ (x, y)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ star (φ p) * vonRoosTx (radialCart M) ℏ ψ p.1 p.2)
      (Icc a₁ b₁ ×ˢ Icc a₂ b₂) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ star (φ p) * vonRoosTy (radialCart M) ℏ ψ p.1 p.2)
      (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
  have hm_cd := contDiffAt_radialCart h0 hM
  have hm_p : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, 0 < radialCart M p :=
    fun p hp ↦ hM_pos p.1 hp.1 p.2 hp.2
  have hψ_p : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 ψ p := fun p hp ↦ hψ p.1 hp.1 p.2 hp.2
  have hφ_c : ContinuousOn φ (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := fun p hp ↦
    (hφ p.1 hp.1 p.2 hp.2).continuousAt.continuousWithinAt
  exact ⟨hφ_c.star.mul (continuousOn_vonRoosTx hm_cd hm_p hψ_p),
    hφ_c.star.mul (continuousOn_vonRoosTy hm_cd hm_p hψ_p)⟩

/-- Hermiticity of the symmetric 2D von Roos kinetic energy operator on a box `[a_1, b_1] \times
[a_2, b_2]` away from the origin for `C^2` functions vanishing on the box boundary. -/
theorem vonRoosCanKinetic2D_hermitian {M : ℝ → ℝ} {φ ψ : ℝ × ℝ → ℂ}
    {ℏ a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (h0 : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, (x, y) ≠ (0, 0))
    (hM : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ContDiffAt ℝ 2 M (Real.sqrt (x ^ 2 + y ^ 2)))
    (hM_pos : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, 0 < M (Real.sqrt (x ^ 2 + y ^ 2)))
    (hφ : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ContDiffAt ℝ 2 φ (x, y))
    (hψ : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ContDiffAt ℝ 2 ψ (x, y))
    (hφ_x : ∀ y ∈ Icc a₂ b₂, φ (a₁, y) = 0 ∧ φ (b₁, y) = 0)
    (hφ_y : ∀ x ∈ Icc a₁ b₁, φ (x, a₂) = 0 ∧ φ (x, b₂) = 0)
    (hψ_x : ∀ y ∈ Icc a₂ b₂, ψ (a₁, y) = 0 ∧ ψ (b₁, y) = 0)
    (hψ_y : ∀ x ∈ Icc a₁ b₁, ψ (x, a₂) = 0 ∧ ψ (x, b₂) = 0) :
    ∫ x in a₁..b₁, ∫ y in a₂..b₂, star (φ (x, y)) * vonRoosCanKinetic2D M ℏ ψ x y =
      ∫ x in a₁..b₁, ∫ y in a₂..b₂, star (vonRoosCanKinetic2D M ℏ φ x y) * ψ (x, y) := by
  have hm_cd := contDiffAt_radialCart h0 hM
  have hφ_cd : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 φ p := fun p hp ↦ hφ p.1 hp.1 p.2 hp.2
  have hψ_cd : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 ψ p := fun p hp ↦ hψ p.1 hp.1 p.2 hp.2
  have hcL := continuousOn_star_mul_vonRoos2D ℏ h0 hM hM_pos hφ hψ
  have hcR := continuousOn_star_mul_vonRoos2D ℏ h0 hM hM_pos hψ hφ
  have hcRx : ContinuousOn (fun p : ℝ × ℝ ↦ star (vonRoosTx (radialCart M) ℏ φ p.1 p.2) * ψ p)
      (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
    hcR.1.star.congr fun p _ ↦ by rw [Pi.star_apply, star_mul, star_star, mul_comm]
  have hcRy : ContinuousOn (fun p : ℝ × ℝ ↦ star (vonRoosTy (radialCart M) ℏ φ p.1 p.2) * ψ p)
      (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
    hcR.2.star.congr fun p _ ↦ by rw [Pi.star_apply, star_mul, star_star, mul_comm]
  have h_eqL : (fun x ↦ ∫ y in a₂..b₂, star (φ (x, y)) * vonRoosCanKinetic2D M ℏ ψ x y) =
      fun x ↦ ∫ y in a₂..b₂, (star (φ (x, y)) * vonRoosTx (radialCart M) ℏ ψ x y +
        star (φ (x, y)) * vonRoosTy (radialCart M) ℏ ψ x y) := funext fun x ↦
    intervalIntegral.integral_congr fun y _ ↦ by rw [vonRoosCanKinetic2D_eq_tx_ty, mul_add]
  have h_eqR : (fun x ↦ ∫ y in a₂..b₂, star (vonRoosCanKinetic2D M ℏ φ x y) * ψ (x, y)) =
      fun x ↦ ∫ y in a₂..b₂, (star (vonRoosTx (radialCart M) ℏ φ x y) * ψ (x, y) +
        star (vonRoosTy (radialCart M) ℏ φ x y) * ψ (x, y)) := funext fun x ↦
    intervalIntegral.integral_congr fun y _ ↦ by rw [vonRoosCanKinetic2D_eq_tx_ty, star_add,
      add_mul]
  have hS1 := box_split_swap ha₁ ha₂ hcL.1 hcL.2
  have hS2 := box_split_swap ha₁ ha₂ hcRx hcRy
  calc ∫ x in a₁..b₁, ∫ y in a₂..b₂, star (φ (x, y)) * vonRoosCanKinetic2D M ℏ ψ x y
      = ∫ x in a₁..b₁, ∫ y in a₂..b₂,
          (star (φ (x, y)) * vonRoosTx (radialCart M) ℏ ψ x y +
            star (φ (x, y)) * vonRoosTy (radialCart M) ℏ ψ x y) := by rw [h_eqL]
    _ = (∫ y in a₂..b₂, ∫ x in a₁..b₁, star (φ (x, y)) * vonRoosTx (radialCart M) ℏ ψ x y) +
          (∫ x in a₁..b₁, ∫ y in a₂..b₂,
            star (φ (x, y)) * vonRoosTy (radialCart M) ℏ ψ x y) := hS1
    _ = (∫ y in a₂..b₂, ∫ x in a₁..b₁, star (vonRoosTx (radialCart M) ℏ φ x y) * ψ (x, y)) +
          (∫ x in a₁..b₁, ∫ y in a₂..b₂,
            star (vonRoosTy (radialCart M) ℏ φ x y) * ψ (x, y)) := by
        congr 1
        · refine intervalIntegral.integral_congr fun y hy ↦ ?_; rw [Set.uIcc_of_le ha₂] at hy
          exact vonRoosCanKinetic1D_hermitian ha₁ (slice_x_contDiffAt hy hm_cd)
            (fun x hx ↦ hM_pos x hx y hy) (slice_x_contDiffAt hy hφ_cd)
            (slice_x_contDiffAt hy hψ_cd) (hφ_x y hy) (hψ_x y hy)
        · refine intervalIntegral.integral_congr fun x hx ↦ ?_; rw [Set.uIcc_of_le ha₁] at hx
          exact vonRoosCanKinetic1D_hermitian ha₂ (slice_y_contDiffAt hx hm_cd)
            (fun y hy ↦ hM_pos x hx y hy) (slice_y_contDiffAt hx hφ_cd)
            (slice_y_contDiffAt hx hψ_cd) (hφ_y x hx) (hψ_y x hx)
    _ = ∫ x in a₁..b₁, ∫ y in a₂..b₂,
          (star (vonRoosTx (radialCart M) ℏ φ x y) * ψ (x, y) +
            star (vonRoosTy (radialCart M) ℏ φ x y) * ψ (x, y)) := hS2.symm
    _ = ∫ x in a₁..b₁, ∫ y in a₂..b₂,
          star (vonRoosCanKinetic2D M ℏ φ x y) * ψ (x, y) := by rw [← h_eqR]

/-- Positivity (nonnegative real expectation value) of the symmetric 2D von Roos kinetic energy
operator on a box `[a_1, b_1] \times [a_2, b_2]` away from the origin. -/
theorem vonRoosCanKinetic2D_nonneg {M : ℝ → ℝ} {ψ : ℝ × ℝ → ℂ}
    {ℏ a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (h0 : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, (x, y) ≠ (0, 0))
    (hM : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ContDiffAt ℝ 2 M (Real.sqrt (x ^ 2 + y ^ 2)))
    (hM_pos : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, 0 < M (Real.sqrt (x ^ 2 + y ^ 2)))
    (hψ : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ContDiffAt ℝ 2 ψ (x, y))
    (hψ_x : ∀ y ∈ Icc a₂ b₂, ψ (a₁, y) = 0 ∧ ψ (b₁, y) = 0)
    (hψ_y : ∀ x ∈ Icc a₁ b₁, ψ (x, a₂) = 0 ∧ ψ (x, b₂) = 0) :
    0 ≤ (∫ x in a₁..b₁, ∫ y in a₂..b₂,
      star (ψ (x, y)) * vonRoosCanKinetic2D M ℏ ψ x y).re ∧
    (∫ x in a₁..b₁, ∫ y in a₂..b₂,
      star (ψ (x, y)) * vonRoosCanKinetic2D M ℏ ψ x y).im = 0 := by
  have hm_cd := contDiffAt_radialCart h0 hM
  have hψ_cd : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 ψ p := fun p hp ↦ hψ p.1 hp.1 p.2 hp.2
  obtain ⟨hTxψ, hTyψ⟩ := continuousOn_star_mul_vonRoos2D ℏ h0 hM hM_pos hψ hψ
  have h_eq : (fun x ↦ ∫ y in a₂..b₂, star (ψ (x, y)) * vonRoosCanKinetic2D M ℏ ψ x y) =
      fun x ↦ ∫ y in a₂..b₂, (star (ψ (x, y)) * vonRoosTx (radialCart M) ℏ ψ x y +
        star (ψ (x, y)) * vonRoosTy (radialCart M) ℏ ψ x y) := funext fun x ↦
    intervalIntegral.integral_congr fun y _ ↦ by rw [vonRoosCanKinetic2D_eq_tx_ty, mul_add]
  have hIx_int : IntervalIntegrable
      (fun y ↦ ∫ x in a₁..b₁, star (ψ (x, y)) * vonRoosTx (radialCart M) ℏ ψ x y) volume a₂ b₂ := by
    have h := (box_integrableOn hTxψ).integral_prod_right
    simp_rw [← intervalIntegral.integral_of_le ha₁] at h
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha₂).mpr h
  have hIy_int := box_intervalIntegrable_left ha₁ ha₂ hTyψ
  have hIx_nn : ∀ y ∈ Icc a₂ b₂,
      0 ≤ (∫ x in a₁..b₁, star (ψ (x, y)) * vonRoosTx (radialCart M) ℏ ψ x y).re ∧
        (∫ x in a₁..b₁, star (ψ (x, y)) * vonRoosTx (radialCart M) ℏ ψ x y).im = 0 := fun y hy ↦
    vonRoosCanKinetic1D_nonneg ha₁ (slice_x_contDiffAt hy hm_cd) (fun x hx ↦ hM_pos x hx y hy)
      (slice_x_contDiffAt hy hψ_cd) (hψ_x y hy)
  have hIy_nn : ∀ x ∈ Icc a₁ b₁,
      0 ≤ (∫ y in a₂..b₂, star (ψ (x, y)) * vonRoosTy (radialCart M) ℏ ψ x y).re ∧
        (∫ y in a₂..b₂, star (ψ (x, y)) * vonRoosTy (radialCart M) ℏ ψ x y).im = 0 := fun x hx ↦
    vonRoosCanKinetic1D_nonneg ha₂ (slice_y_contDiffAt hx hm_cd) (fun y hy ↦ hM_pos x hx y hy)
      (slice_y_contDiffAt hx hψ_cd) (hψ_y x hx)
  have hS := box_split_swap ha₁ ha₂ hTxψ hTyψ
  have hre1 := Complex.reCLM.intervalIntegral_comp_comm hIx_int
  have hre2 := Complex.reCLM.intervalIntegral_comp_comm hIy_int
  have him1 := Complex.imCLM.intervalIntegral_comp_comm hIx_int
  have him2 := Complex.imCLM.intervalIntegral_comp_comm hIy_int
  simp only [Complex.reCLM_apply] at hre1 hre2
  simp only [Complex.imCLM_apply] at him1 him2
  rw [h_eq, hS]; dsimp only; rw [Complex.add_re, Complex.add_im]
  refine ⟨add_nonneg ?_ ?_, ?_⟩
  · rw [← hre1]; exact intervalIntegral.integral_nonneg ha₂ fun y hy ↦ (hIx_nn y hy).1
  · rw [← hre2]; exact intervalIntegral.integral_nonneg ha₁ fun x hx ↦ (hIy_nn x hx).1
  · rw [← him1, ← him2,
      intervalIntegral.integral_congr (fun y hy ↦ (hIx_nn y (Set.uIcc_of_le ha₂ ▸ hy)).2),
      intervalIntegral.integral_congr (fun x hx ↦ (hIy_nn x (Set.uIcc_of_le ha₁ ▸ hx)).2)]
    simp

end KineticOrderingAndHermiticity

section CylindricalSeparation3D

/-- Smoothness of `pdmMass m_0 \omega \hbar a` at every positive radius `\rho > 0`. -/
theorem contDiffAt_pdmMass (m₀ ω ℏ a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (pdmMass m₀ ω ℏ a) ρ := by
  have hev : pdmMass m₀ ω ℏ a =ᶠ[𝓝 ρ]
      (fun t : ℝ ↦ m₀ * (lambda0 m₀ ω ℏ) ^ (2 * a) * t ^ (2 * a)) := by
    filter_upwards [eventually_gt_nhds hρ] with t ht; exact pdmMass_eq_rpow_of_pos a ht
  exact ContDiffAt.congr_of_eventuallyEq
    (contDiffAt_const.mul (ContDiffAt.rpow contDiffAt_id contDiffAt_const hρ.ne')) hev

/-- Separated 3D wavefunction `\psi(x, y, z) = P(\rho) \Phi(x, y) Z(z)` on `\mathbb{R}^3`. -/
noncomputable def cylindricalSeparated3D (P : ℝ → ℝ) (Φ_cart : ℝ × ℝ → ℂ) (Z : ℝ → ℂ)
    (p : ℝ × ℝ × ℝ) : ℂ :=
  (P (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2)) : ℂ) * Φ_cart (p.1, p.2.1) * Z p.2.2

/-- Definitional expansion of `cylindricalSeparated3D`. -/
theorem cylindricalSeparated3D_def (P : ℝ → ℝ) (Φ_cart : ℝ × ℝ → ℂ) (Z : ℝ → ℂ)
    (p : ℝ × ℝ × ℝ) :
    cylindricalSeparated3D P Φ_cart Z p =
      (P (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2)) : ℂ) * Φ_cart (p.1, p.2.1) * Z p.2.2 := by rfl

/-- Pointwise evaluation of `cylindricalSeparated3D`. -/
@[simp]
theorem cylindricalSeparated3D_apply (P : ℝ → ℝ) (Φ_cart : ℝ × ℝ → ℂ) (Z : ℝ → ℂ) (x y z : ℝ) :
    cylindricalSeparated3D P Φ_cart Z (x, y, z) =
      (P (Real.sqrt (x ^ 2 + y ^ 2)) : ℂ) * Φ_cart (x, y) * Z z := by rfl

/-- Evaluation of `cylindricalSeparated3D` at cylindrical coordinates `(\rho \cos\theta,
\rho \sin\theta, z)` for `\rho > 0`. -/
theorem cylindricalSeparated3D_polar {P : ℝ → ℝ} {Φ_cart : ℝ × ℝ → ℂ} {Φ : ℝ → ℂ}
    {Z : ℝ → ℂ} {ρ θ z : ℝ} (hρ : 0 < ρ)
    (hΦ : Φ_cart (ρ * Real.cos θ, ρ * Real.sin θ) = Φ θ) :
    cylindricalSeparated3D P Φ_cart Z (ρ * Real.cos θ, ρ * Real.sin θ, z) =
      (P ρ : ℂ) * Φ θ * Z z := by
  have hsq : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
    linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [cylindricalSeparated3D_apply, hsq, Real.sqrt_sq hρ.le, hΦ]

/-- Transverse cylindrical Hamiltonian `H_{\rho,\varphi} \Psi(\rho, \varphi)` in `\label{scheq-05}`
and `\label{scheq-05-01}`. -/
noncomputable def transverseCylHamiltonian (M : ℝ → ℝ) (ω ℏ : ℝ)
    (Ψ : ℝ → ℝ → ℂ) (ρ θ : ℝ) : ℂ :=
  -((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
    (deriv (fun r ↦ deriv (fun s ↦ Ψ s θ) r) ρ +
      ((1 / ρ - deriv M ρ / M ρ : ℝ) : ℂ) * deriv (fun r ↦ Ψ r θ) ρ +
      ((-(1 / 4 : ℝ) * (deriv (deriv M) ρ / M ρ) +
        (7 / 16 : ℝ) * (deriv M ρ / M ρ) ^ 2 -
        (1 / 4 : ℝ) * (1 / ρ) * (deriv M ρ / M ρ) : ℝ) : ℂ) * Ψ ρ θ +
      ((1 / ρ ^ 2 : ℝ) : ℂ) * deriv (fun η ↦ deriv (fun ξ ↦ Ψ ρ ξ) η) θ) +
    ((M ρ * ω ^ 2 / 2 * ρ ^ 2 : ℝ) : ℂ) * Ψ ρ θ

/-- Definitional expansion of `transverseCylHamiltonian`. -/
theorem transverseCylHamiltonian_def (M : ℝ → ℝ) (ω ℏ : ℝ) (Ψ : ℝ → ℝ → ℂ) (ρ θ : ℝ) :
    transverseCylHamiltonian M ω ℏ Ψ ρ θ =
      -((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
        (deriv (fun r ↦ deriv (fun s ↦ Ψ s θ) r) ρ +
          ((1 / ρ - deriv M ρ / M ρ : ℝ) : ℂ) * deriv (fun r ↦ Ψ r θ) ρ +
          ((-(1 / 4 : ℝ) * (deriv (deriv M) ρ / M ρ) +
            (7 / 16 : ℝ) * (deriv M ρ / M ρ) ^ 2 -
            (1 / 4 : ℝ) * (1 / ρ) * (deriv M ρ / M ρ) : ℝ) : ℂ) * Ψ ρ θ +
          ((1 / ρ ^ 2 : ℝ) : ℂ) * deriv (fun η ↦ deriv (fun ξ ↦ Ψ ρ ξ) η) θ) +
        ((M ρ * ω ^ 2 / 2 * ρ ^ 2 : ℝ) : ℂ) * Ψ ρ θ := by rfl

/-- Action of `transverseCylHamiltonian` on a separated product `\Psi(\rho, \varphi) =
P(\rho)\Phi(\varphi)`. -/
theorem transverseCylHamiltonian_product (M : ℝ → ℝ) (ω ℏ : ℝ)
    {P : ℝ → ℝ} (Φ : ℝ → ℂ) {ρ θ : ℝ} (hP : ContDiffAt ℝ 2 P ρ) :
    transverseCylHamiltonian M ω ℏ (fun r η ↦ (P r : ℂ) * Φ η) ρ θ =
      -((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
        (((deriv (deriv P) ρ : ℝ) : ℂ) * Φ θ +
          ((1 / ρ - deriv M ρ / M ρ : ℝ) : ℂ) * (((deriv P ρ : ℝ) : ℂ) * Φ θ) +
          ((-(1 / 4 : ℝ) * (deriv (deriv M) ρ / M ρ) +
            (7 / 16 : ℝ) * (deriv M ρ / M ρ) ^ 2 -
            (1 / 4 : ℝ) * (1 / ρ) * (deriv M ρ / M ρ) : ℝ) : ℂ) * ((P ρ : ℂ) * Φ θ) +
          ((1 / ρ ^ 2 : ℝ) : ℂ) * ((P ρ : ℂ) * deriv (deriv Φ) θ)) +
        ((M ρ * ω ^ 2 / 2 * ρ ^ 2 : ℝ) : ℂ) * ((P ρ : ℂ) * Φ θ) := by
  have hP1 : deriv (fun r ↦ (P r : ℂ) * Φ θ) ρ = ((deriv P ρ : ℝ) : ℂ) * Φ θ :=
    (((hP.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp).mul_const (Φ θ)).deriv
  have hP2 : deriv (fun r ↦ deriv (fun s ↦ (P s : ℂ) * Φ θ) r) ρ =
      ((deriv (deriv P) ρ : ℝ) : ℂ) * Φ θ := by
    have hev : (fun r ↦ deriv (fun s ↦ (P s : ℂ) * Φ θ) r) =ᶠ[𝓝 ρ]
        (fun r ↦ ((deriv P r : ℝ) : ℂ) * Φ θ) := by
      filter_upwards [hP.eventually (by norm_num)] with r hr
      exact (((hr.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp).mul_const (Φ θ)).deriv
    rw [hev.deriv_eq]
    exact (((contDiffAt_deriv_of_two hP).differentiableAt
      one_ne_zero).hasDerivAt.ofReal_comp.mul_const (Φ θ)).deriv
  have hΦ2 : deriv (fun η ↦ deriv (fun ξ ↦ (P ρ : ℂ) * Φ ξ) η) θ =
      (P ρ : ℂ) * deriv (deriv Φ) θ := by simp_rw [deriv_const_mul_field]
  rw [transverseCylHamiltonian_def, hP1, hP2, hΦ2]

/-- Full 3D cylindrical reduction of `vonRoosCanHamiltonian3D` on a separated product
`cylindricalSeparated3D P \Phi_{cart} Z`. -/
theorem vonRoosCanHamiltonian3D_cylindrical_product {m₀ ω ℏ a : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ)
    {P : ℝ → ℝ} {Φ_cart : ℝ × ℝ → ℂ} {Φ : ℝ → ℂ} (Z : ℝ → ℂ) {ρ θ z : ℝ}
    (hρ : 0 < ρ) (hP : ContDiffAt ℝ 2 P ρ)
    (hΦ_cart : ContDiffAt ℝ 2 Φ_cart (ρ * Real.cos θ, ρ * Real.sin θ))
    (hΦ_eq : ∀ᶠ q in 𝓝 (ρ, θ), Φ_cart (q.1 * Real.cos q.2, q.1 * Real.sin q.2) = Φ q.2) :
    vonRoosCanHamiltonian3D m₀ ω ℏ a (cylindricalSeparated3D P Φ_cart Z)
        (ρ * Real.cos θ) (ρ * Real.sin θ) z =
      transverseCylHamiltonian (pdmMass m₀ ω ℏ a) ω ℏ (fun r η ↦ (P r : ℂ) * Φ η) ρ θ * Z z -
        ((ℏ : ℂ) ^ 2 / (2 * (m₀ : ℂ))) * ((P ρ : ℂ) * Φ θ * deriv (deriv Z) z) := by
  let x := ρ * Real.cos θ
  let y := ρ * Real.sin θ
  have h_kin2 := vonRoosCanKinetic2D_cartesian_product (M := pdmMass m₀ ω ℏ a) (ℏ := ℏ)
    (Φ := fun η ↦ Φ η * Z z) hρ (contDiffAt_pdmMass m₀ ω ℏ a hρ 2)
    (pdmMass_pos hm₀ hω hℏ a hρ.ne') hP (hΦ_cart.mul contDiffAt_const)
    (by filter_upwards [hΦ_eq] with q hq; rw [hq])
  have hΦ_at : Φ_cart (x, y) = Φ θ := mem_of_mem_nhds hΦ_eq
  have h_slice_xy :
      (fun p : ℝ × ℝ ↦ cylindricalSeparated3D P Φ_cart Z (p.1, p.2, z)) =
        fun q : ℝ × ℝ ↦ (P (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) : ℂ) * (Φ_cart q * Z z) :=
    funext fun q ↦ by simp only [cylindricalSeparated3D_apply]; ring
  have h_deriv_z :
      momCanZ ℏ (fun p ↦ momCanZ ℏ (cylindricalSeparated3D P Φ_cart Z) p.1 p.2.1 p.2.2) x y z =
        -((ℏ : ℂ) ^ 2) * ((P ρ : ℂ) * Φ θ * deriv (deriv Z) z) := by
    have h1 : ∀ t : ℝ, momCanZ ℏ (cylindricalSeparated3D P Φ_cart Z) x y t =
        -(Complex.I * (ℏ : ℂ)) * (((P ρ : ℂ) * Φ θ) * deriv Z t) := fun t ↦ by
      rw [momCanZ_def, partialZ_def]
      have hsq : x ^ 2 + y ^ 2 = ρ ^ 2 := by
        dsimp [x, y]; linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ
      have hfun : (fun s : ℝ ↦ cylindricalSeparated3D P Φ_cart Z (x, y, s)) =
          fun s : ℝ ↦ ((P ρ : ℂ) * Φ θ) * Z s :=
        funext fun s ↦ by rw [cylindricalSeparated3D_apply, hsq, Real.sqrt_sq hρ.le, hΦ_at]
      rw [hfun, deriv_const_mul_field]
    rw [momCanZ_def, partialZ_def]; simp_rw [h1, deriv_const_mul_field]
    have hi2 : -(Complex.I * (ℏ : ℂ)) * -(Complex.I * (ℏ : ℂ)) = -((ℏ : ℂ) ^ 2) := by
      calc -(Complex.I * (ℏ : ℂ)) * -(Complex.I * (ℏ : ℂ))
          = (Complex.I ^ 2) * (ℏ : ℂ) ^ 2 := by ring
        _ = -((ℏ : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
    linear_combination (((P ρ : ℂ) * Φ θ) * deriv (deriv Z) z) * hi2
  have h_pot : (pdmPotential m₀ ω ℏ a x y : ℂ) * cylindricalSeparated3D P Φ_cart Z (x, y, z) =
      ((pdmMass m₀ ω ℏ a ρ * ω ^ 2 / 2 * ρ ^ 2 : ℝ) : ℂ) * ((P ρ : ℂ) * Φ θ) * Z z := by
    rw [pdmPotential_polar, abs_of_pos hρ, effectiveRadialPotential_def,
      cylindricalSeparated3D_polar hρ hΦ_at]
    push_cast; ring
  have hΦ2_z : deriv (fun η ↦ deriv (fun ξ ↦ Φ ξ * Z z) η) θ = deriv (deriv Φ) θ * Z z := by
    simp_rw [deriv_mul_const_field]
  rw [vonRoosCanHamiltonian3D_def, vonRoosCanKinetic3D_def, h_slice_xy, h_kin2, h_deriv_z, h_pot,
    transverseCylHamiltonian_product (pdmMass m₀ ω ℏ a) ω ℏ Φ hP, hΦ2_z]
  ring

/-- Transverse and axial separation (`\label{scheq-05-01}` and `\label{scheq-05-02}`): if
`\Psi(\rho, \varphi) = P(\rho)\Phi(\varphi)` satisfies `H_{\rho,\varphi}\Psi = E_{\rho,\varphi}\Psi`
and `Z(z)` satisfies `-(\hbar^2 / 2m_0) Z''(z) = E_z Z(z)`, then `\psi = \Psi Z` solves the full 3D
von Roos Schrödinger equation with total energy `E_{\rho,\varphi} + E_z`. -/
theorem separation_transverse_axial {m₀ ω ℏ a E_trans E_z : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ)
    {P : ℝ → ℝ} {Φ_cart : ℝ × ℝ → ℂ} {Φ : ℝ → ℂ} {Z : ℝ → ℂ} {ρ θ z : ℝ}
    (hρ : 0 < ρ) (hP : ContDiffAt ℝ 2 P ρ)
    (hΦ_cart : ContDiffAt ℝ 2 Φ_cart (ρ * Real.cos θ, ρ * Real.sin θ))
    (hΦ_eq : ∀ᶠ q in 𝓝 (ρ, θ), Φ_cart (q.1 * Real.cos q.2, q.1 * Real.sin q.2) = Φ q.2)
    (h_trans : transverseCylHamiltonian (pdmMass m₀ ω ℏ a) ω ℏ
      (fun r η ↦ (P r : ℂ) * Φ η) ρ θ = (E_trans : ℂ) * ((P ρ : ℂ) * Φ θ))
    (h_axial : -((ℏ : ℂ) ^ 2 / (2 * (m₀ : ℂ))) * deriv (deriv Z) z = (E_z : ℂ) * Z z) :
    vonRoosCanHamiltonian3D m₀ ω ℏ a (cylindricalSeparated3D P Φ_cart Z)
        (ρ * Real.cos θ) (ρ * Real.sin θ) z =
      ((E_trans + E_z : ℝ) : ℂ) *
        cylindricalSeparated3D P Φ_cart Z (ρ * Real.cos θ, ρ * Real.sin θ, z) := by
  have hΦ_at : Φ_cart (ρ * Real.cos θ, ρ * Real.sin θ) = Φ θ := mem_of_mem_nhds hΦ_eq
  rw [vonRoosCanHamiltonian3D_cylindrical_product hm₀ hω hℏ Z hρ hP hΦ_cart hΦ_eq,
    cylindricalSeparated3D_polar hρ hΦ_at, h_trans]
  have h_ax' : -((ℏ : ℂ) ^ 2 / (2 * (m₀ : ℂ))) * ((P ρ : ℂ) * Φ θ * deriv (deriv Z) z) =
      (E_z : ℂ) * ((P ρ : ℂ) * Φ θ * Z z) := by
    calc -((ℏ : ℂ) ^ 2 / (2 * (m₀ : ℂ))) * ((P ρ : ℂ) * Φ θ * deriv (deriv Z) z)
        = (P ρ : ℂ) * Φ θ * (-((ℏ : ℂ) ^ 2 / (2 * (m₀ : ℂ))) * deriv (deriv Z) z) := by ring
      _ = (P ρ : ℂ) * Φ θ * ((E_z : ℂ) * Z z) := by rw [h_axial]
      _ = (E_z : ℂ) * ((P ρ : ℂ) * Φ θ * Z z) := by ring
  push_cast; linear_combination h_ax'

/-- Radial differential operator in `\label{scheq-rho-01}`. -/
noncomputable def canonicalRadialODE (M : ℝ → ℝ) (ω ℏ E_trans : ℝ) (m : ℤ)
    (P : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ρ ^ 2 * deriv (deriv P) ρ + (ρ - ρ ^ 2 * deriv M ρ / M ρ) * deriv P ρ +
    (7 * ρ ^ 2 / 16 * (deriv M ρ / M ρ) ^ 2 - ρ ^ 2 * deriv (deriv M) ρ / (4 * M ρ) -
      ρ * deriv M ρ / (4 * M ρ) + 2 * ρ ^ 2 * M ρ * E_trans / ℏ ^ 2 - (m : ℝ) ^ 2 -
      M ρ ^ 2 * ω ^ 2 / ℏ ^ 2 * ρ ^ 4) * P ρ

/-- Definitional expansion of `canonicalRadialODE`. -/
theorem canonicalRadialODE_def (M : ℝ → ℝ) (ω ℏ E_trans : ℝ) (m : ℤ) (P : ℝ → ℝ) (ρ : ℝ) :
    canonicalRadialODE M ω ℏ E_trans m P ρ =
      ρ ^ 2 * deriv (deriv P) ρ + (ρ - ρ ^ 2 * deriv M ρ / M ρ) * deriv P ρ +
        (7 * ρ ^ 2 / 16 * (deriv M ρ / M ρ) ^ 2 - ρ ^ 2 * deriv (deriv M) ρ / (4 * M ρ) -
          ρ * deriv M ρ / (4 * M ρ) + 2 * ρ ^ 2 * M ρ * E_trans / ℏ ^ 2 - (m : ℝ) ^ 2 -
          M ρ ^ 2 * ω ^ 2 / ℏ ^ 2 * ρ ^ 4) * P ρ := by rfl

/-- Radial and angular separation. -/
theorem separation_radial_angular {M : ℝ → ℝ} {ω ℏ E_trans : ℝ} {m : ℤ}
    {P : ℝ → ℝ} {Φ : ℝ → ℂ} {ρ θ : ℝ}
    (hρ : ρ ≠ 0) (hM : M ρ ≠ 0) (hℏ : ℏ ≠ 0) (hP : ContDiffAt ℝ 2 P ρ)
    (h_rad : canonicalRadialODE M ω ℏ E_trans m P ρ = 0)
    (h_ang : -deriv (deriv Φ) θ = ((m : ℂ) ^ 2) * Φ θ) :
    ((canonicalRadialODE M ω ℏ E_trans 0 P ρ : ℝ) : ℂ) * Φ θ +
        (P ρ : ℂ) * deriv (deriv Φ) θ = 0 ∧
      transverseCylHamiltonian M ω ℏ (fun r η ↦ (P r : ℂ) * Φ η) ρ θ =
        (E_trans : ℂ) * ((P ρ : ℂ) * Φ θ) := by
  have h_ang' : deriv (deriv Φ) θ = -(((m : ℂ) ^ 2) * Φ θ) := neg_eq_iff_eq_neg.mp h_ang
  have h_cleared : ((canonicalRadialODE M ω ℏ E_trans 0 P ρ : ℝ) : ℂ) * Φ θ +
      (P ρ : ℂ) * deriv (deriv Φ) θ = 0 := by
    rw [h_ang']
    have h_rad_c : ((canonicalRadialODE M ω ℏ E_trans m P ρ : ℝ) : ℂ) * Φ θ = 0 := by
      rw [h_rad, Complex.ofReal_zero, zero_mul]
    rw [← h_rad_c, canonicalRadialODE_def, canonicalRadialODE_def]; push_cast; ring
  refine ⟨h_cleared, ?_⟩
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hMc : (M ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have h_alg : transverseCylHamiltonian M ω ℏ (fun r η ↦ (P r : ℂ) * Φ η) ρ θ -
      (E_trans : ℂ) * ((P ρ : ℂ) * Φ θ) =
      -((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ) * (ρ : ℂ) ^ 2)) *
        (((canonicalRadialODE M ω ℏ E_trans 0 P ρ : ℝ) : ℂ) * Φ θ +
          (P ρ : ℂ) * deriv (deriv Φ) θ) := by
    rw [transverseCylHamiltonian_product M ω ℏ Φ hP, canonicalRadialODE_def]
    push_cast; field_simp [hρc, hMc, hℏc]; ring
  exact sub_eq_zero.mp (by rw [h_alg, h_cleared, mul_zero])

/-- Converse radial separation (`\label{scheq-05-03}` and `\label{scheq-phi-01}` imply
`\label{scheq-rho-01}` whenever `\Phi(\varphi) \ne 0`). -/
theorem radial_ode_of_separation {M : ℝ → ℝ} {ω ℏ E_trans : ℝ} {m : ℤ}
    {P : ℝ → ℝ} {Φ : ℝ → ℂ} {ρ θ : ℝ} (hΦ : Φ θ ≠ 0)
    (h_cleared : ((canonicalRadialODE M ω ℏ E_trans 0 P ρ : ℝ) : ℂ) * Φ θ +
      (P ρ : ℂ) * deriv (deriv Φ) θ = 0)
    (h_ang : -deriv (deriv Φ) θ = ((m : ℂ) ^ 2) * Φ θ) :
    canonicalRadialODE M ω ℏ E_trans m P ρ = 0 := by
  have h_ang' : deriv (deriv Φ) θ = -(((m : ℂ) ^ 2) * Φ θ) := neg_eq_iff_eq_neg.mp h_ang
  rw [h_ang'] at h_cleared
  have h_fac : ((canonicalRadialODE M ω ℏ E_trans m P ρ : ℝ) : ℂ) * Φ θ = 0 := by
    rw [← h_cleared, canonicalRadialODE_def, canonicalRadialODE_def]; push_cast; ring
  exact Complex.ofReal_inj.mp (mul_eq_zero.mp h_fac |>.resolve_right hΦ)

end CylindricalSeparation3D

section AxialAndAngularSolutions

private noncomputable def planeWave (k t : ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (Complex.I * ((k * t : ℝ) : ℂ))

private lemma planeWave_contDiff (k : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (planeWave k) :=
  contDiff_const.mul
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))).cexp

private lemma hasDerivAt_planeWave (k t : ℝ) :
    HasDerivAt (planeWave k) (Complex.I * (k : ℂ) * planeWave k t) t := by
  have h_lin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((k * s : ℝ) : ℂ)) (Complex.I * (k : ℂ)) t := by
    simpa [mul_assoc] using (((hasDerivAt_id' t).const_mul k).ofReal_comp).const_mul Complex.I
  refine ((h_lin.cexp).const_mul ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)).congr_deriv ?_
  dsimp [planeWave]; ring

private lemma planeWave_second_deriv (k t : ℝ) :
    deriv (deriv (planeWave k)) t = -((k : ℂ) ^ 2) * planeWave k t := by
  have h1 : deriv (planeWave k) = fun s : ℝ ↦ Complex.I * (k : ℂ) * planeWave k s :=
    funext fun s ↦ (hasDerivAt_planeWave k s).deriv
  rw [h1, ((hasDerivAt_planeWave k t).const_mul (Complex.I * (k : ℂ))).deriv]
  calc (Complex.I * (k : ℂ)) * (Complex.I * (k : ℂ) * planeWave k t)
      = (Complex.I ^ 2) * (k : ℂ) ^ 2 * planeWave k t := by ring
    _ = -((k : ℂ) ^ 2) * planeWave k t := by rw [Complex.I_sq]; ring

/-- Smoothness (`C^\infty`) of the axial plane-wave eigenfunction `axialWavefn \kappa_z`. -/
theorem axialWavefn_contDiff (κ_z : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (axialWavefn κ_z) := by
  rw [funext (axialWavefn_def κ_z)]; exact planeWave_contDiff κ_z n

/-- First derivative of `axialWavefn \kappa_z`. -/
theorem hasDerivAt_axialWavefn (κ_z z : ℝ) :
    HasDerivAt (axialWavefn κ_z) (Complex.I * (κ_z : ℂ) * axialWavefn κ_z z) z := by
  rw [axialWavefn_def]
  exact (hasDerivAt_planeWave κ_z z).congr_of_eventuallyEq
    (Eventually.of_forall (axialWavefn_def κ_z))

/-- Axial plane-wave differential equation:
`-(\hbar^2 / 2m_0) Z_{\kappa_z}''(z) = E_z Z_{\kappa_z}(z)`. -/
theorem axialWavefn_ode (m₀ ℏ κ_z z : ℝ) :
    -((ℏ : ℂ) ^ 2 / (2 * (m₀ : ℂ))) * deriv (deriv (axialWavefn κ_z)) z =
      (axialEnergy m₀ ℏ κ_z : ℂ) * axialWavefn κ_z z := by
  have h_eq : axialWavefn κ_z = planeWave κ_z := funext (axialWavefn_def κ_z)
  rw [h_eq, planeWave_second_deriv, axialEnergy_def]; dsimp [planeWave]; push_cast; ring

/-- Smoothness (`C^\infty`) of `canonicalAngularWavefn m`. -/
theorem canonicalAngularWavefn_contDiff (m : ℤ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (canonicalAngularWavefn m) := by
  rw [funext (canonicalAngularWavefn_def m)]; exact planeWave_contDiff (m : ℝ) n

/-- First derivative of `canonicalAngularWavefn m`. -/
theorem hasDerivAt_canonicalAngularWavefn (m : ℤ) (θ : ℝ) :
    HasDerivAt (canonicalAngularWavefn m) (Complex.I * (m : ℂ) * canonicalAngularWavefn m θ) θ := by
  rw [canonicalAngularWavefn_def]
  exact (hasDerivAt_planeWave (m : ℝ) θ).congr_of_eventuallyEq
    (Eventually.of_forall (canonicalAngularWavefn_def m))

/-- Canonical angular eigenvalue ODE:
`-\Phi_m''(\varphi) = m^2 \Phi_m(\varphi)`. -/
theorem canonicalAngularWavefn_ode (m : ℤ) (θ : ℝ) :
    -deriv (deriv (canonicalAngularWavefn m)) θ = ((m : ℂ) ^ 2) * canonicalAngularWavefn m θ := by
  have h_eq : canonicalAngularWavefn m = planeWave (m : ℝ) := funext (canonicalAngularWavefn_def m)
  rw [h_eq, planeWave_second_deriv]; dsimp [planeWave]; push_cast; ring

/-- `2\pi`-periodicity of `canonicalAngularWavefn m`: `\Phi_m(\varphi + 2\pi) = \Phi_m(\varphi)`. -/
@[simp]
theorem canonicalAngularWavefn_add_two_pi (m : ℤ) (θ : ℝ) :
    canonicalAngularWavefn m (θ + 2 * Real.pi) = canonicalAngularWavefn m θ := by
  rw [canonicalAngularWavefn_def, canonicalAngularWavefn_def]
  have hexp : Complex.I * (((m : ℝ) * (θ + 2 * Real.pi) : ℝ) : ℂ) =
      Complex.I * (((m : ℝ) * θ : ℝ) : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `Function.Periodic` statement for `canonicalAngularWavefn m` with period `2\pi`. -/
theorem canonicalAngularWavefn_periodic (m : ℤ) :
    Function.Periodic (canonicalAngularWavefn m) (2 * Real.pi) :=
  fun θ ↦ canonicalAngularWavefn_add_two_pi m θ

private lemma canonicalAngularWavefn_conj_mul (m m' : ℤ) (θ : ℝ) :
    star (canonicalAngularWavefn m θ) * canonicalAngularWavefn m' θ =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (((m' - m : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
  rw [canonicalAngularWavefn_def, canonicalAngularWavefn_def, Complex.star_def, map_mul,
    Complex.conj_ofReal, ← Complex.exp_conj]
  have hnorm : ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  have hexp : Complex.exp ((starRingEnd ℂ) (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ))) *
      Complex.exp (Complex.I * (((m' : ℝ) * θ : ℝ) : ℂ)) =
      Complex.exp (((m' - m : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  calc ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp ((starRingEnd ℂ) (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ))) *
        (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((m' : ℝ) * θ : ℝ) : ℂ)))
      = (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
          (Complex.exp ((starRingEnd ℂ) (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (((m' : ℝ) * θ : ℝ) : ℂ))) := by ring
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          Complex.exp (((m' - m : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by rw [hnorm, hexp]

/-- Exact `L^2([0, 2\pi])` orthonormality of `canonicalAngularWavefn`. -/
theorem integral_canonicalAngularWavefn_mul (m m' : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      star (canonicalAngularWavefn m θ) * canonicalAngularWavefn m' θ =
        if m = m' then 1 else 0 := by
  simp_rw [canonicalAngularWavefn_conj_mul, intervalIntegral.integral_const_mul]
  split_ifs with h
  · subst h
    simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_zero, Complex.real_smul, mul_one]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast; field_simp [hpi]
  · set k : ℤ := m' - m
    have hk : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h))
    let F : ℝ → ℂ := fun θ ↦ (1 / ((k : ℂ) * Complex.I)) *
      Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ))
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ))) θ := fun θ _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * Complex.I * (t : ℂ))
          ((k : ℂ) * Complex.I) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((k : ℂ) * Complex.I)
      refine (hlin.cexp.const_mul (1 / ((k : ℂ) * Complex.I))).congr_deriv ?_
      field_simp [hk]
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)))
        volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    have h2pi : F (2 * Real.pi) = F 0 := by
      dsimp [F]; rw [show (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]; simp
    rw [h2pi, sub_self, mul_zero]

/-- Exact `L^2((-\pi, \pi))` orthonormality of `canonicalAngularWavefn` on `(-Real.pi)..Real.pi`
for direct compatibility with `polarCoord.target = Ioi 0 \times^s Ioo (-\pi) \pi`. -/
theorem integral_canonicalAngularWavefn_mul_Ioo (m m' : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi,
      star (canonicalAngularWavefn m θ) * canonicalAngularWavefn m' θ =
        if m = m' then 1 else 0 := by
  have hper : Function.Periodic
      (fun θ : ℝ ↦ star (canonicalAngularWavefn m θ) * canonicalAngularWavefn m' θ)
      (2 * Real.pi) := fun θ ↦ by
    dsimp only; rw [canonicalAngularWavefn_add_two_pi, canonicalAngularWavefn_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  rw [hshift, integral_canonicalAngularWavefn_mul]

/-- Exact set-integral `L^2(Ioo (-\pi) \pi)` orthonormality of `canonicalAngularWavefn`. -/
theorem setIntegral_canonicalAngularWavefn_mul_Ioo (m m' : ℤ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      star (canonicalAngularWavefn m θ) * canonicalAngularWavefn m' θ =
        if m = m' then 1 else 0 := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  exact integral_canonicalAngularWavefn_mul_Ioo m m'

end AxialAndAngularSolutions

end Papers.arxiv_2605_08986
