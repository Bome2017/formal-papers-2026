module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dynamical symmetries of
   the Calogero-Coulomb model", arXiv:2603.21325 (v2), https://arxiv.org/abs/2603.21325, DOI:
   https://doi.org/10.1016/j.nuclphysb.2026.117522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21325.WaveFunctions
public import Papers.arxiv_2603_21325.CoulombReduction

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conformal `so(1,2)` Representation and Ladder Actions on Calogero--Coulomb Wave Functions

Stationary Schrödinger equations and Section 5.2 `so(1,2)` conformal representation and ladder
actions of `arXiv:2603.21325v2`.

## Main declarations
- `eulerOp_angHarmFun`, `angHamOp_radFunOf_mul`, `confCasimir_radFunOf_mul`: Radial separation.
- `rescaledRadOp`, `rotConfGen1_eq_rescaled`, `rotConfGen2_eq_rescaled`, `rotConfGen3_eq_rescaled`.
- `laguerreProfileFun`, `rotConfGen1_laguerreProfile_mul`, `rotConfMinus_laguerreProfile_mul`,
  `rotConfPlus_laguerreProfile_mul`, `equidistHam_waveFun`, `coulombHam_waveFun`,
  `rotConfGen1_waveFun`, `rotConfMinus_waveFun`, `rotConfPlus_waveFun_pred`, `confCasimir_waveFun`,
  and bosonic `symWaveFun` / `symWaveFunIndexed` counterparts (`\eqref{Krho}`, `\eqref{Theta-psi}`,
  `\eqref{Hpsik}`, `\eqref{Hpsiksym}`, `\eqref{Thpsiksym}`, `\eqref{K-psi}`--`\eqref{K1'psi}`).
-/

namespace Papers.arxiv_2603_21325
public section
open scoped ContDiff

/-! ### Radial-Angular Commutation and Rescaled Conformal Realization `\eqref{Krho}` -/

/-- Leibniz rule `(r ∂_r)(f * g) = (r ∂_r f) * g + f * (r ∂_r g)` on `RegFun N`. -/
theorem eulerOp_mul {N : ℕ} (f g : RegFun N) :
    eulerOp N (f * g) = eulerOp N f * g + f * eulerOp N g := by
  rw [eulerOp_def, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, pderivOp_mulReg, map_add]
  congr 1 <;> (apply RegFun.ext_mem; intro x _; simp; ring)

/-- Degree-0 Euler homogeneity of `angHarmFun`. -/
theorem eulerOp_angHarmFun (N : ℕ) (g : ℝ) (m : Fin N → ℕ) :
    eulerOp N (angHarmFun N g m) = 0 := by
  rw [angHarmFun_def, eulerOp_mul, eulerOp_radPowFun,
    eulerOp_calogeroJastrow_mul_deformedHarmonicFun, smul_mul_assoc, mul_smul_comm, ← add_smul]
  push_cast; simp

/-- Degree-0 Euler homogeneity of `symAngHarmFun`. -/
theorem eulerOp_symAngHarmFun (N : ℕ) (g : ℝ) (k : Fin N → ℕ) :
    eulerOp N (symAngHarmFun N g k) = 0 := by
  rw [symAngHarmFun_def, eulerOp_mul, eulerOp_radPowFun,
    eulerOp_calogeroJastrow_mul_symDeformedHarmonicFun, smul_mul_assoc, mul_smul_comm, ← add_smul]
  push_cast; simp

private lemma radFunOf_deriv_spec {F : ℝ → ℂ} (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) :
    ContDiffOn ℝ ∞ (deriv F) (Set.Ioi 0) ∧ ∀ r > 0, HasDerivAt F (deriv F r) r :=
  ⟨hF.deriv_of_isOpen isOpen_Ioi (by simp), fun r hr ↦
    (((hF r hr).contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt⟩

/-- Commutation of `dunklAngMomOp` with multiplication by a smooth radial function. -/
theorem dunklAngMomOp_radFunOf_mul {N : ℕ} (g : ℝ) (i j : Fin N) (F : ℝ → ℂ)
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) (f : RegFun N) :
    dunklAngMomOp g i j (radFunOf N F hF * f) = radFunOf N F hF * dunklAngMomOp g i j f := by
  obtain ⟨hF', hd⟩ := radFunOf_deriv_spec hF
  have hc_mul (k : Fin N) (u : RegFun N) : coordOp k (radFunOf N F hF * u) =
      radFunOf N F hF * coordOp k u := by
    apply RegFun.ext_mem; intro x _; simp; ring
  have hcomm : coordOp i (coordOp j (radInvOp N (radFunOf N (deriv F) hF') * f)) =
      coordOp j (coordOp i (radInvOp N (radFunOf N (deriv F) hF') * f)) := by
    apply RegFun.ext_mem; intro x _; simp; ring
  rw [dunklAngMomOp_def, LinearMap.sub_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, dunklMomOp_def, dunklMomOp_def,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    dunklOp_radFunOf_mul g j F (deriv F) hF hF' hd f,
    dunklOp_radFunOf_mul g i F (deriv F) hF hF' hd f, map_smul, map_smul, map_add, map_add,
    map_smul, map_smul, hc_mul, hc_mul, hcomm, mul_sub, mul_smul_comm, mul_smul_comm]
  simp only [smul_add]; abel

/-- Commutation of `exchangeSumOp` with multiplication by a smooth radial function. -/
theorem exchangeSumOp_radFunOf_mul {N : ℕ} (g : ℝ) (F : ℝ → ℂ)
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) (f : RegFun N) :
    exchangeSumOp N g (radFunOf N F hF * f) = radFunOf N F hF * exchangeSumOp N g f := by
  rw [exchangeSumOp_def, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sum_apply, mul_smul_comm, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ swapOp_radFunOf_mul i j F hF f

/-- Commutation of `angHamOp` with multiplication by a smooth radial function. -/
theorem angHamOp_radFunOf_mul {N : ℕ} (g : ℝ) (F : ℝ → ℂ)
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) (f : RegFun N) :
    angHamOp N g (radFunOf N F hF * f) = radFunOf N F hF * angHamOp N g f := by
  have hL : angMomSqOp N g (radFunOf N F hF * f) = radFunOf N F hF * angMomSqOp N g f := by
    rw [angMomSqOp_def, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, dunklAngMomOp_radFunOf_mul,
      dunklAngMomOp_radFunOf_mul]
  rw [angHamOp_def, LinearMap.add_apply, LinearMap.add_apply, hL, mul_apply_eq_comp,
    mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, one_apply_eq_self, one_apply_eq_self, exchangeSumOp_radFunOf_mul,
    ← mul_smul_comm, ← mul_sub, exchangeSumOp_radFunOf_mul, mul_add]

/-- Commutation of `confCasimir` with multiplication by a smooth radial function. -/
theorem confCasimir_radFunOf_mul {N : ℕ} (g : ℝ) (F : ℝ → ℂ)
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) (f : RegFun N) :
    confCasimir N g (radFunOf N F hF * f) = radFunOf N F hF * confCasimir N g f := by
  have heq : confCasimir N g = angHamOp N g + (((N : ℂ) - 1) * ((N : ℂ) - 3) / 4) • 1 := by
    rw [confCasimir_eq_radSq_momSq_add_euler_shift, angHamOp_eq_radSq_momSq_add_euler]
  rw [heq, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    one_apply_eq_self, one_apply_eq_self, angHamOp_radFunOf_mul, mul_add, mul_smul_comm]

/-- Rescaled radial coordinate `\rho = 2\sqrt{-2E}\, r` (`\eqref{rhoE}`). -/
noncomputable def rescaledRadOp (N : ℕ) (E : ℝ) : Op N := (2 * Real.sqrt (-2 * E) : ℂ) • radOp N
theorem rescaledRadOp_def (N : ℕ) (E : ℝ) :
    rescaledRadOp N E = (2 * Real.sqrt (-2 * E) : ℂ) • radOp N := by rw [rescaledRadOp]

/-- Inverse rescaled radial coordinate `\rho^{-1} = (2\sqrt{-2E})^{-1} r^{-1}`. -/
noncomputable def rescaledRadInvOp (N : ℕ) (E : ℝ) : Op N :=
  ((2 * Real.sqrt (-2 * E))⁻¹ : ℂ) • radInvOp N
theorem rescaledRadInvOp_def (N : ℕ) (E : ℝ) :
    rescaledRadInvOp N E = ((2 * Real.sqrt (-2 * E))⁻¹ : ℂ) • radInvOp N := by rw [rescaledRadInvOp]

/-- Rescaled radial momentum `p_\rho = (2\sqrt{-2E})^{-1} p_r` (`\eqref{Krho}`). -/
noncomputable def rescaledRadMomOp (N : ℕ) (E : ℝ) : Op N :=
  ((2 * Real.sqrt (-2 * E))⁻¹ : ℂ) • radMomOp N
theorem rescaledRadMomOp_def (N : ℕ) (E : ℝ) :
    rescaledRadMomOp N E = ((2 * Real.sqrt (-2 * E))⁻¹ : ℂ) • radMomOp N := by rw [rescaledRadMomOp]

/-- Product identity `\rho \rho^{-1} = 1` for `E < 0`. -/
@[simp] theorem rescaledRadOp_mul_rescaledRadInvOp (N : ℕ) {E : ℝ} (hE : E < 0) :
    rescaledRadOp N E * rescaledRadInvOp N E = 1 := by
  have hc : (2 * Real.sqrt (-2 * E) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne')
  rw [rescaledRadOp_def, rescaledRadInvOp_def, smul_mul_assoc, mul_smul_comm, smul_smul,
    radOp_mul_radInvOp, mul_inv_cancel₀ hc, one_smul]

/-- Canonical commutator `[\rho, p_\rho] = i` for `E < 0`. -/
theorem commOp_rescaledRadOp_rescaledRadMomOp (N : ℕ) {E : ℝ} (hE : E < 0) :
    commOp (rescaledRadOp N E) (rescaledRadMomOp N E) = Complex.I • 1 := by
  have hc : (2 * Real.sqrt (-2 * E) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne')
  rw [rescaledRadOp_def, rescaledRadMomOp_def, commOp_smul_left, commOp_smul_right,
    commOp_radOp_radMomOp, smul_smul, smul_smul, mul_inv_cancel₀ hc, one_mul]

private lemma radOp_mul_radInvSq_confCasimir (N : ℕ) (g : ℝ) :
    radOp N * (radInvOp N * radInvOp N * confCasimir N g) = radInvOp N * confCasimir N g := by
  simp only [← mul_assoc, radOp_mul_radInvOp, one_mul]

private lemma laguerre_ode_kappa_inv_sq {E : ℝ} (hE : E < 0) :
    (Real.sqrt (-2 * E) : ℂ) ≠ 0 ∧ (E : ℂ) = -((Real.sqrt (-2 * E) : ℂ) ^ 2 / 2) :=
  ⟨Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne', by
    exact_mod_cast (by linarith [Real.sq_sqrt (show 0 ≤ -2 * E by linarith)] :
      E = -(Real.sqrt (-2 * E) ^ 2 / 2))⟩

private lemma rescaled_rad_kin_plus_casimir (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) :
    rescaledRadOp N E * (rescaledRadMomOp N E * rescaledRadMomOp N E +
      rescaledRadInvOp N E * rescaledRadInvOp N E * confCasimir N g) =
      ((2 * Real.sqrt (-2 * E))⁻¹ : ℂ) •
        (radOp N * (radMomOp N * radMomOp N) + radInvOp N * confCasimir N g) := by
  have hc : (2 * Real.sqrt (-2 * E) : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (laguerre_ode_kappa_inv_sq hE).1
  simp only [rescaledRadOp_def, rescaledRadMomOp_def, rescaledRadInvOp_def, mul_add, smul_mul_assoc,
    mul_smul_comm, smul_smul, radOp_mul_radInvSq_confCasimir]
  rw [show (2 * Real.sqrt (-2 * E) : ℂ)⁻¹ * (2 * Real.sqrt (-2 * E) : ℂ)⁻¹ *
      (2 * Real.sqrt (-2 * E) : ℂ) = (2 * Real.sqrt (-2 * E) : ℂ)⁻¹ by field_simp, ← smul_add]

/-- Rescaled conformal form `\bar K_1 = \rho(p_\rho^2 + K^2/\rho^2 + 1/4)` (`\eqref{Krho}`). -/
theorem rotConfGen1_eq_rescaled (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) :
    rotConfGen1 N g E = rescaledRadOp N E * (rescaledRadMomOp N E * rescaledRadMomOp N E +
      rescaledRadInvOp N E * rescaledRadInvOp N E * confCasimir N g + (1 / 4 : ℂ) • 1) := by
  obtain ⟨hκ_ne, hE_eq⟩ := laguerre_ode_kappa_inv_sq hE
  have h1 : rotConfGen1 N g E = ((Real.sqrt (-2 * E))⁻¹ : ℂ) • equidistHam N g E := by
    rw [equidistHam_eq_sqrt_mul_rotConfGen1 N g hE, smul_smul, inv_mul_cancel₀ hκ_ne, one_smul]
  rw [mul_add, rescaled_rad_kin_plus_casimir N g hE, rescaledRadOp_def, smul_mul_assoc,
    mul_smul_comm, mul_one, smul_smul, h1, equidistHam_eq_rad_radMomSq_add_confCasimir,
    smul_sub, smul_add, smul_smul, smul_smul, smul_smul, ← smul_add, hE_eq,
    show (Real.sqrt (-2 * E) : ℂ)⁻¹ * (1 / 2) = (2 * Real.sqrt (-2 * E) : ℂ)⁻¹ by field_simp,
    show (Real.sqrt (-2 * E) : ℂ)⁻¹ * -((Real.sqrt (-2 * E) : ℂ) ^ 2 / 2) =
      -(2 * (Real.sqrt (-2 * E) : ℂ) * (1 / 4)) by field_simp; ring,
    neg_smul, sub_neg_eq_add]

/-- Rescaled conformal form `\bar K_2 = \rho(p_\rho^2 + K^2/\rho^2 - 1/4)` (`\eqref{Krho}`). -/
theorem rotConfGen2_eq_rescaled (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) :
    rotConfGen2 N g E = rescaledRadOp N E * (rescaledRadMomOp N E * rescaledRadMomOp N E +
      rescaledRadInvOp N E * rescaledRadInvOp N E * confCasimir N g - (1 / 4 : ℂ) • 1) := by
  obtain ⟨hκ_ne, hE_eq⟩ := laguerre_ode_kappa_inv_sq hE
  rw [mul_sub, rescaled_rad_kin_plus_casimir N g hE, rescaledRadOp_def, smul_mul_assoc,
    mul_smul_comm, mul_one, smul_smul, rotConfGen2_eq N g hE,
    momSqOp_eq_radMomSq_add_radInvSq_confCasimir]
  simp only [mul_add, mul_smul_comm, mul_one, radOp_mul_radInvSq_confCasimir, smul_add, smul_smul]
  rw [hE_eq,
    show (Real.sqrt (-2 * E) : ℂ)⁻¹ * (1 / 2) = (2 * Real.sqrt (-2 * E) : ℂ)⁻¹ by field_simp,
    show (Real.sqrt (-2 * E) : ℂ)⁻¹ * -((Real.sqrt (-2 * E) : ℂ) ^ 2 / 2) =
      -(2 * (Real.sqrt (-2 * E) : ℂ) * (1 / 4)) by field_simp; ring,
    neg_smul, ← sub_eq_add_neg]

/-- Rescaled conformal form `\bar K_3 = \rho p_\rho` (`\eqref{Krho}`). -/
theorem rotConfGen3_eq_rescaled (N : ℕ) {E : ℝ} (hE : E < 0) :
    rotConfGen3 N = rescaledRadOp N E * rescaledRadMomOp N E := by
  rw [rotConfGen3_def, confGen3_eq_radOp_mul_radMomOp, rescaledRadOp_def, rescaledRadMomOp_def,
    smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero (laguerre_ode_kappa_inv_sq hE).1), one_smul]

/-! ### Laguerre Radial Profiles and `so(1,2)` Generator Actions -/

/-- Radial Laguerre mode profile `r ↦ exp(-κ r) L_k^{(a)}(2κ r)`. -/
noncomputable def laguerreProfileFun (κ a : ℝ) (k : ℕ) (r : ℝ) : ℂ :=
  ((Real.exp (-(κ * r)) * (Polynomial.genLaguerre ℝ a k).eval (2 * κ * r) : ℝ) : ℂ)
theorem laguerreProfileFun_def (κ a : ℝ) (k : ℕ) (r : ℝ) : laguerreProfileFun κ a k r =
    ((Real.exp (-(κ * r)) * (Polynomial.genLaguerre ℝ a k).eval (2 * κ * r) : ℝ) : ℂ) := by
  rw [laguerreProfileFun]

/-- First radial derivative profile of `laguerreProfileFun κ a k`. -/
noncomputable def laguerreProfileDeriv1 (κ a : ℝ) (k : ℕ) (r : ℝ) : ℂ :=
  ((κ * Real.exp (-(κ * r)) * (2 * (Polynomial.genLaguerre ℝ a k).derivative.eval (2 * κ * r) -
    (Polynomial.genLaguerre ℝ a k).eval (2 * κ * r)) : ℝ) : ℂ)
theorem laguerreProfileDeriv1_def (κ a : ℝ) (k : ℕ) (r : ℝ) : laguerreProfileDeriv1 κ a k r =
    ((κ * Real.exp (-(κ * r)) * (2 * (Polynomial.genLaguerre ℝ a k).derivative.eval (2 * κ * r) -
      (Polynomial.genLaguerre ℝ a k).eval (2 * κ * r)) : ℝ) : ℂ) := by
  rw [laguerreProfileDeriv1]

/-- Second radial derivative profile of `laguerreProfileFun κ a k`. -/
noncomputable def laguerreProfileDeriv2 (κ a : ℝ) (k : ℕ) (r : ℝ) : ℂ :=
  ((κ ^ 2 * Real.exp (-(κ * r)) *
    (4 * (Polynomial.genLaguerre ℝ a k).derivative.derivative.eval (2 * κ * r) -
      4 * (Polynomial.genLaguerre ℝ a k).derivative.eval (2 * κ * r) +
      (Polynomial.genLaguerre ℝ a k).eval (2 * κ * r)) : ℝ) : ℂ)
theorem laguerreProfileDeriv2_def (κ a : ℝ) (k : ℕ) (r : ℝ) : laguerreProfileDeriv2 κ a k r =
    ((κ ^ 2 * Real.exp (-(κ * r)) *
      (4 * (Polynomial.genLaguerre ℝ a k).derivative.derivative.eval (2 * κ * r) -
        4 * (Polynomial.genLaguerre ℝ a k).derivative.eval (2 * κ * r) +
        (Polynomial.genLaguerre ℝ a k).eval (2 * κ * r)) : ℝ) : ℂ) := by
  rw [laguerreProfileDeriv2]

private lemma contDiffOn_exp_poly (κ : ℝ) (p : Polynomial ℝ) :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ ((Real.exp (-(κ * r)) * p.eval (2 * κ * r) : ℝ) : ℂ))
      (Set.Ioi 0) := by
  have hp : ContDiff ℝ ∞ (fun r : ℝ ↦ p.eval (2 * κ * r)) := by
    simp_rw [Polynomial.eval_eq_sum_range]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul ((contDiff_const.mul contDiff_id).pow i)
  exact (Complex.ofRealCLM.contDiff.comp ((Real.contDiff_exp.comp
    (contDiff_const.mul contDiff_id).neg).mul hp)).contDiffOn

private lemma hasDerivAt_exp_poly (κ : ℝ) (p : Polynomial ℝ) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((Real.exp (-(κ * t)) * p.eval (2 * κ * t) : ℝ) : ℂ))
      ((κ * Real.exp (-(κ * r)) * (2 * p.derivative.eval (2 * κ * r) -
        p.eval (2 * κ * r)) : ℝ) : ℂ) r := by
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-(κ * t))) (-κ * Real.exp (-(κ * r))) r := by
    simpa [mul_comm] using ((hasDerivAt_id r).const_mul κ).neg.exp
  have hp : HasDerivAt (fun t : ℝ ↦ p.eval (2 * κ * t))
      (p.derivative.eval (2 * κ * r) * (2 * κ)) r :=
    (p.hasDerivAt (2 * κ * r)).comp r (by simpa using (hasDerivAt_id r).const_mul (2 * κ))
  have hreal : HasDerivAt (fun t : ℝ ↦ Real.exp (-(κ * t)) * p.eval (2 * κ * t))
      (κ * Real.exp (-(κ * r)) * (2 * p.derivative.eval (2 * κ * r) - p.eval (2 * κ * r))) r := by
    refine (he.mul hp).congr_deriv ?_; ring
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hreal

/-- Smoothness of `laguerreProfileFun κ a k` on `(0, ∞)`. -/
theorem contDiffOn_laguerreProfileFun (κ a : ℝ) (k : ℕ) :
    ContDiffOn ℝ ∞ (laguerreProfileFun κ a k) (Set.Ioi 0) :=
  (contDiffOn_exp_poly κ (Polynomial.genLaguerre ℝ a k)).congr fun r _ ↦
    (laguerreProfileFun_def κ a k r).symm

/-- Smoothness of `laguerreProfileDeriv1 κ a k` on `(0, ∞)`. -/
theorem contDiffOn_laguerreProfileDeriv1 (κ a : ℝ) (k : ℕ) :
    ContDiffOn ℝ ∞ (laguerreProfileDeriv1 κ a k) (Set.Ioi 0) :=
  (contDiffOn_exp_poly κ (Polynomial.C κ * ((2 : ℝ) • (Polynomial.genLaguerre ℝ a k).derivative -
    Polynomial.genLaguerre ℝ a k))).congr fun r _ ↦ by simp [laguerreProfileDeriv1_def]; ring

/-- Smoothness of `laguerreProfileDeriv2 κ a k` on `(0, ∞)`. -/
theorem contDiffOn_laguerreProfileDeriv2 (κ a : ℝ) (k : ℕ) :
    ContDiffOn ℝ ∞ (laguerreProfileDeriv2 κ a k) (Set.Ioi 0) :=
  (contDiffOn_exp_poly κ (Polynomial.C (κ ^ 2) *
    ((4 : ℝ) • (Polynomial.genLaguerre ℝ a k).derivative.derivative -
      (4 : ℝ) • (Polynomial.genLaguerre ℝ a k).derivative +
      Polynomial.genLaguerre ℝ a k))).congr fun r _ ↦ by simp [laguerreProfileDeriv2_def]; ring

/-- First derivative of `laguerreProfileFun κ a k`. -/
theorem hasDerivAt_laguerreProfileFun (κ a : ℝ) (k : ℕ) (r : ℝ) :
    HasDerivAt (laguerreProfileFun κ a k) (laguerreProfileDeriv1 κ a k r) r :=
  ((hasDerivAt_exp_poly κ (Polynomial.genLaguerre ℝ a k) r).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (laguerreProfileFun_def κ a k t).symm)).congr_deriv
    (laguerreProfileDeriv1_def κ a k r).symm

/-- Second derivative of `laguerreProfileFun κ a k`. -/
theorem hasDerivAt_laguerreProfileDeriv1 (κ a : ℝ) (k : ℕ) (r : ℝ) :
    HasDerivAt (laguerreProfileDeriv1 κ a k) (laguerreProfileDeriv2 κ a k r) r := by
  let p : Polynomial ℝ := Polynomial.C κ *
    ((2 : ℝ) • (Polynomial.genLaguerre ℝ a k).derivative - Polynomial.genLaguerre ℝ a k)
  refine ((hasDerivAt_exp_poly κ p r).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    simp [laguerreProfileDeriv1_def, p]; ring)).congr_deriv ?_
  rw [laguerreProfileDeriv2_def]
  simp only [p, Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_smul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul]
  congr 1; ring

/-- Equivalence between `radialModeFun κ 0 a k N` and `radFunOf N (laguerreProfileFun κ a k)`. -/
theorem radialModeFun_zero_eq_radFunOf (κ a : ℝ) (k N : ℕ) :
    radialModeFun κ 0 a k N =
      radFunOf N (laguerreProfileFun κ a k) (contDiffOn_laguerreProfileFun κ a k) := by
  apply RegFun.ext_mem; intro x hx
  rw [radialModeFun_apply_of_mem _ _ _ _ _ hx, Real.rpow_zero, one_mul,
    radFunOf_apply_of_mem _ _ _ hx, laguerreProfileFun_def]

private lemma rotConfGen2_laguerreProfile_point {N : ℕ} (g : ℝ) {E : ℝ} (hE : E < 0) (β : ℝ)
    (k : ℕ) {Φ : RegFun N} (hπ : momSqOp N g Φ = 0) (heul : eulerOp N Φ = (β : ℂ) • Φ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N) :
    let κ : ℝ := Real.sqrt (-2 * E)
    let a : ℝ := 2 * β + (N : ℝ) - 2
    (rotConfGen2 N g E (radFunOf N (laguerreProfileFun κ a k)
        (contDiffOn_laguerreProfileFun κ a k) * Φ)).extend x =
      ((Real.sqrt (-2 * E))⁻¹ : ℂ) * ((‖x‖ : ℂ) * ((1 / 2 : ℂ) *
        (-(laguerreProfileDeriv2 κ a k ‖x‖ * Φ.extend x + ((‖x‖⁻¹ : ℝ) : ℂ) *
          laguerreProfileDeriv1 κ a k ‖x‖ * ((a : ℂ) + 1) * Φ.extend x)) +
        (E : ℂ) * (laguerreProfileFun κ a k ‖x‖ * Φ.extend x))) := by
  intro κ a
  have hmom := momSqOp_radFunOf_mul g (laguerreProfileFun κ a k) (laguerreProfileDeriv1 κ a k)
    (laguerreProfileDeriv2 κ a k) (contDiffOn_laguerreProfileFun κ a k)
    (contDiffOn_laguerreProfileDeriv1 κ a k) (contDiffOn_laguerreProfileDeriv2 κ a k)
    (fun r _ ↦ hasDerivAt_laguerreProfileFun κ a k r)
    (fun r _ ↦ hasDerivAt_laguerreProfileDeriv1 κ a k r) Φ
  rw [hπ, heul, mul_zero, zero_sub, smul_smul, ← add_smul] at hmom
  rw [rotConfGen2_eq N g hE, LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, hmom]
  simp only [RegFun.extend_smul, radOp_apply_of_mem _ hx, RegFun.extend_add, RegFun.extend_neg,
    RegFun.extend_mul, radInvOp_apply_of_mem _ hx, radFunOf_apply_of_mem N _ _ hx]
  dsimp only [a]; push_cast; ring

private lemma I_smul_rotConfGen3_laguerreProfile_point {N : ℕ} (E : ℝ) (β : ℝ) (k : ℕ)
    {Φ : RegFun N} (heul : eulerOp N Φ = (β : ℂ) • Φ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N) :
    let κ : ℝ := Real.sqrt (-2 * E)
    let a : ℝ := 2 * β + (N : ℝ) - 2
    ((Complex.I • rotConfGen3 N) (radFunOf N (laguerreProfileFun κ a k)
        (contDiffOn_laguerreProfileFun κ a k) * Φ)).extend x =
      ((‖x‖ : ℂ) * laguerreProfileDeriv1 κ a k ‖x‖ +
        (((a : ℂ) + 1) / 2) * laguerreProfileFun κ a k ‖x‖) * Φ.extend x := by
  intro κ a
  have h3 : Complex.I • rotConfGen3 N = eulerOp N + (((N : ℂ) - 1) / 2) • 1 := by
    rw [rotConfGen3_def, confGen3_def, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rw [h3, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    eulerOp_radFunOf_mul (laguerreProfileFun κ a k) (laguerreProfileDeriv1 κ a k)
      (contDiffOn_laguerreProfileFun κ a k) (contDiffOn_laguerreProfileDeriv1 κ a k)
      (fun r _ ↦ hasDerivAt_laguerreProfileFun κ a k r) Φ, heul, mul_smul_comm]
  simp only [RegFun.extend_add, RegFun.extend_mul, RegFun.extend_smul, radOp_apply_of_mem _ hx,
    radFunOf_apply_of_mem N _ _ hx]
  dsimp only [a]; push_cast; ring

/-- Action of `\bar K_1` on `laguerreProfileFun κ (2β + N - 2) k * Φ` (`\eqref{K1psi}`). -/
theorem rotConfGen1_laguerreProfile_mul {N : ℕ} (g : ℝ) {E : ℝ} (hE : E < 0) (β : ℝ) (k : ℕ)
    {Φ : RegFun N} (hπ : momSqOp N g Φ = 0) (heul : eulerOp N Φ = (β : ℂ) • Φ) :
    let κ : ℝ := Real.sqrt (-2 * E)
    let a : ℝ := 2 * β + (N : ℝ) - 2
    rotConfGen1 N g E (radFunOf N (laguerreProfileFun κ a k)
        (contDiffOn_laguerreProfileFun κ a k) * Φ) =
      ((a / 2 + (k : ℝ) + 1 / 2 : ℝ) : ℂ) •
        (radFunOf N (laguerreProfileFun κ a k) (contDiffOn_laguerreProfileFun κ a k) * Φ) := by
  intro κ a
  have hκ_ne : (κ : ℂ) ≠ 0 := (laguerre_ode_kappa_inv_sq hE).1
  have hE_eq : (E : ℂ) = -((κ : ℂ) ^ 2 / 2) := (laguerre_ode_kappa_inv_sq hE).2
  have hmom := momSqOp_radFunOf_mul g (laguerreProfileFun κ a k) (laguerreProfileDeriv1 κ a k)
    (laguerreProfileDeriv2 κ a k) (contDiffOn_laguerreProfileFun κ a k)
    (contDiffOn_laguerreProfileDeriv1 κ a k) (contDiffOn_laguerreProfileDeriv2 κ a k)
    (fun r _ ↦ hasDerivAt_laguerreProfileFun κ a k r)
    (fun r _ ↦ hasDerivAt_laguerreProfileDeriv1 κ a k r) Φ
  rw [hπ, heul, mul_zero, zero_sub, smul_smul, ← add_smul] at hmom
  rw [rotConfGen1_eq N g hE, LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, hmom]
  apply RegFun.ext_mem; intro x hx
  have hr_ne := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1).ne'
  have hode := genLaguerre_K1L_eval a (2 * κ * ‖x‖) k
  rw [genLaguerre_deriv_eval, genLaguerre_second_deriv_eval] at hode
  simp only [RegFun.extend_smul, radOp_apply_of_mem _ hx, RegFun.extend_sub, RegFun.extend_neg,
    RegFun.extend_add, RegFun.extend_mul, radInvOp_apply_of_mem _ hx,
    radFunOf_apply_of_mem N _ _ hx]
  rw [laguerreProfileFun_def, laguerreProfileDeriv1_def, laguerreProfileDeriv2_def]
  change ((Real.sqrt (-2 * E))⁻¹ : ℂ) * _ = _; rw [show Real.sqrt (-2 * E) = κ from rfl, hE_eq]
  have hodeC := congrArg ((↑) : ℝ → ℂ) hode; dsimp only [a] at hodeC ⊢; push_cast at hodeC ⊢
  field_simp [hr_ne, hκ_ne]; linear_combination -(2 : ℂ) * Φ.extend x * hodeC

/-- Lowering action of `\bar K_-` on `laguerreProfileFun κ a k * Φ` for `k ≥ 1`
(`\eqref{K-psi}`, `\eqref{K-L}`). -/
theorem rotConfMinus_laguerreProfile_mul {N : ℕ} (g : ℝ) {E : ℝ} (hE : E < 0) (β : ℝ) {k : ℕ}
    (hk : 1 ≤ k) {Φ : RegFun N} (hπ : momSqOp N g Φ = 0) (heul : eulerOp N Φ = (β : ℂ) • Φ) :
    let κ : ℝ := Real.sqrt (-2 * E)
    let a : ℝ := 2 * β + (N : ℝ) - 2
    rotConfMinus N g E (radFunOf N (laguerreProfileFun κ a k)
        (contDiffOn_laguerreProfileFun κ a k) * Φ) =
      ((a + (k : ℝ) : ℝ) : ℂ) • (radFunOf N (laguerreProfileFun κ a (k - 1))
        (contDiffOn_laguerreProfileFun κ a (k - 1)) * Φ) := by
  intro κ a
  have hκ_ne : (κ : ℂ) ≠ 0 := (laguerre_ode_kappa_inv_sq hE).1
  have hE_eq : (E : ℂ) = -((κ : ℂ) ^ 2 / 2) := (laguerre_ode_kappa_inv_sq hE).2
  apply RegFun.ext_mem; intro x hx
  have hr_ne := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1).ne'
  have hode := genLaguerre_KmL_eval a (2 * κ * ‖x‖) hk
  rw [genLaguerre_deriv_eval, genLaguerre_second_deriv_eval] at hode
  rw [rotConfMinus_def, LinearMap.sub_apply, RegFun.extend_sub,
    rotConfGen2_laguerreProfile_point g hE β k hπ heul hx,
    I_smul_rotConfGen3_laguerreProfile_point E β k heul hx]
  simp only [RegFun.extend_smul, RegFun.extend_mul, radFunOf_apply_of_mem N _ _ hx]
  rw [laguerreProfileFun_def, laguerreProfileFun_def, laguerreProfileDeriv1_def,
    laguerreProfileDeriv2_def]
  change ((Real.sqrt (-2 * E))⁻¹ : ℂ) * _ - _ = _; rw [show Real.sqrt (-2 * E) = κ from rfl, hE_eq]
  have hodeC := congrArg ((↑) : ℝ → ℂ) hode; dsimp only [a] at hodeC ⊢; push_cast at hodeC ⊢
  field_simp [hr_ne, hκ_ne]; linear_combination -(2 : ℂ) * Φ.extend x * hodeC

/-- Lowest-weight annihilation `\bar K_- (laguerreProfileFun κ a 0 * Φ) = 0` (`\eqref{psi0}`). -/
theorem rotConfMinus_laguerreProfile_mul_zero {N : ℕ} (g : ℝ) {E : ℝ} (hE : E < 0) (β : ℝ)
    {Φ : RegFun N} (hπ : momSqOp N g Φ = 0) (heul : eulerOp N Φ = (β : ℂ) • Φ) :
    let κ : ℝ := Real.sqrt (-2 * E)
    let a : ℝ := 2 * β + (N : ℝ) - 2
    rotConfMinus N g E (radFunOf N (laguerreProfileFun κ a 0)
        (contDiffOn_laguerreProfileFun κ a 0) * Φ) = 0 := by
  intro κ a
  have hκ_ne : (κ : ℂ) ≠ 0 := (laguerre_ode_kappa_inv_sq hE).1
  have hE_eq : (E : ℂ) = -((κ : ℂ) ^ 2 / 2) := (laguerre_ode_kappa_inv_sq hE).2
  apply RegFun.ext_mem; intro x hx
  have hr_ne := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1).ne'
  rw [rotConfMinus_def, LinearMap.sub_apply, RegFun.extend_sub, RegFun.extend_zero,
    rotConfGen2_laguerreProfile_point g hE β 0 hπ heul hx,
    I_smul_rotConfGen3_laguerreProfile_point E β 0 heul hx,
    laguerreProfileFun_def, laguerreProfileDeriv1_def, laguerreProfileDeriv2_def]
  change ((Real.sqrt (-2 * E))⁻¹ : ℂ) * _ - _ = 0
  rw [show Real.sqrt (-2 * E) = κ from rfl, hE_eq]
  simp only [Polynomial.genLaguerre_zero, Polynomial.derivative_one, Polynomial.derivative_zero,
    Polynomial.eval_zero, Polynomial.eval_one]
  push_cast; field_simp [hr_ne, hκ_ne]; ring

/-- Raising action of `\bar K_+` on `laguerreProfileFun κ a (k - 1) * Φ` for `k ≥ 1`
(`\eqref{K+psi}`, `\eqref{K+L}`). -/
theorem rotConfPlus_laguerreProfile_mul {N : ℕ} (g : ℝ) {E : ℝ} (hE : E < 0) (β : ℝ) {k : ℕ}
    (hk : 1 ≤ k) {Φ : RegFun N} (hπ : momSqOp N g Φ = 0) (heul : eulerOp N Φ = (β : ℂ) • Φ) :
    let κ : ℝ := Real.sqrt (-2 * E)
    let a : ℝ := 2 * β + (N : ℝ) - 2
    rotConfPlus N g E (radFunOf N (laguerreProfileFun κ a (k - 1))
        (contDiffOn_laguerreProfileFun κ a (k - 1)) * Φ) =
      (k : ℂ) • (radFunOf N (laguerreProfileFun κ a k)
        (contDiffOn_laguerreProfileFun κ a k) * Φ) := by
  intro κ a
  have hκ_ne : (κ : ℂ) ≠ 0 := (laguerre_ode_kappa_inv_sq hE).1
  have hE_eq : (E : ℂ) = -((κ : ℂ) ^ 2 / 2) := (laguerre_ode_kappa_inv_sq hE).2
  apply RegFun.ext_mem; intro x hx
  have hr_ne := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1).ne'
  have hode := genLaguerre_KpL_eval a (2 * κ * ‖x‖) hk
  rw [genLaguerre_deriv_eval, genLaguerre_second_deriv_eval] at hode
  rw [rotConfPlus_def, LinearMap.add_apply, RegFun.extend_add,
    rotConfGen2_laguerreProfile_point g hE β (k - 1) hπ heul hx,
    I_smul_rotConfGen3_laguerreProfile_point E β (k - 1) heul hx]
  simp only [RegFun.extend_smul, RegFun.extend_mul, radFunOf_apply_of_mem N _ _ hx]
  rw [laguerreProfileFun_def, laguerreProfileFun_def, laguerreProfileDeriv1_def,
    laguerreProfileDeriv2_def]
  change ((Real.sqrt (-2 * E))⁻¹ : ℂ) * _ + _ = _; rw [show Real.sqrt (-2 * E) = κ from rfl, hE_eq]
  have hodeC := congrArg ((↑) : ℝ → ℂ) hode; dsimp only [a] at hodeC ⊢; push_cast at hodeC ⊢
  field_simp [hr_ne, hκ_ne]; linear_combination -(2 : ℂ) * Φ.extend x * hodeC

/-! ### Stationary Wave Function Schrödinger Equations and `so(1,2)` Ladder Actions -/

private lemma alpha_eq_two_beta {N : ℕ} (g : ℝ) (l : ℕ) :
    2 * alphaQuantum N g l = 2 * (calogeroCoupling N g + (l : ℝ)) + (N : ℝ) - 2 := by
  rw [alphaQuantum_def]; ring

private lemma wave_mode_smul_eq {N : ℕ} (g : ℝ) (l k : ℕ) (E : ℝ) (Φ : RegFun N) :
    (((2 * Real.sqrt (-2 * E)) ^ (calogeroCoupling N g + (l : ℝ)) : ℝ) : ℂ) •
      (radialModeFun (Real.sqrt (-2 * E)) 0 (2 * alphaQuantum N g l) k N * Φ) =
      (((2 * Real.sqrt (-2 * E)) ^ (calogeroCoupling N g + (l : ℝ)) : ℝ) : ℂ) •
        (radFunOf N (laguerreProfileFun (Real.sqrt (-2 * E))
          (2 * (calogeroCoupling N g + (l : ℝ)) + (N : ℝ) - 2) k)
          (contDiffOn_laguerreProfileFun _ _ k) * Φ) := by
  rw [radialModeFun_zero_eq_radFunOf, alpha_eq_two_beta]

/-- Cartan eigenvalue `\bar K_1 \Psi_{m,k} = (\alpha_l + k + 1/2)\Psi_{m,k}` (`\eqref{K1psi}`). -/
theorem rotConfGen1_waveFun (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (m : Fin N → ℕ) (k : ℕ) :
    rotConfGen1 N g E (waveFun N g E m k) =
      ((alphaQuantum N g (∑ i : Fin N, m i) + (k : ℝ) + 1 / 2 : ℝ) : ℂ) •
        waveFun N g E m k := by
  rw [waveFun_eq_radialModeFun_zero_mul N g hE, wave_mode_smul_eq, map_smul,
    rotConfGen1_laguerreProfile_mul g hE (calogeroCoupling N g + ((∑ i : Fin N, m i : ℕ) : ℝ)) k
      (momSqOp_calogeroJastrow_mul_deformedHarmonicFun N g m)
      (eulerOp_calogeroJastrow_mul_deformedHarmonicFun N g m), smul_comm]
  congr 1; rw [alphaQuantum_def]; push_cast; ring

/-- Equidistant Schrödinger `\Theta_E \Psi_{m,k} = \gamma_n \Psi_{m,k}` (`\eqref{Theta-psi}`). -/
theorem equidistHam_waveFun (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (m : Fin N → ℕ) (k : ℕ) :
    equidistHam N g E (waveFun N g E m k) =
      (gammaEigval N g E (principalQuantum (∑ i : Fin N, m i) k) : ℂ) • waveFun N g E m k := by
  rw [equidistHam_eq_sqrt_mul_rotConfGen1 N g hE, LinearMap.smul_apply,
    rotConfGen1_waveFun N g hE m k, smul_smul, gammaEigval_eq_sqrt_mul_alphaQuantum]
  congr 1; push_cast; ring

/-- Calogero--Coulomb Schrödinger `H_\gamma \Psi_{m,k} = E_n \Psi_{m,k}` (`\eqref{Hpsik}`). -/
theorem coulombHam_waveFun {N : ℕ} (g : ℝ) {γ : ℝ} (hγ : 0 < γ) (m : Fin N → ℕ) (k : ℕ)
    (hden : 0 < calogeroCoupling N g + (principalQuantum (∑ i : Fin N, m i) k : ℝ) +
      ((N : ℝ) - 3) / 2) :
    let n := principalQuantum (∑ i : Fin N, m i) k; let E := energyLevel N g γ n
    coulombHam N g γ (waveFun N g E m k) = (E : ℂ) • waveFun N g E m k := by
  intro n E; rw [coulombHam_eigen_iff_equidistHam_eigen, equidistHam_waveFun N g
    (energyLevel_neg hγ.ne' hden.ne') m k, gammaEigval_energyLevel hγ.le hden]

/-- Lowering `\bar K_- \Psi_{m,k} = (2\alpha_l + k)\Psi_{m,k-1}` for `k ≥ 1` (`\eqref{K-psi}`). -/
theorem rotConfMinus_waveFun (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (m : Fin N → ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    rotConfMinus N g E (waveFun N g E m k) =
      ((2 * alphaQuantum N g (∑ i : Fin N, m i) + (k : ℝ) : ℝ) : ℂ) •
        waveFun N g E m (k - 1) := by
  rw [waveFun_eq_radialModeFun_zero_mul N g hE m k, waveFun_eq_radialModeFun_zero_mul N g hE m
      (k - 1), wave_mode_smul_eq, wave_mode_smul_eq, map_smul, rotConfMinus_laguerreProfile_mul g
      hE _ hk (momSqOp_calogeroJastrow_mul_deformedHarmonicFun N g m)
      (eulerOp_calogeroJastrow_mul_deformedHarmonicFun N g m), ← alpha_eq_two_beta, smul_comm]

/-- Lowest-weight condition `\bar K_- \Psi_{m,0} = 0` (`\eqref{psi0}`). -/
theorem rotConfMinus_waveFun_zero (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (m : Fin N → ℕ) :
    rotConfMinus N g E (waveFun N g E m 0) = 0 := by
  rw [waveFun_eq_radialModeFun_zero_mul N g hE m 0, wave_mode_smul_eq, map_smul,
    rotConfMinus_laguerreProfile_mul_zero g hE _
      (momSqOp_calogeroJastrow_mul_deformedHarmonicFun N g m)
      (eulerOp_calogeroJastrow_mul_deformedHarmonicFun N g m), smul_zero]

/-- Raising `\bar K_+ \Psi_{m,k-1} = k \Psi_{m,k}` for `k ≥ 1` (`\eqref{K+psi}`). -/
theorem rotConfPlus_waveFun_pred (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (m : Fin N → ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    rotConfPlus N g E (waveFun N g E m (k - 1)) = (k : ℂ) • waveFun N g E m k := by
  rw [waveFun_eq_radialModeFun_zero_mul N g hE m (k - 1), waveFun_eq_radialModeFun_zero_mul N g
      hE m k, wave_mode_smul_eq, wave_mode_smul_eq, map_smul, rotConfPlus_laguerreProfile_mul g hE
      _ hk (momSqOp_calogeroJastrow_mul_deformedHarmonicFun N g m)
      (eulerOp_calogeroJastrow_mul_deformedHarmonicFun N g m), smul_comm]

/-- Raising `\bar K_+ \Psi_{m,k} = (k + 1)\Psi_{m,k+1}` (`\eqref{K+psi}`). -/
theorem rotConfPlus_waveFun (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (m : Fin N → ℕ) (k : ℕ) :
    rotConfPlus N g E (waveFun N g E m k) = ((k : ℂ) + 1) • waveFun N g E m (k + 1) := by
  simpa using rotConfPlus_waveFun_pred N g hE m (show 1 ≤ k + 1 by omega)

/-- Lowest-weight evaluation `\Psi_{m,0} = \rho^{c_g+l}e^{-\rho/2}\phi(u)h_m(u)`
(`\eqref{psi0}`). -/
theorem waveFun_zero_apply_of_mem (N : ℕ) (g E : ℝ) (m : Fin N → ℕ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N) :
    (waveFun N g E m 0).extend x = (((2 * Real.sqrt (-2 * E) * ‖x‖) ^
      (calogeroCoupling N g + ((∑ i : Fin N, m i : ℕ) : ℝ)) *
        Real.exp (-(Real.sqrt (-2 * E) * ‖x‖)) : ℝ) : ℂ) * (angHarmFun N g m).extend x := by
  rw [waveFun_def, RegFun.extend_mul, radialModeFun_apply_of_mem _ _ _ _ _ hx,
    Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one]

private lemma angHamOp_radialModeFun_mul {N : ℕ} (g κ β a : ℝ) (k : ℕ) (f : RegFun N) :
    angHamOp N g (radialModeFun κ β a k N * f) = radialModeFun κ β a k N * angHamOp N g f := by
  let F : ℝ → ℂ := fun r ↦ (((2 * κ * r) ^ β * Real.exp (-(κ * r)) *
    (Polynomial.genLaguerre ℝ a k).eval (2 * κ * r) : ℝ) : ℂ)
  have hF : ContDiffOn ℝ ∞ F (Set.Ioi 0) := by
    by_cases hκ : κ = 0
    · exact (contDiffOn_const (c := (((0 : ℝ) ^ β * 1 *
        (Polynomial.genLaguerre ℝ a k).eval 0 : ℝ) : ℂ))).congr fun _ _ ↦ by
        dsimp only [F]; rw [hκ]; simp
    · have hpow : ContDiffOn ℝ ∞ (fun r : ℝ ↦ (2 * κ * r) ^ β) (Set.Ioi 0) := fun r hr ↦
        ((Real.contDiffAt_rpow_const_of_ne (mul_ne_zero (mul_ne_zero two_ne_zero hκ)
          (ne_of_gt hr))).comp r (contDiffAt_const.mul contDiffAt_id)).contDiffWithinAt
      have hexp : ContDiff ℝ ∞ (fun r : ℝ ↦ Real.exp (-(κ * r))) :=
        Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg
      have hpoly : ContDiff ℝ ∞ (fun r : ℝ ↦ (Polynomial.genLaguerre ℝ a k).eval (2 * κ * r)) := by
        simp_rw [Polynomial.eval_eq_sum_range]
        exact ContDiff.sum fun i _ ↦ contDiff_const.mul ((contDiff_const.mul contDiff_id).pow i)
      exact Complex.ofRealCLM.contDiff.contDiffOn.comp
        ((hpow.mul hexp.contDiffOn).mul hpoly.contDiffOn) (Set.mapsTo_univ _ _)
  have hrad : radialModeFun κ β a k N = radFunOf N F hF := by
    apply RegFun.ext_mem; intro x hx
    rw [radialModeFun_apply_of_mem _ _ _ _ _ hx, radFunOf_apply_of_mem N F hF hx]
  rw [hrad, angHamOp_radFunOf_mul]

/-- Angular Calogero eigenvalue `H_\Omega \Psi_{m,k} = \mathcal{E}_l \Psi_{m,k}`. -/
theorem angHamOp_waveFun (N : ℕ) (g E : ℝ) (m : Fin N → ℕ) (k : ℕ) :
    angHamOp N g (waveFun N g E m k) =
      (angEigval N g (∑ i : Fin N, m i) : ℂ) • waveFun N g E m k := by
  rw [waveFun_def, angHamOp_radialModeFun_mul, angHamOp_angHarmFun, mul_smul_comm]

private lemma confCasimir_eq_angHamOp_add_shift (N : ℕ) (g : ℝ) :
    confCasimir N g = angHamOp N g + (((N : ℂ) - 1) * ((N : ℂ) - 3) / 4) • 1 := by
  rw [confCasimir_eq_radSq_momSq_add_euler_shift, angHamOp_eq_radSq_momSq_add_euler]

/-- Conformal Casimir eigenvalue `K^2 \Psi_{m,k} = s(s - 1)\Psi_{m,k}` (`\eqref{s}`). -/
theorem confCasimir_waveFun (N : ℕ) (g E : ℝ) (m : Fin N → ℕ) (k : ℕ) :
    confCasimir N g (waveFun N g E m k) =
      ((conformalSpin N g (∑ i : Fin N, m i) *
        (conformalSpin N g (∑ i : Fin N, m i) - 1) : ℝ) : ℂ) • waveFun N g E m k := by
  rw [confCasimir_eq_angHamOp_add_shift, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, angHamOp_waveFun, ← add_smul, conformalSpin_mul_sub_one,
    ← angEigval_add_dim_shift N g (∑ i : Fin N, m i)]
  congr 1; push_cast; ring

/-! ### Bosonic Symmetrized Wave Function Actions (`\eqref{K'-psi}`--`\eqref{K1'psi}`) -/

/-- Cartan eigenvalue `\bar K_1 \Psi^{\mathrm{sym}} = (\alpha_l + k_r + 1/2)\Psi^{\mathrm{sym}}`
(`\eqref{K1'psi}`). -/
theorem rotConfGen1_symWaveFun (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (k_r : ℕ) (k : Fin N → ℕ) :
    rotConfGen1 N g E (symWaveFun N g E k_r k) =
      ((alphaQuantum N g (symOrbitalDeg k) + (k_r : ℝ) + 1 / 2 : ℝ) : ℂ) •
        symWaveFun N g E k_r k := by
  rw [symWaveFun_eq_radialModeFun_zero_mul N g hE, wave_mode_smul_eq, map_smul,
    rotConfGen1_laguerreProfile_mul g hE (calogeroCoupling N g + (symOrbitalDeg k : ℝ)) k_r
      (momSqOp_calogeroJastrow_mul_symDeformedHarmonicFun N g k)
      (eulerOp_calogeroJastrow_mul_symDeformedHarmonicFun N g k), smul_comm]
  congr 1; rw [alphaQuantum_def]; push_cast; ring

/-- `\Theta_E \Psi^{\mathrm{sym}} = \gamma_n \Psi^{\mathrm{sym}}` (`\eqref{Thpsiksym}`). -/
theorem equidistHam_symWaveFun (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (k_r : ℕ) (k : Fin N → ℕ) :
    equidistHam N g E (symWaveFun N g E k_r k) =
      (gammaEigval N g E (principalQuantum (symOrbitalDeg k) k_r) : ℂ) •
        symWaveFun N g E k_r k := by
  rw [equidistHam_eq_sqrt_mul_rotConfGen1 N g hE, LinearMap.smul_apply,
    rotConfGen1_symWaveFun N g hE k_r k, smul_smul, gammaEigval_eq_sqrt_mul_alphaQuantum]
  congr 1; push_cast; ring

/-- `H_\gamma \Psi^{\mathrm{sym}} = E_n \Psi^{\mathrm{sym}}` (`\eqref{Hpsiksym}`). -/
theorem coulombHam_symWaveFun {N : ℕ} (g : ℝ) {γ : ℝ} (hγ : 0 < γ) (k_r : ℕ) (k : Fin N → ℕ)
    (hden : 0 < calogeroCoupling N g + (principalQuantum (symOrbitalDeg k) k_r : ℝ) +
      ((N : ℝ) - 3) / 2) :
    let n := principalQuantum (symOrbitalDeg k) k_r; let E := energyLevel N g γ n
    coulombHam N g γ (symWaveFun N g E k_r k) = (E : ℂ) • symWaveFun N g E k_r k := by
  intro n E; rw [coulombHam_eigen_iff_equidistHam_eigen, equidistHam_symWaveFun N g
    (energyLevel_neg hγ.ne' hden.ne') k_r k, gammaEigval_energyLevel hγ.le hden]

/-- `\tilde H_\gamma \Psi^{\mathrm{sym}} = E_n \Psi^{\mathrm{sym}}` (`\eqref{Hpsiksym}`). -/
theorem stdCoulombHam_symWaveFun {N : ℕ} (g : ℝ) {γ : ℝ} (hγ : 0 < γ) (k_r : ℕ) (k : Fin N → ℕ)
    (hden : 0 < calogeroCoupling N g + (principalQuantum (symOrbitalDeg k) k_r : ℝ) +
      ((N : ℝ) - 3) / 2) :
    let n := principalQuantum (symOrbitalDeg k) k_r; let E := energyLevel N g γ n
    stdCoulombHam N g γ 1 (symWaveFun N g E k_r k) = (E : ℂ) • symWaveFun N g E k_r k := by
  intro n E; rw [← coulombHam_apply_of_bosonic g γ fun i j _ ↦ symWaveFun_swapOp N g E k_r k i j]
  exact coulombHam_symWaveFun g hγ k_r k hden

/-- Lowering `\bar K_- \Psi^{\mathrm{sym}}_{k_r; k} =`
`(2\alpha_l + k_r)\Psi^{\mathrm{sym}}_{k_r-1; k}` for `k_r ≥ 1` (`\eqref{K'-psi}`). -/
theorem rotConfMinus_symWaveFun (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) {k_r : ℕ} (hk : 1 ≤ k_r)
    (k : Fin N → ℕ) :
    rotConfMinus N g E (symWaveFun N g E k_r k) =
      ((2 * alphaQuantum N g (symOrbitalDeg k) + (k_r : ℝ) : ℝ) : ℂ) •
        symWaveFun N g E (k_r - 1) k := by
  rw [symWaveFun_eq_radialModeFun_zero_mul N g hE k_r k, symWaveFun_eq_radialModeFun_zero_mul N g
      hE (k_r - 1) k, wave_mode_smul_eq, wave_mode_smul_eq, map_smul,
    rotConfMinus_laguerreProfile_mul g hE _ hk
      (momSqOp_calogeroJastrow_mul_symDeformedHarmonicFun N g k)
      (eulerOp_calogeroJastrow_mul_symDeformedHarmonicFun N g k), ← alpha_eq_two_beta, smul_comm]

/-- Lowest-weight annihilation `\bar K_- \Psi^{\mathrm{sym}}_{0; k} = 0`. -/
theorem rotConfMinus_symWaveFun_zero (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (k : Fin N → ℕ) :
    rotConfMinus N g E (symWaveFun N g E 0 k) = 0 := by
  rw [symWaveFun_eq_radialModeFun_zero_mul N g hE 0 k, wave_mode_smul_eq, map_smul,
    rotConfMinus_laguerreProfile_mul_zero g hE _
      (momSqOp_calogeroJastrow_mul_symDeformedHarmonicFun N g k)
      (eulerOp_calogeroJastrow_mul_symDeformedHarmonicFun N g k), smul_zero]

/-- `\bar K_+ \Psi^{\mathrm{sym}}_{k_r-1;k} = k_r\Psi^{\mathrm{sym}}_{k_r;k}` (`\eqref{K'+psi}`). -/
theorem rotConfPlus_symWaveFun_pred (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) {k_r : ℕ} (hk : 1 ≤ k_r)
    (k : Fin N → ℕ) :
    rotConfPlus N g E (symWaveFun N g E (k_r - 1) k) = (k_r : ℂ) • symWaveFun N g E k_r k := by
  rw [symWaveFun_eq_radialModeFun_zero_mul N g hE (k_r - 1) k, symWaveFun_eq_radialModeFun_zero_mul
      N g hE k_r k, wave_mode_smul_eq, wave_mode_smul_eq, map_smul, rotConfPlus_laguerreProfile_mul
      g hE _ hk (momSqOp_calogeroJastrow_mul_symDeformedHarmonicFun N g k)
      (eulerOp_calogeroJastrow_mul_symDeformedHarmonicFun N g k), smul_comm]

/-- Raising `\bar K_+ \Psi^{\mathrm{sym}}_{k_r; k} = (k_r + 1)\Psi^{\mathrm{sym}}_{k_r+1; k}`. -/
theorem rotConfPlus_symWaveFun (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (k_r : ℕ) (k : Fin N → ℕ) :
    rotConfPlus N g E (symWaveFun N g E k_r k) =
      ((k_r : ℂ) + 1) • symWaveFun N g E (k_r + 1) k := by
  simpa using rotConfPlus_symWaveFun_pred N g hE (show 1 ≤ k_r + 1 by omega) k

/-- Symmetrized lowest-weight state evaluation (`dynCoul-archiv-final.tex:1313`). -/
theorem symWaveFun_zero_apply_of_mem (N : ℕ) (g E : ℝ) (k : Fin N → ℕ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N) :
    (symWaveFun N g E 0 k).extend x = (((2 * Real.sqrt (-2 * E) * ‖x‖) ^
      (calogeroCoupling N g + (symOrbitalDeg k : ℝ)) *
        Real.exp (-(Real.sqrt (-2 * E) * ‖x‖)) : ℝ) : ℂ) *
      (symAngHarmFun N g k).extend x := by
  rw [symWaveFun_def, RegFun.extend_mul, radialModeFun_apply_of_mem _ _ _ _ _ hx,
    Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one]

/-- Angular eigenvalue `H_\Omega \Psi^{\mathrm{sym}} = \mathcal{E}_l \Psi^{\mathrm{sym}}`. -/
theorem angHamOp_symWaveFun (N : ℕ) (g E : ℝ) (k_r : ℕ) (k : Fin N → ℕ) :
    angHamOp N g (symWaveFun N g E k_r k) =
      (angEigval N g (symOrbitalDeg k) : ℂ) • symWaveFun N g E k_r k := by
  rw [symWaveFun_def, angHamOp_radialModeFun_mul, angHamOp_symAngHarmFun, mul_smul_comm]

/-- `K^2 \Psi^{\mathrm{sym}} = s(s - 1)\Psi^{\mathrm{sym}}`
(`dynCoul-archiv-final.tex:1315-1316`). -/
theorem confCasimir_symWaveFun (N : ℕ) (g E : ℝ) (k_r : ℕ) (k : Fin N → ℕ) :
    confCasimir N g (symWaveFun N g E k_r k) =
      ((conformalSpin N g (symOrbitalDeg k) *
        (conformalSpin N g (symOrbitalDeg k) - 1) : ℝ) : ℂ) • symWaveFun N g E k_r k := by
  rw [confCasimir_eq_angHamOp_add_shift, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, angHamOp_symWaveFun, ← add_smul, conformalSpin_mul_sub_one,
    ← angEigval_add_dim_shift N g (symOrbitalDeg k)]
  congr 1; push_cast; ring

/-- Invariance of `symOrbitalDeg k` under updating the radial slot `k_2`. -/
theorem symOrbitalDeg_update_one {N : ℕ} (hN : 2 ≤ N) (k : Fin N → ℕ) (r : ℕ) :
    symOrbitalDeg (Function.update k ⟨1, hN⟩ r) = symOrbitalDeg k := by
  rw [symOrbitalDeg_def, symOrbitalDeg_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val = 1
  · simp [hi]
  · simp [hi, Function.update_of_ne (show i ≠ ⟨1, hN⟩ from fun h ↦ hi (congrArg Fin.val h))]

private lemma symAngHarmFun_update_one {N : ℕ} (hN : 2 ≤ N) (g : ℝ) (k : Fin N → ℕ) (r : ℕ) :
    symAngHarmFun N g (Function.update k ⟨1, hN⟩ r) = symAngHarmFun N g k := by
  have hw : symDunklPrimeWordOp g (Function.update k ⟨1, hN⟩ r) = symDunklPrimeWordOp g k := by
    rw [symDunklPrimeWordOp_def, symDunklPrimeWordOp_def]; congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    by_cases hi : i.val = 1
    · simp [hi]
    · simp [hi, Function.update_of_ne (show i ≠ ⟨1, hN⟩ from fun h ↦ hi (congrArg Fin.val h))]
  rw [symAngHarmFun_def, symAngHarmFun_def, symDeformedHarmonicFun_def,
    symDeformedHarmonicFun_def, symOrbitalDeg_update_one hN k r, hw]

private lemma symWaveFun_update_one {N : ℕ} (hN : 2 ≤ N) (g E : ℝ) (r m : ℕ) (k : Fin N → ℕ) :
    symWaveFun N g E r (Function.update k ⟨1, hN⟩ m) = symWaveFun N g E r k := by
  rw [symWaveFun_def, symWaveFun_def, symOrbitalDeg_update_one, symAngHarmFun_update_one]

/-- Indexed `\Theta_E \Psi^{\mathrm{sym}}_k = \gamma_n \Psi^{\mathrm{sym}}_k`
(`\eqref{Thpsiksym}`). -/
theorem equidistHam_symWaveFunIndexed {N : ℕ} (hN : 2 ≤ N) (g : ℝ) {E : ℝ} (hE : E < 0)
    (k : Fin N → ℕ) :
    equidistHam N g E (symWaveFunIndexed hN g E k) =
      (gammaEigval N g E (symPrincipalQuantum hN k) : ℂ) • symWaveFunIndexed hN g E k := by
  rw [symWaveFunIndexed_def, symPrincipalQuantum_eq_principalQuantum, equidistHam_symWaveFun N g hE]

/-- Indexed `H_\gamma \Psi^{\mathrm{sym}}_k = E_n \Psi^{\mathrm{sym}}_k` (`\eqref{Hpsiksym}`). -/
theorem coulombHam_symWaveFunIndexed {N : ℕ} (hN : 2 ≤ N) (g : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (k : Fin N → ℕ)
    (hden : 0 < calogeroCoupling N g + (symPrincipalQuantum hN k : ℝ) + ((N : ℝ) - 3) / 2) :
    let n := symPrincipalQuantum hN k; let E := energyLevel N g γ n
    coulombHam N g γ (symWaveFunIndexed hN g E k) = (E : ℂ) • symWaveFunIndexed hN g E k := by
  dsimp only; rw [symPrincipalQuantum_eq_principalQuantum] at hden ⊢
  rw [symWaveFunIndexed_def]; exact coulombHam_symWaveFun g hγ (k ⟨1, hN⟩) k hden

/-- Indexed Cartan eigenvalue `\bar K_1 \Psi^{\mathrm{sym}}_k = (\alpha_l + k_2 + 1/2)
\Psi^{\mathrm{sym}}_k` (`\eqref{K1'psi}`). -/
theorem rotConfGen1_symWaveFunIndexed {N : ℕ} (hN : 2 ≤ N) (g : ℝ) {E : ℝ} (hE : E < 0)
    (k : Fin N → ℕ) :
    rotConfGen1 N g E (symWaveFunIndexed hN g E k) =
      ((alphaQuantum N g (symOrbitalDeg k) + (k ⟨1, hN⟩ : ℝ) + 1 / 2 : ℝ) : ℂ) •
        symWaveFunIndexed hN g E k := by
  rw [symWaveFunIndexed_def, rotConfGen1_symWaveFun N g hE]

/-- Indexed lowering `\bar K_- \Psi^{\mathrm{sym}}_{k_1 k_2 \dots} =
(2\alpha_l + k_2)\Psi^{\mathrm{sym}}_{k_1 (k_2-1) \dots}` (`\eqref{K'-psi}`). -/
theorem rotConfMinus_symWaveFunIndexed {N : ℕ} (hN : 2 ≤ N) (g : ℝ) {E : ℝ} (hE : E < 0)
    (k : Fin N → ℕ) (hk : 1 ≤ k ⟨1, hN⟩) :
    rotConfMinus N g E (symWaveFunIndexed hN g E k) =
      ((2 * alphaQuantum N g (symOrbitalDeg k) + (k ⟨1, hN⟩ : ℝ) : ℝ) : ℂ) •
        symWaveFunIndexed hN g E (Function.update k ⟨1, hN⟩ (k ⟨1, hN⟩ - 1)) := by
  rw [symWaveFunIndexed_def, symWaveFunIndexed_def, Function.update_self,
    symWaveFun_update_one, rotConfMinus_symWaveFun N g hE hk k]

/-- Indexed raising `\bar K_+ \Psi^{\mathrm{sym}}_{k_1 (k_2-1) \dots} =
k_2 \Psi^{\mathrm{sym}}_{k_1 k_2 \dots}` (`\eqref{K'+psi}`). -/
theorem rotConfPlus_symWaveFunIndexed {N : ℕ} (hN : 2 ≤ N) (g : ℝ) {E : ℝ} (hE : E < 0)
    (k : Fin N → ℕ) (hk : 1 ≤ k ⟨1, hN⟩) :
    rotConfPlus N g E (symWaveFunIndexed hN g E (Function.update k ⟨1, hN⟩ (k ⟨1, hN⟩ - 1))) =
      (k ⟨1, hN⟩ : ℂ) • symWaveFunIndexed hN g E k := by
  rw [symWaveFunIndexed_def, symWaveFunIndexed_def, Function.update_self,
    symWaveFun_update_one, rotConfPlus_symWaveFun_pred N g hE hk k]

/-- Indexed lowest-weight annihilation `\bar K_- \Psi^{\mathrm{sym}}_k = 0` for `k_2 = 0`. -/
theorem rotConfMinus_symWaveFunIndexed_zero {N : ℕ} (hN : 2 ≤ N) (g : ℝ) {E : ℝ} (hE : E < 0)
    (k : Fin N → ℕ) (hk : k ⟨1, hN⟩ = 0) :
    rotConfMinus N g E (symWaveFunIndexed hN g E k) = 0 := by
  rw [symWaveFunIndexed_def, hk, rotConfMinus_symWaveFun_zero N g hE k]

end

end Papers.arxiv_2603_21325
