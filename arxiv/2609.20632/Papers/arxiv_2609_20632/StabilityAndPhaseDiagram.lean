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

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Papers.arxiv_2609_20632.Defs
public import Papers.arxiv_2609_20632.Parametrization
public import Papers.arxiv_2609_20632.CubicPhaseReduction
public import Papers.arxiv_2609_20632.LinearPhaseReduction
public import Papers.arxiv_2609_20632.MixedOrderDesign

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Phase-Locked States, Rotating Waves, Transverse Stability, and Bistability Suppression

Exact invariance, Kuramoto order parameter, rotating-wave solutions, $\varrho \mapsto -\varrho$
reflection symmetry, transverse Jacobian eigenvalue formulas (removing the neutral uniform phase
shift direction), emergence of bistability in the mixed-order ("1.5") reduction, and complete
suppression of bistability in the engineered mixed-order phase reduction for three all-to-all
coupled Stuart–Landau oscillators, formalizing Riccardo Muolo, Hiroya Nakao, and Christian Bick,
*Physical and emergent nonpairwise interactions in oscillator networks: from higher-order phase
reduction to coupling design* (`arXiv:2609.20632`).

## Main declarations

- `syncPhase`, `twistedPhase`, `kuramotoOrderParam_syncPhase`, `kuramotoOrderParam_twistedPhase`:
  synchronized ($\theta_1 = \theta_2 = \theta_3$) and twisted ($\theta_j = \theta_1 + 2\pi(j-1)/3$)
  phase-locked configurations with Kuramoto order parameters $R = 1$ and $R = 0$.
- `slLinearPhase1_allToAll_syncPhase`, `slLinearPhase1_allToAll_twistedPhase`,
  `slLinearPhase2_allToAll_syncPhase`, `slLinearPhase2_allToAll_twistedPhase`,
  `slMixedAsymPhase_allToAll_sync_and_twisted`,
  `slEngineeredMixedPhase_allToAll_sync_and_twisted`:
  exact relative-equilibrium invariance (equal oscillator velocities) of synchronized and twisted
  states across first-order, second-order, mixed-order ("1.5"), and engineered phase reductions.
- `rotatingWave`, `hasDerivAt_rotatingWave_mixedAsymSL_syncPhase`,
  `hasDerivAt_rotatingWave_mixedAsymSL_twistedPhase`: exact rotating-wave ODE solutions
  $z_j(t) = r e^{i(\Omega t + \theta_j)}$ in the full coupled Stuart–Landau network.
- `slLinearPhase_neg_rho_neg_theta`: reflection symmetry under $\varrho \mapsto -\varrho$.
- `transverseBasis1`, `transverseBasis2`, `transverseTrace`, `transverseDet`,
  `IsTransverseLinearlyStable`, `neutralShift_mem_ker_fderiv`,
  `firstOrder_transverse_stability`, `firstOrder_no_bistability`: two-dimensional transverse
  Jacobian projector removing the neutral uniform phase-shift direction $(1, 1, 1)$ and exact
  first-order Kuramoto–Sakaguchi transverse eigenvalues (continued in `TransverseStability.lean`).

## Source correspondence

- `main.tex` Results lines 439–461, 520–528 and Methods
  `"Details on the numerical methods"` (lines 1434–1456): `syncPhase`, `twistedPhase`,
  `kuramotoOrderParam_syncPhase`, `kuramotoOrderParam_twistedPhase`,
  `slLinearPhase1_allToAll_syncPhase`, `slLinearPhase1_allToAll_twistedPhase`,
  `slLinearPhase2_allToAll_syncPhase`, `slLinearPhase2_allToAll_twistedPhase`,
  `slMixedAsymPhase_allToAll_sync_and_twisted`,
  `slEngineeredMixedPhase_allToAll_sync_and_twisted`,
  `rotatingWave`, `hasDerivAt_rotatingWave_mixedAsymSL_syncPhase`,
  `hasDerivAt_rotatingWave_mixedAsymSL_twistedPhase`, `slLinearPhase_neg_rho_neg_theta`,
  `transverseBasis1`, `transverseBasis2`, `transverseTrace`, `transverseDet`,
  `IsTransverseLinearlyStable`, `neutralShift_mem_ker_fderiv`,
  `firstOrder_transverse_stability`, `firstOrder_no_bistability`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_20632

open scoped BigOperators
open Dynamics Filter Topology

/-! ### 1. Synchronized and Twisted States & Kuramoto Order Parameter -/

section PhaseLockedStates

/-- Synchronized phase-locked state $\theta_j = \theta_0$ for $j \in \{0, 1, 2\}$
(Methods line 1439). -/
def syncPhase (θ₀ : ℝ) : Fin 3 → ℝ := fun _ ↦ θ₀

lemma syncPhase_def (θ₀ : ℝ) : syncPhase θ₀ = fun _ ↦ θ₀ := rfl

@[simp, grind =]
lemma syncPhase_apply (θ₀ : ℝ) (j : Fin 3) : syncPhase θ₀ j = θ₀ := rfl

/-- Twisted (splay) phase-locked state $\theta_j = \theta_0 + 2\pi j / 3$ for $j \in \{0, 1, 2\}$
(Methods line 1439). -/
noncomputable def twistedPhase (θ₀ : ℝ) : Fin 3 → ℝ :=
  fun j : Fin 3 ↦ θ₀ + 2 * Real.pi * (j.val : ℝ) / 3

lemma twistedPhase_def (θ₀ : ℝ) :
    twistedPhase θ₀ = fun j : Fin 3 ↦ θ₀ + 2 * Real.pi * (j.val : ℝ) / 3 := rfl

@[simp, grind =]
lemma twistedPhase_apply (θ₀ : ℝ) (j : Fin 3) :
    twistedPhase θ₀ j = θ₀ + 2 * Real.pi * (j.val : ℝ) / 3 := rfl

lemma twistedPhase_zero (θ₀ : ℝ) : twistedPhase θ₀ 0 = θ₀ := by simp
lemma twistedPhase_one (θ₀ : ℝ) : twistedPhase θ₀ 1 = θ₀ + 2 * Real.pi / 3 := by
  simp [twistedPhase_apply]
lemma twistedPhase_two (θ₀ : ℝ) : twistedPhase θ₀ 2 = θ₀ + 4 * Real.pi / 3 := by
  simp [twistedPhase_apply]; ring

private lemma fin3_sum_erase {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) (j : Fin 3) :
    ∑ k ∈ Finset.univ.erase j, f k =
      (if j = 0 then 0 else f 0) + (if j = 1 then 0 else f 1) + (if j = 2 then 0 else f 2) := by
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have h : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [h]; simp
  · have h : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    rw [h]; simp
  · have h : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    rw [h]; simp

private lemma fin3_sum_erase_erase {α : Type*} [AddCommMonoid α] (g : Fin 3 → α) (j k : Fin 3) :
    ∑ l ∈ (Finset.univ.erase j).erase k, g l =
      (if 0 = j ∨ 0 = k then 0 else g 0) + (if 1 = j ∨ 1 = k then 0 else g 1) +
        (if 2 = j ∨ 2 = k then 0 else g 2) := by
  fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have h : (Finset.univ.erase (0 : Fin 3)).erase 0 = {1, 2} := by decide
    rw [h]; simp
  · have h : (Finset.univ.erase (0 : Fin 3)).erase 1 = {2} := by decide
    rw [h]; simp
  · have h : (Finset.univ.erase (0 : Fin 3)).erase 2 = {1} := by decide
    rw [h]; simp
  · have h : (Finset.univ.erase (1 : Fin 3)).erase 0 = {2} := by decide
    rw [h]; simp
  · have h : (Finset.univ.erase (1 : Fin 3)).erase 1 = {0, 2} := by decide
    rw [h]; simp
  · have h : (Finset.univ.erase (1 : Fin 3)).erase 2 = {0} := by decide
    rw [h]; simp
  · have h : (Finset.univ.erase (2 : Fin 3)).erase 0 = {1} := by decide
    rw [h]; simp
  · have h : (Finset.univ.erase (2 : Fin 3)).erase 1 = {0} := by decide
    rw [h]; simp
  · have h : (Finset.univ.erase (2 : Fin 3)).erase 2 = {0, 1} := by decide
    rw [h]; simp

private lemma sin_two_pi_div_three_val : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma cos_two_pi_div_three_val : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma sin_four_pi_div_three_val : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_three]

private lemma cos_four_pi_div_three_val : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]

private lemma sin_shift_thirds (α : ℝ) :
    Real.sin (2 * Real.pi / 3 + α) + Real.sin (4 * Real.pi / 3 + α) = -Real.sin α := by
  rw [Real.sin_add, Real.sin_add, sin_two_pi_div_three_val, cos_two_pi_div_three_val,
    sin_four_pi_div_three_val, cos_four_pi_div_three_val]; ring

private lemma cos_shift_thirds (α : ℝ) :
    Real.cos (2 * Real.pi / 3 + α) + Real.cos (4 * Real.pi / 3 + α) = -Real.cos α := by
  rw [Real.cos_add, Real.cos_add, sin_two_pi_div_three_val, cos_two_pi_div_three_val,
    sin_four_pi_div_three_val, cos_four_pi_div_three_val]; ring

private lemma sin_shift_two_thirds (α : ℝ) :
    Real.sin (4 * Real.pi / 3 + α) + Real.sin (8 * Real.pi / 3 + α) = -Real.sin α := by
  have h8 : Real.sin (8 * Real.pi / 3 + α) = Real.sin (2 * Real.pi / 3 + α) := by
    rw [show 8 * Real.pi / 3 + α = (2 * Real.pi / 3 + α) + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  rw [h8, add_comm]; exact sin_shift_thirds α

private lemma cos_shift_two_thirds (α : ℝ) :
    Real.cos (4 * Real.pi / 3 + α) + Real.cos (8 * Real.pi / 3 + α) = -Real.cos α := by
  have h8 : Real.cos (8 * Real.pi / 3 + α) = Real.cos (2 * Real.pi / 3 + α) := by
    rw [show 8 * Real.pi / 3 + α = (2 * Real.pi / 3 + α) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  rw [h8, add_comm]; exact cos_shift_thirds α

private lemma cexp_thirds_sum :
    (1 : ℂ) + Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) = 0 := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.one_re, Complex.zero_re,
      mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero]
    rw [cos_two_pi_div_three_val, cos_four_pi_div_three_val]; ring
  · simp only [Complex.add_im, Complex.one_im, Complex.zero_im,
      mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    rw [sin_two_pi_div_three_val, sin_four_pi_div_three_val]
    simp only [Complex.ofReal_re]; ring

/-- The synchronized state has Kuramoto order parameter $R = 1$. -/
theorem kuramotoOrderParam_syncPhase (θ₀ : ℝ) :
    kuramotoOrderParam 3 (syncPhase θ₀) = 1 :=
  kuramotoOrderParam_const (by decide : 0 < 3) θ₀

/-- The twisted state has Kuramoto order parameter $R = 0$ (Results line 460). -/
theorem kuramotoOrderParam_twistedPhase (θ₀ : ℝ) :
    kuramotoOrderParam 3 (twistedPhase θ₀) = 0 := by
  rw [kuramotoOrderParam_def, kuramotoMeanField_def, Fin.sum_univ_three, twistedPhase_zero,
    twistedPhase_one, twistedPhase_two]
  have he1 : Complex.exp (Complex.I * ((θ₀ + 2 * Real.pi / 3 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ₀ : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he2 : Complex.exp (Complex.I * ((θ₀ + 4 * Real.pi / 3 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ₀ : ℂ)) *
        Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [he1, he2,
    show Complex.exp (Complex.I * (θ₀ : ℂ)) +
          Complex.exp (Complex.I * (θ₀ : ℂ)) *
            Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) +
          Complex.exp (Complex.I * (θ₀ : ℂ)) *
            Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ₀ : ℂ)) *
          (1 + Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ))) by ring,
    cexp_thirds_sum, mul_zero, mul_zero, norm_zero]

end PhaseLockedStates

/-! ### 2. Relative-Equilibrium Invariance Across Phase Reductions -/

section Invariance

/-- Under `allToAllUnitWeights`, `slLinearPhase1` assigns identical velocity
$2 K \sin C$ to all three oscillators at `syncPhase θ₀`. -/
theorem slLinearPhase1_allToAll_syncPhase (p : StuartLandauOscillator) (ρ θ₀ : ℝ) (j : Fin 3) :
    slLinearPhase1 p allToAllUnitWeights ρ (syncPhase θ₀) j =
      2 * p.phaseGain * Real.sin (p.phaseShift ρ) := by
  fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, slLinearPhase1_apply,
      Fin.sum_univ_three, allToAllUnitWeights_apply, syncPhase_apply, add_sub_cancel_right,
      ite_mul, zero_mul, one_mul, Fin.reduceEq, reduceIte, zero_add, add_zero]
     rw [show Real.sin ρ + Real.sin ρ - p.d / p.c * (Real.cos ρ + Real.cos ρ) =
           2 * (Real.sin (ρ + 0) - p.d / p.c * Real.cos (ρ + 0)) by ring,
       sin_sub_div_mul_cos_eq_phaseGain_mul_sin, zero_add]; ring)

/-- Under `allToAllUnitWeights`, `slLinearPhase1` assigns identical velocity
$-K \sin C$ to all three oscillators at `twistedPhase θ₀`. -/
theorem slLinearPhase1_allToAll_twistedPhase (p : StuartLandauOscillator) (ρ θ₀ : ℝ) (j : Fin 3) :
    slLinearPhase1 p allToAllUnitWeights ρ (twistedPhase θ₀) j =
      -p.phaseGain * Real.sin (p.phaseShift ρ) := by
  fin_cases j
  · simp only [Fin.zero_eta, slLinearPhase1_apply, Fin.sum_univ_three, allToAllUnitWeights_apply,
      twistedPhase_zero, twistedPhase_one, twistedPhase_two]
    have h1 : ρ + (θ₀ + 2 * Real.pi / 3) - θ₀ = 2 * Real.pi / 3 + ρ := by ring
    have h2 : ρ + (θ₀ + 4 * Real.pi / 3) - θ₀ = 4 * Real.pi / 3 + ρ := by ring
    rw [h1, h2]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, zero_mul, zero_add,
      Fin.reduceEq, one_mul, sin_shift_thirds, cos_shift_thirds]
    rw [show -Real.sin ρ - p.d / p.c * -Real.cos ρ =
          -(Real.sin (ρ + 0) - p.d / p.c * Real.cos (ρ + 0)) by ring,
      sin_sub_div_mul_cos_eq_phaseGain_mul_sin, zero_add]; ring
  · simp only [Fin.mk_one, slLinearPhase1_apply, Fin.sum_univ_three, allToAllUnitWeights_apply,
      twistedPhase_zero, twistedPhase_one, twistedPhase_two]
    have h1 : ρ + θ₀ - (θ₀ + 2 * Real.pi / 3) = (4 * Real.pi / 3 + ρ) - 2 * Real.pi := by ring
    have h2 : ρ + (θ₀ + 4 * Real.pi / 3) - (θ₀ + 2 * Real.pi / 3) = 2 * Real.pi / 3 + ρ := by ring
    rw [h1, Real.sin_sub_two_pi, Real.cos_sub_two_pi, h2]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul]
    rw [add_zero, add_zero, add_comm (Real.sin (4 * Real.pi / 3 + ρ)),
      add_comm (Real.cos (4 * Real.pi / 3 + ρ)), sin_shift_thirds, cos_shift_thirds,
      show -Real.sin ρ - p.d / p.c * -Real.cos ρ =
            -(Real.sin (ρ + 0) - p.d / p.c * Real.cos (ρ + 0)) by ring,
      sin_sub_div_mul_cos_eq_phaseGain_mul_sin, zero_add]; ring
  · simp only [Fin.reduceFinMk, slLinearPhase1_apply, Fin.sum_univ_three,
      allToAllUnitWeights_apply, twistedPhase_zero, twistedPhase_one, twistedPhase_two]
    have h1 : ρ + θ₀ - (θ₀ + 4 * Real.pi / 3) = (2 * Real.pi / 3 + ρ) - 2 * Real.pi := by ring
    have h2 : ρ + (θ₀ + 2 * Real.pi / 3) - (θ₀ + 4 * Real.pi / 3) =
        (4 * Real.pi / 3 + ρ) - 2 * Real.pi := by ring
    rw [h1, h2, Real.sin_sub_two_pi, Real.sin_sub_two_pi, Real.cos_sub_two_pi, Real.cos_sub_two_pi]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul,
      add_zero, sin_shift_thirds, cos_shift_thirds]
    rw [show -Real.sin ρ - p.d / p.c * -Real.cos ρ =
          -(Real.sin (ρ + 0) - p.d / p.c * Real.cos (ρ + 0)) by ring,
      sin_sub_div_mul_cos_eq_phaseGain_mul_sin, zero_add]; ring

/-- Under `allToAllUnitWeights`, the second-order linear phase correction `slLinearPhase2` vanishes
identically at `syncPhase θ₀`. -/
theorem slLinearPhase2_allToAll_syncPhase (p : StuartLandauOscillator) (ρ θ₀ : ℝ) (j : Fin 3) :
    slLinearPhase2 p allToAllUnitWeights ρ (syncPhase θ₀) j = 0 := by
  fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, slLinearPhase2_apply,
      fin3_sum_erase, fin3_sum_erase_erase, slMotifDiagC_def, slMotifPathC_def,
      slMotifDiagD_def, slMotifSymD_def, syncPhase_apply, allToAllUnitWeights_apply,
      Fin.reduceEq, or_true, true_or, or_false, reduceIte, sub_self, zero_add, add_zero,
      mul_zero, zero_mul, one_mul, one_pow]
     refine mul_eq_zero.mpr (Or.inr ?_)
     have h1 : 2 * θ₀ - θ₀ - θ₀ = 0 := by ring
     have h2 : θ₀ + θ₀ - 2 * θ₀ + 2 * ρ = 2 * ρ := by ring
     rw [h1, h2, Real.sin_zero]; ring)

/-- Under `allToAllUnitWeights`, the second-order linear phase correction `slLinearPhase2` vanishes
identically at `twistedPhase θ₀`. -/
theorem slLinearPhase2_allToAll_twistedPhase (p : StuartLandauOscillator) (ρ θ₀ : ℝ) (j : Fin 3) :
    slLinearPhase2 p allToAllUnitWeights ρ (twistedPhase θ₀) j = 0 := by
  have h1 : Real.sin (4 * Real.pi / 3) + Real.sin (8 * Real.pi / 3) = 0 := by
    simpa using sin_shift_two_thirds 0
  have h2 : Real.sin (-(4 * Real.pi / 3)) + Real.sin (-(8 * Real.pi / 3)) = 0 := by
    rw [Real.sin_neg, Real.sin_neg]; linarith
  have h3 : Real.sin (2 * Real.pi / 3 + 2 * ρ) + Real.sin (4 * Real.pi / 3 + 2 * ρ) =
      -Real.sin (2 * ρ) := sin_shift_thirds (2 * ρ)
  have h4 : Real.sin (4 * Real.pi / 3 + 2 * ρ) + Real.sin (8 * Real.pi / 3 + 2 * ρ) =
      -Real.sin (2 * ρ) := sin_shift_two_thirds (2 * ρ)
  have hsin_neg2pi : Real.sin (-(2 * Real.pi)) = 0 := by simp
  fin_cases j
  · simp only [Fin.zero_eta, slLinearPhase2_apply, fin3_sum_erase, fin3_sum_erase_erase,
      slMotifDiagC_def, slMotifPathC_def, slMotifDiagD_def, slMotifSymD_def,
      allToAllUnitWeights_apply, twistedPhase_zero, twistedPhase_one, twistedPhase_two,
      Fin.reduceEq, or_true, true_or, or_false, reduceIte, zero_mul, mul_one, mul_zero]
    have ha1 : 2 * (θ₀ + 2 * Real.pi / 3 - θ₀) = 4 * Real.pi / 3 := by ring
    have ha2 : 2 * (θ₀ + 4 * Real.pi / 3 - θ₀) = 8 * Real.pi / 3 := by ring
    have ha3 : θ₀ + 4 * Real.pi / 3 - θ₀ + 2 * ρ = 4 * Real.pi / 3 + 2 * ρ := by ring
    have ha4 : 2 * (θ₀ + 2 * Real.pi / 3) - (θ₀ + 4 * Real.pi / 3) - θ₀ = 0 := by ring
    have ha5 : θ₀ + 2 * Real.pi / 3 - θ₀ + 2 * ρ = 2 * Real.pi / 3 + 2 * ρ := by ring
    have ha6 : 2 * (θ₀ + 4 * Real.pi / 3) - (θ₀ + 2 * Real.pi / 3) - θ₀ = 2 * Real.pi := by ring
    have ha9 : θ₀ + 2 * Real.pi / 3 + (θ₀ + 4 * Real.pi / 3) - 2 * θ₀ + 2 * ρ =
        2 * ρ + 2 * Real.pi := by ring
    have ha10 : θ₀ + 4 * Real.pi / 3 + (θ₀ + 2 * Real.pi / 3) - 2 * θ₀ + 2 * ρ =
        2 * ρ + 2 * Real.pi := by ring
    rw [ha1, ha2, ha3, ha4, ha5, Real.sin_zero, ha6, Real.sin_two_pi, ha9, Real.sin_add_two_pi,
      ha10, Real.sin_add_two_pi]
    refine mul_eq_zero.mpr (Or.inr ?_)
    linarith
  · simp only [Fin.mk_one, slLinearPhase2_apply, fin3_sum_erase, fin3_sum_erase_erase,
      slMotifDiagC_def, slMotifPathC_def, slMotifDiagD_def, slMotifSymD_def,
      allToAllUnitWeights_apply, twistedPhase_zero, twistedPhase_one, twistedPhase_two,
      Fin.reduceEq, or_true, true_or, or_false, reduceIte, zero_mul, mul_one, mul_zero]
    have ha1 : 2 * (θ₀ - (θ₀ + 2 * Real.pi / 3)) = -(4 * Real.pi / 3) := by ring
    have ha2 : 2 * (θ₀ + 4 * Real.pi / 3 - (θ₀ + 2 * Real.pi / 3)) = 4 * Real.pi / 3 := by ring
    have ha3 : θ₀ + 4 * Real.pi / 3 - (θ₀ + 2 * Real.pi / 3) + 2 * ρ =
        2 * Real.pi / 3 + 2 * ρ := by ring
    have ha4 : 2 * θ₀ - (θ₀ + 4 * Real.pi / 3) - (θ₀ + 2 * Real.pi / 3) = -(2 * Real.pi) := by ring
    have ha5 : θ₀ - (θ₀ + 2 * Real.pi / 3) + 2 * ρ =
        (4 * Real.pi / 3 + 2 * ρ) - 2 * Real.pi := by ring
    have ha6 : 2 * (θ₀ + 4 * Real.pi / 3) - θ₀ - (θ₀ + 2 * Real.pi / 3) = 2 * Real.pi := by ring
    have ha7 : -(4 * Real.pi / 3) + 2 * ρ =
        (2 * Real.pi / 3 + 2 * ρ) - 2 * Real.pi := by ring
    have ha9 : θ₀ + (θ₀ + 4 * Real.pi / 3) - 2 * (θ₀ + 2 * Real.pi / 3) + 2 * ρ = 2 * ρ := by ring
    have ha10 : θ₀ + 4 * Real.pi / 3 + θ₀ - 2 * (θ₀ + 2 * Real.pi / 3) + 2 * ρ = 2 * ρ := by ring
    rw [ha1, ha2, ha3, ha4, hsin_neg2pi, ha5, Real.sin_sub_two_pi, ha6,
      Real.sin_two_pi, ha7, Real.sin_sub_two_pi, ha9, ha10]
    have h1' : Real.sin (-(4 * Real.pi / 3)) + Real.sin (4 * Real.pi / 3) = 0 := by
      rw [Real.sin_neg]; ring
    refine mul_eq_zero.mpr (Or.inr ?_)
    linarith
  · simp only [Fin.reduceFinMk, slLinearPhase2_apply, fin3_sum_erase, fin3_sum_erase_erase,
      slMotifDiagC_def, slMotifPathC_def, slMotifDiagD_def, slMotifSymD_def,
      allToAllUnitWeights_apply, twistedPhase_zero, twistedPhase_one, twistedPhase_two,
      Fin.reduceEq, or_true, true_or, or_false, reduceIte, zero_mul, mul_one, mul_zero]
    have ha1 : 2 * (θ₀ - (θ₀ + 4 * Real.pi / 3)) = -(8 * Real.pi / 3) := by ring
    have ha2 : 2 * (θ₀ + 2 * Real.pi / 3 - (θ₀ + 4 * Real.pi / 3)) = -(4 * Real.pi / 3) := by ring
    have ha3 : θ₀ + 2 * Real.pi / 3 - (θ₀ + 4 * Real.pi / 3) + 2 * ρ =
        (4 * Real.pi / 3 + 2 * ρ) - 2 * Real.pi := by ring
    have ha4 : 2 * θ₀ - (θ₀ + 2 * Real.pi / 3) - (θ₀ + 4 * Real.pi / 3) = -(2 * Real.pi) := by ring
    have ha5 : θ₀ - (θ₀ + 4 * Real.pi / 3) + 2 * ρ =
        (2 * Real.pi / 3 + 2 * ρ) - 2 * Real.pi := by ring
    have ha6 : 2 * (θ₀ + 2 * Real.pi / 3) - θ₀ - (θ₀ + 4 * Real.pi / 3) = 0 := by ring
    have ha7 : -(8 * Real.pi / 3) + 2 * ρ =
        (4 * Real.pi / 3 + 2 * ρ) - 4 * Real.pi := by ring
    have ha8 : -(4 * Real.pi / 3) + 2 * ρ =
        (2 * Real.pi / 3 + 2 * ρ) - 2 * Real.pi := by ring
    have ha9 : θ₀ + (θ₀ + 2 * Real.pi / 3) - 2 * (θ₀ + 4 * Real.pi / 3) + 2 * ρ =
        2 * ρ - 2 * Real.pi := by ring
    have ha10 : θ₀ + 2 * Real.pi / 3 + θ₀ - 2 * (θ₀ + 4 * Real.pi / 3) + 2 * ρ =
        2 * ρ - 2 * Real.pi := by ring
    have h4pi : Real.sin ((4 * Real.pi / 3 + 2 * ρ) - 4 * Real.pi) =
        Real.sin (4 * Real.pi / 3 + 2 * ρ) := by
      rw [show (4 * Real.pi / 3 + 2 * ρ) - 4 * Real.pi =
        ((4 * Real.pi / 3 + 2 * ρ) - 2 * Real.pi) - 2 * Real.pi by ring,
        Real.sin_sub_two_pi, Real.sin_sub_two_pi]
    rw [ha1, ha2, ha3, Real.sin_sub_two_pi, ha4, hsin_neg2pi, ha5,
      Real.sin_sub_two_pi, ha6, Real.sin_zero, ha7, h4pi, ha8, Real.sin_sub_two_pi, ha9,
      Real.sin_sub_two_pi, ha10, Real.sin_sub_two_pi]
    refine mul_eq_zero.mpr (Or.inr ?_)
    linarith

/-- Uniform-weight asymmetric cubic phase velocity assigns identical value
$2 R^2 K \sin C(\xi)$ to all three oscillators at both `syncPhase θ₀` and `twistedPhase θ₀`. -/
theorem slAsymmetricCubicPhase1_unit_sync_and_twisted (p : StuartLandauOscillator) (ξ θ₀ : ℝ)
    (j : Fin 3) :
    slAsymmetricCubicPhase1 p (fun _ _ _ ↦ 1) ξ (syncPhase θ₀) j =
        2 * p.limitCycleRadius ^ 2 * p.phaseGain * Real.sin (p.phaseShift ξ) ∧
      slAsymmetricCubicPhase1 p (fun _ _ _ ↦ 1) ξ (twistedPhase θ₀) j =
        2 * p.limitCycleRadius ^ 2 * p.phaseGain * Real.sin (p.phaseShift ξ) := by
  have he0 : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} := by decide
  have he2 : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
  have h12_1 : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide
  have h12_2 : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
  have h02_0 : ({0, 2} : Finset (Fin 3)).erase 0 = {2} := by decide
  have h02_2 : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
  have h01_0 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
  have h01_1 : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
  have hasync : 2 * θ₀ - θ₀ - θ₀ + p.phaseShift ξ = p.phaseShift ξ := by ring
  refine ⟨?_, ?_⟩
  · fin_cases j
    · simp only [Fin.zero_eta, slAsymmetricCubicPhase1_apply, syncPhase_apply]
      rw [he0, Finset.sum_pair (by decide), h12_1, h12_2, Finset.sum_singleton,
        Finset.sum_singleton, hasync]; ring
    · simp only [Fin.mk_one, slAsymmetricCubicPhase1_apply, syncPhase_apply]
      rw [he1, Finset.sum_pair (by decide), h02_0, h02_2, Finset.sum_singleton,
        Finset.sum_singleton, hasync]; ring
    · simp only [Fin.reduceFinMk, slAsymmetricCubicPhase1_apply, syncPhase_apply]
      rw [he2, Finset.sum_pair (by decide), h01_0, h01_1, Finset.sum_singleton,
        Finset.sum_singleton, hasync]; ring
  · fin_cases j
    · simp only [Fin.zero_eta, slAsymmetricCubicPhase1_apply]
      rw [he0, Finset.sum_pair (by decide), h12_1, h12_2, Finset.sum_singleton,
        Finset.sum_singleton, twistedPhase_zero, twistedPhase_one, twistedPhase_two]
      have ha1 : 2 * (θ₀ + 2 * Real.pi / 3) - (θ₀ + 4 * Real.pi / 3) - θ₀ + p.phaseShift ξ =
          p.phaseShift ξ := by ring
      have ha2 : 2 * (θ₀ + 4 * Real.pi / 3) - (θ₀ + 2 * Real.pi / 3) - θ₀ + p.phaseShift ξ =
          p.phaseShift ξ + 2 * Real.pi := by ring
      rw [ha1, ha2, Real.sin_add_two_pi]; ring
    · simp only [Fin.mk_one, slAsymmetricCubicPhase1_apply]
      rw [he1, Finset.sum_pair (by decide), h02_0, h02_2, Finset.sum_singleton,
        Finset.sum_singleton, twistedPhase_zero, twistedPhase_one, twistedPhase_two]
      have ha1 : 2 * θ₀ - (θ₀ + 4 * Real.pi / 3) - (θ₀ + 2 * Real.pi / 3) + p.phaseShift ξ =
          p.phaseShift ξ - 2 * Real.pi := by ring
      have ha2 : 2 * (θ₀ + 4 * Real.pi / 3) - θ₀ - (θ₀ + 2 * Real.pi / 3) + p.phaseShift ξ =
          p.phaseShift ξ + 2 * Real.pi := by ring
      rw [ha1, ha2, Real.sin_sub_two_pi, Real.sin_add_two_pi]; ring
    · simp only [Fin.reduceFinMk, slAsymmetricCubicPhase1_apply]
      rw [he2, Finset.sum_pair (by decide), h01_0, h01_1, Finset.sum_singleton,
        Finset.sum_singleton, twistedPhase_zero, twistedPhase_one, twistedPhase_two]
      have ha1 : 2 * θ₀ - (θ₀ + 2 * Real.pi / 3) - (θ₀ + 4 * Real.pi / 3) + p.phaseShift ξ =
          p.phaseShift ξ - 2 * Real.pi := by ring
      have ha2 : 2 * (θ₀ + 2 * Real.pi / 3) - θ₀ - (θ₀ + 4 * Real.pi / 3) + p.phaseShift ξ =
          p.phaseShift ξ := by ring
      rw [ha1, ha2, Real.sin_sub_two_pi]; ring

/-- Uniform-weight symmetric cubic phase velocity assigns identical value
$2 R^2 K \sin C(\xi)$ to all three oscillators at both `syncPhase θ₀` and `twistedPhase θ₀`. -/
theorem slSymmetricCubicPhase1_unit_sync_and_twisted (p : StuartLandauOscillator) (ξ θ₀ : ℝ)
    (j : Fin 3) :
    slSymmetricCubicPhase1 p (fun _ _ _ ↦ 1) ξ (syncPhase θ₀) j =
        2 * p.limitCycleRadius ^ 2 * p.phaseGain * Real.sin (p.phaseShift ξ) ∧
      slSymmetricCubicPhase1 p (fun _ _ _ ↦ 1) ξ (twistedPhase θ₀) j =
        2 * p.limitCycleRadius ^ 2 * p.phaseGain * Real.sin (p.phaseShift ξ) := by
  have he0 : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} := by decide
  have he2 : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
  have h12_1 : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide
  have h12_2 : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
  have h02_0 : ({0, 2} : Finset (Fin 3)).erase 0 = {2} := by decide
  have h02_2 : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
  have h01_0 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
  have h01_1 : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
  have hasync : θ₀ + θ₀ - 2 * θ₀ + p.phaseShift ξ = p.phaseShift ξ := by ring
  refine ⟨?_, ?_⟩
  · fin_cases j
    · simp only [Fin.zero_eta, slSymmetricCubicPhase1_apply, syncPhase_apply]
      rw [he0, Finset.sum_pair (by decide), h12_1, h12_2, Finset.sum_singleton,
        Finset.sum_singleton, hasync]; ring
    · simp only [Fin.mk_one, slSymmetricCubicPhase1_apply, syncPhase_apply]
      rw [he1, Finset.sum_pair (by decide), h02_0, h02_2, Finset.sum_singleton,
        Finset.sum_singleton, hasync]; ring
    · simp only [Fin.reduceFinMk, slSymmetricCubicPhase1_apply, syncPhase_apply]
      rw [he2, Finset.sum_pair (by decide), h01_0, h01_1, Finset.sum_singleton,
        Finset.sum_singleton, hasync]; ring
  · fin_cases j
    · simp only [Fin.zero_eta, slSymmetricCubicPhase1_apply]
      rw [he0, Finset.sum_pair (by decide), h12_1, h12_2, Finset.sum_singleton,
        Finset.sum_singleton, twistedPhase_zero, twistedPhase_one, twistedPhase_two]
      have ha1 : θ₀ + 2 * Real.pi / 3 + (θ₀ + 4 * Real.pi / 3) - 2 * θ₀ + p.phaseShift ξ =
          p.phaseShift ξ + 2 * Real.pi := by ring
      have ha2 : θ₀ + 4 * Real.pi / 3 + (θ₀ + 2 * Real.pi / 3) - 2 * θ₀ + p.phaseShift ξ =
          p.phaseShift ξ + 2 * Real.pi := by ring
      rw [ha1, ha2, Real.sin_add_two_pi]; ring
    · simp only [Fin.mk_one, slSymmetricCubicPhase1_apply]
      rw [he1, Finset.sum_pair (by decide), h02_0, h02_2, Finset.sum_singleton,
        Finset.sum_singleton, twistedPhase_zero, twistedPhase_one, twistedPhase_two]
      have ha1 : θ₀ + (θ₀ + 4 * Real.pi / 3) - 2 * (θ₀ + 2 * Real.pi / 3) + p.phaseShift ξ =
          p.phaseShift ξ := by ring
      have ha2 : θ₀ + 4 * Real.pi / 3 + θ₀ - 2 * (θ₀ + 2 * Real.pi / 3) + p.phaseShift ξ =
          p.phaseShift ξ := by ring
      rw [ha1, ha2]; ring
    · simp only [Fin.reduceFinMk, slSymmetricCubicPhase1_apply]
      rw [he2, Finset.sum_pair (by decide), h01_0, h01_1, Finset.sum_singleton,
        Finset.sum_singleton, twistedPhase_zero, twistedPhase_one, twistedPhase_two]
      have ha1 : θ₀ + (θ₀ + 2 * Real.pi / 3) - 2 * (θ₀ + 4 * Real.pi / 3) + p.phaseShift ξ =
          p.phaseShift ξ - 2 * Real.pi := by ring
      have ha2 : θ₀ + 2 * Real.pi / 3 + θ₀ - 2 * (θ₀ + 4 * Real.pi / 3) + p.phaseShift ξ =
          p.phaseShift ξ - 2 * Real.pi := by ring
      rw [ha1, ha2, Real.sin_sub_two_pi]; ring

/-- Relative-equilibrium invariance of `syncPhase θ₀` and `twistedPhase θ₀` in the mixed-order
("1.5") phase reduction `slMixedAsymPhase`: all three oscillators evolve at identical speed. -/
theorem slMixedAsymPhase_allToAll_sync_and_twisted (p : StuartLandauOscillator)
    (ρ ξ ε η θ₀ : ℝ) (j : Fin 3) :
    slMixedAsymPhase p allToAllUnitWeights (fun _ _ _ ↦ 1) ρ ξ ε η (syncPhase θ₀) j =
        p.limitCycleFreq + 2 * ε * p.phaseGain * Real.sin (p.phaseShift ρ) +
          2 * η * p.limitCycleRadius ^ 2 * p.phaseGain * Real.sin (p.phaseShift ξ) ∧
      slMixedAsymPhase p allToAllUnitWeights (fun _ _ _ ↦ 1) ρ ξ ε η (twistedPhase θ₀) j =
        p.limitCycleFreq - ε * p.phaseGain * Real.sin (p.phaseShift ρ) +
          2 * η * p.limitCycleRadius ^ 2 * p.phaseGain * Real.sin (p.phaseShift ξ) := by
  refine ⟨?_, ?_⟩
  · rw [slMixedAsymPhase_apply, slLinearPhase1_allToAll_syncPhase,
      slLinearPhase2_allToAll_syncPhase, (slAsymmetricCubicPhase1_unit_sync_and_twisted p ξ θ₀ j).1]
    ring
  · rw [slMixedAsymPhase_apply, slLinearPhase1_allToAll_twistedPhase,
      slLinearPhase2_allToAll_twistedPhase,
      (slAsymmetricCubicPhase1_unit_sync_and_twisted p ξ θ₀ j).2]
    ring

/-- Relative-equilibrium invariance of `syncPhase θ₀` and `twistedPhase θ₀` in the engineered
mixed-order phase reduction `slEngineeredMixedPhase`: all three oscillators evolve at identical
speed. -/
theorem slEngineeredMixedPhase_allToAll_sync_and_twisted (p : StuartLandauOscillator)
    (ρ ε η θ₀ : ℝ) (j : Fin 3) :
    slEngineeredMixedPhase p allToAllUnitWeights ρ ε η (syncPhase θ₀) j =
        p.limitCycleFreq + 2 * ε * p.phaseGain * Real.sin (p.phaseShift ρ) +
          η * (-2 * p.limitCycleRadius ^ 2 * p.phaseGain * Real.sin (p.phaseShift 0) +
            2 * p.limitCycleRadius ^ 2 * p.phaseGain * Real.sin (p.phaseShift (2 * ρ))) ∧
      slEngineeredMixedPhase p allToAllUnitWeights ρ ε η (twistedPhase θ₀) j =
        p.limitCycleFreq - ε * p.phaseGain * Real.sin (p.phaseShift ρ) +
          η * (-2 * p.limitCycleRadius ^ 2 * p.phaseGain * Real.sin (p.phaseShift 0) +
            2 * p.limitCycleRadius ^ 2 * p.phaseGain * Real.sin (p.phaseShift (2 * ρ))) := by
  have hasym :
      (fun j k l ↦ -designedAsymWeights allToAllUnitWeights j k l) =
        fun j k l ↦ if j = k ∨ k = l then (0 : ℝ) else -1 := by
    ext j k l; simp only [designedAsymWeights_apply, allToAllUnitWeights_apply]
    split_ifs <;> simp_all
  have hsym :
      designedSymWeights allToAllUnitWeights =
        fun j k l ↦ if j = k ∨ j = l then (0 : ℝ) else 1 := by
    ext j k l; simp only [designedSymWeights_apply, allToAllUnitWeights_apply]
    split_ifs <;> simp_all
  have hasym_eq (θ : Fin 3 → ℝ) (m : Fin 3) :
      slAsymmetricCubicPhase1 p (fun j k l ↦ -designedAsymWeights allToAllUnitWeights j k l) 0 θ m =
        -slAsymmetricCubicPhase1 p (fun _ _ _ ↦ 1) 0 θ m := by
    simp only [slAsymmetricCubicPhase1_apply, hasym]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    refine congrArg (fun x ↦ p.limitCycleRadius ^ 2 * p.phaseGain * x)
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hjk : m ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hkl : k ≠ l := (Finset.mem_erase.mp hl).1.symm
    simp [hjk, hkl]
  have hsym_eq (θ : Fin 3 → ℝ) (m : Fin 3) :
      slSymmetricCubicPhase1 p (designedSymWeights allToAllUnitWeights) (2 * ρ) θ m =
        slSymmetricCubicPhase1 p (fun _ _ _ ↦ 1) (2 * ρ) θ m := by
    simp only [slSymmetricCubicPhase1_def, hsym]
    refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_)
    have hjk : m ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hjl : m ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
    simp [hjk, hjl]
  refine ⟨?_, ?_⟩
  · rw [slEngineeredMixedPhase_apply, slLinearPhase1_allToAll_syncPhase,
      slLinearPhase2_allToAll_syncPhase, hasym_eq, hsym_eq,
      (slAsymmetricCubicPhase1_unit_sync_and_twisted p 0 θ₀ j).1,
      (slSymmetricCubicPhase1_unit_sync_and_twisted p (2 * ρ) θ₀ j).1]
    ring
  · rw [slEngineeredMixedPhase_apply, slLinearPhase1_allToAll_twistedPhase,
      slLinearPhase2_allToAll_twistedPhase, hasym_eq, hsym_eq,
      (slAsymmetricCubicPhase1_unit_sync_and_twisted p 0 θ₀ j).2,
      (slSymmetricCubicPhase1_unit_sync_and_twisted p (2 * ρ) θ₀ j).2]
    ring

end Invariance

/-! ### 3. Full Stuart–Landau Rotating Waves & Reflection Symmetry -/

section RotatingWavesAndSymmetry

/-- Rotating-wave ansatz $z_j(t) = r e^{i(\Omega t + \theta_j)}$ in the full three-oscillator
Stuart–Landau network (Methods line 1444). -/
noncomputable def rotatingWave (r Ω : ℝ) (θ : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℂ :=
  fun j ↦ (r : ℂ) * Complex.exp (Complex.I * ((Ω * t + θ j : ℝ) : ℂ))

lemma rotatingWave_def (r Ω : ℝ) (θ : Fin 3 → ℝ) (t : ℝ) :
    rotatingWave r Ω θ t = fun j ↦ (r : ℂ) * Complex.exp (Complex.I * ((Ω * t + θ j : ℝ) : ℂ)) :=
  rfl

@[simp, grind =]
lemma rotatingWave_apply (r Ω : ℝ) (θ : Fin 3 → ℝ) (t : ℝ) (j : Fin 3) :
    rotatingWave r Ω θ t j = (r : ℂ) * Complex.exp (Complex.I * ((Ω * t + θ j : ℝ) : ℂ)) := rfl

/-- Exact synchronized rotating-wave solution $z_j(t) = r e^{i\Omega t}$ of the full coupled
Stuart–Landau system (`\label{eq:SL}` with `mixedAsymSLCoupling` at
$w = \mathrm{allToAllUnitWeights}$, $w_{\mathrm{asym}} = 1$, $c = -1, d = 0$). -/
theorem hasDerivAt_rotatingWave_mixedAsymSL_syncPhase {p : StuartLandauOscillator}
    (hc : p.c = -1) (hd : p.d = 0) {r ρ ξ ε η : ℝ} (hr : 0 < r)
    (hrad : r ^ 2 = p.a + 2 * ε * Real.cos ρ + 2 * η * r ^ 2 * Real.cos ξ) (t : ℝ) (j : Fin 3) :
    let Ω := p.b + 2 * ε * Real.sin ρ + 2 * η * r ^ 2 * Real.sin ξ
    HasDerivAt (fun s ↦ rotatingWave r Ω (syncPhase 0) s j)
      (stuartLandauNetworkField 3 p (rotatingWave r Ω (syncPhase 0) t) j +
        mixedAsymSLCoupling allToAllUnitWeights (fun _ _ _ ↦ 1) ρ ξ ε η
          (rotatingWave r Ω (syncPhase 0) t) j) t := by
  intro Ω
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((Ω * s + 0 : ℝ) : ℂ))
      (Complex.I * (Ω : ℂ)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Ω * s + 0) Ω t := by
      simpa using ((hasDerivAt_id' t).const_mul Ω).add_const 0
    simpa [mul_comm] using (h1.ofReal_comp).const_mul Complex.I
  have hderiv : HasDerivAt (fun s ↦ rotatingWave r Ω (syncPhase 0) s j)
      ((r : ℂ) * (Complex.exp (Complex.I * ((Ω * t + 0 : ℝ) : ℂ)) * (Complex.I * (Ω : ℂ)))) t :=
    (hlin.cexp).const_mul (r : ℂ)
  refine hderiv.congr_deriv ?_
  have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm Complex.I _,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hconj : star ((r : ℂ) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))) =
      (r : ℂ) * Complex.exp (-Complex.I * ((Ω * t : ℝ) : ℂ)) := by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal]; ring
  have hexp_cancel :
      Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((Ω * t : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hsum_lin :
      (∑ k : Fin 3, (allToAllUnitWeights j k : ℂ) *
          ((r : ℂ) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)))) =
        2 * ((r : ℂ) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))) := by
    fin_cases j <;> (simp [Fin.sum_univ_three, allToAllUnitWeights_apply]; ring)
  have hsum_cub :
      (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
          ((1 : ℝ) : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))) ^ 2 *
            star ((r : ℂ) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)))) =
        2 * ((r : ℂ) ^ 3 * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))) := by
    have hterm :
        ((1 : ℝ) : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))) ^ 2 *
          star ((r : ℂ) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))) =
          (r : ℂ) ^ 3 * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) := by
      rw [hconj, Complex.ofReal_one, one_mul]
      have hre :
          ((r : ℂ) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))) ^ 2 *
              ((r : ℂ) * Complex.exp (-Complex.I * ((Ω * t : ℝ) : ℂ))) =
            (r : ℂ) ^ 3 * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((Ω * t : ℝ) : ℂ))) := by ring
      rw [hre, hexp_cancel, mul_one]
    fin_cases j <;> (simp only [fin3_sum_erase, fin3_sum_erase_erase, hterm]; simp; ring)
  simp only [stuartLandauNetworkField_apply, stuartLandauField_def, mixedAsymSLCoupling_apply,
    linearSLCoupling_apply, asymmetricCubicSLCoupling_apply, rotatingWave_apply, syncPhase_apply,
    add_zero, hc, hd, hnorm, hsum_lin, hsum_cub]
  have heul_r : Complex.exp (Complex.I * (ρ : ℂ)) =
      (Real.cos ρ : ℂ) + (Real.sin ρ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have heul_x : Complex.exp (Complex.I * (ξ : ℂ)) =
      (Real.cos ξ : ℂ) + (Real.sin ξ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [heul_r, heul_x]
  have hradC : ((r ^ 2 : ℝ) : ℂ) =
      (p.a : ℂ) + 2 * (ε : ℂ) * (Real.cos ρ : ℂ) +
        2 * (η : ℂ) * (r : ℂ) ^ 2 * (Real.cos ξ : ℂ) := by
    exact_mod_cast hrad
  set E := Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))
  push_cast at hradC ⊢
  dsimp only [Ω]
  push_cast
  linear_combination (r : ℂ) * E * hradC

/-- Exact twisted rotating-wave solution $z_j(t) = r e^{i(\Omega t + 2\pi j/3)}$ of the full
coupled Stuart–Landau system (`\label{eq:SL}` with `mixedAsymSLCoupling` at
$w = \mathrm{allToAllUnitWeights}$, $w_{\mathrm{asym}} = 1$, $c = -1, d = 0$, Methods line 1444). -/
theorem hasDerivAt_rotatingWave_mixedAsymSL_twistedPhase {p : StuartLandauOscillator}
    (hc : p.c = -1) (hd : p.d = 0) {r ρ ξ ε η : ℝ} (hr : 0 < r)
    (hrad : r ^ 2 = p.a - ε * Real.cos ρ + 2 * η * r ^ 2 * Real.cos ξ) (t : ℝ) (j : Fin 3) :
    let Ω := p.b - ε * Real.sin ρ + 2 * η * r ^ 2 * Real.sin ξ
    HasDerivAt (fun s ↦ rotatingWave r Ω (twistedPhase 0) s j)
      (stuartLandauNetworkField 3 p (rotatingWave r Ω (twistedPhase 0) t) j +
        mixedAsymSLCoupling allToAllUnitWeights (fun _ _ _ ↦ 1) ρ ξ ε η
          (rotatingWave r Ω (twistedPhase 0) t) j) t := by
  intro Ω
  let θ := twistedPhase 0
  let z (m : Fin 3) : ℂ := (r : ℂ) * Complex.exp (Complex.I * ((Ω * t + θ m : ℝ) : ℂ))
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((Ω * s + θ j : ℝ) : ℂ))
      (Complex.I * (Ω : ℂ)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Ω * s + θ j) Ω t := by
      simpa using ((hasDerivAt_id' t).const_mul Ω).add_const (θ j)
    simpa [mul_comm] using (h1.ofReal_comp).const_mul Complex.I
  have hderiv : HasDerivAt (fun s ↦ rotatingWave r Ω θ s j)
      ((r : ℂ) * (Complex.exp (Complex.I * ((Ω * t + θ j : ℝ) : ℂ)) * (Complex.I * (Ω : ℂ)))) t :=
    (hlin.cexp).const_mul (r : ℂ)
  refine hderiv.congr_deriv ?_
  have hnorm : ‖z j‖ = r := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm Complex.I _,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hconj (m : Fin 3) :
      star (z m) = (r : ℂ) * Complex.exp (-Complex.I * ((Ω * t + θ m : ℝ) : ℂ)) := by
    dsimp [z]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
  set E := Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))
  have hz_split (m : Fin 3) :
      z m = (r : ℂ) * E * Complex.exp (Complex.I * ((θ m : ℝ) : ℂ)) := by
    dsimp [z, E]; rw [mul_assoc]; congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsum_lin : (∑ k : Fin 3, (allToAllUnitWeights j k : ℂ) * z k) = -z j := by
    have hthirds := cexp_thirds_sum
    fin_cases j
    · simp only [Fin.zero_eta, Fin.sum_univ_three, allToAllUnitWeights_apply, Fin.isValue,
        ↓reduceIte, Complex.ofReal_zero, zero_mul, zero_add, Fin.reduceEq, Complex.ofReal_one,
        one_mul, hz_split, θ, twistedPhase_zero, twistedPhase_one, twistedPhase_two,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      linear_combination (r : ℂ) * E * hthirds
    · simp only [Fin.mk_one, Fin.sum_univ_three, allToAllUnitWeights_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
        zero_add, add_zero, hz_split, θ, twistedPhase_zero, twistedPhase_one, twistedPhase_two,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      linear_combination (r : ℂ) * E * hthirds
    · simp only [Fin.reduceFinMk, Fin.sum_univ_three, allToAllUnitWeights_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
        zero_add, add_zero, hz_split, θ, twistedPhase_zero, twistedPhase_one, twistedPhase_two,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      linear_combination (r : ℂ) * E * hthirds
  have hexp_add2pi (x : ℝ) :
      Complex.exp (Complex.I * ((x + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (x : ℂ)) := by
    have h : Complex.I * ((x + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (x : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hexp_sub2pi (x : ℝ) :
      Complex.exp (Complex.I * ((x - 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (x : ℂ)) := by
    have h : Complex.I * ((x - 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (x : ℂ) - 2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hmon (k l : Fin 3) :
      ((1 : ℝ) : ℂ) * z k ^ 2 * star (z l) =
        (r : ℂ) ^ 3 * Complex.exp (Complex.I * ((Ω * t + (2 * θ k - θ l) : ℝ) : ℂ)) := by
    rw [hconj]; dsimp [z]; rw [one_mul, sq]
    have he :
        Complex.exp (Complex.I * ((Ω * t + θ k : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((Ω * t + θ k : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((Ω * t + θ l : ℝ) : ℂ))) =
          Complex.exp (Complex.I * ((Ω * t + (2 * θ k - θ l) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc
      (r : ℂ) * Complex.exp (Complex.I * ((Ω * t + θ k : ℝ) : ℂ)) *
          ((r : ℂ) * Complex.exp (Complex.I * ((Ω * t + θ k : ℝ) : ℂ))) *
          ((r : ℂ) * Complex.exp (-Complex.I * ((Ω * t + θ l : ℝ) : ℂ)))
        = (r : ℂ) ^ 3 *
            (Complex.exp (Complex.I * ((Ω * t + θ k : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((Ω * t + θ k : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((Ω * t + θ l : ℝ) : ℂ)))) := by ring
      _ = (r : ℂ) ^ 3 * Complex.exp (Complex.I * ((Ω * t + (2 * θ k - θ l) : ℝ) : ℂ)) := by
            rw [he]
  have hsum_cub :
      (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
          ((1 : ℝ) : ℂ) * z k ^ 2 * star (z l)) = 2 * ((r : ℂ) ^ 2 * z j) := by
    fin_cases j
    · simp only [Fin.zero_eta]
      have he0 : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
      have he01 : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide
      have he02 : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
      rw [he0, Finset.sum_pair (by decide), he01, he02,
        Finset.sum_singleton, Finset.sum_singleton, hmon, hmon]
      simp only [θ, twistedPhase_zero, twistedPhase_one, twistedPhase_two, z]
      have ha1 : Ω * t + (2 * (0 + 2 * Real.pi / 3) - (0 + 4 * Real.pi / 3)) =
          Ω * t + 0 := by ring
      have ha2 : Ω * t + (2 * (0 + 4 * Real.pi / 3) - (0 + 2 * Real.pi / 3)) =
          (Ω * t + 0) + 2 * Real.pi := by ring
      rw [ha1, ha2, hexp_add2pi]; ring
    · simp only [Fin.mk_one]
      have he1 : (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} := by decide
      have he10 : ({0, 2} : Finset (Fin 3)).erase 0 = {2} := by decide
      have he12 : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
      rw [he1, Finset.sum_pair (by decide), he10, he12,
        Finset.sum_singleton, Finset.sum_singleton, hmon, hmon]
      simp only [θ, twistedPhase_zero, twistedPhase_one, twistedPhase_two, z]
      have ha1 : Ω * t + (2 * 0 - (0 + 4 * Real.pi / 3)) =
          (Ω * t + (0 + 2 * Real.pi / 3)) - 2 * Real.pi := by ring
      have ha2 : Ω * t + (2 * (0 + 4 * Real.pi / 3) - 0) =
          (Ω * t + (0 + 2 * Real.pi / 3)) + 2 * Real.pi := by ring
      rw [ha1, ha2, hexp_sub2pi, hexp_add2pi]; ring
    · simp only [Fin.reduceFinMk]
      have he2 : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
      have he20 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
      have he21 : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
      rw [he2, Finset.sum_pair (by decide), he20, he21,
        Finset.sum_singleton, Finset.sum_singleton, hmon, hmon]
      simp only [θ, twistedPhase_zero, twistedPhase_one, twistedPhase_two, z]
      have ha1 : Ω * t + (2 * 0 - (0 + 2 * Real.pi / 3)) =
          (Ω * t + (0 + 4 * Real.pi / 3)) - 2 * Real.pi := by ring
      have ha2 : Ω * t + (2 * (0 + 2 * Real.pi / 3) - 0) =
          Ω * t + (0 + 4 * Real.pi / 3) := by ring
      rw [ha1, ha2, hexp_sub2pi]; ring
  have hrot_eq : rotatingWave r Ω (twistedPhase 0) t = z := rfl
  rw [hrot_eq]
  simp only [stuartLandauNetworkField_apply, stuartLandauField_def, mixedAsymSLCoupling_apply,
    linearSLCoupling_apply, asymmetricCubicSLCoupling_apply, hc, hd, hnorm, hsum_lin, hsum_cub]
  have heul_r : Complex.exp (Complex.I * (ρ : ℂ)) =
      (Real.cos ρ : ℂ) + (Real.sin ρ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have heul_x : Complex.exp (Complex.I * (ξ : ℂ)) =
      (Real.cos ξ : ℂ) + (Real.sin ξ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [heul_r, heul_x]
  have hradC : ((r ^ 2 : ℝ) : ℂ) =
      (p.a : ℂ) - (ε : ℂ) * (Real.cos ρ : ℂ) +
        2 * (η : ℂ) * (r : ℂ) ^ 2 * (Real.cos ξ : ℂ) := by
    exact_mod_cast hrad
  have hΩC : (Ω : ℂ) =
      (p.b : ℂ) - (ε : ℂ) * (Real.sin ρ : ℂ) +
        2 * (η : ℂ) * (r : ℂ) ^ 2 * (Real.sin ξ : ℂ) := by
    exact_mod_cast (rfl : Ω = p.b - ε * Real.sin ρ + 2 * η * r ^ 2 * Real.sin ξ)
  dsimp only [z, θ]
  set Ej := Complex.exp (Complex.I * ((Ω * t + twistedPhase 0 j : ℝ) : ℂ))
  push_cast at hradC hΩC ⊢
  linear_combination (r : ℂ) * Ej * hradC + (r : ℂ) * Complex.I * Ej * hΩC

/-- Reflection symmetry under $\varrho \mapsto -\varrho$ (Results line 460, Methods line 1448):
negating $(\varrho, \theta) \mapsto (-\varrho, -\theta)$ negates the straight-isochron first-order
and second-order linear interaction velocities. -/
theorem slLinearPhase_neg_rho_neg_theta {p : StuartLandauOscillator} (hd : p.d = 0)
    (w : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (θ : Fin 3 → ℝ) :
    slLinearPhase1 p w (-ρ) (-θ) = -slLinearPhase1 p w ρ θ ∧
      slLinearPhase2 p w (-ρ) (-θ) = -slLinearPhase2 p w ρ θ := by
  refine ⟨?_, ?_⟩
  · ext j; simp only [slLinearPhase1_of_d_eq_zero hd, Pi.neg_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show -ρ + -θ k - -θ j = -(ρ + θ k - θ j) by ring, Real.sin_neg]; ring
  · ext j
    simp only [slLinearPhase2_apply, slMotifDiagC_def, slMotifPathC_def, slMotifDiagD_def,
      slMotifSymD_def, Pi.neg_apply]
    have hc1 (a b : ℝ) : Real.sin (2 * -ρ) + Real.sin (2 * (-b - -a)) =
        -(Real.sin (2 * ρ) + Real.sin (2 * (b - a))) := by
      rw [show 2 * -ρ = -(2 * ρ) by ring, show 2 * (-b - -a) = -(2 * (b - a)) by ring,
        Real.sin_neg, Real.sin_neg]; ring
    have hc2 (a b c : ℝ) : Real.sin (-c - -a + 2 * -ρ) + Real.sin (2 * -b - -c - -a) =
        -(Real.sin (c - a + 2 * ρ) + Real.sin (2 * b - c - a)) := by
      rw [show -c - -a + 2 * -ρ = -(c - a + 2 * ρ) by ring,
        show 2 * -b - -c - -a = -(2 * b - c - a) by ring, Real.sin_neg, Real.sin_neg]; ring
    have hd1 (a b : ℝ) : Real.sin (2 * (-b - -a) + 2 * -ρ) =
        -Real.sin (2 * (b - a) + 2 * ρ) := by
      rw [show 2 * (-b - -a) + 2 * -ρ = -(2 * (b - a) + 2 * ρ) by ring, Real.sin_neg]
    have hd2 (a b c : ℝ) : Real.sin (-b + -c - 2 * -a + 2 * -ρ) =
        -Real.sin (b + c - 2 * a + 2 * ρ) := by
      rw [show -b + -c - 2 * -a + 2 * -ρ = -(b + c - 2 * a + 2 * ρ) by ring, Real.sin_neg]
    simp_rw [hc1, hc2, hd1, hd2, mul_neg, Finset.sum_neg_distrib]
    ring

end RotatingWavesAndSymmetry

/-! ### 4. Transverse Jacobian & Linear Stability / Bistability Theorems -/

section TransverseStability

/-- First basis vector $e_1 = (1, -1, 0)$ of the two-dimensional zero-sum subspace transverse to
the neutral uniform phase-shift direction $(1, 1, 1)$ (Methods line 1443). -/
def transverseBasis1 : Fin 3 → ℝ := ![1, -1, 0]

lemma transverseBasis1_def : transverseBasis1 = ![1, -1, 0] := rfl

/-- Second basis vector $e_2 = (0, 1, -1)$ of the two-dimensional zero-sum subspace transverse to
the neutral uniform phase-shift direction $(1, 1, 1)$ (Methods line 1443). -/
def transverseBasis2 : Fin 3 → ℝ := ![0, 1, -1]

lemma transverseBasis2_def : transverseBasis2 = ![0, 1, -1] := rfl

/-- Trace of the $2 \times 2$ Jacobian of $f$ restricted to the zero-sum subspace
$\{v_0 + v_1 + v_2 = 0\}$ in the basis $(e_1, e_2)$. -/
noncomputable def transverseTrace (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (θ : Fin 3 → ℝ) : ℝ :=
  (fderiv ℝ f θ transverseBasis1) 0 - (fderiv ℝ f θ transverseBasis2) 2

lemma transverseTrace_def (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (θ : Fin 3 → ℝ) :
    transverseTrace f θ = (fderiv ℝ f θ transverseBasis1) 0 - (fderiv ℝ f θ transverseBasis2) 2 :=
  rfl

/-- Determinant of the $2 \times 2$ Jacobian of $f$ restricted to the zero-sum subspace
$\{v_0 + v_1 + v_2 = 0\}$ in the basis $(e_1, e_2)$. -/
noncomputable def transverseDet (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (θ : Fin 3 → ℝ) : ℝ :=
  (fderiv ℝ f θ transverseBasis1) 0 * (-(fderiv ℝ f θ transverseBasis2) 2) -
    (fderiv ℝ f θ transverseBasis2) 0 * (-(fderiv ℝ f θ transverseBasis1) 2)

lemma transverseDet_def (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (θ : Fin 3 → ℝ) :
    transverseDet f θ =
      (fderiv ℝ f θ transverseBasis1) 0 * (-(fderiv ℝ f θ transverseBasis2) 2) -
        (fderiv ℝ f θ transverseBasis2) 0 * (-(fderiv ℝ f θ transverseBasis1) 2) :=
  rfl

/-- Routh–Hurwitz linear stability of the $2 \times 2$ transverse Jacobian (both transverse
eigenvalues have strictly negative real part). -/
def IsTransverseLinearlyStable (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (θ : Fin 3 → ℝ) : Prop :=
  transverseTrace f θ < 0 ∧ 0 < transverseDet f θ

/-- Any shift-invariant differentiable vector field $f(\theta + \alpha\mathbf{1}) = f(\theta)$ has
the uniform phase-shift direction $(1, 1, 1)$ in the kernel of $\mathrm{d}f(\theta)$
(Methods line 1443). -/
theorem neutralShift_mem_ker_fderiv {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {θ : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f θ) (hshift : ∀ α : ℝ, f (fun j ↦ θ j + α) = f θ) :
    fderiv ℝ f θ (fun _ ↦ 1) = 0 := by
  let v : Fin 3 → ℝ := fun _ ↦ 1
  have hline : HasDerivAt (fun s : ℝ ↦ θ + s • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
  have hF0 : HasFDerivAt f (fderiv ℝ f θ) (θ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  have hshift' : ∀ s : ℝ, f (θ + s • v) = f θ := fun s ↦ by
    have heq : θ + s • v = fun j ↦ θ j + s := by ext j; simp [v]
    rw [heq]; exact hshift s
  have hconst : HasDerivAt (fun s : ℝ ↦ f (θ + s • v)) 0 0 :=
    (hasDerivAt_const 0 (f θ)).congr_of_eventuallyEq (Eventually.of_forall hshift')
  exact (hF0.comp_hasDerivAt 0 hline).unique hconst

private lemma hasDerivAt_coord_line {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf : ∀ θ, DifferentiableAt ℝ f θ) (θ v : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ f (θ + s • v) j) ((fderiv ℝ f θ v) j) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ θ + s • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
  have hF0 : HasFDerivAt f (fderiv ℝ f θ) (θ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using (hf θ).hasFDerivAt
  have hj : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (f (θ + (0 : ℝ) • v)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (hj.comp (0 : ℝ) (hF0.comp (0 : ℝ) hline)).hasDerivAt

private lemma fderiv_coord_eq_of_hasDerivAt {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {θ v : Fin 3 → ℝ}
    {j : Fin 3} {d : ℝ} (hf : DifferentiableAt ℝ f θ)
    (hd : HasDerivAt (fun s : ℝ ↦ f (θ + s • v) j) d 0) :
    (fderiv ℝ f θ v) j = d := by
  have hline : HasDerivAt (fun s : ℝ ↦ θ + s • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
  have hF0 : HasFDerivAt f (fderiv ℝ f θ) (θ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (θ + s • v) j) ((fderiv ℝ f θ v) j) 0 := by
    have hj : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (f (θ + (0 : ℝ) • v)) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hj.comp (0 : ℝ) (hF0.comp (0 : ℝ) hline)).hasDerivAt
  exact hcomp.unique hd

private lemma differentiableAt_slLinearPhase1 (p : StuartLandauOscillator)
    (w : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (θ : Fin 3 → ℝ) :
    DifferentiableAt ℝ (slLinearPhase1 p w ρ) θ := by
  refine differentiableAt_pi.mpr fun j ↦ ?_
  have hp (m : Fin 3) : DifferentiableAt ℝ (fun ϑ : Fin 3 → ℝ ↦ ϑ m) θ :=
    differentiableAt_pi.mp differentiableAt_id m
  have h1 : DifferentiableAt ℝ (fun ϑ : Fin 3 → ℝ ↦
      ∑ k : Fin 3, w j k * Real.sin (ρ + ϑ k - ϑ j)) θ := by
    refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.const_mul ?_ _
    exact (Real.differentiable_sin.differentiableAt).comp θ
      (((differentiableAt_const (ρ : ℝ)).fun_add (hp k)).fun_sub (hp j))
  have h2 : DifferentiableAt ℝ (fun ϑ : Fin 3 → ℝ ↦
      ∑ k : Fin 3, w j k * Real.cos (ρ + ϑ k - ϑ j)) θ := by
    refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.const_mul ?_ _
    exact (Real.differentiable_cos.differentiableAt).comp θ
      (((differentiableAt_const (ρ : ℝ)).fun_add (hp k)).fun_sub (hp j))
  simpa only [slLinearPhase1_apply] using h1.fun_sub (h2.const_mul (p.d / p.c))

/-- Exact directional derivative of straight-isochron first-order linear phase dynamics
`slLinearPhase1` on `allToAllUnitWeights`. -/
theorem fderiv_slLinearPhase1_allToAll {p : StuartLandauOscillator} (hd : p.d = 0) (ρ : ℝ)
    (θ v : Fin 3 → ℝ) (j : Fin 3) :
    (fderiv ℝ (slLinearPhase1 p allToAllUnitWeights ρ) θ v) j =
      ∑ k ∈ Finset.univ.erase j, Real.cos (θ k - θ j + ρ) * (v k - v j) := by
  refine fderiv_coord_eq_of_hasDerivAt
    (differentiableAt_slLinearPhase1 p allToAllUnitWeights ρ θ) ?_
  have heq : (fun s : ℝ ↦ slLinearPhase1 p allToAllUnitWeights ρ (θ + s • v) j) =
      fun s : ℝ ↦ ∑ k ∈ Finset.univ.erase j,
        Real.sin (ρ + (θ k + s * v k) - (θ j + s * v j)) := by
    ext s
    rw [slLinearPhase1_of_d_eq_zero hd, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [allToAllUnitWeights_apply, ↓reduceIte, zero_mul, zero_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      simp [hne]
  rw [heq]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have harg : HasDerivAt (fun s : ℝ ↦ ρ + (θ k + s * v k) - (θ j + s * v j)) (v k - v j) 0 := by
    have hk : HasDerivAt (fun s : ℝ ↦ θ k + s * v k) (v k) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v k)).const_add (θ k)
    have hj : HasDerivAt (fun s : ℝ ↦ θ j + s * v j) (v j) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_add (θ j)
    exact (hk.const_add ρ).fun_sub hj
  refine harg.sin.congr_deriv ?_
  congr 2; ring

/-- Exact transverse Jacobian trace and determinant of the first-order Kuramoto–Sakaguchi model at
`syncPhase 0` and `twistedPhase 0`, proving absence of bistability and exact stability transition
at $\varrho = \pi / 2$ (`\label{fig:phase_diagram}`, Results line 527). -/
theorem firstOrder_transverse_stability {p : StuartLandauOscillator} (hd : p.d = 0) (ρ ε : ℝ) :
    let f1 : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun θ j ↦ p.limitCycleFreq + ε * slLinearPhase1 p allToAllUnitWeights ρ θ j
    transverseTrace f1 (syncPhase 0) = -6 * ε * Real.cos ρ ∧
      transverseDet f1 (syncPhase 0) = 9 * ε ^ 2 * Real.cos ρ ^ 2 ∧
      transverseTrace f1 (twistedPhase 0) = 3 * ε * Real.cos ρ ∧
      transverseDet f1 (twistedPhase 0) = (9 / 4 : ℝ) * ε ^ 2 := by
  intro f1
  have hdiff (θ : Fin 3 → ℝ) : DifferentiableAt ℝ f1 θ :=
    differentiableAt_pi.mpr fun j ↦
      (differentiableAt_const (p.limitCycleFreq : ℝ)).fun_add
        ((differentiableAt_pi.mp (differentiableAt_slLinearPhase1 p _ ρ θ) j).const_mul ε)
  have hfderiv (θ v : Fin 3 → ℝ) (j : Fin 3) :
      (fderiv ℝ f1 θ v) j = ε * (fderiv ℝ (slLinearPhase1 p allToAllUnitWeights ρ) θ v) j := by
    refine fderiv_coord_eq_of_hasDerivAt (hdiff θ) ?_
    have hj := hasDerivAt_coord_line (differentiableAt_slLinearPhase1 p allToAllUnitWeights ρ) θ v j
    simpa only [f1] using (hj.const_mul ε).const_add p.limitCycleFreq
  have hs_e1_0 : (fderiv ℝ f1 (syncPhase 0) transverseBasis1) 0 = -3 * ε * Real.cos ρ := by
    rw [hfderiv, fderiv_slLinearPhase1_allToAll hd]
    have he0 : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
    rw [he0, Finset.sum_pair (by decide)]
    simp [syncPhase_apply, transverseBasis1]; ring
  have hs_e1_2 : (fderiv ℝ f1 (syncPhase 0) transverseBasis1) 2 = 0 := by
    rw [hfderiv, fderiv_slLinearPhase1_allToAll hd]
    have he2 : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
    rw [he2, Finset.sum_pair (by decide)]
    simp [syncPhase_apply, transverseBasis1]
  have hs_e2_0 : (fderiv ℝ f1 (syncPhase 0) transverseBasis2) 0 = 0 := by
    rw [hfderiv, fderiv_slLinearPhase1_allToAll hd]
    have he0 : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
    rw [he0, Finset.sum_pair (by decide)]
    simp [syncPhase_apply, transverseBasis2]
  have hs_e2_2 : (fderiv ℝ f1 (syncPhase 0) transverseBasis2) 2 = 3 * ε * Real.cos ρ := by
    rw [hfderiv, fderiv_slLinearPhase1_allToAll hd]
    have he2 : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
    rw [he2, Finset.sum_pair (by decide)]
    simp [syncPhase_apply, transverseBasis2]; ring
  let cp := Real.cos (2 * Real.pi / 3 + ρ)
  let cm := Real.cos (4 * Real.pi / 3 + ρ)
  have hb10 : transverseBasis1 0 = 1 := rfl
  have hb11 : transverseBasis1 1 = -1 := rfl
  have hb12 : transverseBasis1 2 = 0 := rfl
  have hb20 : transverseBasis2 0 = 0 := rfl
  have hb21 : transverseBasis2 1 = 1 := rfl
  have hb22 : transverseBasis2 2 = -1 := rfl
  have ht_e1_0 : (fderiv ℝ f1 (twistedPhase 0) transverseBasis1) 0 = ε * (-2 * cp - cm) := by
    rw [hfderiv, fderiv_slLinearPhase1_allToAll hd]
    have he0 : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
    rw [he0, Finset.sum_pair (by decide)]
    simp only [twistedPhase_zero, twistedPhase_one, twistedPhase_two, hb10, hb11, hb12,
      zero_add, sub_zero, cp, cm]
    ring
  have ht_e1_2 : (fderiv ℝ f1 (twistedPhase 0) transverseBasis1) 2 = ε * (cp - cm) := by
    rw [hfderiv, fderiv_slLinearPhase1_allToAll hd]
    have he2 : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
    rw [he2, Finset.sum_pair (by decide)]
    simp only [twistedPhase_zero, twistedPhase_one, twistedPhase_two, hb10, hb11, hb12,
      zero_add, cp, cm]
    have ha1 : 0 - 4 * Real.pi / 3 + ρ = (2 * Real.pi / 3 + ρ) - 2 * Real.pi := by ring
    have ha2 : 2 * Real.pi / 3 - 4 * Real.pi / 3 + ρ =
        (4 * Real.pi / 3 + ρ) - 2 * Real.pi := by ring
    rw [ha1, ha2, Real.cos_sub_two_pi, Real.cos_sub_two_pi]; ring
  have ht_e2_0 : (fderiv ℝ f1 (twistedPhase 0) transverseBasis2) 0 = ε * (cp - cm) := by
    rw [hfderiv, fderiv_slLinearPhase1_allToAll hd]
    have he0 : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
    rw [he0, Finset.sum_pair (by decide)]
    simp only [twistedPhase_zero, twistedPhase_one, twistedPhase_two, hb20, hb21, hb22,
      zero_add, sub_zero, cp, cm]
    ring
  have ht_e2_2 : (fderiv ℝ f1 (twistedPhase 0) transverseBasis2) 2 = ε * (cp + 2 * cm) := by
    rw [hfderiv, fderiv_slLinearPhase1_allToAll hd]
    have he2 : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
    rw [he2, Finset.sum_pair (by decide)]
    simp only [twistedPhase_zero, twistedPhase_one, twistedPhase_two, hb20, hb21, hb22,
      zero_add, cp, cm]
    have ha1 : 0 - 4 * Real.pi / 3 + ρ = (2 * Real.pi / 3 + ρ) - 2 * Real.pi := by ring
    have ha2 : 2 * Real.pi / 3 - 4 * Real.pi / 3 + ρ =
        (4 * Real.pi / 3 + ρ) - 2 * Real.pi := by ring
    rw [ha1, ha2, Real.cos_sub_two_pi, Real.cos_sub_two_pi]; ring
  have hcp_cm : cp + cm = -Real.cos ρ := cos_shift_thirds ρ
  have hcp_sub_cm : cp - cm = -Real.sqrt 3 * Real.sin ρ := by
    dsimp [cp, cm]
    rw [Real.cos_add, Real.cos_add, sin_two_pi_div_three_val, cos_two_pi_div_three_val,
      sin_four_pi_div_three_val, cos_four_pi_div_three_val]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [transverseTrace, hs_e1_0, hs_e2_2]; ring
  · simp only [transverseDet, hs_e1_0, hs_e1_2, hs_e2_0, hs_e2_2]; ring
  · simp only [transverseTrace, ht_e1_0, ht_e2_2]
    linear_combination -3 * ε * hcp_cm
  · simp only [transverseDet, ht_e1_0, ht_e1_2, ht_e2_0, ht_e2_2]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    have htrig : Real.cos ρ ^ 2 + Real.sin ρ ^ 2 = 1 := Real.cos_sq_add_sin_sq ρ
    have hcomb : 3 * (cp + cm) ^ 2 + (cp - cm) ^ 2 = 3 := by
      rw [hcp_cm, hcp_sub_cm]
      linear_combination 3 * htrig + Real.sin ρ ^ 2 * hsq3
    linear_combination (3 / 4 : ℝ) * ε ^ 2 * hcomb

/-- Absence of bistability in the first-order Kuramoto–Sakaguchi model (Results line 527):
for all $(\varrho, \varepsilon) \in \mathbb{R}^2$, `syncPhase 0` and `twistedPhase 0` cannot be
simultaneously linearly stable. -/
theorem firstOrder_no_bistability {p : StuartLandauOscillator} (hd : p.d = 0) (ρ ε : ℝ) :
    let f1 : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun θ j ↦ p.limitCycleFreq + ε * slLinearPhase1 p allToAllUnitWeights ρ θ j
    ¬(IsTransverseLinearlyStable f1 (syncPhase 0) ∧
      IsTransverseLinearlyStable f1 (twistedPhase 0)) := by
  intro f1 ⟨⟨hs, _⟩, ⟨ht, _⟩⟩
  obtain ⟨hts, _, htt, _⟩ := firstOrder_transverse_stability hd ρ ε
  rw [hts] at hs; rw [htt] at ht
  linarith

end TransverseStability

end Papers.arxiv_2609_20632
