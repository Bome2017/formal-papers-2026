/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarong Deng, Liu Chang, Quanshun Yang,
   "Single-Chord Augmentation of Weighted Cycles for Algebraic Connectivity and Network
   Coherence", arXiv:2605.24479, https://arxiv.org/abs/2605.24479. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24479.PeriodicEmbedding

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial

/-!
# Circle First-Harmonic Spectral Gap, 1D Sobolev Sup Bound, and Shifted Sinusoidal Modes

Circle first-harmonic orthogonal projection and spectral gap (`\label{lem:circle_gap_disc}`),
1D periodic $W^{1,1}$/$H^1$ supremum inequality, and orthonormal phase-shifted first-harmonic
sinusoidal modes for `\label{thm:fiedler-sine}` and `\label{cor:second-cosine}`.

## Main declarations (in `Papers.«arxiv-2605.24479»`)

* `firstHarmonicProj`, `firstHarmonicCosMode`, `firstHarmonicSinMode`, `firstHarmonicSubspace`,
  `firstHarmonicSubspaceL2`, `starProjection_firstHarmonicSubspace`,
  `starProjection_firstHarmonicSubspaceL2`, `circle_spectral_gap`,
  `periodicGradEnergy_sub_firstHarmonicProj`
* `abs_le_inv_mul_integral_abs_add_integral_abs`, `abs_le_periodic_sobolev_sup`,
  `exists_phase_sign_of_firstHarmonic`, `shiftedSinMode`, `shiftedCosMode`,
  `orthonormal_shiftedModes`

## Source correspondence

* `Manuscript_0521.tex`:
  * `\label{lem:circle_gap_disc}`: `firstHarmonicProj`, `firstHarmonicCosMode`,
    `firstHarmonicSinMode`, `firstHarmonicSubspace`, `circle_spectral_gap`,
    `periodicGradEnergy_sub_firstHarmonicProj`.
  * `\label{thm:fiedler-sine}`, `\label{cor:second-cosine}`: `abs_le_periodic_sobolev_sup`,
    `exists_phase_sign_of_firstHarmonic`, `shiftedSinMode`, `shiftedCosMode`,
    `orthonormal_shiftedModes`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2605_24479

/-! ### 1. Continuous Spectral Gap on the Circle -/

section SpectralGap

/-- First-harmonic Fourier projection on `UnitAddTorus.PeriodicSobolev 1 S 1` keeping only
frequencies `k 0 = 1` and `k 0 = -1`. -/
def firstHarmonicProj (S : ℝ) [Fact (0 < S)] :
    UnitAddTorus.PeriodicSobolev 1 S 1 →L[ℝ] UnitAddTorus.PeriodicSobolev 1 S 1 :=
  UnitAddTorus.periodicMultiplierCLM (d := 1) (L := S) (m := 1) (s := 0)
    (fun k ↦ if k 0 = 1 ∨ k 0 = -1 then 1 else 0)
    (fun k ↦ by
      simp only [Pi.neg_apply]
      by_cases h1 : k 0 = 1
      · simp [h1]
      · by_cases hm1 : k 0 = -1
        · simp [hm1]
        · have hne1 : -k 0 ≠ 1 := by omega
          have hnem1 : -k 0 ≠ -1 := by omega
          simp [h1, hm1, hne1, hnem1])
    ⟨1, fun k ↦ by split_ifs <;> norm_num⟩

/-- Cosine Fourier coefficients of `firstHarmonicProj S g`. -/
@[simp, grind =]
theorem torusCosCoeff_firstHarmonicProj {S : ℝ} [Fact (0 < S)]
    (g : UnitAddTorus.PeriodicSobolev 1 S 1) (k : Fin 1 → ℤ) :
    UnitAddTorus.torusCosCoeff (firstHarmonicProj S g).val k =
      if k 0 = 1 ∨ k 0 = -1 then UnitAddTorus.torusCosCoeff g.val k else 0 := by
  unfold firstHarmonicProj; rw [UnitAddTorus.torusCosCoeff_periodicMultiplierCLM]
  split_ifs <;> simp

/-- Sine Fourier coefficients of `firstHarmonicProj S g`. -/
@[simp, grind =]
theorem torusSinCoeff_firstHarmonicProj {S : ℝ} [Fact (0 < S)]
    (g : UnitAddTorus.PeriodicSobolev 1 S 1) (k : Fin 1 → ℤ) :
    UnitAddTorus.torusSinCoeff (firstHarmonicProj S g).val k =
      if k 0 = 1 ∨ k 0 = -1 then UnitAddTorus.torusSinCoeff g.val k else 0 := by
  unfold firstHarmonicProj; rw [UnitAddTorus.torusSinCoeff_periodicMultiplierCLM]
  split_ifs <;> simp

/-- Fundamental cosine mode `t ↦ cos (2π t / S)` in `UnitAddTorus.PeriodicSobolev 1 S 1`. -/
def firstHarmonicCosMode (S : ℝ) [hS : Fact (0 < S)] : UnitAddTorus.PeriodicSobolev 1 S 1 :=
  let f : ℝ → ℝ := fun t ↦ Real.cos (2 * Real.pi * t / S)
  let f' : ℝ → ℝ := fun t ↦ -(2 * Real.pi / S) * Real.sin (2 * Real.pi * t / S)
  have hf' : Continuous f' := by dsimp [f']; fun_prop
  toPeriodicSobolev (f := f) (f' := f') (Continuous.continuousOn (by dsimp [f]; fun_prop))
    (by
      dsimp [f]; rw [show 2 * Real.pi * 0 / S = 0 by ring,
        show 2 * Real.pi * S / S = 2 * Real.pi by field_simp [hS.out.ne'],
        Real.cos_zero, Real.cos_two_pi])
    (hf'.intervalIntegrable 0 S) ((hf'.pow 2).intervalIntegrable 0 S) fun a b _ _ ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t / S) (2 * Real.pi / S) t := by
          simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const S
        simpa [f, f', mul_comm, neg_mul] using hd.cos) (hf'.intervalIntegrable a b)).symm

/-- Fundamental sine mode `t ↦ sin (2π t / S)` in `UnitAddTorus.PeriodicSobolev 1 S 1`. -/
def firstHarmonicSinMode (S : ℝ) [hS : Fact (0 < S)] : UnitAddTorus.PeriodicSobolev 1 S 1 :=
  let f : ℝ → ℝ := fun t ↦ Real.sin (2 * Real.pi * t / S)
  let f' : ℝ → ℝ := fun t ↦ (2 * Real.pi / S) * Real.cos (2 * Real.pi * t / S)
  have hf' : Continuous f' := by dsimp [f']; fun_prop
  toPeriodicSobolev (f := f) (f' := f') (Continuous.continuousOn (by dsimp [f]; fun_prop))
    (by
      dsimp [f]; rw [show 2 * Real.pi * 0 / S = 0 by ring,
        show 2 * Real.pi * S / S = 2 * Real.pi by field_simp [hS.out.ne'],
        Real.sin_zero, Real.sin_two_pi])
    (hf'.intervalIntegrable 0 S) ((hf'.pow 2).intervalIntegrable 0 S) fun a b _ _ ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t / S) (2 * Real.pi / S) t := by
          simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const S
        simpa [f, f', mul_comm] using hd.sin) (hf'.intervalIntegrable a b)).symm

private lemma intervalIntegrable_fourier_div (S : ℝ) (m : ℤ) :
    IntervalIntegrable (fun t : ℝ ↦ fourier m ((t / S : ℝ) : UnitAddCircle))
      MeasureTheory.volume 0 S :=
  ((fourier m).continuous.comp
    ((AddCircle.continuous_mk' 1).comp (continuous_id.div_const S))).intervalIntegrable 0 S

private lemma intervalIntegral_fourier_div (S : ℝ) (hS : 0 < S) (m : ℤ) :
    ∫ t in (0 : ℝ)..S, fourier m ((t / S : ℝ) : UnitAddCircle) =
      if m = 0 then (S : ℂ) else 0 := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ ↦ fourier m ((u / S : ℝ) : UnitAddCircle)) (a := 0) (b := 1) hS.ne'
  rw [show (fun x : ℝ ↦ fourier m (((S * x) / S : ℝ) : UnitAddCircle)) =
      fun x : ℝ ↦ fourier m (x : UnitAddCircle) by ext x; rw [mul_div_cancel_left₀ _ hS.ne'],
    mul_zero, mul_one, real_smul] at hsub
  have hvol : ∫ x in (0 : ℝ)..1, fourier m (x : UnitAddCircle) =
      ∫ z : UnitAddCircle, fourier m z ∂AddCircle.haarAddCircle := by
    have h := UnitAddCircle.intervalIntegral_preimage 0 (fourier m : UnitAddCircle → ℂ)
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))] at h; simpa [zero_add] using h
  have hint1 : ∫ x in (0 : ℝ)..1, fourier m (x : UnitAddCircle) =
      if m = 0 then (1 : ℂ) else 0 := by
    rw [hvol, ← show fourierCoeff (fourier (T := (1 : ℝ)) m) 0 =
        ∫ z : UnitAddCircle, fourier m z ∂AddCircle.haarAddCircle by
      rw [fourierCoeff_eq_intervalIntegral, zero_add]
      simpa [neg_zero, fourier_zero, smul_eq_mul, one_mul] using hvol,
      congrFun (fourierCoeff_fourier (T := (1 : ℝ)) m) 0]
    by_cases hm : m = 0 <;> simp [hm]
  rw [hint1] at hsub
  have h1 := congrArg (fun w : ℂ ↦ (S : ℂ) * w) hsub
  rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hS.ne'),
    one_mul] at h1
  by_cases hm : m = 0
  · subst hm; simp only [↓reduceIte, mul_one] at h1 ⊢; exact h1.symm
  · simp only [hm, ↓reduceIte, mul_zero] at h1 ⊢; exact h1.symm

private lemma torusCoeff_firstHarmonicCosMode {S : ℝ} [hS : Fact (0 < S)] (k : Fin 1 → ℤ) :
    UnitAddTorus.torusCosCoeff (firstHarmonicCosMode S).val k =
      (if k 0 = 1 ∨ k 0 = -1 then (1 / 2 : ℝ) else 0) ∧
    UnitAddTorus.torusSinCoeff (firstHarmonicCosMode S).val k = 0 := by
  have hc_aux := torusCoeff_periodicCircleToL2_aux hS.out
    (f := fun t ↦ Real.cos (2 * Real.pi * t / S)) (Continuous.continuousOn (by fun_prop))
    (by rw [show 2 * Real.pi * 0 / S = 0 by ring,
      show 2 * Real.pi * S / S = 2 * Real.pi by field_simp [hS.out.ne'],
      Real.cos_zero, Real.cos_two_pi]) k
  change ((UnitAddTorus.torusCosCoeff (firstHarmonicCosMode S).val k : ℝ) : ℂ) +
      ((UnitAddTorus.torusSinCoeff (firstHarmonicCosMode S).val k : ℝ) : ℂ) * I = _ at hc_aux
  have hf_eq : (fun t : ℝ ↦ fourier (-k 0) ((t / S : ℝ) : UnitAddCircle) *
      (Real.cos (2 * Real.pi * t / S) : ℂ)) = fun t ↦
        (fourier (-k 0 + 1) ((t / S : ℝ) : UnitAddCircle) +
          fourier (-k 0 + -1) ((t / S : ℝ) : UnitAddCircle)) / 2 := by
    ext t
    rw [show (Real.cos (2 * Real.pi * t / S) : ℂ) =
        (fourier (1 : ℤ) ((t / S : ℝ) : UnitAddCircle) +
          fourier (-1 : ℤ) ((t / S : ℝ) : UnitAddCircle)) / 2 by
      rw [TauCeti.fourier_one_coe_apply, TauCeti.fourier_neg_one_coe_apply,
        show 2 * Real.pi * (t / S) / 1 = 2 * Real.pi * t / S by ring]; ring,
      ← mul_div_assoc, mul_add, ← fourier_add, ← fourier_add]
  rw [hf_eq, intervalIntegral.integral_div, intervalIntegral.integral_add
      (intervalIntegrable_fourier_div S _) (intervalIntegrable_fourier_div S _),
    intervalIntegral_fourier_div S hS.out (-k 0 + 1),
    intervalIntegral_fourier_div S hS.out (-k 0 + -1),
    if_congr (by omega : (-k 0 + 1 = 0) ↔ k 0 = 1) rfl rfl,
    if_congr (by omega : (-k 0 + -1 = 0) ↔ k 0 = -1) rfl rfl] at hc_aux
  have hS0 : S ≠ 0 := hS.out.ne'
  by_cases hk1 : k 0 = 1
  · simp only [hk1, show (1 : ℤ) ≠ -1 by omega, ↓reduceIte, add_zero, true_or] at hc_aux ⊢
    refine ⟨?_, by simpa using congrArg Complex.im hc_aux⟩
    suffices h : UnitAddTorus.torusCosCoeff (firstHarmonicCosMode S).val k = S⁻¹ * (S / 2) by
      rw [h]; field_simp [hS0]
    simpa using congrArg Complex.re hc_aux
  · by_cases hkm1 : k 0 = -1
    · simp only [hkm1, show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte, zero_add, or_true] at hc_aux ⊢
      refine ⟨?_, by simpa using congrArg Complex.im hc_aux⟩
      suffices h : UnitAddTorus.torusCosCoeff (firstHarmonicCosMode S).val k = S⁻¹ * (S / 2) by
        rw [h]; field_simp [hS0]
      simpa using congrArg Complex.re hc_aux
    · simp only [hk1, hkm1, ↓reduceIte, add_zero, or_self] at hc_aux ⊢
      exact ⟨by simpa using congrArg Complex.re hc_aux, by simpa using congrArg Complex.im hc_aux⟩

private lemma torusCoeff_firstHarmonicSinMode {S : ℝ} [hS : Fact (0 < S)] (k : Fin 1 → ℤ) :
    UnitAddTorus.torusCosCoeff (firstHarmonicSinMode S).val k = 0 ∧
    UnitAddTorus.torusSinCoeff (firstHarmonicSinMode S).val k =
      (if k 0 = 1 then -(1 / 2 : ℝ) else if k 0 = -1 then (1 / 2 : ℝ) else 0) := by
  have hs_aux := torusCoeff_periodicCircleToL2_aux hS.out
    (f := fun t ↦ Real.sin (2 * Real.pi * t / S)) (Continuous.continuousOn (by fun_prop))
    (by rw [show 2 * Real.pi * 0 / S = 0 by ring,
      show 2 * Real.pi * S / S = 2 * Real.pi by field_simp [hS.out.ne'],
      Real.sin_zero, Real.sin_two_pi]) k
  change ((UnitAddTorus.torusCosCoeff (firstHarmonicSinMode S).val k : ℝ) : ℂ) +
      ((UnitAddTorus.torusSinCoeff (firstHarmonicSinMode S).val k : ℝ) : ℂ) * I = _ at hs_aux
  have hf_eq : (fun t : ℝ ↦ fourier (-k 0) ((t / S : ℝ) : UnitAddCircle) *
      (Real.sin (2 * Real.pi * t / S) : ℂ)) = fun t ↦
        (fourier (-k 0 + 1) ((t / S : ℝ) : UnitAddCircle) -
          fourier (-k 0 + -1) ((t / S : ℝ) : UnitAddCircle)) * (-(I / 2)) := by
    ext t
    rw [show (Real.sin (2 * Real.pi * t / S) : ℂ) =
        (fourier (1 : ℤ) ((t / S : ℝ) : UnitAddCircle) -
          fourier (-1 : ℤ) ((t / S : ℝ) : UnitAddCircle)) * (-(I / 2)) by
      rw [TauCeti.fourier_one_coe_apply, TauCeti.fourier_neg_one_coe_apply,
        show 2 * Real.pi * (t / S) / 1 = 2 * Real.pi * t / S by ring]
      linear_combination (Real.sin (2 * Real.pi * t / S) : ℂ) * I_sq,
      ← mul_assoc, mul_sub, ← fourier_add, ← fourier_add]
  rw [hf_eq, intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      (intervalIntegrable_fourier_div S _) (intervalIntegrable_fourier_div S _),
    intervalIntegral_fourier_div S hS.out (-k 0 + 1),
    intervalIntegral_fourier_div S hS.out (-k 0 + -1),
    if_congr (by omega : (-k 0 + 1 = 0) ↔ k 0 = 1) rfl rfl,
    if_congr (by omega : (-k 0 + -1 = 0) ↔ k 0 = -1) rfl rfl] at hs_aux
  have hS0 : S ≠ 0 := hS.out.ne'
  by_cases hk1 : k 0 = 1
  · simp only [hk1, show (1 : ℤ) ≠ -1 by omega, ↓reduceIte, sub_zero] at hs_aux ⊢
    refine ⟨by simpa using congrArg Complex.re hs_aux, ?_⟩
    suffices h : UnitAddTorus.torusSinCoeff (firstHarmonicSinMode S).val k = -(S⁻¹ * (S * 2⁻¹)) by
      rw [h]; field_simp [hS0]
    simpa using congrArg Complex.im hs_aux
  · by_cases hkm1 : k 0 = -1
    · simp only [hkm1, show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte, zero_sub] at hs_aux ⊢
      refine ⟨by simpa using congrArg Complex.re hs_aux, ?_⟩
      suffices h : UnitAddTorus.torusSinCoeff (firstHarmonicSinMode S).val k = S⁻¹ * (S * 2⁻¹) by
        rw [h]; field_simp [hS0]
      simpa using congrArg Complex.im hs_aux
    · simp only [hk1, hkm1, ↓reduceIte, sub_zero] at hs_aux ⊢
      exact ⟨by simpa using congrArg Complex.re hs_aux, by simpa using congrArg Complex.im hs_aux⟩

/-- Two-dimensional first-harmonic subspace `span {cos(2π t/S), sin(2π t/S)}` inside
`UnitAddTorus.PeriodicSobolev 1 S 1`. -/
def firstHarmonicSubspace (S : ℝ) [Fact (0 < S)] :
    Submodule ℝ (UnitAddTorus.PeriodicSobolev 1 S 1) :=
  Submodule.span ℝ {firstHarmonicCosMode S, firstHarmonicSinMode S}

/-- Two-dimensional first-harmonic subspace `span {cos(2π t/S), sin(2π t/S)}` inside
`Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 S)`. -/
def firstHarmonicSubspaceL2 (S : ℝ) [Fact (0 < S)] :
    Submodule ℝ (Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 S)) :=
  Submodule.span ℝ {(firstHarmonicCosMode S).toL2, (firstHarmonicSinMode S).toL2}

instance instCompleteSpaceFirstHarmonicSubspace (S : ℝ) [Fact (0 < S)] :
    CompleteSpace (firstHarmonicSubspace S) := by
  have : FiniteDimensional ℝ (firstHarmonicSubspace S) :=
    FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  exact FiniteDimensional.completeSpace ℝ (firstHarmonicSubspace S)

instance instCompleteSpaceFirstHarmonicSubspaceL2 (S : ℝ) [Fact (0 < S)] :
    CompleteSpace (firstHarmonicSubspaceL2 S) := by
  have : FiniteDimensional ℝ (firstHarmonicSubspaceL2 S) :=
    FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  exact FiniteDimensional.completeSpace ℝ (firstHarmonicSubspaceL2 S)

/-- Every element `firstHarmonicProj S g` equals
`a • firstHarmonicCosMode S + b • firstHarmonicSinMode S` for explicit Fourier scalars
`a = 2 * torusCosCoeff g.val e₁`, `b = -2 * torusSinCoeff g.val e₁`. -/
theorem firstHarmonicProj_eq_smul_add_smul {S : ℝ} [hS : Fact (0 < S)]
    (g : UnitAddTorus.PeriodicSobolev 1 S 1) :
    let e₁ : Fin 1 → ℤ := fun _ ↦ 1
    firstHarmonicProj S g =
      (2 * UnitAddTorus.torusCosCoeff g.val e₁) • firstHarmonicCosMode S +
        (-(2 * UnitAddTorus.torusSinCoeff g.val e₁)) • firstHarmonicSinMode S := by
  intro e₁; apply UnitAddTorus.PeriodicSobolev.ext
  refine UnitAddTorus.eq_of_torusCoeff_eq_periodic hS.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_firstHarmonicProj, UnitAddTorus.PeriodicSobolev.val_add,
      UnitAddTorus.torusCosCoeff_add_periodic hS.out, UnitAddTorus.PeriodicSobolev.val_smul,
      UnitAddTorus.PeriodicSobolev.val_smul, UnitAddTorus.torusCosCoeff_smul_periodic hS.out,
      UnitAddTorus.torusCosCoeff_smul_periodic hS.out,
      (torusCoeff_firstHarmonicCosMode k).1, (torusCoeff_firstHarmonicSinMode k).1]
    by_cases hk1 : k 0 = 1
    · rw [show k = e₁ from funext fun i ↦ by fin_cases i; exact hk1]
      simp only [e₁, true_or, ↓reduceIte]; ring
    · by_cases hkm1 : k 0 = -1
      · rw [show k = -e₁ from funext fun i ↦ by fin_cases i; exact hkm1,
          UnitAddTorus.torusCosCoeff_neg]
        simp only [e₁, Pi.neg_apply, or_true, ↓reduceIte]; ring
      · simp [hk1, hkm1]
  · rw [torusSinCoeff_firstHarmonicProj, UnitAddTorus.PeriodicSobolev.val_add,
      UnitAddTorus.torusSinCoeff_add_periodic hS.out, UnitAddTorus.PeriodicSobolev.val_smul,
      UnitAddTorus.PeriodicSobolev.val_smul, UnitAddTorus.torusSinCoeff_smul_periodic hS.out,
      UnitAddTorus.torusSinCoeff_smul_periodic hS.out,
      (torusCoeff_firstHarmonicCosMode k).2, (torusCoeff_firstHarmonicSinMode k).2]
    by_cases hk1 : k 0 = 1
    · rw [show k = e₁ from funext fun i ↦ by fin_cases i; exact hk1]
      simp only [e₁, true_or, ↓reduceIte]; ring
    · by_cases hkm1 : k 0 = -1
      · rw [show k = -e₁ from funext fun i ↦ by fin_cases i; exact hkm1,
          UnitAddTorus.torusSinCoeff_neg]
        simp only [e₁, Pi.neg_apply, show (-1 : ℤ) ≠ 1 by omega, or_true, ↓reduceIte]; ring
      · simp [hk1, hkm1]

/-- `firstHarmonicProj S g` lies in `firstHarmonicSubspace S`. -/
theorem firstHarmonicProj_mem {S : ℝ} [Fact (0 < S)] (g : UnitAddTorus.PeriodicSobolev 1 S 1) :
    firstHarmonicProj S g ∈ firstHarmonicSubspace S := by
  rw [firstHarmonicProj_eq_smul_add_smul g]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

private lemma torusCoeff_sub_firstHarmonicProj_mul_eq_zero {S : ℝ} [hS : Fact (0 < S)]
    (g m : UnitAddTorus.PeriodicSobolev 1 S 1)
    (hm : m ∈ ({firstHarmonicCosMode S, firstHarmonicSinMode S} :
      Set (UnitAddTorus.PeriodicSobolev 1 S 1))) (k : Fin 1 → ℤ) :
    UnitAddTorus.torusCosCoeff (g - firstHarmonicProj S g).val k *
        UnitAddTorus.torusCosCoeff m.val k +
      UnitAddTorus.torusSinCoeff (g - firstHarmonicProj S g).val k *
        UnitAddTorus.torusSinCoeff m.val k = 0 := by
  rw [UnitAddTorus.PeriodicSobolev.val_sub, UnitAddTorus.torusCosCoeff_sub_periodic hS.out,
    UnitAddTorus.torusSinCoeff_sub_periodic hS.out, torusCosCoeff_firstHarmonicProj,
    torusSinCoeff_firstHarmonicProj]
  rcases hm with rfl | rfl
  · rw [(torusCoeff_firstHarmonicCosMode k).1, (torusCoeff_firstHarmonicCosMode k).2]
    by_cases h1 : k 0 = 1 <;> by_cases hm1 : k 0 = -1 <;> simp [h1, hm1]
  · rw [(torusCoeff_firstHarmonicSinMode k).1, (torusCoeff_firstHarmonicSinMode k).2]
    by_cases h1 : k 0 = 1 <;> by_cases hm1 : k 0 = -1 <;> simp [h1, hm1]

/-- `firstHarmonicProj S` agrees with Hilbert orthogonal projection `Submodule.starProjection` onto
`firstHarmonicSubspace S` in `UnitAddTorus.PeriodicSobolev 1 S 1`. -/
theorem starProjection_firstHarmonicSubspace {S : ℝ} [hS : Fact (0 < S)]
    (g : UnitAddTorus.PeriodicSobolev 1 S 1) :
    (firstHarmonicSubspace S).starProjection g = firstHarmonicProj S g := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (firstHarmonicProj_mem g) fun w hw ↦ ?_
  rw [firstHarmonicSubspace, Submodule.mem_span_pair] at hw; obtain ⟨a, b, rfl⟩ := hw
  have hin : ∀ m ∈ ({firstHarmonicCosMode S, firstHarmonicSinMode S} :
      Set (UnitAddTorus.PeriodicSobolev 1 S 1)),
      ⟪g - firstHarmonicProj S g, m⟫_ℝ = 0 := fun m hm ↦ by
    rw [← (UnitAddTorus.PeriodicSobolev.hasSum_inner (g - firstHarmonicProj S g) m).tsum_eq]
    exact (tsum_congr fun k ↦ by
      rw [torusCoeff_sub_firstHarmonicProj_mul_eq_zero g m hm k, mul_zero]).trans tsum_zero
  rw [inner_add_right, inner_smul_right, inner_smul_right,
    hin _ (Set.mem_insert _ _), hin _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
    mul_zero, mul_zero, add_zero]

/-- `(firstHarmonicProj S g).toL2` agrees with Hilbert orthogonal projection
`Submodule.starProjection` onto `firstHarmonicSubspaceL2 S` in
`Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 S)`. -/
theorem starProjection_firstHarmonicSubspaceL2 {S : ℝ} [hS : Fact (0 < S)]
    (g : UnitAddTorus.PeriodicSobolev 1 S 1) :
    (firstHarmonicSubspaceL2 S).starProjection g.toL2 = (firstHarmonicProj S g).toL2 := by
  have hmem : (firstHarmonicProj S g).toL2 ∈ firstHarmonicSubspaceL2 S := by
    rw [firstHarmonicProj_eq_smul_add_smul g, map_add, map_smul, map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
  rw [firstHarmonicSubspaceL2, Submodule.mem_span_pair] at hw; obtain ⟨a, b, rfl⟩ := hw
  have hin : ∀ m ∈ ({firstHarmonicCosMode S, firstHarmonicSinMode S} :
      Set (UnitAddTorus.PeriodicSobolev 1 S 1)),
      ⟪g.toL2 - (firstHarmonicProj S g).toL2, m.toL2⟫_ℝ = 0 := fun m hm ↦ by
    rw [← map_sub, UnitAddTorus.PeriodicSobolev.toL2_apply, UnitAddTorus.PeriodicSobolev.toL2_apply,
      ← (UnitAddTorus.hasSum_inner_periodicBoxMeasure hS.out
        (g - firstHarmonicProj S g).val m.val).tsum_eq]
    exact (tsum_congr fun k ↦ by
      rw [torusCoeff_sub_firstHarmonicProj_mul_eq_zero g m hm k, mul_zero]).trans tsum_zero
  rw [inner_add_right, inner_smul_right, inner_smul_right,
    hin _ (Set.mem_insert _ _), hin _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
    mul_zero, mul_zero, add_zero]

/-- **Continuous spectral gap on the circle (`lem:circle_gap_disc`)**:
for any zero-mean `g ∈ H¹_per(0, S)`, setting `gPerp := g - firstHarmonicProj S g` and
`μ₁ := (2 * Real.pi / S) ^ 2`:
`μ₁ * ‖g.toL2‖ ^ 2 + 3 * μ₁ * ‖gPerp.toL2‖ ^ 2 ≤ periodicGradEnergy 1 S g`. -/
theorem circle_spectral_gap {S : ℝ} [hS : Fact (0 < S)] (g : UnitAddTorus.PeriodicSobolev 1 S 1)
    (hg0 : UnitAddTorus.IsPeriodicZeroMean g.toL2) :
    let μ₁ := (2 * Real.pi / S) ^ 2
    let gPerp := g - firstHarmonicProj S g
    μ₁ * ‖g.toL2‖ ^ 2 + 3 * μ₁ * ‖gPerp.toL2‖ ^ 2 ≤ UnitAddTorus.periodicGradEnergy 1 S g := by
  intro μ₁ gPerp
  have h1 := (UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure hS.out g.val).mul_left μ₁
  have h2 := (UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure hS.out gPerp.val).mul_left (3 * μ₁)
  rw [UnitAddTorus.PeriodicSobolev.toL2_apply, UnitAddTorus.PeriodicSobolev.toL2_apply]
  refine hasSum_le (fun k ↦ ?_) (h1.add h2) (UnitAddTorus.hasSum_periodicGradEnergy g)
  have hS0 : 0 ≤ S ^ 1 := pow_nonneg hS.out.le 1
  have hcs : 0 ≤ UnitAddTorus.torusCosCoeff g.val k ^ 2 + UnitAddTorus.torusSinCoeff g.val k ^ 2 :=
    by positivity
  have hcoeff_perp :
      UnitAddTorus.torusCosCoeff gPerp.val k ^ 2 + UnitAddTorus.torusSinCoeff gPerp.val k ^ 2 =
        if k 0 = 1 ∨ k 0 = -1 then 0 else
          UnitAddTorus.torusCosCoeff g.val k ^ 2 + UnitAddTorus.torusSinCoeff g.val k ^ 2 := by
    simp only [gPerp, UnitAddTorus.PeriodicSobolev.val_sub,
      UnitAddTorus.torusCosCoeff_sub_periodic hS.out,
      UnitAddTorus.torusSinCoeff_sub_periodic hS.out,
      torusCosCoeff_firstHarmonicProj, torusSinCoeff_firstHarmonicProj]
    split_ifs <;> ring
  rw [hcoeff_perp]
  have hfreq : UnitAddTorus.periodicFreqSq S k = μ₁ * (k 0 : ℝ) ^ 2 := by
    rw [UnitAddTorus.periodicFreqSq_def, Fin.sum_univ_one]; dsimp only [μ₁]; ring
  by_cases hk0 : k 0 = 0
  · rw [show k = 0 from funext fun i ↦ by fin_cases i; exact hk0]
    rw [UnitAddTorus.PeriodicSobolev.toL2_apply, UnitAddTorus.isPeriodicZeroMean_iff] at hg0
    simp [hg0, UnitAddTorus.torusSinCoeff_zero]
  · by_cases hk1 : k 0 = 1 ∨ k 0 = -1
    · have hk1_sq : (k 0 : ℝ) ^ 2 = 1 := by rcases hk1 with h | h <;> rw [h] <;> norm_num
      simp only [hk1, ↓reduceIte, hfreq, hk1_sq]
      linarith [mul_nonneg hS0 (sq_nonneg (2 * Real.pi / S))]
    · have hk_abs : (2 : ℤ) ≤ |k 0| := by
        rcases lt_trichotomy (k 0) 0 with hneg | hzero | hpos
        · rw [abs_of_neg hneg]; omega
        · exact absurd hzero hk0
        · rw [abs_of_pos hpos]; omega
      have hk_sq : (4 : ℝ) ≤ (k 0 : ℝ) ^ 2 := by
        have h2r : (2 : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast hk_abs
        rw [← sq_abs (k 0 : ℝ)]; nlinarith
      simp only [hk1, ↓reduceIte, hfreq]
      have hstep : 4 * μ₁ ≤ μ₁ * (k 0 : ℝ) ^ 2 := by nlinarith [sq_nonneg (2 * Real.pi / S)]
      rw [show μ₁ * (S ^ 1 * (UnitAddTorus.torusCosCoeff g.val k ^ 2 +
            UnitAddTorus.torusSinCoeff g.val k ^ 2)) +
          3 * μ₁ * (S ^ 1 * (UnitAddTorus.torusCosCoeff g.val k ^ 2 +
            UnitAddTorus.torusSinCoeff g.val k ^ 2)) =
        S ^ 1 * (4 * μ₁) * (UnitAddTorus.torusCosCoeff g.val k ^ 2 +
          UnitAddTorus.torusSinCoeff g.val k ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hS0) hcs

/-- Orthogonal gradient-energy splitting for `firstHarmonicProj`:
`periodicGradEnergy 1 S (g - firstHarmonicProj S g) =
  periodicGradEnergy 1 S g - (2 * Real.pi / S) ^ 2 * ‖(firstHarmonicProj S g).toL2‖ ^ 2`. -/
theorem periodicGradEnergy_sub_firstHarmonicProj {S : ℝ} [hS : Fact (0 < S)]
    (g : UnitAddTorus.PeriodicSobolev 1 S 1) :
    UnitAddTorus.periodicGradEnergy 1 S (g - firstHarmonicProj S g) =
      UnitAddTorus.periodicGradEnergy 1 S g -
        (2 * Real.pi / S) ^ 2 * ‖(firstHarmonicProj S g).toL2‖ ^ 2 := by
  let μ₁ := (2 * Real.pi / S) ^ 2
  have h1 := UnitAddTorus.hasSum_periodicGradEnergy (g - firstHarmonicProj S g)
  have h2 := (UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure hS.out
    (firstHarmonicProj S g).val).mul_left μ₁
  rw [UnitAddTorus.PeriodicSobolev.toL2_apply]
  refine eq_sub_of_add_eq ((h1.add h2).unique
    ((UnitAddTorus.hasSum_periodicGradEnergy g).congr_fun fun k ↦ ?_))
  rw [show UnitAddTorus.periodicFreqSq S k = μ₁ * (k 0 : ℝ) ^ 2 by
    rw [UnitAddTorus.periodicFreqSq_def, Fin.sum_univ_one]; dsimp only [μ₁]; ring]
  simp only [UnitAddTorus.PeriodicSobolev.val_sub, UnitAddTorus.torusCosCoeff_sub_periodic hS.out,
    UnitAddTorus.torusSinCoeff_sub_periodic hS.out, torusCosCoeff_firstHarmonicProj,
    torusSinCoeff_firstHarmonicProj]
  by_cases hk1 : k 0 = 1 ∨ k 0 = -1
  · have hk_sq : (k 0 : ℝ) ^ 2 = 1 := by rcases hk1 with h | h <;> rw [h] <;> norm_num
    simp only [hk1, ↓reduceIte, hk_sq]; ring
  · simp only [hk1, ↓reduceIte]; ring

end SpectralGap

/-! ### 2. 1D Sobolev $L^\infty$ Bound and Sinusoidal Phase-Sign Synthesis -/

section SobolevSupAndPhase

/-- One-dimensional `W^{1,1}` supremum inequality on `[0, S]` (`0 < S`):
for any `h, h' : ℝ → ℝ` with `h` continuous on `[0, S]` and `h'` interval-integrable on `[0, S]`
satisfying `h b - h a = ∫ s in a..b, h' s` on `[0, S]`,
`|h t| ≤ S⁻¹ * ∫ s in 0..S, |h s| + ∫ s in 0..S, |h' s|` for all `t ∈ [0, S]`. -/
theorem abs_le_inv_mul_integral_abs_add_integral_abs {S : ℝ} (hS : 0 < S) {h h' : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 S))
    (hh' : IntervalIntegrable h' MeasureTheory.volume 0 S)
    (hftc : ∀ a b, a ∈ Set.Icc (0 : ℝ) S → b ∈ Set.Icc (0 : ℝ) S → h b - h a = ∫ s in a..b, h' s) :
    ∀ t ∈ Set.Icc (0 : ℝ) S,
      |h t| ≤ (S⁻¹ * ∫ s in (0 : ℝ)..S, |h s|) + ∫ s in (0 : ℝ)..S, |h' s| := by
  intro t ht
  have hh_int : IntervalIntegrable (fun s ↦ |h s|) MeasureTheory.volume 0 S :=
    hh.abs.intervalIntegrable_of_Icc hS.le
  have hh'_abs : IntervalIntegrable (fun s ↦ |h' s|) MeasureTheory.volume 0 S := hh'.abs
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) S, |h t| ≤ |h s| + ∫ u in (0 : ℝ)..S, |h' u| := fun s hs ↦ by
    have hdiff : h t - h s = ∫ u in s..t, h' u := hftc s t hs ht
    have hint_st : |∫ u in s..t, h' u| ≤ |∫ u in s..t, (|h' u|)| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_abs_integral_norm (a := s) (b := t) (f := h')
    have hint_le : |∫ u in s..t, (|h' u|)| ≤ ∫ u in (0 : ℝ)..S, |h' u| := by
      rcases le_total s t with hst | hts
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hst fun _ _ ↦ abs_nonneg _)]
        exact intervalIntegral.integral_mono_interval hs.1 hst ht.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hh'_abs
      · rw [intervalIntegral.integral_symm, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hts fun _ _ ↦ abs_nonneg _)]
        exact intervalIntegral.integral_mono_interval ht.1 hts hs.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hh'_abs
    calc
      |h t| = |(h t - h s) + h s| := by ring_nf
      _ ≤ |h t - h s| + |h s| := abs_add_le _ _
      _ = |h s| + |∫ u in s..t, h' u| := by rw [hdiff, add_comm]
      _ ≤ |h s| + ∫ u in (0 : ℝ)..S, |h' u| := add_le_add_right (hint_st.trans hint_le) _
  have hint_const := intervalIntegral.integral_mono_on hS.le intervalIntegrable_const
    (hh_int.add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_add hh_int intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_const
  have hmul := mul_le_mul_of_nonneg_left hint_const (inv_nonneg.2 hS.le)
  rw [← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hS.ne',
    one_mul] at hmul
  exact hmul

/-- **One-dimensional periodic Sobolev $L^\infty$ inequality**:
`|h t| ≤ S ^ (-(1 / 2 : ℝ)) * Real.sqrt (∫ s in 0..S, (h s) ^ 2) +
  S ^ (1 / 2 : ℝ) * Real.sqrt (∫ s in 0..S, (h' s) ^ 2)` for all `t ∈ [0, S]`. -/
theorem abs_le_periodic_sobolev_sup {S : ℝ} (hS : 0 < S) {h h' : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 S))
    (hh' : IntervalIntegrable h' MeasureTheory.volume 0 S)
    (hh'_sq : IntervalIntegrable (fun s ↦ (h' s) ^ 2) MeasureTheory.volume 0 S)
    (hftc : ∀ a b, a ∈ Set.Icc (0 : ℝ) S → b ∈ Set.Icc (0 : ℝ) S → h b - h a = ∫ s in a..b, h' s) :
    ∀ t ∈ Set.Icc (0 : ℝ) S,
      |h t| ≤
        S ^ (-(1 / 2 : ℝ)) * Real.sqrt (∫ s in (0 : ℝ)..S, (h s) ^ 2) +
          S ^ (1 / 2 : ℝ) * Real.sqrt (∫ s in (0 : ℝ)..S, (h' s) ^ 2) := by
  intro t ht
  have h1 := abs_le_inv_mul_integral_abs_add_integral_abs hS hh hh' hftc t ht
  have hh_sq : IntervalIntegrable (fun s ↦ (h s) ^ 2) MeasureTheory.volume 0 S :=
    (hh.pow 2).intervalIntegrable_of_Icc hS.le
  have hcs (u : ℝ → ℝ) (hu : IntervalIntegrable (fun s ↦ (u s) ^ 2) MeasureTheory.volume 0 S)
      (hu1 : IntervalIntegrable (fun s ↦ |u s|) MeasureTheory.volume 0 S) :
      ∫ s in (0 : ℝ)..S, |u s| ≤ Real.sqrt S * Real.sqrt (∫ s in (0 : ℝ)..S, (u s) ^ 2) := by
    let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 S)
    have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
    have hu_mem : MemLp (fun s ↦ |u s|) (ENNReal.ofReal 2) μ := by
      rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, memLp_two_iff_integrable_sq hu1.1.1]
      rw [show (fun s ↦ |u s| ^ 2) = fun s ↦ (u s) ^ 2 by ext s; exact sq_abs _]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hS.le).1 hu
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
      Real.HolderConjugate.two_two (Eventually.of_forall fun _ ↦ zero_le_one)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) h1_mem hu_mem
    have h1_int : (∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μ) = S := by
      simp [μ, Measure.real, Real.volume_Ioc, hS.le]
    have hu_sq_int : (∫ s, |u s| ^ (2 : ℝ) ∂μ) = ∫ s in (0 : ℝ)..S, (u s) ^ 2 := by
      rw [intervalIntegral.integral_of_le hS.le]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      norm_cast; exact sq_abs (u s)
    have hpos : ∫ s, (1 : ℝ) * |u s| ∂μ = ∫ s in (0 : ℝ)..S, |u s| := by
      rw [intervalIntegral.integral_of_le hS.le]; simp_rw [one_mul]; rfl
    rw [hpos, h1_int, hu_sq_int] at hholder
    rwa [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hh_cs := hcs h hh_sq (hh.abs.intervalIntegrable_of_Icc hS.le)
  have hh'_cs := hcs h' hh'_sq hh'.abs
  have hinv_sqrt : S⁻¹ * Real.sqrt S = S ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one S, ← Real.rpow_add hS]; norm_num
  have hterm1 : S⁻¹ * ∫ s in (0 : ℝ)..S, |h s| ≤
      S ^ (-(1 / 2 : ℝ)) * Real.sqrt (∫ s in (0 : ℝ)..S, (h s) ^ 2) := by
    rw [← hinv_sqrt, mul_assoc]
    exact mul_le_mul_of_nonneg_left hh_cs (inv_nonneg.2 hS.le)
  have hterm2 : ∫ s in (0 : ℝ)..S, |h' s| ≤
      S ^ (1 / 2 : ℝ) * Real.sqrt (∫ s in (0 : ℝ)..S, (h' s) ^ 2) := by rwa [← Real.sqrt_eq_rpow]
  exact h1.trans (add_le_add hterm1 hterm2)

/-- Phase-sign representation of any real linear combination of cosine and sine:
for any `a b : ℝ`, there exist `φ : ℝ` and `σ : ℝ` (`σ = 1 ∨ σ = -1`) such that
`a * Real.cos θ + b * Real.sin θ = σ * Real.sqrt (a ^ 2 + b ^ 2) * Real.sin (θ + φ)`. -/
theorem exists_phase_sign_of_firstHarmonic (a b : ℝ) :
    ∃ φ : ℝ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ θ : ℝ, a * Real.cos θ + b * Real.sin θ =
        σ * Real.sqrt (a ^ 2 + b ^ 2) * Real.sin (θ + φ) := by
  let R := Real.sqrt (a ^ 2 + b ^ 2)
  by_cases hR : R = 0
  · refine ⟨0, 1, Or.inl rfl, fun θ ↦ ?_⟩
    have ha2 : a ^ 2 + b ^ 2 = 0 := by
      have hsq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      rw [hR, zero_pow two_ne_zero] at hsq; exact hsq.symm
    simp [sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg b]) (sq_nonneg a)),
      sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg a]) (sq_nonneg b))]
  · have hR_pos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR)
    have hR_sq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    let x := a / R; let y := b / R
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      dsimp only [x, y]
      rw [div_pow, div_pow, ← add_div, ← hR_sq, div_self (sq_pos_of_pos hR_pos).ne']
    have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.1 ((sq_le_one_iff_abs_le_one x).1 (by nlinarith [sq_nonneg y]))
    let α := Real.arcsin x
    have hsin_α : Real.sin α = x := Real.sin_arcsin hx_mem.1 hx_mem.2
    have hcos_α_sq : Real.cos α ^ 2 = y ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq α; rw [hsin_α] at h1; linarith
    have ha_eq : R * x = a := mul_div_cancel₀ a hR_pos.ne'
    have hb_eq : R * y = b := mul_div_cancel₀ b hR_pos.ne'
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hcos_α_sq with hcos_α | hcos_α
    · refine ⟨α, 1, Or.inl rfl, fun θ ↦ ?_⟩
      change a * Real.cos θ + b * Real.sin θ = 1 * R * Real.sin (θ + α)
      rw [one_mul, Real.sin_add, hcos_α, hsin_α, ← ha_eq, ← hb_eq]; ring
    · refine ⟨-α, -1, Or.inr rfl, fun θ ↦ ?_⟩
      change a * Real.cos θ + b * Real.sin θ = -1 * R * Real.sin (θ + -α)
      rw [Real.sin_add, Real.sin_neg, Real.cos_neg, hcos_α, hsin_α, ← ha_eq, ← hb_eq]; ring

/-- Normalized phase-shifted first-harmonic sine mode `t ↦ √(2/S) sin(2π t/S + φ)`. -/
def shiftedSinMode (S φ : ℝ) [Fact (0 < S)] : UnitAddTorus.PeriodicSobolev 1 S 1 :=
  Real.sqrt (2 / S) • (Real.cos φ • firstHarmonicSinMode S + Real.sin φ • firstHarmonicCosMode S)

/-- Normalized phase-shifted first-harmonic cosine mode `t ↦ √(2/S) cos(2π t/S + φ)`. -/
def shiftedCosMode (S φ : ℝ) [Fact (0 < S)] : UnitAddTorus.PeriodicSobolev 1 S 1 :=
  Real.sqrt (2 / S) • (Real.cos φ • firstHarmonicCosMode S - Real.sin φ • firstHarmonicSinMode S)

/-- `shiftedSinMode S φ` belongs to `firstHarmonicSubspace S`. -/
theorem shiftedSinMode_mem {S : ℝ} [Fact (0 < S)] (φ : ℝ) :
    shiftedSinMode S φ ∈ firstHarmonicSubspace S :=
  Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))))

/-- `shiftedCosMode S φ` belongs to `firstHarmonicSubspace S`. -/
theorem shiftedCosMode_mem {S : ℝ} [Fact (0 < S)] (φ : ℝ) :
    shiftedCosMode S φ ∈ firstHarmonicSubspace S :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))

/-- Orthonormality of `{shiftedSinMode S φ, shiftedCosMode S φ}` in
`Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 S)`. -/
theorem orthonormal_shiftedModes {S : ℝ} [hS : Fact (0 < S)] (φ : ℝ) :
    ‖(shiftedSinMode S φ).toL2‖ ^ 2 = 1 ∧
      ‖(shiftedCosMode S φ).toL2‖ ^ 2 = 1 ∧
      ⟪(shiftedSinMode S φ).toL2, (shiftedCosMode S φ).toL2⟫_ℝ = 0 := by
  let c := firstHarmonicCosMode S
  let s := firstHarmonicSinMode S
  let pair : Finset (Fin 1 → ℤ) := {(fun _ ↦ 1), (fun _ ↦ -1)}
  have hpair_ne : ((fun _ : Fin 1 ↦ (1 : ℤ))) ≠ (fun _ ↦ -1) := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  have hmode_sq (u : UnitAddTorus.PeriodicSobolev 1 S 1)
      (hsupp : ∀ k, k ∉ pair →
        UnitAddTorus.torusCosCoeff u.val k = 0 ∧ UnitAddTorus.torusSinCoeff u.val k = 0)
      (h1 : UnitAddTorus.torusCosCoeff u.val (fun _ ↦ 1) ^ 2 +
        UnitAddTorus.torusSinCoeff u.val (fun _ ↦ 1) ^ 2 = 1 / 4)
      (hm1 : UnitAddTorus.torusCosCoeff u.val (fun _ ↦ -1) ^ 2 +
        UnitAddTorus.torusSinCoeff u.val (fun _ ↦ -1) ^ 2 = 1 / 4) :
      ‖u.toL2‖ ^ 2 = S / 2 := by
    rw [UnitAddTorus.PeriodicSobolev.toL2_apply,
      ← (UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure hS.out u.val).tsum_eq,
      tsum_eq_sum (s := pair) fun k hk ↦ by simp [(hsupp k hk).1, (hsupp k hk).2],
      Finset.sum_pair hpair_ne, h1, hm1]
    ring
  have hnot_pair {k : Fin 1 → ℤ} (hk : k ∉ pair) : k 0 ≠ 1 ∧ k 0 ≠ -1 := by
    simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨fun h ↦ hk.1 (funext fun i ↦ by fin_cases i; exact h),
      fun h ↦ hk.2 (funext fun i ↦ by fin_cases i; exact h)⟩
  have hc_sq : ‖c.toL2‖ ^ 2 = S / 2 := hmode_sq c
    (fun k hk ↦ by
      rw [(torusCoeff_firstHarmonicCosMode k).1, (torusCoeff_firstHarmonicCosMode k).2]
      simp [(hnot_pair hk).1, (hnot_pair hk).2])
    (by rw [(torusCoeff_firstHarmonicCosMode (S := S) (fun _ ↦ 1)).1,
      (torusCoeff_firstHarmonicCosMode (S := S) (fun _ ↦ 1)).2]; norm_num)
    (by rw [(torusCoeff_firstHarmonicCosMode (S := S) (fun _ ↦ -1)).1,
      (torusCoeff_firstHarmonicCosMode (S := S) (fun _ ↦ -1)).2]; norm_num)
  have hs_sq : ‖s.toL2‖ ^ 2 = S / 2 := hmode_sq s
    (fun k hk ↦ by
      rw [(torusCoeff_firstHarmonicSinMode k).1, (torusCoeff_firstHarmonicSinMode k).2]
      simp [(hnot_pair hk).1, (hnot_pair hk).2])
    (by rw [(torusCoeff_firstHarmonicSinMode (S := S) (fun _ ↦ 1)).1,
      (torusCoeff_firstHarmonicSinMode (S := S) (fun _ ↦ 1)).2]; norm_num)
    (by rw [(torusCoeff_firstHarmonicSinMode (S := S) (fun _ ↦ -1)).1,
      (torusCoeff_firstHarmonicSinMode (S := S) (fun _ ↦ -1)).2]; norm_num)
  have hcs_in : ⟪s.toL2, c.toL2⟫_ℝ = 0 := by
    rw [UnitAddTorus.PeriodicSobolev.toL2_apply, UnitAddTorus.PeriodicSobolev.toL2_apply,
      ← (UnitAddTorus.hasSum_inner_periodicBoxMeasure hS.out s.val c.val).tsum_eq]
    exact (tsum_congr fun k ↦ by
      rw [(torusCoeff_firstHarmonicSinMode k).1, (torusCoeff_firstHarmonicCosMode k).2]
      ring).trans tsum_zero
  have hsc_in : ⟪c.toL2, s.toL2⟫_ℝ = 0 := by rw [real_inner_comm]; exact hcs_in
  have hsin_cs : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hsqrt : Real.sqrt (2 / S) ^ 2 = 2 / S := Real.sq_sqrt (div_nonneg zero_le_two hS.out.le)
  have hS0 : S ≠ 0 := hS.out.ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold shiftedSinMode
    simp only [map_smul, map_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hsqrt]
    rw [← real_inner_self_eq_norm_sq, real_inner_add_add_self, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, show ⟪s.toL2, c.toL2⟫_ℝ = 0 from hcs_in, hc_sq, hs_sq]
    rw [show 2 / S * (Real.cos φ * (Real.cos φ * (S / 2)) + 2 * (Real.cos φ * (Real.sin φ * 0)) +
        Real.sin φ * (Real.sin φ * (S / 2))) = (Real.sin φ ^ 2 + Real.cos φ ^ 2) * (S / S) by ring,
      hsin_cs, div_self hS0, mul_one]
  · unfold shiftedCosMode
    simp only [map_smul, map_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hsqrt]
    rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, show ⟪c.toL2, s.toL2⟫_ℝ = 0 from hsc_in, hc_sq, hs_sq]
    rw [show 2 / S * (Real.cos φ * (Real.cos φ * (S / 2)) - 2 * (Real.cos φ * (Real.sin φ * 0)) +
        Real.sin φ * (Real.sin φ * (S / 2))) = (Real.sin φ ^ 2 + Real.cos φ ^ 2) * (S / S) by ring,
      hsin_cs, div_self hS0, mul_one]
  · unfold shiftedSinMode shiftedCosMode
    simp only [map_smul, map_add, map_sub]
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      show ⟪s.toL2, c.toL2⟫_ℝ = 0 from hcs_in, show ⟪c.toL2, s.toL2⟫_ℝ = 0 from hsc_in,
      hc_sq, hs_sq]
    ring

end SobolevSupAndPhase


end Papers.arxiv_2605_24479

end
