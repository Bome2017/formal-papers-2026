module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Pino Carmona, "Cylindrical
   generalized Ricci solitons in three dimensions", arXiv:2606.03983,
   https://arxiv.org/abs/2606.03983. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Explicit Profiles and Reduced ODE Verification for Cylindrical Solitons

This module defines the explicit two-parameter family of radial warping functions and dilaton
profiles for three-dimensional diagonal cylindrical steady gradient generalized Ricci solitons
(`arXiv:2606.03983`, Section 4.1), proves their smoothness, parity, positivity, initial values,
and `C → 0⁺` limit, and verifies directly that they satisfy the normalized reduced Einstein and
dilaton ODE system.

## Main declarations

- `phiZero`, `psiZero`, `fZero`, `phiPos`, `psiPos`, `fPos`, `explicitPhi`, `explicitPsi`,
  `explicitF`: explicit profiles for `C = 0` (`\eqref{eq:explicitsolutionstC0}`) and `C > 0`
  (`\eqref{eq:explicitsolutionstCpos}`).
- `IsNormalizedCylindricalReducedODEOn`, `IsNormalizedCylindricalReducedODE`: normalized reduced
  Einstein and dilaton ODE system on `[0, T)` and `[0, ∞)`.
- `isNormalizedCylindricalReducedODE_explicit`, `tendsto_explicit_nhdsGT_zero`: existence and
  `C → 0⁺` convergence.
- `eq_zero_of_explicitF_const`, `remark_sanityCheck_zero_C`: constant-dilaton triviality and
  explicit `C = 0` derivative verification.

## Source correspondence

- `\label{sec:gradient generalized Ricci}` (Section 4.1, `arXiv:2606.03983`):
  - `\eqref{eq:explicitsolutionstC0}` -> `phiZero`, `psiZero`, `fZero`
  - `\eqref{eq:explicitsolutionstCpos}` -> `phiPos`, `psiPos`, `fPos`
  - `\label{prop:explicitphipsift}` -> `isNormalizedCylindricalReducedODE_explicit`,
    `tendsto_explicit_nhdsGT_zero`
  - `\label{rem:sanitycheck}` -> `eq_zero_of_explicitF_const`, `remark_sanityCheck_zero_C`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_03983

open Filter Set
open scoped ContDiff Topology

/-! ### Explicit solution profiles -/

/-- Radial metric coefficient `φ(t)` in the `C = 0` case (`\eqref{eq:explicitsolutionstC0}`). -/
noncomputable def phiZero (k t : ℝ) : ℝ :=
  t / Real.sqrt (1 + (k * t / 2) ^ 2)

/-- Axial metric coefficient `ψ(t)` in the `C = 0` case (`\eqref{eq:explicitsolutionstC0}`). -/
noncomputable def psiZero (k t : ℝ) : ℝ :=
  1 / Real.sqrt (1 + (k * t / 2) ^ 2)

/-- Dilaton function `f(t)` in the `C = 0` case (`\eqref{eq:explicitsolutionstC0}`). -/
noncomputable def fZero (k t : ℝ) : ℝ :=
  -Real.log (1 + (k * t / 2) ^ 2)

/-- Radial metric coefficient `φ(t)` in the `C > 0` case (`\eqref{eq:explicitsolutionstCpos}`). -/
noncomputable def phiPos (k C t : ℝ) : ℝ :=
  (2 / Real.sqrt C) *
    (Real.tanh (Real.sqrt C * t / 2) /
      Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2))

/-- Axial metric coefficient `ψ(t)` in the `C > 0` case (`\eqref{eq:explicitsolutionstCpos}`). -/
noncomputable def psiPos (k C t : ℝ) : ℝ :=
  1 / Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2)

/-- Dilaton function `f(t)` in the `C > 0` case (`\eqref{eq:explicitsolutionstCpos}`). -/
noncomputable def fPos (k C t : ℝ) : ℝ :=
  Real.log
    ((1 / 2) * (1 - C / k ^ 2) +
      (1 / 2) * (1 + C / k ^ 2) *
        ((1 - (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) /
          (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2)))

/-- Unified radial metric coefficient `φ(t)` for `C ≥ 0`. -/
noncomputable def explicitPhi (k C t : ℝ) : ℝ :=
  if C = 0 then phiZero k t else phiPos k C t

/-- Unified axial metric coefficient `ψ(t)` for `C ≥ 0`. -/
noncomputable def explicitPsi (k C t : ℝ) : ℝ :=
  if C = 0 then psiZero k t else psiPos k C t

/-- Unified dilaton function `f(t)` for `C ≥ 0`. -/
noncomputable def explicitF (k C t : ℝ) : ℝ :=
  if C = 0 then fZero k t else fPos k C t

theorem phiZero_apply (k t : ℝ) : phiZero k t = t / Real.sqrt (1 + (k * t / 2) ^ 2) := rfl

theorem psiZero_apply (k t : ℝ) : psiZero k t = 1 / Real.sqrt (1 + (k * t / 2) ^ 2) := rfl

theorem fZero_apply (k t : ℝ) : fZero k t = -Real.log (1 + (k * t / 2) ^ 2) := rfl

theorem phiPos_apply (k C t : ℝ) :
    phiPos k C t =
      (2 / Real.sqrt C) *
        (Real.tanh (Real.sqrt C * t / 2) /
          Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2)) := rfl

theorem psiPos_apply (k C t : ℝ) :
    psiPos k C t = 1 / Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) := rfl

theorem fPos_apply (k C t : ℝ) :
    fPos k C t =
      Real.log
        ((1 / 2) * (1 - C / k ^ 2) +
          (1 / 2) * (1 + C / k ^ 2) *
            ((1 - (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) /
              (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2))) := rfl

@[simp]
theorem explicitPhi_zero_C (k t : ℝ) : explicitPhi k 0 t = phiZero k t := by
  simp [explicitPhi]

@[simp]
theorem explicitPhi_of_ne_zero {C : ℝ} (hC : C ≠ 0) (k t : ℝ) :
    explicitPhi k C t = phiPos k C t := by
  simp [explicitPhi, hC]

@[simp]
theorem explicitPsi_zero_C (k t : ℝ) : explicitPsi k 0 t = psiZero k t := by
  simp [explicitPsi]

@[simp]
theorem explicitPsi_of_ne_zero {C : ℝ} (hC : C ≠ 0) (k t : ℝ) :
    explicitPsi k C t = psiPos k C t := by
  simp [explicitPsi, hC]

@[simp]
theorem explicitF_zero_C (k t : ℝ) : explicitF k 0 t = fZero k t := by
  simp [explicitF]

@[simp]
theorem explicitF_of_ne_zero {C : ℝ} (hC : C ≠ 0) (k t : ℝ) :
    explicitF k C t = fPos k C t := by
  simp [explicitF, hC]

@[simp]
theorem explicitPhi_at_zero (k C : ℝ) : explicitPhi k C 0 = 0 := by
  by_cases hC : C = 0 <;> simp [hC, phiZero, phiPos]

@[simp]
theorem explicitPsi_at_zero (k C : ℝ) : explicitPsi k C 0 = 1 := by
  by_cases hC : C = 0 <;> simp [hC, psiZero, psiPos]

@[simp]
theorem explicitF_at_zero (k C : ℝ) : explicitF k C 0 = 0 := by
  by_cases hC : C = 0
  · simp [hC, fZero]
  · simp only [explicitF_of_ne_zero hC, fPos, mul_zero, zero_div, Real.tanh_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero, div_one, mul_one]
    have h1 : (1 / 2) * (1 - C / k ^ 2) + (1 / 2) * (1 + C / k ^ 2) = 1 := by ring
    rw [h1, Real.log_one]

@[simp]
theorem explicitPhi_neg (k C t : ℝ) : explicitPhi k C (-t) = -explicitPhi k C t := by
  by_cases hC : C = 0
  · simp only [hC, explicitPhi_zero_C, phiZero, mul_neg, neg_div]
    ring_nf
  · simp [hC, phiPos, mul_neg, neg_div, Real.tanh_neg]

@[simp]
theorem explicitPsi_neg (k C t : ℝ) : explicitPsi k C (-t) = explicitPsi k C t := by
  by_cases hC : C = 0
  · simp only [hC, explicitPsi_zero_C, psiZero, mul_neg]
    ring_nf
  · simp [hC, psiPos, mul_neg, neg_div, Real.tanh_neg]

@[simp]
theorem explicitF_neg (k C t : ℝ) : explicitF k C (-t) = explicitF k C t := by
  by_cases hC : C = 0
  · simp only [hC, explicitF_zero_C, fZero, mul_neg]
    ring_nf
  · simp [hC, fPos, mul_neg, neg_div, Real.tanh_neg]

private lemma pos_one_add_quad (x : ℝ) : 0 < 1 + x ^ 2 := by
  positivity

private lemma pos_pos_denom {C : ℝ} (hC : 0 < C) (k t : ℝ) :
    0 < 1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2 := by
  have h1 : 0 ≤ (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2 := by positivity
  linarith

private lemma fPos_arg_eq {k C : ℝ} (hk : k ≠ 0) (hC : 0 < C) (t : ℝ) :
    (1 / 2) * (1 - C / k ^ 2) +
      (1 / 2) * (1 + C / k ^ 2) *
        ((1 - (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) /
          (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2)) =
    (1 - Real.tanh (Real.sqrt C * t / 2) ^ 2) /
      (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hC0 : C ≠ 0 := hC.ne'
  have hd : 1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2 ≠ 0 :=
    (pos_pos_denom hC k t).ne'
  field_simp [hk2, hC0, hd]
  ring

private lemma fPos_arg_pos {k C : ℝ} (hk : k ≠ 0) (hC : 0 < C) (t : ℝ) :
    0 <
      (1 / 2) * (1 - C / k ^ 2) +
        (1 / 2) * (1 + C / k ^ 2) *
          ((1 - (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) /
            (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2)) := by
  rw [fPos_arg_eq hk hC t]
  have hnum : 0 < 1 - Real.tanh (Real.sqrt C * t / 2) ^ 2 := by
    have := Real.tanh_sq_lt_one (Real.sqrt C * t / 2)
    linarith
  exact div_pos hnum (pos_pos_denom hC k t)

/-- `explicitPhi k C t > 0` for `C ≥ 0` and `t > 0`. -/
theorem explicitPhi_pos {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (k : ℝ) :
    0 < explicitPhi k C t := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · rw [explicitPhi_zero_C, phiZero]
    exact div_pos ht (Real.sqrt_pos.mpr (pos_one_add_quad _))
  · rw [explicitPhi_of_ne_zero hCpos.ne', phiPos]
    have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hCpos
    have harg : 0 < Real.sqrt C * t / 2 := by positivity
    have htanh : 0 < Real.tanh (Real.sqrt C * t / 2) := by
      rw [← Real.tanh_zero]
      exact Real.tanh_strictMono harg
    exact mul_pos (div_pos two_pos hsqC)
      (div_pos htanh (Real.sqrt_pos.mpr (pos_pos_denom hCpos k t)))

/-- `explicitPsi k C t > 0` for all `t : ℝ` when `C ≥ 0`. -/
theorem explicitPsi_pos {C : ℝ} (hC : 0 ≤ C) (k t : ℝ) :
    0 < explicitPsi k C t := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · rw [explicitPsi_zero_C, psiZero]
    exact div_pos one_pos (Real.sqrt_pos.mpr (pos_one_add_quad _))
  · rw [explicitPsi_of_ne_zero hCpos.ne', psiPos]
    exact div_pos one_pos (Real.sqrt_pos.mpr (pos_pos_denom hCpos k t))

private lemma contDiff_tanh_scaled (a : ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.tanh (a * t / 2)) :=
  Real.contDiff_tanh.comp ((contDiff_const.mul contDiff_id).div_const 2)

/-- Smoothness (`ContDiff ℝ ⊤`) of `explicitPhi k C` on `ℝ` for `C ≥ 0`. -/
theorem contDiff_explicitPhi {C : ℝ} (hC : 0 ≤ C) (k : ℝ) :
    ContDiff ℝ ⊤ (explicitPhi k C) := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · have hq : ContDiff ℝ ⊤ (fun t : ℝ ↦ 1 + (k * t / 2) ^ 2) :=
      contDiff_const.add (((contDiff_const.mul contDiff_id).div_const 2).pow 2)
    have hsq : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.sqrt (1 + (k * t / 2) ^ 2)) :=
      hq.sqrt (fun t ↦ (pos_one_add_quad _).ne')
    have hdiv : ContDiff ℝ ⊤ (phiZero k) :=
      contDiff_id.div hsq (fun t ↦ (Real.sqrt_pos.mpr (pos_one_add_quad _)).ne')
    have heq : explicitPhi k 0 = phiZero k := funext fun t ↦ explicitPhi_zero_C k t
    rwa [heq]
  · have htanh := contDiff_tanh_scaled (Real.sqrt C)
    have hq : ContDiff ℝ ⊤
        (fun t : ℝ ↦ 1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) :=
      contDiff_const.add (contDiff_const.mul (htanh.pow 2))
    have hsq : ContDiff ℝ ⊤ (fun t : ℝ ↦
        Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2)) :=
      hq.sqrt (fun t ↦ (pos_pos_denom hCpos k t).ne')
    have hdiv : ContDiff ℝ ⊤ (fun t : ℝ ↦
        Real.tanh (Real.sqrt C * t / 2) /
          Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2)) :=
      htanh.div hsq (fun t ↦ (Real.sqrt_pos.mpr (pos_pos_denom hCpos k t)).ne')
    have hmul : ContDiff ℝ ⊤ (phiPos k C) := contDiff_const.mul hdiv
    have heq : explicitPhi k C = phiPos k C := funext fun t ↦ explicitPhi_of_ne_zero hCpos.ne' k t
    rwa [heq]

/-- Smoothness (`ContDiff ℝ ⊤`) of `explicitPsi k C` on `ℝ` for `C ≥ 0`. -/
theorem contDiff_explicitPsi {C : ℝ} (hC : 0 ≤ C) (k : ℝ) :
    ContDiff ℝ ⊤ (explicitPsi k C) := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · have hq : ContDiff ℝ ⊤ (fun t : ℝ ↦ 1 + (k * t / 2) ^ 2) :=
      contDiff_const.add (((contDiff_const.mul contDiff_id).div_const 2).pow 2)
    have hsq : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.sqrt (1 + (k * t / 2) ^ 2)) :=
      hq.sqrt (fun t ↦ (pos_one_add_quad _).ne')
    have hdiv : ContDiff ℝ ⊤ (psiZero k) :=
      contDiff_const.div hsq (fun t ↦ (Real.sqrt_pos.mpr (pos_one_add_quad _)).ne')
    have heq : explicitPsi k 0 = psiZero k := funext fun t ↦ explicitPsi_zero_C k t
    rwa [heq]
  · have htanh := contDiff_tanh_scaled (Real.sqrt C)
    have hq : ContDiff ℝ ⊤
        (fun t : ℝ ↦ 1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) :=
      contDiff_const.add (contDiff_const.mul (htanh.pow 2))
    have hsq : ContDiff ℝ ⊤ (fun t : ℝ ↦
        Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2)) :=
      hq.sqrt (fun t ↦ (pos_pos_denom hCpos k t).ne')
    have hdiv : ContDiff ℝ ⊤ (psiPos k C) :=
      contDiff_const.div hsq (fun t ↦ (Real.sqrt_pos.mpr (pos_pos_denom hCpos k t)).ne')
    have heq : explicitPsi k C = psiPos k C := funext fun t ↦ explicitPsi_of_ne_zero hCpos.ne' k t
    rwa [heq]

/-- Smoothness (`ContDiff ℝ ⊤`) of `explicitF k C` on `ℝ` for `k > 0` and `C ≥ 0`. -/
theorem contDiff_explicitF {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    ContDiff ℝ ⊤ (explicitF k C) := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · have hq : ContDiff ℝ ⊤ (fun t : ℝ ↦ 1 + (k * t / 2) ^ 2) :=
      contDiff_const.add (((contDiff_const.mul contDiff_id).div_const 2).pow 2)
    have hlog : ContDiff ℝ ⊤ (fZero k) :=
      (hq.log (fun t ↦ (pos_one_add_quad _).ne')).neg
    have heq : explicitF k 0 = fZero k := funext fun t ↦ explicitF_zero_C k t
    rwa [heq]
  · have htanh := contDiff_tanh_scaled (Real.sqrt C)
    have hnum : ContDiff ℝ ⊤
        (fun t : ℝ ↦ 1 - (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) :=
      contDiff_const.sub (contDiff_const.mul (htanh.pow 2))
    have hden : ContDiff ℝ ⊤
        (fun t : ℝ ↦ 1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) :=
      contDiff_const.add (contDiff_const.mul (htanh.pow 2))
    have harg : ContDiff ℝ ⊤ (fun t : ℝ ↦
        (1 / 2) * (1 - C / k ^ 2) +
          (1 / 2) * (1 + C / k ^ 2) *
            ((1 - (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) /
              (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2))) :=
      contDiff_const.add
        (contDiff_const.mul (hnum.div hden (fun t ↦ (pos_pos_denom hCpos k t).ne')))
    have hlog : ContDiff ℝ ⊤ (fPos k C) :=
      harg.log (fun t ↦ (fPos_arg_pos hk.ne' hCpos t).ne')
    have heq : explicitF k C = fPos k C := funext fun t ↦ explicitF_of_ne_zero hCpos.ne' k t
    rwa [heq]

/-! ### Derivatives of explicit solutions and `C → 0⁺` limit -/

private lemma hasDerivAt_quad_F (k t : ℝ) :
    HasDerivAt (fun s ↦ 1 + (k * s / 2) ^ 2) (k ^ 2 * t / 2) t := by
  have h1 : HasDerivAt (fun s ↦ k * s / 2) (k / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul k).div_const 2
  have h2 := (h1.pow 2).const_add 1
  convert h2 using 1
  ring

private lemma hasDerivAt_sqrt_quad_F (k t : ℝ) :
    HasDerivAt (fun s ↦ Real.sqrt (1 + (k * s / 2) ^ 2))
      ((k ^ 2 * t / 4) / Real.sqrt (1 + (k * t / 2) ^ 2)) t := by
  have h := (hasDerivAt_quad_F k t).sqrt (pos_one_add_quad _).ne'
  convert h using 1
  ring

/-- First derivative of `phiZero k`. -/
theorem hasDerivAt_phiZero (k t : ℝ) :
    HasDerivAt (phiZero k) (1 / Real.sqrt (1 + (k * t / 2) ^ 2) ^ 3) t := by
  have h := (hasDerivAt_id t).div (hasDerivAt_sqrt_quad_F k t)
    (Real.sqrt_pos.mpr (pos_one_add_quad _)).ne'
  refine h.congr_deriv ?_
  have hpos : 0 < 1 + (k * t / 2) ^ 2 := pos_one_add_quad _
  have hne : Real.sqrt (1 + (k * t / 2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  simp only [id_eq]
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Second derivative of `phiZero k`. -/
theorem hasDerivAt_deriv_phiZero (k t : ℝ) :
    HasDerivAt (deriv (phiZero k))
      (-(3 * k ^ 2 * t / 4) / Real.sqrt (1 + (k * t / 2) ^ 2) ^ 5) t := by
  have heq : deriv (phiZero k) = fun s ↦ (Real.sqrt (1 + (k * s / 2) ^ 2) ^ 3)⁻¹ := by
    ext s
    rw [(hasDerivAt_phiZero k s).deriv, one_div]
  rw [heq]
  have hpow := (hasDerivAt_sqrt_quad_F k t).pow 3
  have hne : Real.sqrt (1 + (k * t / 2) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (pos_one_add_quad _)).ne'
  have h := hpow.inv (pow_ne_zero 3 hne)
  convert h using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hne]

/-- First derivative of `psiZero k`. -/
theorem hasDerivAt_psiZero (k t : ℝ) :
    HasDerivAt (psiZero k) (-(k ^ 2 * t / 4) / Real.sqrt (1 + (k * t / 2) ^ 2) ^ 3) t := by
  have heq : psiZero k = fun s ↦ (Real.sqrt (1 + (k * s / 2) ^ 2))⁻¹ := by
    ext s; simp [psiZero]
  rw [heq]
  have hne : Real.sqrt (1 + (k * t / 2) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (pos_one_add_quad _)).ne'
  have h := (hasDerivAt_sqrt_quad_F k t).inv hne
  convert h using 1
  field_simp [hne]

/-- Second derivative of `psiZero k`. -/
theorem hasDerivAt_deriv_psiZero (k t : ℝ) :
    HasDerivAt (deriv (psiZero k))
      ((-k ^ 2 / 4 + k ^ 4 * t ^ 2 / 8) / Real.sqrt (1 + (k * t / 2) ^ 2) ^ 5) t := by
  have heq : deriv (psiZero k) =
      fun s ↦ -(k ^ 2 * s / 4) / Real.sqrt (1 + (k * s / 2) ^ 2) ^ 3 :=
    funext fun s ↦ (hasDerivAt_psiZero k s).deriv
  rw [heq]
  have hnum : HasDerivAt (fun s ↦ -(k ^ 2 * s / 4)) (-k ^ 2 / 4) t := by
    have h0 : HasDerivAt (fun s ↦ -(k ^ 2 * s / 4)) (-(k ^ 2 * 1 / 4)) t :=
      (((hasDerivAt_id t).const_mul (k ^ 2)).div_const 4).neg
    convert h0 using 1
    ring
  have hden := (hasDerivAt_sqrt_quad_F k t).pow 3
  have hpos : 0 < 1 + (k * t / 2) ^ 2 := pos_one_add_quad _
  have hne : Real.sqrt (1 + (k * t / 2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h := hnum.div hden (pow_ne_zero 3 hne)
  convert h using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hne]
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- First derivative of `fZero k`. -/
theorem hasDerivAt_fZero (k t : ℝ) :
    HasDerivAt (fZero k) (-(k ^ 2 * t / 2) / (1 + (k * t / 2) ^ 2)) t := by
  have h : HasDerivAt (fZero k) (-(k ^ 2 * t / 2 / (1 + (k * t / 2) ^ 2))) t :=
    ((hasDerivAt_quad_F k t).log (pos_one_add_quad _).ne').neg
  convert h using 1
  ring

/-- Second derivative of `fZero k`. -/
theorem hasDerivAt_deriv_fZero (k t : ℝ) :
    HasDerivAt (deriv (fZero k))
      (-(k ^ 2 * (4 - k ^ 2 * t ^ 2) / 8) / (1 + (k * t / 2) ^ 2) ^ 2) t := by
  have heq : deriv (fZero k) = fun s ↦ -(k ^ 2 * s / 2) / (1 + (k * s / 2) ^ 2) :=
    funext fun s ↦ (hasDerivAt_fZero k s).deriv
  rw [heq]
  have hnum : HasDerivAt (fun s ↦ -(k ^ 2 * s / 2)) (-k ^ 2 / 2) t := by
    have h0 : HasDerivAt (fun s ↦ -(k ^ 2 * s / 2)) (-(k ^ 2 * 1 / 2)) t :=
      (((hasDerivAt_id t).const_mul (k ^ 2)).div_const 2).neg
    convert h0 using 1
    ring
  have h := hnum.div (hasDerivAt_quad_F k t) (pos_one_add_quad _).ne'
  convert h using 1
  have hne : 1 + (k * t / 2) ^ 2 ≠ 0 := (pos_one_add_quad _).ne'
  field_simp [hne]
  ring

private lemma one_div_cosh_sq_eq (x : ℝ) : 1 / Real.cosh x ^ 2 = 1 - Real.tanh x ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp [hc]
  linarith [Real.cosh_sq_sub_sinh_sq x]

private noncomputable def uAux (k C t : ℝ) : ℝ :=
  (k / Real.sqrt C) * Real.tanh (Real.sqrt C * t / 2)

private lemma sqrt_uAux_props (x : ℝ) :
    0 < 1 + x ^ 2 ∧
    Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 ∧
    Real.sqrt (1 + x ^ 2) ≠ 0 := by
  have hpos : 0 < 1 + x ^ 2 := pos_one_add_quad x
  exact ⟨hpos, Real.sq_sqrt hpos.le, (Real.sqrt_pos.mpr hpos).ne'⟩

private lemma hasDerivAt_uAux {C : ℝ} (hC : 0 < C) (k t : ℝ) :
    HasDerivAt (uAux k C) ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2)) t := by
  have hsqC : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
  have harg : HasDerivAt (fun s ↦ Real.sqrt C * s / 2) (Real.sqrt C / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (Real.sqrt C)).div_const 2
  have htanh : HasDerivAt (fun s ↦ Real.tanh (Real.sqrt C * s / 2))
      ((1 - Real.tanh (Real.sqrt C * t / 2) ^ 2) * (Real.sqrt C / 2)) t := by
    have h0 := (Real.hasDerivAt_tanh (Real.sqrt C * t / 2)).comp t harg
    rw [one_div_cosh_sq_eq] at h0
    exact h0
  have hu := htanh.const_mul (k / Real.sqrt C)
  by_cases hk : k = 0
  · subst hk
    convert hu using 1
    · ext s; simp [uAux]
    · simp [uAux]
  · refine hu.congr_deriv ?_
    have hCsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
    simp only [uAux]
    field_simp [hsqC, hk]
    rw [hCsq]
    ring

private lemma sq_uAux_eq {C : ℝ} (hC : 0 < C) (k s : ℝ) :
    uAux k C s ^ 2 = (k ^ 2 / C) * Real.tanh (Real.sqrt C * s / 2) ^ 2 := by
  have hCsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
  simp only [uAux]
  rw [mul_pow, div_pow, hCsq]

private lemma hasDerivAt_phiPos {k C : ℝ} (hk : 0 < k) (hC : 0 < C) (t : ℝ) :
    HasDerivAt (phiPos k C)
      ((2 / k) * ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2)) /
        Real.sqrt (1 + uAux k C t ^ 2) ^ 3) t := by
  obtain ⟨hposD, hsqD, hneS⟩ := sqrt_uAux_props (uAux k C t)
  have hu := hasDerivAt_uAux hC k t
  have hS := ((hu.pow 2).const_add 1).sqrt hposD.ne'
  have heq : phiPos k C = fun s ↦ (2 / k) * (uAux k C s / Real.sqrt (1 + uAux k C s ^ 2)) := by
    ext s
    simp only [phiPos, uAux]
    field_simp [(Real.sqrt_pos.mpr hC).ne', hk.ne']
    rw [Real.sq_sqrt hC.le]
  rw [heq]
  have hdiv := (hu.div hS hneS).const_mul (2 / k)
  convert hdiv using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hneS, hk.ne']
  rw [hsqD]
  ring

private lemma hasDerivAt_deriv_phiPos {k C : ℝ} (hk : 0 < k) (hC : 0 < C) (t : ℝ) :
    HasDerivAt (deriv (phiPos k C))
      (((2 / k) *
          (-((k / 2) * (2 * (C / k ^ 2) * uAux k C t *
              ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2)))) *
            (1 + uAux k C t ^ 2) -
          3 * uAux k C t * ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2)) ^ 2)) /
        Real.sqrt (1 + uAux k C t ^ 2) ^ 5) t := by
  have heq : deriv (phiPos k C) = fun s ↦
      ((2 / k) * ((k / 2) * (1 - (C / k ^ 2) * uAux k C s ^ 2))) /
        Real.sqrt (1 + uAux k C s ^ 2) ^ 3 :=
    funext fun s ↦ (hasDerivAt_phiPos hk hC s).deriv
  rw [heq]
  obtain ⟨hposD, hsqD, hneS⟩ := sqrt_uAux_props (uAux k C t)
  have hu := hasDerivAt_uAux hC k t
  have hnum : HasDerivAt
      (fun s ↦ (2 / k) * ((k / 2) * (1 - (C / k ^ 2) * uAux k C s ^ 2)))
      ((2 / k) * ((k / 2) * (-(C / k ^ 2 * (2 * uAux k C t ^ 1 *
        ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2))))))) t :=
    ((((hu.pow 2).const_mul (C / k ^ 2)).const_sub 1).const_mul (k / 2)).const_mul (2 / k)
  have hden := (((hu.pow 2).const_add 1).sqrt hposD.ne').pow 3
  have h := hnum.div hden (pow_ne_zero 3 hneS)
  convert h using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hk.ne', hneS]
  rw [hsqD]

private lemma hasDerivAt_psiPos {C : ℝ} (hC : 0 < C) (k t : ℝ) :
    HasDerivAt (psiPos k C)
      (-(uAux k C t * ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2))) /
        Real.sqrt (1 + uAux k C t ^ 2) ^ 3) t := by
  obtain ⟨hposD, _, hneS⟩ := sqrt_uAux_props (uAux k C t)
  have hu := hasDerivAt_uAux hC k t
  have hS := ((hu.pow 2).const_add 1).sqrt hposD.ne'
  have heq : psiPos k C = fun s ↦ (Real.sqrt (1 + uAux k C s ^ 2))⁻¹ := by
    ext s; simp [psiPos, sq_uAux_eq hC k s]
  rw [heq]
  have hdiv := hS.inv hneS
  convert hdiv using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hneS]

private lemma hasDerivAt_deriv_psiPos {k C : ℝ} (hk : 0 < k) (hC : 0 < C) (t : ℝ) :
    HasDerivAt (deriv (psiPos k C))
      (((-(((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2)) ^ 2 +
            uAux k C t * ((k / 2) * (-(2 * (C / k ^ 2) * uAux k C t *
              ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2)))))) *
          (1 + uAux k C t ^ 2)) +
        3 * uAux k C t ^ 2 * ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2)) ^ 2) /
        Real.sqrt (1 + uAux k C t ^ 2) ^ 5) t := by
  have heq : deriv (psiPos k C) = fun s ↦
      -(uAux k C s * ((k / 2) * (1 - (C / k ^ 2) * uAux k C s ^ 2))) /
        Real.sqrt (1 + uAux k C s ^ 2) ^ 3 :=
    funext fun s ↦ (hasDerivAt_psiPos hC k s).deriv
  rw [heq]
  obtain ⟨hposD, hsqD, hneS⟩ := sqrt_uAux_props (uAux k C t)
  have hu := hasDerivAt_uAux hC k t
  have hu' : HasDerivAt (fun s ↦ (k / 2) * (1 - (C / k ^ 2) * uAux k C s ^ 2))
      ((k / 2) * (-(C / k ^ 2 * (2 * uAux k C t ^ 1 *
        ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2)))))) t :=
    (((hu.pow 2).const_mul (C / k ^ 2)).const_sub 1).const_mul (k / 2)
  have hden := (((hu.pow 2).const_add 1).sqrt hposD.ne').pow 3
  have h := (hu.mul hu').neg.div hden (pow_ne_zero 3 hneS)
  convert h using 1
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hk.ne', hneS]
  rw [hsqD]
  ring

private lemma hasDerivAt_fPos {k C : ℝ} (hk : 0 < k) (hC : 0 < C) (t : ℝ) :
    HasDerivAt (fPos k C)
      (-(C / k) * uAux k C t -
        2 * uAux k C t * ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2)) /
          (1 + uAux k C t ^ 2)) t := by
  have hnum_pos : 0 < 1 - (C / k ^ 2) * uAux k C t ^ 2 := by
    have h1 : 1 - (C / k ^ 2) * uAux k C t ^ 2 =
        1 - Real.tanh (Real.sqrt C * t / 2) ^ 2 := by
      rw [sq_uAux_eq hC k t]
      field_simp [hk.ne', hC.ne']
    rw [h1]
    linarith [Real.tanh_sq_lt_one (Real.sqrt C * t / 2)]
  have hden_pos : 0 < 1 + uAux k C t ^ 2 := pos_one_add_quad _
  have heq : fPos k C =
      fun s ↦ Real.log (1 - (C / k ^ 2) * uAux k C s ^ 2) - Real.log (1 + uAux k C s ^ 2) := by
    ext s
    simp only [fPos]
    rw [fPos_arg_eq hk.ne' hC s, ← sq_uAux_eq hC k s]
    have h1 : 1 - Real.tanh (Real.sqrt C * s / 2) ^ 2 =
        1 - (C / k ^ 2) * uAux k C s ^ 2 := by
      rw [sq_uAux_eq hC k s]
      field_simp [hk.ne', hC.ne']
    rw [h1, Real.log_div]
    · exact (by rw [← h1]; linarith [Real.tanh_sq_lt_one (Real.sqrt C * s / 2)])
    · exact (pos_one_add_quad _).ne'
  rw [heq]
  have hu := hasDerivAt_uAux hC k t
  have h1 : HasDerivAt (fun s ↦ 1 - (C / k ^ 2) * uAux k C s ^ 2)
      (-((C / k ^ 2) * (2 * uAux k C t ^ 1 *
        ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2))))) t :=
    ((hu.pow 2).const_mul (C / k ^ 2)).const_sub 1
  have h2 : HasDerivAt (fun s ↦ 1 + uAux k C s ^ 2)
      (2 * uAux k C t ^ 1 * ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2))) t :=
    (hu.pow 2).const_add 1
  have hsub := (h1.log hnum_pos.ne').sub (h2.log hden_pos.ne')
  convert hsub using 1
  simp only [pow_one]
  have hnum_ne : 1 - (C / k ^ 2) * uAux k C t ^ 2 ≠ 0 := hnum_pos.ne'
  have hrew : 1 - (C / k ^ 2) * uAux k C t ^ 2 = (k ^ 2 - C * uAux k C t ^ 2) / k ^ 2 := by
    field_simp [hk.ne']
  rw [hrew]
  have hnum_ne2 : k ^ 2 - C * uAux k C t ^ 2 ≠ 0 := by
    intro h0
    apply hnum_ne
    rw [hrew, h0, zero_div]
  field_simp [hk.ne', hnum_ne2, hden_pos.ne']

private lemma hasDerivAt_deriv_fPos {k C : ℝ} (hk : 0 < k) (hC : 0 < C) (t : ℝ) :
    HasDerivAt (deriv (fPos k C))
      (-(C / k) * ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2)) -
        ((2 * ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2)) ^ 2 +
            2 * uAux k C t * ((k / 2) * (-(2 * (C / k ^ 2) * uAux k C t *
              ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2)))))) *
          (1 + uAux k C t ^ 2) -
          4 * uAux k C t ^ 2 * ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2)) ^ 2) /
          (1 + uAux k C t ^ 2) ^ 2) t := by
  have heq : deriv (fPos k C) = fun s ↦
      -(C / k) * uAux k C s -
        2 * uAux k C s * ((k / 2) * (1 - (C / k ^ 2) * uAux k C s ^ 2)) /
          (1 + uAux k C s ^ 2) :=
    funext fun s ↦ (hasDerivAt_fPos hk hC s).deriv
  rw [heq]
  have hden_pos : 0 < 1 + uAux k C t ^ 2 := pos_one_add_quad _
  have hu := hasDerivAt_uAux hC k t
  have hu' : HasDerivAt (fun s ↦ (k / 2) * (1 - (C / k ^ 2) * uAux k C s ^ 2))
      ((k / 2) * (-(C / k ^ 2 * (2 * uAux k C t ^ 1 *
        ((k / 2) * (1 - (C / k ^ 2) * uAux k C t ^ 2)))))) t :=
    (((hu.pow 2).const_mul (C / k ^ 2)).const_sub 1).const_mul (k / 2)
  have hD := (hu.pow 2).const_add 1
  have hsub := (hu.const_mul (-(C / k))).sub (((hu.const_mul 2).mul hu').div hD hden_pos.ne')
  convert hsub using 1
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hk.ne', hden_pos.ne']
  ring

/-- Normalized initial derivative `φ'(0) = 1` for `k > 0, C ≥ 0`. -/
theorem deriv_explicitPhi_zero {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    deriv (explicitPhi k C) 0 = 1 := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · have heq : explicitPhi k 0 = phiZero k := funext fun t ↦ explicitPhi_zero_C k t
    rw [heq, (hasDerivAt_phiZero k 0).deriv]
    simp
  · have heq : explicitPhi k C = phiPos k C := funext fun t ↦ explicitPhi_of_ne_zero hCpos.ne' k t
    rw [heq, (hasDerivAt_phiPos hk hCpos 0).deriv]
    simp [uAux, hk.ne']

/-- Normalized initial derivative `ψ'(0) = 0` for `C ≥ 0`. -/
theorem deriv_explicitPsi_zero {C : ℝ} (hC : 0 ≤ C) (k : ℝ) :
    deriv (explicitPsi k C) 0 = 0 := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · have heq : explicitPsi k 0 = psiZero k := funext fun t ↦ explicitPsi_zero_C k t
    rw [heq, (hasDerivAt_psiZero k 0).deriv]
    simp
  · have heq : explicitPsi k C = psiPos k C := funext fun t ↦ explicitPsi_of_ne_zero hCpos.ne' k t
    rw [heq, (hasDerivAt_psiPos hCpos k 0).deriv]
    simp [uAux]

/-- Normalized initial derivative `f'(0) = 0` for `k > 0, C ≥ 0`. -/
theorem deriv_explicitF_zero {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    deriv (explicitF k C) 0 = 0 := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · have heq : explicitF k 0 = fZero k := funext fun t ↦ explicitF_zero_C k t
    rw [heq, (hasDerivAt_fZero k 0).deriv]
    simp
  · have heq : explicitF k C = fPos k C := funext fun t ↦ explicitF_of_ne_zero hCpos.ne' k t
    rw [heq, (hasDerivAt_fPos hk hCpos 0).deriv]
    simp [uAux]

private lemma tendsto_tanh_div_sqrt (t : ℝ) :
    Tendsto (fun C : ℝ ↦ Real.tanh (Real.sqrt C * t / 2) / Real.sqrt C) (𝓝[>] 0) (𝓝 (t / 2)) := by
  by_cases ht : t = 0
  · subst ht
    simp
  · have hd0 : HasDerivAt Real.tanh 1 0 := by
      simpa using Real.hasDerivAt_tanh 0
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (Real.tanh (0 + h) - Real.tanh 0))
        (𝓝[≠] 0) (𝓝 1) :=
      hasDerivAt_iff_tendsto_slope_zero.mp hd0
    have harg_tendsto : Tendsto (fun C : ℝ ↦ Real.sqrt C * t / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun C : ℝ ↦ Real.sqrt C * t / 2) (𝓝 0) (𝓝 (Real.sqrt 0 * t / 2)) :=
          ((Real.continuous_sqrt.tendsto 0).mul tendsto_const_nhds).div_const 2
        simpa using h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with C (hC : 0 < C)
        have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
        simp only [mem_compl_iff, mem_singleton_iff]
        exact div_ne_zero (mul_ne_zero hsqC.ne' ht) two_ne_zero
    have hcomp : Tendsto
        (fun C : ℝ ↦ (t / 2) * ((Real.sqrt C * t / 2)⁻¹ •
          (Real.tanh (0 + Real.sqrt C * t / 2) - Real.tanh 0)))
        (𝓝[>] 0) (𝓝 ((t / 2) * 1)) :=
      (hslope.comp harg_tendsto).const_mul (t / 2)
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with C (hC : 0 < C)
    have hsqC : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
    simp only [zero_add, Real.tanh_zero, sub_zero, smul_eq_mul]
    field_simp [hsqC, ht]

/-- Limit as `C → 0⁺` recovering the `C = 0` profile. -/
theorem tendsto_explicit_nhdsGT_zero {k : ℝ} (hk : 0 < k) (t : ℝ) :
    Tendsto (fun C ↦ (explicitPhi k C t, explicitPsi k C t, explicitF k C t))
      (𝓝[>] 0) (𝓝 (phiZero k t, psiZero k t, fZero k t)) := by
  have h1 := tendsto_tanh_div_sqrt t
  have h2 : Tendsto (fun C : ℝ ↦ (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2)
      (𝓝[>] 0) (𝓝 ((k * t / 2) ^ 2)) := by
    have hsq : Tendsto
        (fun C : ℝ ↦ k ^ 2 * (Real.tanh (Real.sqrt C * t / 2) / Real.sqrt C) ^ 2)
        (𝓝[>] 0) (𝓝 (k ^ 2 * (t / 2) ^ 2)) :=
      (h1.pow 2).const_mul (k ^ 2)
    have hrw : k ^ 2 * (t / 2) ^ 2 = (k * t / 2) ^ 2 := by ring
    rw [hrw] at hsq
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with C (hC : 0 < C)
    have hCsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
    field_simp [hC.ne']
    rw [hCsq]
    ring
  have hden_lim : Tendsto
      (fun C : ℝ ↦ Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2))
      (𝓝[>] 0) (𝓝 (Real.sqrt (1 + (k * t / 2) ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add h2)
  have hden_ne : Real.sqrt (1 + (k * t / 2) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (pos_one_add_quad _)).ne'
  have hphi : Tendsto (fun C ↦ explicitPhi k C t) (𝓝[>] 0) (𝓝 (phiZero k t)) := by
    have hlim : Tendsto
        (fun C : ℝ ↦ (2 * (Real.tanh (Real.sqrt C * t / 2) / Real.sqrt C)) /
          Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2))
        (𝓝[>] 0) (𝓝 (2 * (t / 2) / Real.sqrt (1 + (k * t / 2) ^ 2))) :=
      (h1.const_mul 2).div hden_lim hden_ne
    have hrw : 2 * (t / 2) / Real.sqrt (1 + (k * t / 2) ^ 2) = phiZero k t := by
      simp [phiZero]; ring
    rw [hrw] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with C (hC : 0 < C)
    rw [explicitPhi_of_ne_zero hC.ne', phiPos]
    ring
  have hpsi : Tendsto (fun C ↦ explicitPsi k C t) (𝓝[>] 0) (𝓝 (psiZero k t)) := by
    have hlim : Tendsto
        (fun C : ℝ ↦ 1 / Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2))
        (𝓝[>] 0) (𝓝 (1 / Real.sqrt (1 + (k * t / 2) ^ 2))) :=
      tendsto_const_nhds.div hden_lim hden_ne
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with C (hC : 0 < C)
    rw [explicitPsi_of_ne_zero hC.ne', psiPos]
  have htanh0 : Tendsto (fun C : ℝ ↦ Real.tanh (Real.sqrt C * t / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun C : ℝ ↦ Real.tanh (Real.sqrt C * t / 2)) (𝓝 0)
        (𝓝 (Real.tanh (Real.sqrt 0 * t / 2))) :=
      (Real.continuous_tanh.tendsto _).comp
        (((Real.continuous_sqrt.tendsto 0).mul tendsto_const_nhds).div_const 2)
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hf : Tendsto (fun C ↦ explicitF k C t) (𝓝[>] 0) (𝓝 (fZero k t)) := by
    have hnum_lim : Tendsto (fun C : ℝ ↦ 1 - Real.tanh (Real.sqrt C * t / 2) ^ 2)
        (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (htanh0.pow 2)
    have hq_lim := hnum_lim.div (tendsto_const_nhds.add h2) (pos_one_add_quad _).ne'
    have hlog_lim : Tendsto
        (fun C : ℝ ↦ Real.log ((1 - Real.tanh (Real.sqrt C * t / 2) ^ 2) /
          (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2)))
        (𝓝[>] 0) (𝓝 (Real.log (1 / (1 + (k * t / 2) ^ 2)))) :=
      (Real.continuousAt_log (by positivity : (1 : ℝ) / (1 + (k * t / 2) ^ 2) ≠ 0)).tendsto.comp
        hq_lim
    have hrw : Real.log (1 / (1 + (k * t / 2) ^ 2)) = fZero k t := by
      simp [fZero, Real.log_inv]
    rw [hrw] at hlog_lim
    refine hlog_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with C (hC : 0 < C)
    rw [explicitF_of_ne_zero hC.ne', fPos, fPos_arg_eq hk.ne' hC t]
  exact hphi.prodMk_nhds (hpsi.prodMk_nhds hf)

/-! ### Reduced ODE system and direct verification -/

/-- Normalized reduced Einstein and dilaton ODE system on `[0, T)` (`\eqref{eq:phi''}`–
`\eqref{eq:conservationlawreduced}`, `\eqref{eq:boundaryconditions}`). -/
structure IsNormalizedCylindricalReducedODEOn (k C T : ℝ) (φ ψ f : ℝ → ℝ) : Prop where
  T_pos : 0 < T
  smooth_phi : ContDiff ℝ ∞ φ
  smooth_psi : ContDiff ℝ ∞ ψ
  smooth_f : ContDiff ℝ ∞ f
  phi_pos : ∀ {t : ℝ}, 0 < t → t < T → 0 < φ t
  psi_pos : ∀ {t : ℝ}, 0 ≤ t → t < T → 0 < ψ t
  phi_zero : φ 0 = 0
  deriv_phi_zero : deriv φ 0 = 1
  psi_zero : ψ 0 = 1
  deriv_psi_zero : deriv ψ 0 = 0
  f_zero : f 0 = 0
  deriv_f_zero : deriv f 0 = 0
  eq_phi_second : ∀ {t : ℝ}, 0 < t → t < T →
    deriv (deriv φ) t =
      -(deriv ψ t / ψ t) * deriv φ t + deriv f t * deriv φ t -
        (1 / 2) * k ^ 2 * Real.exp (2 * f t) * φ t
  eq_psi_second : ∀ {t : ℝ}, 0 < t → t < T →
    deriv (deriv ψ) t =
      -(deriv φ t / φ t) * deriv ψ t + deriv f t * deriv ψ t -
        (1 / 2) * k ^ 2 * Real.exp (2 * f t) * ψ t
  eq_f_second : ∀ {t : ℝ}, 0 < t → t < T →
    deriv (deriv f) t =
      (deriv φ t / φ t + deriv ψ t / ψ t) * deriv f t -
        2 * (deriv φ t * deriv ψ t / (φ t * ψ t)) -
        (1 / 2) * k ^ 2 * Real.exp (2 * f t)
  eq_dilaton : ∀ {t : ℝ}, 0 < t → t < T →
    -deriv (deriv f) t - (deriv φ t / φ t + deriv ψ t / ψ t) * deriv f t +
      (deriv f t) ^ 2 - k ^ 2 * Real.exp (2 * f t) = C

/-- Global normalized reduced Einstein and dilaton ODE system on `[0, ∞)`. -/
structure IsNormalizedCylindricalReducedODE (k C : ℝ) (φ ψ f : ℝ → ℝ) : Prop where
  smooth_phi : ContDiff ℝ ∞ φ
  smooth_psi : ContDiff ℝ ∞ ψ
  smooth_f : ContDiff ℝ ∞ f
  phi_pos : ∀ {t : ℝ}, 0 < t → 0 < φ t
  psi_pos : ∀ {t : ℝ}, 0 ≤ t → 0 < ψ t
  phi_zero : φ 0 = 0
  deriv_phi_zero : deriv φ 0 = 1
  psi_zero : ψ 0 = 1
  deriv_psi_zero : deriv ψ 0 = 0
  f_zero : f 0 = 0
  deriv_f_zero : deriv f 0 = 0
  eq_phi_second : ∀ {t : ℝ}, 0 < t →
    deriv (deriv φ) t =
      -(deriv ψ t / ψ t) * deriv φ t + deriv f t * deriv φ t -
        (1 / 2) * k ^ 2 * Real.exp (2 * f t) * φ t
  eq_psi_second : ∀ {t : ℝ}, 0 < t →
    deriv (deriv ψ) t =
      -(deriv φ t / φ t) * deriv ψ t + deriv f t * deriv ψ t -
        (1 / 2) * k ^ 2 * Real.exp (2 * f t) * ψ t
  eq_f_second : ∀ {t : ℝ}, 0 < t →
    deriv (deriv f) t =
      (deriv φ t / φ t + deriv ψ t / ψ t) * deriv f t -
        2 * (deriv φ t * deriv ψ t / (φ t * ψ t)) -
        (1 / 2) * k ^ 2 * Real.exp (2 * f t)
  eq_dilaton : ∀ {t : ℝ}, 0 < t →
    -deriv (deriv f) t - (deriv φ t / φ t + deriv ψ t / ψ t) * deriv f t +
      (deriv f t) ^ 2 - k ^ 2 * Real.exp (2 * f t) = C

/-- Restrict a global normalized reduced ODE solution to `[0, T)`. -/
theorem IsNormalizedCylindricalReducedODE.toOn {k C : ℝ} {φ ψ f : ℝ → ℝ}
    (h : IsNormalizedCylindricalReducedODE k C φ ψ f) {T : ℝ} (hT : 0 < T) :
    IsNormalizedCylindricalReducedODEOn k C T φ ψ f where
  T_pos := hT
  smooth_phi := h.smooth_phi
  smooth_psi := h.smooth_psi
  smooth_f := h.smooth_f
  phi_pos ht _ := h.phi_pos ht
  psi_pos ht _ := h.psi_pos ht
  phi_zero := h.phi_zero
  deriv_phi_zero := h.deriv_phi_zero
  psi_zero := h.psi_zero
  deriv_psi_zero := h.deriv_psi_zero
  f_zero := h.f_zero
  deriv_f_zero := h.deriv_f_zero
  eq_phi_second ht _ := h.eq_phi_second ht
  eq_psi_second ht _ := h.eq_psi_second ht
  eq_f_second ht _ := h.eq_f_second ht
  eq_dilaton ht _ := h.eq_dilaton ht

/-- **Remark 4.8**: Direct verification of the reduced Einstein and
dilaton ODE system (`\eqref{eq:phi''}`–`\eqref{eq:conservationlawreduced}`) for `C = 0` via the
explicit derivatives in terms of `F(t) = 1 + (k t / 2)²`. -/
theorem remark_sanityCheck_zero_C {k : ℝ} (hk : 0 < k) :
    IsNormalizedCylindricalReducedODE k 0 (explicitPhi k 0) (explicitPsi k 0) (explicitF k 0) := by
  have heqφ : explicitPhi k 0 = phiZero k := funext fun t ↦ explicitPhi_zero_C k t
  have heqψ : explicitPsi k 0 = psiZero k := funext fun t ↦ explicitPsi_zero_C k t
  have heqf : explicitF k 0 = fZero k := funext fun t ↦ explicitF_zero_C k t
  refine
    { smooth_phi := (contDiff_explicitPhi le_rfl k).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)
      smooth_psi := (contDiff_explicitPsi le_rfl k).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)
      smooth_f := (contDiff_explicitF hk le_rfl).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)
      phi_pos := fun ht ↦ explicitPhi_pos le_rfl ht k
      psi_pos := fun _ ↦ explicitPsi_pos le_rfl k _
      phi_zero := explicitPhi_at_zero k 0
      deriv_phi_zero := deriv_explicitPhi_zero hk le_rfl
      psi_zero := explicitPsi_at_zero k 0
      deriv_psi_zero := deriv_explicitPsi_zero le_rfl k
      f_zero := explicitF_at_zero k 0
      deriv_f_zero := deriv_explicitF_zero hk le_rfl
      eq_phi_second := ?_
      eq_psi_second := ?_
      eq_f_second := ?_
      eq_dilaton := ?_ }
  all_goals
    intro t ht
    rw [heqφ, heqψ, heqf]
    simp only [(hasDerivAt_phiZero k t).deriv, (hasDerivAt_deriv_phiZero k t).deriv,
      (hasDerivAt_psiZero k t).deriv, (hasDerivAt_deriv_psiZero k t).deriv,
      (hasDerivAt_fZero k t).deriv, (hasDerivAt_deriv_fZero k t).deriv,
      phiZero, psiZero, fZero]
    obtain ⟨hpos, hsq, hneS⟩ := sqrt_uAux_props (k * t / 2)
    have hexp : Real.exp (2 * -Real.log (1 + (k * t / 2) ^ 2)) =
        (1 + (k * t / 2) ^ 2)⁻¹ ^ 2 := by
      rw [show 2 * -Real.log (1 + (k * t / 2) ^ 2) =
          (2 : ℕ) * Real.log ((1 + (k * t / 2) ^ 2)⁻¹) by rw [Real.log_inv]; norm_num,
        Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hpos)]
    rw [hexp]
    field_simp [ht.ne', hpos.ne', hneS]
    have hsq2 : Real.sqrt ((2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2) ^ 2 =
        (2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2 := Real.sq_sqrt (by positivity)
    try rw [show Real.sqrt ((2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2) ^ 4 =
        (Real.sqrt ((2 ^ 2 + k ^ 2 * t ^ 2) / 2 ^ 2) ^ 2) ^ 2 by ring]
    rw [hsq2]
    ring

/-- **Proposition 4.6, Part II (Existence)**: For every
`k > 0` and `C ≥ 0`, `(explicitPhi k C, explicitPsi k C, explicitF k C)` solves
`IsNormalizedCylindricalReducedODE k C`. -/
theorem isNormalizedCylindricalReducedODE_explicit {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    IsNormalizedCylindricalReducedODE k C
      (explicitPhi k C) (explicitPsi k C) (explicitF k C) := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · exact remark_sanityCheck_zero_C hk
  · have heqφ : explicitPhi k C = phiPos k C := funext fun t ↦ explicitPhi_of_ne_zero hCpos.ne' k t
    have heqψ : explicitPsi k C = psiPos k C := funext fun t ↦ explicitPsi_of_ne_zero hCpos.ne' k t
    have heqf : explicitF k C = fPos k C := funext fun t ↦ explicitF_of_ne_zero hCpos.ne' k t
    refine
      { smooth_phi := (contDiff_explicitPhi hC k).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)
        smooth_psi := (contDiff_explicitPsi hC k).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)
        smooth_f := (contDiff_explicitF hk hC).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)
        phi_pos := fun ht ↦ explicitPhi_pos hC ht k
        psi_pos := fun _ ↦ explicitPsi_pos hC k _
        phi_zero := explicitPhi_at_zero k C
        deriv_phi_zero := deriv_explicitPhi_zero hk hC
        psi_zero := explicitPsi_at_zero k C
        deriv_psi_zero := deriv_explicitPsi_zero hC k
        f_zero := explicitF_at_zero k C
        deriv_f_zero := deriv_explicitF_zero hk hC
        eq_phi_second := ?_
        eq_psi_second := ?_
        eq_f_second := ?_
        eq_dilaton := ?_ }
    all_goals
      intro t ht
      rw [heqφ, heqψ, heqf]
      simp only [(hasDerivAt_phiPos hk hCpos t).deriv, (hasDerivAt_deriv_phiPos hk hCpos t).deriv,
        (hasDerivAt_psiPos hCpos k t).deriv, (hasDerivAt_deriv_psiPos hk hCpos t).deriv,
        (hasDerivAt_fPos hk hCpos t).deriv, (hasDerivAt_deriv_fPos hk hCpos t).deriv]
      obtain ⟨hposD, hsqD, hneS⟩ := sqrt_uAux_props (uAux k C t)
      have hu_pos : 0 < uAux k C t := by
        have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hCpos
        have htanh : 0 < Real.tanh (Real.sqrt C * t / 2) := by
          rw [← Real.tanh_zero]
          exact Real.tanh_strictMono (by positivity)
        simp only [uAux]
        positivity
      have hnum_pos : 0 < 1 - (C / k ^ 2) * uAux k C t ^ 2 := by
        have h1 : 1 - (C / k ^ 2) * uAux k C t ^ 2 =
            1 - Real.tanh (Real.sqrt C * t / 2) ^ 2 := by
          rw [sq_uAux_eq hCpos k t]; field_simp [hk.ne', hCpos.ne']
        rw [h1]
        linarith [Real.tanh_sq_lt_one (Real.sqrt C * t / 2)]
      have hφ_eq : phiPos k C t = (2 / k) * (uAux k C t / Real.sqrt (1 + uAux k C t ^ 2)) := by
        simp only [phiPos, uAux]
        field_simp [(Real.sqrt_pos.mpr hCpos).ne', hk.ne']
        rw [Real.sq_sqrt hCpos.le]
      have hψ_eq : psiPos k C t = 1 / Real.sqrt (1 + uAux k C t ^ 2) := by
        simp only [psiPos, sq_uAux_eq hCpos k t]
      have hexp_eq : Real.exp (2 * fPos k C t) =
          ((1 - (C / k ^ 2) * uAux k C t ^ 2) / (1 + uAux k C t ^ 2)) ^ 2 := by
        simp only [fPos]
        rw [fPos_arg_eq hk.ne' hCpos t, ← sq_uAux_eq hCpos k t]
        have h1 : 1 - Real.tanh (Real.sqrt C * t / 2) ^ 2 =
            1 - (C / k ^ 2) * uAux k C t ^ 2 := by
          rw [sq_uAux_eq hCpos k t]; field_simp [hk.ne', hCpos.ne']
        rw [h1,
          show 2 * Real.log ((1 - (C / k ^ 2) * uAux k C t ^ 2) / (1 + uAux k C t ^ 2)) =
              (2 : ℕ) * Real.log ((1 - (C / k ^ 2) * uAux k C t ^ 2) / (1 + uAux k C t ^ 2)) by
            norm_num,
          Real.exp_nat_mul, Real.exp_log (div_pos hnum_pos hposD)]
      rw [hφ_eq, hψ_eq, hexp_eq]
      field_simp [hk.ne', hCpos.ne', hu_pos.ne', hneS, hposD.ne', hnum_pos.ne']
      try rw [show Real.sqrt (1 + uAux k C t ^ 2) ^ 4 =
          (Real.sqrt (1 + uAux k C t ^ 2) ^ 2) ^ 2 by ring]
      rw [hsqD]
      ring

/-- **Remark 4.7 (`Section 4.1`, constant-`f` remark)**: Among the explicit profiles with `k ≥ 0`
and `C ≥ 0`, `f(t)` is constant on `[0, ∞)` if and only if `k = 0`, in which case `f(t) = 0`
identically. -/
theorem eq_zero_of_explicitF_const {k C : ℝ} (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hconst : ∀ {t : ℝ}, 0 ≤ t → explicitF k C t = explicitF k C 0) :
    k = 0 ∧ ∀ t : ℝ, explicitF k C t = 0 := by
  have hf2 : explicitF k C 2 = 0 := (hconst zero_le_two).trans (explicitF_at_zero k C)
  have hk0 : k = 0 := by
    rcases eq_or_lt_of_le hk with rfl | hkpos
    · rfl
    · exfalso
      rcases eq_or_lt_of_le hC with rfl | hCpos
      · rw [explicitF_zero_C, fZero] at hf2
        have hexp := congrArg Real.exp hf2
        rw [Real.exp_neg, Real.exp_log (pos_one_add_quad _), Real.exp_zero, inv_eq_one] at hexp
        have : 0 < (k * 2 / 2) ^ 2 := by positivity
        linarith
      · rw [explicitF_of_ne_zero hCpos.ne', fPos, fPos_arg_eq hkpos.ne' hCpos 2] at hf2
        have hnum : 0 < 1 - Real.tanh (Real.sqrt C * 2 / 2) ^ 2 := by
          linarith [Real.tanh_sq_lt_one (Real.sqrt C * 2 / 2)]
        have hexp := congrArg Real.exp hf2
        rw [Real.exp_log (div_pos hnum (pos_pos_denom hCpos k 2)), Real.exp_zero] at hexp
        have hden_ne := (pos_pos_denom hCpos k 2).ne'
        rw [div_eq_one_iff_eq hden_ne] at hexp
        have htanh_pos : 0 < Real.tanh (Real.sqrt C * 2 / 2) := by
          rw [← Real.tanh_zero]
          exact Real.tanh_strictMono (by positivity)
        have hsq_pos : 0 < Real.tanh (Real.sqrt C * 2 / 2) ^ 2 := sq_pos_of_pos htanh_pos
        have hcoeff_pos : 0 < 1 + k ^ 2 / C := by positivity
        nlinarith
  refine ⟨hk0, fun t ↦ ?_⟩
  subst hk0
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · simp [fZero]
  · simp only [explicitF_of_ne_zero hCpos.ne', fPos, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, sub_zero, add_zero]
    norm_num

end Papers.arxiv_2606_03983
