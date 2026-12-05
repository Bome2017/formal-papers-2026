module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.UnboundedHeatKernels

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Unbounded-Domain Non-Vacuity Witnesses and Compiled-Statement Counterexample

Global classical `x`-independent odd heat-kernel solutions of `IsPoiseuilleNSBSolution` on `ℝ`
and `[0, ∞)`, joint non-vacuity of Theorems 1.1 and 1.2 across all three vertical domains, and
counterexample to literal `\eqref{2.14}` under `\eqref{2.4}` for Nangao Zhang, *Stability threshold
of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations* (`arXiv:2610.07598`,
`arXiv:2610.07598v1`), under standard Lean axioms.

## Main declarations

* `isPoiseuilleNSBSolution_unbounded_explicit`: global smooth odd heat-kernel solutions of
  `IsPoiseuilleNSBSolution` on `.wholeLine` and `.halfLine`.
* `unbounded_initial_bounds_and_nondeg`: explicit amplitude scaling on unbounded domains
  satisfying the initial smallness bounds and non-degeneracy conditions.
* `exists_nondegenerate_poiseuilleNSBSolution`: joint non-vacuity of Theorems 1.1 and 1.2 on all
  three domains `D` (`ℝ`, `[0, ∞)`, `[-1, 1]`) and all `0 < ν, μ ≤ 1`, `m : ℝ`, `ε₀ > 0`.
* `exists_unbounded_counterexample_literal_zeroOmega`: global classical solutions of `\eqref{1.3}`
  on `D` (`D.IsUnbounded`) satisfying `\eqref{1.4}`–`\eqref{1.5}` that refute literal
  `\eqref{2.14}` under `\eqref{2.4}` as `ν → 0`.

## Source correspondence

Corresponds to `arXiv:2610.07598` (`arXiv:2610.07598v1`):
* Section 1, `\eqref{1.3}`, `\eqref{1.4}`–`\eqref{1.5}`, Theorem 1.1 (`\label{thm1.1}`), and
  Theorem 1.2 (`\label{thm1.2}`).
* Section 2, `\eqref{2.4}`, `\eqref{2.14}`, Proposition 2.1.

## Formalization notes

1. In `\eqref{2.4}`, including the unscaled `\|\partial_y u_0\|^2` term in `\mathcal{D}_{\omega,0}`
   makes `\eqref{2.14}` fail on `x`-independent odd heat-kernel perturbations as `\nu \to 0`
   (`exists_unbounded_counterexample_literal_zeroOmega`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex

/-! ### 1. Scaling Laws and Continuity on Unbounded Domains -/

private lemma yNormSq_comp_sqrt_mul {D : VerticalDomain} (hD : D.IsUnbounded)
    {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    yNormSq D (fun y ↦ f (y / Real.sqrt s)) = Real.sqrt s * yNormSq D f := by
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  rw [yNormSq_def, yNormSq_def, VerticalDomain.measure_def]
  cases D with
  | channel => exact False.elim (VerticalDomain.not_isUnbounded_channel hD)
  | wholeLine =>
    simp only [VerticalDomain.domainSet_wholeLine, Measure.restrict_univ, Real.norm_eq_abs, sq_abs]
    have hcomp := Measure.integral_comp_mul_left (fun y ↦ f y ^ 2) ((Real.sqrt s)⁻¹)
    simp only [inv_inv, smul_eq_mul, abs_of_pos hsq] at hcomp
    simpa [div_eq_mul_inv, mul_comm] using hcomp
  | halfLine =>
    simp only [VerticalDomain.domainSet_halfLine, Real.norm_eq_abs, sq_abs]
    rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    have hcomp := integral_comp_mul_left_Ioi (fun y ↦ f y ^ 2) 0 (inv_pos.mpr hsq)
    simp only [inv_inv, mul_zero, smul_eq_mul] at hcomp
    simpa [div_eq_mul_inv, mul_comm] using hcomp

private lemma yNormSq_unboundedOmega0_scaling {D : VerticalDomain} (hD : D.IsUnbounded)
    (A ν τ : ℝ) (hτ : 0 < heatTau ν τ) :
    (yNormSq D (unboundedOmega0 A ν τ) =
      A ^ 2 * (heatTau ν τ) ^ (-(7 / 2 : ℝ)) *
        yNormSq D (fun z ↦ (-6 * z + 4 * z ^ 3) * Real.exp (-z ^ 2))) ∧
    (yNormSq D (dyFun (unboundedOmega0 A ν τ)) =
      A ^ 2 * (heatTau ν τ) ^ (-(9 / 2 : ℝ)) *
        yNormSq D (fun z ↦ (-6 + 24 * z ^ 2 - 8 * z ^ 4) * Real.exp (-z ^ 2))) ∧
    (yNormSq D (fun y ↦ y * dyFun (unboundedOmega0 A ν τ) y) =
      A ^ 2 * (heatTau ν τ) ^ (-(7 / 2 : ℝ)) *
        yNormSq D (fun z ↦ z * (-6 + 24 * z ^ 2 - 8 * z ^ 4) * Real.exp (-z ^ 2))) ∧
    (yNormSq D (dyyFun (unboundedOmega0 A ν τ)) =
      A ^ 2 * (heatTau ν τ) ^ (-(11 / 2 : ℝ)) *
        yNormSq D (fun z ↦ (60 * z - 80 * z ^ 3 + 16 * z ^ 5) * Real.exp (-z ^ 2))) ∧
    (yNormSq D (fun y ↦ y * dyyFun (unboundedOmega0 A ν τ) y) =
      A ^ 2 * (heatTau ν τ) ^ (-(9 / 2 : ℝ)) *
        yNormSq D (fun z ↦ z * (60 * z - 80 * z ^ 3 + 16 * z ^ 5) * Real.exp (-z ^ 2))) := by
  let s := heatTau ν τ
  have hs : 0 < s := hτ
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hsr : Real.sqrt s = s ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow s
  have hfn0 : unboundedOmega0 A ν τ = fun y ↦
      (A * s ^ (-2 : ℝ)) * ((-6 * (y / Real.sqrt s) + 4 * (y / Real.sqrt s) ^ 3) *
        Real.exp (-(y / Real.sqrt s) ^ 2)) := by
    ext y
    have hpow : s ^ (-(5 / 2 : ℝ)) = s ^ (-2 : ℝ) * (Real.sqrt s)⁻¹ := by
      rw [hsr, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]; congr 1; norm_num
    rw [unboundedOmega0_def, show heatTau ν τ = s from rfl, hpow]
    have hsq3 : Real.sqrt s ^ 3 = s * Real.sqrt s := by rw [pow_succ, hsq]
    have hy2 : -(y / Real.sqrt s) ^ 2 = -y ^ 2 / s := by rw [div_pow, hsq]; ring
    rw [hy2, div_pow, hsq3]; field_simp [hs.ne', (Real.sqrt_pos.mpr hs).ne']
  have hfn1 : dyFun (unboundedOmega0 A ν τ) = fun y ↦
      (A * s ^ (-(5 / 2 : ℝ))) * ((-6 + 24 * (y / Real.sqrt s) ^ 2 - 8 * (y / Real.sqrt s) ^ 4) *
        Real.exp (-(y / Real.sqrt s) ^ 2)) := by
    ext y
    rw [dyFun_unboundedOmega0 A ν τ hs, show heatTau ν τ = s from rfl]
    have hsq4 : Real.sqrt s ^ 4 = s ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    have hy2 : -(y / Real.sqrt s) ^ 2 = -y ^ 2 / s := by rw [div_pow, hsq]; ring
    rw [hy2, div_pow, div_pow, hsq, hsq4]; ring
  have hfn1y : (fun y ↦ y * dyFun (unboundedOmega0 A ν τ) y) = fun y ↦
      (A * s ^ (-2 : ℝ)) * ((y / Real.sqrt s) *
        (-6 + 24 * (y / Real.sqrt s) ^ 2 - 8 * (y / Real.sqrt s) ^ 4) *
        Real.exp (-(y / Real.sqrt s) ^ 2)) := by
    ext y
    have hpow : s ^ (-(5 / 2 : ℝ)) * Real.sqrt s = s ^ (-2 : ℝ) := by
      rw [hsr, ← Real.rpow_add hs]; congr 1; norm_num
    rw [congr_fun hfn1 y]
    have hsq0 : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    calc
      y * (A * s ^ (-(5 / 2 : ℝ)) * ((-6 + 24 * (y / Real.sqrt s) ^ 2 -
          8 * (y / Real.sqrt s) ^ 4) * Real.exp (-(y / Real.sqrt s) ^ 2)))
          = A * (s ^ (-(5 / 2 : ℝ)) * Real.sqrt s) * (y / Real.sqrt s *
              (-6 + 24 * (y / Real.sqrt s) ^ 2 - 8 * (y / Real.sqrt s) ^ 4) *
              Real.exp (-(y / Real.sqrt s) ^ 2)) := by field_simp [hsq0]
      _ = A * s ^ (-2 : ℝ) * (y / Real.sqrt s * (-6 + 24 * (y / Real.sqrt s) ^ 2 -
            8 * (y / Real.sqrt s) ^ 4) * Real.exp (-(y / Real.sqrt s) ^ 2)) := by rw [hpow]
  have hfn2 : dyyFun (unboundedOmega0 A ν τ) = fun y ↦
      (A * s ^ (-3 : ℝ)) * ((60 * (y / Real.sqrt s) - 80 * (y / Real.sqrt s) ^ 3 +
        16 * (y / Real.sqrt s) ^ 5) * Real.exp (-(y / Real.sqrt s) ^ 2)) := by
    ext y
    have hpow : s ^ (-(7 / 2 : ℝ)) = s ^ (-3 : ℝ) * (Real.sqrt s)⁻¹ := by
      rw [hsr, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]; congr 1; norm_num
    rw [dyyFun_unboundedOmega0 A ν τ hs, show heatTau ν τ = s from rfl, hpow]
    have hsq3 : Real.sqrt s ^ 3 = s * Real.sqrt s := by rw [pow_succ, hsq]
    have hsq5 : Real.sqrt s ^ 5 = s ^ 2 * Real.sqrt s := by
      rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    have hy2 : -(y / Real.sqrt s) ^ 2 = -y ^ 2 / s := by rw [div_pow, hsq]; ring
    rw [hy2, div_pow, div_pow, hsq3, hsq5]; field_simp [(Real.sqrt_pos.mpr hs).ne']
  have hfn2y : (fun y ↦ y * dyyFun (unboundedOmega0 A ν τ) y) = fun y ↦
      (A * s ^ (-(5 / 2 : ℝ))) * ((y / Real.sqrt s) *
        (60 * (y / Real.sqrt s) - 80 * (y / Real.sqrt s) ^ 3 +
          16 * (y / Real.sqrt s) ^ 5) * Real.exp (-(y / Real.sqrt s) ^ 2)) := by
    ext y
    have hpow : s ^ (-3 : ℝ) * Real.sqrt s = s ^ (-(5 / 2 : ℝ)) := by
      rw [hsr, ← Real.rpow_add hs]; congr 1; norm_num
    rw [congr_fun hfn2 y]
    have hsq0 : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    calc
      y * (A * s ^ (-3 : ℝ) * ((60 * (y / Real.sqrt s) - 80 * (y / Real.sqrt s) ^ 3 +
          16 * (y / Real.sqrt s) ^ 5) * Real.exp (-(y / Real.sqrt s) ^ 2)))
          = A * (s ^ (-3 : ℝ) * Real.sqrt s) * (y / Real.sqrt s *
              (60 * (y / Real.sqrt s) - 80 * (y / Real.sqrt s) ^ 3 +
                16 * (y / Real.sqrt s) ^ 5) * Real.exp (-(y / Real.sqrt s) ^ 2)) := by
            field_simp [hsq0]
      _ = A * s ^ (-(5 / 2 : ℝ)) * (y / Real.sqrt s * (60 * (y / Real.sqrt s) -
            80 * (y / Real.sqrt s) ^ 3 + 16 * (y / Real.sqrt s) ^ 5) *
            Real.exp (-(y / Real.sqrt s) ^ 2)) := by rw [hpow]
  have hrpow_sq : ∀ p q : ℝ, (s ^ p) ^ 2 * Real.sqrt s = s ^ q →
      (A * s ^ p) ^ 2 * Real.sqrt s = A ^ 2 * s ^ q := fun p q h ↦ by
    rw [mul_pow, mul_assoc, h]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hfn0, yNormSq_const_mul,
      yNormSq_comp_sqrt_mul hD hs (f := fun z ↦ (-6 * z + 4 * z ^ 3) * Real.exp (-z ^ 2)),
      ← mul_assoc]
    congr 1; apply hrpow_sq; rw [hsr, ← Real.rpow_two, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    congr 1; norm_num
  · rw [hfn1, yNormSq_const_mul,
      yNormSq_comp_sqrt_mul hD hs (f := fun z ↦ (-6 + 24 * z ^ 2 - 8 * z ^ 4) * Real.exp (-z ^ 2)),
      ← mul_assoc]
    congr 1; apply hrpow_sq; rw [hsr, ← Real.rpow_two, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    congr 1; norm_num
  · rw [hfn1y, yNormSq_const_mul,
      yNormSq_comp_sqrt_mul hD hs
        (f := fun z ↦ z * (-6 + 24 * z ^ 2 - 8 * z ^ 4) * Real.exp (-z ^ 2)),
      ← mul_assoc]
    congr 1; apply hrpow_sq; rw [hsr, ← Real.rpow_two, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    congr 1; norm_num
  · rw [hfn2, yNormSq_const_mul,
      yNormSq_comp_sqrt_mul hD hs
        (f := fun z ↦ (60 * z - 80 * z ^ 3 + 16 * z ^ 5) * Real.exp (-z ^ 2)),
      ← mul_assoc]
    congr 1; apply hrpow_sq; rw [hsr, ← Real.rpow_two, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    congr 1; norm_num
  · rw [hfn2y, yNormSq_const_mul,
      yNormSq_comp_sqrt_mul hD hs
        (f := fun z ↦ z * (60 * z - 80 * z ^ 3 + 16 * z ^ 5) * Real.exp (-z ^ 2)),
      ← mul_assoc]
    congr 1; apply hrpow_sq; rw [hsr, ← Real.rpow_two, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    congr 1; norm_num

private lemma yNormSq_unboundedTheta0_scaling {D : VerticalDomain} (hD : D.IsUnbounded)
    (B μ τ : ℝ) (hτ : 0 < heatTau μ τ) :
    (yNormSq D (dyFun (unboundedTheta0 B μ τ)) =
      B ^ 2 * (heatTau μ τ) ^ (-(5 / 2 : ℝ)) *
        yNormSq D (fun z ↦ (1 - 2 * z ^ 2) * Real.exp (-z ^ 2))) ∧
    (yNormSq D (dyyFun (unboundedTheta0 B μ τ)) =
      B ^ 2 * (heatTau μ τ) ^ (-(7 / 2 : ℝ)) *
        yNormSq D (fun z ↦ (-6 * z + 4 * z ^ 3) * Real.exp (-z ^ 2))) ∧
    (yNormSq D (fun y ↦ y * dyyFun (unboundedTheta0 B μ τ) y) =
      B ^ 2 * (heatTau μ τ) ^ (-(5 / 2 : ℝ)) *
        yNormSq D (fun z ↦ z * (-6 * z + 4 * z ^ 3) * Real.exp (-z ^ 2))) := by
  let s := heatTau μ τ
  have hs : 0 < s := hτ
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hsr : Real.sqrt s = s ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow s
  have hfn1 : dyFun (unboundedTheta0 B μ τ) = fun y ↦
      (B * s ^ (-(3 / 2 : ℝ))) * ((1 - 2 * (y / Real.sqrt s) ^ 2) *
        Real.exp (-(y / Real.sqrt s) ^ 2)) := by
    ext y
    rw [dyFun_unboundedTheta0]
    dsimp only
    rw [unboundedU10_def, show heatTau μ τ = s from rfl]
    have hy2 : -(y / Real.sqrt s) ^ 2 = -y ^ 2 / s := by rw [div_pow, hsq]; ring
    rw [hy2, div_pow, hsq]; ring
  have hfn2 : dyyFun (unboundedTheta0 B μ τ) = unboundedOmega0 B μ τ :=
    dyyFun_unboundedTheta0 B μ τ hs
  have hfn2' : dyyFun (unboundedTheta0 B μ τ) = fun y ↦
      (B * s ^ (-2 : ℝ)) * ((-6 * (y / Real.sqrt s) + 4 * (y / Real.sqrt s) ^ 3) *
        Real.exp (-(y / Real.sqrt s) ^ 2)) := by
    ext y
    have hpow : s ^ (-(5 / 2 : ℝ)) = s ^ (-2 : ℝ) * (Real.sqrt s)⁻¹ := by
      rw [hsr, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]; congr 1; norm_num
    rw [congr_fun hfn2 y, unboundedOmega0_def, show heatTau μ τ = s from rfl, hpow]
    have hsq3 : Real.sqrt s ^ 3 = s * Real.sqrt s := by rw [pow_succ, hsq]
    have hy2 : -(y / Real.sqrt s) ^ 2 = -y ^ 2 / s := by rw [div_pow, hsq]; ring
    rw [hy2, div_pow, hsq3]; field_simp [(Real.sqrt_pos.mpr hs).ne']
  have hfn2y : (fun y ↦ y * dyyFun (unboundedTheta0 B μ τ) y) = fun y ↦
      (B * s ^ (-(3 / 2 : ℝ))) * ((y / Real.sqrt s) *
        (-6 * (y / Real.sqrt s) + 4 * (y / Real.sqrt s) ^ 3) *
        Real.exp (-(y / Real.sqrt s) ^ 2)) := by
    ext y
    have hpow : s ^ (-2 : ℝ) * Real.sqrt s = s ^ (-(3 / 2 : ℝ)) := by
      rw [hsr, ← Real.rpow_add hs]; congr 1; norm_num
    rw [congr_fun hfn2' y]
    have hsq0 : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    calc
      y * (B * s ^ (-2 : ℝ) * ((-6 * (y / Real.sqrt s) + 4 * (y / Real.sqrt s) ^ 3) *
          Real.exp (-(y / Real.sqrt s) ^ 2)))
          = B * (s ^ (-2 : ℝ) * Real.sqrt s) * (y / Real.sqrt s *
              (-6 * (y / Real.sqrt s) + 4 * (y / Real.sqrt s) ^ 3) *
              Real.exp (-(y / Real.sqrt s) ^ 2)) := by field_simp [hsq0]
      _ = B * s ^ (-(3 / 2 : ℝ)) * (y / Real.sqrt s *
            (-6 * (y / Real.sqrt s) + 4 * (y / Real.sqrt s) ^ 3) *
            Real.exp (-(y / Real.sqrt s) ^ 2)) := by rw [hpow]
  have hrpow_sq : ∀ p q : ℝ, (s ^ p) ^ 2 * Real.sqrt s = s ^ q →
      (B * s ^ p) ^ 2 * Real.sqrt s = B ^ 2 * s ^ q := fun p q h ↦ by
    rw [mul_pow, mul_assoc, h]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfn1, yNormSq_const_mul,
      yNormSq_comp_sqrt_mul hD hs (f := fun z ↦ (1 - 2 * z ^ 2) * Real.exp (-z ^ 2)), ← mul_assoc]
    congr 1; apply hrpow_sq; rw [hsr, ← Real.rpow_two, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    congr 1; norm_num
  · rw [hfn2', yNormSq_const_mul,
      yNormSq_comp_sqrt_mul hD hs (f := fun z ↦ (-6 * z + 4 * z ^ 3) * Real.exp (-z ^ 2)),
      ← mul_assoc]
    congr 1; apply hrpow_sq; rw [hsr, ← Real.rpow_two, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    congr 1; norm_num
  · rw [hfn2y, yNormSq_const_mul,
      yNormSq_comp_sqrt_mul hD hs (f := fun z ↦ z * (-6 * z + 4 * z ^ 3) * Real.exp (-z ^ 2)),
      ← mul_assoc]
    congr 1; apply hrpow_sq; rw [hsr, ← Real.rpow_two, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    congr 1; norm_num

private lemma continuousOn_ySupNorm_unboundedU10 {D : VerticalDomain} (hD : D.IsUnbounded)
    (A ν : ℝ) (hν0 : 0 < ν) :
    ContinuousOn (fun τ ↦ ySupNorm D (unboundedU10 A ν τ)) (Set.Ici 0) := by
  have hb : ∀ z : ℝ, |(1 - 2 * z ^ 2) * Real.exp (-z ^ 2)| ≤ 1 := fun z ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv, div_le_one
      (Real.exp_pos _)]
    rcases le_or_gt (1 - 2 * z ^ 2) 0 with h | h
    · rw [abs_of_nonpos h]
      have hs := Real.sum_le_exp_of_nonneg (sq_nonneg z) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hs
      nlinarith [sq_nonneg (z ^ 2 - 1), hs]
    · rw [abs_of_pos h]
      linarith [sq_nonneg z, Real.add_one_le_exp (z ^ 2)]
  have hformula : ∀ τ ∈ Set.Ici (0 : ℝ), ySupNorm D (unboundedU10 A ν τ) =
      |A| * (heatTau ν τ) ^ (-(3 / 2 : ℝ)) := fun τ hτ ↦ by
    have htau : 0 < heatTau ν τ := by linarith [three_le_heatTau_of_nonneg hν0.le hτ]
    let M : ℝ := |A| * (heatTau ν τ) ^ (-(3 / 2 : ℝ))
    have hM0 : 0 ≤ M := by positivity
    have hcont : Continuous (unboundedU10 A ν τ) := by
      have hfn : unboundedU10 A ν τ = fun y ↦
          -A * (heatTau ν τ) ^ (-(3 / 2 : ℝ)) * (1 - 2 * y ^ 2 / heatTau ν τ) *
            Real.exp (-y ^ 2 / heatTau ν τ) := funext (unboundedU10_def A ν τ)
      rw [hfn]; fun_prop
    have hbound : ∀ y : ℝ, |unboundedU10 A ν τ y| ≤ M := fun y ↦ by
      have hsq : Real.sqrt (heatTau ν τ) ^ 2 = heatTau ν τ := Real.sq_sqrt htau.le
      let z : ℝ := y / Real.sqrt (heatTau ν τ)
      have hz : unboundedU10 A ν τ y =
          (-A * (heatTau ν τ) ^ (-(3 / 2 : ℝ))) * ((1 - 2 * z ^ 2) * Real.exp (-z ^ 2)) := by
        rw [unboundedU10_def]; dsimp [z]; rw [div_pow, hsq]; ring
      rw [hz, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos htau _)]
      calc
        |A| * heatTau ν τ ^ (-(3 / 2 : ℝ)) * |(1 - 2 * z ^ 2) * Real.exp (-z ^ 2)|
            ≤ |A| * heatTau ν τ ^ (-(3 / 2 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (hb z) hM0
        _ = M := mul_one _
    have hle : ySupNorm D (unboundedU10 A ν τ) ≤ M := by
      rw [ySupNorm_def, eLpNorm_exponent_top hcont.aestronglyMeasurable]
      have h1 : eLpNormEssSup (unboundedU10 A ν τ) D.measure ≤ ENNReal.ofReal M :=
        eLpNormEssSup_le_of_ae_bound (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]; exact hbound y)
      exact ENNReal.toReal_le_of_le_ofReal hM0 h1
    have hge : M ≤ ySupNorm D (unboundedU10 A ν τ) := by
      rcases eq_or_lt_of_le hM0 with hMzero | hMpos
      · exact hMzero ▸ ySupNorm_nonneg D _
      rw [ySupNorm_def, eLpNorm_exponent_top hcont.aestronglyMeasurable]
      have hfcont : Continuous (fun y : ℝ ↦ |unboundedU10 A ν τ y|) := hcont.abs
      have hev : ∀ ε : ℝ, 0 < ε → ENNReal.ofReal (M - ε) ≤
          eLpNormEssSup (unboundedU10 A ν τ) D.measure := fun ε hε ↦ by
        have hopen : IsOpen {y : ℝ | M - ε < |unboundedU10 A ν τ y|} :=
          isOpen_lt continuous_const hfcont
        have hmem0 : (0 : ℝ) ∈ {y : ℝ | M - ε < |unboundedU10 A ν τ y|} := by
          simp only [Set.mem_ofPred_eq, unboundedU10_def]
          rw [show (1 - 2 * (0 : ℝ) ^ 2 / heatTau ν τ) = 1 by ring,
            show -(0 : ℝ) ^ 2 / heatTau ν τ = 0 by ring, Real.exp_zero, mul_one, mul_one,
            abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos htau _)]
          dsimp [M]; linarith
        obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
        have hmeas_pos : D.measure {y : ℝ | M - ε < |unboundedU10 A ν τ y|} ≠ 0 := by
          rw [VerticalDomain.measure_def]
          cases D with
          | channel => exact False.elim (VerticalDomain.not_isUnbounded_channel hD)
          | wholeLine =>
            simp only [VerticalDomain.domainSet_wholeLine, Measure.restrict_univ]
            have hsub : Set.Ioo (-r) r ⊆ {y : ℝ | M - ε < |unboundedU10 A ν τ y|} := fun z hz ↦
              hr (by simpa [Real.dist_eq, abs_lt] using hz)
            have hlt : 0 < volume (Set.Ioo (-r) r) := by
              rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
            exact (lt_of_lt_of_le hlt (measure_mono hsub)).ne'
          | halfLine =>
            simp only [VerticalDomain.domainSet_halfLine]
            rw [Measure.restrict_apply₀ hopen.nullMeasurableSet]
            have hsub : Set.Ioo 0 r ⊆ {y : ℝ | M - ε < |unboundedU10 A ν τ y|} ∩ Set.Ici 0 :=
              fun z hz ↦ ⟨hr (by
                rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz.1]; exact hz.2),
                hz.1.le⟩
            have hlt : 0 < volume (Set.Ioo 0 r) := by
              rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
            exact (lt_of_lt_of_le hlt (measure_mono hsub)).ne'
        by_contra hlt
        have hlt' : eLpNormEssSup (unboundedU10 A ν τ) D.measure < ENNReal.ofReal (M - ε) :=
          lt_of_not_ge hlt
        have hae : ∀ᵐ y ∂D.measure, ‖unboundedU10 A ν τ y‖ₑ < ENNReal.ofReal (M - ε) :=
          ae_lt_of_essSup_lt hlt'
        have hae' : ∀ᵐ y ∂D.measure, |unboundedU10 A ν τ y| ≤ M - ε := by
          filter_upwards [hae] with y hy
          rw [Real.eNorm_eq_ofReal_abs] at hy
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mp hy |>.le
        have h0 : D.measure {y : ℝ | M - ε < |unboundedU10 A ν τ y|} = 0 := by
          rw [show {y : ℝ | M - ε < |unboundedU10 A ν τ y|} =
            {y : ℝ | ¬ |unboundedU10 A ν τ y| ≤ M - ε} from by ext y; simp [not_le], ← ae_iff]
          exact hae'
        exact hmeas_pos h0
      by_contra hltM
      have hε : 0 < M - (eLpNormEssSup (unboundedU10 A ν τ) D.measure).toReal := by linarith
      let ε := (M - (eLpNormEssSup (unboundedU10 A ν τ) D.measure).toReal) / 2
      have htop : eLpNormEssSup (unboundedU10 A ν τ) D.measure ≠ ⊤ :=
        (eLpNormEssSup_lt_top_of_ae_bound (C := M) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]; exact hbound y)).ne
      have h1 := hev ε (by positivity)
      have h2 := ENNReal.toReal_mono htop h1
      have hnonneg : 0 ≤ M - ε := by
        dsimp [ε]
        linarith [ENNReal.toReal_nonneg (a := eLpNormEssSup (unboundedU10 A ν τ) D.measure)]
      rw [ENNReal.toReal_ofReal hnonneg] at h2
      dsimp [ε] at h2
      linarith
    exact le_antisymm hle hge
  refine ContinuousOn.congr ?_ hformula
  have htau_cont : Continuous (heatTau ν) := by
    simp_rw [show heatTau ν = fun τ ↦ 3 + 4 * ν * τ from funext (heatTau_apply ν)]
    fun_prop
  exact continuousOn_const.mul (htau_cont.continuousOn.rpow_const
    fun τ hτ ↦ Or.inl (by linarith [three_le_heatTau_of_nonneg hν0.le hτ]))

/-! ### 2. Positivity, Global Solutions, Joint Non-Vacuity, and Counterexample -/

private lemma yNormSq_pos_of_continuous_pos_pt {D : VerticalDomain} (hD : D.IsUnbounded)
    {f : ℝ → ℝ} (hf : Continuous f) (hmem : MemLp f 2 D.measure)
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hf0 : f y₀ ≠ 0) :
    0 < yNormSq D f := by
  have hint : Integrable (fun y ↦ ‖f y‖ ^ 2) D.measure := by
    have h0 : Integrable (fun y ↦ f y ^ 2) D.measure :=
      (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hmem
    simpa only [Real.norm_eq_abs, sq_abs] using h0
  have hg_cont : Continuous (fun y : ℝ ↦ ‖f y‖ ^ 2) := by
    simp only [Real.norm_eq_abs, sq_abs]; exact hf.pow 2
  have hg_pos : 0 < ‖f y₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf0)
  let δ : ℝ := ‖f y₀‖ ^ 2 / 2
  have hδ : 0 < δ := by positivity
  have hopen : IsOpen {y : ℝ | δ < ‖f y‖ ^ 2} := isOpen_lt continuous_const hg_cont
  have hmem_open : y₀ ∈ {y : ℝ | δ < ‖f y‖ ^ 2} := by
    change δ < ‖f y₀‖ ^ 2; exact half_lt_self hg_pos
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp hopen y₀ hmem_open
  let r' : ℝ := min (r / 2) (y₀ / 2)
  have hr'0 : 0 < r' := lt_min (by linarith) (by linarith)
  let I : Set ℝ := Set.Ioo (y₀ - r') (y₀ + r')
  have hI_meas : MeasurableSet I := measurableSet_Ioo
  have hI_sub : I ⊆ D.domainSet := fun y hy ↦ by
    have hy_pos : 0 < y := by
      have : r' ≤ y₀ / 2 := min_le_right _ _
      linarith [hy.1]
    cases D with
    | channel => exact False.elim (VerticalDomain.not_isUnbounded_channel hD)
    | wholeLine => rw [VerticalDomain.domainSet_wholeLine]; exact Set.mem_univ y
    | halfLine => rw [VerticalDomain.domainSet_halfLine]; exact hy_pos.le
  have hDmeas_I : D.measure I = ENNReal.ofReal (2 * r') := by
    rw [VerticalDomain.measure_def, Measure.restrict_apply hI_meas, Set.inter_eq_left.mpr hI_sub,
      Real.volume_Ioo]
    congr 1; ring
  have hI_pos : 0 < (D.measure I).toReal := by
    rw [hDmeas_I, ENNReal.toReal_ofReal (by linarith)]; linarith
  have hI_ne_top : D.measure I ≠ ⊤ := by rw [hDmeas_I]; exact ENNReal.ofReal_ne_top
  have h_lb : δ * (D.measure I).toReal ≤ ∫ y in I, ‖f y‖ ^ 2 ∂D.measure := by
    have hconst : ∫ _y in I, δ ∂D.measure = δ * (D.measure I).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const hI_ne_top) hint.integrableOn hI_meas
      fun y hy ↦ ?_
    have hy_ball : y ∈ Metric.ball y₀ r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : r' ≤ r / 2 := min_le_left _ _
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (hr hy_ball).le
  have h_le : ∫ y in I, ‖f y‖ ^ 2 ∂D.measure ≤ yNormSq D f := by
    rw [yNormSq_def]
    exact setIntegral_le_integral hint (.of_forall fun _ ↦ sq_nonneg _)
  exact lt_of_lt_of_le (mul_pos hδ hI_pos) (h_lb.trans h_le)

private lemma yNormSq_unboundedOmega0_pos {D : VerticalDomain} (hD : D.IsUnbounded)
    {A ν : ℝ} (hA : A ≠ 0) (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    0 < yNormSq D (unboundedOmega0 A ν 0) := by
  have hcont : Continuous (unboundedOmega0 A ν 0) := by
    simp_rw [show unboundedOmega0 A ν 0 = fun y ↦ A * (heatTau ν 0) ^ (-(5 / 2 : ℝ)) *
      (-6 * y + 4 * y ^ 3 / heatTau ν 0) * Real.exp (-y ^ 2 / heatTau ν 0) from
        funext (unboundedOmega0_def A ν 0)]
    fun_prop
  have hmem : MemLp (unboundedOmega0 A ν 0) 2 D.measure :=
    (zeroModeDecay_unboundedOmega0 D A ν hν0 hν1 le_rfl).memLp_g
  have hne : unboundedOmega0 A ν 0 3 ≠ 0 := by
    rw [unboundedOmega0_def, heatTau_apply, mul_zero, add_zero]
    have hpow : (3 : ℝ) ^ (-(5 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hexp : Real.exp (-(3 : ℝ) ^ 2 / 3) ≠ 0 := (Real.exp_pos _).ne'
    have hpoly : (-6 * (3 : ℝ) + 4 * (3 : ℝ) ^ 3 / 3) = 18 := by norm_num
    rw [hpoly]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA hpow) (by norm_num)) hexp
  exact yNormSq_pos_of_continuous_pos_pt hD hcont hmem (by norm_num) hne

private lemma yNormSq_unboundedTheta0_pos {D : VerticalDomain} (hD : D.IsUnbounded)
    {B μ : ℝ} (hB : B ≠ 0) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    0 < yNormSq D (unboundedTheta0 B μ 0) := by
  have hcont : Continuous (unboundedTheta0 B μ 0) := by
    simp_rw [show unboundedTheta0 B μ 0 = fun y ↦ B * (heatTau μ 0) ^ (-(3 / 2 : ℝ)) *
      y * Real.exp (-y ^ 2 / heatTau μ 0) from
        funext fun y ↦ by rw [unboundedTheta0_def, unboundedPhi0_def]]
    fun_prop
  have hmem : MemLp (unboundedTheta0 B μ 0) 2 D.measure :=
    (zeroModeDecay_unboundedTheta0 D B μ hμ0 hμ1 le_rfl).memLp_g
  have hne : unboundedTheta0 B μ 0 1 ≠ 0 := by
    rw [unboundedTheta0_def, unboundedPhi0_def, heatTau_apply, mul_zero, add_zero]
    have hpow : (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hexp : Real.exp (-(1 : ℝ) ^ 2 / 3) ≠ 0 := (Real.exp_pos _).ne'
    rw [mul_one]
    exact mul_ne_zero (mul_ne_zero hB hpow) hexp
  exact yNormSq_pos_of_continuous_pos_pt hD hcont hmem zero_lt_one hne

/-- Explicit global smooth `x`-independent odd heat-kernel dipole solution of the Poiseuille
perturbation system `\eqref{1.3}` on `ℝ` and `[0, ∞)`. -/
theorem isPoiseuilleNSBSolution_unbounded_explicit {D : VerticalDomain} (hD : D.IsUnbounded)
    {ν μ : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (m A B : ℝ) :
    IsPoiseuilleNSBSolution D ν μ m
      (fun t _ y ↦ (unboundedU10 A ν t y, 0)) (fun t _ y ↦ unboundedOmega0 A ν t y)
      (fun t _ y ↦ unboundedPhi0 A ν t y) (fun t _ y ↦ unboundedTheta0 B μ t y) := by
  apply isPoiseuilleNSBSolution_of_xIndep D ν μ m
    (unboundedU10 A ν) (unboundedOmega0 A ν) (unboundedPhi0 A ν) (unboundedTheta0 B μ)
    (unboundedU10_contDiffOn A ν hν0 hν1) (unboundedOmega0_contDiffOn A ν hν0 hν1)
    (unboundedPhi0_contDiffOn A ν hν0 hν1) (unboundedTheta0_contDiffOn B μ hμ0 hμ1)
  · intro t ht y _
    have hs : 0 < heatTau ν t := by linarith [three_le_heatTau_of_nonneg hν0.le ht]
    exact (hasDerivAt_unboundedOmega0_t A ν t y hs).deriv
  · intro t ht y _
    have hs : 0 < heatTau μ t := by linarith [three_le_heatTau_of_nonneg hμ0.le ht]
    exact (hasDerivAt_unboundedTheta0_t B μ t y hs).deriv
  · intro t _ y _
    rw [dyFun_unboundedPhi0]; ring
  · intro t ht y _
    have hs : 0 < heatTau ν t := by linarith [three_le_heatTau_of_nonneg hν0.le ht]
    rw [dyyFun_unboundedPhi0 A ν t hs]
  · intro t ht y _
    have hs : 0 < heatTau ν t := by linarith [three_le_heatTau_of_nonneg hν0.le ht]
    exact (hasDerivAt_unboundedU10_t A ν t y hs).deriv
  · intro t y hy
    cases D with
    | channel => exact False.elim (VerticalDomain.not_isUnbounded_channel hD)
    | wholeLine => simp at hy
    | halfLine =>
      simp only [VerticalDomain.boundarySet_halfLine, Set.mem_singleton_iff] at hy
      subst hy; simp [unboundedPhi0_def]
  · intro t y hy
    cases D with
    | channel => exact False.elim (VerticalDomain.not_isUnbounded_channel hD)
    | wholeLine => simp at hy
    | halfLine =>
      simp only [VerticalDomain.boundarySet_halfLine, Set.mem_singleton_iff] at hy
      subst hy; simp [unboundedOmega0_def]
  · intro t y hy
    cases D with
    | channel => exact False.elim (VerticalDomain.not_isUnbounded_channel hD)
    | wholeLine => simp at hy
    | halfLine =>
      simp only [VerticalDomain.boundarySet_halfLine, Set.mem_singleton_iff] at hy
      subst hy; simp [unboundedTheta0_def, unboundedPhi0_def]
  · intro t _
    rw [show unboundedPhi0 A ν t = fun y ↦ A * (heatTau ν t) ^ (-(3 / 2 : ℝ)) * y *
      Real.exp (-y ^ 2 / heatTau ν t) from funext (unboundedPhi0_def A ν t)]
    fun_prop
  · intro t _
    rw [dyFun_unboundedPhi0, show (fun y ↦ -unboundedU10 A ν t y) = fun y ↦
      -(-A * (heatTau ν t) ^ (-(3 / 2 : ℝ)) * (1 - 2 * y ^ 2 / heatTau ν t) *
        Real.exp (-y ^ 2 / heatTau ν t)) from funext fun y ↦ by rw [unboundedU10_def]]
    fun_prop
  · intro t _
    rw [show unboundedOmega0 A ν t = fun y ↦ A * (heatTau ν t) ^ (-(5 / 2 : ℝ)) *
      (-6 * y + 4 * y ^ 3 / heatTau ν t) * Real.exp (-y ^ 2 / heatTau ν t) from
        funext (unboundedOmega0_def A ν t)]
    fun_prop
  · intro t _
    rw [show unboundedTheta0 B μ t = fun y ↦ B * (heatTau μ t) ^ (-(3 / 2 : ℝ)) * y *
      Real.exp (-y ^ 2 / heatTau μ t) from
        funext fun y ↦ by rw [unboundedTheta0_def, unboundedPhi0_def]]
    fun_prop
  · intro t ht; exact memLp_unboundedU10 D A ν hν0 ht
  · intro t ht; exact zeroModeDecay_unboundedOmega0 D A ν hν0 hν1 ht
  · intro t ht; exact zeroModeDecay_unboundedTheta0 D B μ hμ0 hμ1 ht
  · exact timeDiffL2Real_unboundedU10 D A ν hν0 hν1
  · exact timeDiffL2Real_unboundedOmega0 D A ν hν0 hν1
  · exact (timeDiffL2Real_dy_and_y_dy_unboundedOmega0 D A ν hν0 hν1).1
  · exact (timeDiffL2Real_dy_and_y_dy_unboundedOmega0 D A ν hν0 hν1).2
  · exact timeDiffL2Real_unboundedTheta0 D B μ hμ0 hμ1
  · exact (timeDiffL2Real_dy_and_y_dy_unboundedTheta0 D B μ hμ0 hμ1).1
  · exact (timeDiffL2Real_dy_and_y_dy_unboundedTheta0 D B μ hμ0 hμ1).2
  · let c₁ := yNormSq D (fun z ↦ (-6 + 24 * z ^ 2 - 8 * z ^ 4) * Real.exp (-z ^ 2))
    let c₂ := yNormSq D (fun z ↦ z * (60 * z - 80 * z ^ 3 + 16 * z ^ 5) * Real.exp (-z ^ 2))
    let c₃ := yNormSq D (fun z ↦ (60 * z - 80 * z ^ 3 + 16 * z ^ 5) * Real.exp (-z ^ 2))
    have htau_cont : Continuous (heatTau ν) := by
      simp_rw [show heatTau ν = fun τ ↦ 3 + 4 * ν * τ from funext (heatTau_apply ν)]
      fun_prop
    have heq : ∀ τ ∈ Set.Ici (0 : ℝ),
        zeroOmegaDissipation D ν (unboundedOmega0 A ν τ) =
          ν * (A ^ 2 * (heatTau ν τ) ^ (-(9 / 2 : ℝ)) * c₁) +
          ν * (A ^ 2 * (heatTau ν τ) ^ (-(9 / 2 : ℝ)) * c₂) +
          ν ^ (3 / 2 : ℝ) * (A ^ 2 * (heatTau ν τ) ^ (-(11 / 2 : ℝ)) * c₃) := fun τ hτ ↦ by
      have hs : 0 < heatTau ν τ := by linarith [three_le_heatTau_of_nonneg hν0.le hτ]
      have hsc := yNormSq_unboundedOmega0_scaling hD A ν τ hs
      rw [zeroOmegaDissipation_def, hsc.2.1, hsc.2.2.2.2, hsc.2.2.2.1]
    refine ContinuousOn.congr ?_ heq
    have hp9 : ContinuousOn (fun τ ↦ (heatTau ν τ) ^ (-(9 / 2 : ℝ))) (Set.Ici 0) :=
      htau_cont.continuousOn.rpow_const fun τ hτ ↦
        Or.inl (by linarith [three_le_heatTau_of_nonneg hν0.le hτ])
    have hp11 : ContinuousOn (fun τ ↦ (heatTau ν τ) ^ (-(11 / 2 : ℝ))) (Set.Ici 0) :=
      htau_cont.continuousOn.rpow_const fun τ hτ ↦
        Or.inl (by linarith [three_le_heatTau_of_nonneg hν0.le hτ])
    exact ((continuousOn_const.mul ((continuousOn_const.mul hp9).mul continuousOn_const)).add
      (continuousOn_const.mul ((continuousOn_const.mul hp9).mul continuousOn_const))).add
      (continuousOn_const.mul ((continuousOn_const.mul hp11).mul continuousOn_const))
  · let d₁ := yNormSq D (fun z ↦ (1 - 2 * z ^ 2) * Real.exp (-z ^ 2))
    let d₂ := yNormSq D (fun z ↦ z * (-6 * z + 4 * z ^ 3) * Real.exp (-z ^ 2))
    let d₃ := yNormSq D (fun z ↦ (-6 * z + 4 * z ^ 3) * Real.exp (-z ^ 2))
    have htau_cont : Continuous (heatTau μ) := by
      simp_rw [show heatTau μ = fun τ ↦ 3 + 4 * μ * τ from funext (heatTau_apply μ)]
      fun_prop
    have heq : ∀ τ ∈ Set.Ici (0 : ℝ),
        zeroThetaDissipation D μ (unboundedTheta0 B μ τ) =
          μ * (B ^ 2 * (heatTau μ τ) ^ (-(5 / 2 : ℝ)) * d₁) +
          μ * (B ^ 2 * (heatTau μ τ) ^ (-(5 / 2 : ℝ)) * d₂) +
          μ ^ (3 / 2 : ℝ) * (B ^ 2 * (heatTau μ τ) ^ (-(7 / 2 : ℝ)) * d₃) := fun τ hτ ↦ by
      have hs : 0 < heatTau μ τ := by linarith [three_le_heatTau_of_nonneg hμ0.le hτ]
      have hsc := yNormSq_unboundedTheta0_scaling hD B μ τ hs
      rw [zeroThetaDissipation_def, hsc.1, hsc.2.2, hsc.2.1]
    refine ContinuousOn.congr ?_ heq
    have hp5 : ContinuousOn (fun τ ↦ (heatTau μ τ) ^ (-(5 / 2 : ℝ))) (Set.Ici 0) :=
      htau_cont.continuousOn.rpow_const fun τ hτ ↦
        Or.inl (by linarith [three_le_heatTau_of_nonneg hμ0.le hτ])
    have hp7 : ContinuousOn (fun τ ↦ (heatTau μ τ) ^ (-(7 / 2 : ℝ))) (Set.Ici 0) :=
      htau_cont.continuousOn.rpow_const fun τ hτ ↦
        Or.inl (by linarith [three_le_heatTau_of_nonneg hμ0.le hτ])
    exact ((continuousOn_const.mul ((continuousOn_const.mul hp5).mul continuousOn_const)).add
      (continuousOn_const.mul ((continuousOn_const.mul hp5).mul continuousOn_const))).add
      (continuousOn_const.mul ((continuousOn_const.mul hp7).mul continuousOn_const))
  · exact continuousOn_ySupNorm_unboundedU10 hD A ν hν0

/-- Amplitude scaling of the unbounded-domain odd heat-kernel initial data satisfying the
anisotropic threshold bounds and strict non-degeneracy for all `D` (`D.IsUnbounded`),
`0 < ν, μ ≤ 1`, `m : ℝ`, and `ε₀ > 0`. -/
theorem unbounded_initial_bounds_and_nondeg {D : VerticalDomain} (hD : D.IsUnbounded)
    {ν μ : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (m : ℝ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ A > 0, ∃ B > 0,
      initialOmegaNorm D ν m (zeroModeReal fun _ y ↦ unboundedU10 A ν 0 y)
        (zeroModeReal fun _ y ↦ unboundedOmega0 A ν 0 y)
        (xMode fun _ y ↦ unboundedOmega0 A ν 0 y) (xMode fun _ y ↦ unboundedPhi0 A ν 0 y) ≤
          ε₀ * omegaThreshold ν μ ∧
      initialThetaNorm D μ m (zeroModeReal fun _ y ↦ unboundedTheta0 B μ 0 y)
        (xMode fun _ y ↦ unboundedTheta0 B μ 0 y) ≤ ε₀ * thetaThreshold ν μ ∧
      0 < yNormSq D (zeroModeReal fun _ y ↦ unboundedOmega0 A ν 0 y) ∧
      0 < yNormSq D (zeroModeReal fun _ y ↦ unboundedTheta0 B μ 0 y) ∧
      (fun (_ : Torus2Pi) y ↦ unboundedOmega0 A ν 0 y) ≠ 0 ∧
      (fun (_ : Torus2Pi) y ↦ unboundedTheta0 B μ 0 y) ≠ 0 := by
  let ψω : ℝ → ℝ := unboundedOmega0 1 ν 0
  let ψu : ℝ → ℝ := unboundedU10 1 ν 0
  let ψθ : ℝ → ℝ := unboundedTheta0 1 μ 0
  let Nω1 : ℝ := yNorm D ψu + yNorm D (fun y ↦ y * dyFun ψω y) +
    (yNorm D ψω + ν ^ (1 / 4 : ℝ) * yNorm D (dyFun ψω)) + 1
  let Nθ1 : ℝ := yNorm D (fun y ↦ y * dyFun ψθ y) +
    (yNorm D ψθ + μ ^ (1 / 4 : ℝ) * yNorm D (dyFun ψθ)) + 1
  have hNω1 : 0 < Nω1 := by
    dsimp [Nω1]; positivity [yNorm_nonneg D ψu,
      yNorm_nonneg D (fun y ↦ y * dyFun ψω y), yNorm_nonneg D ψω, yNorm_nonneg D (dyFun ψω)]
  have hNθ1 : 0 < Nθ1 := by
    dsimp [Nθ1]; positivity [yNorm_nonneg D (fun y ↦ y * dyFun ψθ y),
      yNorm_nonneg D ψθ, yNorm_nonneg D (dyFun ψθ)]
  let A : ℝ := ε₀ * omegaThreshold ν μ / Nω1
  let B : ℝ := ε₀ * thetaThreshold ν μ / Nθ1
  have hA : 0 < A := div_pos (mul_pos hε₀ (omegaThreshold_pos hν0 hμ0)) hNω1
  have hB : 0 < B := div_pos (mul_pos hε₀ (thetaThreshold_pos hν0 hμ0)) hNθ1
  have hu0 : unboundedU10 A ν 0 = fun y ↦ A * ψu y := by
    ext y; simp [ψu, unboundedU10_def]; ring
  have hω0 : unboundedOmega0 A ν 0 = fun y ↦ A * ψω y := by
    ext y; simp [ψω, unboundedOmega0_def]; ring
  have hθ0 : unboundedTheta0 B μ 0 = fun y ↦ B * ψθ y := by
    ext y; simp [ψθ, unboundedTheta0_def, unboundedPhi0_def]; ring
  have hdψω : Differentiable ℝ ψω := by
    simp_rw [show ψω = fun y ↦ 1 * (heatTau ν 0) ^ (-(5 / 2 : ℝ)) *
      (-6 * y + 4 * y ^ 3 / heatTau ν 0) * Real.exp (-y ^ 2 / heatTau ν 0) from
        funext (unboundedOmega0_def 1 ν 0)]
    fun_prop
  have hdψθ : Differentiable ℝ ψθ := by
    rw [show ψθ = fun y ↦ 1 * (heatTau μ 0) ^ (-(3 / 2 : ℝ)) * y *
      Real.exp (-y ^ 2 / heatTau μ 0) from funext fun y ↦ by
        dsimp only [ψθ]; rw [unboundedTheta0_def, unboundedPhi0_def]]
    fun_prop
  have hdyω0 : dyFun (unboundedOmega0 A ν 0) = fun y ↦ A * dyFun ψω y := by
    rw [hω0]; exact dyFun_const_mul_real A hdψω
  have hdyθ0 : dyFun (unboundedTheta0 B μ 0) = fun y ↦ B * dyFun ψθ y := by
    rw [hθ0]; exact dyFun_const_mul_real B hdψθ
  refine ⟨A, hA, B, hB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [initialOmegaNorm_const_x, hdyω0, hu0, hω0,
      show (fun y ↦ y * (A * dyFun ψω y)) = fun y ↦ A * (y * dyFun ψω y) by ext y; ring,
      yNorm_const_mul_nonneg D hA.le, yNorm_const_mul_nonneg D hA.le,
      yNorm_const_mul_nonneg D hA.le, yNorm_const_mul_nonneg D hA.le]
    calc
      _ ≤ A * Nω1 := by dsimp [Nω1]; nlinarith
      _ = ε₀ * omegaThreshold ν μ := div_mul_cancel₀ _ hNω1.ne'
  · rw [initialThetaNorm_const_x, hdyθ0, hθ0,
      show (fun y ↦ y * (B * dyFun ψθ y)) = fun y ↦ B * (y * dyFun ψθ y) by ext y; ring,
      yNorm_const_mul_nonneg D hB.le, yNorm_const_mul_nonneg D hB.le,
      yNorm_const_mul_nonneg D hB.le]
    calc
      _ ≤ B * Nθ1 := by dsimp [Nθ1]; nlinarith
      _ = ε₀ * thetaThreshold ν μ := div_mul_cancel₀ _ hNθ1.ne'
  · rw [zeroModeReal_const_x]
    exact yNormSq_unboundedOmega0_pos hD hA.ne' hν0 hν1
  · rw [zeroModeReal_const_x]
    exact yNormSq_unboundedTheta0_pos hD hB.ne' hμ0 hμ1
  · intro hz
    have hv := congr_fun (congr_fun hz 0) 3
    simp only [Pi.zero_apply, unboundedOmega0_def, heatTau_apply, mul_zero, add_zero] at hv
    have hpow : (3 : ℝ) ^ (-(5 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hexp : Real.exp (-(3 : ℝ) ^ 2 / 3) ≠ 0 := (Real.exp_pos _).ne'
    have hpoly : (-6 * (3 : ℝ) + 4 * (3 : ℝ) ^ 3 / 3) = 18 := by norm_num
    rw [hpoly] at hv
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA.ne' hpow) (by norm_num)) hexp hv
  · intro hz
    have hv := congr_fun (congr_fun hz 0) 1
    simp only [Pi.zero_apply, unboundedTheta0_def, unboundedPhi0_def, heatTau_apply, mul_zero,
      add_zero] at hv
    have hpow : (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hexp : Real.exp (-(1 : ℝ) ^ 2 / 3) ≠ 0 := (Real.exp_pos _).ne'
    rw [mul_one] at hv
    exact mul_ne_zero (mul_ne_zero hB.ne' hpow) hexp hv

/-- Joint non-vacuity of Theorems 1.1 and 1.2 across all three vertical domains
`D ∈ {ℝ, [0, ∞), [-1, 1]}` and all parameter choices `0 < ν, μ ≤ 1`, `m : ℝ`, `ε₀ > 0`. -/
theorem exists_nondegenerate_poiseuilleNSBSolution (D : VerticalDomain) (ν μ m : ℝ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    ∃ (u : ℝ → Torus2Pi → ℝ → ℝ × ℝ) (ω φ θ : ℝ → Torus2Pi → ℝ → ℝ),
      IsPoiseuilleNSBSolution D ν μ m u ω φ θ ∧
      initialOmegaNorm D ν m (zeroModeReal fun x y ↦ (u 0 x y).1)
        (zeroModeReal (ω 0)) (xMode (ω 0)) (xMode (φ 0)) ≤ ε₀ * omegaThreshold ν μ ∧
      initialThetaNorm D μ m (zeroModeReal (θ 0)) (xMode (θ 0)) ≤ ε₀ * thetaThreshold ν μ ∧
      0 < yNormSq D (zeroModeReal (ω 0)) ∧
      0 < yNormSq D (zeroModeReal (θ 0)) ∧
      ω 0 ≠ 0 ∧ θ 0 ≠ 0 := by
  cases D with
  | channel =>
    obtain ⟨A, _, B, _, hbω, hbθ, hposω, hposθ, hneω, hneθ⟩ :=
      channel_initial_bounds_and_nondeg ν μ m hε₀ hν0 hμ0
    exact ⟨_, _, _, _, isPoiseuilleNSBSolution_channel_explicit ν μ m A B,
      hbω, hbθ, hposω, hposθ, hneω, hneθ⟩
  | wholeLine =>
    obtain ⟨A, _, B, _, hbω, hbθ, hposω, hposθ, hneω, hneθ⟩ :=
      unbounded_initial_bounds_and_nondeg VerticalDomain.isUnbounded_wholeLine
        hν0 hν1 hμ0 hμ1 m hε₀
    exact ⟨_, _, _, _, isPoiseuilleNSBSolution_unbounded_explicit
        VerticalDomain.isUnbounded_wholeLine hν0 hν1 hμ0 hμ1 m A B,
      hbω, hbθ, hposω, hposθ, hneω, hneθ⟩
  | halfLine =>
    obtain ⟨A, _, B, _, hbω, hbθ, hposω, hposθ, hneω, hneθ⟩ :=
      unbounded_initial_bounds_and_nondeg VerticalDomain.isUnbounded_halfLine
        hν0 hν1 hμ0 hμ1 m hε₀
    exact ⟨_, _, _, _, isPoiseuilleNSBSolution_unbounded_explicit
        VerticalDomain.isUnbounded_halfLine hν0 hν1 hμ0 hμ1 m A B,
      hbω, hbθ, hposω, hposθ, hneω, hneθ⟩

/-- For any unbounded vertical domain `D` (`ℝ` or `[0, ∞)`), anisotropic regularity exponent `m`,
decay parameter `δ₀`, constant `C`, and smallness parameter `ε₀ > 0`, there exist diffusivities
`0 < ν, μ ≤ 1` and a non-degenerate classical solution of the Poiseuille perturbation system on `D`
satisfying the initial smallness bounds such that at `t = 0` the literal zero-mode vorticity
dissipation functional with the unscaled `‖∂_y u_0^1‖²` term violates `\eqref{2.14}` with
constant `C`. -/
theorem exists_unbounded_counterexample_literal_zeroOmega {D : VerticalDomain}
    (hD : D.IsUnbounded) (m δ₀ C : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ν μ : ℝ, 0 < ν ∧ ν ≤ 1 ∧ 0 < μ ∧ μ ≤ 1 ∧
      ∃ (u : ℝ → Torus2Pi → ℝ → ℝ × ℝ) (ω φ θ : ℝ → Torus2Pi → ℝ → ℝ),
        IsPoiseuilleNSBSolution D ν μ m u ω φ θ ∧
        initialOmegaNorm D ν m (zeroModeReal fun x y ↦ (u 0 x y).1)
          (zeroModeReal (ω 0)) (xMode (ω 0)) (xMode (φ 0)) ≤ ε₀ * omegaThreshold ν μ ∧
        initialThetaNorm D μ m (zeroModeReal (θ 0)) (xMode (θ 0)) ≤
          ε₀ * thetaThreshold ν μ ∧
        ω 0 ≠ 0 ∧ θ 0 ≠ 0 ∧
        C * (ν ^ (-(1 / 2 : ℝ)) *
          (nonzeroOmegaEnergy D ν μ m δ₀ 0 (xMode (ω 0)) (xMode (φ 0))) ^ (1 / 2 : ℝ) *
          (zeroOmegaDissipationLiteral D ν (zeroModeReal fun x y ↦ (u 0 x y).1)
            (zeroModeReal (ω 0))) ^ (1 / 2 : ℝ) *
          (nonzeroOmegaDissipation D ν μ m δ₀ 0 (xMode (ω 0))
            (xMode (φ 0))) ^ (1 / 2 : ℝ)) <
          deriv (fun s ↦ Real.exp (2 * δ₀ * kappaMin ν μ * s) *
            zeroOmegaEnergy D ν (zeroModeReal (ω s))) 0 +
            (1 / 3 : ℝ) * zeroOmegaDissipationLiteral D ν
              (zeroModeReal fun x y ↦ (u 0 x y).1) (zeroModeReal (ω 0)) := by
  let I₀ : ℝ := yNormSq D (fun z ↦ (-6 * z + 4 * z ^ 3) * Real.exp (-z ^ 2))
  let I₁ : ℝ := yNormSq D (fun z ↦ z * (-6 + 24 * z ^ 2 - 8 * z ^ 4) * Real.exp (-z ^ 2))
  let I₂ : ℝ := yNormSq D (fun z ↦ (-6 + 24 * z ^ 2 - 8 * z ^ 4) * Real.exp (-z ^ 2))
  let c₁ : ℝ := yNormSq D (unboundedOmega0 1 1 0)
  have hc₁_pos : 0 < c₁ := yNormSq_unboundedOmega0_pos hD one_ne_zero zero_lt_one le_rfl
  let cA : ℝ := (1 / 4 : ℝ) * (2 * I₀ + I₁)
  let cB : ℝ := (1 / 2 : ℝ) * I₂
  have hcA0 : 0 ≤ cA := mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (by norm_num) (yNormSq_nonneg D _)) (yNormSq_nonneg D _))
  have hcB0 : 0 ≤ cB := mul_nonneg (by norm_num) (yNormSq_nonneg D _)
  let E0max : ℝ := cA * (3 : ℝ) ^ (-(7 / 2 : ℝ)) + cB * (3 : ℝ) ^ (-(9 / 2 : ℝ))
  let D0max : ℝ := 14 * cA * (3 : ℝ) ^ (-(9 / 2 : ℝ)) + 18 * cB * (3 : ℝ) ^ (-(11 / 2 : ℝ))
  let K : ℝ := 2 * |δ₀| * E0max + D0max + 1
  have hE0max0 : 0 ≤ E0max := add_nonneg
    (mul_nonneg hcA0 (Real.rpow_nonneg (by norm_num) _))
    (mul_nonneg hcB0 (Real.rpow_nonneg (by norm_num) _))
  have hD0max0 : 0 ≤ D0max := add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hcA0) (Real.rpow_nonneg (by norm_num) _))
    (mul_nonneg (mul_nonneg (by norm_num) hcB0) (Real.rpow_nonneg (by norm_num) _))
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ 2 * |δ₀| * E0max := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg δ₀)) hE0max0
    dsimp [K]; linarith
  let ν : ℝ := min 1 (c₁ / (4 * K))
  have hν_pos : 0 < ν := lt_min zero_lt_one (div_pos hc₁_pos (by positivity))
  have hν_le : ν ≤ 1 := min_le_left _ _
  have hKν : ν * K ≤ c₁ / 4 := by
    calc
      ν * K ≤ (c₁ / (4 * K)) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK_pos.le
      _ = c₁ / 4 := by have := hK_pos.ne'; field_simp
  obtain ⟨A, hA, B, _, hbω, hbθ, _, _, hωne, hθne⟩ :=
    unbounded_initial_bounds_and_nondeg hD hν_pos hν_le hν_pos hν_le m hε₀
  refine ⟨ν, ν, hν_pos, hν_le, hν_pos, hν_le,
    (fun t _ y ↦ (unboundedU10 A ν t y, 0)), (fun t _ y ↦ unboundedOmega0 A ν t y),
    (fun t _ y ↦ unboundedPhi0 A ν t y), (fun t _ y ↦ unboundedTheta0 B ν t y),
    isPoiseuilleNSBSolution_unbounded_explicit hD hν_pos hν_le hν_pos hν_le m A B,
    hbω, hbθ, hωne, hθne, ?_⟩
  simp only [nonzeroOmegaEnergy_const_x, nonzeroOmegaDissipation_const_x,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero, zero_mul]
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * δ₀ * ν * s) *
    (A ^ 2 * (cA * (heatTau ν s) ^ (-(7 / 2 : ℝ)) +
      ν ^ (1 / 2 : ℝ) * cB * (heatTau ν s) ^ (-(9 / 2 : ℝ))))
  have htau0 : HasDerivAt (heatTau ν) (4 * ν) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (3 : ℝ) + 4 * ν * id s) (4 * ν) 0 :=
      ((hasDerivAt_const (0 : ℝ) (3 : ℝ)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (4 * ν))).congr_deriv (by simp)
    exact h1.congr_of_eventuallyEq (.of_forall fun s ↦ by dsimp only; rw [heatTau_apply]; rfl)
  have htau_0_val : heatTau ν 0 = 3 := by rw [heatTau_apply, mul_zero, add_zero]
  have hr7 : HasDerivAt (fun s ↦ (heatTau ν s) ^ (-(7 / 2 : ℝ)))
      (-14 * (3 : ℝ) ^ (-(9 / 2 : ℝ)) * ν) 0 := by
    have h := (htau0.rpow_const (p := -(7 / 2 : ℝ)) (Or.inl (by rw [htau_0_val]; norm_num)))
    rw [htau_0_val] at h
    refine h.congr_deriv ?_
    rw [show -(7 / 2 : ℝ) - 1 = -(9 / 2 : ℝ) by norm_num]; ring
  have hr9 : HasDerivAt (fun s ↦ (heatTau ν s) ^ (-(9 / 2 : ℝ)))
      (-18 * (3 : ℝ) ^ (-(11 / 2 : ℝ)) * ν) 0 := by
    have h := (htau0.rpow_const (p := -(9 / 2 : ℝ)) (Or.inl (by rw [htau_0_val]; norm_num)))
    rw [htau_0_val] at h
    refine h.congr_deriv ?_
    rw [show -(9 / 2 : ℝ) - 1 = -(11 / 2 : ℝ) by norm_num]; ring
  have hE : HasDerivAt (fun s ↦ A ^ 2 * (cA * (heatTau ν s) ^ (-(7 / 2 : ℝ)) +
      ν ^ (1 / 2 : ℝ) * cB * (heatTau ν s) ^ (-(9 / 2 : ℝ))))
      (A ^ 2 * (cA * (-14 * (3 : ℝ) ^ (-(9 / 2 : ℝ)) * ν) +
        ν ^ (1 / 2 : ℝ) * cB * (-18 * (3 : ℝ) ^ (-(11 / 2 : ℝ)) * ν))) 0 :=
    ((hr7.const_mul cA).add (hr9.const_mul (ν ^ (1 / 2 : ℝ) * cB))).const_mul (A ^ 2)
  have hexp : HasDerivAt (fun s ↦ Real.exp (2 * δ₀ * ν * s)) (2 * δ₀ * ν) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * δ₀ * ν)).exp
    refine (h.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp
  let E0val : ℝ := cA * (3 : ℝ) ^ (-(7 / 2 : ℝ)) +
    ν ^ (1 / 2 : ℝ) * cB * (3 : ℝ) ^ (-(9 / 2 : ℝ))
  have hE0_val : A ^ 2 * (cA * (heatTau ν 0) ^ (-(7 / 2 : ℝ)) +
      ν ^ (1 / 2 : ℝ) * cB * (heatTau ν 0) ^ (-(9 / 2 : ℝ))) = A ^ 2 * E0val := by
    rw [htau_0_val]
  have hg_deriv : HasDerivAt g (A ^ 2 * ν * (2 * δ₀ * E0val -
      (14 * cA * (3 : ℝ) ^ (-(9 / 2 : ℝ)) +
        ν ^ (1 / 2 : ℝ) * 18 * cB * (3 : ℝ) ^ (-(11 / 2 : ℝ))))) 0 := by
    have hm := (hexp.mul hE).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    rw [mul_zero, Real.exp_zero, one_mul, hE0_val] at hm
    exact hm.congr_deriv (by ring)
  have hev : (fun s ↦ Real.exp (2 * δ₀ * kappaMin ν ν * s) *
      zeroOmegaEnergy D ν (zeroModeReal fun _ y ↦ unboundedOmega0 A ν s y)) =ᶠ[nhds 0] g := by
    have ho : IsOpen {s : ℝ | -1 / 2 < s} := isOpen_lt continuous_const continuous_id
    filter_upwards [ho.mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)] with s hs
    have hτ : 0 < heatTau ν s := by linarith [one_lt_heatTau hν_pos hν_le hs]
    have hsc := yNormSq_unboundedOmega0_scaling hD A ν s hτ
    rw [zeroModeReal_const_x, kappaMin_apply, min_self, zeroOmegaEnergy_def,
      hsc.1, hsc.2.2.1, hsc.2.1]
    dsimp [g, cA, cB, I₀, I₁, I₂]; ring
  have hderiv_eq : deriv (fun s ↦ Real.exp (2 * δ₀ * kappaMin ν ν * s) *
      zeroOmegaEnergy D ν (zeroModeReal fun _ y ↦ unboundedOmega0 A ν s y)) 0 =
      A ^ 2 * ν * (2 * δ₀ * E0val -
        (14 * cA * (3 : ℝ) ^ (-(9 / 2 : ℝ)) +
          ν ^ (1 / 2 : ℝ) * 18 * cB * (3 : ℝ) ^ (-(11 / 2 : ℝ)))) :=
    (hg_deriv.congr_of_eventuallyEq hev).deriv
  have hνhalf : ν ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hν_pos.le hν_le (by positivity)
  have hE0_nonneg : 0 ≤ E0val := add_nonneg
    (mul_nonneg hcA0 (Real.rpow_nonneg (by norm_num) _))
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hν_pos.le _) hcB0) (Real.rpow_nonneg (by norm_num) _))
  have hE0_le : E0val ≤ E0max := by
    dsimp [E0val, E0max]
    have h1 : ν ^ (1 / 2 : ℝ) * cB * (3 : ℝ) ^ (-(9 / 2 : ℝ)) ≤
        1 * cB * (3 : ℝ) ^ (-(9 / 2 : ℝ)) := by
      gcongr
    linarith
  have hD_le : 14 * cA * (3 : ℝ) ^ (-(9 / 2 : ℝ)) +
      ν ^ (1 / 2 : ℝ) * 18 * cB * (3 : ℝ) ^ (-(11 / 2 : ℝ)) ≤ D0max := by
    dsimp [D0max]
    have h1 : ν ^ (1 / 2 : ℝ) * 18 * cB * (3 : ℝ) ^ (-(11 / 2 : ℝ)) ≤
        1 * 18 * cB * (3 : ℝ) ^ (-(11 / 2 : ℝ)) := by
      gcongr
    linarith
  have hdelta_lb : -(2 * |δ₀| * E0max) ≤ 2 * δ₀ * E0val := by
    have h1 : -|δ₀| ≤ δ₀ := neg_abs_le δ₀
    have h2 : 2 * |δ₀| * E0val ≤ 2 * |δ₀| * E0max :=
      mul_le_mul_of_nonneg_left hE0_le (mul_nonneg (by norm_num) (abs_nonneg δ₀))
    have h3 : 2 * (-|δ₀|) * E0val ≤ 2 * δ₀ * E0val :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hE0_nonneg
    linarith
  have hderiv_lb : -(A ^ 2 * (ν * K)) ≤
      deriv (fun s ↦ Real.exp (2 * δ₀ * kappaMin ν ν * s) *
        zeroOmegaEnergy D ν (zeroModeReal fun _ y ↦ unboundedOmega0 A ν s y)) 0 := by
    rw [hderiv_eq]
    have hcoef : -K ≤ 2 * δ₀ * E0val - (14 * cA * (3 : ℝ) ^ (-(9 / 2 : ℝ)) +
        ν ^ (1 / 2 : ℝ) * 18 * cB * (3 : ℝ) ^ (-(11 / 2 : ℝ))) := by
      dsimp [K]; linarith
    calc
      -(A ^ 2 * (ν * K)) = A ^ 2 * ν * (-K) := by ring
      _ ≤ A ^ 2 * ν * (2 * δ₀ * E0val - (14 * cA * (3 : ℝ) ^ (-(9 / 2 : ℝ)) +
          ν ^ (1 / 2 : ℝ) * 18 * cB * (3 : ℝ) ^ (-(11 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hcoef (mul_nonneg (sq_nonneg A) hν_pos.le)
  have hdiss_nonneg : 0 ≤ zeroOmegaDissipation D ν (unboundedOmega0 A ν 0) := by
    rw [zeroOmegaDissipation_def]
    exact add_nonneg (add_nonneg (mul_nonneg hν_pos.le (yNormSq_nonneg D _))
      (mul_nonneg hν_pos.le (yNormSq_nonneg D _)))
      (mul_nonneg (Real.rpow_nonneg hν_pos.le _) (yNormSq_nonneg D _))
  have hyu0 : yNormSq D (dyFun (unboundedU10 A ν 0)) = A ^ 2 * c₁ := by
    have htau : 0 < heatTau ν 0 := by rw [htau_0_val]; norm_num
    have heq0 : dyFun (unboundedU10 A ν 0) = fun y ↦ -A * unboundedOmega0 1 1 0 y := by
      ext y
      rw [dyFun_unboundedU10 A ν 0 htau]
      dsimp only
      rw [unboundedOmega0_def, unboundedOmega0_def, htau_0_val, heatTau_apply, mul_zero, add_zero]
      ring
    rw [heq0, yNormSq_const_mul]
    dsimp [c₁]; ring
  rw [zeroModeReal_const_x, zeroModeReal_const_x, zeroOmegaDissipationLiteral_def, hyu0]
  have hA2 : 0 < A ^ 2 := sq_pos_of_pos hA
  have hAK : A ^ 2 * (ν * K) ≤ A ^ 2 * (c₁ / 4) := mul_le_mul_of_nonneg_left hKν hA2.le
  have h_pos : 0 < A ^ 2 * (c₁ / 12) := mul_pos hA2 (div_pos hc₁_pos (by norm_num))
  linarith

end Papers.arxiv_2610_07598
