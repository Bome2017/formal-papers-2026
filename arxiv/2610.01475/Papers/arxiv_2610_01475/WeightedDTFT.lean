module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Birken and Niklas Kotarsky, "Dirichlet--Neumann waveform relaxation for heterogeneous heat
equations: fully discrete l^2 analysis", arXiv:2610.01475v1, https://arxiv.org/abs/2610.01475v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_01475/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Exponentially Weighted Discrete-Time Fourier Transform

This module formalizes the exponentially weighted discrete-time Fourier transform (DTFT) used in
the $\ell^2$ convergence analysis of fully discrete Dirichlet--Neumann waveform relaxation:
* Definition of the exponentially weighted DTFT for complex and real $\mathbb{Z}$-indexed
  sequences (`expWeightedDTFT`, `expWeightedDTFTReal`),
* Absolute summability and continuity in the frequency variable $\omega$ for causal $\ell^2$
  sequences (`summable_norm_mul_exp_of_causal_l2`, `summable_expWeightedDTFT_term`,
  `summable_expWeightedDTFT_of_causal_l2`, `continuous_expWeightedDTFT`),
* Linearity, time-shift, backward-difference, and frequency-differentiation identities
  (`expWeightedDTFT_zero`, `expWeightedDTFT_add`, `expWeightedDTFT_sub`, `expWeightedDTFT_neg`,
  `expWeightedDTFT_const_mul`, `expWeightedDTFT_shift_sub_one`, `expWeightedDTFTReal_backwardDiff`,
  `hasDerivAt_expWeightedDTFT`, `summable_norm_int_mul_exp_of_causal_l2`),
* Weighted Parseval identity on $[-\pi, \pi]$ (`integral_norm_sq_expWeightedDTFT_eq`,
  `integral_norm_sq_expWeightedDTFTReal_eq`) and the causal $\ell^2$ upper bound
  (`integral_norm_sq_expWeightedDTFTReal_le`, `integral_norm_sq_expWeightedDTFTReal_lp_le`),
* Finite-horizon zero-extension of `EuclideanSpace ℝ (Fin N)` vectors and the exponential
  $e^{2 r T}$ weight bound (`extendZeroFin`, `tsum_sq_extendZeroFin_eq_norm_sq`,
  `norm_sq_le_exp_two_mul_tsum_weighted_sq`).

## Main declarations

* `Papers.arxiv_2610_01475.expWeightedDTFT`, `Papers.arxiv_2610_01475.expWeightedDTFTReal`
* `Papers.arxiv_2610_01475.summable_norm_mul_exp_of_causal_l2`,
  `Papers.arxiv_2610_01475.continuous_expWeightedDTFT`
* `Papers.arxiv_2610_01475.expWeightedDTFT_shift_sub_one`,
  `Papers.arxiv_2610_01475.expWeightedDTFTReal_backwardDiff`,
  `Papers.arxiv_2610_01475.hasDerivAt_expWeightedDTFT`
* `Papers.arxiv_2610_01475.integral_norm_sq_expWeightedDTFT_eq`,
  `Papers.arxiv_2610_01475.integral_norm_sq_expWeightedDTFTReal_le`,
  `Papers.arxiv_2610_01475.integral_norm_sq_expWeightedDTFTReal_lp_le`
* `Papers.arxiv_2610_01475.extendZeroFin`,
  `Papers.arxiv_2610_01475.tsum_sq_extendZeroFin_eq_norm_sq`,
  `Papers.arxiv_2610_01475.norm_sq_le_exp_two_mul_tsum_weighted_sq`

## Source correspondence

* `fullyDiscreteEstimates.tex`:
  * `\label{def:DiscFourier}`, `\eqref{eq:transform}`: `Papers.arxiv_2610_01475.expWeightedDTFT`,
    `Papers.arxiv_2610_01475.expWeightedDTFTReal`
  * `\label{lem:prepDisc2norm}`:
    `Papers.arxiv_2610_01475.integral_norm_sq_expWeightedDTFTReal_le`,
    `Papers.arxiv_2610_01475.integral_norm_sq_expWeightedDTFTReal_lp_le`
  * Finite-horizon zero-extension and $e^{2 r T}$ weight inequality:
    `Papers.arxiv_2610_01475.extendZeroFin`,
    `Papers.arxiv_2610_01475.tsum_sq_extendZeroFin_eq_norm_sq`,
    `Papers.arxiv_2610_01475.norm_sq_le_exp_two_mul_tsum_weighted_sq`
-/

@[expose] public section

namespace Papers.arxiv_2610_01475

open scoped Real

/-! ### Definition of the exponentially weighted DTFT -/

/-- The exponentially weighted discrete-time Fourier transform of a complex sequence
`ϕ : ℤ → ℂ` with time step `Δt`, exponential weight `r`, and frequency `ω`. -/
noncomputable def expWeightedDTFT (Δt r : ℝ) (ϕ : ℤ → ℂ) (ω : ℝ) : ℂ :=
  ∑' n : ℤ, ϕ n * Complex.exp (-(n : ℂ) * (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)))

/-- Definitional equation for `expWeightedDTFT`. -/
theorem expWeightedDTFT_def (Δt r : ℝ) (ϕ : ℤ → ℂ) (ω : ℝ) :
    expWeightedDTFT Δt r ϕ ω =
      ∑' n : ℤ, ϕ n * Complex.exp (-(n : ℂ) * (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ))) :=
  rfl

/-- The exponentially weighted discrete-time Fourier transform of a real sequence `ϕ : ℤ → ℝ`,
defined by coercing `ϕ` to `ℂ`. -/
noncomputable def expWeightedDTFTReal (Δt r : ℝ) (ϕ : ℤ → ℝ) (ω : ℝ) : ℂ :=
  expWeightedDTFT Δt r (fun n ↦ (ϕ n : ℂ)) ω

/-- Definitional equation for `expWeightedDTFTReal`. -/
theorem expWeightedDTFTReal_def (Δt r : ℝ) (ϕ : ℤ → ℝ) (ω : ℝ) :
    expWeightedDTFTReal Δt r ϕ ω = expWeightedDTFT Δt r (fun n ↦ (ϕ n : ℂ)) ω :=
  rfl

/-! ### Summability and continuity -/

private lemma norm_expWeightedDTFT_kernel (Δt r : ℝ) (n : ℤ) (ω : ℝ) :
    ‖Complex.exp (-(n : ℂ) * (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)))‖ =
      Real.exp (-(n : ℝ) * (r * Δt)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.add_re, Complex.neg_re]

/-- For a causal $\ell^2$ sequence `ϕ : ℤ → ℂ` with `0 < Δt` and `0 < r`, the exponentially
weighted norms `n ↦ ‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt))` are summable on `ℤ`. -/
theorem summable_norm_mul_exp_of_causal_l2 {Δt r : ℝ} (hΔt : 0 < Δt) (hr : 0 < r)
    {ϕ : ℤ → ℂ} (hneg : ∀ n : ℤ, n < 0 → ϕ n = 0) (hl2 : Summable fun n : ℤ ↦ ‖ϕ n‖ ^ 2) :
    Summable fun n : ℤ ↦ ‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · have hl2_nat : Summable fun n : ℕ ↦ ‖ϕ n‖ ^ 2 :=
      hl2.comp_injective Int.ofNat_injective
    have hexp_lt : Real.exp (-2 * (r * Δt)) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith
    have hgeom : Summable fun n : ℕ ↦ (Real.exp (-(n : ℝ) * (r * Δt))) ^ 2 := by
      have heq : (fun n : ℕ ↦ (Real.exp (-(n : ℝ) * (r * Δt))) ^ 2) =
          fun n : ℕ ↦ (Real.exp (-2 * (r * Δt))) ^ n := by
        ext n
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        ring
      rw [heq]
      exact summable_geometric_of_lt_one (Real.exp_nonneg _) hexp_lt
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((hl2_nat.add hgeom).mul_right (1 / 2))
    have hsq := two_mul_le_add_sq ‖ϕ n‖ (Real.exp (-(n : ℝ) * (r * Δt)))
    simp only [Int.cast_natCast]
    linarith
  · rw [← summable_nat_add_iff 1]
    have hzero : (fun n : ℕ ↦ ‖ϕ (-((n + 1 : ℕ) : ℤ))‖ *
        Real.exp (-((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (r * Δt))) = 0 := by
      ext n
      rw [hneg (-((n + 1 : ℕ) : ℤ)) (by omega), norm_zero, zero_mul]
      rfl
    rw [hzero]
    exact summable_zero

/-- Absolute summability of `n ↦ ‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt))` implies summability
of the DTFT series at every frequency `ω`. -/
theorem summable_expWeightedDTFT_term {Δt r : ℝ} {ϕ : ℤ → ℂ}
    (hsum : Summable fun n : ℤ ↦ ‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt))) (ω : ℝ) :
    Summable fun n : ℤ ↦
      ϕ n * Complex.exp (-(n : ℂ) * (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ))) := by
  refine Summable.of_norm ?_
  simpa only [norm_mul, norm_expWeightedDTFT_kernel] using hsum

/-- For a causal $\ell^2$ sequence `ϕ : ℤ → ℂ` with `0 < Δt` and `0 < r`, the DTFT series
converges at every frequency `ω`. -/
theorem summable_expWeightedDTFT_of_causal_l2 {Δt r : ℝ} (hΔt : 0 < Δt) (hr : 0 < r)
    {ϕ : ℤ → ℂ} (hneg : ∀ n : ℤ, n < 0 → ϕ n = 0) (hl2 : Summable fun n : ℤ ↦ ‖ϕ n‖ ^ 2)
    (ω : ℝ) :
    Summable fun n : ℤ ↦
      ϕ n * Complex.exp (-(n : ℂ) * (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ))) :=
  summable_expWeightedDTFT_term (summable_norm_mul_exp_of_causal_l2 hΔt hr hneg hl2) ω

/-- When `n ↦ ‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt))` is summable, `expWeightedDTFT Δt r ϕ`
is continuous in the frequency variable. -/
theorem continuous_expWeightedDTFT {Δt r : ℝ} {ϕ : ℤ → ℂ}
    (hsum : Summable fun n : ℤ ↦ ‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt))) :
    Continuous (expWeightedDTFT Δt r ϕ) := by
  have heq : expWeightedDTFT Δt r ϕ = fun ω : ℝ ↦
      ∑' n : ℤ, ϕ n * Complex.exp (-(n : ℂ) * (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ))) := by
    ext ω
    exact expWeightedDTFT_def Δt r ϕ ω
  rw [heq]
  refine continuous_tsum (fun n ↦ ?_) hsum (fun n ω ↦ ?_)
  · refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    exact continuous_const.mul
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
  · rw [norm_mul, norm_expWeightedDTFT_kernel]

/-! ### Algebraic, shift, backward-difference, and differentiation properties -/

/-- The exponentially weighted DTFT of the zero sequence vanishes identically. -/
@[simp, grind =]
theorem expWeightedDTFT_zero (Δt r ω : ℝ) : expWeightedDTFT Δt r 0 ω = 0 := by
  simp [expWeightedDTFT_def]

/-- The exponentially weighted DTFT of the real zero sequence vanishes identically. -/
@[simp, grind =]
theorem expWeightedDTFTReal_zero (Δt r ω : ℝ) : expWeightedDTFTReal Δt r 0 ω = 0 := by
  simp [expWeightedDTFTReal_def, expWeightedDTFT_def]

/-- Additivity of the exponentially weighted DTFT under weighted absolute summability. -/
theorem expWeightedDTFT_add {Δt r : ℝ} {ϕ ψ : ℤ → ℂ}
    (hϕ : Summable fun n : ℤ ↦ ‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt)))
    (hψ : Summable fun n : ℤ ↦ ‖ψ n‖ * Real.exp (-(n : ℝ) * (r * Δt))) (ω : ℝ) :
    expWeightedDTFT Δt r (fun n ↦ ϕ n + ψ n) ω =
      expWeightedDTFT Δt r ϕ ω + expWeightedDTFT Δt r ψ ω := by
  simp only [expWeightedDTFT_def, add_mul]
  exact (summable_expWeightedDTFT_term hϕ ω).tsum_add (summable_expWeightedDTFT_term hψ ω)

/-- Subtractivity of the exponentially weighted DTFT under weighted absolute summability. -/
theorem expWeightedDTFT_sub {Δt r : ℝ} {ϕ ψ : ℤ → ℂ}
    (hϕ : Summable fun n : ℤ ↦ ‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt)))
    (hψ : Summable fun n : ℤ ↦ ‖ψ n‖ * Real.exp (-(n : ℝ) * (r * Δt))) (ω : ℝ) :
    expWeightedDTFT Δt r (fun n ↦ ϕ n - ψ n) ω =
      expWeightedDTFT Δt r ϕ ω - expWeightedDTFT Δt r ψ ω := by
  simp only [expWeightedDTFT_def, sub_mul]
  exact (summable_expWeightedDTFT_term hϕ ω).tsum_sub (summable_expWeightedDTFT_term hψ ω)

/-- Negation commutes with the exponentially weighted DTFT. -/
theorem expWeightedDTFT_neg (Δt r : ℝ) (ϕ : ℤ → ℂ) (ω : ℝ) :
    expWeightedDTFT Δt r (fun n ↦ -ϕ n) ω = -expWeightedDTFT Δt r ϕ ω := by
  simp only [expWeightedDTFT_def, neg_mul, tsum_neg]

/-- Constant scalar multiplication commutes with the exponentially weighted DTFT. -/
theorem expWeightedDTFT_const_mul (Δt r : ℝ) (c : ℂ) (ϕ : ℤ → ℂ) (ω : ℝ) :
    expWeightedDTFT Δt r (fun n ↦ c * ϕ n) ω = c * expWeightedDTFT Δt r ϕ ω := by
  simp only [expWeightedDTFT_def, mul_assoc, tsum_mul_left]

/-- Additivity of `expWeightedDTFTReal` under weighted absolute summability. -/
theorem expWeightedDTFTReal_add {Δt r : ℝ} {ϕ ψ : ℤ → ℝ}
    (hϕ : Summable fun n : ℤ ↦ |ϕ n| * Real.exp (-(n : ℝ) * (r * Δt)))
    (hψ : Summable fun n : ℤ ↦ |ψ n| * Real.exp (-(n : ℝ) * (r * Δt))) (ω : ℝ) :
    expWeightedDTFTReal Δt r (fun n ↦ ϕ n + ψ n) ω =
      expWeightedDTFTReal Δt r ϕ ω + expWeightedDTFTReal Δt r ψ ω := by
  simp only [expWeightedDTFTReal_def, Complex.ofReal_add]
  refine expWeightedDTFT_add ?_ ?_ ω
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hϕ
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hψ

/-- Subtractivity of `expWeightedDTFTReal` under weighted absolute summability. -/
theorem expWeightedDTFTReal_sub {Δt r : ℝ} {ϕ ψ : ℤ → ℝ}
    (hϕ : Summable fun n : ℤ ↦ |ϕ n| * Real.exp (-(n : ℝ) * (r * Δt)))
    (hψ : Summable fun n : ℤ ↦ |ψ n| * Real.exp (-(n : ℝ) * (r * Δt))) (ω : ℝ) :
    expWeightedDTFTReal Δt r (fun n ↦ ϕ n - ψ n) ω =
      expWeightedDTFTReal Δt r ϕ ω - expWeightedDTFTReal Δt r ψ ω := by
  simp only [expWeightedDTFTReal_def, Complex.ofReal_sub]
  refine expWeightedDTFT_sub ?_ ?_ ω
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hϕ
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hψ

/-- Constant real scalar multiplication pulls out of `expWeightedDTFTReal`. -/
theorem expWeightedDTFTReal_const_mul (Δt r c : ℝ) (ϕ : ℤ → ℝ) (ω : ℝ) :
    expWeightedDTFTReal Δt r (fun n ↦ c * ϕ n) ω = (c : ℂ) * expWeightedDTFTReal Δt r ϕ ω := by
  simp only [expWeightedDTFTReal_def, Complex.ofReal_mul]
  exact expWeightedDTFT_const_mul Δt r (c : ℂ) (fun n ↦ (ϕ n : ℂ)) ω

/-- Right-shifting a sequence by one preserves weighted absolute summability. -/
theorem summable_norm_mul_exp_shift_sub_one {Δt r : ℝ} {ϕ : ℤ → ℂ}
    (hsum : Summable fun n : ℤ ↦ ‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt))) :
    Summable fun n : ℤ ↦ ‖ϕ (n - 1)‖ * Real.exp (-(n : ℝ) * (r * Δt)) := by
  have hshift : Summable fun n : ℤ ↦ ‖ϕ (n - 1)‖ * Real.exp (-((n - 1 : ℤ) : ℝ) * (r * Δt)) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.2 hsum
  have heq : (fun n : ℤ ↦ ‖ϕ (n - 1)‖ * Real.exp (-(n : ℝ) * (r * Δt))) = fun n : ℤ ↦
      Real.exp (-(r * Δt)) * (‖ϕ (n - 1)‖ * Real.exp (-((n - 1 : ℤ) : ℝ) * (r * Δt))) := by
    ext n
    have hexp : -(n : ℝ) * (r * Δt) = -(r * Δt) + -((n - 1 : ℤ) : ℝ) * (r * Δt) := by
      push_cast
      ring
    rw [hexp, Real.exp_add]
    ring
  rw [heq]
  exact hshift.mul_left _

/-- Time-shift property: shifting `ϕ` to `n ↦ ϕ (n - 1)` multiplies its exponentially weighted
DTFT by `Complex.exp (-(((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)))`. -/
theorem expWeightedDTFT_shift_sub_one {Δt r : ℝ} {ϕ : ℤ → ℂ}
    (hsum : Summable fun n : ℤ ↦ ‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt))) (ω : ℝ) :
    expWeightedDTFT Δt r (fun n ↦ ϕ (n - 1)) ω =
      Complex.exp (-(((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ))) * expWeightedDTFT Δt r ϕ ω := by
  let z : ℂ := ((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)
  have hterm : Summable fun n : ℤ ↦ ϕ n * Complex.exp (-(n : ℂ) * z) :=
    summable_expWeightedDTFT_term hsum ω
  have hshift_term : Summable fun n : ℤ ↦ ϕ (n - 1) * Complex.exp (-((n - 1 : ℤ) : ℂ) * z) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.2 hterm
  have hmul : HasSum
      (fun n : ℤ ↦ Complex.exp (-z) * (ϕ (n - 1) * Complex.exp (-((n - 1 : ℤ) : ℂ) * z)))
      (Complex.exp (-z) * expWeightedDTFT Δt r ϕ ω) := by
    rw [expWeightedDTFT_def]
    have hshifted : HasSum (fun n : ℤ ↦ ϕ (n - 1) * Complex.exp (-((n - 1 : ℤ) : ℂ) * z))
        (∑' n : ℤ, ϕ n * Complex.exp (-(n : ℂ) * z)) := by
      rw [← (Equiv.subRight (1 : ℤ)).tsum_eq fun m ↦ ϕ m * Complex.exp (-(m : ℂ) * z)]
      exact hshift_term.hasSum
    exact hshifted.mul_left (Complex.exp (-z))
  rw [expWeightedDTFT_def, ← hmul.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hexp : -(n : ℂ) * z = -z + -((n - 1 : ℤ) : ℂ) * z := by
    push_cast
    ring
  rw [hexp, Complex.exp_add]
  ring

/-- Backward-difference identity for the exponentially weighted DTFT of a real sequence. -/
theorem expWeightedDTFTReal_backwardDiff {Δt r : ℝ} {ϕ : ℤ → ℝ}
    (hsum : Summable fun n : ℤ ↦ ‖(ϕ n : ℂ)‖ * Real.exp (-(n : ℝ) * (r * Δt))) (ω : ℝ) :
    expWeightedDTFTReal Δt r (fun n ↦ (ϕ n - ϕ (n - 1)) / Δt) ω =
      ((1 - Complex.exp (-(((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)))) / (Δt : ℂ)) *
        expWeightedDTFTReal Δt r ϕ ω := by
  have hsum_abs : Summable fun n : ℤ ↦ |ϕ n| * Real.exp (-(n : ℝ) * (r * Δt)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hsum
  have hshift_abs : Summable fun n : ℤ ↦ |ϕ (n - 1)| * Real.exp (-(n : ℝ) * (r * Δt)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using summable_norm_mul_exp_shift_sub_one hsum
  have hdiv : (fun n : ℤ ↦ (ϕ n - ϕ (n - 1)) / Δt) =
      fun n : ℤ ↦ Δt⁻¹ * (ϕ n - ϕ (n - 1)) := by
    ext n
    rw [div_eq_mul_inv, mul_comm]
  rw [hdiv, expWeightedDTFTReal_const_mul, expWeightedDTFTReal_sub hsum_abs hshift_abs]
  simp only [expWeightedDTFTReal_def]
  rw [expWeightedDTFT_shift_sub_one hsum ω]
  simp only [Complex.ofReal_inv]
  ring

/-- Frequency differentiation of the exponentially weighted DTFT when the differentiated series
is weighted absolutely summable. -/
theorem hasDerivAt_expWeightedDTFT {Δt r : ℝ} {ϕ : ℤ → ℂ}
    (hdsum : Summable fun n : ℤ ↦ ‖(n : ℂ) * ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt))) (ω : ℝ) :
    HasDerivAt (expWeightedDTFT Δt r ϕ)
      (-Complex.I * expWeightedDTFT Δt r (fun n ↦ (n : ℂ) * ϕ n) ω) ω := by
  have hsum : Summable fun n : ℤ ↦ ‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt)) := by
    have hpt : Summable fun n : ℤ ↦ if n = 0 then ‖ϕ 0‖ else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn
        rw [ite_eq_right]
        intro h
        exact absurd h hn
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hdsum.add hpt)
    by_cases hn : n = 0
    · subst hn
      simp
    · have h1 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
        rw [Complex.norm_intCast]
        have hn' : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
        exact_mod_cast hn'
      have hmul : ‖ϕ n‖ ≤ ‖(n : ℂ) * ϕ n‖ := by
        rw [norm_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) h1
      calc
        ‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt))
            ≤ ‖(n : ℂ) * ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt)) :=
              mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
        _ ≤ ‖(n : ℂ) * ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt)) +
              (if n = 0 then ‖ϕ 0‖ else 0) := by
              rw [ite_eq_right hn, add_zero]
  let g : ℤ → ℝ → ℂ := fun n y ↦
    ϕ n * Complex.exp (-(n : ℂ) * (((r * Δt : ℝ) : ℂ) + Complex.I * (y : ℂ)))
  let g' : ℤ → ℝ → ℂ := fun n y ↦
    (-Complex.I * ((n : ℂ) * ϕ n)) *
      Complex.exp (-(n : ℂ) * (((r * Δt : ℝ) : ℂ) + Complex.I * (y : ℂ)))
  have hderiv : ∀ (n : ℤ) (y : ℝ), HasDerivAt (g n) (g' n y) y := by
    intro n y
    have hinner : HasDerivAt (fun x : ℝ ↦ -(n : ℂ) * (((r * Δt : ℝ) : ℂ) + Complex.I * (x : ℂ)))
        (-(n : ℂ) * Complex.I) y := by
      have hof : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      convert ((hof.const_mul Complex.I).const_add ((r * Δt : ℝ) : ℂ)).const_mul (-(n : ℂ))
        using 1
      simp
    have hexp := (Complex.hasDerivAt_exp _).comp y hinner
    exact (hexp.const_mul (ϕ n)).congr_deriv (by dsimp only [g']; ring)
  have hbound : ∀ (n : ℤ) (y : ℝ), ‖g' n y‖ ≤ ‖(n : ℂ) * ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt)) := by
    intro n y
    simp only [g', norm_mul, norm_neg, Complex.norm_I, one_mul, norm_expWeightedDTFT_kernel,
      le_refl]
  have h0 : Summable fun n : ℤ ↦ g n 0 := summable_expWeightedDTFT_term hsum 0
  have htsum := hasDerivAt_tsum hdsum hderiv hbound h0 ω
  have hfun : (fun y : ℝ ↦ ∑' n : ℤ, g n y) = expWeightedDTFT Δt r ϕ := by
    ext y
    exact (expWeightedDTFT_def Δt r ϕ y).symm
  rw [hfun] at htsum
  convert htsum using 1
  simp only [g', expWeightedDTFT_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  ring

/-- For a causal $\ell^2$ sequence `ϕ : ℤ → ℂ` with `0 < Δt` and `0 < r`, the differentiated
sequence `n ↦ (n : ℂ) * ϕ n` is weighted absolutely summable on `ℤ`. -/
theorem summable_norm_int_mul_exp_of_causal_l2 {Δt r : ℝ} (hΔt : 0 < Δt) (hr : 0 < r)
    {ϕ : ℤ → ℂ} (hneg : ∀ n : ℤ, n < 0 → ϕ n = 0) (hl2 : Summable fun n : ℤ ↦ ‖ϕ n‖ ^ 2) :
    Summable fun n : ℤ ↦ ‖(n : ℂ) * ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt)) := by
  have hhalf : Summable fun n : ℤ ↦ ‖ϕ n‖ * Real.exp (-(n : ℝ) * (r / 2 * Δt)) :=
    summable_norm_mul_exp_of_causal_l2 hΔt (half_pos hr) hneg hl2
  have ha_pos : 0 < r / 2 * Δt := mul_pos (half_pos hr) hΔt
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (hhalf.mul_left (r / 2 * Δt)⁻¹)
  by_cases hn : n < 0
  · rw [hneg n hn, mul_zero, norm_zero, zero_mul]
    positivity
  · have hn0 : (0 : ℝ) ≤ (n : ℝ) := by
      have : (0 : ℤ) ≤ n := not_lt.1 hn
      exact_mod_cast this
    have hnorm_n : ‖(n : ℂ)‖ = (n : ℝ) := by
      rw [Complex.norm_intCast, abs_of_nonneg hn0]
    have hexp_le : (n : ℝ) * (r / 2 * Δt) ≤ Real.exp ((n : ℝ) * (r / 2 * Δt)) := by
      linarith [Real.add_one_le_exp ((n : ℝ) * (r / 2 * Δt))]
    have hmul_exp : (n : ℝ) * (r / 2 * Δt) * Real.exp (-(n : ℝ) * (r * Δt)) ≤
        Real.exp (-(n : ℝ) * (r / 2 * Δt)) := by
      calc
        (n : ℝ) * (r / 2 * Δt) * Real.exp (-(n : ℝ) * (r * Δt))
            ≤ Real.exp ((n : ℝ) * (r / 2 * Δt)) * Real.exp (-(n : ℝ) * (r * Δt)) :=
              mul_le_mul_of_nonneg_right hexp_le (Real.exp_nonneg _)
        _ = Real.exp (-(n : ℝ) * (r / 2 * Δt)) := by
              rw [← Real.exp_add]
              congr 1
              ring
    have hdiv_exp : (n : ℝ) * Real.exp (-(n : ℝ) * (r * Δt)) ≤
        (r / 2 * Δt)⁻¹ * Real.exp (-(n : ℝ) * (r / 2 * Δt)) := by
      rw [inv_mul_eq_div, le_div_iff₀ ha_pos]
      simpa [mul_assoc, mul_comm, mul_left_comm] using hmul_exp
    rw [norm_mul, hnorm_n]
    calc
      (n : ℝ) * ‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt))
          = ‖ϕ n‖ * ((n : ℝ) * Real.exp (-(n : ℝ) * (r * Δt))) := by ring
      _ ≤ ‖ϕ n‖ * ((r / 2 * Δt)⁻¹ * Real.exp (-(n : ℝ) * (r / 2 * Δt))) :=
            mul_le_mul_of_nonneg_left hdiv_exp (norm_nonneg _)
      _ = (r / 2 * Δt)⁻¹ * (‖ϕ n‖ * Real.exp (-(n : ℝ) * (r / 2 * Δt))) := by ring

/-! ### Weighted Parseval equality and $\ell^2$ estimate -/

/-- Weighted Parseval identity on `[-π, π]` for the exponentially weighted DTFT of a complex
sequence. -/
theorem integral_norm_sq_expWeightedDTFT_eq {Δt r : ℝ} {ϕ : ℤ → ℂ}
    (hsum : Summable fun n : ℤ ↦ ‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt))) :
    (2 * Real.pi)⁻¹ * (∫ ω in -Real.pi..Real.pi, ‖expWeightedDTFT Δt r ϕ ω‖ ^ 2) =
      ∑' n : ℤ, (‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt))) ^ 2 := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let c : ℤ → ℂ := fun i ↦ ϕ (-i) * (Real.exp (-((-i : ℤ) : ℝ) * (r * Δt)) : ℂ)
  have hc_norm : Summable fun i : ℤ ↦ ‖c i‖ := by
    have hnorm_eq : (fun i : ℤ ↦ ‖c i‖) =
        fun i : ℤ ↦ ‖ϕ (-i)‖ * Real.exp (-((-i : ℤ) : ℝ) * (r * Δt)) := by
      ext i
      simp only [c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [hnorm_eq]
    exact (Equiv.neg ℤ).summable_iff.2 hsum
  let G : C(AddCircle (2 * Real.pi), ℂ) :=
    { toFun := fun x ↦ ∑' i : ℤ, fourier i x • c i
      continuous_toFun := by
        refine continuous_tsum (fun i ↦ ?_) hc_norm (fun i x ↦ ?_)
        · exact (fourier i).continuous.smul continuous_const
        · rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul] }
  have hG_coeff : ∀ i : ℤ, fourierCoeff (⇑G) i = c i := fun i ↦
    congrFun (fourierCoeff_tsum_fourier_smul hc_norm) i
  have hG_eval : ∀ ω : ℝ, G (ω : AddCircle (2 * Real.pi)) = expWeightedDTFT Δt r ϕ ω := by
    intro ω
    change (∑' i : ℤ, fourier i (ω : AddCircle (2 * Real.pi)) • c i) =
      expWeightedDTFT Δt r ϕ ω
    rw [← (Equiv.neg ℤ).tsum_eq, expWeightedDTFT_def]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, neg_neg, c, smul_eq_mul]
    rw [fourier_coe_apply]
    have hexp1 : 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (ω : ℂ) /
        ((2 * Real.pi : ℝ) : ℂ) = -(n : ℂ) * (Complex.I * (ω : ℂ)) := by
      push_cast
      field_simp [Real.pi_ne_zero]
    have hexp2 : -(n : ℂ) * (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)) =
        ((-(n : ℝ) * (r * Δt) : ℝ) : ℂ) + -(n : ℂ) * (Complex.I * (ω : ℂ)) := by
      push_cast
      ring
    rw [hexp1, hexp2, Complex.exp_add, Complex.ofReal_exp]
    ring
  let gLp : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ G
  have hparseval := tsum_sq_fourierCoeff gLp
  have hcoeff_lp : ∀ i : ℤ, fourierCoeff (⇑gLp) i = c i := fun i ↦ by
    rw [fourierCoeff_toLp, hG_coeff i]
  have hlhs : (∑' i : ℤ, ‖fourierCoeff (⇑gLp) i‖ ^ 2) =
      ∑' n : ℤ, (‖ϕ n‖ * Real.exp (-(n : ℝ) * (r * Δt))) ^ 2 := by
    simp_rw [hcoeff_lp]
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, neg_neg, c, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hint_haar : (∫ t : AddCircle (2 * Real.pi), ‖gLp t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      (2 * Real.pi)⁻¹ * (∫ ω in -Real.pi..Real.pi, ‖expWeightedDTFT Δt r ϕ ω‖ ^ 2) := by
    have hae : (∫ t : AddCircle (2 * Real.pi), ‖gLp t‖ ^ 2 ∂AddCircle.haarAddCircle) =
        ∫ t : AddCircle (2 * Real.pi), ‖G t‖ ^ 2 ∂AddCircle.haarAddCircle := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) AddCircle.haarAddCircle G]
        with t ht
      rw [ht]
    rw [hae, AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi) (fun t ↦ ‖G t‖ ^ 2)]
    have hadd : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [hadd]
    congr 1
    refine intervalIntegral.integral_congr fun ω _ ↦ ?_
    rw [hG_eval ω]
  rw [← hint_haar, ← hparseval, hlhs]

/-- Weighted Parseval identity on `[-π, π]` for the exponentially weighted DTFT of a real
sequence. -/
theorem integral_norm_sq_expWeightedDTFTReal_eq {Δt r : ℝ} {ϕ : ℤ → ℝ}
    (hsum : Summable fun n : ℤ ↦ |ϕ n| * Real.exp (-(n : ℝ) * (r * Δt))) :
    (2 * Real.pi)⁻¹ * (∫ ω in -Real.pi..Real.pi, ‖expWeightedDTFTReal Δt r ϕ ω‖ ^ 2) =
      ∑' n : ℤ, (Real.exp (-(n : ℝ) * (r * Δt)) * ϕ n) ^ 2 := by
  have hsum' : Summable fun n : ℤ ↦ ‖(ϕ n : ℂ)‖ * Real.exp (-(n : ℝ) * (r * Δt)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hsum
  simp only [expWeightedDTFTReal_def]
  rw [integral_norm_sq_expWeightedDTFT_eq hsum']
  refine tsum_congr fun n ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, mul_comm |ϕ n| _, mul_pow, sq_abs, ← mul_pow]

/-- For a causal $\ell^2$ real sequence `ϕ : ℤ → ℝ` with `0 < Δt` and `0 < r`, the
exponentially weighted DTFT exists on `[-π, π]` and its normalized $L^2(-\pi, \pi)$ norm
squared is bounded above by `∑' n : ℤ, (ϕ n) ^ 2`. -/
theorem integral_norm_sq_expWeightedDTFTReal_le {Δt r : ℝ} (hΔt : 0 < Δt) (hr : 0 < r)
    {ϕ : ℤ → ℝ} (hneg : ∀ n : ℤ, n < 0 → ϕ n = 0) (hl2 : Summable fun n : ℕ ↦ (ϕ n) ^ 2) :
    (∀ ω ∈ Set.Icc (-Real.pi) Real.pi,
      Summable fun n : ℤ ↦
        (ϕ n : ℂ) * Complex.exp (-(n : ℂ) * (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)))) ∧
    (2 * Real.pi)⁻¹ * (∫ ω in -Real.pi..Real.pi, ‖expWeightedDTFTReal Δt r ϕ ω‖ ^ 2) ≤
      ∑' n : ℤ, (ϕ n) ^ 2 := by
  have hl2_int : Summable fun n : ℤ ↦ (ϕ n) ^ 2 := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hl2, ?_⟩
    rw [← summable_nat_add_iff 1]
    have hzero : (fun n : ℕ ↦ (ϕ (-((n + 1 : ℕ) : ℤ))) ^ 2) = 0 := by
      ext n
      rw [hneg (-((n + 1 : ℕ) : ℤ)) (by omega), sq, mul_zero]
      rfl
    rw [hzero]
    exact summable_zero
  have hl2_complex : Summable fun n : ℤ ↦ ‖(ϕ n : ℂ)‖ ^ 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hl2_int
  have hneg_complex : ∀ n : ℤ, n < 0 → (ϕ n : ℂ) = 0 := fun n hn ↦ by
    rw [hneg n hn, Complex.ofReal_zero]
  have hsum_norm : Summable fun n : ℤ ↦ ‖(ϕ n : ℂ)‖ * Real.exp (-(n : ℝ) * (r * Δt)) :=
    summable_norm_mul_exp_of_causal_l2 hΔt hr hneg_complex hl2_complex
  have hsum_abs : Summable fun n : ℤ ↦ |ϕ n| * Real.exp (-(n : ℝ) * (r * Δt)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hsum_norm
  refine ⟨fun ω _ ↦ summable_expWeightedDTFT_term hsum_norm ω, ?_⟩
  rw [integral_norm_sq_expWeightedDTFTReal_eq hsum_abs]
  have hle : ∀ n : ℤ, (Real.exp (-(n : ℝ) * (r * Δt)) * ϕ n) ^ 2 ≤ (ϕ n) ^ 2 := by
    intro n
    by_cases hn : n < 0
    · rw [hneg n hn, mul_zero, zero_pow two_ne_zero]
    · have hn0 : (0 : ℝ) ≤ (n : ℝ) := by
        have : (0 : ℤ) ≤ n := not_lt.1 hn
        exact_mod_cast this
      have hprod_nonneg : 0 ≤ (n : ℝ) * (r * Δt) := mul_nonneg hn0 (mul_pos hr hΔt).le
      have hexp_le : Real.exp (-(n : ℝ) * (r * Δt)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      rw [mul_pow]
      calc
        Real.exp (-(n : ℝ) * (r * Δt)) ^ 2 * (ϕ n) ^ 2
            ≤ 1 * (ϕ n) ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (Real.exp_nonneg _) hexp_le) (sq_nonneg _)
        _ = (ϕ n) ^ 2 := one_mul _
  have hsum_wsq : Summable fun n : ℤ ↦ (Real.exp (-(n : ℝ) * (r * Δt)) * ϕ n) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hl2_int
  exact hsum_wsq.tsum_le_tsum hle hl2_int

/-- Causal $\ell^2(\mathbb{Z}, \mathbb{R})$ version of the exponentially weighted DTFT Parseval
bound on `[-π, π]`. -/
theorem integral_norm_sq_expWeightedDTFTReal_lp_le {Δt r : ℝ} (hΔt : 0 < Δt) (hr : 0 < r)
    (ϕ : lp (fun _ : ℤ ↦ ℝ) 2) (hneg : ∀ n : ℤ, n < 0 → ϕ n = 0) :
    (∀ ω ∈ Set.Icc (-Real.pi) Real.pi,
      Summable fun n : ℤ ↦
        (ϕ n : ℂ) * Complex.exp (-(n : ℂ) * (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)))) ∧
    (2 * Real.pi)⁻¹ * (∫ ω in -Real.pi..Real.pi, ‖expWeightedDTFTReal Δt r ϕ ω‖ ^ 2) ≤
      ‖ϕ‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hmem : Summable fun n : ℤ ↦ (ϕ n) ^ 2 := by
    have hs := (lp.memℓp ϕ).summable hp
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs
  have hnat : Summable fun n : ℕ ↦ (ϕ n) ^ 2 := hmem.comp_injective Int.ofNat_injective
  have hle := integral_norm_sq_expWeightedDTFTReal_le hΔt hr hneg hnat
  have hnorm_sq : (∑' n : ℤ, (ϕ n) ^ 2) = ‖ϕ‖ ^ 2 := by
    have hsum := (lp.hasSum_norm hp ϕ).tsum_eq
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hsum
  exact ⟨hle.1, hle.2.trans_eq hnorm_sq⟩

/-! ### Finite-horizon zero-extension and exponential weight bound -/

/-- Zero-extension of a finite-horizon vector `v : EuclideanSpace ℝ (Fin N)` to `ℤ`, placing
`v j` at `n = (j : ℤ) + 1` for `j : Fin N` and `0` outside `{1, ..., N}`. -/
noncomputable def extendZeroFin (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) (n : ℤ) : ℝ :=
  if h : 1 ≤ n ∧ n ≤ (N : ℤ) then v ⟨(n - 1).toNat, by omega⟩ else 0

/-- Definitional equation for `extendZeroFin`. -/
theorem extendZeroFin_def (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) (n : ℤ) :
    extendZeroFin N v n =
      if h : 1 ≤ n ∧ n ≤ (N : ℤ) then v ⟨(n - 1).toNat, by omega⟩ else 0 :=
  rfl

/-- `extendZeroFin N v` vanishes at all nonpositive indices `n ≤ 0`. -/
@[simp, grind =]
theorem extendZeroFin_le_zero (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) {n : ℤ} (hn : n ≤ 0) :
    extendZeroFin N v n = 0 := by
  rw [extendZeroFin_def, dite_eq_right]
  intro h
  omega

/-- `extendZeroFin N v` vanishes at all indices `n > N`. -/
@[simp, grind =]
theorem extendZeroFin_gt (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) {n : ℤ} (hn : (N : ℤ) < n) :
    extendZeroFin N v n = 0 := by
  rw [extendZeroFin_def, dite_eq_right]
  intro h
  omega

/-- `extendZeroFin N v` evaluates to `v j` at `n = (j : ℤ) + 1`. -/
@[simp, grind =]
theorem extendZeroFin_coe_succ (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    extendZeroFin N v ((j.1 : ℤ) + 1) = v j := by
  rw [extendZeroFin_def, dite_eq_left (by omega)]
  exact congrArg v (Fin.ext (by dsimp only; omega))

/-- The squared entries of `extendZeroFin N v` are summable on `ℤ`. -/
theorem summable_sq_extendZeroFin (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    Summable fun n : ℤ ↦ (extendZeroFin N v n) ^ 2 := by
  let s : Finset ℤ := Finset.univ.image fun j : Fin N ↦ (j.1 : ℤ) + 1
  refine summable_of_ne_finset_zero (s := s) fun n hn ↦ ?_
  by_cases hrange : 1 ≤ n ∧ n ≤ (N : ℤ)
  · exfalso
    apply hn
    rw [Finset.mem_image]
    refine ⟨⟨(n - 1).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · rw [extendZeroFin_def, dite_eq_right]
    · simp [zero_pow two_ne_zero]
    · intro h
      exact absurd h hrange

/-- The $\ell^2(\mathbb{Z})$ norm squared of `extendZeroFin N v` equals `‖v‖ ^ 2`. -/
theorem tsum_sq_extendZeroFin_eq_norm_sq (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    (∑' n : ℤ, (extendZeroFin N v n) ^ 2) = ‖v‖ ^ 2 := by
  let emb : Fin N ↪ ℤ :=
    ⟨fun j ↦ (j.1 : ℤ) + 1, fun a b hab ↦ Fin.ext (Int.ofNat.inj (add_right_cancel hab))⟩
  let s : Finset ℤ := Finset.univ.map emb
  have hsupp : ∀ n ∉ s, (extendZeroFin N v n) ^ 2 = 0 := by
    intro n hn
    by_cases hrange : 1 ≤ n ∧ n ≤ (N : ℤ)
    · exfalso
      apply hn
      rw [Finset.mem_map]
      refine ⟨⟨(n - 1).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
      change ((n - 1).toNat : ℤ) + 1 = n
      omega
    · rw [extendZeroFin_def, dite_eq_right]
      · simp [zero_pow two_ne_zero]
      · intro h
        exact absurd h hrange
  rw [tsum_eq_sum hsupp, Finset.sum_map]
  change (∑ j : Fin N, (extendZeroFin N v ((j.1 : ℤ) + 1)) ^ 2) = ‖v‖ ^ 2
  simp_rw [extendZeroFin_coe_succ]
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Exponential weight bound on `[0, T]`: if `ϕ : ℤ → ℝ` agrees with `v : EuclideanSpace ℝ (Fin N)`
at indices `1, ..., N` and `N * Δt ≤ T`, then `‖v‖ ^ 2` is bounded by `exp (2 * r * T)` times the
exponentially weighted $\ell^2$ sum of `ϕ`. -/
theorem norm_sq_le_exp_two_mul_tsum_weighted_sq {N : ℕ} {T Δt r : ℝ} (hr : 0 < r)
    (hΔt : 0 < Δt) (hT : (N : ℝ) * Δt ≤ T) (v : EuclideanSpace ℝ (Fin N)) {ϕ : ℤ → ℝ}
    (hagree : ∀ j : Fin N, ϕ ((j.1 : ℤ) + 1) = v j)
    (hsum : Summable fun n : ℤ ↦ (Real.exp (-(n : ℝ) * (r * Δt)) * ϕ n) ^ 2) :
    ‖v‖ ^ 2 ≤ Real.exp (2 * r * T) * ∑' n : ℤ, (Real.exp (-(n : ℝ) * (r * Δt)) * ϕ n) ^ 2 := by
  let emb : Fin N ↪ ℤ :=
    ⟨fun j ↦ (j.1 : ℤ) + 1, fun a b hab ↦ Fin.ext (Int.ofNat.inj (add_right_cancel hab))⟩
  let s : Finset ℤ := Finset.univ.map emb
  have hterm : ∀ j : Fin N,
      (v j) ^ 2 ≤ Real.exp (2 * r * T) *
        (Real.exp (-(((j.1 : ℤ) + 1 : ℤ) : ℝ) * (r * Δt)) * ϕ ((j.1 : ℤ) + 1)) ^ 2 := by
    intro j
    have hj_le : (j.1 : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast j.2
    have htime : ((j.1 : ℝ) + 1) * (r * Δt) ≤ r * T := by
      calc
        ((j.1 : ℝ) + 1) * (r * Δt) ≤ (N : ℝ) * (r * Δt) :=
          mul_le_mul_of_nonneg_right hj_le (mul_pos hr hΔt).le
        _ = r * ((N : ℝ) * Δt) := by ring
        _ ≤ r * T := mul_le_mul_of_nonneg_left hT hr.le
    have hexp_ge : 1 ≤ Real.exp (2 * r * T) *
        Real.exp (-(((j.1 : ℤ) + 1 : ℤ) : ℝ) * (r * Δt)) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.one_le_exp_iff]
      push_cast
      linarith
    calc
      (v j) ^ 2 = 1 * (ϕ ((j.1 : ℤ) + 1)) ^ 2 := by rw [one_mul, hagree j]
      _ ≤ (Real.exp (2 * r * T) * Real.exp (-(((j.1 : ℤ) + 1 : ℤ) : ℝ) * (r * Δt)) ^ 2) *
            (ϕ ((j.1 : ℤ) + 1)) ^ 2 := mul_le_mul_of_nonneg_right hexp_ge (sq_nonneg _)
      _ = Real.exp (2 * r * T) *
            (Real.exp (-(((j.1 : ℤ) + 1 : ℤ) : ℝ) * (r * Δt)) * ϕ ((j.1 : ℤ) + 1)) ^ 2 := by
            rw [mul_pow]
            ring
  have hsum_fin : (∑ j : Fin N,
      (Real.exp (-(((j.1 : ℤ) + 1 : ℤ) : ℝ) * (r * Δt)) * ϕ ((j.1 : ℤ) + 1)) ^ 2) ≤
      ∑' n : ℤ, (Real.exp (-(n : ℝ) * (r * Δt)) * ϕ n) ^ 2 := by
    have hmap : (∑ j : Fin N,
        (Real.exp (-(((j.1 : ℤ) + 1 : ℤ) : ℝ) * (r * Δt)) * ϕ ((j.1 : ℤ) + 1)) ^ 2) =
        ∑ n ∈ s, (Real.exp (-(n : ℝ) * (r * Δt)) * ϕ n) ^ 2 := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    exact hsum.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
  calc
    ‖v‖ ^ 2 = ∑ j : Fin N, (v j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ j : Fin N, Real.exp (2 * r * T) *
          (Real.exp (-(((j.1 : ℤ) + 1 : ℤ) : ℝ) * (r * Δt)) * ϕ ((j.1 : ℤ) + 1)) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hterm j
    _ = Real.exp (2 * r * T) * ∑ j : Fin N,
          (Real.exp (-(((j.1 : ℤ) + 1 : ℤ) : ℝ) * (r * Δt)) * ϕ ((j.1 : ℤ) + 1)) ^ 2 := by
          rw [Finset.mul_sum]
    _ ≤ Real.exp (2 * r * T) * ∑' n : ℤ, (Real.exp (-(n : ℝ) * (r * Δt)) * ϕ n) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_fin (Real.exp_nonneg _)

end Papers.arxiv_2610_01475

end

